import Localization
/- A list of matchings covering every departure. A matching specifies a vertex
   set without any need to multiply by the number of orderings of the cycle. -/
namespace Even
open Classical
noncomputable section

def grow (E : List Edge) (T : List (List Edge)) := E.flatMap fun e => T.map (e :: ·)

theorem growLength (E : List Edge) (T : List (List Edge)) :
    (grow E T).length = E.length*T.length := by
  induction E with
  | nil => simp [grow]
  | cons e E ih =>
    unfold grow at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem inGrow {e : Edge} {E : List Edge} {m : List Edge} {T : List (List Edge)}
    (he : e ∈ E) (hm : m ∈ T) : e::m ∈ grow E T :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨m,hm,rfl⟩⟩

def pool (E S : List Edge) : Nat → Nat → List (List Edge)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => grow E (pool E S n 0)
  | n+1, d+1 => grow E (pool E S n (d+1)) ++ grow S (pool E S n d)

theorem poolEmpty (E S : List Edge) {n d : Nat} (h : n < d) : pool E S n d = [] := by
  induction n generalizing d with
  | zero => cases d with
    | zero => omega
    | succ d => rfl
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      apply List.length_eq_zero_iff.mp
      rw [pool,List.length_append,growLength,growLength,ih (by omega),ih (by omega)]
      simp

theorem poolBound (E S : List Edge) (n d : Nat) :
    (pool E S n d).length ≤ 2^n * E.length^(n-d) * S.length^d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [pool]
    | succ d => simp [pool]
  | succ n ih =>
    cases d with
    | zero =>
      rw [pool,growLength]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (ih 0))
      simp only [Nat.sub_zero,Nat.pow_zero,Nat.mul_one,Nat.pow_succ]
      rw [show E.length*(2^n*E.length^n) = 2^n*(E.length^n*E.length) by ac_rfl]
      exact Nat.mul_le_mul_right _ (by omega)
    | succ d =>
      let F := 2^n * E.length^(n-d) * S.length^(d+1)
      have small : S.length * (pool E S n d).length ≤ F := by
        apply Nat.le_trans (Nat.mul_le_mul_left _ (ih d))
        unfold F
        rw [Nat.pow_succ]
        exact Nat.le_of_eq (by ac_rfl)
      have main : E.length * (pool E S n (d+1)).length ≤ F := by
        by_cases he : d+1 ≤ n
        · apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (d+1)))
          unfold F
          rw [show n-d=n-(d+1)+1 by omega, Nat.pow_succ E.length]
          exact Nat.le_of_eq (by ac_rfl)
        · rw [poolEmpty E S (by omega)]
          simp
      rw [pool,List.length_append,growLength,growLength]
      apply Nat.le_trans (Nat.add_le_add main small)
      rw [← Nat.two_mul,Nat.pow_succ 2,show n+1-(d+1)=n-d by omega]
      exact Nat.le_of_eq (by unfold F; ac_rfl)

theorem poolMem {E S m : List Edge} (p : Edge → Prop)
    (all : ∀ e ∈ m, e ∈ E) (sub : ∀ e ∈ m, p e → e ∈ S)
    (d : Nat) (h : d ≤ (pick m p).length) : m ∈ pool E S m.length d := by
  induction m generalizing d with
  | nil =>
    have a : d=0 := by change d ≤ 0 at h; omega
    rw [a]; simp [pool]
  | cons e m ih =>
    have he := all e (by simp)
    have vs := ih (fun i hi => all i (by simp [hi])) (fun i hi => sub i (by simp [hi]))
    cases d with
    | zero =>
      rw [List.length_cons,pool]
      exact inGrow he (vs _ (Nat.zero_le _))
    | succ d =>
      rw [List.length_cons,pool]
      by_cases pe : p e
      · have hk : d ≤ (pick m p).length := by simpa [pick,pe] using h
        exact List.mem_append_right _ (inGrow (sub e (by simp) pe) (vs _ hk))
      · have hk : d+1 ≤ (pick m p).length := by simpa [pick,pe] using h
        exact List.mem_append_left _ (inGrow he (vs _ hk))

theorem endsLen (m : List Edge) : (ends m).length = 2*m.length := by
  induction m with
  | nil => rfl
  | cons e m ih => simp only [ends,List.length_cons,ih]; omega

theorem coveredEnds {m : List Edge} {e : Edge} (em : e ∈ m) :
    e.1 ∈ ends m ∧ e.2 ∈ ends m := by
  induction m with
  | nil => simp at em
  | cons a m ih =>
    rcases List.mem_cons.mp em with rfl|t
    · simp [ends]
    · have g := ih t
      simp [ends,g]

theorem goodEnough (p : Nat → Prop) (m : List Edge) :
    m.length ≤ (pick m (fun e => p e.1 ∧ p e.2)).length +
      (pick (ends m) (fun x => ¬p x)).length := by
  induction m with
  | nil => exact Nat.zero_le _
  | cons e m ih =>
    rw [← totalPick,← totalPick] at ih ⊢
    simp only [ends,List.length_cons,totalCons]
    by_cases a : p e.1 <;> by_cases b : p e.2 <;>
      simp [one,a,b] at ih ⊢ <;> omega

def supp (s : List Nat) : Nat → Prop := fun x => x ∈ s
def distinctSets (F : List (List Nat)) := (F.map supp).Nodup

namespace Core
variable {G : Core} {C : List Nat} {E S : List Edge}
structure Pools (G : Core) (E S : List Edge) : Prop where
  whole : ∀ x y, G.adj x y → (x,y) ∈ E
  inside : ∀ x y, G.adj x y → G.small x → G.small y → (x,y) ∈ S

theorem Cycle.cover (c : G.Cycle C) (mix : G.mixed C) (sparse : G.Pools E S)
    {d : Nat} (h : (G.reg C).length+d ≤ G.U.length) :
    supp C ∈ (pool E S G.U.length d).map (fun m => supp (ends m)) := by
  obtain ⟨m,pe,ad⟩ := c.pairing
  have ml : m.length=G.U.length := by
    have a := pe.length_eq
    rw [c.len,endsLen] at a
    omega
  have m1 := goodEnough G.small m
  have j : (pick C (fun x => ¬G.small x)).length = (pick (ends m) (fun x => ¬G.small x)).length :=
    (pe.filter _).length_eq
  have sub : pick C (fun x => ¬G.small x) ⊆ G.reg C := by
    intro x hx
    obtain ⟨hc,hn⟩ := memPick.mp hx
    by_cases g : G.ordinary C x
    · exact memPick.mpr ⟨hc,g⟩
    · exact False.elim (hn (c.localize mix hc g))
  have j1 := (ndPick _ c.nd).length_le_of_subset sub
  have m2 : d ≤ (pick m (fun e => G.small e.1 ∧ G.small e.2)).length := by omega
  have mem := poolMem _ (E:=E) (S:=S)
    (fun e he => sparse.whole _ _ (ad e he))
    (fun e he hs => sparse.inside _ _ (ad e he) hs.1 hs.2) d m2
  rw [ml] at mem
  apply List.mem_map.mpr
  refine ⟨m,mem,?_⟩
  funext x
  exact propext pe.mem_iff.symm

theorem departures {F : List (List Nat)} (nd : distinctSets F)
    (sparse : G.Pools E S) (d : Nat)
    (all : ∀ C ∈ F, G.Cycle C ∧ G.mixed C ∧ (G.reg C).length + d ≤ G.U.length) :
    F.length ≤ 2^G.U.length * E.length^(G.U.length-d) * S.length^d := by
  have sub : F.map supp ⊆ (pool E S G.U.length d).map (fun m => supp (ends m)) := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    obtain ⟨cycle,mix,defect⟩ := all c hc
    exact cycle.cover mix sparse defect
  have a := List.Nodup.length_le_of_subset nd sub
  simp only [List.length_map] at a
  exact Nat.le_trans a (poolBound E S _ _)

theorem bound2 {F : List (List Nat)} (nd : distinctSets F)
    (sparse : G.Pools E S) (all : ∀ C ∈ F, G.Cycle C ∧ G.mixed C ∧ ¬G.transv C) :
    F.length ≤ 2^G.U.length * E.length^(G.U.length-2) * S.length^2 := by
  apply departures nd sparse
  intro C hc
  obtain ⟨c,mix,nt⟩ := all C hc
  exact ⟨c,mix,c.q2 nt⟩

theorem bound3 {F : List (List Nat)} (nd : distinctSets F)
    (sparse : G.Pools E S) (all : ∀ C ∈ F, G.Cycle C ∧ G.mixed C ∧ ¬G.transv C ∧ G.plain C) :
    F.length ≤ 2^G.U.length * E.length^(G.U.length-3) * S.length^3 := by
  apply departures nd sparse
  intro C hc
  obtain ⟨c,mix,nt,pl⟩ := all C hc
  exact ⟨c,mix,c.q3 nt pl⟩
end Core
end
end Even
