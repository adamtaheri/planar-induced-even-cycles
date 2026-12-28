import Core

/- The ordinary-slot loss, proved directly on induced edge sets. -/
namespace Even
open Classical
noncomputable section
theorem totalTight {s : List Nat} {f g : Nat → Nat} (p : ∀ x ∈ s, f x ≤ g x)
    (t : total s g ≤ total s f) : ∀ x ∈ s, g x = f x := by
  induction s with
  | nil => simp
  | cons a b ih =>
    have h := p a (by simp)
    have j : ∀ y ∈ b, f y ≤ g y := fun y hy => p y (by simp [hy])
    have j' := totalMono j
    simp only [totalCons] at t
    intro x hx
    rcases List.mem_cons.mp hx with rfl|he
    · omega
    · exact ih j (by omega) x he

namespace Core
variable {G : Core} {C : List Nat}
def into (G : Core) (S : List Nat) (x : Nat) := (pick S (G.adj x)).length

theorem intoPos {x u : Nat} (hu : u ∈ C) (e : G.adj x u) : 0 < G.into C x := by
  have a : [u].Nodup := by simp
  have b : [u] ⊆ pick C (G.adj x) := by
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact memPick.mpr ⟨hu,e⟩
  exact a.length_le_of_subset b

theorem intoFlip (G : Core) (A B : List Nat) : total A (G.into B) = total B (G.into A) := by
  calc
    _ = total A (fun x => total B (fun y => one (G.adj x y))) :=
      totalEq fun x _ => (totalPick B (G.adj x)).symm
    _ = total B (fun y => total A (fun x => one (G.adj x y))) :=
      totalFlip A B (fun x y => one (G.adj x y))
    _ = total B (G.into A) := by
      apply totalEq
      intro y _
      unfold into
      rw [← totalPick]
      apply totalEq
      intro x _
      rw [propext (show G.adj x y ↔ G.adj y x from ⟨G.sym,G.sym⟩)]

namespace Cycle
variable (c : G.Cycle C)
include c

theorem nearFull (q : G.U.length ≤ (G.reg C).length + 1) : G.allHubs C := by
  have unique := @missUnique Nat (G.tags C) G.U c.tagsNodup tagsSub (by simpa [tags] using q)
  intro u hu
  by_cases a : u ∈ G.tags C
  · exact (tagsEndpoints a).1
  have b : G.prv u ∈ G.tags C := by
    by_cases b : G.prv u ∈ G.tags C
    · exact b
    · exact False.elim (G.turn hu (unique (G.back hu) hu b a))
  simpa only [G.invert hu] using (tagsEndpoints b).2

theorem allNonhubs (a : G.allHubs C) : (pick C (fun x => x ∉ G.U)).length = G.U.length := by
  have sub : G.U ⊆ G.hubs C := fun {_} hi => memPick.mpr ⟨a hi,hi⟩
  have l := G.nd.length_le_of_subset sub
  have b := c.sBound
  unfold hubs at b l
  have h := complement C (fun x => x ∈ G.U)
  have j := c.len
  omega

theorem q2 (nt : ¬G.transv C) : (G.reg C).length + 2 ≤ G.U.length := by
  by_cases h : G.U.length ≤ (G.reg C).length + 1
  · exfalso
    have all := c.nearFull h
    have unique := @missUnique Nat (G.tags C) G.U c.tagsNodup tagsSub (by simpa [tags] using h)
    have regSub : G.reg C ⊆ pick C (fun x => x ∉ G.U) :=
      fun {_} hi => memPick.mpr ⟨(memPick.mp hi).1,(memPick.mp hi).2.1.1⟩
    have un := @missUnique Nat (G.reg C) (pick C (fun x => x ∉ G.U))
      (ndPick _ c.nd) regSub (by rw [c.allNonhubs all]; exact h)
    have plain : G.plain C := by
      intro x hx nx
      by_cases lx : G.label x ∈ G.U
      · exact lx
      have xo : x ∉ G.reg C := fun he => lx (memPick.mp he).2.1.2
      have nab : ∀ y ∈ C, G.adj x y → y ∈ G.U := by
        intro y hy e
        by_cases yh : y ∈ G.U
        · exact yh
        by_cases yo : y ∈ G.reg C
        · exact False.elim (nx (c.ordinarySat hy (memPick.mp yo).2 hx (G.sym e)))
        have he := un (a:=x) (b:=y) (memPick.mpr ⟨hx,nx⟩) (memPick.mpr ⟨hy,yh⟩) xo yo
        exact False.elim (G.ir (he ▸ e))
      have miss : ∀ y ∈ C, G.adj x y → ∃ i ∈ G.U, i ∉ G.tags C ∧ (y=i ∨ y=G.nxt i) := by
        intro y hy e
        have yy := nab y hy e
        by_cases ay : y ∈ G.tags C
        · by_cases byy : G.prv y ∈ G.tags C
          · obtain ⟨a,ha,ea,aa⟩ := tagsHit ay (Or.inl rfl)
            obtain ⟨b,hb,eb,bb⟩ := tagsHit byy (Or.inr (G.invert yy).symm)
            have ne : a≠b := by
              intro he
              subst b
              exact G.turn yy (eb.symm.trans ea)
            have te := c.sat hy (memPick.mp ha).1 (memPick.mp hb).1 ne (G.sym aa) (G.sym bb) hx (G.sym e)
            rcases te with rfl|rfl
            · exact False.elim (xo ha)
            · exact False.elim (xo hb)
          · exact ⟨G.prv y,G.back yy,byy,Or.inr (G.invert yy).symm⟩
        · exact ⟨y,yy,ay,Or.inl rfl⟩
      obtain ⟨y,hy,z,hz,yz,two⟩ := c.two x hx
      obtain ⟨i,hi,mi,iy⟩ := miss y hy ((two y hy).mpr (Or.inl rfl))
      obtain ⟨j,hj,mj,jz⟩ := miss z hz ((two z hz).mpr (Or.inr rfl))
      have eq := unique hi hj mi mj
      subst j
      have tag : G.label x=i := by
        apply (G.exactPair nx hi).mpr
        intro u hu
        rw [two u (all hu)]
        omega
      exact tag.symm ▸ hi
    exact nt (c.ifPlain plain all)
  · omega

theorem degree (x : Nat) (hx : x ∈ C) : G.into C x = 2 := by
  obtain ⟨y,hy,z,hz,ne,p⟩ := c.two x hx
  exact pickTwo c.nd hy hz ne p

theorem capacity : total C (G.into (G.hubs C)) = 2 * (G.hubs C).length := by
  rw [intoFlip,← totalConst]
  exact totalEq (fun x hx => c.degree x (memPick.mp hx).1)

theorem ordTwo {x : Nat} (_hx : x ∈ C) (o : G.ordinary C x) : G.into (G.hubs C) x = 2 := by
  apply pickTwo (ndPick _ c.nd) (x:=G.label x) (y:=G.nxt (G.label x))
    (memPick.mpr ⟨o.2.1,o.1.2⟩) (memPick.mpr ⟨o.2.2,G.step o.1.2⟩) (G.move o.1.2).symm
  exact fun _ h => support o.1 (memPick.mp h).2

omit c in
theorem totReg (G : Core) (C : List Nat) :
    total C (fun x => one (G.ordinary C x)+one (G.ordinary C x)) = 2*(G.reg C).length := by
  rw [totalAdd,totalPick,Nat.two_mul]
  rfl

theorem qStrict (nt : ¬G.transv C) (pos : 0 < (G.reg C).length) :
    (G.reg C).length < (G.hubs C).length := by
  by_cases b : (G.hubs C).length ≤ (G.reg C).length
  · exfalso
    have smaller : ∀ x ∈ C, one (G.ordinary C x)+one (G.ordinary C x) ≤ G.into (G.hubs C) x := by
      intro x hx
      by_cases a : G.ordinary C x
      · simp [one,a,c.ordTwo hx a]
      · simp [one,a]
    have tight := totalTight smaller (by rw [c.capacity,totReg]; omega)
    have cover : ∀ x ∈ C, x ∈ G.U ∨ G.ordinary C x := by
      obtain ⟨v,hv,vo⟩ := memberPick pos
      refine c.connected (fun x => x ∈ G.U ∨ G.ordinary C x) ⟨v,hv,Or.inr vo⟩ ?_
      intro x hx hh y hy e
      rcases hh with u|o
      · by_cases a : G.ordinary C y
        · exact Or.inr a
        have hz := tight y hy
        have hpos := intoPos (C:=G.hubs C) (memPick.mpr ⟨hx,u⟩) (G.sym e)
        simp only [one,a,↓reduceIte] at hz
        omega
      · exact Or.inl (c.ordinarySat hx o hy e)
    have sub : pick C (fun x => x ∉ G.U) ⊆ G.reg C := by
      intro x hx
      obtain ⟨xc,xu⟩ := memPick.mp hx
      exact memPick.mpr ⟨xc,(cover x xc).resolve_left xu⟩
    have j := (ndPick _ c.nd).length_le_of_subset sub
    have t := c.q2 nt
    have s := c.sBound
    unfold hubs at s
    have z := complement C (fun x => x ∈ G.U)
    have n := c.len
    omega
  · omega

theorem q3 (nt : ¬G.transv C) (p : G.plain C) : (G.reg C).length + 3 ≤ G.U.length := by
  have size := G.size
  by_cases pos : 0 < (G.reg C).length
  · have strict := c.qStrict nt pos
    have sub : G.hubs C ⊆ G.U := fun {_} h => (memPick.mp h).2
    have b : (G.hubs C).length < G.U.length := by
      by_cases b : G.U.length ≤ (G.hubs C).length
      · have h := full (ndPick _ c.nd) sub b
        exact False.elim (nt (c.ifPlain p (fun {_} hu => (memPick.mp (h hu)).1)))
      · omega
    by_cases h : G.U.length ≤ (G.hubs C).length + 1
    · have unique := @missUnique Nat (G.hubs C) G.U (ndPick _ c.nd) sub h
      have low : ∀ x ∈ C, one (G.ordinary C x) + one (x ∉ G.U) ≤ G.into (G.hubs C) x := by
        intro x hx
        by_cases a : G.ordinary C x
        · simp [one,a,c.ordTwo hx a,a.1.1]
        by_cases u : x ∈ G.U
        · simp [one,a,u]
        have cl : G.classed x := ⟨u,p x hx u⟩
        simp only [one,a,u,not_false_eq_true,↓reduceIte,Nat.zero_add]
        by_cases first : G.label x ∈ G.hubs C
        · exact intoPos first (left cl)
        by_cases second : G.nxt (G.label x) ∈ G.hubs C
        · exact intoPos second (right cl)
        exact False.elim (G.move cl.2 (unique (G.step cl.2) cl.2 second first))
      have calc1 := totalMono low
      rw [c.capacity,totalAdd,totalPick,totalPick] at calc1
      have z := complement C (fun x => x ∈ G.U)
      have n := c.len
      unfold hubs reg at *
      omega
    · omega
  · omega
end Cycle
end Core
end
end Even
