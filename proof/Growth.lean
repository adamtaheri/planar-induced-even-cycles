import Chains
namespace Even
open Classical
noncomputable section


theorem attains {α : Type} {S : List α} (s : ∃ x, x∈S) (f : α → Nat) :
    ∃ x∈S, ∀ y∈S, f y ≤ f x := by
  induction S with
  | nil => simp at s
  | cons a S ih =>
    by_cases t : ∃ y,y∈S
    · obtain ⟨z,hz,q⟩ := ih t
      by_cases m : f a≤f z
      · exact ⟨z,List.mem_cons_of_mem _ hz,fun y hy =>
          (List.mem_cons.mp hy).elim (fun e => e.symm ▸ m) (q y)⟩
      · exact ⟨a,by simp,fun y hy => (List.mem_cons.mp hy).elim
          (fun e => e.symm ▸ Nat.le_refl _) (fun h => Nat.le_trans (q y h) (by omega))⟩
    · exact ⟨a,by simp,fun y hy => (List.mem_cons.mp hy).elim
          (fun e => e.symm ▸ Nat.le_refl _) (fun h => False.elim (t ⟨y,h⟩))⟩

namespace Net
variable {W : Net} {S B : List Nat} {h x y z a : Nat} {g : Nat → Prop}

theorem firstStep (d : S.Nodup) (u : S⊆W.A) (hp : 0<h) (x : Nat) (g : Nat → Prop) :
    (W.paths S (h+1) x g).length ≤
      total (W.fromX S x) (fun e => (W.paths (W.without S x) h (W.tip x e) g).length) := by
  let F := fun e => (W.paths (W.without S x) h (W.tip x e) g).map (fun C => supp (e::C))
  have sub : (W.paths S (h+1) x g).map supp ⊆ (W.fromX S x).flatMap F := by
    intro t ht
    obtain ⟨D,j,rfl⟩ := List.mem_map.mp ht
    obtain ⟨s,l,y,gy,p⟩ := pathsMem j
    obtain ⟨e,ex,eb,r,m⟩ := p.headTail s u (by omega)
    have k := (List.perm_cons_erase eb).length_eq
    rw [List.length_cons] at k
    obtain ⟨C,hs,eq⟩ := pathsCover (h:=h) (ndPick _ d) m r (by omega) gy
    have v := (List.perm_cons_erase eb).trans (eq.cons e)
    exact List.mem_flatMap.mpr ⟨e,ex,List.mem_map.mpr ⟨C,hs,suppPerm v.symm⟩⟩
  have k := List.Nodup.length_le_of_subset (W.pathNd d _ _ _) sub
  rw [List.length_map,flattened] at k
  simpa only [F,List.length_map] using k

theorem segment.short (p : W.segment B x y) (l : B.length=1) :
    ∃ e, B=[e] ∧ W.I e x ∧ W.I e y := by
  obtain ⟨e,he,j⟩ := p.start
  obtain ⟨f,hf,q⟩ := p.rev.start
  have g : B=[e] := by
    match B with
    | [] => simp at he
    | a::s =>
      have r : s=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at l; omega)
      subst s
      rw [List.mem_singleton.mp he]
  exact ⟨e,g,j,(List.mem_singleton.mp (g ▸ hf : f∈[e])) ▸ q⟩

theorem shortFree (d : S.Nodup) (W : Net) (x : Nat) :
    (W.free S 1 x).length ≤ S.length := by
  have sub : (W.free S 1 x).map supp ⊆ S.map (fun e => supp [e]) := by
    intro q hq
    obtain ⟨B,m,rfl⟩ := List.mem_map.mp hq
    obtain ⟨s,l,y,_,p⟩ := pathsMem m
    obtain ⟨e,rfl,_,_⟩ := p.short l
    exact List.mem_map.mpr ⟨e,s (by simp),rfl⟩
  have a := List.Nodup.length_le_of_subset (W.pathNd d _ _ _) sub
  simpa only [List.length_map,free] using a

theorem shortFixed (d : S.Nodup) (W : Net) (x y : Nat) :
    (W.fixed S 1 x y).length ≤ W.weight S x y := by
  let T := pick S (fun e => W.I e x ∧ W.I e y)
  have sub : (W.fixed S 1 x y).map supp ⊆ T.map (fun e => supp [e]) := by
    intro q hq
    obtain ⟨B,m,rfl⟩ := List.mem_map.mp hq
    obtain ⟨s,l,p⟩ := fixedMem m
    obtain ⟨e,rfl,i,j⟩ := p.short l
    exact List.mem_map.mpr ⟨e,memPick.mpr ⟨s (by simp),i,j⟩,rfl⟩
  have a := List.Nodup.length_le_of_subset (W.pathNd d _ _ _) sub
  rw [List.length_map,List.length_map] at a
  exact a

theorem freeScore (d : S.Nodup) (u : S⊆W.A) (hp : 0<h) (x : Nat) :
    Score h S.length (W.free S h x).length := by
  induction h generalizing S x with
  | zero => omega
  | succ h ih =>
    by_cases a : h=0
    · subst h
      exact ⟨[S.length],rfl,by simp,by simpa using shortFree d W x⟩
    have f := firstStep d u (by omega : 0<h) x (fun _ => True)
    by_cases b : ∃e,e∈W.fromX S x
    · obtain ⟨e,he,m⟩ := attains b (fun e => (W.free (W.without S x) h (W.tip x e)).length)
      have z := totalMono (g:=fun _ => (W.free (W.without S x) h (W.tip x e)).length) m
      rw [totalConst,Nat.mul_comm] at z
      have j := ih (ndPick _ d) (fun _ k => u (memPick.mp k).1)
        (by omega) (W.tip x e) (S:=W.without S x)
      exact j.cons (b:=(W.fromX S x).length) (complement S (fun e => W.I e x)).symm (Nat.le_trans f z)
    · have n : W.fromX S x = [] := by
        cases eq : W.fromX S x with
        | nil => rfl
        | cons e l => exact False.elim (b ⟨e,by rw [eq]; simp⟩)
      rw [n,totalNil] at f
      exact (Score.zero _ _).mono (Nat.le_refl _) f

end Net
end
end Even
