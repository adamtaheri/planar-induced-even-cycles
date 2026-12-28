import ShortMinor
/- Explicit linear exceptional-set bound. This uses the local minor obstruction
   and a hereditary linear edge bound, with constants depending only on the ring length. -/
namespace Even
open Classical
noncomputable section

theorem flatBound {α β : Type} {s : List α} {f : α → List β} {n : Nat}
    (h : ∀ i ∈ s, (f i).length ≤ n) : (s.flatMap f).length ≤ n*s.length := by
  induction s with
  | nil => simp
  | cons i t ih =>
    have b := ih (fun j hj => h j (by simp [hj]))
    have a := h i (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

namespace Core
def inGraph (G : Core) (V : List Nat) := ∀ x y, G.adj x y → x∈V
def edgeBudget (G : Core) (V : List Nat) :=
  ∀ W : List Nat, W ⊆ V → W.Nodup →
    ∃ E : List Edge, E.length ≤ 8*W.length ∧
      ∀ x ∈ W, ∀ y ∈ W, G.adj x y → (x,y)∈E

def spread (G : Core) (V S : List Nat) :=
  S.flatMap (fun y => G.U.flatMap (fun i => G.caught V i y))
def bridges (G : Core) (V : List Nat) :=
  G.U.flatMap (fun i => G.U.flatMap (G.starts V i))
def layer (G : Core) (V : List Nat) (n : Nat) := pick V (G.closeToBoundary n)
def W (G : Core) (V : List Nat) := pick V G.small
def constant (k : Nat) :=
  16*k + 8*(k+1+(1+2*k)^(2*k)*(6*k*k+2*k))

variable {G : Core} {V S : List Nat} {x y : Nat}
theorem spreadMem (hs : y ∈ S) (hx : x ∈ V) (a : G.classed x) (e : G.adj x y) :
    x ∈ G.spread V S := by
  apply List.mem_flatMap.mpr
  refine ⟨y,hs,List.mem_flatMap.mpr ⟨G.label x,a.2,?_⟩⟩
  exact memPick.mpr ⟨memPick.mpr ⟨hx,a.1,rfl⟩,G.sym e⟩

theorem noShortMinor.spreadBound (p : G.noShortMinor) (d : V.Nodup)
    (s : ∀ x ∈ S, x∉G.U) : (G.spread V S).length ≤ 2*G.U.length*S.length := by
  apply flatBound
  intro y hy
  exact flatBound (fun _ hi => p.perClass d hi (s _ hy))

theorem noShortMinor.bridgeBound (p : G.noShortMinor) (d : V.Nodup) :
    (G.bridges V).length ≤ 6*G.U.length*G.U.length :=
  flatBound (fun _ hi => flatBound (fun _ hj => p.sources d hi hj))

theorem layerClass {n : Nat} (h : G.closeToBoundary n x) : G.classed x := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    rcases h with a|a
    · exact ih a
    · exact a.1

theorem noShortMinor.layerZero (p : G.noShortMinor) (d : V.Nodup) (v : G.inGraph V) :
    (G.layer V 0).length ≤ 6*G.U.length*G.U.length + 2*G.U.length*G.remCount V := by
  have sub : G.layer V 0 ⊆ G.bridges V ++ G.spread V (pick V G.spare) := by
    intro x hx
    obtain ⟨xv,cx,y,yu,e,ne⟩ := memPick.mp hx
    have yv := v _ _ (G.sym e)
    by_cases j : G.label y∈G.U
    · apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨_,cx.2,List.mem_flatMap.mpr ⟨_,j,?_⟩⟩
      exact memPick.mpr ⟨memPick.mpr ⟨xv,cx.1,rfl⟩,Ne.symm ne,
        y,memPick.mpr ⟨yv,yu,rfl⟩,e⟩
    · apply List.mem_append_right
      exact spreadMem (memPick.mpr ⟨yv,yu,j⟩) xv cx e
  have b := (ndPick _ d).length_le_of_subset sub
  rw [List.length_append] at b
  exact Nat.le_trans b (Nat.add_le_add (p.bridgeBound d)
    (p.spreadBound d (fun _ h => (memPick.mp h).2.1)))

theorem noShortMinor.layerBound (p : G.noShortMinor) (d : V.Nodup) (v : G.inGraph V)
    (n : Nat) :
    (G.layer V n).length ≤ (1+2*G.U.length)^n *
      (6*G.U.length*G.U.length+2*G.U.length*G.remCount V) := by
  induction n with
  | zero => simpa using p.layerZero d v
  | succ n ih =>
    have sub : G.layer V (n+1) ⊆ G.layer V n ++ G.spread V (G.layer V n) := by
      intro x hx
      obtain ⟨xv,h⟩ := memPick.mp hx
      rcases h with g|⟨cx,y,e,hy⟩
      · exact List.mem_append_left _ (memPick.mpr ⟨xv,g⟩)
      · exact List.mem_append_right _ (spreadMem (memPick.mpr ⟨v _ _ (G.sym e),hy⟩) xv cx e)
    have a := (ndPick _ d).length_le_of_subset sub
    rw [List.length_append] at a
    have b := p.spreadBound (S:=G.layer V n) d (fun _ h => (layerClass (memPick.mp h).2).1)
    have z : (G.layer V (n+1)).length ≤ (1+2*G.U.length)*(G.layer V n).length := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.le_trans a (Nat.add_le_add_left b _)
    rw [Nat.pow_succ,Nat.mul_comm _ (1+2*G.U.length),Nat.mul_assoc]
    exact Nat.le_trans z (Nat.mul_le_mul_left _ ih)

theorem noShortMinor.WBound (p : G.noShortMinor) (d : V.Nodup) (v : G.inGraph V) :
    (G.W V).length ≤ (G.U.length+1+(1+2*G.U.length)^(2*G.U.length)*
      (6*G.U.length*G.U.length+2*G.U.length)) * (G.remCount V+1) := by
  have sub : G.W V ⊆ (G.U++pick V G.spare) ++ G.layer V (2*G.U.length) := by
    intro x hx
    obtain ⟨xv,small⟩ := memPick.mp hx
    by_cases u : x∈G.U
    · exact List.mem_append_left _ (List.mem_append_left _ u)
    rcases small with h|h|h
    · exact False.elim (u h)
    · exact List.mem_append_left _ (List.mem_append_right _ (memPick.mpr ⟨xv,u,h⟩))
    · exact List.mem_append_right _ (memPick.mpr ⟨xv,h⟩)
  have a := (ndPick _ d).length_le_of_subset sub
  rw [List.length_append,List.length_append] at a
  apply Nat.le_trans a
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · change G.U.length+G.remCount V ≤ _
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]
    omega
  · apply Nat.le_trans (p.layerBound d v _)
    rw [Nat.mul_assoc ((1+2*G.U.length)^(2*G.U.length))]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.mul_succ,Nat.mul_succ]
    omega

theorem noShortMinor.pools (p : G.noShortMinor) (d : V.Nodup) (v : G.inGraph V)
    (e : G.edgeBudget V) {m : Nat} (nm : V.length ≤ 2*G.U.length*m) :
    ∃ E S, G.Pools E S ∧ E.length ≤ constant G.U.length * m ∧
      S.length ≤ constant G.U.length * (G.remCount V+1) := by
  obtain ⟨E,h,eh⟩ := e V (fun {_} hx => hx) d
  obtain ⟨S,g,sh⟩ := e (G.W V) (fun {_} hx => (memPick.mp hx).1) (ndPick _ d)
  refine ⟨E,S,⟨fun x y a => eh x (v _ _ a) y (v _ _ (G.sym a)) a,
    fun x y a hx hy => sh x (memPick.mpr ⟨v _ _ a,hx⟩) y (memPick.mpr ⟨v _ _ (G.sym a),hy⟩) a⟩,?_,?_⟩
  · apply Nat.le_trans h
    apply Nat.le_trans (Nat.mul_le_mul_left 8 nm)
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    unfold constant
    omega
  · apply Nat.le_trans g
    apply Nat.le_trans (Nat.mul_le_mul_left 8 (p.WBound d v))
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
end Core
end
end Even
