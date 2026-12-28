import Loss
namespace Even
open Classical
noncomputable section


/- Normalization free versions of two published facts about weighted
k-cycles, used only as explicit arguments. The multigraph realizes integer
weights by parallel identifiers. It has no host-graph or geometry data. -/

/-- Lv et al., arXiv:2205.15810v2, Theorem 2, upper bound only,
specialized to nonnegative integer weights of arbitrary total mass. -/
def WeightedBound (k : Nat) :=
  ∀ W : Net, ∀ F, W.packing k F → k^k * F.length ≤ W.A.length^k

/-- A weaker integer form of Lou et al., arXiv:2612.20698v1, Lemma 3.7.
Any distinct subfamily of the unoriented k-cycles may serve as a lower bound. -/
def WeightedConcentration (k : Nat) :=
  ∀ T : Nat, 0<T → ∃ Q : Nat, 0<Q ∧ ∀ W : Net, 0<W.A.length → ∀ F,
    W.packing k F → qualifies k W.A.length F.length Q → ∃ o : Order k, W.heavy T o

namespace Host

variable {H : Host} {T k R : Nat}

theorem rawOfHeavy {o : Order k}
    (m : 2*T*H.V.length ≤ 2*T*(H.network R).A.length + H.V.length)
    (h : (H.network R).heavy (2*T) o) : o.U ⊆ H.V ∧ o.largePairs H T := by
  have sub : (H.network R).A ⊆ H.V := fun _ hx => (memPick.mp hx).1
  have l := (H.network R).na.length_le_of_subset sub
  refine ⟨fun _ hu => (memPick.mp (h.1 hu)).1,?_⟩
  intro i hi
  have v := h.2 i hi
  have b : (H.network R).block i (o.nxt i) ⊆ o.common H i := by
    intro e he
    obtain ⟨j,a⟩ := memPick.mp he
    exact memPick.mpr ⟨sub j,a⟩
  have a : ((H.network R).block i (o.nxt i)).length ≤ (o.common H i).length :=
    (ndPick _ (H.network R).na).length_le_of_subset b
  have j := Nat.mul_le_mul_left (T*k) a
  rw [show 2*T*k=2*(T*k) by ac_rfl,Nat.mul_assoc 2 (T*k),Nat.mul_assoc 2 T] at v
  rw [Nat.mul_assoc 2 T,Nat.mul_assoc 2 T] at m
  omega

theorem transfer (k3 : 3≤k)
    (bound : WeightedBound k) (heavy : WeightedConcentration k) (tp : 0<T) :
    ∃ Q : Nat, 0<Q ∧ ∃ N : Nat, ∀ G : Host, G.sparse →
      N≤G.V.length → qualifies k G.V.length (G.value k) Q →
      ∃ o : Order k, o.U ⊆ G.V ∧ o.largePairs G T := by
  obtain ⟨q,qp,weighted⟩ := heavy (2*T) (by omega)
  let Q := q+2*T
  let R := splitScale k Q
  have rq : 0<R := splitPositive (by omega) (by unfold Q; omega)
  refine ⟨3*Q,by unfold Q; omega,splitCutoff k Q,?_⟩
  intro G sparse large opt
  have n : 0<G.V.length := by unfold splitCutoff at large; omega
  let W := G.network R
  let F := G.selected k R
  have a : qualifies k G.V.length F.length Q :=
    splitQualifies (by omega) large opt (sparse.reduce n rq k)
  have cat : W.packing k F := G.selectedPacking k R
  have sub : W.A⊆G.V := fun _ h => (memPick.mp h).1
  have mn := W.na.length_le_of_subset sub
  have t : qualifies k G.V.length F.length (2*T) := downQualifies (by unfold Q; omega) a
  have c := massClose (by omega : 0<k) n mn (bound W F cat) t
  have wp : 0<W.A.length := by
    have b : 2*G.V.length ≤ 2*T*G.V.length := Nat.mul_le_mul_right _ (by omega)
    by_cases j : W.A.length=0
    · rw [j,Nat.mul_zero] at c
      omega
    · omega
  have d := downQualifies (q:=q) (by unfold Q; omega) (reduceMass (by unfold Q; omega) mn a)
  obtain ⟨o,h⟩ := weighted W wp F cat d
  exact ⟨o,rawOfHeavy c h⟩
end Host

theorem stabilityOfWeights {P : Host → Prop} {k : Nat} (k3 : 3≤k)
    (facts : ∀ H, P H → H.sparse)
    (bound : WeightedBound k) (heavy : WeightedConcentration k) : Stability P k := by
  intro T tp
  obtain ⟨Q,qp,N,m⟩ := Host.transfer k3 bound heavy tp
  exact ⟨Q,qp,N,fun H h => m H (facts H h)⟩

theorem weightedTopTwo (P : Host → Prop) (k : Nat) (k3 : 3≤k)
    (facts : ∀ H, P H → H.sparse) (bands : allowsBands P k)
    (bound : WeightedBound k) (heavy : WeightedConcentration k) :
    ∃ N : Nat, ∀ n : Nat, N≤n → ∃ p : Profile, TopTwo P k n p :=
  eventualTopTwo P k k3 facts bands (stabilityOfWeights k3 facts bound heavy)

end
end Even
#print axioms Even.weightedTopTwo
