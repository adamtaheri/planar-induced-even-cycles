import Weighted
namespace Even
open Classical
noncomputable section


/- Proof of the full Stability input from the elementary sparse-host
properties alone, with an explicit finite cutoff. -/
theorem normalized {k n I Q : Nat} (kp : 0<k) (large : k*((k+1)*Q)≤n)
    (opt : qualifies k n I ((k+1)*Q)) :
    NearN Q ((n/k+1)^k) I := by
  let R := (k+1)*Q
  have ap : R ≤ n/k := (Nat.le_div_iff_mul_le kp).mpr (by rw [Nat.mul_comm];exact large)
  have p : NearN R (n^k) (k^k*I) := by
    unfold qualifies at opt
    rw [Nat.mul_assoc ((k+1)*Q) (k^k)] at opt
    exact opt
  have low : n/k*k ≤ n := Nat.div_mul_le_self _ _
  have z := p.drop (Nat.pow_le_pow_left low k)
  rw [Nat.mul_pow,Nat.mul_comm (k^k) I] at z
  have j := z.cancel (Nat.pow_pos kp)
  apply j.inflate (by omega) _ (Nat.le_refl _)
  unfold NearN
  rw [Nat.mul_succ]
  omega

theorem ceilMass {n k : Nat} (kp : 0<k) : n ≤ k*(n/k+1) := by
  have g := Nat.mod_add_div n k
  have l := Nat.mod_lt n kp
  rw [Nat.mul_succ]
  omega

theorem Host.brightHubs {G : Host} {k R T : Nat} (kp : 0<k)
    (b : (G.network R).bright k (T+2) (G.V.length/k+1)) :
    ∃o : Order k, o.U ⊆ G.V ∧ o.largePairs G T := by
  obtain ⟨o,sub,l⟩ := b
  refine ⟨o,fun _ h => (memPick.mp (sub h)).1,?_⟩
  intro i hi
  let W := G.network R
  have s : W.block i (o.nxt i) ⊆ o.common G i := by
    intro e he
    obtain ⟨j,a⟩ := memPick.mp he
    exact memPick.mpr ⟨(memPick.mp j).1,a⟩
  have v := ((l i hi).lower (Q:=T) (by omega)).raise
    (show W.weight W.A i (o.nxt i) ≤ (o.common G i).length from
      (ndPick _ W.na).length_le_of_subset s)
  have j := v.mul k
  rw [Nat.mul_comm _ k,Nat.mul_comm (o.common G i).length] at j
  rw [Nat.mul_assoc T k]
  exact j.drop (ceilMass kp)

def finalWeight (k T : Nat) := (k+1)*concentrationRate (k-2) (T+2)
def stabilityOrder (k T : Nat) :=
  splitCutoff k (finalWeight k T) + k*finalWeight k T + k*quota (k-2) (T+2)

theorem stableFinite {G : Host} (s : G.sparse) {k T : Nat} (k3 : 3≤k)
    (large : stabilityOrder k T ≤ G.V.length)
    (opt : qualifies k G.V.length (G.value k) (3*finalWeight k T)) :
    ∃o : Order k, o.U ⊆ G.V ∧ o.largePairs G T := by
  let n := G.V.length
  let R := splitScale k (finalWeight k T)
  let W := G.network R
  let F := G.selected k R
  have kp : 0<k := by omega
  have wn : 0<finalWeight k T := Nat.mul_pos (by omega) (Net.concentrationLarge _ _)
  have left : splitCutoff k (finalWeight k T) ≤ n := by
    unfold stabilityOrder at large
    unfold n
    omega
  have np : 0<n := Nat.lt_of_lt_of_le (Nat.succ_pos _) left
  have qual : qualifies k n F.length (finalWeight k T) :=
    splitQualifies kp left opt (s.reduce np (splitPositive kp wn) k)
  have q : k*finalWeight k T≤n := by unfold stabilityOrder at large; unfold n;omega
  have v : NearN (concentrationRate (k-2) (T+2)) ((n/k+1)^k) F.length :=
    normalized kp q qual
  have z : quota (k-2) (T+2) ≤ n/k := by
    apply (Nat.le_div_iff_mul_le kp).mpr
    rw [Nat.mul_comm]
    unfold stabilityOrder at large
    unfold n
    omega
  have sub : W.A⊆G.V := fun _ h => (memPick.mp h).1
  have mass : W.A.length≤k*(n/k+1) :=
    Nat.le_trans (W.na.length_le_of_subset sub) (ceilMass kp)
  have packs : W.packing k F := G.selectedPacking k R
  have b : W.bright k (T+2) (n/k+1) := by
    have e : k-2+2=k := by omega
    have p : W.packing (k-2+2) F := by rw [e];exact packs
    have m : W.A.length≤(k-2+2)*(n/k+1) := by rw [e];exact mass
    have j : NearN (concentrationRate (k-2) (T+2)) ((n/k+1)^(k-2+2)) F.length := by
      rw [e];exact v
    have goal := Net.stable p (by omega) (by omega) (Nat.le_succ_of_le z) m j
    rwa [e] at goal
  exact Host.brightHubs kp b

theorem sparseStability {P : Host → Prop} (k : Nat) (k3 : 3≤k)
    (facts : ∀H,P H → H.sparse) : Stability P k := by
  intro T _
  have wn : 0<finalWeight k T := Nat.mul_pos (by omega) (Net.concentrationLarge _ _)
  exact ⟨3*finalWeight k T,by omega,stabilityOrder k T,fun H h => stableFinite (facts H h) k3⟩

theorem sparseTopTwo (P : Host → Prop) (k : Nat) (k3 : 3≤k)
    (facts : ∀ H, P H → H.sparse) (bands : allowsBands P k) :
    ∃ N : Nat, ∀ n : Nat, N≤n → ∃ p : Profile, TopTwo P k n p :=
  eventualTopTwo P k k3 facts bands (sparseStability k k3 facts)

end
end Even
#print axioms Even.sparseTopTwo
