import Fan
import SparseStability
namespace Even
open Classical
noncomputable section


/-- For every k ≥ 3 the two greatest distinct counts and their complete
    classifications hold on all sufficiently large orders, where planarity
    is expressed by Wagner's two excluded minors. No host hypotheses remain. -/
theorem planarTopTwo (k : Nat) (k3 : 3≤k) :
    ∃ N : Nat, ∀ n : Nat, N≤n → ∃ p : Profile, TopTwo Host.planar k n p :=
  sparseTopTwo Host.planar k k3 (fun _ h => h.sparse)
    (fun _ l b => Bands.graphPlanar (by omega) b)
end
end Even
#print Even.planarTopTwo
#print axioms Even.planarTopTwo
