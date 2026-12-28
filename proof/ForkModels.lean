import TriangleModels
namespace Even.Host
open Classical
noncomputable section


/- The short obstruction is an ordinary six-branch K3,3 model. -/
def ends (e : Edge) : Bag := fun x => x=e.1 ∨ x=e.2
variable {H : Host} {G : Core} {e f : Edge} {a b c : Nat}

theorem endsApart (h : Core.apart e f) : separated (ends e) (ends f) := by
  unfold Core.apart at h
  unfold separated ends
  grind
theorem endsPoint (h : G.focuses e a) : separated (point a) (ends e) := by
  unfold Core.focuses at h
  unfold separated point ends
  grind
theorem pointIn (eq : G.adj=H.adj) (h : G.focuses e a) : H.branch (point a) := by
  apply pointBranch
  have h0 := h.2.2
  rw [eq] at h0
  rcases h0 with t|t
  · exact H.closed _ _ (H.sym t)
  · exact H.closed _ _ (H.sym t)
theorem endTouch (eq : G.adj=H.adj) (h : G.focuses e a) : H.touches (point a) (ends e) := by
  have h0 := h.2.2
  rw [eq] at h0
  rcases h0 with t|t
  · exact ⟨a,rfl,_,Or.inl rfl,H.sym t⟩
  · exact ⟨a,rfl,_,Or.inr rfl,H.sym t⟩

theorem endsBranch (eq : G.adj=H.adj) (h : G.fork a b c e) : H.branch (ends e) := by
  rcases h.1 with same|edge
  · have u := h.2.1.2.2
    rw [eq,same] at u
    have t := H.closed _ _ (Or.elim u id id)
    rw [show ends e=point e.2 by funext x; simp [ends,point,same]]
    exact pointBranch t
  · rw [eq] at edge
    exact (pointBranch (H.closed _ _ edge)).join
      (pointBranch (H.closed _ _ (H.sym edge))) (pointTouch edge)

theorem planar.short (p : H.planar) (G : Core) (eq : G.adj=H.adj) : G.noShortMinor := by
  intro a b c ab ac bc e f g E F R ef eg fg
  let L := [point a,point b,point c,ends e,ends f,ends g]
  have ok : H.cluster L := by
    constructor
    · simp [L]
      exact ⟨pointIn eq E.2.1,pointIn eq E.2.2.1,pointIn eq E.2.2.2,endsBranch eq E,
        endsBranch eq F,endsBranch eq R⟩
    · simp [L,List.pairwise_cons]
      exact ⟨⟨pointApart ab,pointApart ac,endsPoint E.2.1,endsPoint F.2.1,endsPoint R.2.1⟩,
        ⟨pointApart bc,endsPoint E.2.2.1,endsPoint F.2.2.1,endsPoint R.2.2.1⟩,
        ⟨endsPoint E.2.2.2,endsPoint F.2.2.2,endsPoint R.2.2.2⟩,
        ⟨endsApart ef,endsApart eg⟩,endsApart fg⟩
  have toward : ∀ i, i<3 → ∀ t, G.fork a b c t → H.touches (atIndex L i) (ends t) := by
    intro i hi t h
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact endTouch eq h.2.1
    · exact endTouch eq h.2.2.1
    · exact endTouch eq h.2.2.2
  have side : ∀ i, i<3 → ∀ j, 3≤j → j<6 → H.touches (atIndex L i) (atIndex L j) := by
    intro i hi j h t
    rcases (show j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl
    · exact toward i hi _ E
    · exact toward i hi _ F
    · exact toward i hi _ R
  apply p.2 (ok.minor rfl across ?_)
  intro i hi j hj h
  rcases h with h|h
  · exact side i h.1 j h.2 hj
  · exact (side j h.1 i h.2 hi).rev

theorem planar.sparse (p : H.planar) : H.sparse :=
  fun G e => ⟨p.short G e,p.five G e,p.budget G e⟩
end
end Even.Host
#print axioms Even.Host.planar.sparse
