import Score
namespace Even
open Classical
noncomputable section


/- Chains as unoriented sets of edge atoms. Forest excludes a disjoint
closed component and is hereditary. Removing an end is the recursive
operation used in both directions of the path estimates. -/
theorem hitAtom {s : List Nat} (a : Nat) (ha : a∈s) (P : Nat → Prop) :
    (pick s P).length = one (P a) + (pick (s.erase a) P).length := by
  have m := ((List.perm_cons_erase ha).filter (fun x => decide (P x))).length_eq
  change (pick s P).length = (pick (a::s.erase a) P).length at m
  rw [m,← totalPick,← totalPick,totalCons]

namespace Net
variable (W : Net)
def degree (s : List Nat) (x : Nat) := (pick s (fun e => W.I e x)).length
def forest (s : List Nat) :=
  ∀ D : List Nat, D⊆s → D.Nodup → D≠[] → ∃x∈W.X, W.degree D x = 1

structure segment (B : List Nat) (x y : Nat) : Prop where
  sub : B⊆W.A
  nd : B.Nodup
  forest : W.forest B
  hx : x∈W.X
  hy : y∈W.X
  ne : x≠y
  dx : W.degree B x=1
  dy : W.degree B y=1
  mid : ∀ u∈W.X, u≠x → u≠y → W.degree B u = 0 ∨ W.degree B u = 2

variable {W} {B D : List Nat} {x y z v e : Nat}

theorem flipEdge (ea : e∈W.A) (hx : x∈W.X) (xi : W.I e x) :
    ∃ z∈W.X, z≠x ∧ ∀ v∈W.X, W.I e v ↔ v=x ∨ v=z := by
  obtain ⟨u,hu,w,hw,ne,j⟩ := W.two e ea
  rcases (j x hx).mp xi with rfl|rfl
  · exact ⟨w,hw,ne.symm,j⟩
  · exact ⟨u,hu,ne,fun v hv => (j v hv).trans or_comm⟩

theorem degreePos (h : e∈B) (j : W.I e v) :
    0<W.degree B v := by
  unfold degree
  rw [hitAtom e h]
  simp [one,j]
  omega

theorem eraseDegree (h : e∈B) (j : W.I e v) :
    W.degree B v = 1 + W.degree (B.erase e) v := by
  unfold degree
  rw [hitAtom e h]
  simp [one,j]

theorem eraseOther (h : e∈B) (j : ¬W.I e v) :
    W.degree B v = W.degree (B.erase e) v := by
  unfold degree
  rw [hitAtom e h]
  simp [one,j]

theorem subsetDegree (s : D⊆B) (d : D.Nodup) (W : Net) (u : Nat) :
    W.degree D u ≤ W.degree B u := by
  apply (ndPick _ d).length_le_of_subset
  intro x hx
  exact memPick.mpr ⟨s (memPick.mp hx).1,(memPick.mp hx).2⟩

theorem segment.rev (p : W.segment B x y) : W.segment B y x :=
  ⟨p.sub,p.nd,p.forest,p.hy,p.hx,p.ne.symm,p.dy,p.dx,fun u hu a b => p.mid u hu b a⟩

theorem segment.unique (p : W.segment B x y) (q : W.segment B x z) : y=z := by
  by_cases j : y=z
  · exact j
  · have h := q.mid y p.hy p.ne.symm j
    have a := p.dy
    omega

theorem segment.start (p : W.segment B x y) : ∃e∈B, W.I e x :=
  memberPick (show 0<W.degree B x by rw [p.dx]; decide)

theorem segment.headOnly (p : W.segment B x y) (h : e∈B) (i : W.I e x) :
    ∀ f∈B.erase e, ¬W.I f x := by
  intro f hf j
  have z := degreePos hf j
  have u := eraseDegree h i
  have l := p.dx
  omega

theorem segment.pair (p : W.segment B x y) (h : e∈B) (i : W.I e x)
    (j : W.I e y) : B.length=1 := by
  by_cases u : B.erase e = []
  · have t := (List.perm_cons_erase h).length_eq
    rw [u] at t
    exact t
  obtain ⟨v,hv,m⟩ := p.forest _ (fun _ k => List.mem_of_mem_erase k) (p.nd.erase _) u
  by_cases vx : v=x
  · subst v
    have t := eraseDegree h i
    have b := p.dx
    omega
  by_cases vy : v=y
  · subst v
    have t := eraseDegree h j
    have b := p.dy
    omega
  obtain ⟨z,hz,_,t⟩ := flipEdge (p.sub h) p.hx i
  have yz := ((t y p.hy).mp j).resolve_left p.ne.symm
  have a : ¬W.I e v := fun b => ((t v hv).mp b).elim vx (fun e => vy (e.trans yz.symm))
  have l := eraseOther h a
  have d := p.mid v hv vx vy
  omega

theorem segment.peel (p : W.segment B x y) (h : e∈B) (i : W.I e x)
    (hz : z∈W.X) (zx : z≠x) (j : ∀v∈W.X,W.I e v ↔ v=x ∨ v=z)
    (l : 1<B.length) : W.segment (B.erase e) z y := by
  have zi := (j z hz).mpr (Or.inr rfl)
  have zy : z≠y := fun g => Nat.ne_of_gt l (p.pair h i (g ▸ zi))
  have ny : ¬W.I e y := fun t => ((j y p.hy).mp t).elim p.ne.symm zy.symm
  refine ⟨fun _ a => p.sub (List.mem_of_mem_erase a),p.nd.erase _,
    fun D sub => p.forest D (fun _ a => List.mem_of_mem_erase (sub a)),hz,p.hy,zy,?_,
    (eraseOther h ny).symm.trans p.dy,?_⟩
  · have d := p.mid z hz zx zy
    have b := eraseDegree h zi
    omega
  · intro u hu uz uy
    by_cases ux : u=x
    · subst u
      have b := eraseDegree h i
      have a := p.dx
      left
      omega
    rw [←eraseOther h (show ¬W.I e u from fun t => ((j u hu).mp t).elim ux uz)]
    exact p.mid u hu ux uy

end Net
end
end Even
