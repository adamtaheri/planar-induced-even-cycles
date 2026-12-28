import FiveMinor

/- The full linear-forest conclusion via a maximal simple path. This is
   stronger than merely excluding a monochromatic cycle of the target length. -/
namespace Even.Core
open Classical
noncomputable section

def path (G : Core) : List Nat → Prop
  | [] => True
  | [_] => True
  | x::y::p => G.adj x y ∧ G.path (y::p)

def linear (G : Core) (V : List Nat) :=
  ∀ i∈G.U,
    (∀ x∈G.cell V i, (G.caught V i x).length ≤ 2) ∧
    (∀ S : List Nat, S ⊆ G.cell V i → S.Nodup → S≠[] → ∃ x∈S, G.into S x ≤ 1)

variable {G : Core} {V : List Nat} {i x y : Nat}

theorem maximalPath (G : Core) (S : List Nat) (nonempty : S≠[]) :
    ∃ x P, x::P ⊆ S ∧ (x::P).Nodup ∧ G.path (x::P) ∧
      ∀ y∈S, G.adj x y → y∈x::P := by
  suffices ∀ k, ∀ x P, x::P ⊆ S → (x::P).Nodup → G.path (x::P) →
      S.length ≤ (x::P).length+k →
      ∃ z Q, z::Q ⊆ S ∧ (z::Q).Nodup ∧ G.path (z::Q) ∧
        ∀ y∈S, G.adj z y → y∈z::Q by
    cases S with
    | nil => contradiction
    | cons a t =>
      exact this (a::t).length a [] (by simp) (by simp) True.intro (by simp)
  intro k
  induction k with
  | zero =>
    intro x P s d p l
    exact ⟨x,P,s,d,p,fun _ h _ => full d s (by omega) h⟩
  | succ k ih =>
    intro x P s d p l
    by_cases can : ∃ y∈S, G.adj x y ∧ y∉x::P
    · obtain ⟨y,hy,e,n⟩ := can
      have sub : y::x::P ⊆ S := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact hy
        · exact s h
      exact ih y (x::P) sub (List.nodup_cons.mpr ⟨n,d⟩) ⟨G.sym e,p⟩
        (by simp only [List.length_cons] at l ⊢; omega)
    · refine ⟨x,P,s,d,p,?_⟩
      intro y hy e
      by_cases g : y∈x::P
      · exact g
      · exact False.elim (can ⟨y,hy,e,g⟩)

theorem pathLinked {P : List Nat} (path : G.path (x::P)) :
    G.linked (fun y => y∈x::P) := by
  apply linkedFrom x
  intro p px step
  induction P generalizing x with
  | nil =>
    intro z hz
    exact (List.mem_singleton.mp hz).symm ▸ px
  | cons a t ih =>
    have pa := step x (by simp) px a (by simp) path.1
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact px
    · exact ih path.2 pa (fun u hu pu v hv =>
        step u (List.mem_cons_of_mem _ hu) pu v (List.mem_cons_of_mem _ hv)) z h

theorem classLeaf (k5 : G.noFive) (tour : G.Tour) (f : G.filled V)
    (hi : i∈G.U) (S : List Nat) (sub : S ⊆ G.cell V i) (d : S.Nodup) (ne : S≠[]) :
    ∃ x∈S, G.into S x ≤ 1 := by
  obtain ⟨x,P,ps,pd,route,lock⟩ := G.maximalPath S ne
  have xs : x∈S := ps (by simp)
  refine ⟨x,xs,?_⟩
  by_cases ok : G.into S x ≤ 1
  · exact ok
  exfalso
  have hit : ∀ y, ∃ z∈S, G.adj x z ∧ z≠y := by
    intro y
    by_cases h : ∃ z∈S, G.adj x z ∧ z≠y
    · exact h
    have s : pick S (G.adj x) ⊆ [y] := by
      intro u hu
      obtain ⟨uS,e⟩ := memPick.mp hu
      by_cases eq : u=y
      · exact List.mem_singleton.mpr eq
      · exact False.elim (h ⟨u,uS,e,eq⟩)
    exact False.elim (ok ((ndPick _ d).length_le_of_subset s))
  cases P with
  | nil =>
    obtain ⟨z,sz,e,n⟩ := hit x
    exact n (List.mem_singleton.mp (lock z sz e))
  | cons y T =>
    obtain ⟨z,sz,e,n⟩ := hit y
    have zx : z≠x := fun eq => G.ir (eq ▸ e)
    have zt : z∈T := by
      have a := lock z sz e
      simp only [List.mem_cons] at a
      exact (a.resolve_left zx).resolve_left n
    cases T with
    | nil => simp at zt
    | cons b t =>
      let R := fun u => u∈b::t
      have rs : ∀ u, R u → u∈S := fun _ hu => ps (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
      have ys : y∈S := ps (by simp)
      have atI : ∀ u∈S, G.inClass i u := fun _ hu => (memPick.mp (sub hu)).2
      have first : ∀ u∈S, G.adj i u := by
        intro u hu
        exact G.sym (((G.exactPair (atI _ hu).1 hi).mp (atI _ hu).2 _ hi).mpr (Or.inl rfl))
      have second : ∀ u∈S, G.adj u (G.nxt i) := by
        intro u hu
        exact ((G.exactPair (atI _ hu).1 hi).mp (atI _ hu).2 _ (G.step hi)).mpr (Or.inr rfl)
      have dis : ∀ u∈S, ¬G.outside V i u := by
        intro u hu ou
        rcases ou with h|h
        · exact (atI _ hu).1 h.1
        · exact h.2.2 (atI _ hu).2
      have out : G.outside V i (G.nxt i) := Or.inl ⟨G.step hi,G.move hi⟩
      obtain ⟨w,wv,wu,lw⟩ := f (G.prv i) (G.back hi)
      have ow : G.outside V i w := Or.inr ⟨wv,⟨wu,lw.symm ▸ G.back hi⟩,
        fun he => G.turn hi (lw.symm.trans he)⟩
      have iw : G.adj i w :=
        G.sym (((G.exactPair wu (G.back hi)).mp lw i hi).mpr (Or.inr (G.invert hi).symm))
      apply k5 i x y (first _ xs) route.1 (G.sym (first _ ys)) R (G.outside V i)
        (pathLinked route.2.2) (outsideLinked tour f hi)
      · intro u ru
        have h1 := List.nodup_cons.mp pd
        have h2 := List.nodup_cons.mp h1.2
        exact ⟨fun g => (atI _ (rs _ ru)).1 (g.symm ▸ hi),
          fun g => h1.1 (List.mem_cons_of_mem _ (g ▸ ru)),
          fun g => h2.1 (g ▸ ru),dis _ (rs _ ru)⟩
      · intro u ou
        refine ⟨?_,fun g => dis x xs (g ▸ ou),fun g => dis y ys (g ▸ ou)⟩
        rcases ou with j|j
        · exact j.2
        · exact fun g => j.2.1.1 (g.symm ▸ hi)
      · exact ⟨z,zt,first z sz⟩
      · exact ⟨z,zt,e⟩
      · exact ⟨b,by simp [R],route.2.1⟩
      · exact ⟨w,ow,iw⟩
      · exact ⟨_,out,second _ xs⟩
      · exact ⟨_,out,second _ ys⟩
      · exact ⟨z,zt,_,out,second z sz⟩

theorem forests (d : V.Nodup) (k3 : G.noShortMinor) (k5 : G.noFive)
    (t : G.Tour) (f : G.filled V) : G.linear V := by
  intro i hi
  exact ⟨fun _ hx => k3.perClass d hi (memPick.mp hx).2.1,classLeaf k5 t f hi⟩

theorem linear.mixed {C : List Nat} (lin : G.linear V) (sub : C ⊆ V) (c : G.Cycle C) :
    G.mixed C := by
  intro i hi mono
  have sub' : C ⊆ G.cell V i := fun {_} hx => memPick.mpr ⟨sub hx,mono _ hx⟩
  have ne : C≠[] := by
    intro h
    have l := c.len
    have z := G.size
    rw [h,List.length_nil] at l
    omega
  obtain ⟨x,hx,q⟩ := (lin _ hi).2 C sub' c.nd ne
  rw [c.degree x hx] at q
  omega
end
end Even.Core
