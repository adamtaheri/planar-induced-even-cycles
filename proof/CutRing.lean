import Segment
namespace Even.Net
open Classical
noncomputable section


/- Deleting one atom of a ring leaves an ordinary simple path between its
old endpoints, disjoint from the entire parallel family of that atom. -/
variable {W : Net} {x y z e k : Nat} {B Y S D : List Nat}

theorem ring.full (r : W.ring k B Y) (d : D.Nodup) (s : D⊆B) (a : D≠[])
    (closed : ∀v∈W.X, W.degree D v ≠ 1) : B⊆D := by
  let p := fun v => ∃ f∈D, W.I f v
  have all : ∀ v∈Y, p v → ∀ e∈B, W.I e v → e∈D := by
    intro v hv age j hj i
    obtain ⟨f,hf,fi⟩ := age
    have non := degreePos hf fi
    have two : W.degree B v=2 := r.two v hv
    have n := closed v (r.y hv)
    have sub : pick D (fun e => W.I e v) ⊆ pick B (fun e => W.I e v) := by
      intro e he
      exact memPick.mpr ⟨s (memPick.mp he).1,(memPick.mp he).2⟩
    have l : W.degree B v ≤ W.degree D v := by omega
    exact (memPick.mp (Even.full (ndPick _ d) sub l (memPick.mpr ⟨hj,i⟩))).1
  have init : ∃x∈Y,p x := by
    obtain ⟨f,hf⟩ : ∃f, f∈D := by cases D with
      | nil => contradiction
      | cons j t => exact ⟨j,by simp⟩
    obtain ⟨x,hx,y,hy,ne,m⟩ := W.two f (r.b (s hf))
    have i := (m x hx).mpr (Or.inl rfl)
    exact ⟨x,r.supports f (s hf) x hx i,f,hf,i⟩
  have reach := r.connected p init (fun u hu h f hf i v _ j => ⟨f,all u hu h f hf i,j⟩)
  intro f hf
  obtain ⟨x,hx,y,hy,ne,m⟩ := W.two f (r.b hf)
  have i := (m x hx).mpr (Or.inl rfl)
  have t := r.supports f hf x hx i
  exact all x t (reach x t) f hf i

theorem ring.cut (r : W.ring k B Y) (eb : e∈B) (hx : x∈W.X)
    (hy : y∈W.X) (ne : x≠y) (i : W.I e x) (j : W.I e y) :
    W.segment (B.erase e) x y := by
  have xv := r.supports _ eb _ hx i
  have yv := r.supports _ eb _ hy j
  have dx : W.degree B x=2 := r.two x xv
  have dy : W.degree B y=2 := r.two y yv
  refine ⟨fun _ h => r.b (List.mem_of_mem_erase h),r.ndB.erase _,?_,hx,hy,ne,?_,?_,?_⟩
  · intro D sub d a
    by_cases good : ∃v∈W.X,W.degree D v=1
    · exact good
    have full := r.full d (fun _ h => List.mem_of_mem_erase (sub h)) a
      (fun v hv g => good ⟨v,hv,g⟩)
    exact False.elim (r.ndB.not_mem_erase (sub (full eb)))
  · have u := eraseDegree eb i
    omega
  · have u := eraseDegree eb j
    omega
  · intro v hv vx vy
    obtain ⟨z,hz,n,b⟩ := flipEdge (r.b eb) hx i
    have yz := ((b y hy).mp j).resolve_left ne.symm
    have n : ¬W.I e v := fun g =>
      ((b v hv).mp g).elim vx (fun q => vy (q.trans yz.symm))
    rw [←eraseOther eb n]
    by_cases h : v∈Y
    · exact Or.inr (r.two v h)
    · left
      by_cases a : W.degree B v=0
      · exact a
      obtain ⟨f,hf,u⟩ := memberPick (show 0<(pick B (fun f => W.I f v)).length from Nat.pos_of_ne_zero a)
      exact False.elim (h (r.supports _ hf _ hv u))

def weight (W : Net) (S : List Nat) (x y : Nat) :=
  (pick S (fun e => W.I e x ∧ W.I e y)).length
def skip (W : Net) (S : List Nat) (x y : Nat) :=
  pick S (fun e => ¬(W.I e x ∧ W.I e y))
def bounded (W : Net) (S : List Nat) (a : Nat) :=
  ∀ x∈W.X, ∀ y∈W.X, x≠y → W.weight S x y ≤ a

theorem weightMono (d : D.Nodup) (s : D⊆S) (W : Net) (x y : Nat) :
    W.weight D x y ≤ W.weight S x y := by
  apply (ndPick _ d).length_le_of_subset
  intro e he
  exact memPick.mpr ⟨s (memPick.mp he).1,(memPick.mp he).2⟩

theorem bounded.mono {a : Nat} (b : W.bounded S a) (d : D.Nodup) (s : D⊆S) :
    W.bounded D a :=
  fun i hi j hj n => Nat.le_trans (weightMono d s _ _ _) (b i hi j hj n)

theorem ring.omitBlock (r : W.ring k B Y) (sub : B⊆S) (k3 : 3≤k)
    (eb : e∈B) (hx : x∈W.X) (hy : y∈W.X) (ne : x≠y) (i : W.I e x) (j : W.I e y) :
    B.erase e ⊆ W.skip S x y := by
  have p := r.cut eb hx hy ne i j
  have l := (List.perm_cons_erase eb).length_eq
  rw [List.length_cons,r.lenB] at l
  intro f hf
  exact memPick.mpr ⟨sub (List.mem_of_mem_erase hf),fun h =>
    Nat.ne_of_gt (by omega) (p.pair hf h.1 h.2)⟩

theorem segment.reorder (p : W.segment B x y) (eq : B.Perm D) : W.segment D x y := by
  have de : ∀ u, W.degree D u = W.degree B u := fun u => (eq.symm.filter _).length_eq
  refine ⟨fun _ h => p.sub (eq.symm.subset h),eq.nodup_iff.mp p.nd,
    fun A sub => p.forest A (fun _ h => eq.symm.subset (sub h)),p.hx,p.hy,p.ne,
    (de _).trans p.dx,(de _).trans p.dy,?_⟩
  intro v hv a b
  rw [de]
  exact p.mid _ hv a b

end
end Even.Net
