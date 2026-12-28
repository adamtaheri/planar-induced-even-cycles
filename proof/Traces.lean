import NextStep
namespace Even
open Classical
noncomputable section


/- An ordered heavy path. Recording incidence in the surviving set makes
it impossible to return to a vertex removed at a previous step. -/
theorem NearN.drop {R b a p : Nat} (t : NearN R b p) (s : a≤b) :
    NearN R a p := by
  by_cases j : 0<R
  · have h : 1*(b-a) ≤ R*(b-a) := Nat.mul_le_mul_right _ j
    rw [Nat.one_mul,Nat.mul_sub] at h
    have g := Nat.mul_le_mul_left R s
    unfold NearN at *
    omega
  · unfold NearN
    simp [show R=0 by omega]

theorem orderImage {k : Nat} (o : Order k) {f : Nat → Nat}
    (inj : ∀x∈o.U, ∀y∈o.U, f x=f y → x=y) :
    ∃ p : Order k, p.U=o.U.map f ∧ ∀x∈o.U, p.nxt (f x)=f (o.nxt x) := by
  let U := o.U.map f
  let g := fun z => if h : ∃ i∈o.U, f i=z then h.choose else 0
  have inv : ∀ i∈o.U, g (f i)=i := by
    intro i hi
    have q : ∃j∈o.U, f j=f i := ⟨i,hi,rfl⟩
    unfold g
    rw [dite_eq_left q]
    exact inj _ q.choose_spec.1 _ hi q.choose_spec.2
  let n := fun u => f (o.nxt (g u))
  let r := fun u => f (o.prv (g u))
  have a : ∀ i∈o.U, n (f i)=f (o.nxt i) := fun i hi => by unfold n; rw [inv _ hi]
  have b : ∀ i∈o.U, r (f i)=f (o.prv i) := fun i hi => by unfold r; rw [inv _ hi]
  refine ⟨⟨U,ndMap o.nd inj,by rw [List.length_map,o.len],n,r,?_,?_,?_,?_,?_,?_,?_⟩,rfl,a⟩
  · intro x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,o.step h,(a _ h).symm⟩
  · intro x hx e
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    exact o.move h (inj _ (o.step h) _ h ((a _ h).symm.trans e))
  · intro x hx e
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    rw [a _ h,a _ (o.step h)] at e
    exact o.noDigon h (inj _ (o.step (o.step h)) _ h e)
  · intro x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,o.back h,(b _ h).symm⟩
  · intro x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    rw [b _ h,a _ (o.back h),o.invert h]
  · intro x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    rw [a _ h,b _ (o.step h),o.inverse _ h]
  · intro p init step y hy
    obtain ⟨x,hx,px⟩ := init
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    apply o.orbit (fun i => p (f i)) ⟨i,hi,px⟩ _ j hj
    intro v hv pv
    rw [←a v hv]
    exact step _ (List.mem_map.mpr ⟨v,hv,rfl⟩) pv

namespace Net
variable (W : Net)
def trace (S : List Nat) (T a h x y : Nat) :=
  ∃ f : Nat → Nat, f 0=x ∧ f h=y ∧
    (∀ i≤h, f i∈W.X ∧ ∃e∈S,W.I e (f i)) ∧
    (∀ i≤h,∀ j≤h,f i=f j → i=j) ∧
    (∀ i<h, NearN T a (W.weight W.A (f i) (f (i+1))))

variable {W} {S : List Nat} {T a b x y z h k : Nat}

theorem trace.cons (t : W.trace (W.without S x) T b h z y) (lo : a≤b)
    (d : S.Nodup) (sub : S⊆W.A) (hx : x∈W.X)
    (j : NearN T a (W.weight S x z)) (pos : 0<W.weight S x z) :
    W.trace S T a (h+1) x y := by
  obtain ⟨f,l,r,act,inj,edge⟩ := t
  let g : Nat → Nat := fun i => Nat.casesOn i x f
  have dis : ∀ i≤h, f i≠x := by
    intro i hi eq
    obtain ⟨u,e,o,p⟩ := act i hi
    exact (memPick.mp o).2 (eq ▸ p)
  obtain ⟨e,es,i,m⟩ := memberPick pos
  refine ⟨g,rfl,r,?_,?_,?_⟩
  · intro q hq
    cases q with
    | zero => exact ⟨hx,e,es,i⟩
    | succ u =>
      obtain ⟨v,j,k,b⟩ := act u (by omega)
      exact ⟨v,j,(memPick.mp k).1,b⟩
  · intro u hu v hv eq
    cases u with
    | zero =>
      cases v with
      | zero => rfl
      | succ v => exact False.elim (dis v (by omega) eq.symm)
    | succ u =>
      cases v with
      | zero => exact False.elim (dis u (by omega) eq)
      | succ v => exact congrArg Nat.succ (inj u (by omega) v (by omega) eq)
  · intro q hq
    cases q with
    | zero =>
      change NearN T a (W.weight W.A x (f 0))
      rw [l]
      exact j.raise (weightMono d sub _ _ _)
    | succ i => exact (edge i (by omega)).drop lo

theorem trace.close (t : W.trace S T a (k-1) x y) (k3 : 3≤k)
    (back : NearN T a (W.weight W.A x y)) :
    ∃o : Order k, o.U⊆W.X ∧ ∀i∈o.U, NearN T a (W.weight W.A i (o.nxt i)) := by
  obtain ⟨f,l,r,act,inj,edge⟩ := t
  let q := Bands.circle k k3
  have mem : ∀i∈q.U,i<k := fun _ h => List.mem_range.mp h
  obtain ⟨o,eq,u⟩ := orderImage q (f:=f)
    (fun i hi j hj => inj i (by have := mem i hi;omega) j (by have := mem j hj;omega))
  refine ⟨o,?_,?_⟩
  · intro v hv
    rw [eq] at hv
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hv
    exact (act i (by have := mem i m;omega)).1
  · intro v hv
    rw [eq] at hv
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hv
    have j := mem i m
    rw [u i m]
    change NearN T a (W.weight W.A (f i) (f (Bands.succK k i)))
    unfold Bands.succK
    split
    · exact edge i (by omega)
    · rw [show i=k-1 by omega,l,r]
      have e : W.weight W.A y x=W.weight W.A x y := by
        unfold weight
        rw [show (fun b => W.I b y ∧ W.I b x)=(fun b => W.I b x ∧ W.I b y) from
          funext fun _ => propext and_comm]
      rw [e]
      exact back

end Net
end
end Even
