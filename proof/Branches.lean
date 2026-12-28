import Host
namespace Even.Host
open Classical
noncomputable section


/- Branch-set models of finite graph minors. Pattern vertices are the natural
numbers below n. The edge predicate only needs to be evaluated on this range.
Extra edges between branches are permitted. -/
abbrev Bag := Nat → Prop
def separated (S T : Bag) := ∀ x, S x → T x → False
def connected (H : Host) (S : Bag) :=
  ∀ p : Nat → Prop, (∃ x, S x ∧ p x) →
    (∀ x, S x → p x → ∀ y, S y → H.adj x y → p y) → ∀ x, S x → p x
structure branch (H : Host) (S : Bag) : Prop where
  live : ∃ x, S x
  inside : ∀ x, S x → x∈H.V
  conn : H.connected S

def touches (H : Host) (S T : Bag) :=
  ∃ x, S x ∧ ∃ y, T y ∧ H.adj x y

structure modelOf (H : Host) (n : Nat) (R : Nat → Nat → Prop) (B : Nat → Bag) : Prop where
  ok : ∀ i, i<n → H.branch (B i)
  sep : ∀ i, i<n → ∀ j, j<n → i≠j → separated (B i) (B j)
  edge : ∀ i, i<n → ∀ j, j<n → R i j → H.touches (B i) (B j)

def hasMinor (H : Host) (n : Nat) (R : Nat → Nat → Prop) := ∃ B, H.modelOf n R B
def across (i j : Nat) := (i<3 ∧ 3≤j) ∨ (j<3 ∧ 3≤i)
/-- Wagner's forbidden-minor characterization. The equivalence to embeddings
is a classical theorem outside this development. -/
def planar (H : Host) :=
  ¬H.hasMinor 5 (fun i j => i≠j) ∧ ¬H.hasMinor 6 across

def point (x : Nat) : Bag := fun y => y=x
def merge (S T : Bag) : Bag := fun x => S x ∨ T x

variable {H : Host} {S T U : Bag} {x y : Nat}
theorem separated.rev (s : separated S T) : separated T S := fun x a b => s x b a
theorem separated.ne (s : separated S T) (b : H.branch S) : S≠T := by
  rintro rfl
  obtain ⟨x,h⟩ := b.live
  exact s x h h

theorem touches.rev (e : H.touches S T) : H.touches T S := by
  obtain ⟨a,h,b,g,q⟩ := e
  exact ⟨b,g,a,h,H.sym q⟩

theorem branchOfAdj (c : H.connected S) (a : S x) (e : H.adj x y) : H.branch S :=
  ⟨⟨x,a⟩,c _ ⟨x,a,H.closed _ _ e⟩ (fun _ _ _ _ _ g => H.closed _ _ (H.sym g)),c⟩

theorem pointBranch (a : x∈H.V) : H.branch (point x) := by
  refine ⟨⟨x,rfl⟩,?_,?_⟩
  · rintro _ (rfl : _=x)
    exact a
  · intro p h _ z hz
    obtain ⟨v,hv,pv⟩ := h
    exact (show v=z from Eq.trans hv (Eq.symm hz)) ▸ pv

theorem pointApart (h : x≠y) : separated (point x) (point y) :=
  fun _ a b => h (Eq.trans (Eq.symm a) b)
theorem pointTouch (e : H.adj x y) : H.touches (point x) (point y) :=
  ⟨x,rfl,y,rfl,e⟩

theorem touches.mergeLeft : H.touches (merge S T) U ↔ H.touches S U ∨ H.touches T U := by
  constructor
  · rintro ⟨a,h|h,g⟩
    · exact Or.inl ⟨a,h,g⟩
    · exact Or.inr ⟨a,h,g⟩
  · rintro (⟨a,h,g⟩|⟨a,h,g⟩)
    · exact ⟨a,Or.inl h,g⟩
    · exact ⟨a,Or.inr h,g⟩

theorem branch.join (a : H.branch S) (b : H.branch T) (e : H.touches S T) :
    H.branch (merge S T) := by
  obtain ⟨x,hx,y,hy,g⟩ := e
  refine ⟨⟨x,Or.inl hx⟩,fun z hz => Or.elim hz (a.inside z) (b.inside z),?_⟩
  intro p seed step z hz
  have s : (∃ u, S u ∧ p u) → ∀ u, S u → p u :=
    fun r => a.conn p r (fun i hi pi j hj => step i (Or.inl hi) pi j (Or.inl hj))
  have t : (∃ u, T u ∧ p u) → ∀ u, T u → p u :=
    fun r => b.conn p r (fun i hi pi j hj => step i (Or.inr hi) pi j (Or.inr hj))
  have px : p x := by
    obtain ⟨v,hv,pv⟩ := seed
    rcases hv with sv|tv
    · exact s ⟨v,sv,pv⟩ x hx
    · exact step y (Or.inr hy) (t ⟨v,tv,pv⟩ y hy) x (Or.inl hx) (H.sym g)
  exact Or.elim hz (s ⟨x,hx,px⟩ z)
    (t ⟨y,hy,step x (Or.inl hx) px y (Or.inr hy) g⟩ z)

end
end Even.Host
