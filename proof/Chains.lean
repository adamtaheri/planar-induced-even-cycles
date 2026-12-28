import CutRing
namespace Even
open Classical
noncomputable section


/- Enumerate paths by their edge subsets. A target predicate permits
open-ended and fixed-ended counts to use the same deletion argument. -/
theorem supportsPick {S D : List Nat} (d : S.Nodup) (n : D.Nodup) (sub : D⊆S) :
    D.Perm (pick S (supp D)) := by
  apply (List.perm_ext_iff_of_nodup n (ndPick _ d)).mpr
  exact fun x => ⟨fun h => memPick.mpr ⟨sub h,h⟩,fun h => (memPick.mp h).2⟩

theorem suppPerm {S D : List Nat} (e : S.Perm D) : supp S = supp D :=
  funext fun _ => propext e.mem_iff

theorem flattened {α β : Type} (s : List α) (f : α → List β) :
    (s.flatMap f).length = total s (fun e => (f e).length) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.flatMap_cons,List.length_append,ih,totalCons]

namespace Net
variable (W : Net)
def fromX (S : List Nat) (x : Nat) := pick S (fun e => W.I e x)
def without (S : List Nat) (x : Nat) := pick S (fun e => ¬W.I e x)

def tip (x e : Nat) :=
  if h : ∃ z∈W.X, z≠x ∧ ∀v∈W.X, W.I e v ↔ v=x ∨ v=z then h.choose else x

def paths (S : List Nat) (h x : Nat) (g : Nat → Prop) :=
  pick (powers S) (fun B => B.length=h ∧ ∃ y, g y ∧ W.segment B x y)
def fixed (S : List Nat) (h x y : Nat) := W.paths S h x (fun z => z=y)
def free (S : List Nat) (h x : Nat) := W.paths S h x (fun _ => True)

variable {W} {S B D : List Nat} {x e v y z h : Nat} {g : Nat → Prop}

theorem tipOk (sub : S⊆W.A) (hx : x∈W.X) (he : e∈W.fromX S x) :
    W.tip x e ∈ W.X ∧ W.tip x e ≠ x ∧
    ∀ v∈W.X, W.I e v ↔ v=x ∨ v=W.tip x e := by
  have m := flipEdge (sub (memPick.mp he).1) hx (memPick.mp he).2
  unfold tip
  rw [dite_eq_left m]
  exact m.choose_spec

theorem pathsMem (u : B∈W.paths S h x g) :
    B⊆S ∧ B.length=h ∧ ∃ y, g y ∧ W.segment B x y :=
  ⟨powerSub (memPick.mp u).1,(memPick.mp u).2⟩

theorem fixedMem (u : B∈W.fixed S h x y) : B⊆S ∧ B.length=h ∧ W.segment B x y := by
  obtain ⟨a,b,z,rfl,t⟩ := pathsMem u
  exact ⟨a,b,t⟩

theorem pathsCover (d : S.Nodup) (p : W.segment D x y) (a : D⊆S)
    (l : D.length=h) (j : g y) :
    ∃ B∈W.paths S h x g, D.Perm B := by
  have u := supportsPick d p.nd a
  exact ⟨_,memPick.mpr ⟨powerPick S _,u.length_eq.symm.trans l,y,j,p.reorder u⟩,u⟩

theorem pathNd (W : Net) (d : S.Nodup) (h x : Nat) (g : Nat → Prop) :
    distinctSets (W.paths S h x g) := Core.subCatalog (powerSupports d)

theorem fixedDisjoint (W : Net) (S : List Nat) (h x u v : Nat) (ne : u≠v) :
    (W.fixed S h u x).length + (W.fixed S h v x).length ≤ (W.free S h x).length := by
  let j := fun a (B : List Nat) => B.length=h ∧ ∃ y, y=x ∧ W.segment B a y
  let k := fun (B : List Nat) => B.length=h ∧ ∃ y, True ∧ W.segment B x y
  have b : ∀ B∈powers S, one (j u B)+one (j v B)≤one (k B) := by
    intro B _
    by_cases q : j u B
    · have t : k B := by
        obtain ⟨l,y,rfl,p⟩ := q
        exact ⟨l,u,True.intro,p.rev⟩
      have n : ¬j v B := by
        obtain ⟨l,y,rfl,p⟩ := q
        rintro ⟨_,z,rfl,r⟩
        exact ne (p.rev.unique r.rev)
      simp [one,q,t,n]
    by_cases r : j v B
    · have t : k B := by
        obtain ⟨l,y,rfl,p⟩ := r
        exact ⟨l,v,True.intro,p.rev⟩
      simp [one,r,t,q]
    · simp [one,q,r]
  have m := totalMono b
  rw [totalAdd,totalPick,totalPick,totalPick] at m
  exact m

theorem fixedFree (W : Net) (S : List Nat) (h x y : Nat) :
    (W.fixed S h x y).length ≤ (W.free S h y).length := by
  let j := fun (B : List Nat) => B.length=h ∧ ∃ z, z=y ∧ W.segment B x z
  let k := fun (B : List Nat) => B.length=h ∧ ∃ z, True ∧ W.segment B y z
  have b : ∀ B∈powers S, one (j B)≤one (k B) := by
    intro B _
    by_cases q : j B
    · have t : k B := by
        obtain ⟨l,z,rfl,p⟩ := q
        exact ⟨l,x,True.intro,p.rev⟩
      simp [one,q,t]
    · simp [one,q]
  have m := totalMono b
  rw [totalPick,totalPick] at m
  exact m

theorem segment.headTail (p : W.segment B x y) (s : B⊆S)
    (u : S⊆W.A) (l : 1<B.length) :
    ∃ e∈W.fromX S x, e∈B ∧ B.erase e ⊆ W.without S x ∧
      W.segment (B.erase e) (W.tip x e) y := by
  obtain ⟨e,eb,ex⟩ := p.start
  have head : e∈W.fromX S x := memPick.mpr ⟨s eb,ex⟩
  obtain ⟨t,n,a⟩ := tipOk u p.hx head
  exact ⟨e,head,eb,fun _ j => memPick.mpr ⟨s (List.mem_of_mem_erase j),p.headOnly eb ex _ j⟩,
    p.peel eb ex t n a l⟩

end Net
end
end Even
