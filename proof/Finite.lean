import Std
/- Finite counting with duplicate-free lists. No external library. -/
namespace Even
open Classical
noncomputable section
variable {α β : Type}

def pick (s : List α) (p : α → Prop) := s.filter fun x => decide (p x)
def total (s : List α) (f : α → Nat) := (s.map f).sum
def one (p : Prop) := if p then 1 else 0

@[simp] theorem memPick {s : List α} {p : α → Prop} {a : α} :
    a ∈ pick s p ↔ a ∈ s ∧ p a := by simp [pick]

theorem ndPick {s : List α} (p : α → Prop) (h : s.Nodup) : (pick s p).Nodup :=
  h.sublist List.filter_sublist

theorem memberPick {s : List α} {p : α → Prop} (h : 0 < (pick s p).length) :
    ∃ a ∈ s, p a := by
  have e : pick s p ≠ [] := List.length_pos_iff.mp h
  match he : pick s p with
  | [] => exact False.elim (e he)
  | a::_ => exact ⟨a, memPick.mp (by rw [he]; simp)⟩

theorem missLength {s t : List α} (d : s.Nodup) (h : s ⊆ t)
    {x : α} (hx : x ∈ t) (m : x ∉ s) : s.length < t.length := by
  have h1 : (x::s).Nodup := List.nodup_cons.mpr ⟨m,d⟩
  have h2 : x::s ⊆ t := by
    intro a ha
    rcases List.mem_cons.mp ha with e|e
    · exact e.symm ▸ hx
    · exact h e
  exact h1.length_le_of_subset h2

theorem full {s t : List α} (d : s.Nodup) (h : s ⊆ t) (hl : t.length ≤ s.length) :
    t ⊆ s := by
  intro a ha
  by_cases e : a ∈ s
  · exact e
  · exact False.elim (Nat.not_lt.mpr hl (missLength d h ha e))

theorem missUnique {s t : List α} (d : s.Nodup) (h : s ⊆ t)
    (hl : t.length ≤ s.length + 1) {a b : α}
    (ha : a ∈ t) (hb : b ∈ t) (ma : a ∉ s) (mb : b ∉ s) : a=b := by
  have hs : (a::s).Nodup := List.nodup_cons.mpr ⟨ma,d⟩
  have hsub : a::s ⊆ t := by
    intro u hu
    rcases List.mem_cons.mp hu with e|e
    · exact e.symm ▸ ha
    · exact h e
  exact ((List.mem_cons.mp (full hs hsub hl hb)).resolve_right mb).symm

theorem ndMap {s : List α} {f : α → β} (d : s.Nodup)
    (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : (s.map f).Nodup := by
  unfold List.Nodup at *
  apply List.pairwise_map.mpr
  exact d.imp_of_mem fun hx hy ne e => ne (inj _ hx _ hy e)

@[simp] theorem totalNil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem totalCons (a : α) (s : List α) (f : α → Nat) :
  total (a::s) f = f a + total s f := rfl

theorem totalAdd (s : List α) (f g : α → Nat) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons a t ih => simp only [totalCons,ih]; omega

theorem totalConst (s : List α) (i : Nat) : total s (fun _ => i) = i*s.length := by
  induction s with
  | nil => simp
  | cons a t ih => simp only [totalCons,ih,List.length_cons,Nat.mul_succ]; omega

theorem totalMono {s : List α} {f g : α → Nat}
    (p : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    apply Nat.add_le_add (p a (by simp))
    exact ih fun x hx => p x (by simp [hx])

theorem totalEq {s : List α} {f g : α → Nat}
    (p : ∀ x ∈ s, f x = g x) : total s f = total s g :=
  Nat.le_antisymm (totalMono fun x hx => Nat.le_of_eq (p x hx))
                  (totalMono fun x hx => Nat.le_of_eq (p x hx).symm)

theorem totalFlip (s : List α) (t : List β) (f : α → β → Nat) :
  total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => simp [totalConst]
  | cons a u ih => simp only [totalCons,ih,totalAdd]

theorem totalPick (s : List α) (p : α → Prop) :
    total s (fun x => one (p x)) = (pick s p).length := by
  induction s with
  | nil => rfl
  | cons x t ih =>
    simp only [totalCons,ih]
    by_cases hx : p x <;> simp [one,pick,hx,Nat.add_comm]

theorem complement (s : List α) (p : α → Prop) :
    (pick s p).length + (pick s (fun x => ¬p x)).length = s.length := by
  rw [← totalPick,← totalPick,← totalAdd]
  have h : total s (fun x => one (p x) + one (¬p x)) = total s (fun _ => 1) := by
    apply totalEq
    intro x _
    by_cases e : p x <;> simp [one,e]
  rw [h,totalConst,Nat.one_mul]

theorem pickTwo {s : List α} (d : s.Nodup) {p : α → Prop} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hn : x ≠ y) (h : ∀ z ∈ s, p z ↔ z=x ∨ z=y) :
    (pick s p).length = 2 := by
  have h1 : (pick s p).Perm [x,y] := by
    apply (List.perm_ext_iff_of_nodup (ndPick _ d) (by simp [hn])).mpr
    intro z
    rw [memPick]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · exact fun hz => (h z hz.1).mp hz.2
    · rintro (rfl|rfl)
      · exact ⟨hx,(h _ hx).mpr (Or.inl rfl)⟩
      · exact ⟨hy,(h _ hy).mpr (Or.inr rfl)⟩
  exact h1.length_eq

theorem permProd {s t : List Nat} (h : s.Perm t) : s.prod = t.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.prod_cons,ih]
  | swap x y l => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

theorem permSum {s t : List Nat} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh
end
end Even
