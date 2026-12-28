import LowPair
namespace Even
open Classical
noncomputable section


/- The remaining low-degree vertices are independent along their cycle.
Only a bounded set of them can have three high-degree neighbors. -/
def words (S : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => words S n ++ prepend S (words S n)

theorem memWords {S V : List Nat} (s : S⊆V) {n : Nat} (l : S.length≤n) : S∈words V n := by
  induction n generalizing S with
  | zero =>
    have e := List.length_eq_zero_iff.mp (show S.length=0 by omega)
    simp [words,e]
  | succ n ih =>
    cases S with
    | nil => exact List.mem_append_left _ (ih (by simp) (Nat.zero_le _))
    | cons a t =>
      have j := ih (S:=t) (fun _ h => s (List.mem_cons_of_mem _ h)) (by simp at l; exact l)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,s (by simp),List.mem_map.mpr ⟨t,j,rfl⟩⟩)

theorem wordsLen (V : List Nat) (n : Nat) : (words V n).length=(V.length+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_append,prependLen,ih,Nat.pow_succ,Nat.mul_comm _ (V.length+1),Nat.succ_mul]
    omega

theorem powerLen (V : List Nat) : (powers V).length=2^V.length := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [powers,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

def seedCost (R : Nat) := 8*R + 2*(8*R)^3
def rareCost (k R : Nat) := 2^(seedCost R) * 2^(k-1)

namespace Host
variable (H : Host) (X : List Nat)
def three (a b c : Nat) :=
  pick H.V (fun v => a≠b ∧ a≠c ∧ b≠c ∧ H.adj v a ∧ H.adj v b ∧ H.adj v c)
def seed := X ++ X.flatMap fun a => X.flatMap fun b => X.flatMap fun c => H.three a b c
def rest (C : List Nat) := pick C (fun x => x∉H.seed X)
def rare (k : Nat) (C : List Nat) := (H.rest X C).length < k

variable {H X} {R : Nat}
theorem sparse.threeSize (s : H.sparse) (a b c : Nat) : (H.three a b c).length ≤ 2 := by
  have d : (H.three a b c).Nodup := ndPick _ H.nd
  have focus : ∀ x y, H.adj x y → H.model.focuses (x,x) y := by
    intro x y e
    have n : x≠y := fun g => H.ir (g ▸ e)
    exact ⟨n,n,Or.inl e⟩
  have valid : ∀ x∈H.three a b c, a≠b ∧ a≠c ∧ b≠c ∧ H.model.fork a b c (x,x) := by
    intro x hx
    obtain ⟨_,j,l,u,xa,xb,xc⟩ := memPick.mp hx
    exact ⟨j,l,u,Or.inl rfl,focus _ _ xa,focus _ _ xb,focus _ _ xc⟩
  generalize H.three a b c = W at *
  match W with
  | [] | [_] | [_,_] => simp
  | x::y::z::T =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at d
    obtain ⟨j,l,u,h⟩ := valid x (by simp)
    exact False.elim ((s H.model rfl).1 a b c j l u _ _ _
      h (valid y (by simp)).2.2.2 (valid z (by simp)).2.2.2
      (by simp [Core.apart,d.1.1]) (by simp [Core.apart,d.1.2.1])
      (by simp [Core.apart,d.2.1.1]))

theorem sparse.seedSize (s : H.sparse) (pos : 0<H.V.length) (R : Nat) :
    (H.seed (H.big R)).length ≤ seedCost R := by
  let V := H.big R
  have m := s.bigSize R pos
  unfold seed seedCost
  rw [List.length_append]
  apply Nat.add_le_add m
  apply Nat.le_trans (flatBound (n:=2*V.length*V.length) _)
  · have l := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left m 3)
    exact Nat.le_trans (Nat.le_of_eq (show 2*V.length*V.length*V.length=2*V.length^3 by
      rw [Nat.pow_succ,Nat.pow_two]; ac_rfl)) l
  · intro a _
    apply flatBound
    intro b _
    apply flatBound
    exact fun c _ => s.threeSize a b c

theorem rareCover {k : Nat} {C : List Nat} (s : C⊆H.V) (r : H.rare X k C) :
    supp C∈(powers (H.seed X)).flatMap (fun B =>
      (words H.V (k-1)).map (fun D => supp (B++D))) := by
  let B := pick (H.seed X) (supp C)
  have j : B∈powers (H.seed X) := powerPick _ _
  have b : H.rest X C ⊆ H.V := fun _ h => s (memPick.mp h).1
  have l : (H.rest X C).length≤k-1 := by unfold rare at r; omega
  refine List.mem_flatMap.mpr ⟨B,j,List.mem_map.mpr ⟨_,memWords b l,?_⟩⟩
  funext x
  apply propext
  simp only [supp,List.mem_append,B,rest,memPick]
  by_cases y : x∈H.seed X <;> simp [y]

theorem sparse.rareCount (s : H.sparse) (pos : 0<H.V.length) (k R : Nat) :
    (pick (H.cycles k) (H.rare (H.big R) k)).length ≤
      rareCost k R * H.V.length^(k-1) := by
  let X := H.big R
  let F := fun B => (words H.V (k-1)).map (fun D => supp (B++D))
  let J := powers (H.seed X)
  have sub : (pick (H.cycles k) (H.rare X k)).map supp ⊆ J.flatMap F := by
    intro p hp
    obtain ⟨C,h,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,b⟩ := memPick.mp h
    exact rareCover (powerSub (memPick.mp t).1) b
  have d : distinctSets (pick (H.cycles k) (H.rare X k)) :=
    Core.subCatalog (Core.subCatalog (powerSupports H.nd))
  have j := List.Nodup.length_le_of_subset d sub
  rw [List.length_map] at j
  have a : ∀ B∈J, (F B).length ≤ (2*H.V.length)^(k-1) := by
    intro B _
    unfold F
    rw [List.length_map,wordsLen]
    exact Nat.pow_le_pow_left (by omega) _
  have b : J.length ≤ 2^seedCost R := by
    unfold J
    rw [powerLen]
    exact Nat.pow_le_pow_right (by decide) (s.seedSize pos R)
  apply Nat.le_trans (Nat.le_trans j (flatBound a))
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_pow]
  exact Nat.le_of_eq (by unfold rareCost; ac_rfl)

end Host
end
end Even
