import Raw
/- Integer conversion of the threshold. A graph at or above B−D meets the
   multiplicative near-extremality assumption of ordinary cycle stability. -/
namespace Even
open Classical

theorem powerError {x y c : Nat} (lo : y≤x) (hi : x≤y+c) (d : Nat) :
    x^(d+1) ≤ y^(d+1) + (d+1)*c*x^d := by
  induction d with
  | zero => simpa using hi
  | succ d ih =>
    have a := Nat.mul_le_mul_right x ih
    rw [Nat.add_mul,Nat.mul_assoc ((d+1)*c),←Nat.pow_succ x d,Nat.succ_eq_add_one d] at a
    have b := Nat.mul_le_mul_left (y^(d+1)) hi
    rw [Nat.mul_add] at b
    have z := Nat.mul_le_mul_right c (Nat.pow_le_pow_left lo (d+1))
    have h : (d+1+1)*c*x^(d+1) = (d+1)*c*x^(d+1) + x^(d+1)*c := by grind
    rw [Nat.pow_succ x (d+1),Nat.pow_succ y (d+1),h]
    omega

def margin (k Q : Nat) := Q*(k*(2*k)+k^k)

/-- No division: Q n^k ≤ Q k^k M + n^k means M ≥ (1−1/Q)(n/k)^k for Q positive. -/
def qualifies (k n M Q : Nat) := Q*n^k ≤ Q*k^k*M+n^k

theorem profileQualifies {k n Q M : Nat} {p : Profile} (k3 : 3≤k)
    (l : p.parts.length=k) (s : p.parts.sum+k=n) (big : margin k Q ≤ n)
    (near : p.best ≤ M+p.gap) : qualifies k n M Q := by
  have N : 0<n := by omega
  have top := Core.upperProfile l s
  have j := p.pos p.u (by simp)
  have lo : ∀ x ∈ p.parts, p.u-1 ≤ x := by
    intro x hx
    have t := p.bal p.u (by simp) x hx
    omega
  have hi : ∀ x ∈ p.parts, x ≤ p.u := fun _ h => p.maxPart h
  have a := sumUpper hi
  have b := prodFloor lo
  rw [l,Nat.mul_comm] at a
  rw [l] at b
  have z : k*p.u=k*(p.u-1)+k := by
    conv => lhs; rw [show p.u=p.u-1+1 by omega]
    rw [Nat.mul_succ]
  have h := powerError (x:=n) (y:=k*(p.u-1)) (c:=2*k) (by omega) (by omega) (k-1)
  rw [show k-1+1=k by omega,Nat.mul_pow] at h
  have ul : p.u≤n := by
    have u := Nat.mul_le_mul_right p.u (show 1≤k by omega)
    rw [Nat.one_mul] at u
    omega
  have rp : p.rest.length≤k-1 := by
    simp only [Profile.parts,List.length_cons] at l
    omega
  have gap : p.gap ≤ n^(k-1) := by
    apply Nat.le_trans (prodBound (s:=p.rest) (n:=n) (fun x hx =>
      Nat.le_trans (p.maxPart (by simp [Profile.parts,hx])) ul))
    exact Nat.pow_le_pow_right N rp
  have main : (p.u-1)^k ≤ M+n^(k-1) :=
    Nat.le_trans b (Nat.le_trans near (Nat.add_le_add_left gap _))
  have b1 := Nat.mul_le_mul_left (k^k) main
  rw [Nat.mul_add] at b1
  have total : n^k ≤ k^k*M + (k*(2*k)+k^k)*n^(k-1) := by
    rw [Nat.add_mul]
    omega
  have e := Nat.mul_le_mul_left Q total
  rw [Nat.mul_add,← Nat.mul_assoc Q (k^k),← Nat.mul_assoc Q (k*(2*k)+k^k)] at e
  have j1 := Nat.mul_le_mul_right (n^(k-1)) big
  have np : n*n^(k-1)=n^k := by rw [Nat.mul_comm,←Nat.pow_succ,show (k-1).succ=k by omega]
  rw [np] at j1
  unfold margin at j1
  unfold qualifies
  omega

/-- A profile is exactly the usual floor/ceiling tuple, up to permutation. -/
theorem balancedFormula {k n a b : Nat} {p : Profile} (l : p.parts.length=k)
    (s : p.parts.sum+k=n) (div : n=k+k*a+b) (rem : b<k) :
    p.parts.Perm (List.replicate b (a+1) ++ List.replicate (k-b) a) := by
  apply balancedUnique (a:=p.parts) p.bal
  · have z : ∀ x∈List.replicate b (a+1) ++ List.replicate (k-b) a,
        x=a+1 ∨ x=a := by
      intro x hx
      simp only [List.mem_append,List.mem_replicate] at hx
      rcases hx with h|h
      · exact Or.inl h.2
      · exact Or.inr h.2
    intro x hx y hy
    have h := z x hx
    have j := z y hy
    omega
  · rw [l,List.length_append,List.length_replicate,List.length_replicate]
    omega
  · rw [List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat,Nat.mul_succ]
    have e : b*a+(k-b)*a=k*a := by rw [← Nat.add_mul,show b+(k-b)=k by omega]
    omega

theorem profileOfBalanced {t : List Nat} (pos : positive t) (bal : balanced t)
    (len : 2≤t.length) : ∃ p : Profile, p.parts.Perm t := by
  cases j : t.max? with
  | none =>
    rw [List.max?_eq_none_iff.mp j] at len
    simp at len
  | some a =>
    obtain ⟨am,atop⟩ := List.max?_eq_some_iff.mp j
    cases i : (t.erase a).max? with
    | none =>
      have l := List.length_erase_of_mem am
      rw [List.max?_eq_none_iff.mp i,List.length_nil] at l
      omega
    | some b =>
      obtain ⟨bm,btop⟩ := List.max?_eq_some_iff.mp i
      let r := (t.erase a).erase b
      have perm : (a::b::r).Perm t :=
        ((List.perm_cons_erase am).trans ((List.perm_cons_erase bm).cons a)).symm
      have p : positive (a::b::r) := fun _ h => pos _ (perm.subset h)
      have q : balanced (a::b::r) :=
        fun _ h _ g => bal _ (perm.subset h) _ (perm.subset g)
      exact ⟨⟨a,b,r,p,q,atop b (List.mem_of_mem_erase bm),
        fun x hx => btop x (List.mem_of_mem_erase hx)⟩,perm⟩

theorem profileExists {k n : Nat} (k3 : 3≤k) (large : 2*k≤n) :
    ∃ p : Profile, p.parts.length=k ∧ p.parts.sum+k=n := by
  let a := (n-k)/k
  let b := (n-k)%k
  have id : n=k+k*a+b := by
    have j := Nat.mod_add_div (n-k) k
    unfold a b
    omega
  have rem : b<k := Nat.mod_lt _ (by omega)
  have apos : 0<a := by
    by_cases az : a=0
    · rw [az,Nat.mul_zero] at id
      omega
    · exact Nat.pos_of_ne_zero az
  let t := List.replicate b (a+1) ++ List.replicate (k-b) a
  have l : t.length=k := by simp [t]; omega
  have s : t.sum+k=n := by
    unfold t
    rw [List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat,Nat.mul_succ]
    have e : b*a+(k-b)*a=k*a := by rw [← Nat.add_mul,show b+(k-b)=k by omega]
    omega
  have z : ∀ x∈t, x=a+1 ∨ x=a := by
    intro x hx
    simp only [t,List.mem_append,List.mem_replicate] at hx
    rcases hx with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have pos : positive t := by intro x hx; have m:=z x hx; omega
  have bal : balanced t := by
    intro x hx y hy
    have m:=z x hx
    have n:=z y hy
    omega
  obtain ⟨p,h⟩ := profileOfBalanced pos bal (by omega)
  exact ⟨p,h.length_eq.trans l,by rw [permSum h,s]⟩
end Even
