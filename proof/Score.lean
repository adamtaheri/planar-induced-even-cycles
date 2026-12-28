import Transfer
namespace Even
open Classical
noncomputable section


/- Integer optimization, including short and zero-weight lists. -/
def Score (h m p : Nat) := ∃ s : List Nat, s.length=h ∧ s.sum ≤ m ∧ p ≤ s.prod
def Mark (h m p a : Nat) :=
  ∃ s : List Nat, s.length=h ∧ s.sum ≤ m ∧ p ≤ s.prod ∧ ∃ x∈s, x≤a

variable {k h p a m M q b : Nat}

theorem smoothAll {s t : List Nat} (bal : balanced t) (l : s.length=t.length)
    (g : s.sum=t.sum) : s.prod≤t.prod := by
  by_cases j : balanced s
  · exact Nat.le_of_eq (permProd (balancedUnique j bal l g))
  obtain ⟨x,d,r,e⟩ := extractPair j
  have a := (permSum e).symm.trans g
  have b := e.length_eq.symm.trans l
  let w := (x+1)::(x+d+1)::r
  have b' : w.length=t.length := b
  have a' : w.sum=t.sum := by
    simp only [w,List.sum_cons] at a ⊢
    omega
  have z : energy w < energy s := by
    unfold energy
    rw [permSum (e.map (fun x => x*x))]
    exact decrease _ _ _
  apply Nat.le_trans _ (smoothAll bal b' a')
  rw [permProd e]
  simp only [w,List.prod_cons,gain]
  omega
termination_by energy s

theorem Score.le {t : List Nat} (s : Score h m p) (bal : balanced t)
    (len : t.length=h) (mass : t.sum=m) : p≤t.prod := by
  obtain ⟨u,l,a,b⟩ := s
  subst h m
  cases u with
  | nil =>
    have e := List.length_eq_zero_iff.mp l.symm
    simpa only [e] using b
  | cons x r =>
    let v := (x+(t.sum-(x+r.sum)))::r
    have g : v.sum=t.sum := by
      simp only [v,List.sum_cons] at a ⊢
      omega
    have z := smoothAll bal (show v.length=t.length from l) g
    exact Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right r.prod (Nat.le_add_right _ _)) z)

theorem Score.pow (s : Score h (h*a) p) : p≤a^h := by
  have bal : balanced (List.replicate h a) := by
    intro x hx y hy
    have u := (List.mem_replicate.mp hx).2
    have v := (List.mem_replicate.mp hy).2
    omega
  have t := s.le bal (by simp) (by simp)
  simpa using t

theorem Score.mono (s : Score h m p) (ma : m≤M) (pb : q≤p) : Score h M q := by
  obtain ⟨u,l,a,b⟩ := s
  exact ⟨u,l,Nat.le_trans a ma,Nat.le_trans pb b⟩

theorem Score.cons (s : Score h m p) (eq : M=b+m) (v : q≤b*p) : Score (h+1) M q := by
  obtain ⟨u,l,a,t⟩ := s
  exact ⟨b::u,by simp [l],by rw [eq,List.sum_cons]; omega,
    Nat.le_trans v (Nat.mul_le_mul_left b t)⟩

theorem Score.tag (s : Score h m p) (eq : b+m≤M) (v : q≤b*p) (ba : b≤a) :
    Mark (h+1) M q a := by
  obtain ⟨u,l,o,t⟩ := s
  exact ⟨b::u,by simp [l],by rw [List.sum_cons]; omega,
    Nat.le_trans v (Nat.mul_le_mul_left b t),b,by simp,ba⟩

theorem Mark.forget (s : Mark h m p a) : Score h m p := by
  obtain ⟨u,l,j,t,_⟩ := s
  exact ⟨u,l,j,t⟩

theorem Mark.cons (s : Mark h m p a) (eq : M=b+m) (v : q≤b*p) : Mark (h+1) M q a := by
  obtain ⟨u,l,j,t,x,hx,z⟩ := s
  exact ⟨b::u,by simp [l],by rw [eq,List.sum_cons]; omega,
    Nat.le_trans v (Nat.mul_le_mul_left b t),x,List.mem_cons_of_mem _ hx,z⟩

theorem Score.zero (h m : Nat) : Score h m 0 :=
  ⟨List.replicate h 0,by simp,by simp,Nat.zero_le _⟩
theorem Mark.zero (h m a : Nat) : Mark (h+1) m 0 a :=
  ⟨List.replicate (h+1) 0,by simp,by simp,Nat.zero_le _,0,by simp,Nat.zero_le _⟩

end
end Even
