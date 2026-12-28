import Main
namespace Even
open Classical
noncomputable section


/- Any hereditary ordered-edge budget of eight gives a bounded out-list
for the endpoints of every edge. We use it only inside two-step paths. -/
namespace Host
variable (H : Host)

def nbr (W : List Nat) (x : Nat) := pick W (H.adj x)
def deg (x : Nat) := (H.nbr H.V x).length
def big (R : Nat) := pick H.V (fun x => H.V.length < R * H.deg x)
def outLists (W : List Nat) (f : Nat → List Nat) :=
  (∀ x, (f x).length ≤ 8) ∧ ∀ x∈W, ∀ y∈W, H.adj x y → y∈f x ∨ x∈f y

def model := (Bands.circle 3 (by decide)).toCore H (by decide)

variable {H} {W : List Nat}

theorem sparse.estimate (p : H.sparse) (s : W ⊆ H.V) (d : W.Nodup) :
    total W (fun x => (H.nbr W x).length) ≤ 8*W.length := by
  obtain ⟨E,l,h⟩ := (p H.model rfl).2.2 W s d
  let a := fun x (e : Edge) => one (e.1=x)
  have b : ∀ x∈W, (H.nbr W x).length ≤ total E (a x) := by
    intro x hx
    change _ ≤ total E (fun e => one (e.1=x))
    rw [totalPick]
    have n := ndMap (ndPick (H.adj x) d) (f:=fun y => (x,y))
      (fun _ _ _ _ e => (Prod.mk.inj e).2)
    have t : (H.nbr W x).map (fun y => (x,y)) ⊆ pick E (fun e => e.1=x) := by
      intro u hu
      obtain ⟨v,ve,rfl⟩ := List.mem_map.mp hu
      exact memPick.mpr ⟨h x hx v (memPick.mp ve).1 (memPick.mp ve).2,rfl⟩
    exact (List.length_map ..) ▸ n.length_le_of_subset t
  have c := totalMono b
  rw [totalFlip] at c
  have t : ∀ e∈E, total W (fun x => a x e) ≤ 1 := by
    intro e _
    unfold a
    rw [totalPick]
    have j : pick W (fun x => e.1=x) ⊆ [e.1] := by
      intro y hy
      exact List.mem_singleton.mpr (memPick.mp hy).2.symm
    exact (ndPick _ d).length_le_of_subset j
  have m := totalMono (g:=fun _ => 1) t
  rw [totalConst,Nat.one_mul] at m
  exact Nat.le_trans c (Nat.le_trans m l)

theorem sparse.orient {W : List Nat} (p : H.sparse) (s : W ⊆ H.V) (d : W.Nodup) :
    ∃ f, H.outLists W f := by
  by_cases e : W=[]
  · exact ⟨fun _ => [],by simp [outLists,e]⟩
  have b : ∃ x∈W, (H.nbr W x).length ≤ 8 := by
    by_cases b : ∃ x∈W, (H.nbr W x).length ≤ 8
    · exact b
    have j : ∀ x∈W, 9≤(H.nbr W x).length := by
      intro x hx
      by_cases u : (H.nbr W x).length ≤ 8
      · exact False.elim (b ⟨x,hx,u⟩)
      · omega
    have a := Nat.le_trans (totalMono (f:=fun _ => 9) j) (p.estimate s d)
    rw [totalConst] at a
    have l := List.length_pos_iff.mpr e
    omega
  obtain ⟨x,hx,low⟩ := b
  let rest := pick W (fun y => y≠x)
  have sub : rest⊆W := fun _ h => (memPick.mp h).1
  have rd : rest.Nodup := ndPick _ d
  have len := missLength rd sub hx (fun h => (memPick.mp h).2 rfl)
  obtain ⟨f,cap,g⟩ := sparse.orient p (W:=rest) (fun _ h => s (sub h)) rd
  refine ⟨fun a => if a=x then H.nbr W x else f a,?_,?_⟩
  · intro a
    dsimp only
    split
    · exact low
    · exact cap _
  · intro a ha b hb ed
    by_cases u : a=x
    · subst a
      left
      simpa using (show b∈H.nbr W x from memPick.mpr ⟨hb,ed⟩)
    by_cases v : b=x
    · subst b
      right
      simpa using (show a∈H.nbr W x from memPick.mpr ⟨ha,H.sym ed⟩)
    simpa only [u,v,↓reduceIte] using
      g a (memPick.mpr ⟨ha,u⟩) b (memPick.mpr ⟨hb,v⟩) ed
termination_by W.length

theorem sparse.bigSize (p : H.sparse) (R : Nat) (n : 0<H.V.length) :
    (H.big R).length ≤ 8*R := by
  have low : ∀ x∈H.big R, H.V.length ≤ R*H.deg x :=
    fun _ h => Nat.le_of_lt (memPick.mp h).2
  have a := totalMono (f:=fun _ => H.V.length) low
  rw [totalConst] at a
  have b : total (H.big R) H.deg ≤ total H.V H.deg := by
    let m := fun x => H.V.length < R*H.deg x
    change total (pick H.V m) H.deg ≤ total H.V H.deg
    suffices ∀ L, total (pick L m) H.deg ≤ total L H.deg from this _
    intro L
    induction L with
    | nil => simp [pick]
    | cons a t ih =>
      by_cases e : m a <;> simp [pick,e] at ih ⊢ <;> omega
  have t : total (H.big R) (fun x => R*H.deg x) = R * total (H.big R) H.deg := by
    generalize H.big R = W
    induction W with
    | nil => simp
    | cons v w ih => simp only [totalCons,ih,Nat.mul_add]
  rw [t] at a
  have z := Nat.le_trans a (Nat.mul_le_mul_left R (Nat.le_trans b (p.estimate (fun _ j => j) H.nd)))
  apply Nat.le_of_mul_le_mul_left _ n
  exact Nat.le_trans z (Nat.le_of_eq (by ac_rfl))

end Host
end
end Even
