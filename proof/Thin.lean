import DiscretePath
namespace Even.Net
open Classical
noncomputable section


variable {W : Net} {S : List Nat} {x y e k : Nat} {F : List (List Nat)}
def carries (S : List Nat) (F : List (List Nat)) := ∀ B∈F, B⊆S
def avoid (F : List (List Nat)) (e : Nat) := pick F (fun B => e∉B)

theorem packing.avoid (p : W.packing k F) (e : Nat) : W.packing k (Net.avoid F e) :=
  ⟨Core.subCatalog p.nd,fun B h => p.sound B (memPick.mp h).1⟩
theorem carries.avoid (a : carries S F) (e : Nat) :
    carries (S.erase e) (Net.avoid F e) := by
  intro B hb u hu
  obtain ⟨j,n⟩ := memPick.mp hb
  exact (List.mem_erase_of_ne (show u≠e from fun q => n (q ▸ hu))).mpr (a B j hu)

theorem skipSize (W : Net) (S : List Nat) (x y : Nat) :
    W.weight S x y+(W.skip S x y).length=S.length :=
  complement S (fun e => W.I e x ∧ W.I e y)

theorem skipSub (W : Net) (S : List Nat) (x y : Nat) : W.skip S x y ⊆ S :=
  fun _ h => (memPick.mp h).1

theorem heaviest (a : S⊆W.A) (ne : S≠[]) :
    ∃ x∈W.X, ∃ y∈W.X, x≠y ∧ W.bounded S (W.weight S x y) ∧
      ∃ e∈S, W.I e x ∧ W.I e y := by
  let J := W.X.flatMap fun u => W.X.map fun v => (u,v)
  let B := pick J (fun p => p.1≠p.2 ∧ ∃ e∈S, W.I e p.1 ∧ W.I e p.2)
  have mem : ∀ u∈W.X, ∀ v∈W.X, u≠v → (∃e∈S,W.I e u ∧ W.I e v) → (u,v)∈B :=
    fun u hu v hv n h => memPick.mpr
      ⟨List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,n,h⟩
  have has : ∃j,j∈B := by
    obtain ⟨e,h⟩ : ∃e,e∈S := by cases S with
      | nil => contradiction
      | cons e s => exact ⟨e,by simp⟩
    obtain ⟨u,hu,v,hv,n,m⟩ := W.two _ (a h)
    exact ⟨_,mem u hu v hv n ⟨e,h,(m u hu).mpr (Or.inl rfl),(m v hv).mpr (Or.inr rfl)⟩⟩
  obtain ⟨p,hp,top⟩ := attains has (fun p => W.weight S p.1 p.2)
  obtain ⟨j,n,h⟩ := memPick.mp hp
  obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp j
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  refine ⟨u,hu,v,hv,n,?_,h⟩
  intro x hx y hy xy
  by_cases z : 0<W.weight S x y
  · exact top _ (mem x hx y hy xy (memberPick z))
  · omega

theorem packing.cutBound (p : W.packing k F) (k3 : 3≤k)
    (d : S.Nodup) (keep : carries S F)
    (hx : x∈W.X) (hy : y∈W.X) (ne : x≠y) (i : W.I e x) (j : W.I e y) :
    F.length ≤ (Net.avoid F e).length + (W.fixed (W.skip S x y) (k-1) x y).length := by
  let U := W.skip S x y
  let L := pick F (fun B => e∈B)
  have sub : L.map supp ⊆ (W.fixed U (k-1) x y).map (fun C => supp (e::C)) := by
    intro t ht
    obtain ⟨B,h,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,q⟩ := memPick.mp h
    obtain ⟨Y,r⟩ := p.sound B a
    have v := r.cut q hx hy ne i j
    have u := r.omitBlock (keep B a) k3 q hx hy ne i j
    have l := (List.perm_cons_erase q).length_eq
    rw [List.length_cons,r.lenB] at l
    obtain ⟨C,hc,w⟩ := pathsCover (ndPick _ d) v u (by omega : (B.erase e).length=k-1)
      (g:=fun z => z=y) rfl
    exact List.mem_map.mpr ⟨C,hc,suppPerm ((List.perm_cons_erase q).trans (w.cons e)).symm⟩
  have a := List.Nodup.length_le_of_subset (Core.subCatalog p.nd) sub
  rw [List.length_map,List.length_map] at a
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.le_of_eq (complement F (fun B => e∈B)).symm)
    (Nat.add_le_add a (Nat.le_refl _))

theorem packing.takeOne (p : W.packing k F) (k3 : 3≤k) (d : S.Nodup)
    (a : S⊆W.A) (keep : carries S F) (ne : S≠[]) :
    ∃ x∈W.X, ∃ y∈W.X, x≠y ∧ W.bounded S (W.weight S x y) ∧
    ∃ e∈S, F.length ≤ (Net.avoid F e).length +
      (W.fixed (W.skip S x y) (k-1) x y).length := by
  obtain ⟨x,hx,y,hy,n,b,e,es,i,j⟩ := heaviest a ne
  exact ⟨x,hx,y,hy,n,b,e,es,p.cutBound k3 d keep hx hy n i j⟩

end
end Even.Net
