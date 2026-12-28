import Branches
namespace Even.Host
open Classical
noncomputable section


/- An ordered family of disjoint branch sets, indexed when needed
   by positions in the list. -/
structure cluster (H : Host) (L : List Bag) : Prop where
  ok : ∀ S ∈ L, H.branch S
  apart : L.Pairwise separated

def clique (H : Host) (L : List Bag) := H.cluster L ∧ L.Pairwise H.touches
def atIndex (L : List Bag) (i : Nat) : Bag := L[i]?.getD (fun _ => False)
variable {H : Host} {S T : Bag} {L M : List Bag} {i j : Nat}

theorem atIndex_eq (h : i < L.length) : atIndex L i = L[i] := by
  simp [atIndex,List.getElem?_eq_getElem h]

theorem indexPair {R : Bag → Bag → Prop} (sym : ∀ {x y}, R x y → R y x)
    (p : L.Pairwise R) (hi : i < L.length) (hj : j < L.length) (ne : i≠j) :
    R (atIndex L i) (atIndex L j) := by
  rw [atIndex_eq hi,atIndex_eq hj]
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact List.pairwise_iff_getElem.mp p _ _ hi hj lt
  · exact sym (List.pairwise_iff_getElem.mp p _ _ hj hi gt)

theorem cluster.minor (c : H.cluster L) {n : Nat} (e : L.length=n)
    (R : Nat → Nat → Prop)
    (a : ∀ i, i<n → ∀ j, j<n → R i j → H.touches (atIndex L i) (atIndex L j)) :
    H.hasMinor n R := by
  subst n
  refine ⟨atIndex L,?_,fun _ hi _ hj => indexPair separated.rev c.apart hi hj,a⟩
  intro i hi
  rw [atIndex_eq hi]
  exact c.ok _ (List.getElem_mem ..)

theorem planar.ban (p : H.planar) (c : H.clique L) (e : L.length=5) : False :=
  p.1 (c.1.minor e _ (fun _ hi _ hj => indexPair touches.rev c.2
    (by omega) (by omega)))

theorem cluster.cons (c : H.cluster L) (b : H.branch S) (s : ∀ T ∈ L, separated S T) :
    H.cluster (S::L) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨s,c.apart⟩⟩
  intro T h
  rcases List.mem_cons.mp h with rfl|t
  · exact b
  · exact c.ok _ t

theorem cluster.tail (c : H.cluster (S::L)) : H.cluster L :=
  ⟨fun _ h => c.ok _ (List.mem_cons_of_mem _ h),(List.pairwise_cons.mp c.apart).2⟩

theorem cluster.sep (c : H.cluster (S::L)) (h : T∈L) : separated S T :=
  (List.pairwise_cons.mp c.apart).1 _ h

theorem cluster.permute (c : H.cluster L) (e : L.Perm M) : H.cluster M :=
  ⟨fun _ h => c.ok _ (e.symm.subset h),(List.Perm.pairwise_iff separated.rev e).mp c.apart⟩

theorem cluster.sub (c : H.cluster L) (a : Bag → Prop) : H.cluster (pick L a) :=
  ⟨fun _ h => c.ok _ (memPick.mp h).1,c.apart.filter _⟩

theorem cluster.singletons {W : List Nat} (sub : W ⊆ H.V) (d : W.Nodup) :
    H.cluster (W.map point) := by
  refine ⟨?_,List.pairwise_map.mpr (d.imp (fun h => pointApart h))⟩
  intro S h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact pointBranch (sub hx)

theorem cluster.contract (c : H.cluster (S::T::L)) (e : H.touches S T) :
    H.cluster (merge S T::L) := by
  apply c.tail.tail.cons ((c.ok _ (.head _)).join (c.tail.ok _ (.head _)) e)
  intro U h x m u
  exact Or.elim m (fun a => c.sep (List.mem_cons_of_mem _ h) x a u)
    (fun b => c.tail.sep h x b u)

theorem clique.cons (c : H.clique L) (b : H.branch S)
    (s : ∀ T ∈ L, separated S T ∧ H.touches S T) : H.clique (S::L) :=
  ⟨c.1.cons b (fun T h => (s T h).1),List.pairwise_cons.mpr ⟨fun T h => (s T h).2,c.2⟩⟩

end
end Even.Host
