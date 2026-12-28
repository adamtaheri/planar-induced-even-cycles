import Incidence

/- The exceptional set is independent of the cycle. We use a nested sequence of
   distance layers and the connectedness of the induced vertex set. -/
namespace Even.Core
open Classical
noncomputable section
def inClass (G : Core) (i x : Nat) := x ∉ G.U ∧ G.label x = i
def boundary (G : Core) (x : Nat) :=
  ∃ y, y ∉ G.U ∧ G.adj x y ∧ G.label y ≠ G.label x

def closeToBoundary (G : Core) : Nat → Nat → Prop
  | 0, x => G.classed x ∧ G.boundary x
  | n+1, x => G.closeToBoundary n x ∨
      (G.classed x ∧ ∃ y, G.adj x y ∧ G.closeToBoundary n y)

def small (G : Core) (x : Nat) :=
  x ∈ G.U ∨ G.label x ∉ G.U ∨ G.closeToBoundary (2*G.U.length) x

def mixed (G : Core) (C : List Nat) :=
  ∀ i ∈ G.U, ¬(∀ x ∈ C, G.inClass i x)

def cross (G : Core) (x y : Nat) :=
  G.classed x ∧ G.classed y ∧ G.adj x y ∧ G.label x ≠ G.label y

variable {G : Core} {C : List Nat}
theorem closeMono {n m x : Nat} (le : n ≤ m) (a : G.closeToBoundary n x) :
    G.closeToBoundary m x := by
  induction le with
  | refl => exact a
  | step _ ih => exact Or.inl ih

theorem sameHub {x y u : Nat} (hx : G.classed x) (ny : y ∉ G.U)
    (lab : G.label y=G.label x) (hu : u ∈ G.U) (e : G.adj x u) : G.adj y u :=
  (G.exactPair ny hx.2).mp lab u hu |>.mpr ((support hx hu).mp e)

namespace Cycle
variable (c : G.Cycle C)
include c

theorem exitClass {x : Nat} (hx : x ∈ C) (cl : G.classed x)
    (no : ¬G.ordinary C x) {u : Nat} (hu : u ∈ C) (hub : u ∈ G.U)
    (e : G.adj x u) : ∃ y ∈ C, y ∉ G.U ∧ G.adj x y ∧ G.label y ≠ G.label x := by
  obtain ⟨a,ha,b,hb,ne,t⟩ := c.two x hx
  have out : ∃ y ∈ C, y ∉ G.U ∧ G.adj x y := by
    have ea := (t a ha).mpr (Or.inl rfl)
    have eb := (t b hb).mpr (Or.inr rfl)
    by_cases h : a ∈ G.U
    · by_cases j : b ∈ G.U
      · exfalso
        have ad := (support cl h).mp ea
        have bd := (support cl j).mp eb
        apply no
        refine ⟨cl,?_,?_⟩
        · rcases ad with he|he
          · exact he ▸ ha
          · rcases bd with je|je
            · exact je ▸ hb
            · omega
        · rcases ad with he|he
          · rcases bd with je|je
            · omega
            · exact je ▸ hb
          · exact he ▸ ha
      · exact ⟨b,hb,j,eb⟩
    · exact ⟨a,ha,h,ea⟩
  obtain ⟨y,hy,yu,ey⟩ := out
  exact ⟨y,hy,yu,ey,fun he => c.triangle hx hy hu ey (sameHub cl yu he hub e) (G.sym e)⟩

theorem cut (p : Nat → Prop) (start : ∃ x ∈ C, p x)
    (miss : ¬∀ x ∈ C, p x) : ∃ a ∈ C, p a ∧ ∃ b ∈ C, ¬p b ∧ G.adj a b := by
  by_cases h : ∃ a ∈ C, p a ∧ ∃ b ∈ C, ¬p b ∧ G.adj a b
  · exact h
  · exfalso
    apply miss
    refine c.connected p start ?_
    intro x hx hp y hy e
    by_cases j : p y
    · exact j
    · exact False.elim (h ⟨x,hx,hp,y,hy,j,e⟩)

theorem nearIfNoHub (mix : G.mixed C) {x : Nat} (hx : x ∈ C) (cl : G.classed x)
    (no : ∀ u ∈ C, u ∈ G.U → ¬G.adj x u) :
    G.closeToBoundary (2*G.U.length) x := by
  by_cases h : G.closeToBoundary (2*G.U.length) x
  · exact h
  exfalso
  let far := fun (n y : Nat) => G.inClass (G.label x) y ∧ ¬G.closeToBoundary n y
  have start : ∀ n ≤ C.length, far n x := by
    intro n hn
    rw [c.len] at hn
    exact ⟨⟨cl.1,rfl⟩,fun h0 => h (closeMono hn h0)⟩
  have strictly : ∀ n, n+1 ≤ C.length →
      (pick C (far (n+1))).length < (pick C (far n)).length := by
    intro n hn
    have sub : pick C (far (n+1)) ⊆ pick C (far n) := by
      intro y hy
      obtain ⟨yc,yl,yn⟩ := memPick.mp hy
      exact memPick.mpr ⟨yc,yl,fun j => yn (Or.inl j)⟩
    obtain ⟨a,ac,⟨⟨au,al⟩,an⟩,b,bc,bn,e⟩ :=
      c.cut (far n) ⟨x,hx,start n (by omega)⟩
        (fun all => mix _ cl.2 (fun y hy => (all y hy).1))
    have ca : G.classed a := ⟨au,al.symm ▸ cl.2⟩
    have bu : b ∉ G.U := fun hub => no _ bc hub (sameHub ca cl.1 al.symm hub e)
    have bl : G.label b = G.label a := by
      by_cases he : G.label b = G.label a
      · exact he
      · have close : G.closeToBoundary 0 a := ⟨ca,b,bu,e,he⟩
        exact False.elim (an (closeMono (Nat.zero_le n) close))
    have br : G.closeToBoundary n b := by
      by_cases t : G.closeToBoundary n b
      · exact t
      · exact False.elim (bn ⟨⟨bu,bl.trans al⟩,t⟩)
    have ar : G.closeToBoundary (n+1) a := Or.inr ⟨ca,b,e,br⟩
    exact missLength (ndPick _ c.nd) sub
      (x:=a) (memPick.mpr ⟨ac,⟨au,al⟩,an⟩) (fun f => (memPick.mp f).2.2 ar)
  have bound : ∀ n, n ≤ C.length → (pick C (far n)).length + n ≤ C.length := by
    intro n
    induction n with
    | zero => exact fun _ => List.length_filter_le _ _
    | succ n ih =>
      intro hn
      have l := ih (by omega)
      have j := strictly n hn
      omega
  have l := bound C.length (Nat.le_refl _)
  have el : x ∈ pick C (far C.length) := memPick.mpr ⟨hx,start _ (Nat.le_refl _)⟩
  have ne : pick C (far C.length) ≠ [] := fun he => by rw [he] at el; simp at el
  have pos := List.length_pos_iff.mpr ne
  omega

theorem localize (mix : G.mixed C) {x : Nat} (hx : x ∈ C)
    (no : ¬G.ordinary C x) : G.small x := by
  by_cases h : x ∈ G.U
  · exact Or.inl h
  by_cases l : G.label x ∈ G.U
  · refine Or.inr (Or.inr ?_)
    have cl : G.classed x := ⟨h,l⟩
    by_cases touch : ∃ u ∈ C, u ∈ G.U ∧ G.adj x u
    · obtain ⟨u,hc,hu,e⟩ := touch
      obtain ⟨y,_,yu,ey,dy⟩ := c.exitClass hx cl no hc hu e
      exact closeMono (n:=0) (Nat.zero_le _) ⟨cl,y,yu,ey,dy⟩
    · exact c.nearIfNoHub mix hx cl (fun u hc hu e => touch ⟨u,hc,hu,e⟩)
  · exact Or.inr (Or.inl l)
end Cycle
end
end Even.Core
