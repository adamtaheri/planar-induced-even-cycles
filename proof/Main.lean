import Construction
/- Complete formal reduction for the all-length maximum, gap and all ties. -/
namespace Even
open Classical
noncomputable section

/-- The requested floor / ceiling tuple of sum n−k, up to order. -/
def sizesFor (k n : Nat) :=
  let a := (n-k)/k
  let b := (n-k)%k
  List.replicate b (a+1) ++ List.replicate (k-b) a

def allowsBands (P : Host → Prop) (k : Nat) :=
  ∀ p : Profile, p.parts.length=k → ∀ extra : Bool, P (Bands.graph p.parts extra)

/-- Both exact values, both classifications and attainment. The largest two
entries of the profile are u and v. Its remaining product is p.gap. -/
def TopTwo (P : Host → Prop) (k n : Nat) (p : Profile) :=
  p.parts.length=k ∧ p.parts.sum+k=n ∧ p.parts.Perm (sizesFor k n) ∧
  0<p.gap ∧ p.gap≤p.best ∧
  (∀ H : Host, P H → H.V.length=n → Classification H k p) ∧
  (∃ H : Host, P H ∧ H.V.length=n ∧ H.value k=p.best) ∧
  (∃ H : Host, P H ∧ H.V.length=n ∧ H.value k=p.best-p.gap ∧ H.value k<p.best)

/-- Conditional only on elementary sparse-host facts, membership of the two
explicit polygonal constructions, and raw common-neighbour stability.
See the paper for the mathematical discharge of these premises for planar graphs. -/
theorem eventualTopTwo (P : Host → Prop) (k : Nat) (k3 : 3≤k)
    (facts : ∀ H, P H → H.sparse)
    (bands : allowsBands P k)
    (stable : Stability P k) :
    ∃ N : Nat, ∀ n : Nat, N≤n → ∃ p : Profile, TopTwo P k n p := by
  obtain ⟨N,cls⟩ := eventualClassification k k3 facts stable
  refine ⟨N+2*k,?_⟩
  intro n hn
  obtain ⟨p,l,s⟩ := profileExists (n:=n) k3 (by omega)
  have h : 3≤p.parts.length := by omega
  have e : ∀ b, (Bands.graph p.parts b).V.length=n := by
    intro b
    change (Bands.vertices p.parts).length=n
    rw [Bands.sizeV]; omega
  have a := Host.attainsBest (Bands.bestExample p h)
  have b := Host.attainsSecond (Bands.secondExample p h)
  rw [l] at a b
  have g := p.gapPos
  have t : p.parts.Perm (sizesFor k n) := by
    apply balancedFormula l s
    · have div := Nat.mod_add_div (n-k) k
      omega
    · exact Nat.mod_lt _ (by omega)
  refine ⟨p,l,s,t,g,by omega,?_,
    ⟨_,bands p l false,e false,a⟩,⟨_,bands p l true,e true,by omega,by omega⟩⟩
  intro H hp order
  exact cls H hp (by omega) p l (by omega)

end
end Even
#print axioms Even.eventualTopTwo
