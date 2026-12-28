import Orientation
namespace Even.Host
open Classical
noncomputable section


/- A prescribed two-step segment can be peeled off an induced cycle.
   Its remaining vertices have a perfect matching. -/
variable {H : Host} {k : Nat} {C P : List Nat}

theorem walk.initial {T : List Nat} (p : H.walk (P++T)) : H.walk P := by
  induction P with
  | nil => exact True.intro
  | cons a s ih =>
    cases s with
    | nil => exact True.intro
    | cons b t => exact ⟨p.1,ih p.2⟩

namespace cycle
variable (c : H.cycle k C)
include c

theorem fixedSuffix {P : List Nat} (r : Nat) (fuel : Nat) {x y : Nat} (sub : x::y::P ⊆ C)
    (d : (x::y::P).Nodup) (route : H.walk (x::y::P))
    (length : C.length≤(x::y::P).length+fuel)
    (tail : r∈y::P)
    (first : r=y ∨ ∃ v∈y::P, H.adj r v)
    (sat : ∀ u∈y::P, u≠r → ∀ v∈C, H.adj u v → v∈x::y::P)
    (sat' : ∀ u∈P, u≠r → ∀ v∈C, H.adj u v → v∈y::P) :
    ∃ Q, C.Perm (Q++x::y::P) ∧ H.walk (Q++x::y::P) := by
  have xc : x∈C := sub (by simp)
  have yc : y∈C := sub (by simp)
  have nx := (List.nodup_cons.mp d).1
  have xy : H.adj x y := route.1
  obtain ⟨z,zc,xz,zy⟩ := c.other xc y
  by_cases old : z∈x::y::P
  · have zx : z≠x := fun e => H.ir (e ▸ xz)
    have zp := (List.mem_cons.mp ((List.mem_cons.mp old).resolve_left zx)).resolve_left zy
    have e : z=r := by
      by_cases eq : z=r
      · exact eq
      · exact False.elim (nx (sat' z zp eq x xc (H.sym xz)))
    subst z
    obtain ⟨w,wp,rw⟩ := first.resolve_left zy
    have wc := sub (List.mem_cons_of_mem _ wp)
    have wx : w≠x := fun e => nx (e ▸ wp)
    have back : C ⊆ x::y::P := by
      apply c.connected (fun t => t∈x::y::P) ⟨x,xc,by simp⟩
      intro u hu up v hv uv
      rcases List.mem_cons.mp up with rfl|j
      · rcases c.saturated xc yc zc zy.symm xy xz hv uv with a|a
        · exact a.symm ▸ (by simp)
        · exact a.symm ▸ old
      by_cases eq : u=r
      · subst u
        rcases c.saturated zc wc xc wx rw (H.sym xz) hv uv with a|a
        · exact a.symm ▸ List.mem_cons_of_mem _ wp
        · exact a.symm ▸ (by simp)
      · exact sat u j eq v hv uv
    exact ⟨[],(List.perm_ext_iff_of_nodup c.nd d).mpr (fun _ => ⟨fun h => back h,fun h => sub h⟩),route⟩
  · have low := missLength d sub zc old
    cases fuel with
    | zero => omega
    | succ t =>
      have sub' : z::x::y::P ⊆ C :=
        fun {_} h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ zc) (fun h => sub h)
      obtain ⟨Q,q,p⟩ := fixedSuffix r t sub' (List.nodup_cons.mpr ⟨old,d⟩) ⟨H.sym xz,route⟩
        (by simp only [List.length_cons] at length ⊢; omega) (List.mem_cons_of_mem _ tail) (by
        rcases first with j|⟨v,hv,ev⟩
        · subst r
          exact Or.inr ⟨x,by simp,H.sym xy⟩
        · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,ev⟩) (by
        intro u up ur v vc uv
        rcases List.mem_cons.mp up with rfl|h
        · rcases c.saturated xc zc yc zy xz xy vc uv with a|a
          · exact a.symm ▸ (by simp)
          · exact a.symm ▸ (by simp)
        · exact List.mem_cons_of_mem _ (sat u h ur v vc uv)) sat
      exact ⟨Q++[z],by simpa only [List.append_assoc,List.singleton_append] using q,
        by simpa only [List.append_assoc,List.singleton_append] using p⟩
termination_by fuel


theorem removePair {x y : Nat} (xc : x∈C) (yc : y∈C) (e : H.adj x y) :
    ∃ z∈C, H.adj y z ∧ ∃ m : List Edge, m.length=k-1 ∧
      (∀ e∈m, H.adj e.1 e.2) ∧ x∈ends m ∧ C.Perm (ends m++[z,y]) := by
  obtain ⟨z,zc,yz,zx⟩ := c.other yc x
  have zy : z≠y := fun g => H.ir (g ▸ yz)
  have xy : x≠y := fun g => H.ir (g ▸ e)
  have sub : [z,y] ⊆ C := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl
    · exact zc
    · exact yc
  obtain ⟨Q,p,w⟩ := c.fixedSuffix y C.length sub (by simp [zy])
    ⟨H.sym yz,True.intro⟩ (by omega) (by simp) (Or.inl rfl) (by simp) (by simp)
  have l := p.length_eq
  have v := c.len
  simp only [List.length_append,List.length_cons,List.length_nil] at l
  obtain ⟨m,eq,a⟩ := pairWalk (walk.initial w) (k:=k-1) (by omega)
  rw [eq] at p l
  rw [endsLen] at l
  refine ⟨z,zc,yz,m,by omega,a,?_,p⟩
  exact (List.mem_append.mp (p.subset xc)).resolve_right (by simp [xy,zx.symm])

end cycle
end
end Even.Host
