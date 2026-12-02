import GuardedProduct
import CycleContact
import PentCore
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape

variable {α ι : Type} {e : α → α → Bool}

/-- Right rotations for which the specified matching edge stays absent. -/
abbrev ShieldRoot (g : Frame α ι e) (f : α) :=
  Relation.ReflTransGen (fun P Q : List α => Q ∈ rightMoves e P ∧ ¬Uses Q f (g.mate f))

abbrev ShieldGrowth (g : Frame α ι e) (f : α) (P : List α) :=
  ∃ Q z x, ShieldRoot g f P Q ∧ Q.getLast?=some z ∧ x∉P ∧ e z x=true

def shieldBlocks (g : Frame α ι e) (f : α) (P : List α) : Set ι :=
  {b | ∃Q z, ShieldRoot g f P Q ∧ Q.getLast?=some z ∧ g.block z=b}

theorem ShieldRoot.ordinary {g : Frame α ι e} {f : α} {P Q : List α}
    (r : ShieldRoot g f P Q) : Rooted e P Q := by
  induction r with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step.1

theorem ShieldRoot.guarded {g : Frame α ι e} {f : α} {P Q : List α}
    (r : ShieldRoot g f P Q) : HaarPentagon.GuardedTurns e (fun X => ¬Uses X f (g.mate f)) P Q := by
  induction r with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨.inl step.1,step.2⟩

private theorem ShieldRoot.safe {g : Frame α ι e} {f : α} {P Q : List α}
    (r : ShieldRoot g f P Q) (safe : ¬Uses P f (g.mate f)) : ¬Uses Q f (g.mate f) := by
  cases r with
  | refl => exact safe
  | tail _ step => exact step.2

private theorem quiet_protected (g : Frame α ι e) (f : α) {P Q : List α}
    (r : Quiet g P Q) (safe : ¬Uses P f (g.mate f)) : ShieldRoot g f P Q := by
  classical
  have marked := (marked_pair g.mate g.invol f (g.mate f)).mpr rfl
  induction r with
  | refl => exact .refl
  | @tail X Y prev step ih =>
    have old : s(f,g.mate f) ∉ matchingEdges g.mate X := fun mem =>
      safe ((Multiset.mem_filter.mp ((Quiet.signature prev).symm ▸ mem)).1)
    have new : ¬Uses Y f (g.mate f) := fun used => old
      (step.2.symm ▸ Multiset.mem_filter.mpr ⟨used,marked⟩)
    exact ih.tail ⟨step.1,new⟩

private theorem cross_safe (g : Frame α ι e) (f : α) {Q T : List α} {u : α}
    (c : Cross g Q T u) (old : ¬Uses Q f (g.mate f))
    (other : s(f,g.mate f) ≠ s(u,g.mate u)) : ¬Uses T f (g.mate f) := by
  classical
  have marker := (marked_pair g.mate g.invol f (g.mate f)).mpr rfl
  have om : s(f,g.mate f)∉matchingEdges g.mate Q := fun mem => old (Multiset.mem_filter.mp mem).1
  intro used
  have new : s(f,g.mate f)∈matchingEdges g.mate T := Multiset.mem_filter.mpr ⟨used,marker⟩
  rcases c.kind with ⟨_,_,_,gain,_⟩|⟨_,_,_,loss,_⟩
  · rw [gain] at new
    exact other (Multiset.mem_singleton.mp ((Multiset.mem_add.mp new).resolve_left om))
  · exact om (loss ▸ Multiset.mem_add.mpr (.inl new))

private theorem route_or_shield (g : Frame α ι e) {f u z : α} {P Q : List α}
    (safe : ¬Uses P f (g.mate f)) (arr : ShieldRoot g f P Q)
    (leg : EdgeChain e Q) (last : Q.getLast?=some z)
    (route : ∃R T, Quiet g Q R ∧ Cross g R T u) :
    g.block u=g.block z ∧ (g.block (g.mate u) ∈ shieldBlocks g f P ∨
      s(f,g.mate f)=s(u,g.mate u)) := by
  obtain ⟨R,T,quiet,cross⟩ := route
  have block := (quiet.block g leg).trans (cross_blocks cross).1
  rw [last] at block
  refine ⟨(Option.some.inj block).symm,?_⟩
  by_cases eqv : s(f,g.mate f)=s(u,g.mate u)
  · exact .inr eqv
  left
  have r := arr.trans (quiet_protected g f quiet (ShieldRoot.safe arr safe))
  have next := r.tail ⟨cross.move,cross_safe g f cross (ShieldRoot.safe r safe) eqv⟩
  have dst := (cross_blocks cross).2
  cases h : T.getLast? with
  | none => simp [h] at dst
  | some a => exact ⟨T,a,next,h,by simpa [h] using dst⟩

/-- The only potential missing second neighbour in the protected endpoint
support is the other end of the deleted quotient edge. -/
theorem shield_departures (g : Frame α ι e) (f : α) {P : List α}
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length) (safe : ¬Uses P f (g.mate f))
    (stuck : ¬ShieldGrowth g f P) (i : shieldBlocks g f P) :
    ∃u v, u≠v ∧ g.block u=i.val ∧ g.block v=i.val ∧
      (g.block (g.mate u)∈shieldBlocks g f P ∨ s(f,g.mate f)=s(u,g.mate u)) ∧
      (g.block (g.mate v)∈shieldBlocks g f P ∨ s(f,g.mate f)=s(v,g.mate v)) := by
  obtain ⟨Q,z,r,hz,ib⟩ := i.property
  have rr := (ShieldRoot.ordinary r).reach
  have pm := reach_perm rr
  have lg := reach_path g.symm leg rr
  rcases two_routes_local g (pm.nodup_iff.mpr nd) lg hz (pm.length_eq ▸ long) with
    ⟨R,y,x,q,hy,absent,adj⟩|⟨u,v,ne,first,second⟩
  · exact (stuck ⟨R,y,x,r.trans (quiet_protected g f q (ShieldRoot.safe r safe)),hy,
      fun mem => absent (pm.mem_iff.mpr mem),adj⟩).elim
  obtain ⟨bu,du⟩ := route_or_shield g safe r lg hz first
  obtain ⟨bv,dv⟩ := route_or_shield g safe r lg hz second
  exact ⟨u,v,ne,bu.trans ib,bv.trans ib,du,dv⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.shield_departures
