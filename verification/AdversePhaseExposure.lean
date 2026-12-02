import PackedPhases

namespace CubicTrap.PackedTurns
open HaarPentagon HaarPentagon.OriginalContact110 HaarPentagon.ElevenAtlas HaarPentagon.ElevenAtlasCoverage
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor RootMoves
open private CubicTrap.PackedTurns.before_byte CubicTrap.PackedTurns.last_byte from PackedPhysicalTurns
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation

private def Exposure (r : ZMod 11) (h : Vertex 11) (P : List (Vertex 11)) : Prop :=
  ∃m,∃Q z,Rotations (HaarPentagon.adj r) m P Q ∧ IsEnd Q z ∧ HaarPentagon.adj r z h=true

private theorem cycle_exposure (r : ZMod 11) {P : List (Vertex 11)} {h a b : Vertex 11}
    (law : EdgeChain (HaarPentagon.adj r) P) (span : ∀x,x∈P ↔ x≠h) (head : P.head?=some a)
    (last : P.getLast?=some b) (close : HaarPentagon.adj r b a=true) : Exposure r h P := by
  have inside : mate r h∈P := (span _).mpr (fun eqv=>(frame r).outside h (congrArg (frame r).block eqv))
  obtain ⟨Q,n,_,rot,tip⟩ := closed_expose_bounded law head last close inside
  exact ⟨n,Q,mate r h,rot,tip,(frame r).symm _ _ (((frame r).adj ..).mpr (.inl rfl))⟩

private theorem goal_exposure {r : ZMod 11} {edge : Nat→Nat→Bool} {h : Nat} {P : List Nat}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (ne : P≠[]) (small : ∀x∈P,x<110)
    (law : EdgeChain (HaarPentagon.adj r) (P.map vtx)) (span : ∀x,x∈P.map vtx ↔ x≠vtx h)
    (ok : goalUsing edge h (pair P)=true ∨ goalUsing edge h (pair P.reverse)=true) :
    Exposure r (vtx h) (P.map vtx) := by
  obtain ⟨a,ha⟩ : ∃a,P.head?=some a := Option.isSome_iff_exists.mp (by cases P <;> simp_all)
  obtain ⟨b,hb⟩ : ∃b,P.getLast?=some b := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have sa := small a (List.mem_of_mem_head? (by simp [ha]))
  have sb := small b (List.mem_of_getLast? hb)
  have hm : (P.map vtx).head?=some (vtx a) := by simp [ha]
  have lm : (P.map vtx).getLast?=some (vtx b) := by simp [hb]
  simp only [goalUsing,pair,List.reverse_reverse,CubicTrap.PackedTurns.before_byte small ha,
    CubicTrap.PackedTurns.last_byte small hb,Bool.or_eq_true] at ok
  have l (hit : edge a h=true) : Exposure r (vtx h) (P.map vtx) := ⟨0,_,_,.start,.inl hm,sound _ _ sa hit⟩
  have t (hit : edge b h=true) : Exposure r (vtx h) (P.map vtx) := ⟨0,_,_,.start,.inr lm,sound _ _ sb hit⟩
  rcases ok with ((o|o)|o)|((o|o)|o)
  · exact l o
  · exact t o
  · exact cycle_exposure r law span hm lm (sound _ _ sb o)
  · exact t o
  · exact l o
  · exact cycle_exposure r law span hm lm ((frame r).symm _ _ (sound _ _ sa o))

private theorem counted {α : Type} {e : α→α→Bool} {P Q : List α} (run : Reach e P Q) :
    ∃n,Rotations e n P Q := by
  induction run with
  | start => exact ⟨0,.start⟩
  | right _ mv ih => obtain ⟨n,step⟩:=ih; exact ⟨n+1,.right step mv⟩
  | left _ mv ih => obtain ⟨n,step⟩:=ih; exact ⟨n+1,.left step mv⟩

theorem repairTest_exposes {r : ZMod 11} {edge : Nat→Nat→Bool} (near : Nat→Fin 3→Nat) {h fuel : Nat} {P : List Nat}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (len : P.length=109) (small : ∀x∈P,x<110) (law : EdgeChain (HaarPentagon.adj r) (P.map vtx))
    (span : ∀x,x∈P.map vtx ↔ x≠vtx h) (ok : repairTest edge near h fuel (pair P)=true) :
    ∃m,∃Q z,Rotations (HaarPentagon.adj r) m (P.map vtx) Q ∧ IsEnd Q z ∧ HaarPentagon.adj r z (vtx h)=true := by
  obtain ⟨A,B,ap,bp,T,S,win⟩ := oneSwitchTest_sound sound near (goalUsing edge h) fuel len small ok
  have pre : Reach (HaarPentagon.adj r) (P.map vtx) (B.reverse.map vtx) :=
    tailReach T.reach (by simpa using CubicTrap.PentagonFactor.flip_reach S.reach)
  have pm : B.reverse.Perm P := B.reverse_perm.trans (bp.trans (A.reverse_perm.trans ap))
  have ne : B.reverse≠[] := by intro no; have eqv:=pm.length_eq; rw [no,len] at eqv; contradiction
  obtain ⟨n,Q,z,rot,tip,near⟩ := goal_exposure sound ne (fun x hx=>small x (pm.mem_iff.mp hx))
    (reach_path (frame r).symm law pre) (fun x=>(pm.map vtx).mem_iff.trans (span x)) (by simpa [or_comm] using win)
  obtain ⟨a,before⟩ := counted pre
  exact ⟨a+n,Q,z,before.trans rot,tip,near⟩

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.repairTest_exposes
