import ElevenAtlasSharpData
import PentEscapeFrame

namespace CubicTrap.HaarPentagon.ElevenAtlasSharp
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 ElevenAtlas
open private depth state successors safe no_contact from ElevenAtlasSharpData
private abbrev V := Vertex 11
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem locate {n : Nat} {S Q : List V} (run : Rotations (adj (5 : ZMod 11)) n S Q)
    (origin : S=seed) (shorter : n<8) : ∃i<223,depth i≤n ∧ state i=Q := by
  induction run with
  | start => exact ⟨0,by decide,by decide,origin.symm⟩
  | @right n _ _ _ pre mv ih =>
      obtain ⟨i,_,di,eq⟩ := ih origin (by omega)
      have sm : i<125 := by by_contra! h; simp [depth,show ¬i<1 by omega,show ¬i<5 by omega,
        show ¬i<13 by omega,show ¬i<25 by omega,show ¬i<43 by omega,show ¬i<73 by omega,not_lt.mpr h] at di; omega
      obtain ⟨j,jb,dj,eqj⟩ := successors sm (List.mem_append_left _ (eq.symm ▸ mv))
      exact ⟨j,jb,by omega,eqj⟩
  | @left n _ _ _ pre mv ih =>
      obtain ⟨i,_,di,eq⟩ := ih origin (by omega)
      have sm : i<125 := by by_contra! h; simp [depth,show ¬i<1 by omega,show ¬i<5 by omega,
        show ¬i<13 by omega,show ¬i<25 by omega,show ¬i<43 by omega,show ¬i<73 by omega,not_lt.mpr h] at di; omega
      obtain ⟨j,jb,dj,eqj⟩ := successors sm (List.mem_append_right _ (List.mem_map.mpr ⟨_,eq.symm ▸ mv,rfl⟩))
      exact ⟨j,jb,by omega,eqj⟩

theorem lower_bound {n : Nat} {Q : List V} (run : Rotations (adj (5 : ZMod 11)) n seed Q)
    {z : V} (tip : IsEnd Q z) (hit : adj (5 : ZMod 11) z (atlasHole 5 4)=true) : 8≤n := by
  by_contra! shorter
  obtain ⟨i,ib,_,rfl⟩ := locate run rfl shorter
  have hn := no_contact i ib
  have c : sees (5 : ZMod 11) 4 (labels i)=true := by
    rcases tip with hd|tl
    · change ((labels i).map vtx).head? = some z at hd
      cases h : (labels i).head? with
      | none => simp [h] at hd
      | some x => simp [h] at hd; simp [sees,h,hd,hit]
    · change ((labels i).map vtx).getLast? = some z at tl
      cases h : (labels i).getLast? with
      | none => simp [h] at tl
      | some x => simp [h] at tl; simp [sees,h,tl,hit]
  simp [safe,c] at hn

theorem achieved : ∃ m≤8,∃Q z,Rotations (adj (5 : ZMod 11)) m seed Q ∧
    IsEnd Q z ∧ adj 5 z (atlasHole 5 4)=true :=
  verify_sound (code:=10024039727043340619) (P:=labels 0) (by decide +kernel)

theorem path_data : seed.Nodup ∧ EdgeChain (adj (5 : ZMod 11)) seed ∧
    (∀v : V,v∈seed ↔ v≠atlasHole 5 4) ∧
    (∀v : V,v.2=2 → ¬Uses seed v (mate (5 : ZMod 11) v)) := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · change seed.Chain' _; decide +kernel
  · decide +kernel
  · unfold Uses; decide +kernel

/-- The extremal witness begins in the same adverse normal form as the upper bound. -/
theorem adverse_strip :
    let D := frameRim (frame (5 : ZMod 11)) (vtx 0)
    let H := frameRim (frame (5 : ZMod 11)) ((mate 5 (vtx 2)).1,4)
    let K := seed.take 2
    let R := seed.drop 5
    orderOf (5 : ZMod 11)=5 ∧ mate 5 (H.f 0)=atlasHole 5 4 ∧
    mate 5 (H.f 3)=D.f 2 ∧ K.head?=some (D.f 0) ∧ K.getLast?=some (D.f 1) ∧
    R≠[] ∧ seed=K++D.f 2::D.f 3::D.f 4::R := by
  dsimp only
  constructor
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasSharp
#print axioms CubicTrap.HaarPentagon.ElevenAtlasSharp.lower_bound
#print axioms CubicTrap.HaarPentagon.ElevenAtlasSharp.achieved
