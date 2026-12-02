import TerminalRootReturn

namespace CubicTrap.PentagonFactor.TerminalPentagon
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.follow_arc from ArcTurn
open private CubicTrap.Alternating.split_uses from LadderDegree
variable {α ι : Type} {e : α → α → Bool}

private theorem identify (g : Frame α ι e) (B : Rim e g.mate) {P : List α} (b : Bool)
    (nd : P.Nodup) (tip : P.head?=some (B.f (if b then 4 else 2)))
    (pat : MateForms.Pattern g B P (if b then 23 else 27) false false) :
    ∃ W, P=traversal b g B++W ∧ W.head?=some (g.mate (B.f 3)) := by
  have used := (pat.2 3).mpr (by decide)
  suffices shape : ∃W, P=traversal b g B++W by
    obtain ⟨W,sp⟩ := shape
    let pre (b : Bool) := ((order b).take 4).map B.f
    have sp' : P=pre b++B.f 3::W := by rw [sp]; cases b <;> rfl
    rw [sp',CubicTrap.Alternating.split_uses _ _ _ _ (sp' ▸ nd)] at used
    refine ⟨W,sp,used.resolve_left ?_⟩
    cases b
    · exact fun eqv => (B.external 3 4).symm (Option.some.inj eqv)
    · exact fun eqv => (B.external 3 2).symm (Option.some.inj eqv)
  cases b
  · have distinct := List.Nodup.map B.f.injective (by decide : ([2,1,0,4,3] : List (Fin 5)).Nodup)
    exact CubicTrap.HaarPentagon.follow_arc nd tip distinct
      (uses_symm ((pat.1 1).mpr (by decide))) (uses_symm ((pat.1 0).mpr (by decide)))
      (uses_symm ((pat.1 4).mpr (by decide))) (uses_symm ((pat.1 3).mpr (by decide)))
  · have distinct := List.Nodup.map B.f.injective (by decide : ([4,0,1,2,3] : List (Fin 5)).Nodup)
    exact CubicTrap.HaarPentagon.follow_arc nd tip distinct
      ((pat.1 4).mpr (by decide)) ((pat.1 0).mpr (by decide))
      ((pat.1 1).mpr (by decide)) ((pat.1 2).mpr (by decide))

/-- A full-rule failure in either one-attachment pattern forces its actual
exterior path to be trapped, and even an edge from a reachable tip back
to its fixed exterior root is excluded. -/
theorem failed_one_attachment [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate)
    (P : List α) (h : α) (b : Bool) (nd : P.Nodup) (legal : EdgeChain e P)
    (sup : ∀v,v∈P ↔ v≠h) (hole : g.mate (B.f 1)=h)
    (tip : P.head?=some (B.f (if b then 4 else 2)))
    (pat : MateForms.Pattern g B P (if b then 23 else 27) false false)
    (fail : ¬TwoExchangeExposure e P h) :
    ∃ W, P=traversal b g B++W ∧ W.head?=some (g.mate (B.f 3)) ∧
      ¬CanGrowRight e W ∧ (∀T z, Rooted e W T → T.getLast?=some z →
        e z (g.mate (B.f 3))≠true) := by
  have unused : ¬Uses P (B.f 4) (g.mate (B.f 4)) := fun ed =>
    (by decide : MateForms.external false false 4≠true) ((pat.2 4).mp ed)
  obtain ⟨W,rfl,root⟩ := identify g B b nd tip pat
  have wi (i : Fin 5) (ne : i≠1) : g.mate (B.f i)∈W := by
    have diff : g.mate (B.f i)≠h := fun v => ne (B.f.injective (g.invol.injective (v.trans hole.symm)))
    refine (List.mem_append.mp ((sup _).mpr diff)).resolve_left ?_
    intro m
    obtain ⟨j,_,eqv⟩ := List.mem_map.mp m
    exact B.external i j eqv.symm
  have len : 2≤W.length := by
    have i := wi 0 (by decide)
    have j := wi 2 (by decide)
    have diff : g.mate (B.f 0)≠g.mate (B.f 2) := fun eqv =>
      (by decide : (0:Fin 5)≠2) (B.f.injective (g.invol.injective eqv))
    cases W with
    | nil => contradiction
    | cons a l => cases l with
      | nil => exact (diff ((List.mem_singleton.mp i).trans (List.mem_singleton.mp j).symm)).elim
      | cons => simp
  refine ⟨W,rfl,root,?_,?_⟩
  · intro grow
    obtain ⟨U,V,pre,pm,budget,leg,z,hz,ed⟩ := growth_repair g B b W hole root len nd legal sup unused grow
    exact fail ⟨U,V,pre.reach,pm,budget,leg,V,z,.start,hz,ed⟩
  · intro T z run tl ed
    obtain ⟨U,V,Q,pre,pm,budget,leg,_,mv,_,last,hit⟩ :=
      return_repair g B b W hole root nd legal sup unused ⟨T,z,run,tl,ed⟩
    exact fail ⟨U,V,pre.reach,pm,budget,leg,Q,B.f 1,.right .start mv,.inr last,hit⟩
end CubicTrap.PentagonFactor.TerminalPentagon
#print axioms CubicTrap.PentagonFactor.TerminalPentagon.failed_one_attachment
