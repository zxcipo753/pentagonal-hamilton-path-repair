import TerminalPentagon

namespace CubicTrap.PentagonFactor.TerminalPentagon
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation
open private CubicTrap.Alternating.split_uses from LadderDegree
variable {α ι : Type} {e : α → α → Bool}

private theorem standardize [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate) (b : Bool) (T : List α) :
    Reach (withoutEdge e (B.f 4) (g.mate (B.f 4))) (traversal b g B++T) (traversal false g B++T) := by
  cases b with
  | false => exact .start
  | true =>
    let k := withoutEdge e (B.f 4) (g.mate (B.f 4))
    have adj : k (B.f 4) (B.f 3)=true := CubicTrap.PentagonFactor.clear_rim g _ _ _
      ((B.adj 4 _).mpr (.inl rfl)) (B.external 4 3).symm
    have step : (traversal false g B).reverse ∈ rightMoves k (traversal true g B).reverse := by
      change [B.f 3,B.f 4,B.f 0,B.f 1,B.f 2]∈rightMoves k [B.f 3,B.f 2,B.f 1,B.f 0,B.f 4]
      rw [rightMoves]; simp only [List.getLast?_cons_cons,List.getLast?_singleton]
      exact turnsFrom_iff.mpr ⟨[],B.f 3,[B.f 2,B.f 1,B.f 0,B.f 4],rfl,adj,rfl⟩
    have right : Rooted k (traversal true g B).reverse (traversal false g B).reverse := .tail .refl step
    simpa using CubicTrap.PentagonFactor.flip_reach (rooted_prefix T.reverse right).reach

/-- Even a nongrowing exterior arm allows a repair if an attainable tip
sees its own root. Both the exchange and subsequent turn keep the far
matching edge absent. -/
theorem return_repair [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate) (b : Bool)
    (W : List α) {h : α} (hole : g.mate (B.f 1)=h) (root : W.head?=some (g.mate (B.f 3))) :
    let C := (order b).map B.f
    (C++W).Nodup → EdgeChain e (C++W) → (∀v, v∈C++W ↔ v≠h) →
    (¬Uses (C++W) (B.f 4) (g.mate (B.f 4))) →
    (∃T z, Rooted e W T ∧ T.getLast?=some z ∧ e z (g.mate (B.f 3))=true) →
    ∃U V Q, HaarPentagon.GuardedTurns e (fun T => ¬Uses T (B.f 4) (g.mate (B.f 4))) (C++W) U ∧
      U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ ¬Uses V (B.f 4) (g.mate (B.f 4)) ∧
      Q∈rightMoves e V ∧ ¬Uses Q (B.f 4) (g.mate (B.f 4)) ∧ Q.getLast?=some (B.f 1) ∧ e (B.f 1) h=true := by
  intro C nd legal sup unused closes
  obtain ⟨T,z,run,tl,closed⟩ := closes
  let k := withoutEdge e (B.f 4) (g.mate (B.f 4))
  let A := [B.f 3,B.f 4,B.f 0,B.f 1,B.f 2]
  have mem (i : Fin 5) : B.f i∈C := port_mem b g B i
  have away (v : α) (hv : v∈W) : v≠B.f 4 :=
    fun eqv => (List.nodup_append.mp nd).2.2 (mem 4) (eqv ▸ hv)
  have safe := run.change_relation (k:=k) (fun z hz x hx ed =>
    withoutEdge_external e [B.f 4] (by simp) z (by simpa using away z hz)
      x (by simpa using away x hx) ed)
  have std := tailReach (rooted_prefix C safe).reach (standardize g B b T)
  have trace := shielded_trace unused std
  have reached := trace.reach
  have reg := reach_path g.symm legal reached
  have clean := (reach_perm reached).nodup_iff.mpr nd
  have shape : (traversal false g B++T).reverse = T.reverse++A := by rw [List.reverse_append]; rfl
  have sr := shape ▸ List.nodup_reverse.mpr clean
  have lg : EdgeChain e (T.reverse++A) := shape ▸ List.chain'_reverse.mpr (reg.imp (fun x y ed => g.symm x y ed))
  have m2 : g.mate (B.f 2)∈T := by
    apply (reach_perm run.reach).mem_iff.mpr
    have ne : g.mate (B.f 2)≠h := fun eqv => (by decide : (2:Fin 5)≠1)
      (B.f.injective (g.invol.injective (eqv.trans hole.symm)))
    have off : g.mate (B.f 2)∉C := by
      intro hm
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
      exact B.external 2 i hi.symm
    exact (List.mem_append.mp ((sup _).mpr ne)).resolve_left off
  obtain ⟨D,_,perm,budget,newleg⟩ := rehang_cycle g.symm (run.head.trans root) tl closed
    (show A.head?=some (B.f 3) from rfl) (show A.getLast?=some (B.f 2) from rfl)
    sr lg ⟨_,m2,(B.adj 2 _).mpr (.inr (.inr rfl))⟩
  let V := D.reverse++[B.f 2,B.f 1,B.f 0,B.f 4,B.f 3]
  let Q := D.reverse++[B.f 2,B.f 3,B.f 4,B.f 0,B.f 1]
  have oldU : (T.reverse++A).reverse=traversal false g B++T := by
    simpa only [List.reverse_reverse] using congrArg List.reverse shape.symm
  have newV : (A++D).reverse=V := by rw [List.reverse_append]; rfl
  have pv : Pivot e V (B.f 3) (B.f 2) (B.f 1) Q :=
    ⟨by simp [V],(B.adj 3 _).mpr (.inl rfl),D.reverse,[B.f 0,B.f 4,B.f 3],rfl,rfl⟩
  have vn : V.Nodup := newV ▸ List.nodup_reverse.mpr (perm.nodup_iff.mp sr)
  have safeV : ¬Uses V (B.f 4) (g.mate (B.f 4)) := by
    let J := D.reverse++[B.f 2,B.f 1,B.f 0]
    have eqv : V=J++B.f 4::[B.f 3] := by simp [V,J,List.append_assoc]
    rw [eqv,CubicTrap.Alternating.split_uses J [B.f 3] _ _ (eqv ▸ vn)]
    simp [J,(B.external 4 0).symm,(B.external 4 3).symm]
  have unchanged : s(B.f 4,g.mate (B.f 4))≠s(B.f 2,B.f 3) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ht|ht
    · exact (B.external 4 3) ht.2
    · exact (B.external 4 2) ht.2
  exact ⟨_,V,Q,trace,oldU ▸ newV ▸ (List.reverse_perm _).trans (perm.trans (List.reverse_perm _).symm),
    oldU ▸ newV ▸ (by simpa only [AtMost,reverse_edges] using budget),
    newV ▸ List.chain'_reverse.mpr (newleg.imp (fun _ _ ed => g.symm _ _ ed)),safeV,pv.move,
    pv.keeps_absent safeV unchanged,pv.last,(B.adj 1 _).mpr (.inr (.inr hole.symm))⟩

end CubicTrap.PentagonFactor.TerminalPentagon
#print axioms CubicTrap.PentagonFactor.TerminalPentagon.return_repair
