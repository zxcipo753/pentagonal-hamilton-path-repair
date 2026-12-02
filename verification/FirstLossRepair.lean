import OpenPentagonShape
import SwitchNormal

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.Alternating.pair_mem from LadderLocal
variable {α ι : Type} {e : α → α → Bool}

/-- With the opposite end moving, a proper pivot at an internal vertex
has no fourth neighbour outside the path in a subcubic graph. -/
private theorem no_outside {P Q : List α} {root x y z h : α}
    (lg : EdgeChain e P) (nd : P.Nodup) (head : P.head?=some root)
    (symm : ∀u v,e u v=true → e v u=true) (sub : CubicTrap.SwitchGeometry.Subcubic e)
    (pv : Pivot e P z x y Q) (nr : root≠x) (zy : z≠y) (off : h∉P) (adj : e x h=true) : False := by
  obtain ⟨last,arc,L,T,ord,_⟩ := pv
  have ne : L≠[] := by
    rintro rfl
    simp only [List.nil_append] at ord
    exact nr (Option.some.inj (head.symm.trans (ord ▸ rfl)))
  obtain ⟨M,w,split⟩ := List.eq_nil_or_concat L |>.resolve_left ne
  have p : P=M++w::x::y::T := by simpa [split,List.concat_eq_append,List.append_assoc] using ord
  have ul : Uses P w x := p ▸ CubicTrap.Alternating.pair_mem M w x _
  have ur : Uses P x y := ord ▸ CubicTrap.Alternating.pair_mem L x y _
  have cz : (y::T).getLast?=some z := by simpa [p] using last
  have mem := List.mem_of_getLast? cz
  have distinct := (List.nodup_cons.mp (List.nodup_append.mp (p ▸ nd)).2.1).1
  have wz : w≠z := fun eqv => distinct (List.mem_cons_of_mem x (eqv ▸ mem))
  have wy : w≠y := fun eqv => distinct (by simp [eqv])
  have wh : w≠h := fun eqv => off (eqv ▸ uses_mem ul)
  have yh : y≠h := fun eqv => off (eqv ▸ uses_mem_right ur)
  have zh : z≠h := fun eqv => off (eqv ▸ List.mem_of_getLast? last)
  exact (sub x w y z h (symm _ _ (uses_legal symm lg ul)) (uses_legal symm lg ur) (symm _ _ arc) adj).elim wy
    (fun u => u.elim wz (fun v => v.elim wh (fun a => a.elim zy.symm (fun b => b.elim yh zh))))

/-- An opposite-end rotation cannot remove the crossing whose mate sees
the hole, or more generally any vertex outside the rotated support. -/
theorem hole_contact_survives (g : Frame α ι e) (B : Rim e g.mate) {P Q : List α} {t : Port} {h : α}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (B.f 0))
    (sat : ∀i,Uses P (B.f i) (g.mate (B.f i))) (mv : Q.reverse∈rightMoves e P.reverse)
    (off : h∉P) (adj : e (g.mate (B.f t)) h=true) : Uses Q (B.f t) (g.mate (B.f t)) := by
  by_contra lost
  obtain ⟨z,pv,_,_,_,_,_⟩ := opposite_loss g B nd lg tip sat mv lost
  have zy : z≠B.f t := by
    intro same
    have bal := pv.balance
    simp only [reverse_edges,same,add_left_inj] at bal
    exact lost (show s(B.f t,g.mate (B.f t))∈edges Q from bal ▸ sat t)
  exact no_outside (List.chain'_reverse.mpr (lg.imp (fun _ _ a => g.symm _ _ a)))
    (List.nodup_reverse.mpr nd) (by simpa using tip : P.reverse.head?=some (B.f 0)) g.symm
    (CubicTrap.SwitchGeometry.frame_subcubic g) pv (B.external t 0).symm zy
    (by simpa using off) adj

/-- At a saturated hole target the first opposite-end loss already suffices:
all four surviving mates can be exposed and the prescribed contact survives.
The equalities track every matching change, including the protected edge. -/
theorem first_loss_repair (g : Frame α ι e) (B : Rim e g.mate) {P Q : List α} {j t : Port} {h : α}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (B.f 0))
    (sat : ∀i,Uses P (B.f i) (g.mate (B.f i))) (mv : Q.reverse∈rightMoves e P.reverse)
    (lost : ¬Uses Q (B.f j) (g.mate (B.f j))) (off : h∉P) (adj : e (g.mate (B.f t)) h=true) :
    ∃ U V T, Reach e Q U ∧ U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ Reach e V T ∧
      IsEnd T (g.mate (B.f t)) ∧ matchingEdges g.mate Q=matchingEdges g.mate U ∧
      (matchingEdges g.mate U=matchingEdges g.mate V ∨ matchingEdges g.mate U=matchingEdges g.mate V+{s(B.f t,g.mate (B.f t))}) ∧
      matchingEdges g.mate Q=matchingEdges g.mate T+{s(B.f t,g.mate (B.f t))} := by
  obtain ⟨_,_,head,last,keep,one,four⟩ := opposite_loss g B nd lg tip sat mv lost
  have pre : Reach e P Q := by simpa only [List.reverse_reverse] using Reach.left Reach.start mv
  have ut := hole_contact_survives g B nd lg tip sat mv off adj
  have diff : t≠j := fun eqv => lost (eqv ▸ ut)
  obtain ⟨a,b,c,X,Y,uniq,ok,shape⟩ := open_pentagon_shape g B ((reach_perm pre).nodup_iff.mpr nd) head last one four keep
  subst Q
  exact once_open_access g B uniq ok diff (reach_path g.symm lg pre) ut

/-- The repair from the opened layout uses at most one turn on either
side of the exchange and keeps the indicated far matching edge absent
in every intermediate ordering. -/
theorem first_loss_guarded (g : Frame α ι e) (B : Rim e g.mate) {P Q : List α} {j t : Port} {h f : α}
    (nd : P.Nodup) (lg : EdgeChain e P) (tip : P.getLast?=some (B.f 0))
    (sat : ∀i,Uses P (B.f i) (g.mate (B.f i))) (mv : Q.reverse∈rightMoves e P.reverse)
    (lost : ¬Uses Q (B.f j) (g.mate (B.f j))) (off : h∉P) (adj : e (g.mate (B.f t)) h=true)
    (protectedQ : ¬Uses Q f (g.mate f)) :
    ∃ U V T, (Q=U ∨ U∈rightMoves e Q) ∧ U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧
      (V=T ∨ T∈rightMoves e V) ∧ IsEnd T (g.mate (B.f t)) ∧
      ∀F∈[Q,U,V,T], ¬Uses F f (g.mate f) := by
  classical
  obtain ⟨_,_,head,last,keep,one,four⟩ := opposite_loss g B nd lg tip sat mv lost
  have pre : Reach e P Q := by simpa only [List.reverse_reverse] using Reach.left Reach.start mv
  have ut := hole_contact_survives g B nd lg tip sat mv off adj
  have diff : t≠j := fun eqv => lost (eqv ▸ ut)
  obtain ⟨a,b,c,X,Y,uniq,ok,shape⟩ := open_pentagon_shape g B ((reach_perm pre).nodup_iff.mpr nd) head last one four keep
  have short := once_open_short g B uniq ok diff (shape ▸ reach_path g.symm lg pre) (shape ▸ ut)
  rw [← shape] at short
  obtain ⟨U,V,T,_,pm,cost,leg,_,tipT,s₁,s₂,s₃,step₁,step₂⟩ := short
  have no : s(f,g.mate f)∉matchingEdges g.mate Q := fun mem => protectedQ (Multiset.mem_filter.mp mem).1
  have lift {A : List α} (hn : s(f,g.mate f)∉matchingEdges g.mate A) :
      ¬Uses A f (g.mate f) := fun u => hn (Multiset.mem_filter.mpr ⟨u,(marked_pair _ g.invol ..).mpr rfl⟩)
  have su : s(f,g.mate f)∉matchingEdges g.mate U := s₁ ▸ no
  have sv : s(f,g.mate f)∉matchingEdges g.mate V := by
    rcases s₂ with eqv|eqv
    · exact eqv ▸ su
    · exact fun mem => su (eqv ▸ Multiset.mem_add.mpr (.inl mem))
  have st : s(f,g.mate f)∉matchingEdges g.mate T := fun mem => no (s₃ ▸ Multiset.mem_add.mpr (.inl mem))
  refine ⟨U,V,T,step₁,pm,cost,leg,step₂,tipT,?_⟩
  intro F hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> first | exact protectedQ | exact lift su | exact lift sv | exact lift st

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.hole_contact_survives
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.first_loss_repair
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.first_loss_guarded
