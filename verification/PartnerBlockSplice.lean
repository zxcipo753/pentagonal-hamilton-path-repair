import ArmInsertion
import FourGateTargets
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open CubicTrap.HaarPentagon
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.SaturatedRouting.center from FourGateTargets
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
variable {α ι : Type} {e : α → α → Bool}

/-- A matched root on one arm meets its partner on the other. When the
partner is already the opposite tip, one new matching edge suffices. -/
private theorem tip_link (A R : List α) {x u w : α}
    (sym : ∀a b,e a b=true → e b a=true) (au : A.head?=some u) (last : R.getLast?=some w)
    (edge : e w u=true) (leg : EdgeChain e (A.reverse++(x::R))) :
    let P:= A.reverse++(x::R); let Q:=(x::R)++A
    P.Perm Q ∧ AtMost 2 P Q ∧ Q.head?=some x ∧ EdgeChain e Q ∧
    (∀ z∈edges Q,z∈edges P ∨ z=s(w,u)) := by
  dsimp only
  have hA : A.reverse.getLast?=some u := by simpa using au
  have rn : R≠[] := by rintro rfl; simp at last
  have endR : (x::R).getLast?=some w :=
    (show ([x]++R).getLast?=R.getLast? from List.getLast?_append_of_ne_nil _ rn).trans last
  have old := PosaExchange.join_edges hA (show (x::R).head?=some x from rfl)
  rw [reverse_edges] at old
  have new := PosaExchange.join_edges endR au
  have l := List.chain'_append.mp leg
  refine ⟨((List.reverse_perm A).append_right _).trans List.perm_append_comm,
    ⟨edges A+edges (x::R),{s(u,x)},{s(w,u)},?_,?_,by simp,by simp⟩,rfl,
    PosaExchange.joins l.2.1 ((List.chain'_reverse.mp l.1).imp (fun _ _ a => sym _ _ a)) endR au edge,?_⟩
  · rw [old]; simp only [add_assoc,add_left_comm,add_comm]
  · rw [new]; simp only [add_assoc,add_left_comm,add_comm]
  · intro z hz
    rw [old,new] at *
    simp only [Multiset.mem_add,Multiset.mem_singleton] at *
    tauto

/-- Splice to a partner block from the other side, protecting an arbitrary
matching edge distinct from the new one. Neither saturation nor a return
to the root block is assumed. -/
theorem partner_block_splice (g : Frame α ι e) (A R : List α) {u x p f : α}
    (au : A.head?=some u) (ap : A.getLast?=some p) (loc : g.block p=g.block (g.mate u))
    (cross : g.mate u∈R) (notRoot : R.head?≠some (g.mate u))
    (nd : (A.reverse++(x::R)).Nodup) (leg : EdgeChain e (A.reverse++(x::R)))
    (distinct : s(f,g.mate f)≠s(u,g.mate u)) (shield : ¬Uses (A.reverse++(x::R)) f (g.mate f)) :
    ∃Q, (A.reverse++(x::R)).Perm Q ∧ AtMost 2 (A.reverse++(x::R)) Q ∧ Q.head?=some x ∧
      EdgeChain e Q ∧ ¬Uses Q f (g.mate f) := by
  let w:=g.mate u
  have wu : e w u=true := g.symm _ _ ((g.adj ..).mpr (.inl rfl))
  have clean := List.nodup_append.mp nd
  have dis {z : α} (az : z∈A) (rz : z∈R) := clean.2.2 (List.mem_reverse.mpr az) (.tail x rz)
  have um := List.mem_of_mem_head? (show u∈A.head? by simp [au])
  have pm := List.mem_of_getLast? ap
  by_cases term : R.getLast?=some w
  · obtain ⟨perm,cost,hd,chain,preserve⟩ := tip_link A R g.symm au term wu leg
    exact ⟨_,perm,cost,hd,chain,fun edge => (preserve _ edge).elim shield
      (fun eqv => distinct (eqv.trans (Sym2.eq_swap ..)))⟩
  · let C := frameRim g w
    have center : C.f 0=w := CubicTrap.PentagonFactor.SaturatedRouting.center g w
    have nr := (List.nodup_cons.mp clean.2.1).2
    have lr := (List.chain'_append.mp leg).2.1.tail
    obtain ⟨left,right⟩ : Uses R w (C.f 4) ∧ Uses R w (C.f 1) := by
      apply CubicTrap.PentagonFactor.forced_two nr cross (fun endz => endz.elim notRoot term)
      intro z used
      have touch := uses_legal g.symm lr used
      change e w z=true at touch
      rw [←center] at touch
      rcases (C.adj 0 z).mp touch with rim|rim|external
      · exact .inl rim
      · exact .inr rim
      · rw [center,show g.mate w=u from g.invol u] at external
        exact (dis um (external ▸ uses_mem_right used)).elim
    obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g C
      (loc.trans ((congrArg g.block center).symm.trans (CubicTrap.PentagonFactor.rim_blocks g C 0)))
    have attach (j : Fin 5) (used : Uses R w (C.f j)) (edge : e (C.f i) (C.f j)=true) :
        ∃Q, (A.reverse++(x::R)).Perm Q ∧ AtMost 2 (A.reverse++(x::R)) Q ∧ Q.head?=some x ∧
          EdgeChain e Q ∧ ¬Uses Q f (g.mate f) := by
      obtain ⟨Q,perm,cost,hd,chain,ps⟩ := insert_arm g.symm au ap leg used (g.symm _ _ wu) edge
      refine ⟨Q,perm,cost,hd,chain,fun bad => ?_⟩
      rcases ps _ bad with h|h|h
      · exact shield h
      · exact distinct h
      · have diff := g.outside f
        have matchBlock : g.block (C.f i)=g.block (C.f j) := (CubicTrap.PentagonFactor.rim_blocks g C i).trans
          (CubicTrap.PentagonFactor.rim_blocks g C j).symm
        rcases Sym2.eq_iff.mp h with z|z
        · exact diff ((congrArg g.block z.2).trans (matchBlock.symm.trans (congrArg g.block z.1).symm))
        · exact diff ((congrArg g.block z.2).trans (matchBlock.trans (congrArg g.block z.1).symm))
    fin_cases i
    · exact (dis pm (center ▸ cross)).elim
    · exact (dis pm (uses_mem_right right)).elim
    · exact attach 1 right ((C.adj ..).mpr (.inl rfl))
    · exact attach 4 left ((C.adj ..).mpr (.inr (.inl rfl)))
    · exact (dis pm (uses_mem_right left)).elim

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.partner_block_splice
