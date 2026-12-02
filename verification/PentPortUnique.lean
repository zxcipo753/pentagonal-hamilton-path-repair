import PentMatchingMove

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves
variable {α ι : Type} {e : α → α → Bool}

theorem proper_right_two_frame (g : Frame α ι e) {p : List α} {z : α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (last : p.getLast?=some z) (size : 2 ≤ p.length)
    (inside : ∀ x, e z x=true → x∈p) :
    ∃ q r, q≠r ∧ q≠p ∧ r≠p ∧ q∈rightMoves e p ∧ r∈rightMoves e p ∧
      ∀ t ∈ rightMoves e p, t=p ∨ t=q ∨ t=r := by
  classical
  let w := g.mate z
  let a := g.coord.symm (g.block z,(g.coord z).2-1)
  let b := g.coord.symm (g.block z,(g.coord z).2+1)
  have aw : a ≠ w := by
    intro h; apply g.outside z
    change g.block w = g.block z
    rw [←h]; simp [Frame.block,a]
  have bw : b ≠ w := by
    intro h; apply g.outside z
    change g.block w = g.block z
    rw [←h]; simp [Frame.block,b]
  have ab : a ≠ b := by
    intro h
    exact (show ∀ j : Fin 5, j-1 ≠ j+1 by decide) _ (congrArg Prod.snd (g.coord.symm.injective h))
  let N : Finset α := {w,a,b}
  have nAdj (x : α) : x∈N ↔ e z x=true := by
    rw [g.adj]
    simp only [N,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h|h|h)
      · exact .inl h
      · subst x
        apply Or.inr
        simp only [a,Equiv.apply_symm_apply]
        exact ⟨rfl,.inr (by simp)⟩
      · subst x
        apply Or.inr
        simp only [b,Equiv.apply_symm_apply]
        exact ⟨rfl,.inl trivial⟩
    · rintro (h|⟨hb,hr|hl⟩)
      · exact .inl h
      · right;right;apply g.coord.injective
        rw [show g.coord b = (g.block z,(g.coord z).2+1) by simp [b]]
        exact Prod.ext hb.symm hr
      · right;left;apply g.coord.injective
        have hh : (g.coord x).2 = (g.coord z).2-1 := by rw [hl]; simp
        rw [show g.coord a = (g.block z,(g.coord z).2-1) by simp [a]]
        exact Prod.ext hb.symm hh
  have nc : N.card=3 := by simp [N,aw.symm,bw.symm,ab]
  exact proper_right_two nd legal g.symm (g.loopless z) last size N nc nAdj
    (fun x hx => inside x ((nAdj x).mp hx))

/-- Directed use of the matching edge at u. The moving endpoint starts at
u and the inserted edge is the one from u to its mate. -/
def AddsPort (g : Frame α ι e) (p q : List α) (u : α) :=
  ∃ y, Pivot e p u (g.mate u) y q ∧ g.block y = g.block (g.mate u) ∧
    matchingEdges g.mate q = matchingEdges g.mate p + {s(u,g.mate u)} ∧
    s(u,g.mate u) ∉ matchingEdges g.mate p

/-- One rotation exits the current pentagon across the external edge at u. -/
structure Cross (g : Frame α ι e) (p q : List α) (u : α) : Prop where
  move : q ∈ rightMoves e p
  kind : AddsPort g p q u ∨ AddsPort g q p (g.mate u)

theorem cross_of_move (g : Frame α ι e) {p q} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (rot : q∈rightMoves e p)
    (sig : matchingEdges g.mate p ≠ matchingEdges g.mate q) : ∃ u, Cross g p q u := by
  cases last : p.getLast? with
  | none => simp [rightMoves,last] at rot
  | some z =>
    obtain ⟨x,y,piv⟩ := move_data last (g.loopless z) rot
    rcases pivot_trichotomy g legal piv with h|⟨rfl,bl,add⟩|⟨rfl,bl,add⟩
    · exact (sig h.2).elim
    · exact ⟨z,rot,Or.inl ⟨y,piv,bl,add,gain_fresh ((reach_perm (.right .start rot)).nodup_iff.mpr nd) add⟩⟩
    · refine ⟨g.mate y,rot,Or.inr ?_⟩
      rw [g.invol]
      exact ⟨z,piv.inverse g.symm legal,bl,add,gain_fresh nd add⟩

theorem cross_blocks {g : Frame α ι e} {p q u} (h : Cross g p q u) :
    p.getLast?.map g.block=some (g.block u) ∧ q.getLast?.map g.block=some (g.block (g.mate u)) := by
  rcases h.kind with ⟨y,hp,bl,_,_⟩|⟨z,hq,bl,_,_⟩
  · simp [hp.1,hp.last,bl]
  · simp [hq.1,hq.last,bl,g.invol u]

theorem Cross.flip {g : Frame α ι e} {p q u} (h : Cross g p q u)
    (legal : p.Chain' (fun a b => e a b=true)) : Cross g q p (g.mate u) := by
  rcases h.kind with add|add
  · obtain ⟨y,piv,bl,sig,fr⟩ := add
    refine ⟨(piv.inverse g.symm legal).move,Or.inr ?_⟩
    rw [g.invol]; exact ⟨y,piv,bl,sig,fr⟩
  · exact ⟨(Exists.choose_spec add).1.move,Or.inl add⟩

theorem cross_unique (g : Frame α ι e) {p p' q q' : List α} {u : α}
    (nd : p.Nodup) (nd' : p'.Nodup) (lp : p.Chain' (fun a b => e a b=true))
    (lp' : p'.Chain' (fun a b => e a b=true)) (perm : p.Perm p') (head : p.head?=p'.head?)
    (sig : matchingEdges g.mate p=matchingEdges g.mate p')
    (a : Cross g p q u) (b : Cross g p' q' u) : p=p' ∧ q=q' := by
  have ra : Reach e p q := .right .start a.move
  have rb : Reach e p' q' := .right .start b.move
  have qa := reach_perm ra
  have qb := reach_perm rb
  rcases a.kind with ⟨y,pa,_,_,fa⟩|⟨z,pa,_,ma,_⟩ <;>
    rcases b.kind with ⟨y',pb,_,_,fb⟩|⟨z',pb,_,mb,_⟩
  · have ep := path_rigidity g nd nd' lp lp' perm head (pa.1.trans pb.1.symm) sig
    subst p'; exact ⟨rfl,(pivot_unique nd pa pb).2⟩
  · exfalso;apply fa;rw [sig,mb]
    exact Multiset.mem_add.mpr (.inr (by simp [g.invol u,Sym2.eq_swap]))
  · exfalso;apply fb;rw [←sig,ma]
    exact Multiset.mem_add.mpr (.inr (by simp [g.invol u,Sym2.eq_swap]))
  · have ms : matchingEdges g.mate q = matchingEdges g.mate q' := by
      rw [ma,mb] at sig; exact add_right_cancel sig
    have ha := (right_change a.move).1
    have hb := (right_change b.move).1
    have eqv := path_rigidity g (qa.nodup_iff.mpr nd) (qb.nodup_iff.mpr nd')
      (reach_path g.symm lp ra) (reach_path g.symm lp' rb)
      (qa.trans (perm.trans qb.symm)) (ha.symm.trans (head.trans hb))
      (pa.1.trans pb.1.symm) ms
    subst q'; exact ⟨(pivot_unique (qa.nodup_iff.mpr nd) pa pb).2,rfl⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.cross_unique
#print axioms CubicTrap.PentagonFactor.proper_right_two_frame
