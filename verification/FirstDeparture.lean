import SaturatedExitMetric
namespace CubicTrap.PentagonFactor.StrandRoutes
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- Right turns up to the first departure, counting every turn. The moving
end is required to stay over b at the end of each turn in this prefix. -/
inductive Inside (g : Frame α ι e) (b : ι) : ℕ → List α → List α → Prop
  | nil (p) : Inside g b 0 p p
  | cons {p q t n} : q∈rightMoves e p → q.getLast?.map g.block=some b →
      Inside g b n q t → Inside g b (n+1) p t

private theorem get_tip {g : Frame α ι e} {q : List α} {b : ι}
    (h : q.getLast?.map g.block=some b) : ∃y,q.getLast?=some y ∧ g.block y=b := by
  cases hz : q.getLast? with
  | none => simp [hz] at h
  | some y => exact ⟨y,rfl,by rw [hz] at h; exact Option.some.inj h⟩

theorem inside_iff_quiet {g : Frame α ι e} {b : ι} {n p q}
    (leg : p.Chain' (fun x y => e x y=true)) (blk : p.getLast?.map g.block=some b) :
    Inside g b n p q ↔ QuietSteps g n p q := by
  constructor
  · intro seq
    induction seq with
    | nil => exact .nil _
    | cons mv hb _ ih =>
      obtain ⟨z,hz,zb⟩ := get_tip blk
      obtain ⟨y,hy,yb⟩ := get_tip hb
      have same := zb.trans yb.symm
      rcases right_trichotomy g leg mv hz hy with ⟨_,sig⟩|⟨far,_⟩|⟨far,_⟩
      · exact .cons mv sig (ih (reach_path g.symm leg (.right .start mv)) hb)
      · exact (g.outside z (far.symm.trans same.symm)).elim
      · exact (g.outside y (far.symm.trans same)).elim
  · intro seq
    induction seq with
    | nil => exact .nil _
    | cons mv sig _ ih =>
      have same := Quiet.block g leg (Relation.ReflTransGen.single ⟨mv,sig⟩)
      have hb := same.symm.trans blk
      exact .cons mv hb (ih (reach_path g.symm leg (.right .start mv)) hb)

/-- All first exits from a saturated block are losses of the matching edge
at their actual source port. This applies to arbitrary rooted rotations. -/
theorem first_exit_loss (g : Frame α ι e) (B : Rim e g.mate) {p q t : List α} {z : α} {n}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true)) (last : p.getLast?=some (B.f 0))
    (sat : ∀i, Uses p (B.f i) (g.mate (B.f i)))
    (inside : Inside g (g.block (B.f 0)) n p q) (step : t∈rightMoves e q)
    (tip : t.getLast?=some z) (outside : g.block z≠g.block (B.f 0)) :
    ∃i, z=g.mate (B.f i) ∧ matchingEdges g.mate q=matchingEdges g.mate t+{s(B.f i,g.mate (B.f i))} ∧
      ExitIn g n p (B.f i) := by
  classical
  have start : p.getLast?.map g.block=some (g.block (B.f 0)) := by rw [last]; rfl
  have seq := (inside_iff_quiet legal start).mp inside
  have quiet := seq.quiet
  have reach := quiet.root.reach
  have qleg := reach_path g.symm legal reach
  have qnd := (reach_perm reach).nodup_iff.mpr nd
  have endBlock := (Quiet.block g legal quiet).symm.trans start
  obtain ⟨y,hy,yb⟩ := get_tip endBlock
  rcases right_trichotomy g qleg step hy tip with ⟨same,_⟩|⟨_,gain⟩|⟨row,loss⟩
  · exact (outside (same.symm.trans yb)).elim
  · obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B yb
    have use : s(B.f i,g.mate (B.f i))∈matchingEdges g.mate p :=
      Multiset.mem_filter.mpr ⟨sat i,(marked_pair g.mate g.invol ..).mpr rfl⟩
    rw [quiet.signature] at use
    have tnd := (reach_perm (Reach.right Reach.start step)).nodup_iff.mpr qnd
    exact (gain_fresh tnd gain use).elim
  · obtain ⟨i,port⟩ := CubicTrap.PentagonFactor.rim_surject g B (row.symm.trans yb)
    have atport : z=g.mate (B.f i) := by rw [port,g.invol]
    have edge : s(z,g.mate z)=s(B.f i,g.mate (B.f i)) := by rw [port,g.invol]; exact Sym2.eq_swap
    have score := congrArg Multiset.card loss
    simp only [Multiset.card_add,Multiset.card_singleton,matching_card] at score
    exact ⟨i,atport,edge ▸ loss,q,seq,t,step,tip.trans (congrArg some atport),score⟩

/-- Conversely, each metric path makes its first actual departure on the last turn. -/
theorem ExitIn.first {g : Frame α ι e} (B : Rim e g.mate) {n p i}
    (ex : ExitIn g n p (B.f i)) (legal : p.Chain' (fun x y => e x y=true))
    (last : p.getLast?=some (B.f 0)) :
    ∃ q t, Inside g (g.block (B.f 0)) n p q ∧ t∈rightMoves e q ∧ t.getLast?=some (g.mate (B.f i)) ∧
      g.block (g.mate (B.f i))≠g.block (B.f 0) := by
  obtain ⟨q,seq,t,step,tip,_⟩ := ex
  refine ⟨q,t,(inside_iff_quiet legal (by rw [last]; rfl)).mpr seq,step,tip,?_⟩
  exact fun h => g.outside _ (h.trans (CubicTrap.PentagonFactor.rim_blocks g B i).symm)

end CubicTrap.PentagonFactor.StrandRoutes
#print axioms CubicTrap.PentagonFactor.StrandRoutes.first_exit_loss
#print axioms CubicTrap.PentagonFactor.StrandRoutes.ExitIn.first
