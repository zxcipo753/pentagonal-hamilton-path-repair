import RankSixSpine

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange SharpRepair
variable {α ι : Type} {e : α → α → Bool} [DecidableEq ι]

/-- The physical vertices belonging to one block, in their original order. -/
def chunk (g : Frame α ι e) (L : List α) (b : ι) : List α :=
  L.filter (fun v=>decide (g.block v=b))

theorem mem_chunk (g : Frame α ι e) {L : List α} {b : ι} {x : α} :
    x∈chunk g L b ↔ x∈L ∧ g.block x=b := by simp [chunk]

private theorem flat_congr {V W : Type} {xs : List V} {f h : V → List W} (agree : ∀x∈xs,f x=h x) : xs.flatMap f=xs.flatMap h := by
  induction xs with
  | nil => rfl
  | cons x t ih => rw [List.flatMap_cons,List.flatMap_cons,agree x (.head _),ih (fun y hy=>agree y (.tail _ hy))]

/-- A simple block trace recovers the full original path by substituting
the actual ordered vertex list at each block label. -/
theorem flatten_trace (g : Frame α ι e) (L : List α) (nd : (blockTrace g L).Nodup) :
    (blockTrace g L).flatMap (chunk g L)=L := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => simp [blockTrace,changes,chunk]
    | cons y ys =>
      let bs := changes g y ys
      have tailTrace : blockTrace g (y::ys)=g.block y::bs := rfl
      have form : blockTrace g (x::y::ys)=
          g.block x::(if g.block x=g.block y then bs else g.block y::bs) := rfl
      rw [form] at nd ⊢
      by_cases same : g.block x=g.block y
      · rw [if_pos same,same] at nd ⊢
        have inner := ih (tailTrace ▸ nd)
        rw [tailTrace,List.flatMap_cons] at inner
        have unchanged : bs.flatMap (chunk g (x::y::ys))=bs.flatMap (chunk g (y::ys)) := by
          apply flat_congr
          intro j hj
          have ne : g.block x≠j := fun q=>(List.nodup_cons.mp nd).1 ((q.symm.trans same) ▸ hj)
          simp [chunk,ne]
        rw [List.flatMap_cons,unchanged]
        simpa [chunk,same] using congrArg (List.cons x) inner
      · rw [if_neg same] at nd ⊢
        have no := (List.nodup_cons.mp nd).1
        have sub := (List.nodup_cons.mp nd).2
        have inner := ih (tailTrace ▸ sub)
        rw [tailTrace] at inner
        have none : chunk g (y::ys) (g.block x)=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro v hv
          obtain ⟨mem,block⟩ := (mem_chunk g).mp hv
          exact no (tailTrace ▸ (blockTrace_visits g _ _).mpr ⟨v,mem,block⟩)
        have unit : chunk g (x::y::ys) (g.block x)=[x] := by
          simpa only [chunk,List.filter_cons,decide_true,if_true,List.cons.injEq,true_and] using none
        have unchanged : (g.block y::bs).flatMap (chunk g (x::y::ys))=(g.block y::bs).flatMap (chunk g (y::ys)) := by
          apply flat_congr
          intro j hj
          have ne : g.block x≠j := fun q=>no (q.symm ▸ hj)
          simp [chunk,ne]
        rw [List.flatMap_cons,unit,unchanged,inner]
        rfl

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.flatten_trace
