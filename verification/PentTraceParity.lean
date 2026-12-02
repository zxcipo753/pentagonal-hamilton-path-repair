import PentTravelParity

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating
open scoped Classical
open private cross_project from PentTravelParity
variable {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}

/-- A rooted step contributes its quotient edge precisely when its moving
endpoint changes block. -/
noncomputable def stepBlockEdges (g : Frame α ι e) (p q : List α) : List (Sym2 ι) :=
  match p.getLast?.map g.block, q.getLast?.map g.block with
  | some a, some b => if a=b then [] else [s(a,b)]
  | _, _ => []

/-- The quotient edge trace of a raw sequence of right-rotation states. -/
noncomputable def rawBlockEdges (g : Frame α ι e) (p : List α) : List (List α) → List (Sym2 ι)
  | [] => []
  | q::rest => stepBlockEdges g p q ++ rawBlockEdges g q rest

private theorem step_parity {p q : List α} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true)) (mv : q ∈ rightMoves e p) (f : Sym2 ι) :
    ((projectedMatching g p).count f + (stepBlockEdges g p q).count f) % 2 =
      (projectedMatching g q).count f % 2 := by
  by_cases eqv : matchingEdges g.mate p = matchingEdges g.mate q
  · have base : Quiet g p p := .refl
    have quiet : Quiet g p q := base.tail ⟨mv,eqv⟩
    have same := quiet.block g legal
    have empty : stepBlockEdges g p q = [] := by
      unfold stepBlockEdges
      rw [same]
      cases q.getLast?.map g.block <;> simp
    simp [empty,projectedMatching,eqv]
  · obtain ⟨u,cr⟩ := cross_of_move g nd legal mv eqv
    obtain ⟨a,b⟩ := cross_blocks cr
    have sw : g.block u ≠ g.block (g.mate u) := (g.outside u).symm
    have single : stepBlockEdges g p q = [s(g.block u,g.block (g.mate u))] := by
      simp [stepBlockEdges,a,b,sw]
    rw [single]
    rcases cross_project cr with sig|sig <;>
      have ct := congrArg (Multiset.count f) sig <;>
      simp only [Multiset.count_add,Multiset.count_singleton] at ct <;>
      by_cases same : s(g.block u,g.block (g.mate u)) = f <;>
      first
      | subst f; simp at ct ⊢; omega
      | have back := Ne.symm same; simp [same,back] at ct ⊢; omega

/-- Crossing-count parity along the full list of ordinary rooted rotations.
Backtracking and steps inside a single pentagon are both allowed. -/
theorem raw_trace_parity {p q : List α} {later : List (List α)} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true))
    (moves : (p::later).Chain' (fun a b => b ∈ rightMoves e a))
    (last : (p::later).getLast?=some q) (f : Sym2 ι) :
    ((projectedMatching g p).count f + (rawBlockEdges g p later).count f) % 2 =
      (projectedMatching g q).count f % 2 := by
  induction later generalizing p with
  | nil =>
    have eqv : p=q := by simpa using last
    simp [rawBlockEdges,eqv]
  | cons r rest ih =>
    obtain ⟨mv,tail⟩ := List.chain'_cons.mp moves
    have reach : Reach e p r := .right .start mv
    have a := step_parity nd legal mv (g:=g) f
    have b := ih ((reach_perm reach).nodup_iff.mpr nd) (reach_path g.symm legal reach) tail
      (by simpa using last)
    simp only [rawBlockEdges,List.count_append]
    omega

theorem even_raw_closed {p : List α} {later : List (List α)} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => e a b=true))
    (moves : (p::later).Chain' (fun a b => b ∈ rightMoves e a))
    (closed : (p::later).getLast?=some p) (f : Sym2 ι) :
    (rawBlockEdges g p later).count f % 2 = 0 := by
  have parity := raw_trace_parity (g:=g) nd legal moves closed f
  omega

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.even_raw_closed
