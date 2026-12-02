import MatchingCutParity
import PentTravelParity
import AdverseTailRank

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair
open scoped Classical
open private CubicTrap.PentagonFactor.delta from MatchingCutParity
variable {α ι : Type} {e : α → α → Bool}

/-- List of new blocks as the physical path crosses matching edges, in order. -/
def changes (g : Frame α ι e) [DecidableEq ι] (x : α) : List α → List ι
  | [] => []
  | y::ys => if g.block x=g.block y then changes g y ys else g.block y :: changes g y ys

/-- Collapse only the consecutive visits to the same pentagon. -/
def blockTrace (g : Frame α ι e) [DecidableEq ι] : List α → List ι
  | [] => []
  | x::xs => g.block x :: changes g x xs

theorem blockTrace_visits (g : Frame α ι e) [DecidableEq ι] (b : ι) (P : List α) :
    b∈blockTrace g P ↔ ∃x∈P,g.block x=b := by
  induction P with
  | nil => simp [blockTrace]
  | cons x tail ih =>
    cases tail with
    | nil => simp [blockTrace,changes,eq_comm]
    | cons y ys =>
      change b ∈ g.block x :: (if g.block x=g.block y then _ else _) ↔ _
      change (b∈g.block y :: changes g y ys ↔ _) at ih
      by_cases same : g.block x=g.block y
      · rw [if_pos same,same,ih]
        simp [same]
      · rw [if_neg same,List.mem_cons,ih]
        simp only [List.mem_cons]
        aesop

theorem blockTrace_edges (g : Frame α ι e) [DecidableEq ι] (P : List α) (law : EdgeChain e P) :
    edges (blockTrace g P)=projectedMatching g P := by
  induction P with
  | nil => simp [blockTrace,projectedMatching,matchingEdges,edges]
  | cons x t ih =>
    cases t with
    | nil => simp [blockTrace,changes,projectedMatching,matchingEdges,edges]
    | cons y ys =>
      have ok := (List.chain'_cons.mp law).1
      have next := ih (List.chain'_cons.mp law).2
      change edges (g.block y :: changes g y ys) = _ at next
      change edges (g.block x :: (if g.block x=g.block y then _ else _)) = _
      by_cases same : g.block x=g.block y
      · have no : y≠g.mate x := fun h => g.outside x ((congrArg g.block h.symm).trans same.symm)
        rw [if_pos same,same,next]
        simp [projectedMatching,matchingEdges,edges,marked_pair _ g.invol,no,Ne.symm no]
      · have eqv : y=g.mate x := ((g.adj x y).mp ok).resolve_right (fun h=>same h.1)
        rw [if_neg same,edges,next]
        simp [projectedMatching,matchingEdges,edges,marked_pair _ g.invol,eqv]

theorem trace_edges_nodup (g : Frame α ι e) [DecidableEq ι] (simple : g.simplePorts)
    (P : List α) (nd : P.Nodup) (law : EdgeChain e P) : (edges (blockTrace g P)).Nodup := by
  rw [blockTrace_edges g P law]
  simpa [projectedMatching,quotientChanges,CubicTrap.PentagonFactor.delta,matchingEdges,edges] using
    quotientChanges_nodup g (P:=P) (T:=[]) simple nd (by simp)

theorem trace_edge_port (g : Frame α ι e) [DecidableEq ι] (simple : g.simplePorts)
    {P : List α} (law : EdgeChain e P) (v : α) :
    s(g.block v,g.block (g.mate v)) ∈ edges (blockTrace g P) ↔ Uses P v (g.mate v) := by
  rw [blockTrace_edges g P law,projectedMatching]
  constructor
  · intro h
    obtain ⟨z,m,eqv⟩ := Multiset.mem_map.mp h
    induction z using Sym2.inductionOn with
    | hf x y =>
      have use := (Multiset.mem_filter.mp m).1
      obtain rfl := (marked_pair _ g.invol x y).mp (Multiset.mem_filter.mp m).2
      rcases Sym2.eq_iff.mp eqv with same|flip
      · exact simple x v same.1 same.2 ▸ use
      · have swap := simple x (g.mate v) flip.1 (by rw [g.invol]; exact flip.2)
        subst x
        rw [g.invol] at use
        exact uses_symm use
  · intro use
    exact Multiset.mem_map.mpr ⟨_,Multiset.mem_filter.mpr ⟨use,(marked_pair _ g.invol ..).mpr rfl⟩,rfl⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.blockTrace_edges
