import LadderDegree
import Mathlib.Combinatorics.SimpleGraph.Path
namespace CubicTrap.Alternating
open PosaExchange SharpRepair SimpleGraph
open private peel_uses from LadderDegree
variable {V : Type} {G : SimpleGraph V}

private theorem walk_uses {u v : V} (w : G.Walk u v) (a b : V) :
    Uses w.support a b ↔ s(a,b)∈w.edges := by
  induction w with
  | nil => simp [Uses,edges]
  | @cons x y z xy t ih =>
    rw [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.edges_cons]
    have first := t.support_eq_cons
    conv_lhs => rw [first]
    rw [peel_uses, ←first, ih, List.mem_cons,Sym2.eq_iff]

private theorem trim_edges (h x y : V) (s : List V) (hx : x≠h) (hy : y≠h) :
    Uses (h::(s++[h])) x y ↔ Uses s x y := by
  have front (t : List V) : Uses (h::t) x y ↔ Uses t x y := by
    cases t with
    | nil => simp [Uses,edges]
    | cons v t => simp [peel_uses,hx,hy]
  rw [front]
  have eqv := front s.reverse
  simpa only [Uses,List.reverse_cons, List.reverse_reverse] using
    (show Uses ((h::s.reverse).reverse) x y ↔ Uses s.reverse.reverse x y by
      simpa only [Uses,reverse_edges] using eqv)

theorem puncture_spanning_cycle {h : V} (w : G.Walk h h) (cycle : w.IsCycle)
    (seen : ∀x,x∈w.support) (edgesAll : ∀ x y, s(x,y)∈w.edges ↔ G.Adj x y) :
    ∃ s : List V, s.Nodup ∧ (∀x,x∈s ↔ x≠h) ∧ s.Chain' G.Adj ∧
      (∀x y, Uses s x y ↔ G.Adj x y ∧ x≠h ∧ y≠h) ∧
      ∃ z, s.head?=some z ∧ G.Adj h z := by
  have start := (w.cons_support_tail cycle.not_nil).symm
  have finish : w.tail.support.getLast?=some h := by
    rw [List.getLast?_eq_getLast (w.tail.support_ne_nil),SimpleGraph.Walk.getLast_support]
  obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp finish
  rw [hs] at start
  have noDup := cycle.support_nodup
  rw [start,List.tail_cons] at noDup
  have nod := (List.nodup_append.mp noDup).1
  have absent : h∉s := fun hh => (List.nodup_append.mp noDup).2.2 hh (by simp)
  have support (x : V) : x∈s ↔ x≠h := by
    constructor
    · rintro hx rfl; exact absent hx
    · intro ne
      have within := seen x
      simpa [start,ne] using within
  have chain := w.chain'_adj_support
  rw [start] at chain
  have schain := (List.chain'_append.mp chain.tail).1
  refine ⟨s,nod,support,schain,?_,?_⟩
  · intro x y
    have same (hx : x≠h) (hy : y≠h) : Uses s x y ↔ G.Adj x y :=
      (trim_edges h x y s hx hy).symm.trans <| start ▸ (walk_uses w x y).trans (edgesAll x y)
    constructor
    · intro used
      have hx := (support x).mp (uses_mem used)
      have hy := (support y).mp (uses_mem_right used)
      exact ⟨(same hx hy).mp used,hx,hy⟩
    · rintro ⟨adj,hx,hy⟩
      exact (same hx hy).mpr adj
  · cases s with
    | nil =>
      have len := w.length_support
      have three := cycle.three_le_length
      simp [start] at len
      omega
    | cons z t =>
      exact ⟨z,rfl,(List.chain'_cons.mp chain).1⟩
end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.puncture_spanning_cycle
