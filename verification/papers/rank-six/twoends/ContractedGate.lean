import PentRootMoves
import SwitchUnit

/- The moving segment A may be any rooted rotation order. The two
chords below make one rotation at a contracted cycle vertex lift to
two ordinary rotations of the full word. -/
namespace CubicTrap.ContractedGate
open Posa CubicTrap.RootMoves CubicTrap.Alternating

variable {α : Type} {e : α → α → Bool}

private theorem turn_right (pre suf : List α) (x y : α)
    (last : suf.getLast? = some y) (chord : e y x = true) :
    Rotations e 1 (pre ++ x :: suf) (pre ++ x :: suf.reverse) := by
  cases suf with
  | nil => simp at last
  | cons a t =>
    apply Rotations.right Rotations.start
    apply Pivot.move (z := y) (x := x) (y := a)
    refine ⟨?_, chord, pre, t, rfl, rfl⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simpa [List.getLast?_cons] using last

private theorem turn_left (pre suf : List α) (x y : α)
    (head : pre.head? = some y) (chord : e y x = true) :
    Rotations e 1 (pre ++ x :: suf) (pre.reverse ++ x :: suf) := by
  have h := turn_right (e:=e) suf.reverse pre.reverse x y (by simpa using head) chord
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
    SwitchGeometry.reverse_run h

theorem bridge_transfer (A U V : List α) (b d x y : α)
    (moving : A.head? = some x) (closing : (d::V).getLast? = some y)
    (cross : e x d = true) (rim : e y b = true) :
    Rotations e 2 (A ++ b :: (U ++ d :: V))
      (U.reverse ++ b :: (V.reverse ++ d :: A)) := by
  let mid := U.reverse ++ b :: (A.reverse ++ d :: V)
  have first : Rotations e 1 (A ++ b :: (U ++ d :: V)) mid := by
    have hd : (A ++ b::U).head? = some x := by simp [List.head?_append,moving]
    simpa [mid, List.reverse_append, List.reverse_cons, List.append_assoc] using
      turn_left (A ++ b::U) V d x hd cross
  have second : Rotations e 1 mid (U.reverse ++ b :: (V.reverse ++ d :: A)) := by
    have tl : (A.reverse ++ d::V).getLast? = some y := by
      simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using closing
    simpa [mid,List.reverse_append,List.reverse_cons,List.append_assoc] using
      turn_right U.reverse (A.reverse ++ d::V) b y tl rim
  exact first.trans second

/-- A pivot strictly inside the moving word commutes with attachment of the helper. -/
theorem prepend_right (H : List α) {Q Q' : List α} (m : Q' ∈ rightMoves e Q) :
    H ++ Q' ∈ rightMoves e (H ++ Q) := by
  cases hx : Q.getLast? with
  | none => simp [rightMoves, hx] at m
  | some x =>
    have hn : Q ≠ [] := by rintro rfl; simp at hx
    rw [rightMoves, hx] at m
    obtain ⟨l, v, s, hq, ch, hq'⟩ := turnsFrom_iff.mp m
    rw [rightMoves, List.getLast?_append_of_ne_nil _ hn, hx]
    exact turnsFrom_iff.mpr ⟨H++l,v,s,by rw [hq]; simp [List.append_assoc],
      ch,by rw [hq']; simp [List.append_assoc]⟩

/-- States record the opened helper followed by the moving word. A root step
specifies the entering crossing chord and the old helper's closing edge. -/
inductive ContractedStep (e : α → α → Bool) :
    Nat → List α × List α → List α × List α → Prop where
  | inside (H : List α) {Q Q' : List α} (pivot : Q' ∈ rightMoves e Q) :
    ContractedStep e 1 (H,Q) (H,Q')
  | root (A U V : List α) (b d x y : α)
      (moving : A.head? = some x) (closing : (d::V).getLast? = some y)
      (cross : e x d = true) (rim : e y b = true) :
    ContractedStep e 2 ((b :: (U ++ d :: V)).reverse,A.reverse)
      (U.reverse ++ b :: (V.reverse ++ [d]),A)

theorem ContractedStep.lift {k : Nat} {s t : List α × List α}
    (m : ContractedStep e k s t) :
    SwitchGeometry.UpTo e k (s.1++s.2) (t.1++t.2) := by
  cases m with
  | inside H m => exact .inl (.right .start (prepend_right H m))
  | root A U V b d x y ha hc hd hr =>
    apply SwitchGeometry.UpTo.flip_source
    left
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      bridge_transfer (e:=e) A U V b d x y ha hc hd hr

inductive ContractedWalk (e : α → α → Bool) :
    Nat → List α × List α → List α × List α → Prop where
  | start {s} : ContractedWalk e 0 s s
  | next {n k s t u} : ContractedWalk e n s t → ContractedStep e k t u →
      ContractedWalk e (n+k) s u

/-- Exact total physical cost for an arbitrarily long witnessed run.
The physical target ordering is understood up to global reversal. -/
theorem ContractedWalk.lift {n : Nat} {s t : List α × List α}
    (run : ContractedWalk e n s t) :
    SwitchGeometry.UpTo e n (s.1++s.2) (t.1++t.2) := by
  induction run with
  | start => exact .inl .start
  | next _ mv ih => exact ih.trans mv.lift

open PosaExchange SharpRepair
open private CubicTrap.SharpRepair.prefix_edges from SharpEscape
open private PosaExchange.join_edges from DoubleShortcut

/-- An exchange fixing the first moving vertex has the same budget after
attaching any common helper word. -/
theorem exchange_same_port {k : Nat} (H : List α) (a : α) (q t : List α)
    (budget : AtMost k (a::q) (a::t)) :
    AtMost k (H++a::q) (H++a::t) := by
  obtain ⟨shared,cut,put,hq,ht,hc,hp⟩ := budget
  refine ⟨edges (H++[a]) + shared,cut,put,?_,?_,hc,hp⟩
  · rw [CubicTrap.SharpRepair.prefix_edges, hq, add_assoc]
  · rw [CubicTrap.SharpRepair.prefix_edges, ht, add_assoc]

/-- When two distinct helper ports are joined by the missing rim edge, reverse
the opened helper. Only its crossing edge contributes to the cost beyond the
edges changed inside the moving segment. -/
theorem exchange_neighbouring_ports {k : Nat} (H Q T : List α) (a b d x : α)
    (oldEnd : H.getLast? = some b) (newEnd : H.head? = some d)
    (oldHead : Q.head? = some a) (newHead : T.head? = some x)
    (budget : AtMost k Q T) : AtMost (k+1) (H++Q) (H.reverse++T) := by
  obtain ⟨shared,cut,put,hq,ht,hc,hp⟩ := budget
  refine ⟨edges H + shared,{s(b,a)} + cut,{s(d,x)} + put,?_,?_,?_,?_⟩
  · rw [PosaExchange.join_edges oldEnd oldHead,hq]
    simp only [add_assoc,add_comm,add_left_comm]
  · rw [PosaExchange.join_edges (x:=d) (by simpa using newEnd) newHead,reverse_edges,ht]
    simp only [add_assoc,add_comm,add_left_comm]
  · simpa [Nat.add_comm] using Nat.succ_le_succ hc
  · simpa [Nat.add_comm] using Nat.succ_le_succ hp

#print axioms ContractedWalk.lift
#print axioms exchange_same_port
#print axioms exchange_neighbouring_ports
end CubicTrap.ContractedGate
