import PentRootMoves
import SwitchUnit

namespace CubicTrap.SocketLift
open Posa CubicTrap.RootMoves CubicTrap.Alternating
variable {α : Type} {e : α → α → Bool}

/-- A right turn around the indicated vertex in a word with arbitrary parts. -/
private theorem turn (pre suf : List α) (x y : α) (last : suf.getLast? = some y)
    (chord : e y x = true) :
    Rotations e 1 (pre ++ x :: suf) (pre ++ x :: suf.reverse) := by
  cases suf with
  | nil => simp at last
  | cons a t =>
    apply Rotations.right Rotations.start
    apply Pivot.move (z := y) (x := x) (y := a)
    refine ⟨?_,chord,pre,t,rfl,rfl⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simpa [List.getLast?_cons] using last

theorem first_cell_2 (outside : List α) (o p0 p1 a b : α)
    (h_p0_o : e p0 o = true)
    (h_p1_p0 : e p1 p0 = true)
    (h_b_p1 : e b p1 = true)
    : Rotations e 3 ([o,p1,p0,a] ++ outside ++ [b]) ([o,p0,p1,b] ++ outside.reverse ++ [a]) := by
  have t0 : Rotations e 1 ([o,p1,p0,a] ++ outside ++ [b]) ([o,p1,b] ++ outside.reverse ++ [a,p0]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p0,a] ++ outside ++ [b]) p1 b (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_b_p1)
  have t1 : Rotations e 1 ([o,p1,b] ++ outside.reverse ++ [a,p0]) ([o,p0,a] ++ outside ++ [b,p1]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p1,b] ++ outside.reverse ++ [a,p0]) o p0 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p0_o)
  have t2 : Rotations e 1 ([o,p0,a] ++ outside ++ [b,p1]) ([o,p0,p1,b] ++ outside.reverse ++ [a]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([a] ++ outside ++ [b,p1]) p0 p1 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p1_p0)
  exact t0.trans (t1.trans (t2))

#print axioms first_cell_2

theorem first_cell_3 (outside : List α) (o p0 p1 p2 a b : α)
    (h_p0_o : e p0 o = true)
    (h_p1_o : e p1 o = true)
    (h_p1_p0 : e p1 p0 = true)
    (h_p2_p1 : e p2 p1 = true)
    (h_b_p2 : e b p2 = true)
    : Rotations e 5 ([o,p2,p1,p0,a] ++ outside ++ [b]) ([o,p0,p1,p2,b] ++ outside.reverse ++ [a]) := by
  have t0 : Rotations e 1 ([o,p2,p1,p0,a] ++ outside ++ [b]) ([o,p2,b] ++ outside.reverse ++ [a,p0,p1]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p1,p0,a] ++ outside ++ [b]) p2 b (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_b_p2)
  have t1 : Rotations e 1 ([o,p2,b] ++ outside.reverse ++ [a,p0,p1]) ([o,p1,p0,a] ++ outside ++ [b,p2]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p2,b] ++ outside.reverse ++ [a,p0,p1]) o p1 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p1_o)
  have t2 : Rotations e 1 ([o,p1,p0,a] ++ outside ++ [b,p2]) ([o,p1,p2,b] ++ outside.reverse ++ [a,p0]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p0,a] ++ outside ++ [b,p2]) p1 p2 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p2_p1)
  have t3 : Rotations e 1 ([o,p1,p2,b] ++ outside.reverse ++ [a,p0]) ([o,p0,a] ++ outside ++ [b,p2,p1]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p1,p2,b] ++ outside.reverse ++ [a,p0]) o p0 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p0_o)
  have t4 : Rotations e 1 ([o,p0,a] ++ outside ++ [b,p2,p1]) ([o,p0,p1,p2,b] ++ outside.reverse ++ [a]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([a] ++ outside ++ [b,p2,p1]) p0 p1 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p1_p0)
  exact t0.trans (t1.trans (t2.trans (t3.trans (t4))))

#print axioms first_cell_3

theorem first_cell_4 (outside : List α) (o p0 p1 p2 p3 a b : α)
    (h_p0_o : e p0 o = true)
    (h_p1_o : e p1 o = true)
    (h_p1_p0 : e p1 p0 = true)
    (h_p2_o : e p2 o = true)
    (h_p2_p1 : e p2 p1 = true)
    (h_p3_p2 : e p3 p2 = true)
    (h_b_p3 : e b p3 = true)
    : Rotations e 7 ([o,p3,p2,p1,p0,a] ++ outside ++ [b]) ([o,p0,p1,p2,p3,b] ++ outside.reverse ++ [a]) := by
  have t0 : Rotations e 1 ([o,p3,p2,p1,p0,a] ++ outside ++ [b]) ([o,p3,b] ++ outside.reverse ++ [a,p0,p1,p2]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p2,p1,p0,a] ++ outside ++ [b]) p3 b (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_b_p3)
  have t1 : Rotations e 1 ([o,p3,b] ++ outside.reverse ++ [a,p0,p1,p2]) ([o,p2,p1,p0,a] ++ outside ++ [b,p3]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p3,b] ++ outside.reverse ++ [a,p0,p1,p2]) o p2 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p2_o)
  have t2 : Rotations e 1 ([o,p2,p1,p0,a] ++ outside ++ [b,p3]) ([o,p2,p3,b] ++ outside.reverse ++ [a,p0,p1]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p1,p0,a] ++ outside ++ [b,p3]) p2 p3 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p3_p2)
  have t3 : Rotations e 1 ([o,p2,p3,b] ++ outside.reverse ++ [a,p0,p1]) ([o,p1,p0,a] ++ outside ++ [b,p3,p2]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p2,p3,b] ++ outside.reverse ++ [a,p0,p1]) o p1 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p1_o)
  have t4 : Rotations e 1 ([o,p1,p0,a] ++ outside ++ [b,p3,p2]) ([o,p1,p2,p3,b] ++ outside.reverse ++ [a,p0]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p0,a] ++ outside ++ [b,p3,p2]) p1 p2 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p2_p1)
  have t5 : Rotations e 1 ([o,p1,p2,p3,b] ++ outside.reverse ++ [a,p0]) ([o,p0,a] ++ outside ++ [b,p3,p2,p1]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p1,p2,p3,b] ++ outside.reverse ++ [a,p0]) o p0 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p0_o)
  have t6 : Rotations e 1 ([o,p0,a] ++ outside ++ [b,p3,p2,p1]) ([o,p0,p1,p2,p3,b] ++ outside.reverse ++ [a]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([a] ++ outside ++ [b,p3,p2,p1]) p0 p1 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p1_p0)
  exact t0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6))))))

#print axioms first_cell_4

theorem first_cell_5 (outside : List α) (o p0 p1 p2 p3 p4 a b : α)
    (h_p0_p1 : e p0 p1 = true)
    (h_p1_p2 : e p1 p2 = true)
    (h_p2_o : e p2 o = true)
    (h_p2_p3 : e p2 p3 = true)
    (h_p3_o : e p3 o = true)
    (h_p4_p0 : e p4 p0 = true)
    (h_b_p4 : e b p4 = true)
    : Rotations e 7 ([o,p1,p2,p3,p4,p0,a] ++ outside ++ [b]) ([o,p3,p2,p1,p0,p4,b] ++ outside.reverse ++ [a]) := by
  have t0 : Rotations e 1 ([o,p1,p2,p3,p4,p0,a] ++ outside ++ [b]) ([o,p1,p2,p3,p4,b] ++ outside.reverse ++ [a,p0]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o,p1,p2,p3] ([p0,a] ++ outside ++ [b]) p4 b (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_b_p4)
  have t1 : Rotations e 1 ([o,p1,p2,p3,p4,b] ++ outside.reverse ++ [a,p0]) ([o,p1,p0,a] ++ outside ++ [b,p4,p3,p2]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p2,p3,p4,b] ++ outside.reverse ++ [a,p0]) p1 p0 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p0_p1)
  have t2 : Rotations e 1 ([o,p1,p0,a] ++ outside ++ [b,p4,p3,p2]) ([o,p2,p3,p4,b] ++ outside.reverse ++ [a,p0,p1]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p1,p0,a] ++ outside ++ [b,p4,p3,p2]) o p2 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p2_o)
  have t3 : Rotations e 1 ([o,p2,p3,p4,b] ++ outside.reverse ++ [a,p0,p1]) ([o,p2,p1,p0,a] ++ outside ++ [b,p4,p3]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p3,p4,b] ++ outside.reverse ++ [a,p0,p1]) p2 p1 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p1_p2)
  have t4 : Rotations e 1 ([o,p2,p1,p0,a] ++ outside ++ [b,p4,p3]) ([o,p3,p4,b] ++ outside.reverse ++ [a,p0,p1,p2]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [] ([p2,p1,p0,a] ++ outside ++ [b,p4,p3]) o p3 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p3_o)
  have t5 : Rotations e 1 ([o,p3,p4,b] ++ outside.reverse ++ [a,p0,p1,p2]) ([o,p3,p2,p1,p0,a] ++ outside ++ [b,p4]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o] ([p4,b] ++ outside.reverse ++ [a,p0,p1,p2]) p3 p2 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p2_p3)
  have t6 : Rotations e 1 ([o,p3,p2,p1,p0,a] ++ outside ++ [b,p4]) ([o,p3,p2,p1,p0,p4,b] ++ outside.reverse ++ [a]) := by
    simpa [List.append_assoc, List.reverse_append, List.reverse_cons] using
      (turn [o,p3,p2,p1] ([a] ++ outside ++ [b,p4]) p0 p4 (by first | rfl | exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)) h_p4_p0)
  exact t0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6))))))

#print axioms first_cell_5

end CubicTrap.SocketLift
