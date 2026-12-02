import PentRootMoves

namespace CubicTrap.CorridorTransfer
open Posa CubicTrap.RootMoves
variable {α : Type} {e : α → α → Bool}

abbrev RootRun (e : α → α → Bool) :=
  Relation.ReflTransGen (fun p q : List α => q ∈ rightMoves e p)

private theorem pivot (pre suf : List α) (v t : α)
    (last : suf.getLast? = some t) (chord : e t v = true) :
    pre ++ v :: suf.reverse ∈ rightMoves e (pre ++ v :: suf) := by
  cases suf with
  | nil => simp at last
  | cons a s =>
    apply Pivot.move (z:=t) (x:=v) (y:=a)
    refine ⟨?_,chord,pre,s,rfl,rfl⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simpa [List.getLast?_cons] using last

def Carries (e : α → α → Bool) (f : Nat → α) (pairs : List (Nat × Nat)) :=
  ∀ a b, (a,b) ∈ pairs ∨ (b,a) ∈ pairs → e (f a) (f b) = true

def portsEdges : List (Nat × Nat) := [(0, 1), (1, 2), (3, 0), (4, 0), (4, 1)]

theorem ports (f : Nat → α) (W : List α) (h : Carries e f portsEdges) :
    RootRun e ([f 4,f 0,f 1,f 2] ++ W ++ [f 3]) ([f 4,f 1,f 2] ++ W ++ [f 3,f 0]) := by
  have s0 : RootRun e ([f 4,f 0,f 1,f 2] ++ W ++ [f 3]) ([f 4,f 0,f 1,f 2] ++ W ++ [f 3]) := .refl
  have s1 : RootRun e ([f 4,f 0,f 1,f 2] ++ W ++ [f 3]) ([f 4,f 0,f 3] ++ W.reverse ++ [f 2,f 1]) := by
    apply s0.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 4]) ([f 1,f 2] ++ W ++ [f 3]) (f 0) (f 3) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 3 0 (by decide))
  have s2 : RootRun e ([f 4,f 0,f 1,f 2] ++ W ++ [f 3]) ([f 4,f 1,f 2] ++ W ++ [f 3,f 0]) := by
    apply s1.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 0,f 3] ++ W.reverse ++ [f 2,f 1]) (f 4) (f 1) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 1 4 (by decide))
  exact s2

#print axioms ports

def portFullEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 0), (8, 0), (1, 5), (8, 2), (8, 3), (8, 4)]

theorem portFull (f : Nat → α) (W : List α) (h : Carries e f portFullEdges) :
    RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1,f 2]) := by
  have s0 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) := .refl
  have s1 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 4,f 3,f 2,f 1]) := by
    apply s0.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8]) ([f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) (f 0) (f 7) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 7 0 (by decide))
  have s2 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 1,f 2,f 3,f 4]) := by
    apply s1.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8,f 0,f 7] ++ W.reverse ++ [f 6]) ([f 4,f 3,f 2,f 1]) (f 5) (f 1) (by rfl) (h 1 5 (by decide))
  have s3 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 4,f 3,f 2,f 1,f 5,f 6] ++ W ++ [f 7,f 0]) := by
    apply s2.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 1,f 2,f 3,f 4]) (f 8) (f 4) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 4 8 (by decide))
  have s4 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 4,f 3,f 2,f 1,f 0,f 7] ++ W.reverse ++ [f 6,f 5]) := by
    apply s3.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8,f 4,f 3,f 2]) ([f 5,f 6] ++ W ++ [f 7,f 0]) (f 1) (f 0) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 0 1 (by decide))
  have s5 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1,f 2,f 3]) := by
    apply s4.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8]) ([f 3,f 2,f 1,f 0,f 7] ++ W.reverse ++ [f 6,f 5]) (f 4) (f 5) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 5 4 (by decide))
  have s6 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 3,f 2,f 1,f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 4]) := by
    apply s5.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1,f 2,f 3]) (f 8) (f 3) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 3 8 (by decide))
  have s7 : RootRun e ([f 8,f 0,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7]) ([f 8,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1,f 2]) := by
    apply s6.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8]) ([f 2,f 1,f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 4]) (f 3) (f 4) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 4 3 (by decide))
  exact s7

#print axioms portFull

def fullPortEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 0), (0, 4), (8, 1), (8, 2), (8, 3), (8, 5)]

theorem fullPort (f : Nat → α) (W : List α) (h : Carries e f fullPortEdges) :
    RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 5,f 6] ++ W ++ [f 7,f 0,f 1,f 2,f 3,f 4]) := by
  have s0 : RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) := .refl
  have s1 : RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 1,f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 4,f 3,f 2]) := by
    apply s0.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) (f 8) (f 1) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 1 8 (by decide))
  have s2 : RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 1,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0]) := by
    apply s1.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8]) ([f 0,f 7] ++ W.reverse ++ [f 6,f 5,f 4,f 3,f 2]) (f 1) (f 2) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 2 1 (by decide))
  have s3 : RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 1,f 2,f 3,f 4,f 0,f 7] ++ W.reverse ++ [f 6,f 5]) := by
    apply s2.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8,f 1,f 2,f 3]) ([f 5,f 6] ++ W ++ [f 7,f 0]) (f 4) (f 0) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 0 4 (by decide))
  have s4 : RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 5,f 6] ++ W ++ [f 7,f 0,f 4,f 3,f 2,f 1]) := by
    apply s3.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 1,f 2,f 3,f 4,f 0,f 7] ++ W.reverse ++ [f 6,f 5]) (f 8) (f 5) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 5 8 (by decide))
  have s5 : RootRun e ([f 8,f 2,f 3,f 4,f 5,f 6] ++ W ++ [f 7,f 0,f 1]) ([f 8,f 5,f 6] ++ W ++ [f 7,f 0,f 1,f 2,f 3,f 4]) := by
    apply s4.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 8,f 5,f 6] ++ W ++ [f 7]) ([f 4,f 3,f 2,f 1]) (f 0) (f 1) (by rfl) (h 1 0 (by decide))
  exact s5

#print axioms fullPort

def fullFullEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (11, 0), (0, 4), (12, 1), (12, 2), (12, 3), (5, 9), (12, 6), (12, 7), (12, 8)]

theorem fullFull (f : Nat → α) (W : List α) (h : Carries e f fullFullEdges) :
    RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1,f 2,f 3,f 4,f 5,f 6]) := by
  have s0 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) := .refl
  have s1 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 1,f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 8,f 7,f 6,f 5,f 4,f 3,f 2]) := by
    apply s0.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) (f 12) (f 1) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 1 12 (by decide))
  have s2 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0]) := by
    apply s1.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12]) ([f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 8,f 7,f 6,f 5,f 4,f 3,f 2]) (f 1) (f 2) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 2 1 (by decide))
  have s3 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 1,f 2,f 3,f 4,f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 8,f 7,f 6,f 5]) := by
    apply s2.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12,f 1,f 2,f 3]) ([f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0]) (f 4) (f 0) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 0 4 (by decide))
  have s4 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 1,f 2,f 3,f 4,f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 5,f 6,f 7,f 8]) := by
    apply s3.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12,f 1,f 2,f 3,f 4,f 0,f 11] ++ W.reverse ++ [f 10]) ([f 8,f 7,f 6,f 5]) (f 9) (f 5) (by rfl) (h 5 9 (by decide))
  have s5 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 8,f 7,f 6,f 5,f 9,f 10] ++ W ++ [f 11,f 0,f 4,f 3,f 2,f 1]) := by
    apply s4.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 1,f 2,f 3,f 4,f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 5,f 6,f 7,f 8]) (f 12) (f 8) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 8 12 (by decide))
  have s6 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 8,f 7,f 6,f 5,f 9,f 10] ++ W ++ [f 11,f 0,f 1,f 2,f 3,f 4]) := by
    apply s5.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12,f 8,f 7,f 6,f 5,f 9,f 10] ++ W ++ [f 11]) ([f 4,f 3,f 2,f 1]) (f 0) (f 1) (by rfl) (h 1 0 (by decide))
  have s7 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 8,f 7,f 6,f 5,f 4,f 3,f 2,f 1,f 0,f 11] ++ W.reverse ++ [f 10,f 9]) := by
    apply s6.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12,f 8,f 7,f 6]) ([f 9,f 10] ++ W ++ [f 11,f 0,f 1,f 2,f 3,f 4]) (f 5) (f 4) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 4 5 (by decide))
  have s8 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]) := by
    apply s7.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12]) ([f 7,f 6,f 5,f 4,f 3,f 2,f 1,f 0,f 11] ++ W.reverse ++ [f 10,f 9]) (f 8) (f 9) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 9 8 (by decide))
  have s9 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 7,f 6,f 5,f 4,f 3,f 2,f 1,f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 8]) := by
    apply s8.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([]) ([f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]) (f 12) (f 7) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 7 12 (by decide))
  have s10 : RootRun e ([f 12,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1]) ([f 12,f 7,f 8,f 9,f 10] ++ W ++ [f 11,f 0,f 1,f 2,f 3,f 4,f 5,f 6]) := by
    apply s9.tail
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using
      pivot (e:=e) ([f 12]) ([f 6,f 5,f 4,f 3,f 2,f 1,f 0,f 11] ++ W.reverse ++ [f 10,f 9,f 8]) (f 7) (f 8) (by simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) (h 8 7 (by decide))
  exact s10

#print axioms fullFull

end CubicTrap.CorridorTransfer
