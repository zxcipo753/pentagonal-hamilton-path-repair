import LongTailWitness

namespace CubicTrap.HaarPentagon.LongTail110.Flexible
open Posa PosaExchange Alternating SharpRepair PentagonFactor OriginalContact110 UnicyclicContact110
open WrongWay110 (h f)
private abbrev W := Vertex 11
private abbrev K := withoutEdge G f (mate param f)

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

/-- The oriented first tip has an available chord to the fixed contact vertex.
The identity of this tip may change during the sequence. -/
def contactAt (q : W) (P : List W) : Bool :=
  P.head?.any (fun a => K a q) && (P[1]? != some q)

/-- Both tips may rotate. Either reading of the resulting order is allowed,
provided its first tip has an unused allowed chord to the same vertex. -/
def contactMoves (q : W) (P : List W) : List (List W) :=
  ((rightMoves K P ++ rightMoves K P.reverse).flatMap
    (fun Q => [Q,Q.reverse])).filter (contactAt q)

/-- The cap includes the initial and every subsequent tail length. -/
def FlexWithin (q : W) (c : Nat) (P Q : List W) : Prop :=
  tailLength q P ≤ c ∧ Relation.ReflTransGen
    (fun U V => V ∈ contactMoves q U ∧ tailLength q V ≤ c) P Q

/-- Height attained when the contacting endpoint may change. -/
def flexPeak (k : Fin 10) : Nat := (![41,30,41,48,30,48,27,30,27,48] : Fin 10 → Nat) k

private abbrev Move := Bool × Nat × Bool
private def applyMove (P : List W) (m : Move) : List W :=
  let U := if m.1 then P.reverse else P
  let Q := U.take m.2.1 ++ (U.drop m.2.1).reverse
  if m.2.2 then Q.reverse else Q
private def degrees : Fin 10 → List Move := ![
  [(false,28,false),(true,40,true),(false,42,false),(false,45,false),(false,105,false),(true,37,true),(false,66,false)],
  [(false,87,false),(false,84,false),(true,28,true),(false,58,false),(false,55,false),(true,31,true),(false,73,false)],
  [(false,105,false),(false,28,false),(true,40,true),(false,42,false),(false,45,false),(false,105,false),(true,37,true),(false,66,false)],
  [(false,42,false),(true,19,true),(false,46,false),(false,60,false)],
  [(false,84,false),(true,28,true),(false,58,false),(false,55,false),(true,31,true),(false,73,false)],
  [(false,87,false),(false,42,false),(true,19,true),(false,46,false),(false,60,false)],
  [(true,24,true),(false,58,false),(false,55,false),(false,66,false),(true,17,true),(false,67,false),(false,64,false),(true,20,true),(false,80,false)],
  [(true,28,true),(false,58,false),(false,55,false),(true,31,true),(false,73,false)],
  [(false,105,false),(true,24,true),(false,58,false),(false,55,false),(false,66,false),(true,17,true),(false,67,false),(false,64,false),(true,20,true),(false,80,false)],
  [(false,24,false),(true,37,true),(false,60,false),(true,13,true),(false,88,false)]]
private def which : Fin 12 → Fin 2 := ![
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1,
  1,
  1,
  1]
private def baseRow : Fin 12 → Fin 10 := ![
  1,
  4,
  7,
  1,
  4,
  7,
  7,
  7,
  6,
  8,
  6,
  8]
private def movesTo : Fin 12 → List Move := ![
  [],
  [],
  [],
  [(true,28,true)],
  [(true,28,true)],
  [(true,28,true)],
  [(true,28,true),(false,58,false)],
  [(true,28,true),(false,58,false),(true,24,true)],
  [],
  [],
  [(true,24,true)],
  [(true,24,true)]]
private def neighbors : Fin 12 → List (Fin 12) := ![
  [0,1,3],
  [1,0,2,4],
  [2,1,5],
  [3,4,0],
  [4,3,5,1],
  [5,4,6,2],
  [6,5,7],
  [7,6],
  [8,9,10],
  [9,8,11],
  [10,11,8],
  [11,10,9]]
private def seedRow : Fin 10 → Fin 12 := ![
  0,
  0,
  0,
  0,
  1,
  0,
  8,
  2,
  9,
  0]

private def row (i : Fin 12) := (movesTo i).foldl applyMove (start (baseRow i))
private def label : Fin 2 → Nat := ![97,80]
private def level : Fin 2 → Nat := ![29,26]
private def pivot (i : Fin 12) := vtx (label (which i))

private theorem stable (i : Fin 12) :
    (contactMoves (pivot i) (row i)).all (fun Q =>
      decide (level (which i) < tailLength (pivot i) Q) ||
      (neighbors i).any (fun j => row j == Q)) = true := by revert i; decide +kernel

private theorem group_neighbors (i j : Fin 12) (mem : j ∈ neighbors i) : which j = which i := by
  revert i j; decide +kernel

private theorem trapped {i : Fin 12} {Q : List W}
    (run : FlexWithin (pivot i) (level (which i)) (row i) Q) :
    ∃ j, which j = which i ∧ row j = Q := by
  rcases run with ⟨_,run⟩
  induction run with
  | refl => exact ⟨i,rfl,rfl⟩
  | tail _ mv ih =>
    obtain ⟨j,hg,rfl⟩ := ih
    have eqp : pivot j = pivot i := congrArg (fun g => vtx (label g)) hg
    have entry := List.all_eq_true.mp (stable j) _ (eqp.symm ▸ mv.1)
    rw [hg,eqp] at entry
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at entry
    obtain bad | ⟨t,ht,eqt⟩ := entry
    · exact False.elim (Nat.not_lt_of_ge mv.2 bad)
    · exact ⟨t,(group_neighbors j t ht).trans hg,eqt⟩

private def valid (q : W) (c : Nat) (P : List W) : List Move → Bool
  | [] => true
  | m::ms =>
    let Q := applyMove P m
    (contactMoves q P).contains Q && decide (tailLength q Q ≤ c) && valid q c Q ms

private theorem replay (q : W) (c : Nat) (P : List W) (ms : List Move)
    (ok : valid q c P ms = true) : Relation.ReflTransGen
      (fun U V => V ∈ contactMoves q U ∧ tailLength q V ≤ c) P (ms.foldl applyMove P) := by
  induction ms generalizing P with
  | nil => exact .refl
  | cons m ms ih =>
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
    exact Relation.ReflTransGen.head ok.1 (ih _ ok.2)

private theorem seeds (k : Fin 10) (cold : tailLength (contactVertex k) (start k) < flexPeak k) :
    pivot (seedRow k) = contactVertex k ∧ row (seedRow k) = start k ∧
      level (which (seedRow k)) + 1 = flexPeak k := by revert k; decide +kernel

private theorem safe (i : Fin 12) :
    10 < tailLength (pivot i) (row i) ∧ (row i).head?.any (fun a => G a h) = false ∧
      (row i).getLast?.any (fun d => G d h) = false := by revert i; decide +kernel

private theorem under_barrier (k : Fin 10) {c : Nat} {Q : List W} (low : c < flexPeak k)
    (run : FlexWithin (contactVertex k) c (start k) Q) :
    ∃ i, pivot i = contactVertex k ∧ row i = Q := by
  obtain ⟨eqQ,eqP,eqL⟩ := seeds k (lt_of_le_of_lt run.1 low)
  have leq : c ≤ level (which (seedRow k)) := by omega
  have lifted : FlexWithin (pivot (seedRow k)) (level (which (seedRow k))) (row (seedRow k)) Q := by
    rw [eqQ,eqP]
    exact ⟨run.1.trans leq,run.2.mono (fun _ _ mv => ⟨mv.1,mv.2.trans leq⟩)⟩
  obtain ⟨i,hi,eq⟩ := trapped lifted
  exact ⟨i,(congrArg (fun g => vtx (label g)) hi).trans eqQ,eq⟩

private def finish (k : Fin 10) := (degrees k).foldl applyMove (start k)
private theorem certified (k : Fin 10) :
    tailLength (contactVertex k) (start k) ≤ flexPeak k ∧
    valid (contactVertex k) (flexPeak k) (start k) (degrees k) = true ∧
    tailLength (contactVertex k) (finish k) ≤ 10 ∧ ready (contactVertex k) (finish k) = true ∧
      hasReturn (contactVertex k) (finish k) = true := by revert k; decide +kernel

/-- Exact minimum maximum tail over all two-ended, contact-vertex-preserving runs. -/
theorem flex_sharp_level (k : Fin 10) (c : Nat) :
    (∃ Q, FlexWithin (contactVertex k) c (start k) Q ∧ tailLength (contactVertex k) Q ≤ 10) ↔
      flexPeak k ≤ c := by
  constructor
  · rintro ⟨Q,run,short⟩
    by_contra low
    obtain ⟨i,eqQ,rfl⟩ := under_barrier k (Nat.lt_of_not_ge low) run
    exact (Nat.not_lt_of_ge short) (eqQ ▸ (safe i).1)
  · intro leq
    obtain ⟨a,b,d,_⟩ := certified k
    exact ⟨_,⟨a.trans leq,(replay _ _ _ _ b).mono (fun _ _ mv => ⟨mv.1,mv.2.trans leq⟩)⟩,d⟩

/-- Every optimal height admits an actual protected return chord, with neither
shield endpoint at the moving tip. -/
theorem flex_return (k : Fin 10) :
    ∃ Q, FlexWithin (contactVertex k) (flexPeak k) (start k) Q ∧
      tailLength (contactVertex k) Q ≤ 10 ∧ ready (contactVertex k) Q = true ∧
      hasReturn (contactVertex k) Q = true := by
  obtain ⟨a,b,rest⟩ := certified k
  exact ⟨_,⟨a,replay _ _ _ _ b⟩,rest⟩

theorem flex_no_exposure (k : Fin 10) {c : Nat} {Q : List W}
    (low : c < flexPeak k) (run : FlexWithin (contactVertex k) c (start k) Q) :
    Q.head?.any (fun a => G a h) = false ∧ Q.getLast?.any (fun d => G d h) = false := by
  obtain ⟨i,_,rfl⟩ := under_barrier k low run
  exact (safe i).2

theorem flex_table : (List.ofFn fun k : Fin 10 =>
    (flexPeak k,tailLength (contactVertex k) (finish k))) =
    [(41,6),(30,5),(41,6),(48,4),(30,5),(48,4),(27,9),(30,5),(27,9),(48,8)] := by decide +kernel

/-- Eight initial orders have a return chord. In the other two the opposite
tip can rotate about vertex 23 without moving the pivot to uncover a protected
return at vertex 67. -/
theorem immediate_or_one (k : Fin 10) :
    (hasReturn (contactVertex k) (start k) = false ↔ k=4 ∨ k=5) ∧
    (k=4 ∨ k=5 → let P := start k
      let Q := applyMove P (false,P.idxOf (vtx 23)+1,false)
      Q ∈ rightMoves K P ∧ contactAt (contactVertex k) Q = true ∧
      tailLength (contactVertex k) Q = tailLength (contactVertex k) P ∧
      vtx 67 ∈ Q.take (Q.idxOf (contactVertex k)) ∧
      Q.getLast?.any (fun d => K d (vtx 67)) = true) := by revert k; decide +kernel


/-- The enumerated transitions are exactly one physical turn, up to the
orientation chosen to display the contact. -/
theorem contactMoves_iff (q : W) (P Q : List W) :
    Q ∈ contactMoves q P ↔
      (EndTurn K P Q ∨ EndTurn K P Q.reverse) ∧ contactAt q Q = true := by
  simp only [contactMoves, List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, EndTurn, List.reverse_reverse]
  constructor
  · rintro ⟨⟨U, hU, hQ | hQ⟩, hc⟩
    · subst Q
      exact ⟨hU.elim (fun x => Or.inl (Or.inl x)) (fun x => Or.inr (Or.inr x)), hc⟩
    · subst Q
      simp only [List.reverse_reverse]
      exact ⟨hU.elim (fun x => Or.inr (Or.inl x)) (fun x => Or.inl (Or.inr x)), hc⟩
  · rintro ⟨(hQ | hQ) | (hQ | hQ), hc⟩
    · exact ⟨⟨Q,Or.inl hQ,Or.inl rfl⟩,hc⟩
    · exact ⟨⟨Q.reverse,Or.inr hQ,Or.inr (by simp)⟩,hc⟩
    · exact ⟨⟨Q.reverse,Or.inl hQ,Or.inr (by simp)⟩,hc⟩
    · exact ⟨⟨Q,Or.inr hQ,Or.inl rfl⟩,hc⟩

theorem flex_catalogue :
    (∀ i, valid (pivot i) (level (which i)) (start (baseRow i)) (movesTo i) = true ∧
      (plan (baseRow i)).q = label (which i)) ∧
    (∀ g : Fin 2, let rows := ((List.finRange 12).filter (fun i => which i == g)).map row
      rows.Nodup ∧ rows.length = (![8,4] : Fin 2 → Nat) g ∧
      (rows.map (tailLength (vtx (label g)))).min? = some 23) ∧
    (∀ k, (degrees k).length ≤ 10 ∧ contactAt (contactVertex k) (start k) = true) := by decide +kernel

end CubicTrap.HaarPentagon.LongTail110.Flexible

#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.flex_sharp_level
#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.flex_return
#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.flex_no_exposure
#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.flex_table
#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.immediate_or_one

#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.contactMoves_iff
#print axioms CubicTrap.HaarPentagon.LongTail110.Flexible.flex_catalogue
