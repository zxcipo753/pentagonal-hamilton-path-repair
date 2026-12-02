import UnicyclicContactClosure

namespace CubicTrap.HaarPentagon.LongTail110
open Posa PosaExchange Alternating SharpRepair PentagonFactor OriginalContact110 UnicyclicContact110
open WrongWay110 (h f)

private abbrev W := Vertex 11
private abbrev K := withoutEdge G f (mate param f)

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

/-- The contacting tip is first and the opposite tip is last. -/
def start (k : Fin 10) : List W :=
  let w := plan k
  let P := assemble (leftOrder w.i) (rightOrder w.j)
  if w.left then P else P.reverse

/-- Distance from the contact vertex to the moving tip in the oriented order. -/
def tailLength (q : W) (P : List W) : Nat := P.reverse.idxOf q

/-- Only the opposite tip rotates. The shield stays unused. Each new order has
tail at most the specified level. -/
def Within (q : W) (cap : Nat) (P Q : List W) : Prop :=
  Relation.ReflTransGen (fun U V => V ∈ rightMoves K U ∧ tailLength q V ≤ cap) P Q

private def cutAt (P : List W) (n : Nat) := P.take n ++ (P.drop n).reverse
def contactVertex (k : Fin 10) := vtx (plan k).q
private def groupQ : Fin 5 → Nat := ![
  67,
  97,
  75,
  80,
  97]
private def cap : Fin 5 → Nat := ![
  74,
  64,
  58,
  56,
  38]
private def groupOf : Fin 10 → Fin 5 := ![0,1,0,2,1,2,3,1,3,2]
private def group : Fin 63 → Fin 5 := ![0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,4,4,4]
private def base : Fin 63 → Fin 10 := ![0,2,0,2,0,0,0,0,0,0,0,0,1,4,7,1,7,1,7,1,7,1,7,1,7,1,7,1,7,1,7,1,7,7,7,7,7,7,7,7,7,7,7,7,7,3,5,9,3,9,3,3,3,3,3,3,3,6,8,8,1,4,7]
private def cuts : Fin 63 → List Nat := ![
  [],
  [],
  [28],
  [49],
  [28,85],
  [28,85,82],
  [28,85,82,97],
  [28,85,82,97,94],
  [28,85,82,97,94,40],
  [28,85,82,97,94,40,97],
  [28,85,82,97,94,40,97,25],
  [28,85,82,97,94,40,97,25,22],
  [],
  [],
  [],
  [42],
  [24],
  [42,45],
  [24,13],
  [42,45,22],
  [24,13,41],
  [42,45,22,105],
  [24,13,41,38],
  [42,45,22,105,53],
  [24,13,41,38,80],
  [42,45,22,105,53,66],
  [24,13,41,38,80,77],
  [42,45,22,105,53,66,63],
  [24,13,41,38,80,77,100],
  [42,45,22,105,53,66,63,77],
  [24,13,41,38,80,77,100,97],
  [42,45,22,105,53,66,63,77,9],
  [24,13,41,38,80,77,100,97,29],
  [24,13,41,38,80,77,100,97,29,26],
  [24,13,41,38,80,77,100,97,29,26,72],
  [24,13,41,38,80,77,100,97,29,26,72,69],
  [24,13,41,38,80,77,100,97,29,26,72,69,18],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50,105],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50,105,82],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50,105,82,29],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50,105,82,29,65],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50,105,82,29,65,105],
  [24,13,41,38,80,77,100,97,29,26,72,69,18,32,50,105,82,29,65,105,33],
  [],
  [],
  [],
  [42],
  [24],
  [42,45],
  [42,45,22],
  [42,45,22,105],
  [42,45,22,105,53],
  [42,45,22,105,53,66],
  [42,45,22,105,53,66,63],
  [42,45,22,105,53,66,63,77],
  [],
  [],
  [49],
  [],
  [],
  []]
private def next : Fin 63 → List (Fin 63) := ![
  [0,1,2],
  [1,0,3],
  [2,0,4],
  [3,1],
  [4,2,5],
  [5,4,6],
  [6,7,5],
  [7,6,8],
  [8,7,9],
  [9,8,10],
  [10,11,9],
  [11,10],
  [12,15,13],
  [13,12,14],
  [14,13,16],
  [15,12,17],
  [16,14,18],
  [17,19,15],
  [18,16,20],
  [19,21,17],
  [20,22,18],
  [21,19,23],
  [22,20,24],
  [23,21,25],
  [24,22,26],
  [25,23,27],
  [26,24,28],
  [27,25,29],
  [28,30,26],
  [29,27,31],
  [30,28,32],
  [31,29],
  [32,30,33],
  [33,32,34],
  [34,35,33],
  [35,34,36],
  [36,35,37],
  [37,38,36],
  [38,39,37],
  [39,38,40],
  [40,39,41],
  [41,40,42],
  [42,43,41],
  [43,42,44],
  [44,43],
  [45,48,46],
  [46,45,47],
  [47,46,49],
  [48,45,50],
  [49,47],
  [50,51,48],
  [51,52,50],
  [52,51,53],
  [53,52,54],
  [54,53,55],
  [55,54,56],
  [56,55],
  [57,58],
  [58,57,59],
  [59,58],
  [60,61],
  [61,60,62],
  [62,61]]

private def state (s : Fin 63) := (cuts s).foldl cutAt (start (base s))
private def seed : Fin 10 → Fin 63 := ![0,12,1,45,13,46,57,14,58,47]
private def shallowSeed : Fin 10 → Fin 63 := ![0,60,0,0,61,0,0,62,0,0]

private theorem row_closed (s : Fin 63) : (rightMoves K (state s)).all
    (fun Q => decide (cap (group s) < tailLength (vtx (groupQ (group s))) Q) ||
      (next s).any (fun i => state i == Q)) = true := by
  revert s
  decide +kernel

private theorem same_group (s i : Fin 63) (hi : i ∈ next s) : group i = group s := by
  revert s i
  decide +kernel

private theorem stay {s : Fin 63} {Q : List W}
    (run : Within (vtx (groupQ (group s))) (cap (group s)) (state s) Q) :
    ∃ i, group i = group s ∧ state i = Q := by
  induction run with
  | refl => exact ⟨s,rfl,rfl⟩
  | tail _ mv ih =>
    obtain ⟨i, hg, rfl⟩ := ih
    have entry := List.all_eq_true.mp (row_closed i) _ mv.1
    rw [hg] at entry
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at entry
    obtain bad | ⟨j,hj,eqj⟩ := entry
    · exact False.elim (Nat.not_lt_of_ge mv.2 bad)
    · exact ⟨j,(same_group i j hj).trans hg,eqj⟩

private def valid (q : W) (c : Nat) (P : List W) : List Nat → Bool
  | [] => true
  | n :: ns =>
    let Q := cutAt P n
    (rightMoves K P).contains Q && decide (tailLength q Q ≤ c) && valid q c Q ns

private theorem replay (q : W) (c : Nat) (P : List W) (ns : List Nat)
    (ok : valid q c P ns = true) : Within q c P (ns.foldl cutAt P) := by
  induction ns generalizing P with
  | nil => exact .refl
  | cons n ns ih =>
    simp only [valid, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
    have first : Within q c P (cutAt P n) := Relation.ReflTransGen.single ok.1
    exact first.trans (ih _ ok.2)

/-- Least permitted maximum tail needed to enter the ten-edge zone. -/
def peak (k : Fin 10) := cap (groupOf k) + 1

private def shortCuts : Fin 10 → List Nat := ![
  [28,85,82,97,94,40,97,25,22,1,69,46,88,63,66,105,27],
  [42,45,22,105,53,66,63,77,9,6,87,35],
  [105,28,85,82,97,94,40,97,25,22,1,69,46,88,63,66,105,27],
  [87,84,24,13,41],
  [87,42,45,22,105,53,66,63,77,9,6,87,35],
  [84,24,13,41],
  [28,85,82,97,94,40,97],
  [84,87,42,45,22,105,53,66,63,77,9,6,87,35],
  [105,28,85,82,97,94,40,97],
  [24,13,41]]
private def descentCuts : Fin 10 → List Nat := ![
  [],
  [42,45],
  [],
  [],
  [87,42,45],
  [],
  [28,85,82,97,94,40],
  [84,87,42,45],
  [105,28,85,82,97,94,40],
  []]

private theorem seed_facts (k : Fin 10) : state (seed k) = start k ∧ group (seed k) = groupOf k ∧
    groupQ (groupOf k) = (plan k).q := by revert k; decide +kernel

private theorem row_facts (i : Fin 63) :
    10 < tailLength (vtx (groupQ (group i))) (state i) ∧
    (group i = 4 → 27 ≤ tailLength (vtx 97) (state i)) := by revert i; decide +kernel

/-- Across every genuine opposite-arm contact in the six normalized orders,
the ten-edge zone is reachable exactly at the listed barrier. -/
theorem sharp_level (k : Fin 10) (C : Nat) :
    (∃ Q, Within (contactVertex k) C (start k) Q ∧ tailLength (contactVertex k) Q ≤ 10) ↔ peak k ≤ C := by
  constructor
  · rintro ⟨Q,run,small⟩
    by_contra low
    have caple : C ≤ cap (groupOf k) := by unfold peak at low; omega
    obtain ⟨eqP,eqG,eqQ⟩ := seed_facts k
    have lift : Within (vtx (groupQ (group (seed k)))) (cap (group (seed k))) (state (seed k)) Q := by
      rw [eqP,eqG,eqQ]
      exact run.mono (fun _ _ mv => ⟨mv.1,mv.2.trans caple⟩)
    obtain ⟨i,hi,rfl⟩ := stay lift
    have large := (row_facts i).1
    rw [hi,eqG,eqQ] at large
    exact (Nat.not_lt_of_ge small) large
  · intro enough
    have checks : ∀ k : Fin 10, valid (contactVertex k) (peak k) (start k) (shortCuts k) = true ∧
        tailLength (contactVertex k) ((shortCuts k).foldl cutAt (start k)) ≤ 10 := by decide +kernel
    exact ⟨_,(replay _ _ _ _ (checks k).1).mono (fun _ _ mv => ⟨mv.1,mv.2.trans enough⟩),
      (checks k).2⟩

/-- For the three contacts 17--97 the opposite tip cannot make any net gain
before the tail grows from 27 to 39. At 39 a net gain is possible. -/
theorem first_gain (k : Fin 10) (hq : (plan k).q = 97) (C : Nat) :
    tailLength (vtx 97) (start k) = 27 ∧
    ((∃ Q, Within (vtx 97) C (start k) Q ∧ tailLength (vtx 97) Q < 27) ↔ 39 ≤ C) := by
  have seeds : ∀ k : Fin 10, (plan k).q = 97 →
      tailLength (vtx 97) (start k) = 27 ∧ state (shallowSeed k) = start k ∧
        group (shallowSeed k) = 4 := by decide +kernel
  obtain ⟨hlen,eqP,eqG⟩ := seeds k hq
  refine ⟨hlen,⟨?_,?_⟩⟩
  · rintro ⟨Q,run,small⟩
    by_contra low
    have caple : C ≤ 38 := by omega
    have lift : Within (vtx (groupQ (group (shallowSeed k)))) (cap (group (shallowSeed k)))
        (state (shallowSeed k)) Q := by
      rw [eqP,eqG]
      exact run.mono (fun _ _ mv => ⟨mv.1,mv.2.trans caple⟩)
    obtain ⟨i,hi,rfl⟩ := stay lift
    exact (Nat.not_lt_of_ge ((row_facts i).2 (hi.trans eqG))) small
  · intro enough
    have checks : ∀ k : Fin 10, (plan k).q = 97 →
        valid (vtx 97) 39 (start k) (descentCuts k) = true ∧
        tailLength (vtx 97) ((descentCuts k).foldl cutAt (start k)) < 27 := by decide +kernel
    exact ⟨_,(replay _ _ _ _ (checks k hq).1).mono (fun _ _ mv => ⟨mv.1,mv.2.trans enough⟩),
      (checks k hq).2⟩

/-- The two contacts at 20--80 require an excursion from 23 to 57 for any
strict gain, which is already sufficient to close the two tips. -/
theorem first_gain_80 (k : Fin 10) (hq : (plan k).q = 80) (C : Nat) :
    tailLength (vtx 80) (start k) = 23 ∧
    ((∃ Q, Within (vtx 80) C (start k) Q ∧ tailLength (vtx 80) Q < 23) ↔ 57 ≤ C) := by
  have seeds : ∀ k : Fin 10, (plan k).q = 80 →
      tailLength (vtx 80) (start k) = 23 ∧ group (seed k) = 3 ∧ peak k = 57 := by decide +kernel
  obtain ⟨hlen,eqG,hpeak⟩ := seeds k hq
  refine ⟨hlen,⟨?_,?_⟩⟩
  · rintro ⟨Q,run,small⟩
    by_contra low
    have caple : C ≤ 56 := by omega
    have lift : Within (vtx (groupQ (group (seed k)))) (cap (group (seed k))) (state (seed k)) Q := by
      rw [(seed_facts k).1,eqG]
      exact run.mono (fun _ _ mv => ⟨mv.1,mv.2.trans caple⟩)
    obtain ⟨i,hi,rfl⟩ := stay lift
    have safe : ∀ i, group i = 3 → 23 ≤ tailLength (vtx 80) (state i) := by decide +kernel
    exact (Nat.not_lt_of_ge (safe i (hi.trans eqG))) small
  · intro enough
    obtain ⟨Q,run,short⟩ := (sharp_level k C).mpr (hpeak ▸ enough)
    have vert : contactVertex k = vtx 80 := congrArg vtx hq
    rw [vert] at run short
    exact ⟨Q,run,by omega⟩

/-- The exhibited short order has a closing edge between its tips or an
allowed chord from the moving tip to a vertex before the contact. -/
def hasReturn (q : W) (P : List W) : Bool :=
  P.getLast?.any fun d =>
    if d == q then P.head?.any (fun a => K d a)
    else (P.take (P.idxOf q)).any (fun u => K d u)

/-- The contacting tip still has its unused allowed chord, and the moving
tip is incident to neither endpoint of the shield. -/
def ready (q : W) (P : List W) : Bool :=
  P.head?.any (fun a => K a q) && (P[1]? != some q) &&
    P.getLast?.all (fun d => d != f && d != mate param f)

theorem attained_with_return (k : Fin 10) :
    ∃ Q, Within (contactVertex k) (peak k) (start k) Q ∧ tailLength (contactVertex k) Q ≤ 10 ∧
        ready (contactVertex k) Q = true ∧ hasReturn (contactVertex k) Q = true := by
  have checks : ∀ k : Fin 10, valid (contactVertex k) (peak k) (start k) (shortCuts k) = true ∧
      let Q := (shortCuts k).foldl cutAt (start k)
      tailLength (contactVertex k) Q ≤ 10 ∧ ready (contactVertex k) Q = true ∧ hasReturn (contactVertex k) Q = true := by decide +kernel
  exact ⟨_,replay _ _ _ _ (checks k).1,(checks k).2⟩

/-- For the two contacts with pivots 97 and 75, a direct extension at the
hole also requires reaching the same barrier or going higher. -/
theorem no_early_exposure (k : Fin 10) (hq : (plan k).q = 97 ∨ (plan k).q = 75)
    {C : Nat} (low : C < peak k) {Q : List W} (run : Within (contactVertex k) C (start k) Q) :
    Q.head?.any (fun a => G a h) = false ∧ Q.getLast?.any (fun d => G d h) = false := by
  obtain ⟨eqP,eqG,eqQ⟩ := seed_facts k
  have caple : C ≤ cap (groupOf k) := by unfold peak at low; omega
  have lift : Within (vtx (groupQ (group (seed k)))) (cap (group (seed k))) (state (seed k)) Q := by
    rw [eqP,eqG,eqQ]
    exact run.mono (fun _ _ mv => ⟨mv.1,mv.2.trans caple⟩)
  obtain ⟨i,hi,rfl⟩ := stay lift
  have safe : ∀ i, groupQ (group i) = 97 ∨ groupQ (group i) = 75 →
      (state i).head?.any (fun a => G a h) = false ∧ (state i).getLast?.any (fun d => G d h) = false := by
    decide +kernel
  apply safe
  rwa [hi,eqG,eqQ]

/-- Size and least tail of the finite closed sets used in the lower bound.
Every listed order is reached within the indicated cap from a matching
initial order, and each group consists of distinct orderings. -/
theorem lower_catalogue :
    (∀ i, valid (vtx (groupQ (group i))) (cap (group i)) (start (base i)) (cuts i) = true ∧
      (plan (base i)).q = groupQ (group i)) ∧
    (∀ g : Fin 5, let rows := ((List.finRange 63).filter (fun i => group i == g)).map state
      rows.Nodup ∧ rows.length = (![12,33,12,3,3] : Fin 5 → Nat) g ∧
      (rows.map (tailLength (vtx (groupQ g)))).min? = some ((![18,24,14,23,27] : Fin 5 → Nat) g)) := by
  decide +kernel

theorem attained_distances :
    (List.ofFn fun k : Fin 10 =>
      tailLength (contactVertex k) ((shortCuts k).foldl cutAt (start k))) =
      [6,8,6,8,8,8,0,8,0,8] := by decide +kernel

/-- Initial distances and minimax heights, in catalogue order. -/
theorem barrier_table : (List.ofFn fun k : Fin 10 => ((plan k).z, (plan k).q,
    tailLength (contactVertex k) (start k), peak k)) =
    [(68,67,41,75),(17,97,27,65),(68,67,41,75),(15,75,48,59),(17,97,27,65),
     (15,75,48,59),(20,80,23,57),(17,97,27,65),(20,80,23,57),(15,75,48,59)] := by
  decide +kernel

end CubicTrap.HaarPentagon.LongTail110

#print axioms CubicTrap.HaarPentagon.LongTail110.sharp_level
#print axioms CubicTrap.HaarPentagon.LongTail110.first_gain
#print axioms CubicTrap.HaarPentagon.LongTail110.first_gain_80
#print axioms CubicTrap.HaarPentagon.LongTail110.no_early_exposure
#print axioms CubicTrap.HaarPentagon.LongTail110.attained_with_return
#print axioms CubicTrap.HaarPentagon.LongTail110.lower_catalogue
#print axioms CubicTrap.HaarPentagon.LongTail110.attained_distances
#print axioms CubicTrap.HaarPentagon.LongTail110.barrier_table
