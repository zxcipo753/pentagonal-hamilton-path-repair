import PentReach
import FrontPentHost

namespace CubicTrap.Pentagon.RootedWitness
open Posa PosaExchange Alternating PentagonFactor
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

private def table : List (List ℕ) := [[22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,33,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3],
  [22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,21,31,30,32,33],
  [22,23,33,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12,13],
  [22,23,33,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43],
  [22,23,33,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12,13,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,21,31,30,32],
  [22,23,33,43,42,44,45,35,34,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3,13,12,14,16,17,7,6,8,9,49,39,38,36],
  [22,23,33,43,42,44,45,35,34,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,36,38,39,49,9,8,6,7,17,16,14,12,13,3,2,4,5,15,25,24,26,27],
  [22,23,33,43,42,44,45,35,34,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,36,38,39,49,9,8,6,7,17,27,26,24,25,15,5,4,2,3,13,12,14,16],
  [22,23,33,43,42,44,45,35,34,32,30,31,21,20,28,29,19,18,16,14,12,13,3,2,4,5,15,25,24,26,27,17,7,6,8,9,49,39,38,36,37,47,46,48,40,41,1,11,10],
  [22,23,33,43,42,44,45,35,34,32,30,31,21,20,28,29,19,18,16,14,12,10,11,1,41,40,48,46,47,37,36,38,39,49,9,8,6,7,17,27,26,24,25,15,5,4,2,3,13],
  [22,23,13,3,2,4,5,15,25,24,26,27,17,7,6,8,9,49,39,38,36,37,47,46,48,40,41,1,11,10,12,14,16,18,19,29,28,20,21,31,30,32,34,35,45,44,42,43,33],
  [22,23,13,3,2,4,5,15,25,24,26,27,17,7,6,8,9,49,39,38,36,37,47,46,48,40,41,1,11,10,12,14,16,18,19,29,28,20,21,31,30,32,33,43,42,44,45,35,34],
  [22,23,13,3,2,4,5,15,25,24,26,27,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,33,32,30,31,21,20,28,29,19,18,16,14,12,10,11,1,41,40,48,46,47,37],
  [22,23,13,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,12,14,16,18,19,29,28,20,21,31,30,32,33,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17],
  [22,23,13,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,33,32,30,31,21,20,28,29,19,18],
  [22,23,13,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,21,31,30,32,33,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12]]
def start : List V := table.head!.map decode
private def states := table.map (List.map decode)
/-- Index of the pentagon containing a vertex. -/
def blockId (v : V) : ℕ := if v.2.2 then 5 + v.2.1.val else v.1.val
def tips : Set ℕ := { b | ∃ q z, Rooted adj start q ∧ q.getLast?=some z ∧ blockId z=b }

theorem start_path : start.Nodup ∧ start.Chain' (fun a b => adj a b=true) ∧
    (∀ x : V, x ∈ start ↔ x ≠ decode 0) := by decide

private theorem retained {q} (h : Rooted adj start q) : q ∈ states := by
  have closed : states.all (fun p => (rightMoves adj p).all (fun q => decide (q ∈ states))) = true := by decide
  induction h with
  | refl => decide
  | tail _ move ih => exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp closed _ ih) _ move)

theorem locked {q z} (h : Rooted adj start q) (last : q.getLast?=some z) :
    adj z (decode 0)=false := by
  have cert : states.all (fun p => !p.getLast?.any (fun v => adj v (decode 0))) = true := by decide
  simpa [last] using List.all_eq_true.mp cert _ (retained h)

private def state (i : ℕ) : List V := (table[i]!).map decode
private theorem every (i : Fin 16) : Rooted adj start (state i.val) := by
  have init : Rooted adj start (state 0) := by rw [show state 0=start by decide]
  have forward : ∀ j : Fin 15, state (j.val+1) ∈ rightMoves adj (state j.val) := by decide
  have go (k : ℕ) (h : k < 16) : Rooted adj start (state k) := by
    induction k with
    | zero => exact init
    | succ k ih => exact (ih (by omega)).tail (forward ⟨k,by omega⟩)
  exact go i.val i.isLt

/-- Cyclic order of the sixteen rooted path orderings. -/
def cycleState (i : Fin 16) : List V := state i.val

theorem cycle_injective : Function.Injective cycleState := by
  change ∀ i j : Fin 16, cycleState i = cycleState j → i=j
  decide

theorem cycle_exhaustive (q : List V) : Rooted adj start q ↔ ∃ i : Fin 16, cycleState i = q := by
  constructor
  · intro h
    have member := retained h
    rw [show states = List.ofFn cycleState by decide] at member
    exact List.mem_ofFn.mp member
  · rintro ⟨i,rfl⟩
    exact every i

/-- The predecessor pivot leaves the ordering fixed. The two other pivots
are exactly the two neighboring states, including the 15-to-0 edge. -/
theorem cycle_moves : ∀ i : Fin 16, (rightMoves adj (cycleState i)).Perm
    [cycleState i, cycleState (i-1), cycleState (i+1)] := by decide

theorem rooted_orbit_card : Nat.card {q : List V // Rooted adj start q} = 16 := by
  let f (i : Fin 16) : {q : List V // Rooted adj start q} := ⟨cycleState i,every i⟩
  have inj : Function.Injective f := fun _ _ h => cycle_injective (congrArg Subtype.val h)
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨i,hi⟩ := (cycle_exhaustive q.val).mp q.property
    exact ⟨i,Subtype.ext hi⟩
  simpa using Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩).symm

theorem endpoints_of_start : start.head? = some (decode 22) ∧ start.getLast? = some (decode 3) := by decide

theorem reachable_blocks : tips = (↑({1,3,6,8} : Finset ℕ) : Set ℕ) := by
  ext b; constructor
  · rintro ⟨q,z,h,tail,rfl⟩
    have cert : states.all (fun p => p.getLast?.any (fun v => decide (blockId v ∈ ({1,3,6,8} : Finset ℕ)))) = true := by decide
    simpa [tail] using List.all_eq_true.mp cert _ (retained h)
  · intro h
    have poss : ∀ b ∈ ({1,3,6,8} : Finset ℕ), ∃ i : Fin 16, (state i.val).getLast?.any (fun v => blockId v == b) = true := by decide
    obtain ⟨i,hi⟩ := poss b h
    cases last : (state i.val).getLast? with
    | none => simp [last] at hi
    | some z => exact ⟨_,z,every i,last,by simpa [last] using hi⟩

/-- Moving both ends repairs this same ordering. -/
theorem repair : ∃ q z, Rotations adj 3 start q ∧ IsEnd q z ∧ adj z (decode 0)=true := by
  have h0 : Rotations adj 0 start start := .start
  let s1 := ([21,31,30,32,33,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12,13,23,22,20,28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3] : List ℕ).map decode
  have h1 : Rotations adj 1 start s1 := by
    have m : s1.reverse ∈ rightMoves adj start.reverse := by decide
    simpa only [List.reverse_reverse] using h0.left m
  let s2 := ([21,31,30,32,33,43,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42] : List ℕ).map decode
  have h2 : Rotations adj 2 start s2 := h1.right (by decide)
  let s3 := ([1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3,43,33,32,30,31,21,11,10,18,19,29,28,20,22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42] : List ℕ).map decode
  have h3 : Rotations adj 3 start s3 := by
    have m : s3.reverse ∈ rightMoves adj s2.reverse := by decide
    simpa only [List.reverse_reverse] using h2.left m
  exact ⟨s3,decode 1,h3,Or.inl (by decide),by decide⟩

end CubicTrap.Pentagon.RootedWitness
#print axioms CubicTrap.Pentagon.RootedWitness.locked
#print axioms CubicTrap.Pentagon.RootedWitness.reachable_blocks
#print axioms CubicTrap.Pentagon.RootedWitness.repair

#print axioms CubicTrap.Pentagon.RootedWitness.rooted_orbit_card
#print axioms CubicTrap.Pentagon.RootedWitness.cycle_moves
