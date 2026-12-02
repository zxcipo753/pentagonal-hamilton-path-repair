import FrontPentHost
import FrontCount

namespace CubicTrap.Pentagon
open Posa Alternating
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- Number of inter-pentagon matching edges traversed by the ordering. -/
def score : List V → ℕ
  | x :: y :: t => (if mate x = y then 1 else 0) + score (y :: t)
  | _ => 0

/-- Both orientations are retained so each transition is an actual Pósa move. -/
private def moves (p : List V) :=
  rightMoves adj p ++ (rightMoves adj p.reverse).map List.reverse

/-- Rotations are allowed as long as every visited ordering keeps score at least k. -/
inductive Above (k : ℕ) (p : List V) : List V → Prop where
  | start : k ≤ score p → Above k p p
  | step {q r} : Above k p q → r ∈ moves q → k ≤ score r → Above k p r

def hole := decode 0
private def codes : List (List ℕ) := [[14,15,5,45,44,46,47,7,17,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,27,37,36,38,30,32,34,35,25,24],
  [14,15,5,45,44,46,47,7,17,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,24,25,35,34,32,30,38,36,37,27,26,28,29,39,49,48,40,42,43,33,23],
  [14,15,5,45,44,46,47,7,17,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,24,25,35,34,32,30,38,36,37,27],
  [13,3,2,4,6,8,9,19,18,16,17,7,47,46,44,45,5,15,14,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,27,37,36,38,30,32,34,35,25,24],
  [17,7,47,46,44,45,5,15,14,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,27,37,36,38,30,32,34,35,25,24]]
def seed : List V := (codes.head!).map decode
private def states : List (List V) := codes.map (List.map decode)
private def stage (k : ℕ) : List V := (([[14,15,5,45,44,46,47,7,17,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,27,37,36,38,30,32,34,35,25,24],
  [14,15,5,45,44,46,47,7,17,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,24,25,35,34,32,30,38,36,37,27],
  [13,3,2,4,6,8,9,19,18,16,17,7,47,46,44,45,5,15,14,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,24,25,35,34,32,30,38,36,37,27],
  [13,3,2,4,6,8,9,19,18,16,17,27,37,36,38,30,32,34,35,25,24,26,28,29,39,49,48,40,42,43,33,23,22,20,21,31,41,1,11,10,12,14,15,5,45,44,46,47,7],
  [13,3,2,4,6,7,47,46,44,45,5,15,14,12,10,11,1,41,31,21,20,22,23,33,43,42,40,48,49,39,29,28,26,24,25,35,34,32,30,38,36,37,27,17,16,18,19,9,8]] : List (List ℕ))[k]!).map decode
private def exposed (p : List V) := (p.head?.any (adj hole) || p.getLast?.any (adj hole))

theorem seed_spec : seed.Nodup ∧ seed.Chain' (fun x y => adj x y = true) ∧
    (∀ x : V, x ∈ seed ↔ x ≠ hole) ∧ score seed = 18 := by decide

private theorem closed {p q} (hp : p ∈ states) (hq : q ∈ moves p) (hk : 17 ≤ score q) :
    q ∈ states := by
  have h : states.all (fun s => (moves s).all (fun t => decide (17 ≤ score t → t ∈ states))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq) hk

/-- Every successful rotation sequence must fall strictly below the initial score. -/
theorem requires_loss {q} (h : Above 17 seed q) :
    (∀ z, Alternating.IsEnd q z → adj hole z = false) := by
  have mem : q ∈ states := by
    induction h with
    | start => decide
    | step _ move bound ih => exact closed ih move bound
  have hs : states.all (fun s => !exposed s) = true := by decide
  have hn : exposed q = false := by simpa using List.all_eq_true.mp hs q mem
  intro z ez
  change (_ || _) = false at hn
  have ends := Bool.or_eq_false_iff.mp hn
  rcases ez with h|h
  · simpa [h] using ends.1
  · simpa [h] using ends.2

private def layer (p : List V) : ℕ → List (List V)
  | 0 => [p]
  | n+1 => (layer p n).flatMap moves

private theorem in_layer {n p q} (h : Rotations adj n p q) : q ∈ layer p n := by
  induction h with
  | start => exact .head _
  | right _ step ih =>
    exact List.mem_flatMap.mpr ⟨_,ih,List.mem_append_left _ step⟩
  | left _ step ih =>
    exact List.mem_flatMap.mpr ⟨_,ih,List.mem_append_right _ (List.mem_map.mpr ⟨_,step,rfl⟩)⟩

/-- No unrestricted walk of at most three rotations exposes the hole. -/
theorem four_necessary {n q z} (rot : Rotations adj n seed q)
    (endz : Alternating.IsEnd q z) (adjacent : adj hole z = true) : 4 ≤ n := by
  by_contra! short
  have cert : ∀ i : Fin 4, (layer seed i.val).all (fun s => !exposed s) = true := by decide
  have hn : exposed q = false := by
    simpa using List.all_eq_true.mp (cert ⟨n,short⟩) q (in_layer rot)
  change (_ || _) = false at hn
  have ends := Bool.or_eq_false_iff.mp hn
  rcases endz with h|h
  · simpa [h,adjacent] using ends.1
  · simpa [h,adjacent] using ends.2

/-- A drop of two suffices along an explicit four-rotation route. -/
theorem two_loss_suffices : ∃ q, Above 16 seed q ∧ Rotations adj 4 seed q ∧
    ∃ z, Alternating.IsEnd q z ∧ adj hole z = true := by
  have h0 : Above 16 seed (stage 0) := by rw [show stage 0 = seed by decide]; exact .start (by decide)
  have r0 : Rotations adj 0 seed (stage 0) := by rw [show stage 0 = seed by decide]; exact .start
  have h1 : Above 16 seed (stage 1) := .step h0 (by decide) (by decide)
  have r1 : Rotations adj 1 seed (stage 1) := r0.right (by decide)
  have h2 : Above 16 seed (stage 2) := .step h1 (by decide) (by decide)
  have r2 : Rotations adj 2 seed (stage 2) := by
    have m : (stage 2).reverse ∈ rightMoves adj (stage 1).reverse := by decide
    simpa only [List.reverse_reverse] using r1.left m
  have h3 : Above 16 seed (stage 3) := .step h2 (by decide) (by decide)
  have r3 : Rotations adj 3 seed (stage 3) := r2.right (by decide)
  have h4 : Above 16 seed (stage 4) := .step h3 (by decide) (by decide)
  have r4 : Rotations adj 4 seed (stage 4) := r3.right (by decide)
  exact ⟨stage 4,h4,r4,decode 8,Or.inr (by decide),by decide⟩

end CubicTrap.Pentagon
#print axioms CubicTrap.Pentagon.requires_loss
#print axioms CubicTrap.Pentagon.two_loss_suffices

#print axioms CubicTrap.Pentagon.four_necessary
