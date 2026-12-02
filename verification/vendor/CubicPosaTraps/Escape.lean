import Counterexample

/-! A different ordering on the very same support extends at vertex 41.
The concrete exchange certificate records seven rotations, two simultaneously
replaced edges, and the newly appended vertex in the order-120 graph. -/
namespace CubicTrap
open Posa

/-- Alternative right half, before reversing it to join the reflected half. -/
def reroutedCodes : List ℕ :=
  [0,8,17,15,7,4,2,11,9,16,14,6,5,3,10,13,12,20,22,25,33,35,36,44,46,49,48,
   47,38,40,43,51,53,54,55,52,45,37,34,32,24,23,21,28,26,18,19,27,29,30,31,39,41]

def rerouted := reroutedCodes.map (atCode 0)
def repaired (m : ℕ) := (rerouted.map (reduce m)).reverse ++ room.map (other m)
def extra (m : ℕ) := reduce m (atCode 0 42)

private theorem perm_room : rerouted.Perm room := by decide
private theorem rerouted_chain : rerouted.Chain' (fun x y => adj x y = true) := by decide
private theorem rerouted_head : rerouted.head? = some (0,0) := by decide
private theorem rerouted_last : rerouted.getLast? = some (atCode 0 41) := by decide
private theorem room42 : atCode 0 42 ∉ room := by decide

theorem repaired_support (m : ℕ) : (repaired m).Perm (witness m) :=
  ((List.reverse_perm _).trans ((perm_room.map (reduce m)).trans (List.reverse_perm _).symm)).append_right _

theorem extra_new (m : ℕ) (hm : 20 ≤ m) : extra m ∉ witness m := by
  intro hx
  have hx42 : InRoom (atCode 0 42) := by unfold InRoom; decide
  rcases List.mem_append.mp hx with hl|hr
  · obtain ⟨y,hy,h⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    have h0 : 0 ≤ height y ∧ height y ≤ 9 := rooms_bounds _ room_mem _ hy
    have he : y = atCode 0 42 := by
      change 0 ≤ height (atCode 0 42) ∧ _ at hx42
      exact band_inj (m := m) 0 (by omega) (by omega) h
    exact room42 (he ▸ hy)
  · obtain ⟨y,hy,h⟩ := List.mem_map.mp hr
    exact opposite_bands hm hx42 (rooms_bounds _ room_mem _ hy) h.symm

theorem repaired_path (m : ℕ) : (repaired m).Chain' (fun x y => adj x y = true) := by
  apply List.chain'_append.mpr
  constructor
  · apply List.chain'_reverse.mpr
    exact List.chain'_map_of_chain' _ (fun _ _ h => adj_symm (reduce_adj m h)) rerouted_chain
  constructor
  · exact List.chain'_map_of_chain' _ (fun _ _ h => mirror_adj_forward (reduce_adj m h)) room_chain
  · intro x hx y hy
    simp only [List.getLast?_reverse,List.head?_map,rerouted_head,room_head,Option.map_some,
      Option.mem_def,Option.some.injEq] at hx hy
    change some (reduce m (0,0)) = some x at hx
    change some (other m (0,0)) = some y at hy
    injection hx with hx
    injection hy with hy
    subst x
    subst y
    exact adj_iff.mpr (.inr (.inr (Prod.ext (by simp [other,mirror,reduce,down])
      (show F 0 = C 0 by decide))))

private theorem repaired_head (m : ℕ) :
    (repaired m).head? = some (reduce m (atCode 0 41)) := by
  simp [repaired,List.head?_append,List.head?_reverse,List.getLast?_map,rerouted_last]

theorem same_support_extension (m : ℕ) (hm : 20 ≤ m) :
    (repaired m).Perm (witness m) ∧
    (extra m :: repaired m).Nodup ∧
    (extra m :: repaired m).Chain' (fun x y => adj x y = true) := by
  refine ⟨repaired_support m, List.nodup_cons.mpr ⟨?_,(repaired_support m).nodup_iff.mpr
    (witness_nodup _ hm)⟩,?_⟩
  · exact fun hx => extra_new _ hm ((repaired_support m).mem_iff.mp hx)
  · apply List.chain'_cons.mpr
    refine ⟨?_,repaired_path _⟩
    exact reduce_adj m (show adj (atCode 0 42) (atCode 0 41) = true by decide)

/-- Indices identify the pivots along the integer room. -/
private def pivotWord (p : List ℕ) (x : ℕ) : List ℕ :=
  let j := p.idxOf x + 1
  p.take j ++ (p.drop j).reverse

private def trail : List (List ℕ) :=
  [15,20,30,40,25,23,16].scanl pivotWord [0,8,17,15,22,25,24,32,41,39,31,30,38,47,48,49,46,44,36,35,33,40,43,51,53,54,55,52,45,37,34,27,29,20,12,13,10,3,5,6,14,23,21,28,26,18,19,16,9,11,2,4,7]

private def stage (j : Fin 8) : List (V 20) :=
  (((trail[j.val]!).map (atCode 0)).map (reduce 20)).reverse ++ room.map (other 20)

private theorem original_stage : stage 0 = witness 20 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem seven_moves :
    ∀ j : Fin 7, (stage j.succ).reverse ∈ rightMoves adj (stage j.castSucc).reverse := by decide

theorem seven_rotations : Reach adj (witness 20) (stage 7) := by
  have step (j : Fin 7) (h : Reach adj (witness 20) (stage j.castSucc)) :
      Reach adj (witness 20) (stage j.succ) := by
    simpa using Reach.left h (seven_moves j)
  have init : Reach adj (witness 20) (stage 0) := original_stage ▸ Reach.start
  exact step 6 (step 5 (step 4 (step 3 (step 2 (step 1 (step 0 init))))))

/-- Canonical unordered edges on the 120-vertex labelled instance. -/
private def code (x : V 20) : ℕ := 6*x.1.val+x.2.val
private def edgeCodes (p : List (V 20)) : Finset (ℕ × ℕ) :=
  ((p.zip p.tail).map fun (x,y) => (min (code x) (code y),max (code x) (code y))).toFinset

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem two_edge_repair :
    edgeCodes (stage 7) \ edgeCodes (repaired 20) = {(27,34),(32,41)} ∧
    edgeCodes (repaired 20) \ edgeCodes (stage 7) = {(19,27),(32,34)} := by decide

end CubicTrap
