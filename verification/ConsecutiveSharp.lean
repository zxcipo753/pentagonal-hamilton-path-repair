import ConsecutiveHole

namespace CubicTrap.HaarPentagon.Consecutive.Sharp110
open Posa PosaExchange Alternating SharpRepair PentagonFactor
private abbrev r : ZMod 11 := 3
abbrev h : Vertex 11 := ((false,0),1)

private def vertexOf (n : ℕ) : Vertex 11 :=
  ((decide (55≤n), ((n/5)%11 : ℕ)), ((n%5:ℕ):Fin 5))

/-- The labels encode left and right blocks in order, five cyclic ports per block. -/
def path : List (Vertex 11) :=
  [74, 73, 72, 71, 70, 10, 14, 13, 12, 11, 81, 82, 83, 84, 80, 20,
   24, 23, 22, 21, 91, 92, 93, 94, 90, 30, 34, 33, 32, 31, 101, 102,
   2, 3, 4, 0, 60, 64, 63, 62, 61, 46, 47, 48, 49, 45, 105, 109,
   108, 107, 106, 36, 37, 38, 39, 35, 95, 99, 98, 97, 96, 26, 27, 28,
   29, 25, 85, 89, 88, 87, 86, 16, 17, 18, 19, 15, 75, 79, 78, 77,
   76, 6, 7, 8, 9, 5, 65, 69, 68, 67, 66, 51, 52, 53, 54, 50,
   55, 59, 58, 57, 56, 41, 42, 43, 44, 40, 100, 104, 103].map vertexOf

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem parameter_order : orderOf (3:ZMod 11)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem valid : path.Nodup ∧ path.Chain' (graph r).Adj ∧ (∀v,v∈path ↔ v≠h) := by
  constructor
  · decide
  constructor
  · change path.Chain' (fun x y => adj r x y=true)
    decide
  · decide

theorem endpoints : path.head?=some ((true,3),4) ∧ path.getLast?=some ((true,9),3) := by decide

theorem unexposed : ∀z, IsEnd path z → ¬(graph r).Adj z h := by
  intro z atEnd
  rcases atEnd with front|back
  · rw [endpoints.1] at front
    obtain rfl := (Option.some.inj front).symm
    decide
  · rw [endpoints.2] at back
    obtain rfl := (Option.some.inj back).symm
    decide

theorem palette : ConsecutiveUsed r path 0 := by
  change ∀v : Vertex 11, s(v,mate r v)∈edges path → v.2=0 ∨ v.2=0+1 ∨ v.2=0+2
  decide

theorem all_three : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 →
    ∃v : Vertex 11, v.2=i ∧ Uses path v (mate r v) := by
  intro i hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨((true,3),0),rfl,?_⟩
    change s(((true,3),0),mate r ((true,3),0))∈edges path
    decide
  · refine ⟨((false,2),1),rfl,?_⟩
    change s(((false,2),1),mate r ((false,2),1))∈edges path
    decide
  · refine ⟨((true,9),2),rfl,?_⟩
    change s(((true,9),2),mate r ((true,9),2))∈edges path
    decide

/-- Rotating the left endpoint around port 0 of its block exposes the mate of h. -/
theorem one_turn : ∃ Q z, Rotations (adj r) 1 path Q ∧ IsEnd Q z ∧ (graph r).Adj z h := by
  let Q := (path.take 4).reverse ++ path.drop 4
  have move : Q.reverse∈rightMoves (adj r) path.reverse := by decide
  refine ⟨Q,((true,3),1),?_,.inl (by decide),by decide⟩
  exact (List.reverse_reverse Q) ▸ Rotations.left .start move

/-- On a 110-vertex member, all three consecutive matching colours occur
and the minimum number of rotations needed for direct extension is one. -/
theorem sharp : (∀z, IsEnd path z → ¬(graph r).Adj z h) ∧
    ∃ Q z, Rotations (adj r) 1 path Q ∧ IsEnd Q z ∧ (graph r).Adj z h :=
  ⟨unexposed,one_turn⟩

end CubicTrap.HaarPentagon.Consecutive.Sharp110
#print axioms CubicTrap.HaarPentagon.Consecutive.Sharp110.valid
#print axioms CubicTrap.HaarPentagon.Consecutive.Sharp110.unexposed
#print axioms CubicTrap.HaarPentagon.Consecutive.Sharp110.palette
#print axioms CubicTrap.HaarPentagon.Consecutive.Sharp110.all_three
#print axioms CubicTrap.HaarPentagon.Consecutive.Sharp110.sharp
