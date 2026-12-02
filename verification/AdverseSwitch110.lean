import UnicyclicContactInputs
import WrongWayLock
import SeparatedPostTurn
namespace CubicTrap.HaarPentagon.AdverseSwitch110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open WrongWay110 (h f)
open private CubicTrap.HaarPentagon.WrongWay110.replay from WrongWayLock
private abbrev Vtx := Vertex 11
set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

/-- Physical labels in the four-colour adverse path. -/
def labels : List Nat := [
  7, 87, 88, 89, 85, 86, 11, 12, 92, 91, 90, 94, 93,
  48, 49, 45, 46, 47, 72, 71, 51, 52, 77, 76, 75, 79,
  78, 33, 34, 30, 31, 32, 57, 56, 36, 37, 62, 61, 41,
  40, 44, 43, 42, 67, 66, 65, 69, 68, 23, 24, 20, 80,
  84, 83, 38, 39, 35, 95, 99, 98, 53, 54, 50, 55, 59,
  58, 13, 14, 10, 70, 74, 73, 28, 27, 107, 106, 105, 109,
  108, 8, 9, 5, 6, 81, 82, 2, 3, 4, 0, 60, 64,
  63, 18, 19, 15, 16, 17, 97, 96, 21, 22, 102, 103, 104,
  100, 101, 26, 25, 29]
def path := labels.map vtx
private abbrev z := mate param f
private abbrev K := withoutEdge G f z
private def first := commit path false (vtx 28)
private def second := commit first true (vtx 8)

theorem normal_adverse :
    path.Nodup ∧ EdgeChain G path ∧ (∀v : Vtx,v∈path ↔ v≠h) ∧
    ThroughHole (frame param) WrongWay110.A path ∧ ThroughMate (frame param) WrongWay110.B path ∧
    (∀c : Fin 5,path.any (fun x=>x.2==c && decide (s(x,mate param x)∈edges path))=decide (c≠4)) ∧
    ¬Uses path f z ∧ path.head?=some (vtx 7) ∧ path.getLast?=some (vtx 29) ∧
    f=vtx 79 ∧ z=vtx 9 ∧ h=vtx 1 ∧
    ((path.drop 79).take 4).map lab=[8,9,5,6] ∧ (path.drop 83).length=26 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  · decide +kernel
  · unfold ThroughHole Uses IsEnd
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · unfold ThroughMate MateForms.Pattern Uses IsEnd
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · decide +kernel
  · unfold Uses; decide +kernel
  all_goals decide +kernel

/-- The first right rotation uses pivot 28 and the second, at the opposite
end, uses pivot 8. The final head is the outer partner 9. -/
theorem two_ended_switch :
    Pivot K path (vtx 29) (vtx 28) (vtx 27) first ∧
    Pivot K first.reverse (vtx 7) (vtx 8) (vtx 9) second.reverse ∧
    Rotations K 2 path second ∧ second.head?=some z := by
  have one : Pivot K path (vtx 29) (vtx 28) (vtx 27) first :=
    ⟨by decide +kernel,by decide +kernel,path.take 72,path.drop 74,by decide +kernel,by decide +kernel⟩
  have two : Pivot K first.reverse (vtx 7) (vtx 8) (vtx 9) second.reverse :=
    ⟨by decide +kernel,by decide +kernel,first.reverse.take 6,first.reverse.drop 8,by decide +kernel,by decide +kernel⟩
  exact ⟨one,two,by simpa using Rotations.left (Rotations.right .start one.move) two.move,by decide +kernel⟩

theorem complete : HoleSubdivision.HoleGraph.ExchangeRepair (graph param) h 2 path := by
  let H := frameRim (frame param) (vtx 76)
  obtain ⟨nd,leg,span,_,_,_,safe,_⟩ := normal_adverse
  have ff : H.f 3=f := by decide +kernel
  exact ShieldEndpoint.reached_outer_completes (graph param) (frame param) (fun _ _=>Iff.rfl) H
    (by decide +kernel) (i:=3) (.inr rfl) nd leg span (by simpa only [ff] using safe)
      (by simpa only [ff] using two_ended_switch.2.2.1.reach) (.inl (by simpa only [ff] using two_ended_switch.2.2.2))


private def fixedLeftCodes : List (Nat × Nat) := [
  (0, 73), (0, 59), (1, 76), (2, 71), (3, 105), (4, 105), (5, 90),
  (6, 4), (7, 71), (8, 53), (9, 19), (10, 29), (11, 59), (12, 71),
  (13, 7), (14, 105), (15, 10), (16, 11), (17, 76), (18, 69), (19, 79),
  (20, 105), (21, 64), (22, 3), (23, 67), (24, 88), (25, 50), (26, 2),
  (27, 105), (28, 23), (29, 4), (30, 3), (31, 88), (32, 25), (33, 62),
  (34, 105), (35, 21), (36, 34), (37, 18), (38, 91), (39, 33), (40, 88),
  (41, 30), (42, 18), (43, 72), (44, 88), (45, 50), (46, 105), (47, 69),
  (48, 53), (50, 6), (51, 105), (52, 20), (53, 69), (54, 97), (55, 3),
  (56, 67), (57, 105), (58, 93), (59, 48), (60, 66), (61, 74), (62, 9),
  (63, 6), (64, 60), (65, 57), (66, 93), (67, 2), (68, 20), (69, 62),
  (70, 93), (71, 85), (72, 12), (73, 97), (74, 100), (75, 34), (76, 22),
  (77, 71), (78, 100), (79, 51), (80, 32)]

private def fixedLeftRows : Array (List Nat) := #[
  [0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 5], [2, 4, 6], [3, 5, 7], [4, 6, 8],
  [5, 7, 9], [6, 8, 10], [7, 9, 11], [8, 10, 12], [9, 11, 13], [10, 12, 14], [11, 13, 15],
  [12, 14, 16], [13, 15, 17], [14, 16, 18], [15, 17, 19], [16, 18, 20], [17, 19, 21], [18, 20, 22],
  [19, 21, 23], [20, 22, 24], [21, 23, 25], [22, 24, 26], [23, 25, 27], [24, 26, 28], [25, 27, 29],
  [26, 28, 30], [27, 29, 31], [28, 30, 32], [29, 31, 33], [30, 32, 34], [31, 33, 35], [32, 34, 36],
  [33, 35, 37], [34, 36, 38], [35, 37, 39], [36, 38, 40], [37, 39, 41], [38, 40, 42], [39, 41, 43],
  [40, 42, 44], [41, 43, 45], [42, 44, 46], [43, 45, 47], [44, 46, 48], [45, 47, 49], [46, 48, 50],
  [47, 49], [48, 50, 51], [50, 51, 52], [51, 52, 53], [52, 53, 54], [53, 54, 55], [54, 55, 56],
  [55, 56, 57], [56, 57, 58], [57, 58, 59], [58, 59, 60], [59, 60, 61], [60, 61, 62], [61, 62, 63],
  [62, 63, 64], [63, 64, 65], [64, 65, 66], [65, 66, 67], [66, 67, 68], [67, 68, 69], [68, 69, 70],
  [69, 70, 71], [70, 71, 72], [71, 72, 73], [72, 73, 74], [73, 74, 75], [74, 75, 76], [75, 76, 77],
  [76, 77, 78], [77, 78, 79], [78, 79, 80], [79, 80, 81], [80, 81]]

private def fixedRightCodes : List (Nat × Nat) := [
  (0, 27), (0, 30), (1, 73), (2, 105), (3, 94), (4, 61), (5, 49),
  (6, 58), (7, 105), (8, 6), (10, 93), (11, 18), (12, 62), (13, 70),
  (14, 94), (15, 91), (16, 59), (17, 56), (18, 22), (19, 51), (20, 36),
  (21, 80)]

private def fixedRightRows : Array (List Nat) := #[
  [0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 5], [2, 4, 6], [3, 5, 7], [4, 6, 8],
  [5, 7, 9], [6, 8, 10], [7, 9], [8, 10, 11], [10, 11, 12], [11, 12, 13], [12, 13, 14],
  [13, 14, 15], [14, 15, 16], [15, 16, 17], [16, 17, 18], [17, 18, 19], [18, 19, 20], [19, 20, 21],
  [20, 21, 22], [21, 22]]
private abbrev states (P : List Vtx) (code : List (Nat × Nat)) :=
  CubicTrap.HaarPentagon.WrongWay110.replay P code

private def rowOK {n : Nat} (s : Array (List Vtx)) (rows : Array (List Nat)) (j : Fin n) : Bool :=
  let next := rows[j.val]!
  (s[j.val]!).getLast? != some z &&
  (rightMoves K s[j.val]!).all (fun Q=>next.any (fun k=>k<n && s[k]! == Q))

private theorem invariant {P Q : List Vtx} {s : Array (List Vtx)} {rows : Array (List Nat)} {n : Nat}
    (pos : 0<n) (start : s[0]! = P) (checked : ∀j : Fin n,rowOK s rows j=true) (run : Rooted K P Q) :
    ∃ j : Fin n,s[j.val]! = Q ∧ Q.getLast?≠some z := by
  have inside : ∃j : Fin n,s[j.val]! = Q := by
    induction run with
    | refl => exact ⟨⟨0,pos⟩,start⟩
    | tail _ move ih =>
      obtain ⟨j,rfl⟩ := ih
      have all := (Bool.and_eq_true_iff.mp (checked j)).2
      obtain ⟨k,_,matchQ⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _ move)
      have parts := Bool.and_eq_true_iff.mp matchQ
      exact ⟨⟨k,by simpa using parts.1⟩,by simpa using parts.2⟩
  obtain ⟨j,rfl⟩ := inside
  exact ⟨j,rfl,by simpa using (Bool.and_eq_true_iff.mp (checked j)).1⟩

private theorem left_table (j : Fin 82) :
    rowOK (states path fixedLeftCodes) fixedLeftRows j=true := by revert j; decide +kernel

private theorem right_table (j : Fin 23) :
    rowOK (states path.reverse fixedRightCodes) fixedRightRows j=true := by revert j; decide +kernel

/-- Holding either endpoint fixed excludes the outer partner from every
reachable moving endpoint. The two closed certificates cover all
successors preserving the protective edge deletion. -/
theorem both_fixed_miss {Q : List Vtx} :
    (Rooted K path Q → Q.getLast?≠some z) ∧ (Rooted K path.reverse Q → Q.getLast?≠some z) :=
  ⟨fun run=>(invariant (by decide) (by decide +kernel) left_table run).choose_spec.2,
   fun run=>(invariant (by decide) (by decide +kernel) right_table run).choose_spec.2⟩

private def parentOK {n : Nat} (s : Array (List Vtx)) (code : List (Nat × Nat)) (j : Fin n) : Bool :=
  j.val == 0 || let p := code[j.val-1]!.1
                p<j.val && (rightMoves K s[p]!).contains (s[j.val]!)

private theorem tree_reachable {n : Nat} {P : List Vtx} {s : Array (List Vtx)} {code : List (Nat × Nat)}
    (start : s[0]! = P) (checked : ∀j : Fin n,parentOK s code j=true) (j) (hj : j<n) :
    Rooted K P s[j]! := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases zero : j=0
    · subst j; rw [start]
    let p := code[j-1]!.1
    have step : p<j ∧ s[j]!∈rightMoves K s[p]! := by simpa [parentOK,p,zero] using checked ⟨j,hj⟩
    exact (ih p step.1 (step.1.trans hj)).tail step.2

private def orders (s : Array (List Vtx)) (n : Nat) := (List.ofFn (fun j : Fin n=>s[j.val]!)).toFinset

private theorem covers {n : Nat} {P : List Vtx} {s : Array (List Vtx)}
    {code : List (Nat × Nat)} {rows : Array (List Nat)}
    (pos : 0<n) (start : s[0]! = P) (next : ∀j : Fin n,rowOK s rows j=true)
    (parents : ∀j : Fin n,parentOK s code j=true) (Q : List Vtx) :
    Q∈orders s n ↔ Rooted K P Q := by
  simp only [orders,List.mem_toFinset,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact tree_reachable start parents j j.isLt
  · intro run
    obtain ⟨j,eqv,_⟩ := invariant pos start next run
    exact ⟨j,eqv⟩

/-- The certificates give exactly 82 and 23 different physical
orders, respectively, over arbitrary-length one-ended preparations. -/
theorem fixed_component_sizes :
    ∃ A B : Finset (List Vtx), A.card=82 ∧ B.card=23 ∧
      (∀Q,Q∈A ↔ Rooted K path Q) ∧ (∀Q,Q∈B ↔ Rooted K path.reverse Q) := by
  refine ⟨orders (states path fixedLeftCodes) 82,orders (states path.reverse fixedRightCodes) 23,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · exact covers (by decide) (by decide +kernel) left_table
      (code:=fixedLeftCodes) (by decide +kernel)
  · exact covers (by decide) (by decide +kernel) right_table
      (code:=fixedRightCodes) (by decide +kernel)

/-- Blocks with every live port present in the strict tail after vertex 6. -/
def eligible : Finset (Block 11) := Finset.univ.filter fun b=>
  ∀j : Fin 5,(b,j)≠h → (b,j)∈path.drop 83

private abbrev block (i : Nat) := (vtx (5*i)).1
private abbrev F := frame param
private instance quotientAdj : DecidableRel F.quotientGraph.Adj := fun a b=>
  decidable_of_iff (∃i : Fin 5,cross param a i=b) ⟨
    fun ⟨i,hi⟩=>⟨(a,i),rfl,hi⟩,
    fun ⟨⟨c,i⟩,hc,hi⟩=>⟨i,(show c=a from hc) ▸ hi⟩⟩

/-- The eight occupied blocks include a four-cycle. The three blocks
containing all their live ports induce only the edge 0--20. -/
theorem strict_tail_blocks :
    ((path.drop 83).map Prod.fst).toFinset =
      {block 0,block 3,block 4,block 5,block 12,block 16,block 19,block 20} ∧
    eligible={block 0,block 3,block 20} ∧
    (∀x∈eligible,∀y∈eligible,F.quotientGraph.Adj x y ↔ s(x,y)=s(block 0,block 20)) ∧
    let square : Fin 4→Block 11 := ![block 0,block 16,block 4,block 20]
    Function.Injective square ∧ ∀i,F.quotientGraph.Adj (square i) (square (i+1)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end CubicTrap.HaarPentagon.AdverseSwitch110
#print axioms CubicTrap.HaarPentagon.AdverseSwitch110.normal_adverse
#print axioms CubicTrap.HaarPentagon.AdverseSwitch110.two_ended_switch
#print axioms CubicTrap.HaarPentagon.AdverseSwitch110.complete
#print axioms CubicTrap.HaarPentagon.AdverseSwitch110.both_fixed_miss
#print axioms CubicTrap.HaarPentagon.AdverseSwitch110.fixed_component_sizes
#print axioms CubicTrap.HaarPentagon.AdverseSwitch110.strict_tail_blocks
