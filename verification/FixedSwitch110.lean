import PaletteWitness110
import AdverseSwitch110
import ElevenAtlasReplay
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon.FixedSwitch110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open ElevenAtlas PentagonFactor.ShieldPort
set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

private abbrev r : ZMod 11 := 3
def labels : List Nat := [
  0, 1, 2, 3, 4, 79, 75, 15, 16, 17, 18, 19, 94, 93,
  92, 91, 90, 30, 31, 32, 33, 34, 109, 108, 28, 27, 26, 96,
  95, 99, 98, 97, 52, 51, 50, 55, 56, 41, 42, 87, 86, 85,
  25, 29, 104, 100, 101, 102, 103, 23, 24, 20, 21, 22, 67, 66,
  65, 5, 9, 8, 88, 89, 14, 13, 12, 57, 58, 59, 39, 35,
  36, 37, 38, 63, 62, 61, 60, 64, 44, 43, 68, 69, 49, 48,
  47, 46, 45, 105, 106, 107, 7, 6, 76, 77, 78, 53, 54, 74,
  73, 72, 71, 70, 10, 11, 81, 82, 83, 84, 80]
def path := labels.map vtx
def front := path.take 2
def tail := path.drop 5
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,0)

/-- An adverse five-colour order with the unoccupied vertex labelled 40. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 11,v∈path ↔ v≠atlasHole r 0) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=104 ∧
    mate r (innerRim.f 0)=atlasHole r 0 ∧ mate r (innerRim.f 2)=outerRim.f 2 ∧
    ¬Uses path (innerRim.f 2) (outerRim.f 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  all_goals first | decide +kernel | unfold Uses; decide +kernel


theorem multiplier_order : orderOf (3 : ZMod 11)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem full_palette : ∀c : Fin 5,∃x : Vertex 11,x.2=c ∧ Uses path x (mate r x) := by
  unfold Uses
  decide +kernel


theorem occupied : tailOccupancy (frame r) tail=↑PaletteWitness110.occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=PaletteWitness110.occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈PaletteWitness110.occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=21 ∧ Nat.card ((frame r).quotientGraph.induce O).edgeSet=50 := by
  dsimp only
  have occ : tailOccupancy (frame r) tail = tailOccupancy (frame r) PaletteWitness110.tail := occupied.trans PaletteWitness110.occupied.symm
  rw [occ]
  exact PaletteWitness110.exact_counts

private abbrev V := Vertex 11
private abbrev h := atlasHole r 0
private abbrev E := adj r

/-- A rooted family stops short of both a direct extension and a cycle
through the punctured vertex set. -/
def Stuck (Q : List V) : Prop :=
  (∀z,IsEnd Q z → E z h=false) ∧ ∀a b,Q.head?=some a → Q.getLast?=some b → E a b=false

private def noExit (Q : List V) : Bool :=
  match Q.head?,Q.getLast? with
  | some a,some b => !(E a h || E b h || E a b)
  | _,_ => false

private theorem noExit_sound {Q : List V} (ok : noExit Q=true) : Stuck Q := by
  unfold noExit at ok
  split at ok
  next a b hd tl =>
    obtain ⟨⟨f,t⟩,cut⟩ := (show (E a h=false ∧ E b h=false) ∧ E a b=false by simpa using ok)
    constructor
    · intro z tip
      rcases tip with first|last
      · exact Option.some.inj (hd.symm.trans first) ▸ f
      · exact Option.some.inj (tl.symm.trans last) ▸ t
    · intro x y first last
      cases Option.some.inj (hd.symm.trans first)
      cases Option.some.inj (tl.symm.trans last)
      exact cut
  next => contradiction

open private CubicTrap.HaarPentagon.WrongWay110.replay from WrongWayLock
private abbrev states := CubicTrap.HaarPentagon.WrongWay110.replay
private def rowOK {n : Nat} (s : Array (List V)) (rows : Array (List Nat)) (j : Fin n) : Bool :=
  noExit s[j.val]! && (rightMoves E s[j.val]!).all (fun Q => rows[j.val]!.any fun k=>k<n && s[k]! == Q)

private theorem invariant {Q P : List V} {n : Nat} (s : Array (List V)) (rows : Array (List Nat))
    (pos : 0<n) (start : s[0]! = P) (check : ∀j : Fin n,rowOK s rows j=true) (run : Rooted E P Q) :
    ∃i : Fin n,s[i.val]! = Q ∧ Stuck Q := by
  have covered : ∃i : Fin n,s[i.val]! = Q := by
    induction run with
    | refl => exact ⟨⟨0,pos⟩,start⟩
    | tail _ step ih =>
      obtain ⟨i,rfl⟩ := ih
      obtain ⟨k,_,t⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (check i)).2 _ step)
      obtain ⟨lo,eqv⟩ := Bool.and_eq_true_iff.mp t
      exact ⟨⟨k,by simpa using lo⟩,by simpa using eqv⟩
  obtain ⟨i,rfl⟩ := covered
  exact ⟨i,rfl,noExit_sound (Bool.and_eq_true_iff.mp (check i)).1⟩

private def headTree : List (Nat×Nat) := [(0, 105), (0, 52), (1, 72), (2, 16), (3, 69), (4, 13), (5, 29), (6, 95), (7, 88), (8, 56), (9, 85), (10, 105), (11, 16), (12, 91), (13, 13), (14, 69), (15, 72), (16, 13), (17, 36), (18, 55), (19, 105), (20, 91), (21, 91), (22, 105), (23, 72), (24, 23), (25, 13), (26, 20), (27, 52), (28, 65), (29, 85)]
private def headRows : Array (List Nat) := #[[0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 5], [2, 4, 6], [3, 5, 7], [4, 6, 8], [5, 7, 9], [6, 8, 10], [7, 9, 11], [8, 10, 12], [9, 11, 13], [10, 12, 14], [11, 13, 15], [12, 14, 16], [13, 15, 17], [14, 16, 18], [15, 17, 19], [16, 18, 20], [17, 19, 21], [18, 20, 22], [19, 21, 23], [20, 22, 24], [21, 23, 25], [22, 24, 26], [23, 25, 27], [24, 26, 28], [25, 27, 29], [26, 28, 30], [27, 29, 31], [28, 30, 31], [29, 30, 31]]
private abbrev headStates := states path headTree
private theorem headChecked : ∀i : Fin 32,rowOK headStates headRows i=true := by decide +kernel

private def tailTree : List (Nat×Nat) := [(0, 105), (0, 33), (1, 3), (2, 24), (3, 75), (4, 86), (5, 72), (6, 37), (7, 32), (8, 7), (9, 88), (10, 105), (11, 85), (12, 58), (13, 19), (14, 74), (15, 16), (16, 57), (17, 72), (18, 92), (19, 36), (20, 58), (21, 105), (22, 82), (23, 91), (24, 105), (25, 72), (26, 3), (27, 16), (28, 26), (29, 55), (30, 23), (31, 85), (32, 68)]
private def tailRows : Array (List Nat) := #[[0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 5], [2, 4, 6], [3, 5, 7], [4, 6, 8], [5, 7, 9], [6, 8, 10], [7, 9, 11], [8, 10, 12], [9, 11, 13], [10, 12, 14], [11, 13, 15], [12, 14, 16], [13, 15, 17], [14, 16, 18], [15, 17, 19], [16, 18, 20], [17, 19, 21], [18, 20, 22], [19, 21, 23], [20, 22, 24], [21, 23, 25], [22, 24, 26], [23, 25, 27], [24, 26, 28], [25, 27, 29], [26, 28, 30], [27, 29, 31], [28, 30, 32], [29, 31, 33], [30, 32, 34], [31, 33, 34], [32, 33, 34]]
private abbrev tailStates := states path.reverse tailTree
private theorem tailChecked : ∀i : Fin 35,rowOK tailStates tailRows i=true := by decide +kernel

/-- Neither initial choice of fixed endpoint ever exposes the hole or
closes the punctured path, regardless of the number of ordinary rotations. -/
theorem both_fixed_stuck {Q : List V} :
    (Rooted E path Q → Stuck Q) ∧ (Rooted E path.reverse Q → Stuck Q) :=
  ⟨fun t=>(invariant headStates headRows (by decide) (by decide +kernel) headChecked t).choose_spec.2,
   fun t=>(invariant tailStates tailRows (by decide) (by decide +kernel) tailChecked t).choose_spec.2⟩

private def parentOK {n : Nat} (s : Array (List V)) (code : List (Nat × Nat)) (j : Fin n) : Bool :=
  j.val == 0 || let p := code[j.val-1]!.1
                p<j.val && (rightMoves E s[p]!).contains (s[j.val]!)

private theorem tree_reachable {n : Nat} {P : List V} {s : Array (List V)} {code : List (Nat × Nat)}
    (start : s[0]! = P) (checked : ∀j : Fin n,parentOK s code j=true) (j) (hj : j<n) :
    Rooted E P s[j]! := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases zero : j=0
    · subst j; rw [start]
    let p := code[j-1]!.1
    have step : p<j ∧ s[j]!∈rightMoves E s[p]! := by simpa [parentOK,p,zero] using checked ⟨j,hj⟩
    exact (ih p step.1 (step.1.trans hj)).tail step.2

private def orders (s : Array (List V)) (n : Nat) := (List.ofFn (fun j : Fin n=>s[j.val]!)).toFinset

private theorem covers {n : Nat} {P : List V} {s : Array (List V)}
    {code : List (Nat × Nat)} {rows : Array (List Nat)}
    (pos : 0<n) (start : s[0]! = P) (next : ∀j : Fin n,rowOK s rows j=true)
    (parents : ∀j : Fin n,parentOK s code j=true) (Q : List V) :
    Q∈orders s n ↔ Rooted E P Q := by
  simp only [orders,List.mem_toFinset,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact tree_reachable start parents j j.isLt
  · intro run
    obtain ⟨j,eqv,_⟩ := invariant s rows pos start next run
    exact ⟨j,eqv⟩

/-- The certificates give exactly 32 and 35 different physical
orders, respectively, over arbitrary-length one-ended preparations. -/
theorem fixed_component_sizes :
    ∃ A B : Finset (List V), A.card=32 ∧ B.card=35 ∧
      (∀Q,Q∈A ↔ Rooted E path Q) ∧ (∀Q,Q∈B ↔ Rooted E path.reverse Q) := by
  refine ⟨orders headStates 32,orders tailStates 35,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · exact covers (by decide) (by decide +kernel) headChecked
      (code:=headTree) (by decide +kernel)
  · exact covers (by decide) (by decide +kernel) tailChecked
      (code:=tailTree) (by decide +kernel)


open private CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound from ElevenAtlasReplay
private def s1 := (labels.reverse.take 105 ++ (labels.reverse.drop 105).reverse).reverse
private theorem turn1 : (s1.reverse.map vtx)∈rightMoves E (labels.reverse.map vtx) :=
  CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=104) (by decide +kernel)
private def s2 := (s1.reverse.take 3 ++ (s1.reverse.drop 3).reverse).reverse
private theorem turn2 : (s2.reverse.map vtx)∈rightMoves E (s1.reverse.map vtx) :=
  CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=2) (by decide +kernel)
private def s3 := (s2.take 2 ++ (s2.drop 2).reverse)
private theorem turn3 : (s3.map vtx)∈rightMoves E (s2.map vtx) :=
  CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=1) (by decide +kernel)
private def s4 := (s3.take 70 ++ (s3.drop 70).reverse)
private theorem turn4 : (s4.map vtx)∈rightMoves E (s3.map vtx) :=
  CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=69) (by decide +kernel)
private def s5 := (s4.take 42 ++ (s4.drop 42).reverse)
private theorem turn5 : (s5.map vtx)∈rightMoves E (s4.map vtx) :=
  CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=41) (by decide +kernel)

/-- Two left turns followed by three right turns expose a hole neighbour. -/
theorem one_switch_exposes : ∃A B : List V,Rooted E path.reverse A.reverse ∧ Rooted E A B ∧
    Rotations E 5 path B ∧ B.getLast?=some (vtx 41) ∧ E (vtx 41) h=true := by
  let A := s2.map vtx
  let B := s5.map vtx
  have a0 : Rooted E (labels.reverse.map vtx) (labels.reverse.map vtx) := .refl
  have a := a0.tail turn1 |>.tail turn2
  have b0 : Rooted E (s2.map vtx) (s2.map vtx) := .refl
  have b := b0.tail turn3 |>.tail turn4 |>.tail turn5
  have t1 : (s1.map vtx).reverse∈rightMoves E path.reverse := by simpa [path] using turn1
  have first : Rotations E 1 path (s1.map vtx) := by simpa using (Rotations.left Rotations.start t1)
  have t2 : (s2.map vtx).reverse∈rightMoves E (s1.map vtx).reverse := by simpa using turn2
  have second : Rotations E 2 path (s2.map vtx) := by simpa using (Rotations.left first t2)
  exact ⟨A,B,by simpa [path,A] using a,b,((second.right turn3).right turn4).right turn5,
    by decide +kernel,by decide +kernel⟩

end CubicTrap.HaarPentagon.FixedSwitch110
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.both_fixed_stuck
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.one_switch_exposes
