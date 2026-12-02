import PrimeRankFive

namespace CubicTrap.HaarPentagon.RankFiveWitness
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange SharpRepair Alternating PentEscape
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
private abbrev r : ZMod 31 := 2
private def vtx (k : ℕ) : Vertex 31 :=
  ((decide (155≤k), ((k/5 : ℕ) : ZMod 31)), (k : Fin 5))

def labels : List ℕ := [
  0, 160, 161, 151, 150, 154, 153, 152, 172, 173, 174, 94, 93, 92, 91, 90, 250, 254,
  19, 18, 17, 16, 181, 182, 183, 184, 180, 20, 21, 22, 23, 24, 259, 258, 257, 256,
  255, 95, 96, 97, 98, 99, 179, 175, 176, 177, 178, 138, 137, 136, 135, 139, 219, 218,
  217, 42, 43, 44, 40, 41, 206, 207, 208, 209, 205, 45, 46, 211, 212, 213, 214, 210,
  50, 54, 53, 248, 249, 14, 13, 12, 11, 10, 170, 171, 6, 7, 8, 203, 204, 200,
  201, 202, 27, 28, 223, 224, 220, 60, 64, 63, 62, 61, 226, 225, 65, 69, 304, 300,
  301, 302, 303, 108, 107, 106, 105, 109, 189, 185, 186, 187, 188, 148, 149, 229, 228, 227,
  52, 51, 216, 215, 55, 59, 58, 253, 252, 251, 86, 87, 88, 283, 282, 281, 280, 284,
  49, 48, 47, 222, 221, 56, 57, 232, 233, 234, 230, 231, 66, 67, 68, 263, 262, 261,
  260, 264, 29, 25, 26, 191, 192, 193, 194, 190, 30, 31, 32, 33, 34, 269, 265, 266,
  267, 268, 73, 74, 70, 71, 72, 247, 246, 245, 85, 89, 169, 168, 167, 147, 146, 145,
  305, 309, 308, 307, 306, 141, 140, 144, 143, 142, 162, 163, 164, 84, 83, 82, 81, 80,
  240, 241, 242, 243, 244, 9, 5, 165, 166, 1, 2, 3, 4, 239, 238, 237, 236, 235,
  75, 76, 77, 78, 79, 159, 155, 156, 157, 158, 118, 117, 116, 115, 119, 199, 198, 197,
  196, 195, 35, 36, 37, 38, 39, 274, 273, 272, 271, 270, 110, 114, 113, 112, 111, 276,
  275, 279, 278, 277, 102, 101, 100, 104, 103, 298, 299, 295, 296, 297, 122, 123, 124, 120,
  121, 286, 287, 288, 289, 285, 125, 129, 128, 127, 126, 291, 292, 293, 294, 290, 130, 131,
  132, 133, 134]
def path := labels.map vtx
/-- Replay a nonbacktracking walk. At each vertex, order the neighbours by
clockwise rim edge, counterclockwise rim edge, then matching edge. Delete the
previous vertex and use the low bit to choose the next of the two neighbours. -/
private def replay : ℕ → Vertex 31 → Vertex 31 → ℕ → List (Vertex 31)
  | 0, _, _, _ => []
  | n+1, prev, cur, word =>
    let neighbours := [(cur.1, cur.2+1), (cur.1, cur.2-1), mate r cur]
    let next := ((neighbours.erase prev)[word % 2]?).getD cur
    next :: replay n cur next (word / 2)

def turnWord : ℕ :=
  0x4230842318c6118c2118a8464636f6108424642ec65bf68461f194251ac2842c6108c213c646

/-- Starting labels 0 and 160 followed by 307 binary turns give the printed witness. -/
theorem packed_witness : vtx 0 :: vtx 160 :: replay 307 (vtx 0) (vtx 160) turnWord = path := by
  decide +kernel

def tail := path.drop 229
def front := path.take 226
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,0)
def hole := vtx 15

theorem multiplier_order : orderOf (2 : ZMod 31)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- An adverse order spanning every vertex except label 15. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 31,v∈path ↔ v≠hole) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=80 ∧
    mate r (innerRim.f 0)=hole ∧ mate r (innerRim.f 2)=outerRim.f 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  all_goals decide +kernel

/-- Labels at which matching edges of colours 0 through 4 are traversed in the tail. -/
private def colourWitness : Fin 5 → ℕ := ![235,111,277,158,79]

theorem full_palette : ∀c : Fin 5, ∃x : Vertex 31, x.2=c ∧ Uses path x (mate r x) := by
  intro c
  refine ⟨vtx (colourWitness c), ?_⟩
  fin_cases c <;> unfold Uses <;> decide +kernel

/-- The block order of the strict tail. Each block contributes all five vertices. -/
def blockLabel : Fin 16 → ℕ :=
  ![47,15,31,23,39,7,54,22,55,20,59,24,57,25,58,26]

theorem strict_tail_trace :
    tail.map Prod.fst = (List.finRange 16).flatMap
      (fun i => List.replicate 5 (vtx (5*blockLabel i)).1) := by
  decide +kernel

/-- Away from consecutive positions, the induced quotient has exactly the
five chords recorded here in the public block numbering. -/
theorem strict_tail_chords (i j : Fin 16) (before : i.val+1 < j.val) :
    (∃ c : Fin 5, cross r (vtx (5*blockLabel i)).1 c = (vtx (5*blockLabel j)).1) ↔
    (blockLabel i, blockLabel j) ∈
      ([(15,54),(23,55),(23,58),(22,57),(59,26)] : List (ℕ × ℕ)) := by
  revert before j i
  decide +kernel

private abbrev qgraph := (frame r).quotientGraph
private def occupiedBlocks : Finset (Block 31) := ([7, 15, 20, 22, 23, 24, 25, 26, 31, 39, 47, 54, 55, 57, 58, 59] : List ℕ).map (fun j => (vtx (5*j)).1) |>.toFinset
private theorem occupied : tailOccupancy (frame r) tail=↑occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 31) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The strict tail occupies 16 blocks and 20 induced quotient edges. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=16 ∧ Nat.card (qgraph.induce O).edgeSet=20 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑occupiedBlocks : Set (Block 31))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ occupiedBlocks}=16
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel

/-- Both ends start away from the missing vertex, and all five matching colours
    are already present inside the strict tail. -/
theorem nontrivial_input :
    path.head? = some (vtx 0) ∧ path.getLast? = some (vtx 134) ∧
    adj r (vtx 0) hole = false ∧ adj r (vtx 134) hole = false ∧
    ∀ c : Fin 5, ∃ x : Vertex 31, x.2 = c ∧ Uses tail x (mate r x) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro c
  refine ⟨vtx (colourWitness c), ?_⟩
  fin_cases c <;> unfold Uses <;> decide +kernel

theorem strict_tail_rank_five :
    let O := tailOccupancy (frame r) tail
    Nat.card (qgraph.induce O).edgeSet + 1 - Nat.card O = 5 := by
  dsimp only
  rw [exact_counts.1, exact_counts.2]

/-- Explicit instantiation of the uniform repair theorem at the boundary. -/
theorem uniform_repair : HoleSubdivision.HoleGraph.ExchangeRepair (graph r) hole 2 path := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨nd, law, cover, hd, last, form, len, center, outer⟩ := adverse_path
  have nonempty : tail ≠ [] := by intro h; rw [h] at len; contradiction
  have bound := Nat.le_of_eq strict_tail_rank_five
  have result := prime_rank_five_away r multiplier_order (by decide) innerRim outerRim
    (i := (2 : Fin 5)) center (Or.inl rfl) outer front tail hd last nonempty
  dsimp only at result
  rw [← form] at result
  exact result nd law cover bound

end CubicTrap.HaarPentagon.RankFiveWitness
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.packed_witness
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.adverse_path
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.strict_tail_trace
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.strict_tail_chords
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.full_palette
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.nontrivial_input
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.strict_tail_rank_five
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.uniform_repair
