import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels0 : List Nat := [0, 60, 61, 46, 47, 92, 91, 90, 30, 31, 32, 77, 78, 53, 54, 50, 55, 59, 39, 38, 37, 82, 83, 84, 9, 5, 65, 69, 68, 43, 44, 64, 63, 62, 17, 18, 98, 99, 24, 23, 103, 102, 101, 100, 104, 29, 25, 26, 96, 95, 35, 36, 106, 107, 108, 28, 27, 72, 71, 1, 2, 3, 4, 79, 75, 76, 6, 7, 8, 88, 87, 42, 41, 56, 57, 58, 33, 34, 109, 105, 45, 49, 48, 73, 74, 70, 10, 14, 89, 85, 86, 16, 15, 19, 94, 93, 13, 12, 11, 81, 80, 20, 21, 22, 67, 66, 51, 52, 97]
def entry0 : Nat × Nat := (37303366696280838355905553956506292517465779908875727775916832903225837071420546542169261232363512375211531185900624589479173051354835754321420055913007145988251201629710679586233607187785855957444332570456100422616391869778599553,573522272549)
private theorem labels_ok0 : unpack 109 entry0.1=labels0 := by decide +kernel

theorem actual0 : Genuine 3 0 2 entry0 := by
  unfold Genuine front tail vertices
  simp only [labels_ok0]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks0 : Finset (Block 11) := ([1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank0 : strictRank 3 entry0=18 := by
  have B : occupied 3 entry0=blocks0 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels1 : List Nat := [0, 60, 61, 62, 17, 18, 98, 99, 24, 20, 80, 81, 11, 10, 70, 74, 73, 48, 49, 69, 65, 5, 9, 84, 83, 82, 37, 36, 106, 107, 108, 28, 27, 72, 71, 1, 2, 3, 4, 79, 75, 76, 6, 7, 8, 88, 87, 42, 41, 56, 57, 12, 13, 14, 89, 85, 86, 16, 15, 19, 94, 93, 92, 47, 46, 45, 105, 109, 34, 33, 58, 59, 55, 50, 54, 53, 78, 77, 32, 31, 30, 90, 91, 21, 22, 23, 103, 102, 101, 100, 104, 29, 25, 26, 96, 95, 35, 39, 38, 63, 64, 44, 43, 68, 67, 66, 51, 52, 97]
def entry1 : Nat × Nat := (37303366696790190443820723207220203335281119635280311991236986694166604142142762224427423941639568435297997675353200674227261996669982573977723693810019371611390443812423373473878058244213284355648686824247237539813966946335956609,3082460423)
private theorem labels_ok1 : unpack 109 entry1.1=labels1 := by decide +kernel

theorem actual1 : Genuine 3 0 2 entry1 := by
  unfold Genuine front tail vertices
  simp only [labels_ok1]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks1 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank1 : strictRank 3 entry1=24 := by
  have B : occupied 3 entry1=blocks1 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels2 : List Nat := [0, 60, 61, 46, 45, 49, 69, 65, 5, 6, 7, 107, 108, 28, 27, 26, 96, 95, 35, 36, 106, 105, 109, 34, 33, 58, 57, 12, 11, 81, 80, 20, 24, 99, 98, 18, 19, 15, 75, 76, 77, 32, 31, 30, 90, 94, 93, 13, 14, 10, 70, 74, 54, 50, 51, 66, 67, 68, 43, 44, 64, 63, 62, 17, 16, 86, 87, 42, 41, 56, 55, 59, 39, 38, 37, 82, 83, 84, 9, 8, 88, 89, 85, 25, 29, 104, 100, 101, 102, 103, 23, 22, 21, 91, 92, 47, 48, 73, 72, 71, 1, 2, 3, 4, 79, 78, 53, 52, 97]
def entry2 : Nat × Nat := (37303415150512214577535634052490110924483775256073816351628837485456550181490641656944502131194124212075589413657065759309175280923777899397285586185710294022217037633638500379684792004193534773266803421144217180174004555468480129,3015098915)
private theorem labels_ok2 : unpack 109 entry2.1=labels2 := by decide +kernel

theorem actual2 : Genuine 3 0 2 entry2 := by
  unfold Genuine front tail vertices
  simp only [labels_ok2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks2 : Finset (Block 11) := ([10, 15, 19].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank2 : strictRank 3 entry2=0 := by
  have B : occupied 3 entry2=blocks2 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels3 : List Nat := [0, 60, 64, 44, 43, 68, 67, 66, 51, 52, 97, 98, 99, 24, 20, 80, 81, 11, 10, 70, 74, 73, 48, 47, 92, 93, 94, 19, 18, 17, 62, 61, 46, 45, 49, 69, 65, 5, 6, 7, 107, 108, 28, 27, 72, 71, 1, 2, 3, 4, 79, 78, 53, 54, 50, 55, 59, 58, 33, 34, 109, 105, 106, 36, 37, 82, 83, 84, 9, 8, 88, 87, 42, 41, 56, 57, 12, 13, 14, 89, 85, 86, 16, 15, 75, 76, 77, 32, 31, 30, 90, 91, 21, 22, 23, 103, 102, 101, 100, 104, 29, 25, 26, 96, 95, 35, 39, 38, 63]
def entry3 : Nat × Nat := (24374513745415669311797191623371396331736361180349622991877976784754588210657259538372582000417371873032621323311007395381630181711996796646147817421164901679027565914033130707751330904480922897649387257530032246870586877803519617,3)
private theorem labels_ok3 : unpack 109 entry3.1=labels3 := by decide +kernel

theorem actual3 : Genuine 3 0 3 entry3 := by
  unfold Genuine front tail vertices
  simp only [labels_ok3]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks3 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank3 : strictRank 3 entry3=21 := by
  have B : occupied 3 entry3=blocks3 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels4 : List Nat := [0, 60, 64, 44, 43, 68, 69, 49, 45, 105, 106, 36, 37, 82, 83, 84, 9, 8, 7, 107, 108, 109, 34, 33, 58, 59, 55, 50, 51, 52, 97, 96, 26, 25, 85, 86, 16, 15, 19, 94, 90, 30, 31, 32, 77, 78, 53, 54, 74, 70, 71, 1, 2, 3, 4, 79, 75, 76, 6, 5, 65, 66, 67, 22, 21, 91, 92, 93, 13, 12, 57, 56, 41, 42, 87, 88, 89, 14, 10, 11, 81, 80, 20, 24, 23, 103, 102, 101, 100, 104, 29, 28, 27, 72, 73, 48, 47, 46, 61, 62, 17, 18, 98, 99, 95, 35, 39, 38, 63]
def entry4 : Nat × Nat := (24374513745454963556229752470138847815975840644955567519459330087654963999589792412787701618285030260202169208952811271284871552788677010594548058540858085590857573912206982698489751946854161479792695585368137027432849392387776129,3)
private theorem labels_ok4 : unpack 109 entry4.1=labels4 := by decide +kernel

theorem actual4 : Genuine 3 0 3 entry4 := by
  unfold Genuine front tail vertices
  simp only [labels_ok4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks4 : Finset (Block 11) := ([1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank4 : strictRank 3 entry4=19 := by
  have B : occupied 3 entry4=blocks4 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
