import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels10 : List Nat := [0, 60, 64, 44, 43, 42, 87, 86, 85, 25, 26, 96, 95, 99, 24, 23, 22, 67, 68, 69, 49, 45, 105, 109, 108, 28, 27, 72, 73, 48, 47, 46, 61, 62, 17, 16, 15, 75, 76, 77, 32, 31, 101, 102, 103, 104, 100, 40, 41, 56, 55, 59, 39, 35, 36, 106, 107, 7, 6, 5, 65, 66, 51, 50, 54, 74, 70, 71, 1, 2, 3, 4, 79, 78, 53, 52, 97, 98, 18, 19, 94, 90, 30, 34, 33, 58, 57, 12, 13, 93, 92, 91, 21, 20, 80, 81, 11, 10, 14, 89, 88, 8, 9, 84, 83, 82, 37, 38, 63]
def entry10 : Nat × Nat := (24374475954327021992631846924085514946065051755755014671590024293165467434224444786003699853882380776529826759272656993935307955063957569065127655295742933229299621606414387712548170251709177874375810933566072858221070303886335617,556278104323)
private theorem labels_ok10 : unpack 109 entry10.1=labels10 := by decide +kernel

theorem actual10 : Genuine 3 4 3 entry10 := by
  unfold Genuine front tail vertices
  simp only [labels_ok10]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks10 : Finset (Block 11) := ([1, 2, 3, 4, 6, 7, 10, 11, 12, 15, 16, 17, 18, 19].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank10 : strictRank 3 entry10=12 := by
  have B : occupied 3 entry10=blocks10 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels11 : List Nat := [0, 60, 64, 63, 38, 37, 82, 83, 84, 9, 8, 88, 89, 14, 10, 70, 74, 73, 48, 47, 92, 93, 13, 12, 11, 81, 80, 20, 21, 91, 90, 94, 19, 18, 98, 97, 52, 51, 66, 65, 5, 6, 7, 107, 108, 28, 27, 72, 71, 1, 2, 3, 4, 79, 78, 53, 54, 50, 55, 59, 39, 35, 36, 106, 105, 109, 34, 30, 31, 101, 102, 103, 104, 100, 40, 44, 43, 68, 67, 22, 23, 24, 99, 95, 96, 26, 25, 85, 86, 87, 42, 41, 56, 57, 58, 33, 32, 77, 76, 75, 15, 16, 17, 62, 61, 46, 45, 49, 69]
def entry11 : Nat × Nat := (26681424041208558554433638532931436846254390744562891798772860033678760458161904878050116060807201272142992648407850810787961209453801351129484548510090996581975458086938480034381396495722643445979272148477526766329183503786204801,3604580904)
private theorem labels_ok11 : unpack 109 entry11.1=labels11 := by decide +kernel

theorem actual11 : Genuine 3 4 4 entry11 := by
  unfold Genuine front tail vertices
  simp only [labels_ok11]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks11 : Finset (Block 11) := ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank11 : strictRank 3 entry11=16 := by
  have B : occupied 3 entry11=blocks11 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels12 : List Nat := [0, 60, 64, 49, 45, 46, 66, 67, 42, 43, 44, 59, 55, 50, 54, 53, 98, 99, 95, 35, 39, 109, 105, 106, 31, 32, 33, 78, 79, 9, 8, 108, 107, 27, 26, 101, 100, 40, 41, 61, 62, 63, 18, 19, 89, 88, 87, 7, 6, 5, 65, 69, 68, 23, 24, 94, 93, 48, 47, 72, 73, 28, 29, 25, 85, 86, 11, 10, 14, 84, 80, 81, 82, 83, 38, 37, 36, 56, 57, 58, 13, 12, 92, 91, 90, 30, 34, 104, 103, 102, 22, 21, 96, 97, 17, 16, 15, 75, 76, 1, 2, 3, 4, 74, 70, 71, 51, 52, 77]
def entry12 : Nat × Nat := (29722712857211421613807692507100325308565591218633565059554479110988461191969481598594530869083382048038933087069880443166939611809840026421646460961354642622711563577099954368829713180557073010071554654440880855965491535537004161,2863515676)
private theorem labels_ok12 : unpack 109 entry12.1=labels12 := by decide +kernel

theorem actual12 : Genuine 4 0 2 entry12 := by
  unfold Genuine front tail vertices
  simp only [labels_ok12]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks12 : Finset (Block 11) := ([10, 14, 15].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank12 : strictRank 4 entry12=0 := by
  have B : occupied 4 entry12=blocks12 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels13 : List Nat := [0, 60, 61, 62, 37, 36, 56, 57, 58, 13, 12, 92, 93, 94, 24, 23, 68, 69, 65, 5, 6, 7, 87, 88, 43, 44, 59, 55, 50, 54, 53, 98, 97, 96, 21, 22, 102, 103, 104, 34, 30, 90, 91, 16, 17, 18, 63, 64, 49, 48, 47, 72, 73, 28, 27, 107, 106, 31, 32, 33, 78, 79, 9, 8, 108, 109, 105, 45, 46, 66, 67, 42, 41, 40, 100, 101, 26, 25, 29, 99, 95, 35, 39, 38, 83, 82, 81, 80, 84, 14, 10, 11, 86, 85, 89, 19, 15, 75, 76, 1, 2, 3, 4, 74, 70, 71, 51, 52, 77]
def entry13 : Nat × Nat := (29722712857211421613807692507645595939844162914836913390540993466887314059114444243200571089218254637271426609702939924504159195640547805301948016169049601848450195593258591389208451857101468560534749677980632878544939461586689665,590770293053)
private theorem labels_ok13 : unpack 109 entry13.1=labels13 := by decide +kernel

theorem actual13 : Genuine 4 0 2 entry13 := by
  unfold Genuine front tail vertices
  simp only [labels_ok13]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks13 : Finset (Block 11) := ([10, 14, 15].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank13 : strictRank 4 entry13=0 := by
  have B : occupied 4 entry13=blocks13 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels14 : List Nat := [0, 60, 64, 63, 18, 19, 15, 75, 76, 1, 2, 3, 4, 74, 70, 71, 51, 50, 55, 56, 57, 32, 33, 78, 79, 9, 8, 108, 107, 106, 31, 30, 34, 104, 103, 102, 22, 21, 96, 95, 35, 36, 37, 62, 61, 41, 42, 43, 88, 89, 85, 25, 29, 99, 98, 97, 17, 16, 91, 90, 94, 24, 23, 68, 67, 66, 46, 47, 72, 73, 28, 27, 26, 101, 100, 40, 44, 59, 58, 13, 12, 92, 93, 48, 49, 45, 105, 109, 39, 38, 83, 82, 81, 80, 84, 14, 10, 11, 86, 87, 7, 6, 5, 65, 69, 54, 53, 52, 77]
def entry14 : Nat × Nat := (29722756051817733526409261707893430096266413927836583383705690128900333967212714661298022557943553236665191192264782302261681789720525691171408449985710010776094620268828586398965356761081288457082879954375175179934368944847085185,2577170697)
private theorem labels_ok14 : unpack 109 entry14.1=labels14 := by decide +kernel

theorem actual14 : Genuine 4 0 2 entry14 := by
  unfold Genuine front tail vertices
  simp only [labels_ok14]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks14 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank14 : strictRank 4 entry14=30 := by
  have B : occupied 4 entry14=blocks14 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
