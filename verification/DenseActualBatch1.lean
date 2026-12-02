import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels5 : List Nat := [0, 60, 64, 44, 43, 68, 67, 22, 21, 91, 90, 30, 31, 32, 77, 76, 75, 15, 19, 94, 93, 92, 47, 48, 73, 74, 70, 10, 11, 81, 80, 20, 24, 23, 103, 102, 101, 100, 104, 29, 25, 26, 96, 97, 52, 51, 66, 65, 5, 6, 7, 107, 108, 28, 27, 72, 71, 1, 2, 3, 4, 79, 78, 53, 54, 50, 55, 59, 58, 33, 34, 109, 105, 106, 36, 37, 82, 83, 84, 9, 8, 88, 87, 42, 41, 56, 57, 12, 13, 14, 89, 85, 86, 16, 17, 18, 98, 99, 95, 35, 39, 38, 63, 62, 61, 46, 45, 49, 69]
def entry5 : Nat × Nat := (26681424041212537866646067497546625663804015244302795766642532072846882251001409327107728886091154481596088547647284390752788779502634431373240120264733154899563693242764274727077815873286136129964899750265035582013612970508050049,439661574)
private theorem labels_ok5 : unpack 109 entry5.1=labels5 := by decide +kernel

theorem actual5 : Genuine 3 0 4 entry5 := by
  unfold Genuine front tail vertices
  simp only [labels_ok5]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks5 : Finset (Block 11) := ([1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank5 : strictRank 3 entry5=16 := by
  have B : occupied 3 entry5=blocks5 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels6 : List Nat := [0, 60, 61, 62, 17, 16, 86, 85, 89, 14, 10, 11, 81, 80, 20, 24, 23, 103, 102, 101, 100, 104, 29, 25, 26, 96, 97, 52, 53, 54, 74, 70, 71, 1, 2, 3, 4, 79, 78, 77, 32, 31, 30, 90, 94, 93, 13, 12, 57, 56, 41, 42, 87, 88, 8, 7, 6, 76, 75, 15, 19, 18, 98, 99, 95, 35, 39, 38, 63, 64, 44, 43, 68, 67, 22, 21, 91, 92, 47, 46, 45, 105, 109, 34, 33, 58, 59, 55, 50, 51, 66, 65, 5, 9, 84, 83, 82, 37, 36, 106, 107, 108, 28, 27, 72, 73, 48, 49, 69]
def entry6 : Nat × Nat := (26681498339218719961151333328085229169587957899955139670724316823629907046638074987177915540787060717115272095588860871666127279530461163478209681410455978689560277428589740605685428174215843237454518983743087792624507099798281857,219458074168412)
private theorem labels_ok6 : unpack 109 entry6.1=labels6 := by decide +kernel

theorem actual6 : Genuine 3 0 4 entry6 := by
  unfold Genuine front tail vertices
  simp only [labels_ok6]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks6 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank6 : strictRank 3 entry6=27 := by
  have B : occupied 3 entry6=blocks6 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels7 : List Nat := [0, 60, 64, 44, 40, 100, 104, 103, 102, 101, 31, 30, 34, 109, 108, 28, 27, 72, 73, 48, 49, 45, 105, 106, 107, 7, 6, 5, 65, 69, 68, 43, 42, 41, 56, 55, 59, 39, 38, 63, 62, 61, 46, 47, 92, 93, 13, 12, 57, 58, 33, 32, 77, 76, 75, 15, 19, 94, 90, 91, 21, 20, 80, 81, 11, 10, 14, 89, 85, 25, 26, 96, 95, 35, 36, 37, 82, 83, 84, 9, 8, 88, 87, 86, 16, 17, 18, 98, 99, 24, 23, 22, 67, 66, 51, 50, 54, 74, 70, 71, 1, 2, 3, 4, 79, 78, 53, 52, 97]
def entry7 : Nat × Nat := (37303415150512214577534994572268274355235569228324722029806801330994996191265354777174851054003732495737606579533488150166620850248768193965366104143700365336804541564218270162586060528407919674823307706992701876427026259032170113,2476117336)
private theorem labels_ok7 : unpack 109 entry7.1=labels7 := by decide +kernel

theorem actual7 : Genuine 3 4 2 entry7 := by
  unfold Genuine front tail vertices
  simp only [labels_ok7]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks7 : Finset (Block 11) := ([10, 15, 19].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank7 : strictRank 3 entry7=0 := by
  have B : occupied 3 entry7=blocks7 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels8 : List Nat := [0, 60, 64, 44, 43, 68, 69, 49, 45, 105, 109, 108, 28, 27, 72, 73, 48, 47, 46, 61, 62, 17, 18, 98, 97, 52, 51, 50, 55, 56, 57, 12, 13, 93, 92, 91, 21, 20, 80, 81, 11, 10, 14, 89, 88, 87, 42, 41, 40, 100, 104, 103, 102, 101, 31, 32, 77, 78, 53, 54, 74, 70, 71, 1, 2, 3, 4, 79, 75, 76, 6, 5, 65, 66, 67, 22, 23, 24, 99, 95, 96, 26, 25, 85, 86, 16, 15, 19, 94, 90, 30, 34, 33, 58, 59, 39, 35, 36, 106, 107, 7, 8, 9, 84, 83, 82, 37, 38, 63]
def entry8 : Nat × Nat := (24374475954327021567330148083526931440538393109616452165954416732162682705966336852712135683066141101804460360988726096360036209497653938256533454754648603758028532649015204644656538333747793941789220711893493207188481945711435393,2947726595)
private theorem labels_ok8 : unpack 109 entry8.1=labels8 := by decide +kernel

theorem actual8 : Genuine 3 4 3 entry8 := by
  unfold Genuine front tail vertices
  simp only [labels_ok8]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks8 : Finset (Block 11) := ([1, 3, 4, 5, 6, 7, 11, 12, 13, 15, 16, 17, 18, 19, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank8 : strictRank 3 entry8=12 := by
  have B : occupied 3 entry8=blocks8 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels9 : List Nat := [0, 60, 64, 44, 43, 68, 69, 49, 45, 46, 61, 62, 17, 16, 86, 85, 25, 26, 96, 95, 99, 24, 23, 22, 67, 66, 65, 5, 6, 76, 77, 78, 53, 54, 74, 70, 71, 1, 2, 3, 4, 79, 75, 15, 19, 18, 98, 97, 52, 51, 50, 55, 56, 57, 12, 13, 93, 94, 90, 30, 34, 109, 105, 106, 36, 35, 39, 59, 58, 33, 32, 31, 101, 102, 103, 104, 100, 40, 41, 42, 87, 88, 89, 14, 10, 11, 81, 80, 20, 21, 91, 92, 47, 48, 73, 72, 27, 28, 108, 107, 7, 8, 9, 84, 83, 82, 37, 38, 63]
def entry9 : Nat × Nat := (24374475954327021567330769972438544786947724889407663803208541904513126950362691616368974829388364860455424339805038338891135512845326976734681209648463269060261142354526427599939200348006553164735762626279089553894796484854963841,3351945987)
private theorem labels_ok9 : unpack 109 entry9.1=labels9 := by decide +kernel

theorem actual9 : Genuine 3 4 3 entry9 := by
  unfold Genuine front tail vertices
  simp only [labels_ok9]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks9 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank9 : strictRank 3 entry9=26 := by
  have B : occupied 3 entry9=blocks9 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
