import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels20 : List Nat := [0, 60, 64, 63, 18, 17, 97, 98, 53, 54, 50, 55, 59, 58, 13, 12, 11, 86, 85, 25, 26, 101, 100, 40, 44, 43, 88, 87, 7, 6, 5, 65, 69, 68, 23, 24, 94, 90, 30, 31, 32, 57, 56, 36, 35, 39, 109, 108, 8, 9, 79, 75, 76, 1, 2, 3, 4, 74, 73, 72, 47, 46, 66, 67, 42, 41, 61, 62, 37, 38, 83, 82, 81, 80, 84, 14, 10, 70, 71, 51, 52, 77, 78, 33, 34, 104, 103, 102, 22, 21, 96, 95, 99, 29, 28, 27, 107, 106, 105, 45, 49, 48, 93, 92, 91, 16, 15, 19, 89]
def entry20 : Nat × Nat := (34172543581868048291038322419109267834213036731634376582542098953306966438933582229290755919176450284736480701375166588472694103989426443397740692723281451089034705848444785610953575550686062740733600295320459992749657481024659073,3655115539)
private theorem labels_ok20 : unpack 109 entry20.1=labels20 := by decide +kernel

theorem actual20 : Genuine 4 0 4 entry20 := by
  unfold Genuine front tail vertices
  simp only [labels_ok20]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks20 : Finset (Block 11) := ([2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank20 : strictRank 4 entry20=22 := by
  have B : occupied 4 entry20=blocks20 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels21 : List Nat := [0, 60, 61, 62, 37, 38, 39, 109, 105, 106, 31, 32, 33, 78, 79, 9, 5, 6, 81, 82, 83, 84, 80, 20, 24, 23, 68, 67, 42, 41, 40, 100, 101, 26, 25, 29, 99, 95, 35, 36, 56, 57, 58, 13, 12, 92, 91, 16, 17, 18, 63, 64, 49, 45, 46, 66, 65, 69, 54, 53, 98, 97, 96, 21, 22, 102, 103, 104, 34, 30, 90, 94, 93, 48, 47, 72, 71, 70, 10, 11, 86, 85, 89, 19, 15, 75, 76, 1, 2, 3, 4, 74, 73, 28, 27, 107, 108, 8, 7, 87, 88, 43, 44, 59, 55, 50, 51, 52, 77]
def entry21 : Nat × Nat := (29722709040394561522202462886250217270332920023760475418924763820860303433410183611768638284527786447914424843911497702889871697120852464766632951028726186543948469711040765855857724063648967293297305966502726390362081370926194305,12635406)
private theorem labels_ok21 : unpack 109 entry21.1=labels21 := by decide +kernel

theorem actual21 : Genuine 4 4 2 entry21 := by
  unfold Genuine front tail vertices
  simp only [labels_ok21]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks21 : Finset (Block 11) := ([1, 5, 8, 10, 11, 14, 15, 17, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank21 : strictRank 4 entry21=3 := by
  have B : occupied 4 entry21=blocks21 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels22 : List Nat := [0, 60, 61, 62, 37, 38, 39, 109, 105, 45, 49, 64, 63, 18, 19, 15, 75, 76, 1, 2, 3, 4, 74, 70, 10, 11, 86, 87, 7, 8, 108, 107, 106, 31, 30, 34, 104, 103, 102, 22, 21, 20, 80, 84, 83, 82, 81, 6, 5, 9, 79, 78, 33, 32, 57, 58, 13, 12, 92, 93, 48, 47, 46, 66, 65, 69, 54, 50, 51, 71, 72, 73, 28, 27, 26, 101, 100, 40, 41, 42, 67, 68, 23, 24, 94, 90, 91, 16, 17, 97, 96, 95, 35, 36, 56, 55, 59, 44, 43, 88, 89, 85, 25, 29, 99, 98, 53, 52, 77]
def entry22 : Nat × Nat := (29722764046205900929614625501833831910148032775754332046006435714259027826154948864890793112018798752452887380710140352334502659464352919831463492007916025702250880753352253863314905388259167094607790204236731198157330989037100673,2579923419)
private theorem labels_ok22 : unpack 109 entry22.1=labels22 := by decide +kernel

theorem actual22 : Genuine 4 4 2 entry22 := by
  unfold Genuine front tail vertices
  simp only [labels_ok22]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks22 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank22 : strictRank 4 entry22=27 := by
  have B : occupied 4 entry22=blocks22 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels23 : List Nat := [0, 60, 61, 62, 37, 38, 39, 109, 105, 106, 31, 30, 90, 94, 93, 48, 47, 72, 71, 70, 10, 11, 86, 85, 89, 19, 15, 75, 76, 1, 2, 3, 4, 74, 73, 28, 27, 107, 108, 8, 7, 87, 88, 43, 44, 59, 55, 50, 51, 52, 77, 78, 79, 9, 5, 6, 81, 82, 83, 84, 80, 20, 24, 23, 68, 67, 42, 41, 40, 100, 101, 26, 25, 29, 99, 95, 35, 36, 56, 57, 32, 33, 34, 104, 103, 102, 22, 21, 96, 97, 98, 53, 54, 69, 65, 66, 46, 45, 49, 64, 63, 18, 17, 16, 91, 92, 12, 13, 58]
def entry23 : Nat × Nat := (22404705895774160773382264420684789744887773381289772421997182164312062581541843845885460262533127760612569789000967780295617030150214344876501071092896429892008639723134579272546062128891041949633904476291856428162252889773809281,2308311888)
private theorem labels_ok23 : unpack 109 entry23.1=labels23 := by decide +kernel

theorem actual23 : Genuine 4 4 3 entry23 := by
  unfold Genuine front tail vertices
  simp only [labels_ok23]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks23 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank23 : strictRank 4 entry23=30 := by
  have B : occupied 4 entry23=blocks23 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels24 : List Nat := [0, 60, 61, 62, 37, 38, 39, 109, 105, 106, 31, 30, 34, 104, 103, 102, 22, 21, 20, 80, 84, 83, 82, 81, 6, 7, 8, 108, 107, 27, 28, 29, 99, 98, 53, 54, 50, 55, 59, 44, 43, 88, 87, 86, 11, 10, 70, 71, 51, 52, 77, 78, 33, 32, 57, 56, 36, 35, 95, 96, 97, 17, 18, 63, 64, 49, 45, 46, 66, 67, 42, 41, 40, 100, 101, 26, 25, 85, 89, 19, 15, 16, 91, 90, 94, 24, 23, 68, 69, 65, 5, 9, 79, 75, 76, 1, 2, 3, 4, 74, 73, 72, 47, 48, 93, 92, 12, 13, 58]
def entry24 : Nat × Nat := (22404705898953798349984443183971756571919548171547527247673383601642806231134933272594347951521759876326576975026931942709806907816880090220820424961527634966259194178822719285649869001038230137155525308404580636110900375061503617,2596031527)
private theorem labels_ok24 : unpack 109 entry24.1=labels24 := by decide +kernel

theorem actual24 : Genuine 4 4 3 entry24 := by
  unfold Genuine front tail vertices
  simp only [labels_ok24]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks24 : Finset (Block 11) := ([2, 9, 11, 14, 18].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank24 : strictRank 4 entry24=1 := by
  have B : occupied 4 entry24=blocks24 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
