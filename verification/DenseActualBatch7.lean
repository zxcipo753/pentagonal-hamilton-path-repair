import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels35 : List Nat := [0, 60, 64, 63, 43, 44, 89, 85, 86, 6, 7, 77, 78, 79, 34, 30, 90, 91, 11, 12, 82, 81, 1, 2, 3, 4, 104, 100, 40, 41, 42, 57, 58, 38, 39, 35, 95, 96, 16, 17, 87, 88, 13, 14, 59, 55, 56, 31, 32, 33, 108, 109, 105, 45, 46, 47, 62, 61, 36, 37, 107, 106, 26, 25, 29, 74, 70, 71, 72, 73, 53, 52, 67, 66, 65, 5, 9, 8, 83, 84, 80, 20, 21, 101, 102, 103, 28, 27, 97, 98, 99, 54, 50, 51, 76, 75, 15, 19, 18, 93, 92, 22, 23, 24, 69, 68, 48, 49, 94]
def entry35 : Nat × Nat := (36157315865717218613788548562667003596184035314346008201607665509802005673379317019729968397695209542040443592925003632233584138031260590078442452451441655475491867401106388669867391408120316922715386494636565826940208224903650945,4708)
private theorem labels_ok35 : unpack 109 entry35.1=labels35 := by decide +kernel

theorem actual35 : Genuine 5 0 4 entry35 := by
  unfold Genuine front tail vertices
  simp only [labels_ok35]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks35 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank35 : strictRank 5 entry35=30 := by
  have B : occupied 5 entry35=blocks35 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels36 : List Nat := [0, 60, 64, 63, 43, 42, 57, 56, 55, 50, 54, 53, 73, 72, 71, 70, 74, 29, 25, 26, 106, 107, 108, 33, 34, 79, 78, 77, 7, 8, 9, 109, 105, 45, 46, 47, 62, 61, 36, 37, 38, 58, 59, 14, 13, 88, 87, 17, 16, 96, 97, 27, 28, 103, 102, 32, 31, 30, 90, 91, 11, 12, 82, 83, 84, 39, 35, 95, 99, 98, 23, 24, 20, 80, 81, 1, 2, 3, 4, 104, 100, 101, 21, 22, 92, 93, 18, 19, 15, 75, 76, 51, 52, 67, 66, 41, 40, 44, 89, 85, 86, 6, 5, 65, 69, 68, 48, 49, 94]
def entry36 : Nat × Nat := (36157315866167940017538871781788822092408937742398392131665099889278198186101398710203115872920010362644324703842364752107743484875053877596174364108104975697070797536654767950913193447627086412703938607976213097325149510094052993,840841138491)
private theorem labels_ok36 : unpack 109 entry36.1=labels36 := by decide +kernel

theorem actual36 : Genuine 5 0 4 entry36 := by
  unfold Genuine front tail vertices
  simp only [labels_ok36]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks36 : Finset (Block 11) := ([1, 3, 4, 8, 9, 10, 13, 15, 17, 18, 20].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank36 : strictRank 5 entry36=6 := by
  have B : occupied 5 entry36=blocks36 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels37 : List Nat := [0, 60, 64, 63, 43, 44, 89, 88, 13, 14, 59, 55, 50, 51, 76, 75, 15, 19, 18, 93, 94, 49, 45, 46, 71, 72, 73, 74, 70, 10, 11, 12, 82, 83, 8, 9, 109, 105, 106, 26, 25, 85, 86, 87, 17, 16, 96, 95, 99, 54, 53, 52, 67, 66, 65, 5, 6, 7, 77, 78, 79, 34, 30, 90, 91, 92, 22, 23, 98, 97, 27, 28, 103, 102, 101, 21, 20, 24, 69, 68, 48, 47, 62, 61, 36, 35, 39, 84, 80, 81, 1, 2, 3, 4, 104, 100, 40, 41, 42, 57, 58, 38, 37, 107, 108, 33, 32, 31, 56]
def entry37 : Nat × Nat := (21700393947691742054022376839245138577572276262768534068016894487417384340250880255260789492982817235950520501822675085196658297463972699361264974096311667872932318153886318694591441831837630407826713390690738479345352698842078849,2702234124)
private theorem labels_ok37 : unpack 109 entry37.1=labels37 := by decide +kernel

theorem actual37 : Genuine 5 4 1 entry37 := by
  unfold Genuine front tail vertices
  simp only [labels_ok37]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks37 : Finset (Block 11) := ([6, 7, 8, 11, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank37 : strictRank 5 entry37=2 := by
  have B : occupied 5 entry37=blocks37 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels38 : List Nat := [0, 60, 64, 19, 18, 17, 87, 86, 85, 25, 26, 106, 105, 109, 9, 8, 83, 82, 81, 1, 2, 3, 4, 104, 100, 101, 21, 22, 92, 93, 94, 49, 45, 46, 71, 72, 73, 74, 70, 10, 14, 59, 58, 38, 37, 107, 108, 33, 34, 79, 78, 77, 7, 6, 5, 65, 69, 68, 48, 47, 62, 61, 36, 35, 39, 84, 80, 20, 24, 23, 98, 97, 27, 28, 103, 102, 32, 31, 30, 90, 91, 11, 12, 13, 88, 89, 44, 40, 41, 66, 67, 52, 53, 54, 99, 95, 96, 16, 15, 75, 76, 51, 50, 55, 56, 57, 42, 43, 63]
def entry38 : Nat × Nat := (24389393035379734966424511333058431788997778302935051231633149255096574355343358946586002008205921892391334852377798643204575446178749097670447073824723417650660932711934163263672665726903156161519007983587362002365386269553352321,12227587)
private theorem labels_ok38 : unpack 109 entry38.1=labels38 := by decide +kernel

theorem actual38 : Genuine 5 4 3 entry38 := by
  unfold Genuine front tail vertices
  simp only [labels_ok38]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks38 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank38 : strictRank 5 entry38=30 := by
  have B : occupied 5 entry38=blocks38 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels39 : List Nat := [0, 60, 64, 19, 18, 93, 94, 49, 45, 46, 71, 72, 73, 74, 70, 10, 11, 12, 82, 83, 8, 7, 77, 78, 79, 34, 30, 90, 91, 92, 22, 23, 98, 99, 54, 53, 52, 67, 68, 48, 47, 62, 61, 36, 35, 95, 96, 97, 27, 28, 103, 102, 101, 21, 20, 24, 69, 65, 66, 41, 42, 57, 58, 59, 14, 13, 88, 89, 85, 25, 26, 106, 105, 109, 9, 5, 6, 86, 87, 17, 16, 15, 75, 76, 51, 50, 55, 56, 31, 32, 33, 108, 107, 37, 38, 39, 84, 80, 81, 1, 2, 3, 4, 104, 100, 40, 44, 43, 63]
def entry39 : Nat × Nat := (24389436294162091295075317700657494165233820322782445806768142446149614278429179794528014573393022592912024215200412297574638425982095650360463975097414579506071369945400503116841942473586988548145760233571924604039036053497077377,2682527491)
private theorem labels_ok39 : unpack 109 entry39.1=labels39 := by decide +kernel

theorem actual39 : Genuine 5 4 3 entry39 := by
  unfold Genuine front tail vertices
  simp only [labels_ok39]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks39 : Finset (Block 11) := ([8, 12, 20].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank39 : strictRank 5 entry39=0 := by
  have B : occupied 5 entry39=blocks39 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
