import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels25 : List Nat := [0, 60, 61, 62, 37, 38, 39, 109, 108, 8, 7, 87, 88, 43, 44, 59, 55, 56, 36, 35, 95, 99, 98, 53, 52, 77, 78, 33, 34, 104, 103, 102, 22, 21, 96, 97, 17, 18, 63, 64, 49, 45, 105, 106, 107, 27, 26, 101, 100, 40, 41, 42, 67, 68, 23, 24, 20, 80, 84, 83, 82, 81, 6, 5, 9, 79, 75, 76, 1, 2, 3, 4, 74, 70, 10, 11, 86, 85, 25, 29, 28, 73, 72, 71, 51, 50, 54, 69, 65, 66, 46, 47, 48, 93, 94, 90, 30, 31, 32, 57, 58, 13, 12, 92, 91, 16, 15, 19, 89]
def entry25 : Nat × Nat := (34172543581861044026044729383360293874765787289019060767607778777102731374396753279212998239114868392370349647572805088358762104627103342485035387938217344131111836781330319484719248947647662171017495256945085594127839435374435969,2914039821)
private theorem labels_ok25 : unpack 109 entry25.1=labels25 := by decide +kernel

theorem actual25 : Genuine 4 4 4 entry25 := by
  unfold Genuine front tail vertices
  simp only [labels_ok25]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks25 : Finset (Block 11) := ([2, 3, 5, 6, 9, 10, 11, 13, 14, 17, 18].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank25 : strictRank 4 entry25=6 := by
  have B : occupied 4 entry25=blocks25 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels26 : List Nat := [0, 60, 61, 62, 37, 38, 39, 109, 105, 106, 31, 32, 33, 78, 77, 52, 51, 50, 55, 59, 44, 43, 88, 87, 7, 8, 108, 107, 27, 26, 101, 100, 40, 41, 42, 67, 68, 23, 24, 20, 80, 84, 83, 82, 81, 6, 5, 9, 79, 75, 76, 1, 2, 3, 4, 74, 73, 28, 29, 25, 85, 86, 11, 10, 70, 71, 72, 47, 48, 93, 94, 90, 30, 34, 104, 103, 102, 22, 21, 96, 97, 17, 18, 63, 64, 49, 45, 46, 66, 65, 69, 54, 53, 98, 99, 95, 35, 36, 56, 57, 58, 13, 12, 92, 91, 16, 15, 19, 89]
def entry26 : Nat × Nat := (34172543581861044026052447300450246808902313187039836886318853055691504997235608780216997778287078656655575240731289163006299372925454158225827094285401948676186358073400100654726258190227225393992946045581453280422378648967814785,14983191)
private theorem labels_ok26 : unpack 109 entry26.1=labels26 := by decide +kernel

theorem actual26 : Genuine 4 4 4 entry26 := by
  unfold Genuine front tail vertices
  simp only [labels_ok26]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks26 : Finset (Block 11) := ([2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank26 : strictRank 4 entry26=15 := by
  have B : occupied 4 entry26=blocks26 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels27 : List Nat := [0, 60, 61, 36, 37, 107, 106, 26, 25, 29, 74, 70, 71, 72, 73, 53, 52, 51, 76, 75, 15, 16, 17, 87, 88, 13, 14, 59, 55, 50, 54, 99, 98, 23, 24, 69, 65, 5, 9, 8, 83, 84, 80, 20, 21, 22, 92, 93, 18, 19, 64, 63, 62, 47, 46, 45, 105, 109, 108, 33, 32, 102, 101, 100, 40, 41, 66, 67, 68, 48, 49, 94, 90, 91, 11, 12, 82, 81, 1, 2, 3, 4, 104, 103, 28, 27, 97, 96, 95, 35, 39, 38, 58, 57, 42, 43, 44, 89, 85, 86, 6, 7, 77, 78, 79, 34, 30, 31, 56]
def entry27 : Nat × Nat := (21700347818519251841507547471349666402266974112282236340412385924035151857115798448081006271512942934414185237312413303437224875164450674449467311308010570611671318258966326869680077934256795060356480295907910902343980617078644353,3183522333)
private theorem labels_ok27 : unpack 109 entry27.1=labels27 := by decide +kernel

theorem actual27 : Genuine 5 0 1 entry27 := by
  unfold Genuine front tail vertices
  simp only [labels_ok27]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks27 : Finset (Block 11) := ([1, 5, 6, 7, 8, 11, 15, 17, 19, 20].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank27 : strictRank 5 entry27=4 := by
  have B : occupied 5 entry27=blocks27 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels28 : List Nat := [0, 60, 61, 62, 47, 46, 45, 105, 106, 107, 37, 36, 35, 95, 99, 98, 23, 24, 20, 80, 81, 1, 2, 3, 4, 104, 100, 101, 21, 22, 92, 93, 18, 17, 16, 96, 97, 27, 26, 25, 85, 89, 44, 40, 41, 66, 67, 52, 51, 76, 75, 15, 19, 64, 63, 43, 42, 57, 58, 38, 39, 84, 83, 82, 12, 11, 91, 90, 94, 49, 48, 68, 69, 65, 5, 6, 86, 87, 88, 13, 14, 59, 55, 50, 54, 53, 73, 72, 71, 70, 74, 29, 28, 103, 102, 32, 33, 108, 109, 9, 8, 7, 77, 78, 79, 34, 30, 31, 56]
def entry28 : Nat × Nat := (21700347818519251848871271487544931606174315868193019388242923405096519364842500296005157791739484766727281287224287273553167222559214220255262265449832371817432099891910821248846937519233963970974088550780639672778374423182810753,22074)
private theorem labels_ok28 : unpack 109 entry28.1=labels28 := by decide +kernel

theorem actual28 : Genuine 5 0 1 entry28 := by
  unfold Genuine front tail vertices
  simp only [labels_ok28]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks28 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank28 : strictRank 5 entry28=30 := by
  have B : occupied 5 entry28=blocks28 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels29 : List Nat := [0, 60, 61, 36, 37, 107, 106, 105, 45, 46, 47, 62, 63, 64, 19, 15, 75, 76, 51, 52, 67, 68, 48, 49, 94, 90, 91, 11, 12, 82, 81, 1, 2, 3, 4, 104, 103, 28, 29, 74, 70, 71, 72, 73, 53, 54, 50, 55, 59, 14, 13, 88, 87, 86, 6, 5, 9, 109, 108, 33, 32, 102, 101, 100, 40, 41, 66, 65, 69, 24, 23, 98, 99, 95, 35, 39, 38, 58, 57, 42, 43, 44, 89, 85, 25, 26, 27, 97, 96, 16, 17, 18, 93, 92, 22, 21, 20, 80, 84, 83, 8, 7, 77, 78, 79, 34, 30, 31, 56]
def entry29 : Nat × Nat := (21700347818519251851904190738298559815403413186938378895144363432084742097496869365802965630225684983700944738175124808141657448646611717232687533520053168698956227152704701072404283259288009401158629517194544140273565407820881537,1343458510)
private theorem labels_ok29 : unpack 109 entry29.1=labels29 := by decide +kernel

theorem actual29 : Genuine 5 0 1 entry29 := by
  unfold Genuine front tail vertices
  simp only [labels_ok29]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks29 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank29 : strictRank 5 entry29=24 := by
  have B : occupied 5 entry29=blocks29 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
