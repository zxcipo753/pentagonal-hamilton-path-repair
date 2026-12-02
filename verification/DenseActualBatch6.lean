import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels30 : List Nat := [0, 60, 61, 62, 47, 46, 45, 105, 109, 108, 33, 32, 31, 56, 57, 58, 38, 39, 84, 80, 81, 1, 2, 3, 4, 104, 100, 40, 44, 89, 85, 86, 6, 7, 77, 78, 79, 34, 30, 90, 91, 11, 12, 82, 83, 8, 9, 5, 65, 66, 41, 42, 43, 63, 64, 19, 18, 17, 87, 88, 13, 14, 59, 55, 50, 54, 53, 73, 72, 71, 70, 74, 29, 25, 26, 106, 107, 37, 36, 35, 95, 99, 98, 23, 22, 92, 93, 94, 49, 48, 68, 69, 24, 20, 21, 101, 102, 103, 28, 27, 97, 96, 16, 15, 75, 76, 51, 52, 67]
def entry30 : Nat × Nat := (25932386393525145958681378368058203096454874872214285645196876563912122229014623725967931843738706390943741798462308999851008472273445597804687346434235367599279280329517395121656040660112797856781136170225076272585523590799007361,2344802354)
private theorem labels_ok30 : unpack 109 entry30.1=labels30 := by decide +kernel

theorem actual30 : Genuine 5 0 2 entry30 := by
  unfold Genuine front tail vertices
  simp only [labels_ok30]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks30 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank30 : strictRank 5 entry30=30 := by
  have B : occupied 5 entry30=blocks30 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels31 : List Nat := [0, 60, 64, 19, 18, 17, 87, 86, 85, 25, 29, 74, 70, 71, 72, 73, 53, 52, 67, 66, 41, 40, 44, 89, 88, 13, 14, 59, 55, 56, 31, 30, 90, 91, 11, 12, 82, 81, 1, 2, 3, 4, 104, 100, 101, 21, 22, 92, 93, 94, 49, 48, 68, 69, 65, 5, 6, 7, 77, 78, 79, 34, 33, 32, 102, 103, 28, 27, 26, 106, 105, 45, 46, 47, 62, 61, 36, 37, 107, 108, 109, 9, 8, 83, 84, 80, 20, 24, 23, 98, 97, 96, 16, 15, 75, 76, 51, 50, 54, 99, 95, 35, 39, 38, 58, 57, 42, 43, 63]
def entry31 : Nat × Nat := (24389393038015258073637677318147403614392945951425068288067981463431354039012413584043117330469194860844084587968776674856725858782554429438412455198750154975719267291614892246928035003912995062064135321401017154181849717914230401,2307695619)
private theorem labels_ok31 : unpack 109 entry31.1=labels31 := by decide +kernel

theorem actual31 : Genuine 5 0 3 entry31 := by
  unfold Genuine front tail vertices
  simp only [labels_ok31]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks31 : Finset (Block 11) := ([1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank31 : strictRank 5 entry31=21 := by
  have B : occupied 5 entry31=blocks31 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels32 : List Nat := [0, 60, 64, 19, 18, 93, 92, 91, 11, 12, 82, 81, 1, 2, 3, 4, 104, 103, 102, 32, 33, 34, 79, 78, 77, 7, 8, 83, 84, 80, 20, 24, 69, 65, 66, 41, 42, 57, 58, 38, 39, 35, 95, 96, 97, 27, 28, 29, 74, 70, 71, 72, 73, 53, 52, 67, 68, 48, 49, 94, 90, 30, 31, 56, 55, 59, 14, 13, 88, 89, 85, 25, 26, 106, 105, 45, 46, 47, 62, 61, 36, 37, 107, 108, 109, 9, 5, 6, 86, 87, 17, 16, 15, 75, 76, 51, 50, 54, 99, 98, 23, 22, 21, 101, 100, 40, 44, 43, 63]
def entry32 : Nat × Nat := (24389436294130475383734368557893453432662768006903264580129251915154113327056825725297918468769797121468658544402000731927019363290617475476101267014458563964885390849043854974213284442004452413787087698221958068964953821384040065,169999273593347)
private theorem labels_ok32 : unpack 109 entry32.1=labels32 := by decide +kernel

theorem actual32 : Genuine 5 0 3 entry32 := by
  unfold Genuine front tail vertices
  simp only [labels_ok32]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks32 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank32 : strictRank 5 entry32=30 := by
  have B : occupied 5 entry32=blocks32 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels33 : List Nat := [0, 60, 64, 63, 43, 42, 41, 66, 65, 69, 24, 23, 98, 99, 95, 35, 39, 38, 58, 57, 56, 31, 30, 90, 91, 11, 12, 82, 81, 1, 2, 3, 4, 104, 103, 28, 27, 97, 96, 16, 17, 87, 88, 13, 14, 59, 55, 50, 54, 53, 73, 72, 71, 70, 74, 29, 25, 26, 106, 105, 45, 46, 47, 62, 61, 36, 37, 107, 108, 109, 9, 5, 6, 86, 85, 89, 44, 40, 100, 101, 102, 32, 33, 34, 79, 78, 77, 7, 8, 83, 84, 80, 20, 21, 22, 92, 93, 18, 19, 15, 75, 76, 51, 52, 67, 68, 48, 49, 94]
def entry33 : Nat × Nat := (36157315863204530545111115410896839160789875883420354582898466694095138725247600619600764675887713974621283641568545687936114063117789401073976600870724835759847705070168155966129901792297168055050596858923609102358510512748125825,3587737112)
private theorem labels_ok33 : unpack 109 entry33.1=labels33 := by decide +kernel

theorem actual33 : Genuine 5 0 4 entry33 := by
  unfold Genuine front tail vertices
  simp only [labels_ok33]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks33 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank33 : strictRank 5 entry33=30 := by
  have B : occupied 5 entry33=blocks33 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels34 : List Nat := [0, 60, 64, 63, 43, 44, 89, 85, 86, 6, 7, 77, 78, 79, 34, 30, 90, 91, 11, 12, 82, 83, 8, 9, 5, 65, 66, 67, 52, 51, 76, 75, 15, 19, 18, 93, 92, 22, 23, 98, 99, 95, 35, 36, 61, 62, 47, 46, 45, 105, 109, 108, 33, 32, 31, 56, 55, 50, 54, 53, 73, 72, 71, 70, 74, 29, 25, 26, 106, 107, 37, 38, 39, 84, 80, 81, 1, 2, 3, 4, 104, 100, 40, 41, 42, 57, 58, 59, 14, 13, 88, 87, 17, 16, 96, 97, 27, 28, 103, 102, 101, 21, 20, 24, 69, 68, 48, 49, 94]
def entry34 : Nat × Nat := (36157315865716959442029709014340831302469549108486859199025572869659306515180759762255222616612971910382862019859792153282410965871572371754882271392479688292093850172285747206171834151371442093955039506289508403588665887287172737,4644)
private theorem labels_ok34 : unpack 109 entry34.1=labels34 := by decide +kernel

theorem actual34 : Genuine 5 0 4 entry34 := by
  unfold Genuine front tail vertices
  simp only [labels_ok34]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks34 : Finset (Block 11) := ([2, 3, 4, 5, 8, 9, 11, 13, 17, 18, 19, 20].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank34 : strictRank 5 entry34=8 := by
  have B : occupied 5 entry34=blocks34 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
