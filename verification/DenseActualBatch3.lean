import DenseActualRows
namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def labels15 : List Nat := [0, 60, 64, 63, 18, 19, 15, 75, 76, 1, 2, 3, 4, 74, 73, 72, 47, 46, 66, 67, 68, 23, 24, 94, 90, 30, 31, 32, 57, 58, 13, 12, 11, 86, 87, 7, 6, 5, 65, 69, 54, 50, 51, 71, 70, 10, 14, 84, 80, 81, 82, 83, 38, 37, 62, 61, 41, 42, 43, 88, 89, 85, 25, 26, 101, 100, 40, 44, 59, 55, 56, 36, 35, 39, 109, 108, 8, 9, 79, 78, 33, 34, 104, 103, 102, 22, 21, 96, 95, 99, 29, 28, 27, 107, 106, 105, 45, 49, 48, 93, 92, 91, 16, 17, 97, 98, 53, 52, 77]
def entry15 : Nat × Nat := (29722764043248739733764333285803572157875350174599320382612426388087341836539122533330037963779964399769264052244701609904764270169268751634324579481032472868330193893864307035017810852094786006489777990903862334961363243917926017,711488274697)
private theorem labels_ok15 : unpack 109 entry15.1=labels15 := by decide +kernel

theorem actual15 : Genuine 4 0 2 entry15 := by
  unfold Genuine front tail vertices
  simp only [labels_ok15]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks15 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank15 : strictRank 4 entry15=30 := by
  have B : occupied 4 entry15=blocks15 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels16 : List Nat := [0, 60, 64, 49, 48, 47, 72, 73, 28, 29, 25, 85, 89, 88, 43, 42, 41, 61, 62, 63, 18, 19, 15, 75, 76, 1, 2, 3, 4, 74, 70, 71, 51, 50, 54, 69, 65, 5, 6, 7, 87, 86, 11, 10, 14, 84, 80, 81, 82, 83, 38, 37, 36, 56, 55, 59, 44, 40, 100, 101, 26, 27, 107, 106, 105, 45, 46, 66, 67, 68, 23, 24, 94, 93, 92, 12, 13, 58, 57, 32, 31, 30, 90, 91, 16, 17, 97, 96, 21, 22, 102, 103, 104, 34, 33, 78, 79, 9, 8, 108, 109, 39, 35, 95, 99, 98, 53, 52, 77]
def entry16 : Nat × Nat := (29722764046934797983343299204375278110245932069000967922311513662225480437876126728857629340840661061101397217964998073008707765421021733892787144305196307627739500751273868499484492178505212251435406748826919458996966674710683265,633876873497)
private theorem labels_ok16 : unpack 109 entry16.1=labels16 := by decide +kernel

theorem actual16 : Genuine 4 0 2 entry16 := by
  unfold Genuine front tail vertices
  simp only [labels_ok16]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks16 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank16 : strictRank 4 entry16=27 := by
  have B : occupied 4 entry16=blocks16 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels17 : List Nat := [0, 60, 64, 63, 18, 19, 89, 88, 87, 7, 6, 5, 65, 69, 68, 23, 24, 94, 93, 48, 49, 45, 105, 109, 39, 35, 36, 56, 57, 32, 33, 34, 104, 103, 102, 22, 21, 96, 95, 99, 29, 25, 85, 86, 11, 10, 14, 84, 80, 81, 82, 83, 38, 37, 62, 61, 41, 40, 100, 101, 26, 27, 28, 73, 72, 47, 46, 66, 67, 42, 43, 44, 59, 55, 50, 54, 53, 98, 97, 17, 16, 15, 75, 76, 1, 2, 3, 4, 74, 70, 71, 51, 52, 77, 78, 79, 9, 8, 108, 107, 106, 31, 30, 90, 91, 92, 12, 13, 58]
def entry17 : Nat × Nat := (22404705896591606656025210591874493606378425353506604532730378929474269587543358614155284159383351128680932772870135071856821918182321852850097366452163436271703605389776865696739136030049167293993519819899724012921870970407378561,3166669897)
private theorem labels_ok17 : unpack 109 entry17.1=labels17 := by decide +kernel

theorem actual17 : Genuine 4 0 3 entry17 := by
  unfold Genuine front tail vertices
  simp only [labels_ok17]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks17 : Finset (Block 11) := ([1, 2, 6, 10, 11, 14, 15, 18, 21].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank17 : strictRank 4 entry17=4 := by
  have B : occupied 4 entry17=blocks17 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels18 : List Nat := [0, 60, 64, 63, 18, 17, 97, 96, 21, 22, 102, 103, 104, 34, 30, 31, 106, 107, 27, 26, 101, 100, 40, 44, 59, 58, 57, 32, 33, 78, 77, 52, 51, 50, 55, 56, 36, 37, 62, 61, 41, 42, 43, 88, 87, 7, 6, 5, 65, 69, 54, 53, 98, 99, 95, 35, 39, 38, 83, 82, 81, 80, 84, 14, 13, 12, 92, 93, 48, 49, 45, 105, 109, 108, 8, 9, 79, 75, 76, 1, 2, 3, 4, 74, 73, 28, 29, 25, 85, 86, 11, 10, 70, 71, 72, 47, 46, 66, 67, 68, 23, 24, 94, 90, 91, 16, 15, 19, 89]
def entry18 : Nat × Nat := (34172543581846055569084381567838735391714471650568465366828562265662266741084983363444699922897154658654003564508670518065853614342921312964151486135915185993443761072202199877333482114418480097084692570168983024543290498523094657,814972052524)
private theorem labels_ok18 : unpack 109 entry18.1=labels18 := by decide +kernel

theorem actual18 : Genuine 4 0 4 entry18 := by
  unfold Genuine front tail vertices
  simp only [labels_ok18]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks18 : Finset (Block 11) := ([2, 3, 4, 5, 9, 13, 14, 17, 18].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank18 : strictRank 4 entry18=4 := by
  have B : occupied 4 entry18=blocks18 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

private def labels19 : List Nat := [0, 60, 61, 62, 37, 36, 56, 55, 50, 54, 53, 98, 99, 95, 35, 39, 38, 83, 82, 81, 80, 84, 14, 13, 12, 92, 93, 48, 47, 46, 66, 67, 42, 41, 40, 100, 101, 26, 27, 107, 106, 31, 30, 34, 104, 103, 102, 22, 21, 96, 97, 17, 18, 63, 64, 49, 45, 105, 109, 108, 8, 9, 79, 75, 76, 1, 2, 3, 4, 74, 70, 10, 11, 86, 85, 25, 29, 28, 73, 72, 71, 51, 52, 77, 78, 33, 32, 57, 58, 59, 44, 43, 88, 87, 7, 6, 5, 65, 69, 68, 23, 24, 94, 90, 91, 16, 15, 19, 89]
def entry19 : Nat × Nat := (34172543581846055569085020356272627391600081313280383081225577975925861356544723067157817679055075481986001617504153500694333249832163312737025179235760146469643528989540768953856634120640111816713418028876376888139360607707045505,162273152476747)
private theorem labels_ok19 : unpack 109 entry19.1=labels19 := by decide +kernel

theorem actual19 : Genuine 4 0 4 entry19 := by
  unfold Genuine front tail vertices
  simp only [labels_ok19]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | unfold DenseEleven.Dense; decide +kernel | unfold Uses; decide +kernel

private def blocks19 : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 17, 18].map (fun j : Nat=>(vtx (5*j)).1)).toFinset
theorem rank19 : strictRank 4 entry19=11 := by
  have B : occupied 4 entry19=blocks19 := by decide +kernel
  unfold strictRank
  simp only [B]
  decide +kernel

end CubicTrap.HaarPentagon.DenseEleven.Listed
