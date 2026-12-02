import ElevenAtlasData

namespace CubicTrap.HaarPentagon.ElevenAtlas

set_option maxRecDepth 20000
set_option maxHeartbeats 70000000

private theorem checked300Part0 : (rows300Part0.all (checks 3 0))=true := by decide +kernel

private theorem checked300Part1 : (rows300Part1.all (checks 3 0))=true := by decide +kernel

private theorem checked300Part2 : (rows300Part2.all (checks 3 0))=true := by decide +kernel

private theorem checked300Part3 : (rows300Part3.all (checks 3 0))=true := by decide +kernel

private theorem checked300Part4 : (rows300Part4.all (checks 3 0))=true := by decide +kernel

private theorem checked300Part5 : (rows300Part5.all (checks 3 0))=true := by decide +kernel

theorem checked300 : (rows300.all (checks 3 0))=true := by
  simp only [rows300,List.all_append,checked300Part0, checked300Part1, checked300Part2, checked300Part3, checked300Part4, checked300Part5, Bool.and_self]

private theorem checked341Part0 : (rows341Part0.all (checks 3 4))=true := by decide +kernel

theorem checked341 : (rows341.all (checks 3 4))=true := by
  simp only [rows341,List.all_append,checked341Part0, Bool.and_self]

private theorem checked342Part0 : (rows342Part0.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part1 : (rows342Part1.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part2 : (rows342Part2.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part3 : (rows342Part3.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part4 : (rows342Part4.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part5 : (rows342Part5.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part6 : (rows342Part6.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part7 : (rows342Part7.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part8 : (rows342Part8.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part9 : (rows342Part9.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part10 : (rows342Part10.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part11 : (rows342Part11.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part12 : (rows342Part12.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part13 : (rows342Part13.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part14 : (rows342Part14.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part15 : (rows342Part15.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part16 : (rows342Part16.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part17 : (rows342Part17.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part18 : (rows342Part18.all (checks 3 4))=true := by decide +kernel

private theorem checked342Part19 : (rows342Part19.all (checks 3 4))=true := by decide +kernel

theorem checked342 : (rows342.all (checks 3 4))=true := by
  simp only [rows342,List.all_append,checked342Part0, checked342Part1, checked342Part2, checked342Part3, checked342Part4, checked342Part5, checked342Part6, checked342Part7, checked342Part8, checked342Part9, checked342Part10, checked342Part11, checked342Part12, checked342Part13, checked342Part14, checked342Part15, checked342Part16, checked342Part17, checked342Part18, checked342Part19, Bool.and_self]

private theorem checked343Part0 : (rows343Part0.all (checks 3 4))=true := by decide +kernel

private theorem checked343Part1 : (rows343Part1.all (checks 3 4))=true := by decide +kernel

theorem checked343 : (rows343.all (checks 3 4))=true := by
  simp only [rows343,List.all_append,checked343Part0, checked343Part1, Bool.and_self]

private theorem checked400Part0 : (rows400Part0.all (checks 4 0))=true := by decide +kernel

private theorem checked400Part1 : (rows400Part1.all (checks 4 0))=true := by decide +kernel

private theorem checked400Part2 : (rows400Part2.all (checks 4 0))=true := by decide +kernel

theorem checked400 : (rows400.all (checks 4 0))=true := by
  simp only [rows400,List.all_append,checked400Part0, checked400Part1, checked400Part2, Bool.and_self]

private theorem checked441Part0 : (rows441Part0.all (checks 4 4))=true := by decide +kernel

private theorem checked441Part1 : (rows441Part1.all (checks 4 4))=true := by decide +kernel

theorem checked441 : (rows441.all (checks 4 4))=true := by
  simp only [rows441,List.all_append,checked441Part0, checked441Part1, Bool.and_self]

private theorem checked442Part0 : (rows442Part0.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part1 : (rows442Part1.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part2 : (rows442Part2.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part3 : (rows442Part3.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part4 : (rows442Part4.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part5 : (rows442Part5.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part6 : (rows442Part6.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part7 : (rows442Part7.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part8 : (rows442Part8.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part9 : (rows442Part9.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part10 : (rows442Part10.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part11 : (rows442Part11.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part12 : (rows442Part12.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part13 : (rows442Part13.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part14 : (rows442Part14.all (checks 4 4))=true := by decide +kernel

private theorem checked442Part15 : (rows442Part15.all (checks 4 4))=true := by decide +kernel

theorem checked442 : (rows442.all (checks 4 4))=true := by
  simp only [rows442,List.all_append,checked442Part0, checked442Part1, checked442Part2, checked442Part3, checked442Part4, checked442Part5, checked442Part6, checked442Part7, checked442Part8, checked442Part9, checked442Part10, checked442Part11, checked442Part12, checked442Part13, checked442Part14, checked442Part15, Bool.and_self]

private theorem checked443Part0 : (rows443Part0.all (checks 4 4))=true := by decide +kernel

private theorem checked443Part1 : (rows443Part1.all (checks 4 4))=true := by decide +kernel

theorem checked443 : (rows443.all (checks 4 4))=true := by
  simp only [rows443,List.all_append,checked443Part0, checked443Part1, Bool.and_self]

private theorem checked500Part0 : (rows500Part0.all (checks 5 0))=true := by decide +kernel

private theorem checked500Part1 : (rows500Part1.all (checks 5 0))=true := by decide +kernel

private theorem checked500Part2 : (rows500Part2.all (checks 5 0))=true := by decide +kernel

private theorem checked500Part3 : (rows500Part3.all (checks 5 0))=true := by decide +kernel

private theorem checked500Part4 : (rows500Part4.all (checks 5 0))=true := by decide +kernel

theorem checked500 : (rows500.all (checks 5 0))=true := by
  simp only [rows500,List.all_append,checked500Part0, checked500Part1, checked500Part2, checked500Part3, checked500Part4, Bool.and_self]

private theorem checked541Part0 : (rows541Part0.all (checks 5 4))=true := by decide +kernel

private theorem checked541Part1 : (rows541Part1.all (checks 5 4))=true := by decide +kernel

theorem checked541 : (rows541.all (checks 5 4))=true := by
  simp only [rows541,List.all_append,checked541Part0, checked541Part1, Bool.and_self]

private theorem checked542Part0 : (rows542Part0.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part1 : (rows542Part1.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part2 : (rows542Part2.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part3 : (rows542Part3.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part4 : (rows542Part4.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part5 : (rows542Part5.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part6 : (rows542Part6.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part7 : (rows542Part7.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part8 : (rows542Part8.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part9 : (rows542Part9.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part10 : (rows542Part10.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part11 : (rows542Part11.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part12 : (rows542Part12.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part13 : (rows542Part13.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part14 : (rows542Part14.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part15 : (rows542Part15.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part16 : (rows542Part16.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part17 : (rows542Part17.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part18 : (rows542Part18.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part19 : (rows542Part19.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part20 : (rows542Part20.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part21 : (rows542Part21.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part22 : (rows542Part22.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part23 : (rows542Part23.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part24 : (rows542Part24.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part25 : (rows542Part25.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part26 : (rows542Part26.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part27 : (rows542Part27.all (checks 5 4))=true := by decide +kernel

private theorem checked542Part28 : (rows542Part28.all (checks 5 4))=true := by decide +kernel

theorem checked542 : (rows542.all (checks 5 4))=true := by
  simp only [rows542,List.all_append,checked542Part0, checked542Part1, checked542Part2, checked542Part3, checked542Part4, checked542Part5, checked542Part6, checked542Part7, checked542Part8, checked542Part9, checked542Part10, checked542Part11, checked542Part12, checked542Part13, checked542Part14, checked542Part15, checked542Part16, checked542Part17, checked542Part18, checked542Part19, checked542Part20, checked542Part21, checked542Part22, checked542Part23, checked542Part24, checked542Part25, checked542Part26, checked542Part27, checked542Part28, Bool.and_self]

private theorem checked543Part0 : (rows543Part0.all (checks 5 4))=true := by decide +kernel

private theorem checked543Part1 : (rows543Part1.all (checks 5 4))=true := by decide +kernel

theorem checked543 : (rows543.all (checks 5 4))=true := by
  simp only [rows543,List.all_append,checked543Part0, checked543Part1, Bool.and_self]

private theorem checked900Part0 : (rows900Part0.all (checks 9 0))=true := by decide +kernel

private theorem checked900Part1 : (rows900Part1.all (checks 9 0))=true := by decide +kernel

private theorem checked900Part2 : (rows900Part2.all (checks 9 0))=true := by decide +kernel

private theorem checked900Part3 : (rows900Part3.all (checks 9 0))=true := by decide +kernel

private theorem checked900Part4 : (rows900Part4.all (checks 9 0))=true := by decide +kernel

private theorem checked900Part5 : (rows900Part5.all (checks 9 0))=true := by decide +kernel

private theorem checked900Part6 : (rows900Part6.all (checks 9 0))=true := by decide +kernel

theorem checked900 : (rows900.all (checks 9 0))=true := by
  simp only [rows900,List.all_append,checked900Part0, checked900Part1, checked900Part2, checked900Part3, checked900Part4, checked900Part5, checked900Part6, Bool.and_self]

private theorem checked941Part0 : (rows941Part0.all (checks 9 4))=true := by decide +kernel

private theorem checked941Part1 : (rows941Part1.all (checks 9 4))=true := by decide +kernel

private theorem checked941Part2 : (rows941Part2.all (checks 9 4))=true := by decide +kernel

private theorem checked941Part3 : (rows941Part3.all (checks 9 4))=true := by decide +kernel

theorem checked941 : (rows941.all (checks 9 4))=true := by
  simp only [rows941,List.all_append,checked941Part0, checked941Part1, checked941Part2, checked941Part3, Bool.and_self]

private theorem checked942Part0 : (rows942Part0.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part1 : (rows942Part1.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part2 : (rows942Part2.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part3 : (rows942Part3.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part4 : (rows942Part4.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part5 : (rows942Part5.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part6 : (rows942Part6.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part7 : (rows942Part7.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part8 : (rows942Part8.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part9 : (rows942Part9.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part10 : (rows942Part10.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part11 : (rows942Part11.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part12 : (rows942Part12.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part13 : (rows942Part13.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part14 : (rows942Part14.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part15 : (rows942Part15.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part16 : (rows942Part16.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part17 : (rows942Part17.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part18 : (rows942Part18.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part19 : (rows942Part19.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part20 : (rows942Part20.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part21 : (rows942Part21.all (checks 9 4))=true := by decide +kernel

private theorem checked942Part22 : (rows942Part22.all (checks 9 4))=true := by decide +kernel

theorem checked942 : (rows942.all (checks 9 4))=true := by
  simp only [rows942,List.all_append,checked942Part0, checked942Part1, checked942Part2, checked942Part3, checked942Part4, checked942Part5, checked942Part6, checked942Part7, checked942Part8, checked942Part9, checked942Part10, checked942Part11, checked942Part12, checked942Part13, checked942Part14, checked942Part15, checked942Part16, checked942Part17, checked942Part18, checked942Part19, checked942Part20, checked942Part21, checked942Part22, Bool.and_self]

private theorem checked943Part0 : (rows943Part0.all (checks 9 4))=true := by decide +kernel

private theorem checked943Part1 : (rows943Part1.all (checks 9 4))=true := by decide +kernel

theorem checked943 : (rows943.all (checks 9 4))=true := by
  simp only [rows943,List.all_append,checked943Part0, checked943Part1, Bool.and_self]

end CubicTrap.HaarPentagon.ElevenAtlas
