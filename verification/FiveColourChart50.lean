import Cell_5_0_005
import Cell_5_0_006
import Cell_5_0_007
import Cell_5_0_008
import Cell_5_0_009
import Cell_5_0_011
import Cell_5_0_012
import Cell_5_0_013
import Cell_5_0_014
import Cell_5_0_015
import Cell_5_0_016
import Cell_5_0_017
import Cell_5_0_018
import Cell_5_0_019
import Cell_5_0_020
import Cell_5_0_021
import Cell_5_0_022
import Cell_5_0_023
import Cell_5_0_024
import Cell_5_0_025
import Cell_5_0_026
import Cell_5_0_027
import Cell_5_0_028
import Cell_5_0_029
import Cell_5_0_030
import Cell_5_0_031
import Cell_5_0_032
import Cell_5_0_033
import Cell_5_0_034
import Cell_5_0_035
import Cell_5_0_036
import Cell_5_0_037
import Cell_5_0_038
import Cell_5_0_039
import Cell_5_0_040
import Cell_5_0_041
import Cell_5_0_042
import Cell_5_0_043
import Cell_5_0_044
import Cell_5_0_045
import Cell_5_0_046
import Cell_5_0_047
import Cell_5_0_048
import Cell_5_0_049
import Cell_5_0_050
import Cell_5_0_051
import Cell_5_0_052
import Cell_5_0_053
import Cell_5_0_054
import Cell_5_0_055
import Cell_5_0_056
import Cell_5_0_057
import Cell_5_0_058
import Cell_5_0_059
import Cell_5_0_060
import Cell_5_0_061
import Cell_5_0_062
import Cell_5_0_063
import Cell_5_0_064
import Cell_5_0_065
import Cell_5_0_066
import Cell_5_0_067
import Cell_5_0_068
import Cell_5_0_069
import Cell_5_0_070
import Cell_5_0_071
import Cell_5_0_072
import Cell_5_0_073
import Cell_5_0_074
import Cell_5_0_075
import Cell_5_0_076
import Cell_5_0_077
import Cell_5_0_078
import Cell_5_0_079
import Cell_5_0_080
import Cell_5_0_081
import Cell_5_0_082
import Cell_5_0_083
import Cell_5_0_084
import Cell_5_0_085
import Cell_5_0_086
import Cell_5_0_087
import Cell_5_0_088
import Cell_5_0_089
import Cell_5_0_090
import Cell_5_0_091
import Cell_5_0_092
import Cell_5_0_093
import Cell_5_0_094
import Cell_5_0_095
import Cell_5_0_096
import Cell_5_0_097
import Cell_5_0_098
import Cell_5_0_099
import Cell_5_0_100
import Cell_5_0_101
import Cell_5_0_102
import Cell_5_0_103
import Cell_5_0_104
import Cell_5_0_105
import Cell_5_0_106
import Cell_5_0_107
import Cell_5_0_108
import Cell_5_0_109

namespace NativeCell.Cert
/-- All admissible terminal labels for multiplier 5 and hole coordinate 0. -/
theorem complete50 (d : Fin 110) (lo : 4<d.val) (away : d.val≠10) :
    NativeCell.cell 5 0 d.val 4096 1=true := by
  have hi:=d.isLt
  by_cases lt58 : d.val<58
  · by_cases lt32 : d.val<32
    · by_cases lt19 : d.val<19
      · by_cases lt12 : d.val<12
        · by_cases lt8 : d.val<8
          · by_cases lt6 : d.val<6
            · have value : d.val=5 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_005
            · by_cases lt7 : d.val<7
              · have value : d.val=6 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_006
              · have value : d.val=7 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_007
          · by_cases lt9 : d.val<9
            · have value : d.val=8 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_008
            · by_cases lt11 : d.val<11
              · have value : d.val=9 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_009
              · have value : d.val=11 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_011
        · by_cases lt15 : d.val<15
          · by_cases lt13 : d.val<13
            · have value : d.val=12 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_012
            · by_cases lt14 : d.val<14
              · have value : d.val=13 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_013
              · have value : d.val=14 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_014
          · by_cases lt17 : d.val<17
            · by_cases lt16 : d.val<16
              · have value : d.val=15 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_015
              · have value : d.val=16 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_016
            · by_cases lt18 : d.val<18
              · have value : d.val=17 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_017
              · have value : d.val=18 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_018
      · by_cases lt25 : d.val<25
        · by_cases lt22 : d.val<22
          · by_cases lt20 : d.val<20
            · have value : d.val=19 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_019
            · by_cases lt21 : d.val<21
              · have value : d.val=20 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_020
              · have value : d.val=21 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_021
          · by_cases lt23 : d.val<23
            · have value : d.val=22 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_022
            · by_cases lt24 : d.val<24
              · have value : d.val=23 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_023
              · have value : d.val=24 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_024
        · by_cases lt28 : d.val<28
          · by_cases lt26 : d.val<26
            · have value : d.val=25 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_025
            · by_cases lt27 : d.val<27
              · have value : d.val=26 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_026
              · have value : d.val=27 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_027
          · by_cases lt30 : d.val<30
            · by_cases lt29 : d.val<29
              · have value : d.val=28 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_028
              · have value : d.val=29 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_029
            · by_cases lt31 : d.val<31
              · have value : d.val=30 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_030
              · have value : d.val=31 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_031
    · by_cases lt45 : d.val<45
      · by_cases lt38 : d.val<38
        · by_cases lt35 : d.val<35
          · by_cases lt33 : d.val<33
            · have value : d.val=32 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_032
            · by_cases lt34 : d.val<34
              · have value : d.val=33 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_033
              · have value : d.val=34 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_034
          · by_cases lt36 : d.val<36
            · have value : d.val=35 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_035
            · by_cases lt37 : d.val<37
              · have value : d.val=36 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_036
              · have value : d.val=37 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_037
        · by_cases lt41 : d.val<41
          · by_cases lt39 : d.val<39
            · have value : d.val=38 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_038
            · by_cases lt40 : d.val<40
              · have value : d.val=39 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_039
              · have value : d.val=40 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_040
          · by_cases lt43 : d.val<43
            · by_cases lt42 : d.val<42
              · have value : d.val=41 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_041
              · have value : d.val=42 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_042
            · by_cases lt44 : d.val<44
              · have value : d.val=43 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_043
              · have value : d.val=44 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_044
      · by_cases lt51 : d.val<51
        · by_cases lt48 : d.val<48
          · by_cases lt46 : d.val<46
            · have value : d.val=45 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_045
            · by_cases lt47 : d.val<47
              · have value : d.val=46 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_046
              · have value : d.val=47 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_047
          · by_cases lt49 : d.val<49
            · have value : d.val=48 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_048
            · by_cases lt50 : d.val<50
              · have value : d.val=49 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_049
              · have value : d.val=50 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_050
        · by_cases lt54 : d.val<54
          · by_cases lt52 : d.val<52
            · have value : d.val=51 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_051
            · by_cases lt53 : d.val<53
              · have value : d.val=52 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_052
              · have value : d.val=53 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_053
          · by_cases lt56 : d.val<56
            · by_cases lt55 : d.val<55
              · have value : d.val=54 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_054
              · have value : d.val=55 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_055
            · by_cases lt57 : d.val<57
              · have value : d.val=56 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_056
              · have value : d.val=57 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_057
  · by_cases lt84 : d.val<84
    · by_cases lt71 : d.val<71
      · by_cases lt64 : d.val<64
        · by_cases lt61 : d.val<61
          · by_cases lt59 : d.val<59
            · have value : d.val=58 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_058
            · by_cases lt60 : d.val<60
              · have value : d.val=59 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_059
              · have value : d.val=60 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_060
          · by_cases lt62 : d.val<62
            · have value : d.val=61 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_061
            · by_cases lt63 : d.val<63
              · have value : d.val=62 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_062
              · have value : d.val=63 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_063
        · by_cases lt67 : d.val<67
          · by_cases lt65 : d.val<65
            · have value : d.val=64 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_064
            · by_cases lt66 : d.val<66
              · have value : d.val=65 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_065
              · have value : d.val=66 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_066
          · by_cases lt69 : d.val<69
            · by_cases lt68 : d.val<68
              · have value : d.val=67 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_067
              · have value : d.val=68 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_068
            · by_cases lt70 : d.val<70
              · have value : d.val=69 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_069
              · have value : d.val=70 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_070
      · by_cases lt77 : d.val<77
        · by_cases lt74 : d.val<74
          · by_cases lt72 : d.val<72
            · have value : d.val=71 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_071
            · by_cases lt73 : d.val<73
              · have value : d.val=72 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_072
              · have value : d.val=73 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_073
          · by_cases lt75 : d.val<75
            · have value : d.val=74 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_074
            · by_cases lt76 : d.val<76
              · have value : d.val=75 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_075
              · have value : d.val=76 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_076
        · by_cases lt80 : d.val<80
          · by_cases lt78 : d.val<78
            · have value : d.val=77 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_077
            · by_cases lt79 : d.val<79
              · have value : d.val=78 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_078
              · have value : d.val=79 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_079
          · by_cases lt82 : d.val<82
            · by_cases lt81 : d.val<81
              · have value : d.val=80 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_080
              · have value : d.val=81 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_081
            · by_cases lt83 : d.val<83
              · have value : d.val=82 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_082
              · have value : d.val=83 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_083
    · by_cases lt97 : d.val<97
      · by_cases lt90 : d.val<90
        · by_cases lt87 : d.val<87
          · by_cases lt85 : d.val<85
            · have value : d.val=84 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_084
            · by_cases lt86 : d.val<86
              · have value : d.val=85 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_085
              · have value : d.val=86 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_086
          · by_cases lt88 : d.val<88
            · have value : d.val=87 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_087
            · by_cases lt89 : d.val<89
              · have value : d.val=88 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_088
              · have value : d.val=89 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_089
        · by_cases lt93 : d.val<93
          · by_cases lt91 : d.val<91
            · have value : d.val=90 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_090
            · by_cases lt92 : d.val<92
              · have value : d.val=91 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_091
              · have value : d.val=92 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_092
          · by_cases lt95 : d.val<95
            · by_cases lt94 : d.val<94
              · have value : d.val=93 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_093
              · have value : d.val=94 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_094
            · by_cases lt96 : d.val<96
              · have value : d.val=95 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_095
              · have value : d.val=96 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_096
      · by_cases lt103 : d.val<103
        · by_cases lt100 : d.val<100
          · by_cases lt98 : d.val<98
            · have value : d.val=97 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_097
            · by_cases lt99 : d.val<99
              · have value : d.val=98 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_098
              · have value : d.val=99 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_099
          · by_cases lt101 : d.val<101
            · have value : d.val=100 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_100
            · by_cases lt102 : d.val<102
              · have value : d.val=101 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_101
              · have value : d.val=102 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_102
        · by_cases lt106 : d.val<106
          · by_cases lt104 : d.val<104
            · have value : d.val=103 := by omega
              exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_103
            · by_cases lt105 : d.val<105
              · have value : d.val=104 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_104
              · have value : d.val=105 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_105
          · by_cases lt108 : d.val<108
            · by_cases lt107 : d.val<107
              · have value : d.val=106 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_106
              · have value : d.val=107 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_107
            · by_cases lt109 : d.val<109
              · have value : d.val=108 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_108
              · have value : d.val=109 := by omega
                exact (congrArg (fun z=>NativeCell.cell 5 0 z 4096 1) value).trans Cell_5_0_109

end NativeCell.Cert
