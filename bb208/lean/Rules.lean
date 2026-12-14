import Grammar

/-! The verified grammar induced by the first 133 states. Each of
    the two transition lookups at every state is checked by reduction. -/
set_option autoImplicit false
namespace BBZ.Printer
open Binary

def w0 : Tape := [false]
theorem g0 : Builds 0 0 w0 :=
  terminal (b:=false) (by decide) rfl rfl
def w1 : Tape := [true]
theorem g1 : Builds 1 0 w1 :=
  terminal (b:=true) (by decide) rfl rfl
def w2 : Tape := false::w1
theorem g2 : Builds 2 0 w2 :=
  leading (p:=1) (by decide) rfl rfl (g1.allow (by decide))
def w3 : Tape := false::w2
theorem g3 : Builds 3 0 w3 :=
  leading (p:=2) (by decide) rfl rfl (g2.allow (by decide))
def w4 : Tape := false::w3
theorem g4 : Builds 4 0 w4 :=
  leading (p:=3) (by decide) rfl rfl (g3.allow (by decide))
def w5 : Tape := w1 ++ true::w1
theorem g5 : Builds 5 1 w5 :=
  branch (p:=1) (t:=1) (by decide) rfl rfl g1 (g1.allow (by decide))
def w6 : Tape := w4 ++ true::w4
theorem g6 : Builds 6 1 w6 :=
  branch (p:=4) (t:=4) (by decide) rfl rfl g4 (g4.allow (by decide))
def w7 : Tape := w3 ++ true::w4
theorem g7 : Builds 7 1 w7 :=
  branch (p:=3) (t:=4) (by decide) rfl rfl g3 (g4.allow (by decide))
def w8 : Tape := w3 ++ true::w3
theorem g8 : Builds 8 1 w8 :=
  branch (p:=3) (t:=3) (by decide) rfl rfl g3 (g3.allow (by decide))
def w9 : Tape := w3 ++ true::w2
theorem g9 : Builds 9 1 w9 :=
  branch (p:=3) (t:=2) (by decide) rfl rfl g3 (g2.allow (by decide))
def w10 : Tape := w2 ++ true::w3
theorem g10 : Builds 10 1 w10 :=
  branch (p:=2) (t:=3) (by decide) rfl rfl g2 (g3.allow (by decide))
def w11 : Tape := w2 ++ true::w2
theorem g11 : Builds 11 1 w11 :=
  branch (p:=2) (t:=2) (by decide) rfl rfl g2 (g2.allow (by decide))
def w12 : Tape := w0 ++ true::w2
theorem g12 : Builds 12 1 w12 :=
  branch (p:=0) (t:=2) (by decide) rfl rfl g0 (g2.allow (by decide))
def w13 : Tape := w0 ++ true::w0
theorem g13 : Builds 13 1 w13 :=
  branch (p:=0) (t:=0) (by decide) rfl rfl g0 (g0.allow (by decide))
def w14 : Tape := w4 ++ true::w6
theorem g14 : Builds 14 1 w14 :=
  branch (p:=4) (t:=6) (by decide) rfl rfl g4 (g6.allow (by decide))
def w15 : Tape := w4 ++ true::w12
theorem g15 : Builds 15 1 w15 :=
  branch (p:=4) (t:=12) (by decide) rfl rfl g4 (g12.allow (by decide))
def w16 : Tape := w4 ++ true::w13
theorem g16 : Builds 16 1 w16 :=
  branch (p:=4) (t:=13) (by decide) rfl rfl g4 (g13.allow (by decide))
def w17 : Tape := w3 ++ true::w6
theorem g17 : Builds 17 1 w17 :=
  branch (p:=3) (t:=6) (by decide) rfl rfl g3 (g6.allow (by decide))
def w18 : Tape := w3 ++ true::w12
theorem g18 : Builds 18 1 w18 :=
  branch (p:=3) (t:=12) (by decide) rfl rfl g3 (g12.allow (by decide))
def w19 : Tape := w0 ++ true::w12
theorem g19 : Builds 19 1 w19 :=
  branch (p:=0) (t:=12) (by decide) rfl rfl g0 (g12.allow (by decide))
def w20 : Tape := w14 ++ true::w2
theorem g20 : Builds 20 2 w20 :=
  branch (p:=14) (t:=2) (by decide) rfl rfl g14 (g2.allow (by decide))
def w21 : Tape := w14 ++ true::w0
theorem g21 : Builds 21 2 w21 :=
  branch (p:=14) (t:=0) (by decide) rfl rfl g14 (g0.allow (by decide))
def w22 : Tape := w2 ++ true::w14
theorem g22 : Builds 22 1 w22 :=
  branch (p:=2) (t:=14) (by decide) rfl rfl g2 (g14.allow (by decide))
def w23 : Tape := w12 ++ true::w8
theorem g23 : Builds 23 2 w23 :=
  branch (p:=12) (t:=8) (by decide) rfl rfl g12 (g8.allow (by decide))
def w24 : Tape := w0 ++ true::w19
theorem g24 : Builds 24 1 w24 :=
  branch (p:=0) (t:=19) (by decide) rfl rfl g0 (g19.allow (by decide))
def w25 : Tape := w13 ++ true::w13
theorem g25 : Builds 25 2 w25 :=
  branch (p:=13) (t:=13) (by decide) rfl rfl g13 (g13.allow (by decide))
def w26 : Tape := w7 ++ true::w7
theorem g26 : Builds 26 2 w26 :=
  branch (p:=7) (t:=7) (by decide) rfl rfl g7 (g7.allow (by decide))
def w27 : Tape := w3 ++ true::w26
theorem g27 : Builds 27 1 w27 :=
  branch (p:=3) (t:=26) (by decide) rfl rfl g3 (g26.allow (by decide))
def w28 : Tape := w8 ++ true::w17
theorem g28 : Builds 28 2 w28 :=
  branch (p:=8) (t:=17) (by decide) rfl rfl g8 (g17.allow (by decide))
def w29 : Tape := w18 ++ true::w9
theorem g29 : Builds 29 2 w29 :=
  branch (p:=18) (t:=9) (by decide) rfl rfl g18 (g9.allow (by decide))
def w30 : Tape := w22 ++ true::w4
theorem g30 : Builds 30 2 w30 :=
  branch (p:=22) (t:=4) (by decide) rfl rfl g22 (g4.allow (by decide))
def w31 : Tape := w7 ++ true::w2
theorem g31 : Builds 31 2 w31 :=
  branch (p:=7) (t:=2) (by decide) rfl rfl g7 (g2.allow (by decide))
def w32 : Tape := w10 ++ true::w31
theorem g32 : Builds 32 2 w32 :=
  branch (p:=10) (t:=31) (by decide) rfl rfl g10 (g31.allow (by decide))
def w33 : Tape := w2 ++ true::w24
theorem g33 : Builds 33 1 w33 :=
  branch (p:=2) (t:=24) (by decide) rfl rfl g2 (g24.allow (by decide))
def w34 : Tape := w19 ++ true::w12
theorem g34 : Builds 34 2 w34 :=
  branch (p:=19) (t:=12) (by decide) rfl rfl g19 (g12.allow (by decide))
def w35 : Tape := w15 ++ true::w15
theorem g35 : Builds 35 2 w35 :=
  branch (p:=15) (t:=15) (by decide) rfl rfl g15 (g15.allow (by decide))
def w36 : Tape := w13 ++ true::w24
theorem g36 : Builds 36 2 w36 :=
  branch (p:=13) (t:=24) (by decide) rfl rfl g13 (g24.allow (by decide))
def w37 : Tape := w15 ++ true::w24
theorem g37 : Builds 37 2 w37 :=
  branch (p:=15) (t:=24) (by decide) rfl rfl g15 (g24.allow (by decide))
def w38 : Tape := w13 ++ true::w36
theorem g38 : Builds 38 2 w38 :=
  branch (p:=13) (t:=36) (by decide) rfl rfl g13 (g36.allow (by decide))
def w39 : Tape := w8 ++ true::w28
theorem g39 : Builds 39 2 w39 :=
  branch (p:=8) (t:=28) (by decide) rfl rfl g8 (g28.allow (by decide))
def w40 : Tape := w9 ++ true::w39
theorem g40 : Builds 40 2 w40 :=
  branch (p:=9) (t:=39) (by decide) rfl rfl g9 (g39.allow (by decide))
def w41 : Tape := w25 ++ true::w33
theorem g41 : Builds 41 3 w41 :=
  branch (p:=25) (t:=33) (by decide) rfl rfl g25 (g33.allow (by decide))
def w42 : Tape := w38 ++ true::w12
theorem g42 : Builds 42 3 w42 :=
  branch (p:=38) (t:=12) (by decide) rfl rfl g38 (g12.allow (by decide))
def w43 : Tape := w35 ++ true::w35
theorem g43 : Builds 43 3 w43 :=
  branch (p:=35) (t:=35) (by decide) rfl rfl g35 (g35.allow (by decide))
def w44 : Tape := w25 ++ true::w38
theorem g44 : Builds 44 3 w44 :=
  branch (p:=25) (t:=38) (by decide) rfl rfl g25 (g38.allow (by decide))
def w45 : Tape := w13 ++ true::w44
theorem g45 : Builds 45 2 w45 :=
  branch (p:=13) (t:=44) (by decide) rfl rfl g13 (g44.allow (by decide))
def w46 : Tape := w11 ++ true::w40
theorem g46 : Builds 46 2 w46 :=
  branch (p:=11) (t:=40) (by decide) rfl rfl g11 (g40.allow (by decide))
def w47 : Tape := w13 ++ true::w46
theorem g47 : Builds 47 2 w47 :=
  branch (p:=13) (t:=46) (by decide) rfl rfl g13 (g46.allow (by decide))
def w48 : Tape := w16 ++ true::w47
theorem g48 : Builds 48 2 w48 :=
  branch (p:=16) (t:=47) (by decide) rfl rfl g16 (g47.allow (by decide))
def w49 : Tape := w16 ++ true::w45
theorem g49 : Builds 49 2 w49 :=
  branch (p:=16) (t:=45) (by decide) rfl rfl g16 (g45.allow (by decide))
def w50 : Tape := w49 ++ true::w37
theorem g50 : Builds 50 3 w50 :=
  branch (p:=49) (t:=37) (by decide) rfl rfl g49 (g37.allow (by decide))
def w51 : Tape := w37 ++ true::w29
theorem g51 : Builds 51 3 w51 :=
  branch (p:=37) (t:=29) (by decide) rfl rfl g37 (g29.allow (by decide))
def w52 : Tape := w32 ++ true::w51
theorem g52 : Builds 52 3 w52 :=
  branch (p:=32) (t:=51) (by decide) rfl rfl g32 (g51.allow (by decide))
def w53 : Tape := w16 ++ true::w52
theorem g53 : Builds 53 2 w53 :=
  branch (p:=16) (t:=52) (by decide) rfl rfl g16 (g52.allow (by decide))
def w54 : Tape := w28 ++ true::w53
theorem g54 : Builds 54 3 w54 :=
  branch (p:=28) (t:=53) (by decide) rfl rfl g28 (g53.allow (by decide))
def w55 : Tape := w4 ++ true::w54
theorem g55 : Builds 55 1 w55 :=
  branch (p:=4) (t:=54) (by decide) rfl rfl g4 (g54.allow (by decide))
def w56 : Tape := w55 ++ true::w25
theorem g56 : Builds 56 2 w56 :=
  branch (p:=55) (t:=25) (by decide) rfl rfl g55 (g25.allow (by decide))
def w57 : Tape := w2 ++ true::w56
theorem g57 : Builds 57 1 w57 :=
  branch (p:=2) (t:=56) (by decide) rfl rfl g2 (g56.allow (by decide))
def w58 : Tape := w19 ++ true::w18
theorem g58 : Builds 58 2 w58 :=
  branch (p:=19) (t:=18) (by decide) rfl rfl g19 (g18.allow (by decide))
def w59 : Tape := w54 ++ true::w58
theorem g59 : Builds 59 4 w59 :=
  branch (p:=54) (t:=58) (by decide) rfl rfl g54 (g58.allow (by decide))
def w60 : Tape := w15 ++ true::w59
theorem g60 : Builds 60 2 w60 :=
  branch (p:=15) (t:=59) (by decide) rfl rfl g15 (g59.allow (by decide))
def w61 : Tape := w28 ++ true::w60
theorem g61 : Builds 61 3 w61 :=
  branch (p:=28) (t:=60) (by decide) rfl rfl g28 (g60.allow (by decide))
def w62 : Tape := w30 ++ true::w61
theorem g62 : Builds 62 3 w62 :=
  branch (p:=30) (t:=61) (by decide) rfl rfl g30 (g61.allow (by decide))
def w63 : Tape := w6 ++ true::w61
theorem g63 : Builds 63 2 w63 :=
  branch (p:=6) (t:=61) (by decide) rfl rfl g6 (g61.allow (by decide))
def w64 : Tape := w48 ++ true::w63
theorem g64 : Builds 64 3 w64 :=
  branch (p:=48) (t:=63) (by decide) rfl rfl g48 (g63.allow (by decide))
def w65 : Tape := w2 ++ true::w5
theorem g65 : Builds 65 1 w65 :=
  branch (p:=2) (t:=5) (by decide) rfl rfl g2 (g5.allow (by decide))
def w66 : Tape := w43 ++ true::w65
theorem g66 : Builds 66 4 w66 :=
  branch (p:=43) (t:=65) (by decide) rfl rfl g43 (g65.allow (by decide))
def w67 : Tape := w8 ++ true::w66
theorem g67 : Builds 67 2 w67 :=
  branch (p:=8) (t:=66) (by decide) rfl rfl g8 (g66.allow (by decide))
def w68 : Tape := w38 ++ true::w67
theorem g68 : Builds 68 3 w68 :=
  branch (p:=38) (t:=67) (by decide) rfl rfl g38 (g67.allow (by decide))
def w69 : Tape := w11 ++ true::w68
theorem g69 : Builds 69 2 w69 :=
  branch (p:=11) (t:=68) (by decide) rfl rfl g11 (g68.allow (by decide))
def w70 : Tape := w4 ++ true::w69
theorem g70 : Builds 70 1 w70 :=
  branch (p:=4) (t:=69) (by decide) rfl rfl g4 (g69.allow (by decide))
def w71 : Tape := w11 ++ true::w70
theorem g71 : Builds 71 2 w71 :=
  branch (p:=11) (t:=70) (by decide) rfl rfl g11 (g70.allow (by decide))
def w72 : Tape := w37 ++ true::w71
theorem g72 : Builds 72 3 w72 :=
  branch (p:=37) (t:=71) (by decide) rfl rfl g37 (g71.allow (by decide))
def w73 : Tape := w19 ++ true::w72
theorem g73 : Builds 73 2 w73 :=
  branch (p:=19) (t:=72) (by decide) rfl rfl g19 (g72.allow (by decide))
def w74 : Tape := w44 ++ true::w73
theorem g74 : Builds 74 4 w74 :=
  branch (p:=44) (t:=73) (by decide) rfl rfl g44 (g73.allow (by decide))
def w75 : Tape := w62 ++ true::w74
theorem g75 : Builds 75 4 w75 :=
  branch (p:=62) (t:=74) (by decide) rfl rfl g62 (g74.allow (by decide))
def w76 : Tape := w36 ++ true::w75
theorem g76 : Builds 76 3 w76 :=
  branch (p:=36) (t:=75) (by decide) rfl rfl g36 (g75.allow (by decide))
def w77 : Tape := w50 ++ true::w76
theorem g77 : Builds 77 4 w77 :=
  branch (p:=50) (t:=76) (by decide) rfl rfl g50 (g76.allow (by decide))
def w78 : Tape := w62 ++ true::w77
theorem g78 : Builds 78 4 w78 :=
  branch (p:=62) (t:=77) (by decide) rfl rfl g62 (g77.allow (by decide))
def w79 : Tape := w50 ++ true::w78
theorem g79 : Builds 79 4 w79 :=
  branch (p:=50) (t:=78) (by decide) rfl rfl g50 (g78.allow (by decide))
def w80 : Tape := w36 ++ true::w79
theorem g80 : Builds 80 3 w80 :=
  branch (p:=36) (t:=79) (by decide) rfl rfl g36 (g79.allow (by decide))
def w81 : Tape := w64 ++ true::w80
theorem g81 : Builds 81 4 w81 :=
  branch (p:=64) (t:=80) (by decide) rfl rfl g64 (g80.allow (by decide))
def w82 : Tape := w45 ++ true::w81
theorem g82 : Builds 82 3 w82 :=
  branch (p:=45) (t:=81) (by decide) rfl rfl g45 (g81.allow (by decide))
def w83 : Tape := w22 ++ true::w82
theorem g83 : Builds 83 2 w83 :=
  branch (p:=22) (t:=82) (by decide) rfl rfl g22 (g82.allow (by decide))
def w84 : Tape := w2 ++ true::w83
theorem g84 : Builds 84 1 w84 :=
  branch (p:=2) (t:=83) (by decide) rfl rfl g2 (g83.allow (by decide))
def w85 : Tape := w38 ++ true::w84
theorem g85 : Builds 85 3 w85 :=
  branch (p:=38) (t:=84) (by decide) rfl rfl g38 (g84.allow (by decide))
def w86 : Tape := w62 ++ true::w85
theorem g86 : Builds 86 4 w86 :=
  branch (p:=62) (t:=85) (by decide) rfl rfl g62 (g85.allow (by decide))
def w87 : Tape := w16 ++ true::w86
theorem g87 : Builds 87 2 w87 :=
  branch (p:=16) (t:=86) (by decide) rfl rfl g16 (g86.allow (by decide))
def w88 : Tape := w10 ++ true::w87
theorem g88 : Builds 88 2 w88 :=
  branch (p:=10) (t:=87) (by decide) rfl rfl g10 (g87.allow (by decide))
def w89 : Tape := w34 ++ true::w88
theorem g89 : Builds 89 3 w89 :=
  branch (p:=34) (t:=88) (by decide) rfl rfl g34 (g88.allow (by decide))
def w90 : Tape := w44 ++ true::w89
theorem g90 : Builds 90 4 w90 :=
  branch (p:=44) (t:=89) (by decide) rfl rfl g44 (g89.allow (by decide))
def w91 : Tape := w21 ++ true::w90
theorem g91 : Builds 91 3 w91 :=
  branch (p:=21) (t:=90) (by decide) rfl rfl g21 (g90.allow (by decide))
def w92 : Tape := w49 ++ true::w91
theorem g92 : Builds 92 3 w92 :=
  branch (p:=49) (t:=91) (by decide) rfl rfl g49 (g91.allow (by decide))
def w93 : Tape := w28 ++ true::w92
theorem g93 : Builds 93 3 w93 :=
  branch (p:=28) (t:=92) (by decide) rfl rfl g28 (g92.allow (by decide))
def w94 : Tape := w45 ++ true::w93
theorem g94 : Builds 94 3 w94 :=
  branch (p:=45) (t:=93) (by decide) rfl rfl g45 (g93.allow (by decide))
def w95 : Tape := w45 ++ true::w94
theorem g95 : Builds 95 3 w95 :=
  branch (p:=45) (t:=94) (by decide) rfl rfl g45 (g94.allow (by decide))
def w96 : Tape := w30 ++ true::w95
theorem g96 : Builds 96 3 w96 :=
  branch (p:=30) (t:=95) (by decide) rfl rfl g30 (g95.allow (by decide))
def w97 : Tape := w24 ++ true::w96
theorem g97 : Builds 97 2 w97 :=
  branch (p:=24) (t:=96) (by decide) rfl rfl g24 (g96.allow (by decide))
def w98 : Tape := w37 ++ true::w97
theorem g98 : Builds 98 3 w98 :=
  branch (p:=37) (t:=97) (by decide) rfl rfl g37 (g97.allow (by decide))
def w99 : Tape := w62 ++ true::w98
theorem g99 : Builds 99 4 w99 :=
  branch (p:=62) (t:=98) (by decide) rfl rfl g62 (g98.allow (by decide))
def w100 : Tape := w24 ++ true::w99
theorem g100 : Builds 100 2 w100 :=
  branch (p:=24) (t:=99) (by decide) rfl rfl g24 (g99.allow (by decide))
def w101 : Tape := w41 ++ true::w100
theorem g101 : Builds 101 4 w101 :=
  branch (p:=41) (t:=100) (by decide) rfl rfl g41 (g100.allow (by decide))
def w102 : Tape := w16 ++ true::w101
theorem g102 : Builds 102 2 w102 :=
  branch (p:=16) (t:=101) (by decide) rfl rfl g16 (g101.allow (by decide))
def w103 : Tape := w64 ++ true::w102
theorem g103 : Builds 103 4 w103 :=
  branch (p:=64) (t:=102) (by decide) rfl rfl g64 (g102.allow (by decide))
def w104 : Tape := w40 ++ true::w103
theorem g104 : Builds 104 3 w104 :=
  branch (p:=40) (t:=103) (by decide) rfl rfl g40 (g103.allow (by decide))
def w105 : Tape := w34 ++ true::w104
theorem g105 : Builds 105 3 w105 :=
  branch (p:=34) (t:=104) (by decide) rfl rfl g34 (g104.allow (by decide))
def w106 : Tape := w22 ++ true::w105
theorem g106 : Builds 106 2 w106 :=
  branch (p:=22) (t:=105) (by decide) rfl rfl g22 (g105.allow (by decide))
def w107 : Tape := w33 ++ true::w106
theorem g107 : Builds 107 2 w107 :=
  branch (p:=33) (t:=106) (by decide) rfl rfl g33 (g106.allow (by decide))
def w108 : Tape := w32 ++ true::w107
theorem g108 : Builds 108 3 w108 :=
  branch (p:=32) (t:=107) (by decide) rfl rfl g32 (g107.allow (by decide))
def w109 : Tape := w57 ++ true::w108
theorem g109 : Builds 109 2 w109 :=
  branch (p:=57) (t:=108) (by decide) rfl rfl g57 (g108.allow (by decide))
def w110 : Tape := w42 ++ true::w109
theorem g110 : Builds 110 4 w110 :=
  branch (p:=42) (t:=109) (by decide) rfl rfl g42 (g109.allow (by decide))
def w111 : Tape := w38 ++ true::w110
theorem g111 : Builds 111 3 w111 :=
  branch (p:=38) (t:=110) (by decide) rfl rfl g38 (g110.allow (by decide))
def w112 : Tape := w30 ++ true::w111
theorem g112 : Builds 112 3 w112 :=
  branch (p:=30) (t:=111) (by decide) rfl rfl g30 (g111.allow (by decide))
def w113 : Tape := w34 ++ true::w112
theorem g113 : Builds 113 3 w113 :=
  branch (p:=34) (t:=112) (by decide) rfl rfl g34 (g112.allow (by decide))
def w114 : Tape := w24 ++ true::w113
theorem g114 : Builds 114 2 w114 :=
  branch (p:=24) (t:=113) (by decide) rfl rfl g24 (g113.allow (by decide))
def w115 : Tape := w21 ++ true::w114
theorem g115 : Builds 115 3 w115 :=
  branch (p:=21) (t:=114) (by decide) rfl rfl g21 (g114.allow (by decide))
def w116 : Tape := w42 ++ true::w115
theorem g116 : Builds 116 4 w116 :=
  branch (p:=42) (t:=115) (by decide) rfl rfl g42 (g115.allow (by decide))
def w117 : Tape := w55 ++ true::w116
theorem g117 : Builds 117 2 w117 :=
  branch (p:=55) (t:=116) (by decide) rfl rfl g55 (g116.allow (by decide))
def w118 : Tape := w41 ++ true::w117
theorem g118 : Builds 118 4 w118 :=
  branch (p:=41) (t:=117) (by decide) rfl rfl g41 (g117.allow (by decide))
def w119 : Tape := w20 ++ true::w118
theorem g119 : Builds 119 3 w119 :=
  branch (p:=20) (t:=118) (by decide) rfl rfl g20 (g118.allow (by decide))
def w120 : Tape := w28 ++ true::w119
theorem g120 : Builds 120 3 w120 :=
  branch (p:=28) (t:=119) (by decide) rfl rfl g28 (g119.allow (by decide))
def w121 : Tape := w19 ++ true::w120
theorem g121 : Builds 121 2 w121 :=
  branch (p:=19) (t:=120) (by decide) rfl rfl g19 (g120.allow (by decide))
def w122 : Tape := w28 ++ true::w121
theorem g122 : Builds 122 3 w122 :=
  branch (p:=28) (t:=121) (by decide) rfl rfl g28 (g121.allow (by decide))
def w123 : Tape := w15 ++ true::w122
theorem g123 : Builds 123 2 w123 :=
  branch (p:=15) (t:=122) (by decide) rfl rfl g15 (g122.allow (by decide))
def w124 : Tape := w20 ++ true::w123
theorem g124 : Builds 124 3 w124 :=
  branch (p:=20) (t:=123) (by decide) rfl rfl g20 (g123.allow (by decide))
def w125 : Tape := w27 ++ true::w124
theorem g125 : Builds 125 2 w125 :=
  branch (p:=27) (t:=124) (by decide) rfl rfl g27 (g124.allow (by decide))
def w126 : Tape := w23 ++ true::w125
theorem g126 : Builds 126 3 w126 :=
  branch (p:=23) (t:=125) (by decide) rfl rfl g23 (g125.allow (by decide))
def w127 : Tape := w34 ++ true::w126
theorem g127 : Builds 127 3 w127 :=
  branch (p:=34) (t:=126) (by decide) rfl rfl g34 (g126.allow (by decide))
def w128 : Tape := w8 ++ true::w127
theorem g128 : Builds 128 2 w128 :=
  branch (p:=8) (t:=127) (by decide) rfl rfl g8 (g127.allow (by decide))
def w129 : Tape := w10 ++ true::w128
theorem g129 : Builds 129 2 w129 :=
  branch (p:=10) (t:=128) (by decide) rfl rfl g10 (g128.allow (by decide))
def w130 : Tape := w20 ++ true::w129
theorem g130 : Builds 130 3 w130 :=
  branch (p:=20) (t:=129) (by decide) rfl rfl g20 (g129.allow (by decide))
def w131 : Tape := w43 ++ true::w130
theorem g131 : Builds 131 4 w131 :=
  branch (p:=43) (t:=130) (by decide) rfl rfl g43 (g130.allow (by decide))
def w132 : Tape := w27 ++ true::w131
theorem g132 : Builds 132 2 w132 :=
  branch (p:=27) (t:=131) (by decide) rfl rfl g27 (g131.allow (by decide))

def emitted : Tape := false::w132

theorem fromBlank : Via blank ⟨157,0,paint emitted⟩ :=
  runWriter (g132.allow (by decide))

end BBZ.Printer
