import Binary

/-! The 208-state machine in the same row order as machine.tm. -/
set_option autoImplicit false
namespace BBZ.Binary
def left (b q : Nat) := 4*q+b
def right (b q : Nat) := 4*q+2+b
def halt := 208

def table : List (Nat × Nat) := [
  (right 1 134, right 0 1), -- 0
  (right 1 139, right 0 1), -- 1
  (right 1 134, left 1 1), -- 2
  (right 1 134, left 1 2), -- 3
  (right 1 134, left 1 3), -- 4
  (left 0 1, left 1 1), -- 5
  (left 0 4, left 1 4), -- 6
  (left 0 3, left 1 4), -- 7
  (left 0 3, left 1 3), -- 8
  (left 0 3, left 1 2), -- 9
  (left 0 2, left 1 3), -- 10
  (left 0 2, left 1 2), -- 11
  (left 0 0, left 1 2), -- 12
  (left 0 0, left 1 0), -- 13
  (left 0 4, left 1 6), -- 14
  (left 0 4, left 1 12), -- 15
  (left 0 4, left 1 13), -- 16
  (left 0 3, left 1 6), -- 17
  (left 0 3, left 1 12), -- 18
  (left 0 0, left 1 12), -- 19
  (left 0 14, left 1 2), -- 20
  (left 0 14, left 1 0), -- 21
  (left 0 2, left 1 14), -- 22
  (left 0 12, left 1 8), -- 23
  (left 0 0, left 1 19), -- 24
  (left 0 13, left 1 13), -- 25
  (left 0 7, left 1 7), -- 26
  (left 0 3, left 1 26), -- 27
  (left 0 8, left 1 17), -- 28
  (left 0 18, left 1 9), -- 29
  (left 0 22, left 1 4), -- 30
  (left 0 7, left 1 2), -- 31
  (left 0 10, left 1 31), -- 32
  (left 0 2, left 1 24), -- 33
  (left 0 19, left 1 12), -- 34
  (left 0 15, left 1 15), -- 35
  (left 0 13, left 1 24), -- 36
  (left 0 15, left 1 24), -- 37
  (left 0 13, left 1 36), -- 38
  (left 0 8, left 1 28), -- 39
  (left 0 9, left 1 39), -- 40
  (left 0 25, left 1 33), -- 41
  (left 0 38, left 1 12), -- 42
  (left 0 35, left 1 35), -- 43
  (left 0 25, left 1 38), -- 44
  (left 0 13, left 1 44), -- 45
  (left 0 11, left 1 40), -- 46
  (left 0 13, left 1 46), -- 47
  (left 0 16, left 1 47), -- 48
  (left 0 16, left 1 45), -- 49
  (left 0 49, left 1 37), -- 50
  (left 0 37, left 1 29), -- 51
  (left 0 32, left 1 51), -- 52
  (left 0 16, left 1 52), -- 53
  (left 0 28, left 1 53), -- 54
  (left 0 4, left 1 54), -- 55
  (left 0 55, left 1 25), -- 56
  (left 0 2, left 1 56), -- 57
  (left 0 19, left 1 18), -- 58
  (left 0 54, left 1 58), -- 59
  (left 0 15, left 1 59), -- 60
  (left 0 28, left 1 60), -- 61
  (left 0 30, left 1 61), -- 62
  (left 0 6, left 1 61), -- 63
  (left 0 48, left 1 63), -- 64
  (left 0 2, left 1 5), -- 65
  (left 0 43, left 1 65), -- 66
  (left 0 8, left 1 66), -- 67
  (left 0 38, left 1 67), -- 68
  (left 0 11, left 1 68), -- 69
  (left 0 4, left 1 69), -- 70
  (left 0 11, left 1 70), -- 71
  (left 0 37, left 1 71), -- 72
  (left 0 19, left 1 72), -- 73
  (left 0 44, left 1 73), -- 74
  (left 0 62, left 1 74), -- 75
  (left 0 36, left 1 75), -- 76
  (left 0 50, left 1 76), -- 77
  (left 0 62, left 1 77), -- 78
  (left 0 50, left 1 78), -- 79
  (left 0 36, left 1 79), -- 80
  (left 0 64, left 1 80), -- 81
  (left 0 45, left 1 81), -- 82
  (left 0 22, left 1 82), -- 83
  (left 0 2, left 1 83), -- 84
  (left 0 38, left 1 84), -- 85
  (left 0 62, left 1 85), -- 86
  (left 0 16, left 1 86), -- 87
  (left 0 10, left 1 87), -- 88
  (left 0 34, left 1 88), -- 89
  (left 0 44, left 1 89), -- 90
  (left 0 21, left 1 90), -- 91
  (left 0 49, left 1 91), -- 92
  (left 0 28, left 1 92), -- 93
  (left 0 45, left 1 93), -- 94
  (left 0 45, left 1 94), -- 95
  (left 0 30, left 1 95), -- 96
  (left 0 24, left 1 96), -- 97
  (left 0 37, left 1 97), -- 98
  (left 0 62, left 1 98), -- 99
  (left 0 24, left 1 99), -- 100
  (left 0 41, left 1 100), -- 101
  (left 0 16, left 1 101), -- 102
  (left 0 64, left 1 102), -- 103
  (left 0 40, left 1 103), -- 104
  (left 0 34, left 1 104), -- 105
  (left 0 22, left 1 105), -- 106
  (left 0 33, left 1 106), -- 107
  (left 0 32, left 1 107), -- 108
  (left 0 57, left 1 108), -- 109
  (left 0 42, left 1 109), -- 110
  (left 0 38, left 1 110), -- 111
  (left 0 30, left 1 111), -- 112
  (left 0 34, left 1 112), -- 113
  (left 0 24, left 1 113), -- 114
  (left 0 21, left 1 114), -- 115
  (left 0 42, left 1 115), -- 116
  (left 0 55, left 1 116), -- 117
  (left 0 41, left 1 117), -- 118
  (left 0 20, left 1 118), -- 119
  (left 0 28, left 1 119), -- 120
  (left 0 19, left 1 120), -- 121
  (left 0 28, left 1 121), -- 122
  (left 0 15, left 1 122), -- 123
  (left 0 20, left 1 123), -- 124
  (left 0 27, left 1 124), -- 125
  (left 0 23, left 1 125), -- 126
  (left 0 34, left 1 126), -- 127
  (left 0 8, left 1 127), -- 128
  (left 0 10, left 1 128), -- 129
  (left 0 20, left 1 129), -- 130
  (left 0 43, left 1 130), -- 131
  (left 0 27, left 1 131), -- 132
  (left 0 205, left 1 170), -- 133
  (right 0 158, right 1 134), -- 134
  (right 0 155, right 0 196), -- 135
  (left 0 160, left 1 153), -- 136
  (right 0 200, right 1 134), -- 137
  (right 0 204, right 1 174), -- 138
  (right 0 175, right 1 139), -- 139
  (left 1 176, left 1 160), -- 140
  (left 0 152, left 0 173), -- 141
  (right 0 146, right 1 139), -- 142
  (left 0 193, right 0 191), -- 143
  (right 0 147, right 1 147), -- 144
  (left 1 195, left 0 197), -- 145
  (right 0 154, left 1 153), -- 146
  (right 1 198, right 1 144), -- 147
  (left 0 154, right 0 143), -- 148
  (left 1 170, right 0 183), -- 149
  (left 0 190, right 1 165), -- 150
  (right 1 150, right 1 172), -- 151
  (left 0 180, left 1 185), -- 152
  (left 0 136, left 1 136), -- 153
  (right 0 155, right 1 206), -- 154
  (right 0 189, right 1 151), -- 155
  (left 1 152, left 1 173), -- 156
  (right 1 halt, right 0 163), -- 157
  (right 0 137, right 1 134), -- 158
  (right 0 142, right 1 139), -- 159
  (left 0 140, left 0 156), -- 160
  (right 0 159, right 1 139), -- 161
  (left 1 183, left 1 164), -- 162
  (right 0 143, right 0 168), -- 163
  (right 1 187, left 1 181), -- 164
  (left 1 179, right 0 194), -- 165
  (left 0 150, right 1 148), -- 166
  (left 0 195, left 0 203), -- 167
  (right 0 157, right 0 168), -- 168
  (right 1 207, right 1 182), -- 169
  (left 0 173, left 1 133), -- 170
  (left 0 193, right 1 191), -- 171
  (right 0 151, right 1 151), -- 172
  (left 1 140, left 1 156), -- 173
  (right 0 138, right 1 138), -- 174
  (right 0 161, left 1 161), -- 175
  (left 0 188, left 0 177), -- 176
  (right 1 193, right 0 182), -- 177
  (left 1 195, left 0 166), -- 178
  (left 1 203, right 1 191), -- 179
  (right 0 168, left 1 152), -- 180
  (right 0 148, left 0 183), -- 181
  (right 0 169, right 1 169), -- 182
  (right 0 182, right 1 149), -- 183
  (right 0 144, right 1 134), -- 184
  (right 0 172, left 1 152), -- 185
  (right 1 147, right 0 199), -- 186
  (right 0 165, right 0 171), -- 187
  (right 0 174, right 1 172), -- 188
  (left 0 151, right 0 178), -- 189
  (right 0 151, left 0 192), -- 190
  (right 0 186, right 0 187), -- 191
  (right 1 149, left 0 141), -- 192
  (right 1 138, right 1 189), -- 193
  (right 1 165, left 1 201), -- 194
  (left 0 162, left 1 167), -- 195
  (right 1 135, right 1 135), -- 196
  (left 1 153, right 0 149), -- 197
  (left 0 170, left 0 156), -- 198
  (right 1 186, left 1 177), -- 199
  (right 0 184, left 1 158), -- 200
  (left 0 167, left 0 145), -- 201
  (left 0 202, left 1 132), -- 202
  (right 1 143, right 1 145), -- 203
  (right 1 135, right 1 166), -- 204
  (left 0 202, left 1 133), -- 205
  (right 0 154, right 1 154), -- 206
  (left 0 177, left 0 201)] -- 207

/-- Cached numeral to avoid reducing the list at each transition. -/
def code : Nat :=
  0xc92c49ae6a85728a6e1f91e3f847289129c9e6e2b16eb9c2a895a6587e1fa7688c9697bde2b8d257bbaeac025eb2a5cacebaaba96c7a4f986b286e4295edaa9ea6b7252986a2bff2da630db6b07b12f0a16868ae2a9c63197e5ebff04856b4b6f3fa8a76cb30c94e58c2acdb56efa8a3ea46dd8be7e9c2308be3a86e26a3b43ad66197ef6cee6e88620b96d0ace5ba5ef8b7aa98fa6890f1b9966ac530d93e4ebfb048be4aad260a06c18bebeaef3286f2299680c4a6e86e7aaa7348346c824ac81450804287f4207e4887d45c7c46c7b4507a43c794707844c7747076450754a4744dc734a87245471460704886f4786e4986d4a86c4e46b4806a4846945868488674a06650065440644a463460624f861494604605f4785e4b45d4b45c4705b4c45a454594b0584885742856440554f8544985340852458514b4505004f4904e4c84d4f84c4c84b4904a4f8494b04844c474944642c454104442c4349842420414ac054083f4c03d4183d4783c4703b43c3a4d81244c38408194dc364103547034440334801d494254c42d4402f4402e4342842c2c434264642348c0c49821464274241c420244341843c184340f43c0c44c184081f4280241c0445809448114201a40c0741c0d43413400084300e40800438024380c4000c40c0640c0d4100c41006410004000240002408034080240c0340c0440c04410014040361b0261b0161b01a2f01a1b

def packRows (rows : List (Nat × Nat)) :=
  rows.foldr (fun ab t => ab.1+1024*(ab.2+1024*t)) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem code_checked : table.length = 208 ∧ packRows table = code := by
  exact ⟨rfl,rfl⟩

set_option exponentiation.threshold 4160 in
theorem code_fits : code < limit 208 := by decide

abbrev Travel := Trace 208 code
def Trip (a b : Cfg) := ∃ n, 0 < n ∧ Travel a b n
def Finish (a : Cfg) (d : Nat) := ∃ t, d < t ∧ Stops 208 code a t
variable {a b c : Cfg} {i j : Nat}

theorem Trip.trans (ab : Trip a b) (bc : Trip b c) : Trip a c := by
  obtain ⟨t,h,p⟩ := ab
  obtain ⟨u,_,q⟩ := bc
  exact ⟨_,by omega,p.chain q⟩

theorem Trip.one (l : a.q < 208) (e : tick 208 code a = b) : Trip a b :=
  ⟨1,by decide,Trace.one l e⟩

theorem Trip.finish (ab : Trip a b) (bc : Finish b j) (le : i ≤ j+1) : Finish a i := by
  obtain ⟨t,h,p⟩ := ab
  obtain ⟨u,k,c,q,l⟩ := bc
  exact ⟨t+u,by omega,c,p.chain q,l⟩

theorem Trip.endHere (ab : Trip a b) (bc : Finish b i) : Finish a i :=
  ab.finish bc (Nat.le_succ _)

theorem Trip.ends (ab : Trip a b) (bc : Finish b i) : Finish a (i+1) :=
  ab.finish bc (Nat.le_refl _)

theorem last_tick (live : a.q < 208) (dead : 208 ≤ (tick 208 code a).q) : Finish a 0 :=
  ⟨1,by decide,_,Trace.one live rfl,dead⟩

theorem finish_bb (h : Finish blank i) : i < BB 208 := by
  obtain ⟨_,t,m⟩ := h
  exact Nat.lt_of_lt_of_le t (BB_ge code_fits m)

end BBZ.Binary
