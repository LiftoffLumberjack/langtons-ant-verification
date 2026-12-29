import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t100 : tile 1 0 true true true = true := by decide +kernel
theorem t101 : tile 1 0 true true false = true := by decide +kernel
theorem t102 : tile 1 0 true false true = true := by decide +kernel
theorem t103 : tile 1 0 true false false = true := by decide +kernel
theorem t104 : tile 1 0 false true true = true := by decide +kernel
theorem t105 : tile 1 0 false true false = true := by decide +kernel
theorem t106 : tile 1 0 false false true = true := by decide +kernel
theorem t107 : tile 1 0 false false false = true := by decide +kernel
theorem block10 : block 1 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t100
  · exact t101
  · exact t102
  · exact t103
  · exact t104
  · exact t105
  · exact t106
  · exact t107
theorem t110 : tile 1 1 true true true = true := by decide +kernel
theorem t111 : tile 1 1 true true false = true := by decide +kernel
theorem t112 : tile 1 1 true false true = true := by decide +kernel
theorem t113 : tile 1 1 true false false = true := by decide +kernel
theorem t114 : tile 1 1 false true true = true := by decide +kernel
theorem t115 : tile 1 1 false true false = true := by decide +kernel
theorem t116 : tile 1 1 false false true = true := by decide +kernel
theorem t117 : tile 1 1 false false false = true := by decide +kernel
theorem block11 : block 1 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t110
  · exact t111
  · exact t112
  · exact t113
  · exact t114
  · exact t115
  · exact t116
  · exact t117
theorem t120 : tile 1 2 true true true = true := by decide +kernel
theorem t121 : tile 1 2 true true false = true := by decide +kernel
theorem t122 : tile 1 2 true false true = true := by decide +kernel
theorem t123 : tile 1 2 true false false = true := by decide +kernel
theorem t124 : tile 1 2 false true true = true := by decide +kernel
theorem t125 : tile 1 2 false true false = true := by decide +kernel
theorem t126 : tile 1 2 false false true = true := by decide +kernel
theorem t127 : tile 1 2 false false false = true := by decide +kernel
theorem block12 : block 1 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t120
  · exact t121
  · exact t122
  · exact t123
  · exact t124
  · exact t125
  · exact t126
  · exact t127
theorem t130 : tile 1 3 true true true = true := by decide +kernel
theorem t131 : tile 1 3 true true false = true := by decide +kernel
theorem t132 : tile 1 3 true false true = true := by decide +kernel
theorem t133 : tile 1 3 true false false = true := by decide +kernel
theorem t134 : tile 1 3 false true true = true := by decide +kernel
theorem t135 : tile 1 3 false true false = true := by decide +kernel
theorem t136 : tile 1 3 false false true = true := by decide +kernel
theorem t137 : tile 1 3 false false false = true := by decide +kernel
theorem block13 : block 1 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t130
  · exact t131
  · exact t132
  · exact t133
  · exact t134
  · exact t135
  · exact t136
  · exact t137
theorem t140 : tile 1 4 true true true = true := by decide +kernel
theorem t141 : tile 1 4 true true false = true := by decide +kernel
theorem t142 : tile 1 4 true false true = true := by decide +kernel
theorem t143 : tile 1 4 true false false = true := by decide +kernel
theorem t144 : tile 1 4 false true true = true := by decide +kernel
theorem t145 : tile 1 4 false true false = true := by decide +kernel
theorem t146 : tile 1 4 false false true = true := by decide +kernel
theorem t147 : tile 1 4 false false false = true := by decide +kernel
theorem block14 : block 1 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t140
  · exact t141
  · exact t142
  · exact t143
  · exact t144
  · exact t145
  · exact t146
  · exact t147
theorem t150 : tile 1 5 true true true = true := by decide +kernel
theorem t151 : tile 1 5 true true false = true := by decide +kernel
theorem t152 : tile 1 5 true false true = true := by decide +kernel
theorem t153 : tile 1 5 true false false = true := by decide +kernel
theorem t154 : tile 1 5 false true true = true := by decide +kernel
theorem t155 : tile 1 5 false true false = true := by decide +kernel
theorem t156 : tile 1 5 false false true = true := by decide +kernel
theorem t157 : tile 1 5 false false false = true := by decide +kernel
theorem block15 : block 1 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t150
  · exact t151
  · exact t152
  · exact t153
  · exact t154
  · exact t155
  · exact t156
  · exact t157
theorem t160 : tile 1 6 true true true = true := by decide +kernel
theorem t161 : tile 1 6 true true false = true := by decide +kernel
theorem t162 : tile 1 6 true false true = true := by decide +kernel
theorem t163 : tile 1 6 true false false = true := by decide +kernel
theorem t164 : tile 1 6 false true true = true := by decide +kernel
theorem t165 : tile 1 6 false true false = true := by decide +kernel
theorem t166 : tile 1 6 false false true = true := by decide +kernel
theorem t167 : tile 1 6 false false false = true := by decide +kernel
theorem block16 : block 1 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t160
  · exact t161
  · exact t162
  · exact t163
  · exact t164
  · exact t165
  · exact t166
  · exact t167
theorem t170 : tile 1 7 true true true = true := by decide +kernel
theorem t171 : tile 1 7 true true false = true := by decide +kernel
theorem t172 : tile 1 7 true false true = true := by decide +kernel
theorem t173 : tile 1 7 true false false = true := by decide +kernel
theorem t174 : tile 1 7 false true true = true := by decide +kernel
theorem t175 : tile 1 7 false true false = true := by decide +kernel
theorem t176 : tile 1 7 false false true = true := by decide +kernel
theorem t177 : tile 1 7 false false false = true := by decide +kernel
theorem block17 : block 1 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t170
  · exact t171
  · exact t172
  · exact t173
  · exact t174
  · exact t175
  · exact t176
  · exact t177
theorem t180 : tile 1 8 true true true = true := by decide +kernel
theorem t181 : tile 1 8 true true false = true := by decide +kernel
theorem t182 : tile 1 8 true false true = true := by decide +kernel
theorem t183 : tile 1 8 true false false = true := by decide +kernel
theorem t184 : tile 1 8 false true true = true := by decide +kernel
theorem t185 : tile 1 8 false true false = true := by decide +kernel
theorem t186 : tile 1 8 false false true = true := by decide +kernel
theorem t187 : tile 1 8 false false false = true := by decide +kernel
theorem block18 : block 1 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t180
  · exact t181
  · exact t182
  · exact t183
  · exact t184
  · exact t185
  · exact t186
  · exact t187
theorem strip1 : strip 1 = true := by
  unfold strip
  apply nine
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
end Ant
