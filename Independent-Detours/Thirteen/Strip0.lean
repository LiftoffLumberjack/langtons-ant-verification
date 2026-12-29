import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t000 : tile 0 0 true true true = true := by decide +kernel
theorem t001 : tile 0 0 true true false = true := by decide +kernel
theorem t002 : tile 0 0 true false true = true := by decide +kernel
theorem t003 : tile 0 0 true false false = true := by decide +kernel
theorem t004 : tile 0 0 false true true = true := by decide +kernel
theorem t005 : tile 0 0 false true false = true := by decide +kernel
theorem t006 : tile 0 0 false false true = true := by decide +kernel
theorem t007 : tile 0 0 false false false = true := by decide +kernel
theorem block00 : block 0 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t000
  · exact t001
  · exact t002
  · exact t003
  · exact t004
  · exact t005
  · exact t006
  · exact t007
theorem t010 : tile 0 1 true true true = true := by decide +kernel
theorem t011 : tile 0 1 true true false = true := by decide +kernel
theorem t012 : tile 0 1 true false true = true := by decide +kernel
theorem t013 : tile 0 1 true false false = true := by decide +kernel
theorem t014 : tile 0 1 false true true = true := by decide +kernel
theorem t015 : tile 0 1 false true false = true := by decide +kernel
theorem t016 : tile 0 1 false false true = true := by decide +kernel
theorem t017 : tile 0 1 false false false = true := by decide +kernel
theorem block01 : block 0 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t010
  · exact t011
  · exact t012
  · exact t013
  · exact t014
  · exact t015
  · exact t016
  · exact t017
theorem t020 : tile 0 2 true true true = true := by decide +kernel
theorem t021 : tile 0 2 true true false = true := by decide +kernel
theorem t022 : tile 0 2 true false true = true := by decide +kernel
theorem t023 : tile 0 2 true false false = true := by decide +kernel
theorem t024 : tile 0 2 false true true = true := by decide +kernel
theorem t025 : tile 0 2 false true false = true := by decide +kernel
theorem t026 : tile 0 2 false false true = true := by decide +kernel
theorem t027 : tile 0 2 false false false = true := by decide +kernel
theorem block02 : block 0 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t020
  · exact t021
  · exact t022
  · exact t023
  · exact t024
  · exact t025
  · exact t026
  · exact t027
theorem t030 : tile 0 3 true true true = true := by decide +kernel
theorem t031 : tile 0 3 true true false = true := by decide +kernel
theorem t032 : tile 0 3 true false true = true := by decide +kernel
theorem t033 : tile 0 3 true false false = true := by decide +kernel
theorem t034 : tile 0 3 false true true = true := by decide +kernel
theorem t035 : tile 0 3 false true false = true := by decide +kernel
theorem t036 : tile 0 3 false false true = true := by decide +kernel
theorem t037 : tile 0 3 false false false = true := by decide +kernel
theorem block03 : block 0 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t030
  · exact t031
  · exact t032
  · exact t033
  · exact t034
  · exact t035
  · exact t036
  · exact t037
theorem t040 : tile 0 4 true true true = true := by decide +kernel
theorem t041 : tile 0 4 true true false = true := by decide +kernel
theorem t042 : tile 0 4 true false true = true := by decide +kernel
theorem t043 : tile 0 4 true false false = true := by decide +kernel
theorem t044 : tile 0 4 false true true = true := by decide +kernel
theorem t045 : tile 0 4 false true false = true := by decide +kernel
theorem t046 : tile 0 4 false false true = true := by decide +kernel
theorem t047 : tile 0 4 false false false = true := by decide +kernel
theorem block04 : block 0 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t040
  · exact t041
  · exact t042
  · exact t043
  · exact t044
  · exact t045
  · exact t046
  · exact t047
theorem t050 : tile 0 5 true true true = true := by decide +kernel
theorem t051 : tile 0 5 true true false = true := by decide +kernel
theorem t052 : tile 0 5 true false true = true := by decide +kernel
theorem t053 : tile 0 5 true false false = true := by decide +kernel
theorem t054 : tile 0 5 false true true = true := by decide +kernel
theorem t055 : tile 0 5 false true false = true := by decide +kernel
theorem t056 : tile 0 5 false false true = true := by decide +kernel
theorem t057 : tile 0 5 false false false = true := by decide +kernel
theorem block05 : block 0 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t050
  · exact t051
  · exact t052
  · exact t053
  · exact t054
  · exact t055
  · exact t056
  · exact t057
theorem t060 : tile 0 6 true true true = true := by decide +kernel
theorem t061 : tile 0 6 true true false = true := by decide +kernel
theorem t062 : tile 0 6 true false true = true := by decide +kernel
theorem t063 : tile 0 6 true false false = true := by decide +kernel
theorem t064 : tile 0 6 false true true = true := by decide +kernel
theorem t065 : tile 0 6 false true false = true := by decide +kernel
theorem t066 : tile 0 6 false false true = true := by decide +kernel
theorem t067 : tile 0 6 false false false = true := by decide +kernel
theorem block06 : block 0 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t060
  · exact t061
  · exact t062
  · exact t063
  · exact t064
  · exact t065
  · exact t066
  · exact t067
theorem t070 : tile 0 7 true true true = true := by decide +kernel
theorem t071 : tile 0 7 true true false = true := by decide +kernel
theorem t072 : tile 0 7 true false true = true := by decide +kernel
theorem t073 : tile 0 7 true false false = true := by decide +kernel
theorem t074 : tile 0 7 false true true = true := by decide +kernel
theorem t075 : tile 0 7 false true false = true := by decide +kernel
theorem t076 : tile 0 7 false false true = true := by decide +kernel
theorem t077 : tile 0 7 false false false = true := by decide +kernel
theorem block07 : block 0 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t070
  · exact t071
  · exact t072
  · exact t073
  · exact t074
  · exact t075
  · exact t076
  · exact t077
theorem t080 : tile 0 8 true true true = true := by decide +kernel
theorem t081 : tile 0 8 true true false = true := by decide +kernel
theorem t082 : tile 0 8 true false true = true := by decide +kernel
theorem t083 : tile 0 8 true false false = true := by decide +kernel
theorem t084 : tile 0 8 false true true = true := by decide +kernel
theorem t085 : tile 0 8 false true false = true := by decide +kernel
theorem t086 : tile 0 8 false false true = true := by decide +kernel
theorem t087 : tile 0 8 false false false = true := by decide +kernel
theorem block08 : block 0 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t080
  · exact t081
  · exact t082
  · exact t083
  · exact t084
  · exact t085
  · exact t086
  · exact t087
theorem strip0 : strip 0 = true := by
  unfold strip
  apply nine
  · exact block00
  · exact block01
  · exact block02
  · exact block03
  · exact block04
  · exact block05
  · exact block06
  · exact block07
  · exact block08
end Ant
