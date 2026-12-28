import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t200 : tile 2 0 true true true = true := by decide +kernel
theorem t201 : tile 2 0 true true false = true := by decide +kernel
theorem t202 : tile 2 0 true false true = true := by decide +kernel
theorem t203 : tile 2 0 true false false = true := by decide +kernel
theorem t204 : tile 2 0 false true true = true := by decide +kernel
theorem t205 : tile 2 0 false true false = true := by decide +kernel
theorem t206 : tile 2 0 false false true = true := by decide +kernel
theorem t207 : tile 2 0 false false false = true := by decide +kernel
theorem block20 : block 2 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t200
  · exact t201
  · exact t202
  · exact t203
  · exact t204
  · exact t205
  · exact t206
  · exact t207
theorem t210 : tile 2 1 true true true = true := by decide +kernel
theorem t211 : tile 2 1 true true false = true := by decide +kernel
theorem t212 : tile 2 1 true false true = true := by decide +kernel
theorem t213 : tile 2 1 true false false = true := by decide +kernel
theorem t214 : tile 2 1 false true true = true := by decide +kernel
theorem t215 : tile 2 1 false true false = true := by decide +kernel
theorem t216 : tile 2 1 false false true = true := by decide +kernel
theorem t217 : tile 2 1 false false false = true := by decide +kernel
theorem block21 : block 2 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t210
  · exact t211
  · exact t212
  · exact t213
  · exact t214
  · exact t215
  · exact t216
  · exact t217
theorem t220 : tile 2 2 true true true = true := by decide +kernel
theorem t221 : tile 2 2 true true false = true := by decide +kernel
theorem t222 : tile 2 2 true false true = true := by decide +kernel
theorem t223 : tile 2 2 true false false = true := by decide +kernel
theorem t224 : tile 2 2 false true true = true := by decide +kernel
theorem t225 : tile 2 2 false true false = true := by decide +kernel
theorem t226 : tile 2 2 false false true = true := by decide +kernel
theorem t227 : tile 2 2 false false false = true := by decide +kernel
theorem block22 : block 2 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t220
  · exact t221
  · exact t222
  · exact t223
  · exact t224
  · exact t225
  · exact t226
  · exact t227
theorem t230 : tile 2 3 true true true = true := by decide +kernel
theorem t231 : tile 2 3 true true false = true := by decide +kernel
theorem t232 : tile 2 3 true false true = true := by decide +kernel
theorem t233 : tile 2 3 true false false = true := by decide +kernel
theorem t234 : tile 2 3 false true true = true := by decide +kernel
theorem t235 : tile 2 3 false true false = true := by decide +kernel
theorem t236 : tile 2 3 false false true = true := by decide +kernel
theorem t237 : tile 2 3 false false false = true := by decide +kernel
theorem block23 : block 2 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t230
  · exact t231
  · exact t232
  · exact t233
  · exact t234
  · exact t235
  · exact t236
  · exact t237
theorem t240 : tile 2 4 true true true = true := by decide +kernel
theorem t241 : tile 2 4 true true false = true := by decide +kernel
theorem t242 : tile 2 4 true false true = true := by decide +kernel
theorem t243 : tile 2 4 true false false = true := by decide +kernel
theorem t244 : tile 2 4 false true true = true := by decide +kernel
theorem t245 : tile 2 4 false true false = true := by decide +kernel
theorem t246 : tile 2 4 false false true = true := by decide +kernel
theorem t247 : tile 2 4 false false false = true := by decide +kernel
theorem block24 : block 2 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t240
  · exact t241
  · exact t242
  · exact t243
  · exact t244
  · exact t245
  · exact t246
  · exact t247
theorem t250 : tile 2 5 true true true = true := by decide +kernel
theorem t251 : tile 2 5 true true false = true := by decide +kernel
theorem t252 : tile 2 5 true false true = true := by decide +kernel
theorem t253 : tile 2 5 true false false = true := by decide +kernel
theorem t254 : tile 2 5 false true true = true := by decide +kernel
theorem t255 : tile 2 5 false true false = true := by decide +kernel
theorem t256 : tile 2 5 false false true = true := by decide +kernel
theorem t257 : tile 2 5 false false false = true := by decide +kernel
theorem block25 : block 2 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t250
  · exact t251
  · exact t252
  · exact t253
  · exact t254
  · exact t255
  · exact t256
  · exact t257
theorem t260 : tile 2 6 true true true = true := by decide +kernel
theorem t261 : tile 2 6 true true false = true := by decide +kernel
theorem t262 : tile 2 6 true false true = true := by decide +kernel
theorem t263 : tile 2 6 true false false = true := by decide +kernel
theorem t264 : tile 2 6 false true true = true := by decide +kernel
theorem t265 : tile 2 6 false true false = true := by decide +kernel
theorem t266 : tile 2 6 false false true = true := by decide +kernel
theorem t267 : tile 2 6 false false false = true := by decide +kernel
theorem block26 : block 2 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t260
  · exact t261
  · exact t262
  · exact t263
  · exact t264
  · exact t265
  · exact t266
  · exact t267
theorem t270 : tile 2 7 true true true = true := by decide +kernel
theorem t271 : tile 2 7 true true false = true := by decide +kernel
theorem t272 : tile 2 7 true false true = true := by decide +kernel
theorem t273 : tile 2 7 true false false = true := by decide +kernel
theorem t274 : tile 2 7 false true true = true := by decide +kernel
theorem t275 : tile 2 7 false true false = true := by decide +kernel
theorem t276 : tile 2 7 false false true = true := by decide +kernel
theorem t277 : tile 2 7 false false false = true := by decide +kernel
theorem block27 : block 2 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t270
  · exact t271
  · exact t272
  · exact t273
  · exact t274
  · exact t275
  · exact t276
  · exact t277
theorem t280 : tile 2 8 true true true = true := by decide +kernel
theorem t281 : tile 2 8 true true false = true := by decide +kernel
theorem t282 : tile 2 8 true false true = true := by decide +kernel
theorem t283 : tile 2 8 true false false = true := by decide +kernel
theorem t284 : tile 2 8 false true true = true := by decide +kernel
theorem t285 : tile 2 8 false true false = true := by decide +kernel
theorem t286 : tile 2 8 false false true = true := by decide +kernel
theorem t287 : tile 2 8 false false false = true := by decide +kernel
theorem block28 : block 2 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t280
  · exact t281
  · exact t282
  · exact t283
  · exact t284
  · exact t285
  · exact t286
  · exact t287
theorem strip2 : strip 2 = true := by
  unfold strip
  apply nine
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
end Ant
