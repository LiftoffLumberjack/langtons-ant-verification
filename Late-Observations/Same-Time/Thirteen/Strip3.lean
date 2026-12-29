import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t300 : tile 3 0 true true true = true := by decide +kernel
theorem t301 : tile 3 0 true true false = true := by decide +kernel
theorem t302 : tile 3 0 true false true = true := by decide +kernel
theorem t303 : tile 3 0 true false false = true := by decide +kernel
theorem t304 : tile 3 0 false true true = true := by decide +kernel
theorem t305 : tile 3 0 false true false = true := by decide +kernel
theorem t306 : tile 3 0 false false true = true := by decide +kernel
theorem t307 : tile 3 0 false false false = true := by decide +kernel
theorem block30 : block 3 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t300
  · exact t301
  · exact t302
  · exact t303
  · exact t304
  · exact t305
  · exact t306
  · exact t307
theorem t310 : tile 3 1 true true true = true := by decide +kernel
theorem t311 : tile 3 1 true true false = true := by decide +kernel
theorem t312 : tile 3 1 true false true = true := by decide +kernel
theorem t313 : tile 3 1 true false false = true := by decide +kernel
theorem t314 : tile 3 1 false true true = true := by decide +kernel
theorem t315 : tile 3 1 false true false = true := by decide +kernel
theorem t316 : tile 3 1 false false true = true := by decide +kernel
theorem t317 : tile 3 1 false false false = true := by decide +kernel
theorem block31 : block 3 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t310
  · exact t311
  · exact t312
  · exact t313
  · exact t314
  · exact t315
  · exact t316
  · exact t317
theorem t320 : tile 3 2 true true true = true := by decide +kernel
theorem t321 : tile 3 2 true true false = true := by decide +kernel
theorem t322 : tile 3 2 true false true = true := by decide +kernel
theorem t323 : tile 3 2 true false false = true := by decide +kernel
theorem t324 : tile 3 2 false true true = true := by decide +kernel
theorem t325 : tile 3 2 false true false = true := by decide +kernel
theorem t326 : tile 3 2 false false true = true := by decide +kernel
theorem t327 : tile 3 2 false false false = true := by decide +kernel
theorem block32 : block 3 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t320
  · exact t321
  · exact t322
  · exact t323
  · exact t324
  · exact t325
  · exact t326
  · exact t327
theorem t330 : tile 3 3 true true true = true := by decide +kernel
theorem t331 : tile 3 3 true true false = true := by decide +kernel
theorem t332 : tile 3 3 true false true = true := by decide +kernel
theorem t333 : tile 3 3 true false false = true := by decide +kernel
theorem t334 : tile 3 3 false true true = true := by decide +kernel
theorem t335 : tile 3 3 false true false = true := by decide +kernel
theorem t336 : tile 3 3 false false true = true := by decide +kernel
theorem t337 : tile 3 3 false false false = true := by decide +kernel
theorem block33 : block 3 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t330
  · exact t331
  · exact t332
  · exact t333
  · exact t334
  · exact t335
  · exact t336
  · exact t337
theorem t340 : tile 3 4 true true true = true := by decide +kernel
theorem t341 : tile 3 4 true true false = true := by decide +kernel
theorem t342 : tile 3 4 true false true = true := by decide +kernel
theorem t343 : tile 3 4 true false false = true := by decide +kernel
theorem t344 : tile 3 4 false true true = true := by decide +kernel
theorem t345 : tile 3 4 false true false = true := by decide +kernel
theorem t346 : tile 3 4 false false true = true := by decide +kernel
theorem t347 : tile 3 4 false false false = true := by decide +kernel
theorem block34 : block 3 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t340
  · exact t341
  · exact t342
  · exact t343
  · exact t344
  · exact t345
  · exact t346
  · exact t347
theorem t350 : tile 3 5 true true true = true := by decide +kernel
theorem t351 : tile 3 5 true true false = true := by decide +kernel
theorem t352 : tile 3 5 true false true = true := by decide +kernel
theorem t353 : tile 3 5 true false false = true := by decide +kernel
theorem t354 : tile 3 5 false true true = true := by decide +kernel
theorem t355 : tile 3 5 false true false = true := by decide +kernel
theorem t356 : tile 3 5 false false true = true := by decide +kernel
theorem t357 : tile 3 5 false false false = true := by decide +kernel
theorem block35 : block 3 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t350
  · exact t351
  · exact t352
  · exact t353
  · exact t354
  · exact t355
  · exact t356
  · exact t357
theorem t360 : tile 3 6 true true true = true := by decide +kernel
theorem t361 : tile 3 6 true true false = true := by decide +kernel
theorem t362 : tile 3 6 true false true = true := by decide +kernel
theorem t363 : tile 3 6 true false false = true := by decide +kernel
theorem t364 : tile 3 6 false true true = true := by decide +kernel
theorem t365 : tile 3 6 false true false = true := by decide +kernel
theorem t366 : tile 3 6 false false true = true := by decide +kernel
theorem t367 : tile 3 6 false false false = true := by decide +kernel
theorem block36 : block 3 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t360
  · exact t361
  · exact t362
  · exact t363
  · exact t364
  · exact t365
  · exact t366
  · exact t367
theorem t370 : tile 3 7 true true true = true := by decide +kernel
theorem t371 : tile 3 7 true true false = true := by decide +kernel
theorem t372 : tile 3 7 true false true = true := by decide +kernel
theorem t373 : tile 3 7 true false false = true := by decide +kernel
theorem t374 : tile 3 7 false true true = true := by decide +kernel
theorem t375 : tile 3 7 false true false = true := by decide +kernel
theorem t376 : tile 3 7 false false true = true := by decide +kernel
theorem t377 : tile 3 7 false false false = true := by decide +kernel
theorem block37 : block 3 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t370
  · exact t371
  · exact t372
  · exact t373
  · exact t374
  · exact t375
  · exact t376
  · exact t377
theorem t380 : tile 3 8 true true true = true := by decide +kernel
theorem t381 : tile 3 8 true true false = true := by decide +kernel
theorem t382 : tile 3 8 true false true = true := by decide +kernel
theorem t383 : tile 3 8 true false false = true := by decide +kernel
theorem t384 : tile 3 8 false true true = true := by decide +kernel
theorem t385 : tile 3 8 false true false = true := by decide +kernel
theorem t386 : tile 3 8 false false true = true := by decide +kernel
theorem t387 : tile 3 8 false false false = true := by decide +kernel
theorem block38 : block 3 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t380
  · exact t381
  · exact t382
  · exact t383
  · exact t384
  · exact t385
  · exact t386
  · exact t387
theorem strip3 : strip 3 = true := by
  unfold strip
  apply nine
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
end Ant
