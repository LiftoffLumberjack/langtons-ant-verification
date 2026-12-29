import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t400 : tile 4 0 true true true = true := by decide +kernel
theorem t401 : tile 4 0 true true false = true := by decide +kernel
theorem t402 : tile 4 0 true false true = true := by decide +kernel
theorem t403 : tile 4 0 true false false = true := by decide +kernel
theorem t404 : tile 4 0 false true true = true := by decide +kernel
theorem t405 : tile 4 0 false true false = true := by decide +kernel
theorem t406 : tile 4 0 false false true = true := by decide +kernel
theorem t407 : tile 4 0 false false false = true := by decide +kernel
theorem block40 : block 4 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t400
  · exact t401
  · exact t402
  · exact t403
  · exact t404
  · exact t405
  · exact t406
  · exact t407
theorem t410 : tile 4 1 true true true = true := by decide +kernel
theorem t411 : tile 4 1 true true false = true := by decide +kernel
theorem t412 : tile 4 1 true false true = true := by decide +kernel
theorem t413 : tile 4 1 true false false = true := by decide +kernel
theorem t414 : tile 4 1 false true true = true := by decide +kernel
theorem t415 : tile 4 1 false true false = true := by decide +kernel
theorem t416 : tile 4 1 false false true = true := by decide +kernel
theorem t417 : tile 4 1 false false false = true := by decide +kernel
theorem block41 : block 4 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t410
  · exact t411
  · exact t412
  · exact t413
  · exact t414
  · exact t415
  · exact t416
  · exact t417
theorem t420 : tile 4 2 true true true = true := by decide +kernel
theorem t421 : tile 4 2 true true false = true := by decide +kernel
theorem t422 : tile 4 2 true false true = true := by decide +kernel
theorem t423 : tile 4 2 true false false = true := by decide +kernel
theorem t424 : tile 4 2 false true true = true := by decide +kernel
theorem t425 : tile 4 2 false true false = true := by decide +kernel
theorem t426 : tile 4 2 false false true = true := by decide +kernel
theorem t427 : tile 4 2 false false false = true := by decide +kernel
theorem block42 : block 4 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t420
  · exact t421
  · exact t422
  · exact t423
  · exact t424
  · exact t425
  · exact t426
  · exact t427
theorem t430 : tile 4 3 true true true = true := by decide +kernel
theorem t431 : tile 4 3 true true false = true := by decide +kernel
theorem t432 : tile 4 3 true false true = true := by decide +kernel
theorem t433 : tile 4 3 true false false = true := by decide +kernel
theorem t434 : tile 4 3 false true true = true := by decide +kernel
theorem t435 : tile 4 3 false true false = true := by decide +kernel
theorem t436 : tile 4 3 false false true = true := by decide +kernel
theorem t437 : tile 4 3 false false false = true := by decide +kernel
theorem block43 : block 4 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t430
  · exact t431
  · exact t432
  · exact t433
  · exact t434
  · exact t435
  · exact t436
  · exact t437
theorem t440 : tile 4 4 true true true = true := by decide +kernel
theorem t441 : tile 4 4 true true false = true := by decide +kernel
theorem t442 : tile 4 4 true false true = true := by decide +kernel
theorem t443 : tile 4 4 true false false = true := by decide +kernel
theorem t444 : tile 4 4 false true true = true := by decide +kernel
theorem t445 : tile 4 4 false true false = true := by decide +kernel
theorem t446 : tile 4 4 false false true = true := by decide +kernel
theorem t447 : tile 4 4 false false false = true := by decide +kernel
theorem block44 : block 4 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t440
  · exact t441
  · exact t442
  · exact t443
  · exact t444
  · exact t445
  · exact t446
  · exact t447
theorem t450 : tile 4 5 true true true = true := by decide +kernel
theorem t451 : tile 4 5 true true false = true := by decide +kernel
theorem t452 : tile 4 5 true false true = true := by decide +kernel
theorem t453 : tile 4 5 true false false = true := by decide +kernel
theorem t454 : tile 4 5 false true true = true := by decide +kernel
theorem t455 : tile 4 5 false true false = true := by decide +kernel
theorem t456 : tile 4 5 false false true = true := by decide +kernel
theorem t457 : tile 4 5 false false false = true := by decide +kernel
theorem block45 : block 4 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t450
  · exact t451
  · exact t452
  · exact t453
  · exact t454
  · exact t455
  · exact t456
  · exact t457
theorem t460 : tile 4 6 true true true = true := by decide +kernel
theorem t461 : tile 4 6 true true false = true := by decide +kernel
theorem t462 : tile 4 6 true false true = true := by decide +kernel
theorem t463 : tile 4 6 true false false = true := by decide +kernel
theorem t464 : tile 4 6 false true true = true := by decide +kernel
theorem t465 : tile 4 6 false true false = true := by decide +kernel
theorem t466 : tile 4 6 false false true = true := by decide +kernel
theorem t467 : tile 4 6 false false false = true := by decide +kernel
theorem block46 : block 4 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t460
  · exact t461
  · exact t462
  · exact t463
  · exact t464
  · exact t465
  · exact t466
  · exact t467
theorem t470 : tile 4 7 true true true = true := by decide +kernel
theorem t471 : tile 4 7 true true false = true := by decide +kernel
theorem t472 : tile 4 7 true false true = true := by decide +kernel
theorem t473 : tile 4 7 true false false = true := by decide +kernel
theorem t474 : tile 4 7 false true true = true := by decide +kernel
theorem t475 : tile 4 7 false true false = true := by decide +kernel
theorem t476 : tile 4 7 false false true = true := by decide +kernel
theorem t477 : tile 4 7 false false false = true := by decide +kernel
theorem block47 : block 4 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t470
  · exact t471
  · exact t472
  · exact t473
  · exact t474
  · exact t475
  · exact t476
  · exact t477
theorem t480 : tile 4 8 true true true = true := by decide +kernel
theorem t481 : tile 4 8 true true false = true := by decide +kernel
theorem t482 : tile 4 8 true false true = true := by decide +kernel
theorem t483 : tile 4 8 true false false = true := by decide +kernel
theorem t484 : tile 4 8 false true true = true := by decide +kernel
theorem t485 : tile 4 8 false true false = true := by decide +kernel
theorem t486 : tile 4 8 false false true = true := by decide +kernel
theorem t487 : tile 4 8 false false false = true := by decide +kernel
theorem block48 : block 4 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t480
  · exact t481
  · exact t482
  · exact t483
  · exact t484
  · exact t485
  · exact t486
  · exact t487
theorem strip4 : strip 4 = true := by
  unfold strip
  apply nine
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
end Ant
