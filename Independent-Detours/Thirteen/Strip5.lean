import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t500 : tile 5 0 true true true = true := by decide +kernel
theorem t501 : tile 5 0 true true false = true := by decide +kernel
theorem t502 : tile 5 0 true false true = true := by decide +kernel
theorem t503 : tile 5 0 true false false = true := by decide +kernel
theorem t504 : tile 5 0 false true true = true := by decide +kernel
theorem t505 : tile 5 0 false true false = true := by decide +kernel
theorem t506 : tile 5 0 false false true = true := by decide +kernel
theorem t507 : tile 5 0 false false false = true := by decide +kernel
theorem block50 : block 5 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t500
  · exact t501
  · exact t502
  · exact t503
  · exact t504
  · exact t505
  · exact t506
  · exact t507
theorem t510 : tile 5 1 true true true = true := by decide +kernel
theorem t511 : tile 5 1 true true false = true := by decide +kernel
theorem t512 : tile 5 1 true false true = true := by decide +kernel
theorem t513 : tile 5 1 true false false = true := by decide +kernel
theorem t514 : tile 5 1 false true true = true := by decide +kernel
theorem t515 : tile 5 1 false true false = true := by decide +kernel
theorem t516 : tile 5 1 false false true = true := by decide +kernel
theorem t517 : tile 5 1 false false false = true := by decide +kernel
theorem block51 : block 5 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t510
  · exact t511
  · exact t512
  · exact t513
  · exact t514
  · exact t515
  · exact t516
  · exact t517
theorem t520 : tile 5 2 true true true = true := by decide +kernel
theorem t521 : tile 5 2 true true false = true := by decide +kernel
theorem t522 : tile 5 2 true false true = true := by decide +kernel
theorem t523 : tile 5 2 true false false = true := by decide +kernel
theorem t524 : tile 5 2 false true true = true := by decide +kernel
theorem t525 : tile 5 2 false true false = true := by decide +kernel
theorem t526 : tile 5 2 false false true = true := by decide +kernel
theorem t527 : tile 5 2 false false false = true := by decide +kernel
theorem block52 : block 5 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t520
  · exact t521
  · exact t522
  · exact t523
  · exact t524
  · exact t525
  · exact t526
  · exact t527
theorem t530 : tile 5 3 true true true = true := by decide +kernel
theorem t531 : tile 5 3 true true false = true := by decide +kernel
theorem t532 : tile 5 3 true false true = true := by decide +kernel
theorem t533 : tile 5 3 true false false = true := by decide +kernel
theorem t534 : tile 5 3 false true true = true := by decide +kernel
theorem t535 : tile 5 3 false true false = true := by decide +kernel
theorem t536 : tile 5 3 false false true = true := by decide +kernel
theorem t537 : tile 5 3 false false false = true := by decide +kernel
theorem block53 : block 5 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t530
  · exact t531
  · exact t532
  · exact t533
  · exact t534
  · exact t535
  · exact t536
  · exact t537
theorem t540 : tile 5 4 true true true = true := by decide +kernel
theorem t541 : tile 5 4 true true false = true := by decide +kernel
theorem t542 : tile 5 4 true false true = true := by decide +kernel
theorem t543 : tile 5 4 true false false = true := by decide +kernel
theorem t544 : tile 5 4 false true true = true := by decide +kernel
theorem t545 : tile 5 4 false true false = true := by decide +kernel
theorem t546 : tile 5 4 false false true = true := by decide +kernel
theorem t547 : tile 5 4 false false false = true := by decide +kernel
theorem block54 : block 5 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t540
  · exact t541
  · exact t542
  · exact t543
  · exact t544
  · exact t545
  · exact t546
  · exact t547
theorem t550 : tile 5 5 true true true = true := by decide +kernel
theorem t551 : tile 5 5 true true false = true := by decide +kernel
theorem t552 : tile 5 5 true false true = true := by decide +kernel
theorem t553 : tile 5 5 true false false = true := by decide +kernel
theorem t554 : tile 5 5 false true true = true := by decide +kernel
theorem t555 : tile 5 5 false true false = true := by decide +kernel
theorem t556 : tile 5 5 false false true = true := by decide +kernel
theorem t557 : tile 5 5 false false false = true := by decide +kernel
theorem block55 : block 5 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t550
  · exact t551
  · exact t552
  · exact t553
  · exact t554
  · exact t555
  · exact t556
  · exact t557
theorem t560 : tile 5 6 true true true = true := by decide +kernel
theorem t561 : tile 5 6 true true false = true := by decide +kernel
theorem t562 : tile 5 6 true false true = true := by decide +kernel
theorem t563 : tile 5 6 true false false = true := by decide +kernel
theorem t564 : tile 5 6 false true true = true := by decide +kernel
theorem t565 : tile 5 6 false true false = true := by decide +kernel
theorem t566 : tile 5 6 false false true = true := by decide +kernel
theorem t567 : tile 5 6 false false false = true := by decide +kernel
theorem block56 : block 5 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t560
  · exact t561
  · exact t562
  · exact t563
  · exact t564
  · exact t565
  · exact t566
  · exact t567
theorem t570 : tile 5 7 true true true = true := by decide +kernel
theorem t571 : tile 5 7 true true false = true := by decide +kernel
theorem t572 : tile 5 7 true false true = true := by decide +kernel
theorem t573 : tile 5 7 true false false = true := by decide +kernel
theorem t574 : tile 5 7 false true true = true := by decide +kernel
theorem t575 : tile 5 7 false true false = true := by decide +kernel
theorem t576 : tile 5 7 false false true = true := by decide +kernel
theorem t577 : tile 5 7 false false false = true := by decide +kernel
theorem block57 : block 5 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t570
  · exact t571
  · exact t572
  · exact t573
  · exact t574
  · exact t575
  · exact t576
  · exact t577
theorem t580 : tile 5 8 true true true = true := by decide +kernel
theorem t581 : tile 5 8 true true false = true := by decide +kernel
theorem t582 : tile 5 8 true false true = true := by decide +kernel
theorem t583 : tile 5 8 true false false = true := by decide +kernel
theorem t584 : tile 5 8 false true true = true := by decide +kernel
theorem t585 : tile 5 8 false true false = true := by decide +kernel
theorem t586 : tile 5 8 false false true = true := by decide +kernel
theorem t587 : tile 5 8 false false false = true := by decide +kernel
theorem block58 : block 5 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t580
  · exact t581
  · exact t582
  · exact t583
  · exact t584
  · exact t585
  · exact t586
  · exact t587
theorem strip5 : strip 5 = true := by
  unfold strip
  apply nine
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
end Ant
