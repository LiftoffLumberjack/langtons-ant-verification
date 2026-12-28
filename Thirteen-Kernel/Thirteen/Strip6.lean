import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t600 : tile 6 0 true true true = true := by decide +kernel
theorem t601 : tile 6 0 true true false = true := by decide +kernel
theorem t602 : tile 6 0 true false true = true := by decide +kernel
theorem t603 : tile 6 0 true false false = true := by decide +kernel
theorem t604 : tile 6 0 false true true = true := by decide +kernel
theorem t605 : tile 6 0 false true false = true := by decide +kernel
theorem t606 : tile 6 0 false false true = true := by decide +kernel
theorem t607 : tile 6 0 false false false = true := by decide +kernel
theorem block60 : block 6 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t600
  · exact t601
  · exact t602
  · exact t603
  · exact t604
  · exact t605
  · exact t606
  · exact t607
theorem t610 : tile 6 1 true true true = true := by decide +kernel
theorem t611 : tile 6 1 true true false = true := by decide +kernel
theorem t612 : tile 6 1 true false true = true := by decide +kernel
theorem t613 : tile 6 1 true false false = true := by decide +kernel
theorem t614 : tile 6 1 false true true = true := by decide +kernel
theorem t615 : tile 6 1 false true false = true := by decide +kernel
theorem t616 : tile 6 1 false false true = true := by decide +kernel
theorem t617 : tile 6 1 false false false = true := by decide +kernel
theorem block61 : block 6 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t610
  · exact t611
  · exact t612
  · exact t613
  · exact t614
  · exact t615
  · exact t616
  · exact t617
theorem t620 : tile 6 2 true true true = true := by decide +kernel
theorem t621 : tile 6 2 true true false = true := by decide +kernel
theorem t622 : tile 6 2 true false true = true := by decide +kernel
theorem t623 : tile 6 2 true false false = true := by decide +kernel
theorem t624 : tile 6 2 false true true = true := by decide +kernel
theorem t625 : tile 6 2 false true false = true := by decide +kernel
theorem t626 : tile 6 2 false false true = true := by decide +kernel
theorem t627 : tile 6 2 false false false = true := by decide +kernel
theorem block62 : block 6 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t620
  · exact t621
  · exact t622
  · exact t623
  · exact t624
  · exact t625
  · exact t626
  · exact t627
theorem t630 : tile 6 3 true true true = true := by decide +kernel
theorem t631 : tile 6 3 true true false = true := by decide +kernel
theorem t632 : tile 6 3 true false true = true := by decide +kernel
theorem t633 : tile 6 3 true false false = true := by decide +kernel
theorem t634 : tile 6 3 false true true = true := by decide +kernel
theorem t635 : tile 6 3 false true false = true := by decide +kernel
theorem t636 : tile 6 3 false false true = true := by decide +kernel
theorem t637 : tile 6 3 false false false = true := by decide +kernel
theorem block63 : block 6 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t630
  · exact t631
  · exact t632
  · exact t633
  · exact t634
  · exact t635
  · exact t636
  · exact t637
theorem t640 : tile 6 4 true true true = true := by decide +kernel
theorem t641 : tile 6 4 true true false = true := by decide +kernel
theorem t642 : tile 6 4 true false true = true := by decide +kernel
theorem t643 : tile 6 4 true false false = true := by decide +kernel
theorem t644 : tile 6 4 false true true = true := by decide +kernel
theorem t645 : tile 6 4 false true false = true := by decide +kernel
theorem t646 : tile 6 4 false false true = true := by decide +kernel
theorem t647 : tile 6 4 false false false = true := by decide +kernel
theorem block64 : block 6 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t640
  · exact t641
  · exact t642
  · exact t643
  · exact t644
  · exact t645
  · exact t646
  · exact t647
theorem t650 : tile 6 5 true true true = true := by decide +kernel
theorem t651 : tile 6 5 true true false = true := by decide +kernel
theorem t652 : tile 6 5 true false true = true := by decide +kernel
theorem t653 : tile 6 5 true false false = true := by decide +kernel
theorem t654 : tile 6 5 false true true = true := by decide +kernel
theorem t655 : tile 6 5 false true false = true := by decide +kernel
theorem t656 : tile 6 5 false false true = true := by decide +kernel
theorem t657 : tile 6 5 false false false = true := by decide +kernel
theorem block65 : block 6 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t650
  · exact t651
  · exact t652
  · exact t653
  · exact t654
  · exact t655
  · exact t656
  · exact t657
theorem t660 : tile 6 6 true true true = true := by decide +kernel
theorem t661 : tile 6 6 true true false = true := by decide +kernel
theorem t662 : tile 6 6 true false true = true := by decide +kernel
theorem t663 : tile 6 6 true false false = true := by decide +kernel
theorem t664 : tile 6 6 false true true = true := by decide +kernel
theorem t665 : tile 6 6 false true false = true := by decide +kernel
theorem t666 : tile 6 6 false false true = true := by decide +kernel
theorem t667 : tile 6 6 false false false = true := by decide +kernel
theorem block66 : block 6 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t660
  · exact t661
  · exact t662
  · exact t663
  · exact t664
  · exact t665
  · exact t666
  · exact t667
theorem t670 : tile 6 7 true true true = true := by decide +kernel
theorem t671 : tile 6 7 true true false = true := by decide +kernel
theorem t672 : tile 6 7 true false true = true := by decide +kernel
theorem t673 : tile 6 7 true false false = true := by decide +kernel
theorem t674 : tile 6 7 false true true = true := by decide +kernel
theorem t675 : tile 6 7 false true false = true := by decide +kernel
theorem t676 : tile 6 7 false false true = true := by decide +kernel
theorem t677 : tile 6 7 false false false = true := by decide +kernel
theorem block67 : block 6 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t670
  · exact t671
  · exact t672
  · exact t673
  · exact t674
  · exact t675
  · exact t676
  · exact t677
theorem t680 : tile 6 8 true true true = true := by decide +kernel
theorem t681 : tile 6 8 true true false = true := by decide +kernel
theorem t682 : tile 6 8 true false true = true := by decide +kernel
theorem t683 : tile 6 8 true false false = true := by decide +kernel
theorem t684 : tile 6 8 false true true = true := by decide +kernel
theorem t685 : tile 6 8 false true false = true := by decide +kernel
theorem t686 : tile 6 8 false false true = true := by decide +kernel
theorem t687 : tile 6 8 false false false = true := by decide +kernel
theorem block68 : block 6 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t680
  · exact t681
  · exact t682
  · exact t683
  · exact t684
  · exact t685
  · exact t686
  · exact t687
theorem strip6 : strip 6 = true := by
  unfold strip
  apply nine
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
end Ant
