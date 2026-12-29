import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t700 : tile 7 0 true true true = true := by decide +kernel
theorem t701 : tile 7 0 true true false = true := by decide +kernel
theorem t702 : tile 7 0 true false true = true := by decide +kernel
theorem t703 : tile 7 0 true false false = true := by decide +kernel
theorem t704 : tile 7 0 false true true = true := by decide +kernel
theorem t705 : tile 7 0 false true false = true := by decide +kernel
theorem t706 : tile 7 0 false false true = true := by decide +kernel
theorem t707 : tile 7 0 false false false = true := by decide +kernel
theorem block70 : block 7 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t700
  · exact t701
  · exact t702
  · exact t703
  · exact t704
  · exact t705
  · exact t706
  · exact t707
theorem t710 : tile 7 1 true true true = true := by decide +kernel
theorem t711 : tile 7 1 true true false = true := by decide +kernel
theorem t712 : tile 7 1 true false true = true := by decide +kernel
theorem t713 : tile 7 1 true false false = true := by decide +kernel
theorem t714 : tile 7 1 false true true = true := by decide +kernel
theorem t715 : tile 7 1 false true false = true := by decide +kernel
theorem t716 : tile 7 1 false false true = true := by decide +kernel
theorem t717 : tile 7 1 false false false = true := by decide +kernel
theorem block71 : block 7 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t710
  · exact t711
  · exact t712
  · exact t713
  · exact t714
  · exact t715
  · exact t716
  · exact t717
theorem t720 : tile 7 2 true true true = true := by decide +kernel
theorem t721 : tile 7 2 true true false = true := by decide +kernel
theorem t722 : tile 7 2 true false true = true := by decide +kernel
theorem t723 : tile 7 2 true false false = true := by decide +kernel
theorem t724 : tile 7 2 false true true = true := by decide +kernel
theorem t725 : tile 7 2 false true false = true := by decide +kernel
theorem t726 : tile 7 2 false false true = true := by decide +kernel
theorem t727 : tile 7 2 false false false = true := by decide +kernel
theorem block72 : block 7 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t720
  · exact t721
  · exact t722
  · exact t723
  · exact t724
  · exact t725
  · exact t726
  · exact t727
theorem t730 : tile 7 3 true true true = true := by decide +kernel
theorem t731 : tile 7 3 true true false = true := by decide +kernel
theorem t732 : tile 7 3 true false true = true := by decide +kernel
theorem t733 : tile 7 3 true false false = true := by decide +kernel
theorem t734 : tile 7 3 false true true = true := by decide +kernel
theorem t735 : tile 7 3 false true false = true := by decide +kernel
theorem t736 : tile 7 3 false false true = true := by decide +kernel
theorem t737 : tile 7 3 false false false = true := by decide +kernel
theorem block73 : block 7 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t730
  · exact t731
  · exact t732
  · exact t733
  · exact t734
  · exact t735
  · exact t736
  · exact t737
theorem t740 : tile 7 4 true true true = true := by decide +kernel
theorem t741 : tile 7 4 true true false = true := by decide +kernel
theorem t742 : tile 7 4 true false true = true := by decide +kernel
theorem t743 : tile 7 4 true false false = true := by decide +kernel
theorem t744 : tile 7 4 false true true = true := by decide +kernel
theorem t745 : tile 7 4 false true false = true := by decide +kernel
theorem t746 : tile 7 4 false false true = true := by decide +kernel
theorem t747 : tile 7 4 false false false = true := by decide +kernel
theorem block74 : block 7 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t740
  · exact t741
  · exact t742
  · exact t743
  · exact t744
  · exact t745
  · exact t746
  · exact t747
theorem t750 : tile 7 5 true true true = true := by decide +kernel
theorem t751 : tile 7 5 true true false = true := by decide +kernel
theorem t752 : tile 7 5 true false true = true := by decide +kernel
theorem t753 : tile 7 5 true false false = true := by decide +kernel
theorem t754 : tile 7 5 false true true = true := by decide +kernel
theorem t755 : tile 7 5 false true false = true := by decide +kernel
theorem t756 : tile 7 5 false false true = true := by decide +kernel
theorem t757 : tile 7 5 false false false = true := by decide +kernel
theorem block75 : block 7 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t750
  · exact t751
  · exact t752
  · exact t753
  · exact t754
  · exact t755
  · exact t756
  · exact t757
theorem t760 : tile 7 6 true true true = true := by decide +kernel
theorem t761 : tile 7 6 true true false = true := by decide +kernel
theorem t762 : tile 7 6 true false true = true := by decide +kernel
theorem t763 : tile 7 6 true false false = true := by decide +kernel
theorem t764 : tile 7 6 false true true = true := by decide +kernel
theorem t765 : tile 7 6 false true false = true := by decide +kernel
theorem t766 : tile 7 6 false false true = true := by decide +kernel
theorem t767 : tile 7 6 false false false = true := by decide +kernel
theorem block76 : block 7 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t760
  · exact t761
  · exact t762
  · exact t763
  · exact t764
  · exact t765
  · exact t766
  · exact t767
theorem t770 : tile 7 7 true true true = true := by decide +kernel
theorem t771 : tile 7 7 true true false = true := by decide +kernel
theorem t772 : tile 7 7 true false true = true := by decide +kernel
theorem t773 : tile 7 7 true false false = true := by decide +kernel
theorem t774 : tile 7 7 false true true = true := by decide +kernel
theorem t775 : tile 7 7 false true false = true := by decide +kernel
theorem t776 : tile 7 7 false false true = true := by decide +kernel
theorem t777 : tile 7 7 false false false = true := by decide +kernel
theorem block77 : block 7 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t770
  · exact t771
  · exact t772
  · exact t773
  · exact t774
  · exact t775
  · exact t776
  · exact t777
theorem t780 : tile 7 8 true true true = true := by decide +kernel
theorem t781 : tile 7 8 true true false = true := by decide +kernel
theorem t782 : tile 7 8 true false true = true := by decide +kernel
theorem t783 : tile 7 8 true false false = true := by decide +kernel
theorem t784 : tile 7 8 false true true = true := by decide +kernel
theorem t785 : tile 7 8 false true false = true := by decide +kernel
theorem t786 : tile 7 8 false false true = true := by decide +kernel
theorem t787 : tile 7 8 false false false = true := by decide +kernel
theorem block78 : block 7 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t780
  · exact t781
  · exact t782
  · exact t783
  · exact t784
  · exact t785
  · exact t786
  · exact t787
theorem strip7 : strip 7 = true := by
  unfold strip
  apply nine
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
end Ant
