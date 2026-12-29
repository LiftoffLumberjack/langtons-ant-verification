import Thirteen.Tiles
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem t800 : tile 8 0 true true true = true := by decide +kernel
theorem t801 : tile 8 0 true true false = true := by decide +kernel
theorem t802 : tile 8 0 true false true = true := by decide +kernel
theorem t803 : tile 8 0 true false false = true := by decide +kernel
theorem t804 : tile 8 0 false true true = true := by decide +kernel
theorem t805 : tile 8 0 false true false = true := by decide +kernel
theorem t806 : tile 8 0 false false true = true := by decide +kernel
theorem t807 : tile 8 0 false false false = true := by decide +kernel
theorem block80 : block 8 0 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t800
  · exact t801
  · exact t802
  · exact t803
  · exact t804
  · exact t805
  · exact t806
  · exact t807
theorem t810 : tile 8 1 true true true = true := by decide +kernel
theorem t811 : tile 8 1 true true false = true := by decide +kernel
theorem t812 : tile 8 1 true false true = true := by decide +kernel
theorem t813 : tile 8 1 true false false = true := by decide +kernel
theorem t814 : tile 8 1 false true true = true := by decide +kernel
theorem t815 : tile 8 1 false true false = true := by decide +kernel
theorem t816 : tile 8 1 false false true = true := by decide +kernel
theorem t817 : tile 8 1 false false false = true := by decide +kernel
theorem block81 : block 8 1 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t810
  · exact t811
  · exact t812
  · exact t813
  · exact t814
  · exact t815
  · exact t816
  · exact t817
theorem t820 : tile 8 2 true true true = true := by decide +kernel
theorem t821 : tile 8 2 true true false = true := by decide +kernel
theorem t822 : tile 8 2 true false true = true := by decide +kernel
theorem t823 : tile 8 2 true false false = true := by decide +kernel
theorem t824 : tile 8 2 false true true = true := by decide +kernel
theorem t825 : tile 8 2 false true false = true := by decide +kernel
theorem t826 : tile 8 2 false false true = true := by decide +kernel
theorem t827 : tile 8 2 false false false = true := by decide +kernel
theorem block82 : block 8 2 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t820
  · exact t821
  · exact t822
  · exact t823
  · exact t824
  · exact t825
  · exact t826
  · exact t827
theorem t830 : tile 8 3 true true true = true := by decide +kernel
theorem t831 : tile 8 3 true true false = true := by decide +kernel
theorem t832 : tile 8 3 true false true = true := by decide +kernel
theorem t833 : tile 8 3 true false false = true := by decide +kernel
theorem t834 : tile 8 3 false true true = true := by decide +kernel
theorem t835 : tile 8 3 false true false = true := by decide +kernel
theorem t836 : tile 8 3 false false true = true := by decide +kernel
theorem t837 : tile 8 3 false false false = true := by decide +kernel
theorem block83 : block 8 3 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t830
  · exact t831
  · exact t832
  · exact t833
  · exact t834
  · exact t835
  · exact t836
  · exact t837
theorem t840 : tile 8 4 true true true = true := by decide +kernel
theorem t841 : tile 8 4 true true false = true := by decide +kernel
theorem t842 : tile 8 4 true false true = true := by decide +kernel
theorem t843 : tile 8 4 true false false = true := by decide +kernel
theorem t844 : tile 8 4 false true true = true := by decide +kernel
theorem t845 : tile 8 4 false true false = true := by decide +kernel
theorem t846 : tile 8 4 false false true = true := by decide +kernel
theorem t847 : tile 8 4 false false false = true := by decide +kernel
theorem block84 : block 8 4 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t840
  · exact t841
  · exact t842
  · exact t843
  · exact t844
  · exact t845
  · exact t846
  · exact t847
theorem t850 : tile 8 5 true true true = true := by decide +kernel
theorem t851 : tile 8 5 true true false = true := by decide +kernel
theorem t852 : tile 8 5 true false true = true := by decide +kernel
theorem t853 : tile 8 5 true false false = true := by decide +kernel
theorem t854 : tile 8 5 false true true = true := by decide +kernel
theorem t855 : tile 8 5 false true false = true := by decide +kernel
theorem t856 : tile 8 5 false false true = true := by decide +kernel
theorem t857 : tile 8 5 false false false = true := by decide +kernel
theorem block85 : block 8 5 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t850
  · exact t851
  · exact t852
  · exact t853
  · exact t854
  · exact t855
  · exact t856
  · exact t857
theorem t860 : tile 8 6 true true true = true := by decide +kernel
theorem t861 : tile 8 6 true true false = true := by decide +kernel
theorem t862 : tile 8 6 true false true = true := by decide +kernel
theorem t863 : tile 8 6 true false false = true := by decide +kernel
theorem t864 : tile 8 6 false true true = true := by decide +kernel
theorem t865 : tile 8 6 false true false = true := by decide +kernel
theorem t866 : tile 8 6 false false true = true := by decide +kernel
theorem t867 : tile 8 6 false false false = true := by decide +kernel
theorem block86 : block 8 6 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t860
  · exact t861
  · exact t862
  · exact t863
  · exact t864
  · exact t865
  · exact t866
  · exact t867
theorem t870 : tile 8 7 true true true = true := by decide +kernel
theorem t871 : tile 8 7 true true false = true := by decide +kernel
theorem t872 : tile 8 7 true false true = true := by decide +kernel
theorem t873 : tile 8 7 true false false = true := by decide +kernel
theorem t874 : tile 8 7 false true true = true := by decide +kernel
theorem t875 : tile 8 7 false true false = true := by decide +kernel
theorem t876 : tile 8 7 false false true = true := by decide +kernel
theorem t877 : tile 8 7 false false false = true := by decide +kernel
theorem block87 : block 8 7 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t870
  · exact t871
  · exact t872
  · exact t873
  · exact t874
  · exact t875
  · exact t876
  · exact t877
theorem t880 : tile 8 8 true true true = true := by decide +kernel
theorem t881 : tile 8 8 true true false = true := by decide +kernel
theorem t882 : tile 8 8 true false true = true := by decide +kernel
theorem t883 : tile 8 8 true false false = true := by decide +kernel
theorem t884 : tile 8 8 false true true = true := by decide +kernel
theorem t885 : tile 8 8 false true false = true := by decide +kernel
theorem t886 : tile 8 8 false false true = true := by decide +kernel
theorem t887 : tile 8 8 false false false = true := by decide +kernel
theorem block88 : block 8 8 = true := by
  unfold block
  apply two <;> apply two <;> apply two
  · exact t880
  · exact t881
  · exact t882
  · exact t883
  · exact t884
  · exact t885
  · exact t886
  · exact t887
theorem strip8 : strip 8 = true := by
  unfold strip
  apply nine
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
end Ant
