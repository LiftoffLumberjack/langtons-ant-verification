# A counting consequence for arbitrary four-square covers

This short deduction uses the external [fourth-contact theorem of Qunxing, Volume II](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/main/volume-ii/paper/README.md). The underlying enumeration is outside this package.

Fix the starting pose. For a nonnegative integer R let N(R) count four-element subsets of [−R,R]² that give complete coverage. Put T = 971194 + 782R. Then

    N(R) ≤ binomial(T,4).

Indeed, all four initial black squares must be visited in a cover. The cited result puts the fourth first encounter strictly before T. Record the four first-encounter times as a strictly increasing subset of {0,…,T−1}. They uniquely determine the board. To decode, treat every new site as initially white except on those four specified reads. On revisits use the recorded previous color and flips. Some four-tuples are impossible, but no four-tuple can describe two distinct covering starts.

For a uniformly chosen four-element subset the proportion of covers is therefore at most

    min(1, binomial(T,4) / binomial((2R+1)²,4)) = O(R⁻⁴).

This asymptotic upper bound neither proves that a covering example exists nor excludes one. It concerns only the number of possible placements. It does not assert statistical independence of first encounters.
