# Uniform Berry–Esseen proof

The imported proof uses four modules from Asher Yan's *ProbabilityApproximation*, version 0.9.6, pinned to commit `a2fc5bda874d9b69186c0ba165bf79f3b9897662`. The port relocates the modules under `InfoTheory.External.ProbabilityApproximation` and adapts them to the repository's Lean and Mathlib versions. The Apache 2.0 license and original authorship notices accompany the files. [Upstream source](https://github.com/Polarnova/ProbabilityApproximation/tree/a2fc5bda874d9b69186c0ba165bf79f3b9897662).

The concentration argument follows Chen and Shao's published 2001 paper, and the indicator Stein solution follows their 2005 lecture notes. [*A non-uniform Berry–Esseen bound via Stein's method*](https://doi.org/10.1007/PL00008782) · [*Stein's method for normal approximation*](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/10976/files/2019/01/IMS4-pp-1-59-2hma1np.pdf)

`uniformBerryEsseen_thirdMoment` bounds the distance to the standard normal CDF for a finite sum of independent centered variables of total variance one by 30 times the sum of their third absolute moments. `uniform_left_cdf_bound` gives the same estimate for strict CDFs, so the bound applies at atoms of the sum's distribution.

`finite_iid_left_cdf_bound` performs the variance normalization for a finite iid sum. `iid_left_cdf_bound` specializes it to an initial segment of a sequence. `finite_product_left_cdf_bound` expresses the result directly in terms of the finite product law's stored probabilities and moment sums.
