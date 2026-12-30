import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.MaxBound

/-! Explicit parameters below the Kesten--Stigum threshold obtained from the two-variable
entropy bound, for ordinary graphs (`d = 2`) and for 3-uniform hypergraphs. -/

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

-- This linter reduces the types of hypotheses and would try to evaluate the finite sums.
set_option linter.constructorNameAsVariable false

/-- **Nine communities in graphs**, average degree `10001`. The hypothesis is a finite inequality certified by outward-rounded arithmetic. -/
theorem recovery_graph_nine
    (h : Real.log (9 : ℕ) < likelihoodRate 2 9 10801 9901 + maxSurpriseSum 2 9 2000 10801 9901) :
    ksRatio 2 9 10801 9901 = 10000 / 10001 ∧ WeakRecovery 2 9 10801 9901 := by
  constructor
  · unfold ksRatio monoFrac meanDegree monoFrac
    norm_num
  · refine weakRecovery_of_maxSurpriseSum (J := 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    with_reducible exact h

/-- **Ten communities in graphs**, average degree `901`. The hypothesis is a finite inequality certified by outward-rounded arithmetic. -/
theorem recovery_graph_ten
    (h : Real.log (10 : ℕ) < likelihoodRate 2 10 1171 871 + maxSurpriseSum 2 10 400 1171 871) :
    ksRatio 2 10 1171 871 = 900 / 901 ∧ WeakRecovery 2 10 1171 871 := by
  constructor
  · unfold ksRatio monoFrac meanDegree monoFrac
    norm_num
  · refine weakRecovery_of_maxSurpriseSum (J := 400) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    with_reducible exact h

/-- **Four communities in 3-uniform hypergraphs**, average degree `80001`. The hypothesis is a finite inequality certified by outward-rounded arithmetic. -/
theorem recovery_three_four_finite
    (h : Real.log (4 : ℕ) < likelihoodRate 3 4 83001 79801 + maxSurpriseSum 3 4 6000 83001 79801) :
    ksRatio 3 4 83001 79801 = 80000 / 80001 ∧ WeakRecovery 3 4 83001 79801 := by
  constructor
  · unfold ksRatio monoFrac meanDegree monoFrac
    norm_num
  · refine weakRecovery_of_maxSurpriseSum (J := 6000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    with_reducible exact h

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
