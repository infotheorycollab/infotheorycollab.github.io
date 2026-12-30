import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.TestProduct

/-! # The cited coding theorem

One published theorem is used as an explicit hypothesis: Han's quantize-and-test lower bound,
for real-valued observations. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The joint law of an auxiliary `V ~ W(X)` and the pair `(X, Y) ~ P`, as `(V, (X, Y))`. -/
def auxLaw (W : Kernel ℝ ℝ) (P : Measure (ℝ × ℝ)) : Measure (ℝ × (ℝ × ℝ)) :=
  (P ⊗ₘ W.comap Prod.fst measurable_fst).map Prod.swap

instance (W : Kernel ℝ ℝ) [IsMarkovKernel W] (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (auxLaw W P) :=
  (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr
    inferInstance

/-- `S` has the null marginals of `(V, X)` and of `(V, Y)`. -/
def HanFeasible (W : Kernel ℝ ℝ) (P : Measure (ℝ × ℝ)) (S : Measure (ℝ × (ℝ × ℝ))) : Prop :=
  S.map (fun q => (q.1, q.2.1)) = (auxLaw W P).map (fun q => (q.1, q.2.1)) ∧
    S.map (fun q => (q.1, q.2.2)) = (auxLaw W P).map (fun q => (q.1, q.2.2))

/-- **Han's lower bound for real observations.** If the test channel `W` satisfies `I(V;X) ≤ r`,
then every `E` below the divergence of all feasible triples from the alternative is achievable.

Source: T. S. Han, "Hypothesis testing with multiterminal data compression," IEEE Trans. Inf.
Theory 33 (1987), 759-772, for finite alphabets; in the generality used here, Z. Wen, A. Gohari
and M. Wigger, arXiv:2608.23465v4 (10 December 2026), Theorem 11.1, equation (11.1), for
observations and auxiliary in finite-dimensional Euclidean spaces, `D(P‖Q) < ∞`, `I(V;X) < ∞` and
`R > 0`. This is the special case of real-valued `X`, `Y` and `V`. -/
def HanLowerBound : Prop :=
  ∀ (P Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : Kernel ℝ ℝ) [IsMarkovKernel W] (r E : ℝ), klDiv P Q ≠ ∞ → 0 < r →
    klDiv (P.fst ⊗ₘ W) (P.fst.prod (W ∘ₘ P.fst)) ≤ ENNReal.ofReal r →
    (∀ S : Measure (ℝ × (ℝ × ℝ)), IsProbabilityMeasure S → HanFeasible W P S →
      ENNReal.ofReal E ≤ klDiv S (auxLaw W Q)) →
    DetAchievable P Q r E

/-- The cited statement is correct for equal hypotheses, with no assumption. -/
theorem hanLowerBound_instance (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (W : Kernel ℝ ℝ) [IsMarkovKernel W] (r E : ℝ) (hr : 0 < r)
    (hE : ∀ S : Measure (ℝ × (ℝ × ℝ)), IsProbabilityMeasure S → HanFeasible W P S →
      ENNReal.ofReal E ≤ klDiv S (auxLaw W P)) :
    DetAchievable P P r E := by
  have h := hE (auxLaw W P) inferInstance ⟨rfl, rfl⟩
  rw [klDiv_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  intro ε hε
  obtain ⟨N, hN⟩ := detAchievable_zero P P hr.le ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, T, h1, h2, h3⟩ := hN n hn
  refine ⟨M, T, h1, h2, h3.trans (exp_le_exp.mpr ?_)⟩
  have := mul_le_mul_of_nonneg_left (show E - ε ≤ 0 - ε by linarith) (Nat.cast_nonneg (α := ℝ) n)
  linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
