import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Regularity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MeasurableCompactChoice
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The conditional-expectation tower identity for measurable matrix projections. -/

noncomputable section

open MeasureTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Entrywise integrability survives taking the trace against a measurable
orthogonal projection. -/
theorem integralTraceProjection_integrable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {Q A : Ω → Matrix ι ι ℝ}
    (hQm : ∀ i j, AEStronglyMeasurable (fun ω => Q ω i j) μ)
    (hQp : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω)
    (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ) :
    Integrable (fun ω => (Q ω * A ω).trace) μ := by
  change Integrable (fun ω => ∑ i, ∑ j, Q ω i j * A ω j i) μ
  refine integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => ?_
  apply (hAi j i).bdd_mul (hQm i j)
  filter_upwards [hQp] with ω hω
  rw [Real.norm_eq_abs]
  exact abs_projection_entry_le_one hω.1 hω.2 i j

set_option maxHeartbeats 600000 in
/-- An orthogonal projection measurable in the conditioning sigma-algebra
can be taken through an entrywise conditional expectation inside the trace. -/
theorem integral_trace_mul_condExp_projection {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    {Q A : Ω → Matrix ι ι ℝ}
    (hQm : ∀ i j, AEStronglyMeasurable[m] (fun ω => Q ω i j) μ)
    (hQp : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω)
    (hAi : ∀ i j, Integrable[mΩ] (fun ω => A ω i j) μ) :
    letI : MeasurableSpace Ω := mΩ
    let E (ω : Ω) : Matrix ι ι ℝ := fun i j => μ[fun y => A y i j | m] ω
    (∫ ω, (Q ω * E ω).trace ∂μ) = ∫ ω, (Q ω * A ω).trace ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let E (ω : Ω) : Matrix ι ι ℝ := fun i j => μ[fun y => A y i j | m] ω
  have hEntry (i j : ι) : ∀ᵐ ω ∂μ, ‖Q ω i j‖ ≤ 1 :=
    hQp.mono fun ω hω => by
      rw [Real.norm_eq_abs]
      exact abs_projection_entry_le_one hω.1 hω.2 i j
  have hAmbient (i j : ι) : AEStronglyMeasurable[mΩ] (fun ω => Q ω i j) μ :=
    AEStronglyMeasurable.mono hm (hQm i j)
  have hProdA (i j : ι) : Integrable (fun ω => Q ω i j * A ω j i) μ :=
    (hAi j i).bdd_mul (hAmbient i j) (hEntry i j)
  have hProdE (i j : ι) : Integrable (fun ω => Q ω i j * E ω j i) μ :=
    integrable_condExp.bdd_mul (hAmbient i j) (hEntry i j)
  change (∫ ω, ∑ i, ∑ j, Q ω i j * E ω j i ∂μ) = ∫ ω, ∑ i, ∑ j, Q ω i j * A ω j i ∂μ
  have hSumE (i : ι) : Integrable (fun ω => ∑ j, Q ω i j * E ω j i) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hProdE i j)
  have hSumA (i : ι) : Integrable (fun ω => ∑ j, Q ω i j * A ω j i) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hProdA i j)
  rw [integral_finsetSum Finset.univ (fun i _ => hSumE i),
    integral_finsetSum Finset.univ (fun i _ => hSumA i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hProdE i j),
    integral_finsetSum Finset.univ (fun j _ => hProdA i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (integral_congr_ae
    (condExp_mul_of_aestronglyMeasurable_left (hQm i j) (hProdA i j) (hAi j i)).symm).trans
      (integral_condExp hm)

private theorem abs_log_le_of_fischer {u v T Z a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huT : u ≤ T) (hvT : v ≤ T)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hF : Z ≤ a * Real.log u + b * Real.log v) :
    |Real.log u| ≤ (a + b) * T + |Z| := by
  have hT := hu.le.trans huT
  have hUpperU : Real.log u ≤ T := (Real.log_le_sub_one_of_pos hu).trans (by linarith)
  have hUpperV : Real.log v ≤ T := (Real.log_le_sub_one_of_pos hv).trans (by linarith)
  have hBound : T ≤ (a + b) * T + |Z| := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ a + b by linarith) hT
    linarith only [hmul, abs_nonneg Z]
  rw [abs_le]
  refine ⟨?_, hUpperU.trans hBound⟩
  by_cases h : 0 ≤ Real.log u
  · linarith only [h, hBound, hT]
  · have hScale := mul_le_mul_of_nonneg_right ha (neg_nonneg.mpr (le_of_not_ge h))
    have hOther := mul_le_mul_of_nonneg_left hUpperV hb
    have hExtra := mul_nonneg (zero_le_one.trans ha) hT
    linarith only [hF, hScale, hOther, hExtra, neg_le_abs Z]

/-- Integrability of the full trace and log determinant implies integrability of
the two projected log averages. This supplies the integrability needed for the
Fischer–AM–GM variance comparison at measurable projections. -/
theorem projected_trace_log_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} (hn : 0 < n) (hnk : n < k)
    {Q A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hQm : ∀ i j, Measurable (fun ω => Q ω i j))
    (hAm : ∀ i j, Measurable (fun ω => A ω i j))
    (hAp : ∀ᵐ ω ∂μ, (A ω).PosDef)
    (hQp : ∀ᵐ ω ∂μ, (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ))
    (hAt : Integrable (fun ω => (A ω).trace) μ)
    (hAd : Integrable (fun ω => Real.log (A ω).det) μ) :
    Integrable (fun ω => (Q ω * A ω).trace) μ ∧
      Integrable (fun ω => Real.log ((Q ω * A ω).trace / (n : ℝ))) μ ∧
      Integrable (fun ω => Real.log (((1 - Q ω) * A ω).trace / ((k - n : ℕ) : ℝ))) μ := by
  let a : ℝ := n
  let b : ℝ := (k - n : ℕ)
  let x (ω : Ω) := (Q ω * A ω).trace
  let y (ω : Ω) := ((1 - Q ω) * A ω).trace
  have hSum (ω : Ω) : y ω = (A ω).trace - x ω := by
    simp only [x, y, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have ha : 1 ≤ a := Nat.one_le_cast.mpr hn
  have hb : 1 ≤ b := Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hnk)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hmX : Measurable x := by
    simp only [x, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    fun_prop
  have hmT : Measurable (fun ω => (A ω).trace) := by
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hmY : Measurable y := by
    rw [show y = (fun ω => (A ω).trace - x ω) from funext hSum]
    exact hmT.sub hmX
  have hInfo : ∀ᵐ ω ∂μ, 0 < x ω ∧ 0 < y ω ∧ Real.log (A ω).det ≤
      a * Real.log (x ω / a) + b * Real.log (y ω / b) := by
    filter_upwards [hAp, hQp] with ω hω ⟨hS, hI, hT⟩
    exact fischer_amgm_proj hn hnk hω hS hI hT
  refine ⟨hAt.mono' hmX.aestronglyMeasurable ?_, ?_, ?_⟩
  · filter_upwards [hInfo] with ω ⟨hx, hy, _⟩
    rw [Real.norm_of_nonneg hx.le]
    linarith only [hSum ω, hy]
  · refine ((hAt.const_mul (a + b)).add hAd.abs).mono'
      ((Real.measurable_log.comp (hmX.div_const a)).aestronglyMeasurable) ?_
    filter_upwards [hInfo] with ω ⟨hx, hy, hDet⟩
    have hX := (div_le_self hx.le ha).trans (show x ω ≤ (A ω).trace by linarith only [hSum ω, hy])
    have hY := (div_le_self hy.le hb).trans (show y ω ≤ (A ω).trace by linarith only [hSum ω, hx])
    exact abs_log_le_of_fischer (div_pos hx ha0) (div_pos hy hb0) hX hY ha hb0.le hDet
  · refine ((hAt.const_mul (a + b)).add hAd.abs).mono'
      ((Real.measurable_log.comp (hmY.div_const b)).aestronglyMeasurable) ?_
    filter_upwards [hInfo] with ω ⟨hx, hy, hDet⟩
    have hX := (div_le_self hx.le ha).trans (show x ω ≤ (A ω).trace by linarith only [hSum ω, hy])
    have hY := (div_le_self hy.le hb).trans (show y ω ≤ (A ω).trace by linarith only [hSum ω, hx])
    have hDet' : Real.log (A ω).det ≤ b * Real.log (y ω / b) + a * Real.log (x ω / a) := by
      rwa [add_comm]
    rw [add_comm a b]
    exact abs_log_le_of_fischer (div_pos hy hb0) (div_pos hx ha0) hY hX hb ha0.le hDet'

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
