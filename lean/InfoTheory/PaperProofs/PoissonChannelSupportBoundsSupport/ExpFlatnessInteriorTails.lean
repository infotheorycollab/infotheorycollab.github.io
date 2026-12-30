import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaMeasure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitaryMeasure

/-!
# Exponential reference tails for fractional Poisson count intervals

The root-coordinate likelihood envelope gives a strictly positive rate
whenever the count and intensity are separated by a fixed relative amount.
-/

open MeasureTheory Set
open scoped ENNReal
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem poissonPmf_le_root_distance {u : ℝ} (hu : 0 ≤ u) (y : ℕ) :
    poissonPmf u y ≤ Real.exp (-(Real.sqrt u - Real.sqrt (y : ℝ)) ^ 2) := by
  calc
    poissonPmf u y ≤
        poissonPmf (y : ℝ) y * Real.exp (-((rootCoord u - rootCoord (y : ℝ)) ^ 2) / 4) :=
      poissonPmf_le_diag_exp hu y
    _ ≤ 1 * Real.exp (-((rootCoord u - rootCoord (y : ℝ)) ^ 2) / 4) :=
      mul_le_mul_of_nonneg_right (poissonPmf_le_one (Nat.cast_nonneg y) y) (Real.exp_pos _).le
    _ = Real.exp (-(Real.sqrt u - Real.sqrt (y : ℝ)) ^ 2) := by
      rw [one_mul]
      congr 1
      unfold rootCoord
      ring

/-- Counts below a fixed fraction of the intensity have a uniform
exponential likelihood bound, including count zero. -/
theorem poissonPmf_le_fractional_lower_tail {r u : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hu : 0 ≤ u) {y : ℕ} (hy : (y : ℝ) ≤ r * u) :
    poissonPmf u y ≤ Real.exp (-((1 - Real.sqrt r) ^ 2) * u) := by
  have hs := (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_mul hr u)
  have h₀ : 0 ≤ (1 - Real.sqrt r) * Real.sqrt u :=
    mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hr₁)) (Real.sqrt_nonneg _)
  have h₁ : (1 - Real.sqrt r) * Real.sqrt u ≤ Real.sqrt u - Real.sqrt (y : ℝ) := by
    linarith only [hs, show (1 - Real.sqrt r) * Real.sqrt u =
      Real.sqrt u - Real.sqrt r * Real.sqrt u by ring]
  have hsq := pow_le_pow_left₀ h₀ h₁ 2
  rw [mul_pow, Real.sq_sqrt hu] at hsq
  exact (poissonPmf_le_root_distance hu y).trans (Real.exp_le_exp.mpr (by linarith))

/-- Intensities below a fixed fraction of the count have a uniform
exponential likelihood bound, including intensity zero. -/
theorem poissonPmf_le_fractional_upper_tail {r u : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hu : 0 ≤ u) {y : ℕ} (huy : u ≤ r * (y : ℝ)) :
    poissonPmf u y ≤ Real.exp (-((1 - Real.sqrt r) ^ 2) * (y : ℝ)) := by
  have hs := (Real.sqrt_le_sqrt huy).trans_eq (Real.sqrt_mul hr (y : ℝ))
  have h₀ : 0 ≤ (1 - Real.sqrt r) * Real.sqrt (y : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hr₁)) (Real.sqrt_nonneg _)
  have h₁ : (1 - Real.sqrt r) * Real.sqrt (y : ℝ) ≤ Real.sqrt (y : ℝ) - Real.sqrt u := by
    linarith only [hs, show (1 - Real.sqrt r) * Real.sqrt (y : ℝ) =
      Real.sqrt (y : ℝ) - Real.sqrt r * Real.sqrt (y : ℝ) by ring]
  have hsq := pow_le_pow_left₀ h₀ h₁ 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y), ← neg_sub, neg_sq] at hsq
  exact (poissonPmf_le_root_distance hu y).trans (Real.exp_le_exp.mpr (by linarith))

/-- Every positive exponential tilt of the positive half-line reference has
finite mass. The proof uses the uniform mass bound on unit root cells. -/
theorem digammaMeasure_exp_neg_lintegral_lt_top (hρ : DigammaInfDivInput)
    {c : ℝ} (hc : 0 < c) :
    (∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-c * u)) ∂digammaMeasure hρ) < ⊤ := by
  let w (j : ℕ) := Real.exp 4 * Real.exp (-c * (j : ℝ) ^ 2 / 4)
  have hsum : Summable w := by
    apply Summable.mul_left
    have geom : Summable (fun j : ℕ => Real.exp (-c / 4) ^ j) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine .of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) geom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hj₁)]
    nlinarith only [mul_le_mul_of_nonneg_left hj hc.le]
  have hcover : Ici (0 : ℝ) ⊆ ⋃ j : ℕ, unitCell j := by
    intro u hu
    exact mem_iUnion.mpr ⟨Nat.floor (rootCoord u), hu,
      Nat.floor_le (by unfold rootCoord; positivity), Nat.lt_floor_add_one _⟩
  have hbound (j : ℕ) : (∫⁻ u in unitCell j, ENNReal.ofReal (Real.exp (-c * u)) ∂digammaMeasure hρ)
      ≤ ENNReal.ofReal (w j) := by
    have hmeas : MeasurableSet (unitCell j) := by
      unfold unitCell
      have hroot : Measurable rootCoord := measurable_const.mul Real.continuous_sqrt.measurable
      exact measurableSet_Ici.inter
        ((measurableSet_le measurable_const hroot).inter (measurableSet_lt hroot measurable_const))
    calc
      _ ≤ ∫⁻ _u in unitCell j, ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2 / 4)) ∂digammaMeasure hρ := by
        refine setLIntegral_mono' hmeas fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg j) hu.2.1 2
        unfold rootCoord at hsq
        rw [mul_pow, Real.sq_sqrt hu.1] at hsq
        nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le]
      _ ≤ ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2 / 4)) * ENNReal.ofReal (Real.exp 4) := by
        rw [setLIntegral_const]
        gcongr
        exact digammaMeasure_unitCell_le hρ j
      _ = ENNReal.ofReal (w j) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  calc
    _ ≤ ∫⁻ u in ⋃ j : ℕ, unitCell j, ENNReal.ofReal (Real.exp (-c * u)) ∂digammaMeasure hρ :=
      lintegral_mono_set hcover
    _ ≤ ∑' j : ℕ, ∫⁻ u in unitCell j, ENNReal.ofReal (Real.exp (-c * u)) ∂digammaMeasure hρ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (w j) := tsum_le_tsum hbound
    _ < ⊤ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity : ∀ j, 0 ≤ w j) hsum]; exact ENNReal.ofReal_lt_top

/-- The portion of the reference above peak intensity contributes
exponentially little below any fixed fractional count cutoff. -/
theorem digammaMeasure_right_count_tail_le (hρ : DigammaInfDivInput)
    {b : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ {B : ℝ}, 0 < B → ∀ {y : ℕ}, (y : ℝ) ≤ b * B →
        (∫ u in Ioi B, poissonPmf u y ∂digammaMeasure hρ) ≤ K * Real.exp (-c * B) := by
  let ρ := digammaMeasure hρ
  let c := (1 - Real.sqrt b) ^ 2 / 2
  have hc : 0 < c := by
    have hs : Real.sqrt b < 1 := by simpa using (Real.sqrt_lt_sqrt hb hb₁)
    dsimp [c]
    positivity
  let M := ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-c * u)) ∂ρ
  have hM : M ≠ ⊤ := (digammaMeasure_exp_neg_lintegral_lt_top hρ hc).ne
  refine ⟨M.toReal, c, ENNReal.toReal_nonneg, hc, fun {B} hB {y} hy => ?_⟩
  have hnn : ∀ᵐ u ∂(ρ.restrict (Ioi B)), 0 ≤ poissonPmf u y := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun _ hu => poissonPmf_nonneg (hB.trans hu).le y
  have hineq : (∫⁻ u in Ioi B, ENNReal.ofReal (poissonPmf u y) ∂ρ) ≤
      ENNReal.ofReal (Real.exp (-c * B)) * M := by
    calc
      _ ≤ ∫⁻ u in Ioi B, ENNReal.ofReal (Real.exp (-c * B)) *
            ENNReal.ofReal (Real.exp (-c * u)) ∂ρ := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun u hu => ?_
        have hyu : (y : ℝ) ≤ b * u := hy.trans (mul_le_mul_of_nonneg_left (le_of_lt hu) hb)
        have hp := poissonPmf_le_fractional_lower_tail hb hb₁.le (hB.trans hu).le hyu
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        refine hp.trans (Real.exp_le_exp.mpr ?_)
        dsimp [c]
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_lt hu) (sq_nonneg (1 - Real.sqrt b))]
      _ = ENNReal.ofReal (Real.exp (-c * B)) *
          (∫⁻ u in Ioi B, ENNReal.ofReal (Real.exp (-c * u)) ∂ρ) :=
        lintegral_const_mul _ (by fun_prop)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set fun _ hu => (hB.trans hu).le) zero_le
  have hf := ofReal_integral_eq_lintegral_ofReal
    (digammaMeasure_poisson_integrable hρ y).integrableOn hnn
  rw [← hf, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_comm (Real.exp (-c * B))] at hineq
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq

/-- The fixed-current left tail is exponentially small once the lowest
count in the window is at least four times the dark current. -/
theorem digammaMeasure_left_count_tail_le (hρ : DigammaInfDivInput)
    {lam₀ a B : ℝ} (hleft : 4 * lam₀ ≤ a * B) {y : ℕ} (hy : a * B ≤ (y : ℝ)) :
    (∫ u in Iio lam₀, poissonPmf u y ∂digammaMeasure hρ) ≤
      ((digammaMeasure hρ) (Icc 0 lam₀)).toReal * Real.exp (-(a / 4) * B) := by
  let ρ := digammaMeasure hρ
  have hneg : ρ (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (digammaMeasure_Iic_zero hρ)
  have hsame : Iio lam₀ =ᵐ[ρ] Ico 0 lam₀ := by
    apply ae_eq_set.mpr
    constructor
    · refine measure_mono_null (fun u hu => ?_) hneg
      exact lt_of_not_ge fun hu₀ => hu.2 ⟨hu₀, hu.1⟩
    · exact measure_mono_null (fun u hu => (hu.2 hu.1.2).elim) (measure_empty (μ := ρ))
  rw [setIntegral_congr_set hsame]
  have hfin : ρ (Ico 0 lam₀) < ⊤ :=
    (measure_mono Ico_subset_Icc_self).trans_lt (digammaMeasure_Icc_lt_top hρ lam₀)
  letI : IsFiniteMeasure (ρ.restrict (Ico 0 lam₀)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have hpt (u : ℝ) (hu : u ∈ Ico 0 lam₀) :
      poissonPmf u y ≤ Real.exp (-(a / 4) * B) := by
    have hyu : u ≤ (1 / 4 : ℝ) * y := by linarith only [hu.2, hleft, hy]
    have hp :=
      poissonPmf_le_fractional_upper_tail (r := 1 / 4) (by norm_num) (by norm_num) hu.1 hyu
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    rw [hs] at hp
    exact hp.trans (Real.exp_le_exp.mpr (by nlinarith only [hy]))
  calc
    _ ≤ ∫ _u in Ico 0 lam₀, Real.exp (-(a / 4) * B) ∂ρ := by
      apply integral_mono_ae (digammaMeasure_poisson_integrable hρ y).integrableOn (integrable_const _)
      change ∀ᵐ u ∂(ρ.restrict (Ico 0 lam₀)), poissonPmf u y ≤ Real.exp (-(a / 4) * B)
      rw [ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall hpt
    _ = (ρ (Ico 0 lam₀)).toReal * Real.exp (-(a / 4) * B) := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono (digammaMeasure_Icc_lt_top hρ lam₀).ne (measure_mono Ico_subset_Icc_self))
        (Real.exp_pos _).le

/-- Uniform exponential bound on the out-of-range reference term in a
fixed fractional interior, with the actual digamma mixing law. -/
theorem digammaMeasure_outside_bulk_le_exp (hρ : DigammaInfDivInput)
    {lam₀ a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb₁ : b < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {B : ℝ}, 0 < B → lam₀ ≤ B → 4 * lam₀ ≤ a * B →
        ∀ {y : ℕ}, a * B ≤ (y : ℝ) → (y : ℝ) ≤ b * B →
          (∫ u in (Icc lam₀ B)ᶜ, poissonPmf u y ∂digammaMeasure hρ) ≤ C * Real.exp (-c * B) := by
  obtain ⟨K, c, hK, hc, hright⟩ := digammaMeasure_right_count_tail_le hρ hb hb₁
  let M := ((digammaMeasure hρ) (Icc 0 lam₀)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨M + K + 1, min (a / 4) c, by positivity, lt_min (by positivity) hc,
    fun {B} hB hlamB hleft {y} hy₁ hy₂ => ?_⟩
  have hint := digammaMeasure_poisson_integrable hρ y
  have hcompl : (Icc lam₀ B)ᶜ = Iio lam₀ ∪ Ioi B := by
    ext u
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hdisj : Disjoint (Iio lam₀) (Ioi B) :=
    Set.disjoint_left.mpr fun _ hu hv => (not_lt_of_ge hlamB) (hv.trans hu)
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hlow := digammaMeasure_left_count_tail_le hρ hleft hy₁
  change (∫ u in Iio lam₀, poissonPmf u y ∂digammaMeasure hρ) ≤
    M * Real.exp (-(a / 4) * B) at hlow
  have hhigh := hright hB hy₂
  have hcompL : Real.exp (-(a / 4) * B) ≤ Real.exp (-(min (a / 4) c) * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hB.le)
  have hcompR : Real.exp (-c * B) ≤ Real.exp (-(min (a / 4) c) * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hB.le)
  change _ ≤ (M + K + 1) * Real.exp (-(min (a / 4) c) * B)
  nlinarith only [hlow, hhigh,
    mul_le_mul_of_nonneg_left hcompL hM, mul_le_mul_of_nonneg_left hcompR hK,
    Real.exp_pos (-(min (a / 4) c) * B)]

run_cmd do
  for declaration in #[``poissonPmf_le_fractional_lower_tail, ``poissonPmf_le_fractional_upper_tail,
      ``digammaMeasure_exp_neg_lintegral_lt_top, ``digammaMeasure_right_count_tail_le,
      ``digammaMeasure_left_count_tail_le, ``digammaMeasure_outside_bulk_le_exp] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
