import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chi-Square Integration by Parts, CLT, and Gaussian Convolution Identities

Shared analytic toolkit for `LocalLimit.lean` (Lemma 3) and `ConeExpansion.lean` (Appendix D):
1. `ibp_density_diff`: Fubini-based integration by parts comparing two probability-mass-1
   integrable densities `p₁, p₂` against any function `h(y) = c + ∫_{-∞}^y h'(x) dx` with `h' ∈ L¹`.
2. `chiSqNormPDF`: density of `X = (H - m) / √(2m)` for `H ~ χ²_m`, and its specialization
   of `ibp_density_diff`.
3. `chiSq_clt`: uniform CLT `sup_x |chiSqNormCDF (n-1) x - Phi x| → 0` deduced from
   `FellerEdgeworthInput`.
4. Exact Gaussian convolution identities `integral_phi_mul_phi` and `integral_Phi_mul_phi`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. General Fubini Integration by Parts -/

/-- For any `p ∈ L¹(ℝ)` with `∫ p = 1`, `h' ∈ L¹(ℝ)`, and `h(y) = c + ∫_{-∞}^y h'(x) dx`,
we have `∫ y, h(y) p(y) = c + ∫ x, h'(x) (1 - ∫_{y ≤ x} p(y))`. -/
lemma integral_mul_eq_const_add_ibp {p h h' : ℝ → ℝ} {c : ℝ}
    (hp_int : Integrable p volume) (hp_one : ∫ y, p y = 1)
    (hh'_int : Integrable h' volume)
    (hh_eq : ∀ y : ℝ, h y = c + ∫ x in Iic y, h' x) :
    ∫ y, h y * p y = c + ∫ x, h' x * (1 - ∫ y in Iic x, p y) := by
  have h_prod_int : Integrable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then h' z.1 * p z.2 else 0)
      (volume.prod volume) := by
    have hdom : Integrable (fun z : ℝ × ℝ => |h' z.1| * |p z.2|) (volume.prod volume) :=
      hh'_int.norm.mul_prod hp_int.norm
    refine hdom.mono' ?_ ?_
    · have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} :=
        isClosed_le continuous_fst continuous_snd |>.measurableSet
      have hmul : AEStronglyMeasurable (fun z : ℝ × ℝ => h' z.1 * p z.2) (volume.prod volume) :=
        (hh'_int.aestronglyMeasurable.comp_fst).mul (hp_int.aestronglyMeasurable.comp_snd)
      have h_ind : (fun z : ℝ × ℝ => if z.1 ≤ z.2 then h' z.1 * p z.2 else 0) =
          {z : ℝ × ℝ | z.1 ≤ z.2}.indicator (fun z => h' z.1 * p z.2) := by
        ext z; by_cases h : z.1 ≤ z.2 <;> simp [Set.indicator, h]
      rw [h_ind]; exact hmul.indicator hmeas
    · filter_upwards with z
      by_cases hz : z.1 ≤ z.2
      · simp [hz, Real.norm_eq_abs]
      · simp [hz]; positivity
  have h_inner_y : ∀ y : ℝ, (∫ x in Iic y, h' x) * p y =
      ∫ x, (if x ≤ y then h' x * p y else 0) := by
    intro y
    rw [← integral_mul_const]
    have h_ind : (fun x : ℝ => if x ≤ y then h' x * p y else 0) =
        (Iic y).indicator (fun x => h' x * p y) := by
      ext x; by_cases hx : x ≤ y <;> simp [Set.indicator, hx]
    rw [h_ind, integral_indicator measurableSet_Iic]
  have h_inner_x : ∀ x : ℝ, ∫ y, (if x ≤ y then h' x * p y else 0) =
      h' x * (1 - ∫ y in Iic x, p y) := by
    intro x
    have h_ind : (fun y : ℝ => if x ≤ y then h' x * p y else 0) =
        (Ici x).indicator (fun y => h' x * p y) := by
      ext y; by_cases hy : x ≤ y <;> simp [Set.indicator, hy]
    rw [h_ind, integral_indicator measurableSet_Ici, integral_const_mul]
    congr 1
    have h_ioi : ∫ y in Ici x, p y = ∫ y in Ioi x, p y :=
      MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [h_ioi]
    have h_split : (∫ y in Iic x, p y) + (∫ y in Ioi x, p y) = ∫ y, p y := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hp_int.integrableOn hp_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    linarith [hp_one]
  have h_int_prod_y : Integrable (fun y : ℝ => (∫ x in Iic y, h' x) * p y) volume := by
    have := h_prod_int.integral_prod_right
    refine this.congr (Filter.Eventually.of_forall fun y => (h_inner_y y).symm)
  calc
    ∫ y, h y * p y = ∫ y, (c * p y + (∫ x in Iic y, h' x) * p y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hh_eq y]; ring)
    _ = (∫ y, c * p y) + ∫ y, (∫ x in Iic y, h' x) * p y :=
        integral_add (hp_int.const_mul c) h_int_prod_y
    _ = c + ∫ y, ∫ x, (if x ≤ y then h' x * p y else 0) := by
        rw [integral_const_mul, hp_one, mul_one]
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall h_inner_y)
    _ = c + ∫ x, ∫ y, (if x ≤ y then h' x * p y else 0) := by
        congr 1; exact (MeasureTheory.integral_integral_swap h_prod_int).symm
    _ = c + ∫ x, h' x * (1 - ∫ y in Iic x, p y) := by
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall h_inner_x)

/-- Difference form of Fubini integration by parts for two mass-1 integrable densities `p₁, p₂`. -/
lemma ibp_density_diff {p₁ p₂ h h' : ℝ → ℝ} {c : ℝ}
    (hp₁_int : Integrable p₁ volume) (hp₁_one : ∫ y, p₁ y = 1)
    (hp₂_int : Integrable p₂ volume) (hp₂_one : ∫ y, p₂ y = 1)
    (hh'_int : Integrable h' volume)
    (hh_eq : ∀ y : ℝ, h y = c + ∫ x in Iic y, h' x) :
    (∫ y, h y * p₁ y) - (∫ y, h y * p₂ y) =
      - ∫ x, h' x * ((∫ y in Iic x, p₁ y) - (∫ y in Iic x, p₂ y)) := by
  rw [integral_mul_eq_const_add_ibp hp₁_int hp₁_one hh'_int hh_eq,
    integral_mul_eq_const_add_ibp hp₂_int hp₂_one hh'_int hh_eq]
  have h1 : Integrable (fun x : ℝ => h' x * (1 - ∫ y in Iic x, p₁ y)) volume := by
    have hbd : ∀ x, |1 - ∫ y in Iic x, p₁ y| ≤ 1 + ∫ y, |p₁ y| := fun x => by
      have hle : |∫ y in Iic x, p₁ y| ≤ ∫ y, |p₁ y| := by
        calc
          |∫ y in Iic x, p₁ y| ≤ ∫ y in Iic x, |p₁ y| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Iic x)) p₁
          _ ≤ ∫ y, |p₁ y| := setIntegral_le_integral hp₁_int.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      have := abs_sub (1 : ℝ) (∫ y in Iic x, p₁ y)
      rw [abs_one] at this; linarith
    refine (hh'_int.norm.mul_const (1 + ∫ y, |p₁ y|)).mono' ?_ ?_
    · refine hh'_int.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub ?_)
      have hcont : Continuous (fun x : ℝ => ∫ y in Iic x, p₁ y) := by
        have h_ind : ∀ x : ℝ, ∫ y in Iic x, p₁ y = ∫ y, (Iic x).indicator p₁ y :=
          fun x => (integral_indicator measurableSet_Iic).symm
        simp_rw [h_ind]
        refine continuous_iff_continuousAt.mpr fun x₀ => ?_
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y => |p₁ y|)
          ?_ ?_ hp₁_int.abs ?_
        · filter_upwards with x
          exact hp₁_int.aestronglyMeasurable.indicator measurableSet_Iic
        · filter_upwards with x
          filter_upwards with y
          by_cases hy : y ≤ x <;> simp [Set.indicator, hy, Real.norm_eq_abs]
        · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x₀ := by
            rw [ae_iff]; simp
          filter_upwards [hne] with y hy
          rcases lt_or_gt_of_ne hy with hlt | hgt
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioi_mem_nhds hlt] with x hx
            simp [Set.indicator, le_of_lt hx.out, le_of_lt hlt]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Iio_mem_nhds hgt] with x hx
            simp [Set.indicator, not_le.mpr hx.out, not_le.mpr hgt]
      exact hcont.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
  have h2 : Integrable (fun x : ℝ => h' x * (1 - ∫ y in Iic x, p₂ y)) volume := by
    have hbd : ∀ x, |1 - ∫ y in Iic x, p₂ y| ≤ 1 + ∫ y, |p₂ y| := fun x => by
      have hle : |∫ y in Iic x, p₂ y| ≤ ∫ y, |p₂ y| := by
        calc
          |∫ y in Iic x, p₂ y| ≤ ∫ y in Iic x, |p₂ y| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Iic x)) p₂
          _ ≤ ∫ y, |p₂ y| := setIntegral_le_integral hp₂_int.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      have := abs_sub (1 : ℝ) (∫ y in Iic x, p₂ y)
      rw [abs_one] at this; linarith
    refine (hh'_int.norm.mul_const (1 + ∫ y, |p₂ y|)).mono' ?_ ?_
    · refine hh'_int.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub ?_)
      have hcont : Continuous (fun x : ℝ => ∫ y in Iic x, p₂ y) := by
        have h_ind : ∀ x : ℝ, ∫ y in Iic x, p₂ y = ∫ y, (Iic x).indicator p₂ y :=
          fun x => (integral_indicator measurableSet_Iic).symm
        simp_rw [h_ind]
        refine continuous_iff_continuousAt.mpr fun x₀ => ?_
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y => |p₂ y|)
          ?_ ?_ hp₂_int.abs ?_
        · filter_upwards with x
          exact hp₂_int.aestronglyMeasurable.indicator measurableSet_Iic
        · filter_upwards with x
          filter_upwards with y
          by_cases hy : y ≤ x <;> simp [Set.indicator, hy, Real.norm_eq_abs]
        · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x₀ := by
            rw [ae_iff]; simp
          filter_upwards [hne] with y hy
          rcases lt_or_gt_of_ne hy with hlt | hgt
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioi_mem_nhds hlt] with x hx
            simp [Set.indicator, le_of_lt hx.out, le_of_lt hlt]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Iio_mem_nhds hgt] with x hx
            simp [Set.indicator, not_le.mpr hx.out, not_le.mpr hgt]
      exact hcont.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
  rw [add_sub_add_left_eq_sub, ← integral_sub h1 h2, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- Quantitative bound from `ibp_density_diff`: if `|F₁(x) - F₂(x)| ≤ δ` everywhere, then
`|∫ h p₁ - ∫ h p₂| ≤ δ * ∫ |h'|`. -/
lemma ibp_density_diff_bound {p₁ p₂ h h' : ℝ → ℝ} {c δ : ℝ}
    (hp₁_int : Integrable p₁ volume) (hp₁_one : ∫ y, p₁ y = 1)
    (hp₂_int : Integrable p₂ volume) (hp₂_one : ∫ y, p₂ y = 1)
    (hh'_int : Integrable h' volume)
    (hh_eq : ∀ y : ℝ, h y = c + ∫ x in Iic y, h' x)
    (hδ : ∀ x : ℝ, |(∫ y in Iic x, p₁ y) - (∫ y in Iic x, p₂ y)| ≤ δ) :
    |(∫ y, h y * p₁ y) - (∫ y, h y * p₂ y)| ≤ δ * ∫ x, |h' x| := by
  rw [ibp_density_diff hp₁_int hp₁_one hp₂_int hp₂_one hh'_int hh_eq, abs_neg]
  calc
    |∫ x, h' x * ((∫ y in Iic x, p₁ y) - (∫ y in Iic x, p₂ y))|
      ≤ ∫ x, |h' x * ((∫ y in Iic x, p₁ y) - (∫ y in Iic x, p₂ y))| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x => h' x * ((∫ y in Iic x, p₁ y) - (∫ y in Iic x, p₂ y)))
    _ ≤ ∫ x, |h' x| * δ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hh'_int.abs.mul_const δ) (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hδ x) (abs_nonneg _)
    _ = δ * ∫ x, |h' x| := by rw [integral_mul_const, mul_comm]

/-! ### 2. Normalized Chi-Square Density `chiSqNormPDF` -/

/-- Density of the normalized chi-square variable `X = (H - m) / √(2m)`, `H ~ χ²_m`. -/
def chiSqNormPDF (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * (m : ℝ)) * chiSqPDF m ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)

lemma integrable_chiSqPDF {k : ℕ} (hk : 1 ≤ k) : Integrable (chiSqPDF k) volume := by
  have h_on := integrableOn_chiSqPDF hk
  rw [← integrable_indicator_iff measurableSet_Ioi] at h_on
  refine h_on.congr (Filter.Eventually.of_forall fun h => ?_)
  by_cases hh : 0 < h
  · simp [Set.indicator, hh]
  · simp [Set.indicator, hh, chiSqPDF]

lemma integrable_chiSqNormPDF {m : ℕ} (hm : 1 ≤ m) : Integrable (chiSqNormPDF m) volume := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Integrable (fun x : ℝ => chiSqPDF m ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)) volume := by
    have h := (integrable_chiSqPDF hm).comp_add_left (m : ℝ)
    exact h.comp_mul_left' hs.ne'
  exact h1.const_mul _

lemma integral_chiSqNormPDF_eq_one {m : ℕ} (hm : 1 ≤ m) : ∫ x, chiSqNormPDF m x = 1 := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  unfold chiSqNormPDF
  rw [integral_const_mul]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ => chiSqPDF m ((m : ℝ) + y)) (Real.sqrt (2 * (m : ℝ)))
  simp only [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hcomp
  rw [hcomp, integral_add_left_eq_self (chiSqPDF m) (m : ℝ)]
  have hmul : Real.sqrt (2 * (m : ℝ)) * ((Real.sqrt (2 * (m : ℝ)))⁻¹ * ∫ y, chiSqPDF m y) =
      ∫ y, chiSqPDF m y := by field_simp [hs.ne']
  rw [hmul]
  have h_eq : ∫ y, chiSqPDF m y = ∫ y in Ioi (0 : ℝ), chiSqPDF m y := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : 0 < y <;> simp [Set.indicator, hy, chiSqPDF]
  rw [h_eq, integral_chiSqPDF_eq_one hm]

lemma integral_Iic_chiSqNormPDF {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∫ y in Iic x, chiSqNormPDF m y = chiSqNormCDF m x := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  unfold chiSqNormPDF chiSqNormCDF
  rw [integral_const_mul, ← integral_indicator measurableSet_Iic]
  have h_ind : ∀ y : ℝ,
      (Iic x).indicator (fun z => chiSqPDF m ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * z)) y =
      (Iic ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)).indicator (chiSqPDF m)
        ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * y) := by
    intro y
    have hiff : y ≤ x ↔ (m : ℝ) + Real.sqrt (2 * (m : ℝ)) * y ≤ (m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x := by
      constructor <;> intro h <;> nlinarith
    by_cases hy : y ≤ x
    · simp only [Set.indicator, Set.mem_Iic, hy, hiff.mp hy, ↓reduceIte]
    · simp only [Set.indicator, Set.mem_Iic, hy, mt hiff.mpr hy, ↓reduceIte]
  simp_rw [h_ind]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun z : ℝ => (Iic ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)).indicator (chiSqPDF m) ((m : ℝ) + z))
    (Real.sqrt (2 * (m : ℝ)))
  simp only [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hcomp
  rw [hcomp, integral_add_left_eq_self _ (m : ℝ)]
  have hmul : Real.sqrt (2 * (m : ℝ)) * ((Real.sqrt (2 * (m : ℝ)))⁻¹ *
      ∫ z, (Iic ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)).indicator (chiSqPDF m) z) =
      ∫ z, (Iic ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)).indicator (chiSqPDF m) z := by
    field_simp [hs.ne']
  rw [hmul, integral_indicator measurableSet_Iic]
  have h_split : ∫ z in Iic ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x), chiSqPDF m z =
      ∫ z in Ioc (0 : ℝ) ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x), chiSqPDF m z := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : 0 < z
    · by_cases hzx : z ≤ (m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x
      · simp only [Set.indicator, Set.mem_Iic, Set.mem_Ioc, hz, hzx, and_self, ↓reduceIte]
      · simp only [Set.indicator, Set.mem_Iic, Set.mem_Ioc, hz, hzx, and_false, ↓reduceIte]
    · simp [Set.indicator, hz, chiSqPDF]
  rw [h_split]
  exact MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm

lemma integral_mul_chiSqNormPDF {m : ℕ} (hm : 1 ≤ m) (h : ℝ → ℝ) :
    ∫ x, h x * chiSqNormPDF m x =
      ∫ y in Ioi (0 : ℝ), h ((y - (m : ℝ)) / Real.sqrt (2 * (m : ℝ))) * chiSqPDF m y := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  unfold chiSqNormPDF
  have h1 : ∀ x : ℝ, h x * (Real.sqrt (2 * (m : ℝ)) * chiSqPDF m ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)) =
      Real.sqrt (2 * (m : ℝ)) *
        (h (((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x - (m : ℝ)) / Real.sqrt (2 * (m : ℝ))) *
          chiSqPDF m ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x)) := by
    intro x
    have hx : ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x - (m : ℝ)) / Real.sqrt (2 * (m : ℝ)) = x := by
      field_simp [hs.ne']; ring
    rw [hx]; ring
  simp_rw [h1]
  rw [integral_const_mul]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun z : ℝ => h (((m : ℝ) + z - (m : ℝ)) / Real.sqrt (2 * (m : ℝ))) * chiSqPDF m ((m : ℝ) + z))
    (Real.sqrt (2 * (m : ℝ)))
  simp only [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hcomp
  rw [hcomp, integral_add_left_eq_self
    (fun y => h ((y - (m : ℝ)) / Real.sqrt (2 * (m : ℝ))) * chiSqPDF m y) (m : ℝ)]
  have hmul : Real.sqrt (2 * (m : ℝ)) * ((Real.sqrt (2 * (m : ℝ)))⁻¹ *
      ∫ y, h ((y - (m : ℝ)) / Real.sqrt (2 * (m : ℝ))) * chiSqPDF m y) =
      ∫ y, h ((y - (m : ℝ)) / Real.sqrt (2 * (m : ℝ))) * chiSqPDF m y := by
    field_simp [hs.ne']
  rw [hmul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : 0 < y <;> simp [Set.indicator, hy, chiSqPDF]

/-! ### 3. Uniform CLT for `χ²_{n-1}` from `FellerEdgeworthInput` -/

lemma abs_one_sub_sq_mul_phi_le (x : ℝ) : |(1 - x ^ 2) * phi x| ≤ 2 := by
  have hphi_nn : 0 ≤ phi x := le_of_lt (phi_pos x)
  rw [abs_mul, abs_of_nonneg hphi_nn]
  have h1 : |1 - x ^ 2| ≤ 1 + x ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : (1 + x ^ 2) * Real.exp (-(x ^ 2) / 2) ≤ 2 := by
    have hexp : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
    have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    nlinarith
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
  unfold phi
  have hpi_inv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  calc
    |1 - x ^ 2| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))
      ≤ (1 + x ^ 2) * (1 * Real.exp (-(x ^ 2) / 2)) := by
          gcongr
    _ ≤ 2 := by simpa using h2

/-- Uniform CLT for `χ²_{n-1}` deduced directly from `FellerEdgeworthInput`. -/
lemma chiSq_clt (hF : FellerEdgeworthInput) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |chiSqNormCDF (n - 1) x - Phi x| ≤ ε := by
  intro ε hε
  have h1 := hF.chiSq_edgeworth (ε / 2) (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ (2 * Real.sqrt 2) / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ ε / 2 ∧
      (ε / 2) / Real.sqrt (n : ℝ) ≤ ε / 2 := by
    have ht : Tendsto (fun n : ℕ => (2 * Real.sqrt 2) / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
      have hden : Tendsto (fun n : ℕ => 3 * Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.comp hsub)
      exact tendsto_const_nhds.div_atTop hden
    filter_upwards [eventually_ge_atTop 2, ht.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with n hn hle
    refine ⟨hn, hle, ?_⟩
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
    exact div_le_self (by linarith) hsq1
  filter_upwards [h1, h2] with n hEdge ⟨_, hSkew, hRem⟩ x
  have hdiff : chiSqNormCDF (n - 1) x - Phi x =
      (chiSqNormCDF (n - 1) x - edgeworthPsi (n - 1) x) +
        (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) * ((1 - x ^ 2) * phi x) := by
    unfold edgeworthPsi; ring
  rw [hdiff]
  calc
    |(chiSqNormCDF (n - 1) x - edgeworthPsi (n - 1) x) +
        (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) * ((1 - x ^ 2) * phi x)|
      ≤ |chiSqNormCDF (n - 1) x - edgeworthPsi (n - 1) x| +
          |(Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) * ((1 - x ^ 2) * phi x)| := abs_add_le _ _
    _ ≤ (ε / 2) / Real.sqrt (n : ℝ) +
          (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) * |(1 - x ^ 2) * phi x| := by
          gcongr
          · exact hEdge x
          · rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ε / 2 + (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) * 2 := by
          gcongr
          exact abs_one_sub_sq_mul_phi_le x
    _ ≤ ε / 2 + ε / 2 := by
          have : Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ)) * 2 =
              2 * Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ)) := by ring
          linarith
    _ = ε := by ring

/-! ### 4. Exact Gaussian Convolution Identities -/

/-- Completing the square for `φ(u + σ x) φ(x)` with `B = √(1 + σ²)`. -/
lemma phi_mul_phi_complete_square {σ : ℝ} (u x : ℝ) :
    let B := Real.sqrt (1 + σ ^ 2)
    let μ := -(u * σ) / B ^ 2
    phi (u + σ * x) * phi x = (phi (u / B) / B) * (B * phi (B * (x - μ))) := by
  intro B μ
  have hB2_pos : 0 < 1 + σ ^ 2 := by positivity
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hB2 : B ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (le_of_lt hB2_pos)
  unfold phi
  have hexp : -((u + σ * x) ^ 2) / 2 + -(x ^ 2) / 2 =
      -((u / B) ^ 2) / 2 + -((B * (x - μ)) ^ 2) / 2 := by
    dsimp only [μ]
    field_simp [hB_pos.ne']
    have h4 : B ^ 4 = (1 + σ ^ 2) ^ 2 := by
      calc B ^ 4 = (B ^ 2) ^ 2 := by ring
      _ = (1 + σ ^ 2) ^ 2 := by rw [hB2]
    linear_combination (-(u ^ 2) - σ ^ 2 * x ^ 2 - x ^ 2) * hB2 + x ^ 2 * h4
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((u + σ * x) ^ 2) / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((u + σ * x) ^ 2) / 2 + -(x ^ 2) / 2) := by
          rw [Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((u / B) ^ 2) / 2 + -((B * (x - μ)) ^ 2) / 2) := by rw [hexp]
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((u / B) ^ 2) / 2) / B) *
          (B * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((B * (x - μ)) ^ 2) / 2))) := by
          rw [Real.exp_add]; field_simp [hB_pos.ne', hpi_ne]

/-- Exact Gaussian density convolution: `∫ φ(u + σ x) φ(x) dx = φ(u / √(1 + σ²)) / √(1 + σ²)`. -/
lemma integral_phi_mul_phi (σ u : ℝ) :
    ∫ x, phi (u + σ * x) * phi x =
      phi (u / Real.sqrt (1 + σ ^ 2)) / Real.sqrt (1 + σ ^ 2) := by
  set B := Real.sqrt (1 + σ ^ 2)
  set μ := -(u * σ) / B ^ 2
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have h_eq : (fun x => phi (u + σ * x) * phi x) =
      fun x => (phi (u / B) / B) * (B * phi (B * (x - μ))) :=
    funext fun x => phi_mul_phi_complete_square u x
  rw [h_eq, integral_const_mul, integral_const_mul]
  have hshift : ∫ x, phi (B * (x - μ)) = ∫ x, phi (B * x) :=
    integral_sub_right_eq_self (μ := volume) (fun y => phi (B * y)) μ
  rw [hshift]
  have hscale := MeasureTheory.Measure.integral_comp_mul_left phi B
  simp only [abs_of_pos (inv_pos.mpr hB_pos), smul_eq_mul] at hscale
  rw [hscale, integral_phi_eq_one, mul_one]
  field_simp [hB_pos.ne']

/-- Exact Gaussian CDF convolution: `∫ Φ(u + σ x) φ(x) dx = Φ(u / √(1 + σ²))`. -/
lemma integral_Phi_mul_phi (σ u : ℝ) :
    ∫ x, Phi (u + σ * x) * phi x = Phi (u / Real.sqrt (1 + σ ^ 2)) := by
  set B := Real.sqrt (1 + σ ^ 2)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  set G : ℝ → ℝ := fun v => ∫ x, Phi (v + σ * x) * phi x
  set H : ℝ → ℝ := fun v => Phi (v / B)
  -- Both G and H have the same derivative φ(v / B) / B everywhere
  have hG_deriv : ∀ v : ℝ, HasDerivAt G (phi (v / B) / B) v := by
    intro v
    rw [← integral_phi_mul_phi σ v]
    have hdiff : ∀ x : ℝ, ∀ v' : ℝ,
        HasDerivAt (fun w => Phi (w + σ * x) * phi x) (phi (v' + σ * x) * phi x) v' := by
      intro x v'
      have h1 := (hasDerivAt_Phi (v' + σ * x)).comp v' ((hasDerivAt_id' v').add_const (σ * x))
      simpa using h1.mul_const (phi x)
    have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (F := fun w x => Phi (w + σ * x) * phi x)
      (F' := fun w x => phi (w + σ * x) * phi x)
      (x₀ := v) (bound := phi) (μ := volume)
      univ_mem
      (Filter.Eventually.of_forall fun w =>
        ((Phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
          phi_continuous).aestronglyMeasurable)
      (by
        refine integrable_phi.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
        · exact ((Phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            phi_continuous).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (le_of_lt (phi_pos x)))]
          exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) (Phi_le_one _))
      (((phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        phi_continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x w _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (phi_pos _)) (le_of_lt (phi_pos _)))]
        have hphi_le1 : phi (w + σ * x) ≤ 1 := by
          unfold phi
          have h1 : Real.exp (-((w + σ * x) ^ 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
          nlinarith [Real.exp_pos (-((w + σ * x) ^ 2) / 2)]
        exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) hphi_le1)
      integrable_phi
      (Filter.Eventually.of_forall fun x w _ => hdiff x w)
    exact h_res.2
  have hH_deriv : ∀ v : ℝ, HasDerivAt H (phi (v / B) / B) v := by
    intro v
    have h1 := (hasDerivAt_Phi (v / B)).comp v ((hasDerivAt_id' v).div_const B)
    convert h1 using 1
    · ext x; rfl
    · ring
  -- Therefore G - H is constant
  have hconst : ∀ v : ℝ, G v - H v = G 0 - H 0 := by
    intro v
    have h0 : ∀ w : ℝ, deriv (fun t => G t - H t) w = 0 := fun w => by
      exact ((hG_deriv w).sub (hH_deriv w)).deriv.trans (sub_self _)
    exact is_const_of_deriv_eq_zero (fun w => ((hG_deriv w).sub (hH_deriv w)).differentiableAt) h0 v 0
  -- Both G(v) → 0 and H(v) → 0 as v → -∞
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    suffices h : Tendsto (fun v => ∫ x, Phi (v + σ * x) * phi x) atBot (𝓝 (∫ _x : ℝ, (0 : ℝ))) by
      simpa using h
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence phi ?_ ?_ integrable_phi ?_
    · filter_upwards with v
      exact ((Phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        phi_continuous).aestronglyMeasurable
    · filter_upwards with v
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (le_of_lt (phi_pos x)))]
      exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) (Phi_le_one _)
    · filter_upwards with x
      have hlin : Tendsto (fun v : ℝ => v + σ * x) atBot atBot :=
        tendsto_id.atBot_add tendsto_const_nhds
      simpa using (Phi_tendsto_zero_atBot.comp hlin).mul_const (phi x)
  have hH_bot : Tendsto H atBot (𝓝 0) := by
    have hdiv : Tendsto (fun v : ℝ => v / B) atBot atBot := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.atBot_mul_const (inv_pos.mpr hB_pos) tendsto_id
    exact Phi_tendsto_zero_atBot.comp hdiv
  have hdiff_bot : Tendsto (fun v => G v - H v) atBot (𝓝 0) := by
    simpa using hG_bot.sub hH_bot
  have hdiff_const : Tendsto (fun _ : ℝ => G 0 - H 0) atBot (𝓝 (G 0 - H 0)) := tendsto_const_nhds
  have h0_eq : G 0 - H 0 = 0 :=
    tendsto_nhds_unique hdiff_const (hdiff_bot.congr fun v => hconst v)
  linarith [hconst u]

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
