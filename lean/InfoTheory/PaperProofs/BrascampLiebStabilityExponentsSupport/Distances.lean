import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Data
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.ConditionalProbability

/-! # Relations between the distances: Hellinger, `L¹`, Pinsker, conditioning -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Set
open scoped ENNReal RealInnerProductSpace

/-- Elementary Pinsker scalar inequality: `3(t - 1)² / (2(t + 2)) ≤ t ln t - t + 1` for `t ≥ 0`. -/
theorem scalar_pinsker_bound {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 / (2 * (t + 2)) ≤ InformationTheory.klFun t := by
  unfold InformationTheory.klFun
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num
  · -- Consider g(s) = s log s - s + 1 - 3(s-1)^2 / (2(s+2)) on (0, ∞)
    -- g'(s) = log s - 3(s-1)(s+5)/(2(s+2)^2), g''(s) = (s-1)^2(s+8)/(s(s+2)^3) ≥ 0
    let g : ℝ → ℝ := fun s => s * Real.log s - s + 1 - 3 * (s - 1) ^ 2 / (2 * (s + 2))
    let g' : ℝ → ℝ := fun s => Real.log s - 3 * (s - 1) * (s + 5) / (2 * (s + 2) ^ 2)
    have hg_deriv : ∀ s > (0 : ℝ), HasDerivAt g (g' s) s := fun s hs => by
      have hs2 : s + 2 ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s => s * Real.log s - s + 1) (Real.log s) s := by
        have h' : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (1 * Real.log s + s * s⁻¹ - 1) s :=
          (((hasDerivAt_id s).mul (Real.hasDerivAt_log hs.ne')).sub (hasDerivAt_id s)).add_const 1
        convert h' using 1
        field_simp [hs.ne']
        ring
      have h2 : HasDerivAt (fun s => 3 * (s - 1) ^ 2 / (2 * (s + 2)))
          (3 * (s - 1) * (s + 5) / (2 * (s + 2) ^ 2)) s := by
        have hnum : HasDerivAt (fun x : ℝ => 3 * (x - 1) ^ 2) (6 * (s - 1)) s := by
          have h' : HasDerivAt (fun x : ℝ => 3 * (x - 1) ^ 2) (3 * (2 * (s - 1) ^ 1 * 1)) s :=
            (((hasDerivAt_id s).sub_const 1).pow 2).const_mul 3
          convert h' using 1; ring
        have hden : HasDerivAt (fun x : ℝ => 2 * (x + 2)) 2 s := by
          have h' : HasDerivAt (fun x : ℝ => 2 * (x + 2)) (2 * 1) s :=
            ((hasDerivAt_id s).add_const 2).const_mul 2
          convert h' using 1; ring
        have hq := hnum.div hden (by positivity : 2 * (s + 2) ≠ 0)
        convert hq using 1
        field_simp [hs2]
        ring
      exact h1.sub h2
    have hg'_deriv : ∀ s > (0 : ℝ),
        HasDerivAt g' ((s - 1) ^ 2 * (s + 8) / (s * (s + 2) ^ 3)) s := fun s hs => by
      have hs2 : s + 2 ≠ 0 := by linarith
      have h1 := Real.hasDerivAt_log hs.ne'
      have h2 : HasDerivAt (fun s => 3 * (s - 1) * (s + 5) / (2 * (s + 2) ^ 2))
          (27 / (s + 2) ^ 3) s := by
        have hnum : HasDerivAt (fun x : ℝ => 3 * (x - 1) * (x + 5)) (6 * (s + 2)) s := by
          have h' : HasDerivAt (fun x : ℝ => (3 * (x - 1)) * (x + 5))
              ((3 * 1) * (s + 5) + (3 * (s - 1)) * 1) s :=
            ((((hasDerivAt_id s).sub_const 1).const_mul 3).mul ((hasDerivAt_id s).add_const 5))
          convert h' using 1; ring
        have hden : HasDerivAt (fun x : ℝ => 2 * (x + 2) ^ 2) (4 * (s + 2)) s := by
          have h' : HasDerivAt (fun x : ℝ => 2 * (x + 2) ^ 2) (2 * (2 * (s + 2) ^ 1 * 1)) s :=
            (((hasDerivAt_id s).add_const 2).pow 2).const_mul 2
          convert h' using 1; ring
        have hq := hnum.div hden (by positivity : 2 * (s + 2) ^ 2 ≠ 0)
        convert hq using 1
        field_simp [hs2]
        ring
      convert h1.sub h2 using 1
      field_simp [hs.ne', hs2]
      ring
    have hg'_mono : MonotoneOn g' (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun s hs => (hg'_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : 0 < s := interior_subset hs
          rw [(hg'_deriv s hs').deriv]
          positivity)
    have hg'_one : g' 1 = 0 := by simp [g']
    have hg_one : g 1 = 0 := by simp [g]
    have hg_nonneg : 0 ≤ g t := by
      rcases le_total 1 t with h1t | ht1
      · have hmono : MonotoneOn g (Ici 1) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 1)
            (fun s hs => (hg_deriv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt)
            (fun s hs => (hg_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              have hs1 : 1 ≤ s := interior_subset hs
              rw [(hg_deriv s (lt_of_lt_of_le zero_lt_one hs1)).deriv]
              rw [← hg'_one]
              exact hg'_mono (show (0 : ℝ) < 1 by norm_num) (lt_of_lt_of_le zero_lt_one hs1) hs1)
        rw [← hg_one]
        exact hmono (mem_Ici.mpr (le_refl 1)) h1t h1t
      · have hanti : AntitoneOn g (Ioc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun s hs => (hg_deriv s hs.1).continuousAt.continuousWithinAt)
            (fun s hs => (hg_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              have hs' := interior_subset hs
              rw [(hg_deriv s hs'.1).deriv]
              rw [← hg'_one]
              exact hg'_mono hs'.1 (show (0 : ℝ) < 1 by norm_num) hs'.2)
        rw [← hg_one]
        exact hanti ⟨ht_pos, ht1⟩ ⟨zero_lt_one, le_refl 1⟩ ht1
    change 0 ≤ t * Real.log t - t + 1 - 3 * (t - 1) ^ 2 / (2 * (t + 2)) at hg_nonneg
    linarith


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem eLpNorm_two_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  norm_num

theorem lintegral_ofReal_dens {μ : Measure V} [IsProbabilityMeasure μ] (h : μ ≪ volume) :
    ∫⁻ x, ENNReal.ofReal (dens μ x) = 1 := by
  have h1 : (fun x => ENNReal.ofReal (dens μ x)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [lintegral_congr_ae h1, Measure.lintegral_rnDeriv h, measure_univ]

theorem measurable_sqrt_dens_sub (μ ν : Measure V) :
    Measurable (fun x => √(dens μ x) - √(dens ν x)) :=
  (measurable_dens μ).sqrt.sub (measurable_dens ν).sqrt

theorem hellDist_triangle (μ ν ρ : Measure V) :
    hellDist μ ρ ≤ hellDist μ ν + hellDist ν ρ := by
  have h := eLpNorm_add_le (μ := (volume : Measure V)) (p := 2)
    (f := fun x => √(dens μ x) - √(dens ν x)) (g := fun x => √(dens ν x) - √(dens ρ x))
    (by norm_num)
  have he : ((fun x => √(dens μ x) - √(dens ν x)) + fun x => √(dens ν x) - √(dens ρ x)) =
      fun x => √(dens μ x) - √(dens ρ x) := by ext x; simp
  rwa [he] at h

/-- `H(p, q)² ≤ ‖p - q‖₁`. -/
theorem hellDist_le_sqrt_l1Dist (μ ν : Measure V) :
    hellDist μ ν ≤ (l1Dist μ ν) ^ (1 / 2 : ℝ) := by
  unfold hellDist l1Dist
  rw [eLpNorm_two_eq (measurable_sqrt_dens_sub μ ν).aestronglyMeasurable]
  gcongr with x
  rw [enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hp := dens_nonneg μ x
  have hq := dens_nonneg ν x
  set a := √(dens μ x) with ha
  set b := √(dens ν x) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  rw [← Real.sq_sqrt hp, ← Real.sq_sqrt hq, ← ha, ← hb]
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0), rpow_two, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- `‖p - q‖₁ ≤ 2 H(p, q)` for probability densities. -/
theorem l1Dist_le_two_hellDist {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) : l1Dist μ ν ≤ 2 * hellDist μ ν := by
  have hm := measurable_sqrt_dens_sub μ ν
  have hs : Measurable (fun x => √(dens μ x) + √(dens ν x)) :=
    (measurable_dens μ).sqrt.add (measurable_dens ν).sqrt
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
    (p := 2) (q := 2) (by exact Real.HolderConjugate.two_two)
    (f := fun x => ‖√(dens μ x) - √(dens ν x)‖ₑ)
    (g := fun x => ‖√(dens μ x) + √(dens ν x)‖ₑ) hm.enorm.aemeasurable hs.enorm.aemeasurable
  have h2 : (∫⁻ x, ‖√(dens μ x) + √(dens ν x)‖ₑ ^ (2 : ℝ)) ≤ 4 := by
    calc _ ≤ ∫⁻ x, (2 * ENNReal.ofReal (dens μ x) + 2 * ENNReal.ofReal (dens ν x)) := by
          refine lintegral_mono fun x => ?_
          have hp := dens_nonneg μ x
          have hq := dens_nonneg ν x
          rw [enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
            rpow_two, sq_abs]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (√(dens μ x) - √(dens ν x))]
      _ = 4 := by
          rw [lintegral_add_left ((measurable_dens μ).ennreal_ofReal.const_mul _),
            lintegral_const_mul _ (measurable_dens μ).ennreal_ofReal,
            lintegral_const_mul _ (measurable_dens ν).ennreal_ofReal,
            lintegral_ofReal_dens hμ, lintegral_ofReal_dens hν]
          norm_num
  have h3 : ((4 : ℝ≥0∞)) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
    norm_num
  unfold hellDist
  rw [eLpNorm_two_eq hm.aestronglyMeasurable]
  calc l1Dist μ ν = ∫⁻ x, ((fun x => ‖√(dens μ x) - √(dens ν x)‖ₑ) *
        fun x => ‖√(dens μ x) + √(dens ν x)‖ₑ) x := by
        refine lintegral_congr fun x => ?_
        rw [Pi.mul_apply, ← enorm_mul, enorm_eq_ofReal_abs]
        congr 2
        nlinarith [Real.sq_sqrt (dens_nonneg μ x), Real.sq_sqrt (dens_nonneg ν x)]
    _ ≤ _ := h1
    _ ≤ (∫⁻ x, ‖√(dens μ x) - √(dens ν x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by rw [h3, mul_comm]

/-- **Pinsker's inequality** `‖p - q‖₁ ≤ √(2 D(p ‖ q))`. -/
theorem l1Dist_le_pinsker {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν ≪ volume) : l1Dist μ ν ≤ (2 * klDiv μ ν) ^ (1 / 2 : ℝ) := by
  by_cases hac : μ ≪ ν
  swap
  · rw [klDiv_of_not_ac hac]
    simp
  set t : V → ℝ := fun x => (μ.rnDeriv ν x).toReal with ht
  have hmt : Measurable t := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have ht0 : ∀ x, 0 ≤ t x := fun x => ENNReal.toReal_nonneg
  have hd : ∀ᵐ x, dens μ x = t x * dens ν x := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := (volume : Measure V)) hac] with x hx
    unfold dens
    rw [← hx, Pi.mul_apply, ENNReal.toReal_mul]
  have h1 : l1Dist μ ν = ∫⁻ x, ENNReal.ofReal |t x - 1| ∂ν := by
    have hw := lintegral_rnDeriv_mul hν (f := fun x => ENNReal.ofReal |t x - 1|)
      ((continuous_abs.measurable.comp (hmt.sub_const 1)).ennreal_ofReal.aemeasurable)
    rw [← hw]
    refine lintegral_congr_ae ?_
    filter_upwards [hd, Measure.rnDeriv_lt_top ν volume] with x hx hf
    rw [hx, ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    change |t x * dens ν x - dens ν x| = dens ν x * |t x - 1|
    rw [show t x * dens ν x - dens ν x = dens ν x * (t x - 1) by ring, abs_mul,
      abs_of_nonneg (dens_nonneg ν x)]
  have hmk : Measurable (fun x => klFun (t x)) := measurable_klFun.comp hmt
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (f := fun x => ENNReal.ofReal √(2 / 3 * (t x + 2)))
    (g := fun x => ENNReal.ofReal √(klFun (t x)))
    (((hmt.add_const 2).const_mul _).sqrt.ennreal_ofReal.aemeasurable)
    (hmk.sqrt.ennreal_ofReal.aemeasurable)
  have sq1 : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal √y ^ (2 : ℝ) = ENNReal.ofReal y := fun y hy => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), rpow_two,
      Real.sq_sqrt hy]
  have h3 : ∫⁻ x, ENNReal.ofReal √(2 / 3 * (t x + 2)) ^ (2 : ℝ) ∂ν = 2 := by
    have : ∀ x, ENNReal.ofReal √(2 / 3 * (t x + 2)) ^ (2 : ℝ) =
        ENNReal.ofReal (2 / 3) * ENNReal.ofReal (t x) + ENNReal.ofReal (4 / 3) := fun x => by
      rw [sq1 _ (by have := ht0 x; positivity), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (ht0 x)) (by norm_num)]
      congr 1; ring
    simp_rw [this]
    have h4 : ∫⁻ x, ENNReal.ofReal (t x) ∂ν = 1 := by
      have h1 : (fun x => ENNReal.ofReal (t x)) =ᵐ[ν] μ.rnDeriv ν := by
        filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      rw [lintegral_congr_ae h1, Measure.lintegral_rnDeriv hac, measure_univ]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmt.ennreal_ofReal, h4,
      lintegral_const, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num)]
    norm_num
  have h5 : ∫⁻ x, ENNReal.ofReal √(klFun (t x)) ^ (2 : ℝ) ∂ν = klDiv μ ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    exact lintegral_congr fun x => sq1 _ (klFun_nonneg (ht0 x))
  rw [h3, h5, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h2
  rw [h1]
  refine le_trans (lintegral_mono fun x => ?_) h2
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul
    (by have := ht0 x; positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine Real.abs_le_sqrt ?_
  have h6 := scalar_pinsker_bound (ht0 x)
  have h7 : 0 < 2 * (t x + 2) := by have := ht0 x; positivity
  rw [div_le_iff₀ h7] at h6
  nlinarith

/-- Bounded test functions are controlled by the `L¹` distance. -/
theorem enorm_integral_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) {g : V → E} (hg : StronglyMeasurable g)
    (hb : ∀ x, ‖g x‖ ≤ 1) : ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ l1Dist μ ν := by
  have key : ∀ (τ : Measure V) [IsProbabilityMeasure τ], τ ≪ volume →
      Integrable (fun x => dens τ x • g x) := fun τ _ hτ => by
    refine Integrable.mono' (g := dens τ) Measure.integrable_toReal_rnDeriv ?_ ?_
    · exact ((measurable_dens τ).stronglyMeasurable.smul hg).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      rw [norm_smul, norm_of_nonneg (dens_nonneg τ x)]
      exact mul_le_of_le_one_right (dens_nonneg τ x) (hb x)
  have e : ∫ x, g x ∂μ - ∫ x, g x ∂ν = ∫ x, (dens μ x - dens ν x) • g x := by
    rw [← integral_rnDeriv_smul hμ, ← integral_rnDeriv_smul hν]
    refine (integral_sub (key μ hμ) (key ν hν)).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun x => (sub_smul _ _ _).symm)
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  rw [enorm_smul, enorm_eq_ofReal_abs]
  have : ‖g x‖ₑ ≤ 1 := by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hb x)
  exact mul_le_of_le_one_right zero_le this

/-- Conditioning on an event moves a law by at most twice the excluded mass. -/
theorem l1Dist_cond_le {μ : Measure V} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {A : Set V}
    (hA : MeasurableSet A) (h0 : μ A ≠ 0) : l1Dist μ (μ[|A]) ≤ 2 * μ Aᶜ := by
  have ht : μ A ≠ ∞ := measure_ne_top _ _
  have hi : (μ A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h0
  set a := (μ A).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos h0 ht
  have ha1 : a ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A))
  have hd : ∀ᵐ x, dens (μ[|A]) x = a⁻¹ * A.indicator (dens μ) x := by
    have h1 := Measure.rnDeriv_smul_left_of_ne_top (μ.restrict A) (volume : Measure V) hi
    have h2 := Measure.rnDeriv_restrict μ (volume : Measure V) hA
    filter_upwards [h1, h2] with x h1 h2
    unfold dens
    change (((μ A)⁻¹ • μ.restrict A).rnDeriv volume x).toReal = _
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  have hw : ∀ B, MeasurableSet B → ∫⁻ x in B, ENNReal.ofReal (dens μ x) = μ B := fun B _ => by
    have h1 : (fun x => ENNReal.ofReal (dens μ x)) =ᵐ[volume.restrict B] μ.rnDeriv volume := by
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top μ volume)] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [lintegral_congr_ae h1, Measure.setLIntegral_rnDeriv hμ]
  have hinv : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha1
  unfold l1Dist
  rw [← lintegral_add_compl _ hA]
  have e1 : ∫⁻ x in A, ENNReal.ofReal |dens μ x - dens (μ[|A]) x| =
      ENNReal.ofReal (a⁻¹ - 1) * μ A := by
    rw [← hw A hA, ← lintegral_const_mul _ (measurable_dens μ).ennreal_ofReal]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hd] with x hx hxA
    rw [hx, indicator_of_mem hxA, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    rw [show dens μ x - a⁻¹ * dens μ x = -((a⁻¹ - 1) * dens μ x) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by linarith) (dens_nonneg _ _))]
  have e2 : ∫⁻ x in Aᶜ, ENNReal.ofReal |dens μ x - dens (μ[|A]) x| = μ Aᶜ := by
    rw [← hw _ hA.compl]
    refine setLIntegral_congr_fun_ae hA.compl ?_
    filter_upwards [hd] with x hx hxA
    rw [hx, indicator_of_notMem hxA, mul_zero, sub_zero, abs_of_nonneg (dens_nonneg _ _)]
  have e3 : ENNReal.ofReal (a⁻¹ - 1) * μ A = μ Aᶜ := by
    rw [prob_compl_eq_one_sub hA, ← ENNReal.ofReal_toReal ht, ← ha,
      ← ENNReal.ofReal_mul (by linarith), sub_mul, inv_mul_cancel₀ ha0.ne', one_mul,
      ENNReal.ofReal_sub _ ha0.le, ENNReal.ofReal_one]
  rw [e1, e2, e3, two_mul]

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
