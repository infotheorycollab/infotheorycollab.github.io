import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.ConcreteInstantiations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Unconditional Theorem 4 (SLD Global Product-Reference Failure & Wigner–Yanase Failure)

This module closes **Handover Item 6** (Theorem 4(2) and Theorem 4(3)):
1. **Unconditional Wigner–Yanase Petz DPI** (`wyMonotoneMean : PetzMonotoneMean`):
   proved via the exact compact-interval resolvent identity
   `4 / (√a + √b)² = (16 / π) ∫_0^{π/2} (sin² θ cos² θ) / (a cos² θ + b sin² θ) dθ`
   plugged into `mkPetzMonotoneMeanOfIntegral`.
2. **Discharge `hbdd`** (`etaChiSq_set_bddAbove_of_monotoneMean`):
   for every `PetzMonotoneMean`, the contraction ratio set is bounded above by `1`.
3. **Theorem 4(2) unconditional** (`etaChiSq_dampPower_sld_lb_uncond`,
   `etaChiSqProdRef`, `etaChiSqProdRef_dampPower_sld_lb`,
   `etaChiSqProdRef_dampPower_sld_gt_single`, `etaChiSqProdRef_dampPower_sld_tendsto_one`).
4. **Theorem 4(3) unconditional** (`etaChiSq_damp_wy_eq_wySingleCopy`,
   `etaChiSq_dampPower_wy_twoCopy_lb_uncond`, `etaChiSq_dampPower_wy_nCopy_lb_uncond`,
   `wyCoherenceRatio_limit`, `wy_twoCopy_violation_uncond`, `wy_twoCopy_numeric_uncond`).
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Unconditional Wigner–Yanase Petz DPI (`wyMonotoneMean`) -/

private lemma integral_cos_sq_half_pi :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 4 := by
  let G : ℝ → ℝ := fun θ => θ / 2 + Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt G (Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
      have ha : HasDerivAt (fun x => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ ha
      exact (hs.div_const 4).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by rw [Real.cos_two_mul]; ring)
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  ring

private lemma integral_sin_sq_half_pi :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by
  have hrew : ∀ θ : ℝ, Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := fun θ => by
    linarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [hrew]
  have hci : IntervalIntegrable (fun θ => Real.cos θ ^ 2) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hci,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, integral_cos_sq_half_pi]
  ring

private lemma integral_inv_cos_sin_half_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹ =
      Real.pi / (2 * Real.sqrt (a * b)) := by
  let c : ℝ := Real.sqrt (b / a)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hb ha)
  have hc_sq : c ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
  let G : ℝ → ℝ := fun θ => (1 / Real.sqrt (a * b)) * Real.arctan (c * Real.tan θ)
  have hden_pos : ∀ θ : ℝ, 0 < a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := fun θ => by
    have h1 := Real.sin_sq_add_cos_sq θ
    have hmin : 0 < min a b := lt_min ha hb
    nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ), min_le_left a b, min_le_right a b]
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt G (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹ θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hmul := (Real.hasDerivAt_tan hcos_pos.ne').const_mul c
    have hatan := hmul.arctan
    have hG := hatan.const_mul (1 / Real.sqrt (a * b))
    refine hG.congr_deriv ?_
    have hab_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
    have hca : c / Real.sqrt (a * b) = 1 / a := by
      rw [div_eq_div_iff hab_pos.ne' ha.ne', one_mul]
      calc c * a = Real.sqrt (b / a) * Real.sqrt (a ^ 2) := by rw [Real.sqrt_sq ha.le]
        _ = Real.sqrt ((b / a) * a ^ 2) := (Real.sqrt_mul (div_pos hb ha).le _).symm
        _ = Real.sqrt (a * b) := by congr 1; field_simp [ha.ne']
    have hden_eq : (1 + (c * Real.tan θ) ^ 2) * Real.cos θ ^ 2 =
        (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) / a := by
      rw [mul_pow, hc_sq, Real.tan_eq_sin_div_cos, div_pow]
      field_simp [ha.ne', hcos_pos.ne']
    have h1 : 1 + (c * Real.tan θ) ^ 2 ≠ 0 := by positivity
    calc 1 / Real.sqrt (a * b) * (1 / (1 + (c * Real.tan θ) ^ 2) * (c * (1 / Real.cos θ ^ 2)))
        = (c / Real.sqrt (a * b)) * ((1 + (c * Real.tan θ) ^ 2) * Real.cos θ ^ 2)⁻¹ := by
          field_simp [hab_pos.ne', h1, hcos_pos.ne']
      _ = (1 / a) * ((a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) / a)⁻¹ := by rw [hca, hden_eq]
      _ = (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹ := by
          field_simp [ha.ne', (hden_pos θ).ne']
  have htend0 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt G 0 := by
      refine continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp ?_)
      exact continuousAt_const.mul (Real.continuousAt_tan.mpr (by simp))
    have h0 : G 0 = 0 := by simp [G]
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at h
  have htend1 : Tendsto G (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / (2 * Real.sqrt (a * b)))) := by
    have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
      have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
        simpa [Real.sin_pi_div_two] using
          (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
      have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with θ hθ
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hdiv := Filter.Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)
      refine hdiv.congr' ?_
      filter_upwards with θ
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]; rfl
    have hctan : Tendsto (fun θ => c * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos htan_top
    have hatan : Tendsto (fun θ => Real.arctan (c * Real.tan θ)) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hctan
    rw [show Real.pi / (2 * Real.sqrt (a * b)) = (1 / Real.sqrt (a * b)) * (Real.pi / 2) by ring]
    exact hatan.const_mul (1 / Real.sqrt (a * b))
  have hint : IntervalIntegrable (fun θ => (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ ?_ (fun θ _ => (hden_pos θ).ne')
    exact (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2)).add
      (continuousOn_const.mul (Real.continuous_sin.continuousOn.pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by positivity : (0 : ℝ) < Real.pi / 2)
    hderiv hint htend0 htend1
  simpa using hftc

private lemma wyMean_inv_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (wyMean.m a b)⁻¹ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((16 / Real.pi) * (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * (Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b)⁻¹ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden_pos : ∀ θ : ℝ, 0 < Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b := fun θ => by
    have h1 := Real.sin_sq_add_cos_sq θ
    have hmin : 0 < min a b := lt_min ha hb
    nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ), min_le_left a b, min_le_right a b]
  by_cases hab : a = b
  · subst hab
    have hsimp : ∀ θ : ℝ,
        ((16 / Real.pi) * (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * (Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * a)⁻¹ =
        (2 / (Real.pi * a)) * (1 - Real.cos (4 * θ)) := fun θ => by
      have h1 : Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * a = a := by
        rw [← add_mul, add_comm, Real.sin_sq_add_cos_sq, one_mul]
      rw [h1]
      have h4 : 1 - Real.cos (4 * θ) = 8 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) := by
        have h2 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
          rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (2 * θ)]
        rw [h2, Real.sin_two_mul]; ring
      rw [h4]; field_simp [hpi, ha.ne']; ring
    simp_rw [hsimp]
    rw [intervalIntegral.integral_const_mul]
    have hint_c : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos (4 * θ)) = Real.pi / 2 := by
      let G : ℝ → ℝ := fun θ => θ - Real.sin (4 * θ) / 4
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt G (1 - Real.cos (4 * θ)) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 θ := by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (4 * x) / 4) (Real.cos (4 * θ) * 4 / 4) θ :=
          ((Real.hasDerivAt_sin (4 * θ)).comp θ h1).div_const 4
        exact ((hasDerivAt_id θ).sub h2).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun θ => 1 - Real.cos (4 * θ)) volume 0 (Real.pi / 2) :=
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      simp only [G, mul_zero, Real.sin_zero, zero_div, sub_zero]
      rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]; ring
    rw [hint_c, wyMean.diag ha]
    field_simp [hpi, ha.ne']
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hsplit : ∀ θ : ℝ,
        (Real.sin θ ^ 2 * Real.cos θ ^ 2) * (Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b)⁻¹ =
        (1 / (b - a) ^ 2) * ((a + b) - (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) -
          (a * b) * (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹) := fun θ => by
      have hd : a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 ≠ 0 := by
        have := hden_pos θ; linarith
      have hcomm : Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b = a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := by ring
      rw [hcomm]
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      set D := a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2
      have hD : D ≠ 0 := hd
      have hD_eq : D = (a - b) * Real.cos θ ^ 2 + b := by dsimp [D]; rw [hsc]; ring
      field_simp [hba, hD]
      rw [hD_eq, hsc]
      ring
    have hrew : ∀ θ : ℝ,
        ((16 / Real.pi) * (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * (Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b)⁻¹ =
        (16 / (Real.pi * (b - a) ^ 2)) * ((a + b) - (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) -
          (a * b) * (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹) := fun θ => by
      rw [mul_assoc, hsplit θ]
      field_simp [hpi, hba]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun _ : ℝ => a + b) volume 0 (Real.pi / 2) := intervalIntegrable_const
    have hia : IntervalIntegrable (fun θ => a * Real.cos θ ^ 2) volume 0 (Real.pi / 2) :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    have hib : IntervalIntegrable (fun θ => b * Real.sin θ ^ 2) volume 0 (Real.pi / 2) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) volume 0 (Real.pi / 2) :=
      hia.add hib
    have hi3 : IntervalIntegrable (fun θ => (a * b) * (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)⁻¹) volume 0 (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun θ _ => ?_)
      · exact (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2)).add
          (continuousOn_const.mul (Real.continuous_sin.continuousOn.pow 2))
      · change a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 ≠ 0
        have := hden_pos θ; linarith
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hia hib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_sq_half_pi, integral_sin_sq_half_pi,
      intervalIntegral.integral_const_mul, integral_inv_cos_sin_half_pi ha hb]
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hsqab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
    have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
    have hdiff_ne : Real.sqrt b - Real.sqrt a ≠ 0 := by
      intro h0
      have heq : Real.sqrt b = Real.sqrt a := sub_eq_zero.mp h0
      have : b = a := by rw [← hsqb, ← hsqa, heq]
      exact hab this.symm
    have hba_fac : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
      calc b - a = Real.sqrt b ^ 2 - Real.sqrt a ^ 2 := by rw [hsqb, hsqa]
        _ = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by ring
    dsimp only [wyMean]
    rw [hsqab, hba_fac]
    have hprod_ne : Real.sqrt a * Real.sqrt b ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hb).ne'
    field_simp [hpi, hsum_pos.ne', hdiff_ne, hprod_ne]
    set sa := Real.sqrt a
    set sb := Real.sqrt b
    rw [← hsqa, ← hsqb]
    ring

/-- **Unconditional Wigner–Yanase Petz monotone mean (`wyMonotoneMean : PetzMonotoneMean`)**:
satisfies Petz's data-processing inequality unconditionally for all finite-dimensional CPTP maps. -/
def wyMonotoneMean : PetzMonotoneMean :=
  mkPetzMonotoneMeanOfIntegral wyMean 0 0 (Real.pi / 2) (by positivity) le_rfl
    (fun θ => (16 / Real.pi) * (Real.sin θ ^ 2 * Real.cos θ ^ 2))
    (fun θ => Real.cos θ ^ 2) (fun θ => Real.sin θ ^ 2)
    (fun θ _ => by positivity)
    (fun θ hθ => sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))
    (fun θ hθ => sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])))
    (fun {a b} ha hb => by
      refine ContinuousOn.intervalIntegrable ?_
      have hden_pos : ∀ θ : ℝ, 0 < Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b := fun θ => by
        have h1 := Real.sin_sq_add_cos_sq θ
        have hmin : 0 < min a b := lt_min ha hb
        nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ), min_le_left a b, min_le_right a b]
      refine (continuousOn_const.mul ((Real.continuous_sin.continuousOn.pow 2).mul
        (Real.continuous_cos.continuousOn.pow 2))).mul (ContinuousOn.inv₀ ?_ fun θ _ => (hden_pos θ).ne')
      exact ((Real.continuous_cos.continuousOn.pow 2).mul continuousOn_const).add
        ((Real.continuous_sin.continuousOn.pow 2).mul continuousOn_const))
    (fun {a b} ha hb => by simpa using wyMean_inv_eq_integral ha hb)

/-! ### 2. Discharging `hbdd` for Any `PetzMonotoneMean` -/

/-- For every `PetzMonotoneMean`, the `χ²_κ` contraction ratio set is bounded above by `1`. -/
theorem etaChiSq_set_bddAbove_of_monotoneMean (M : PetzMonotoneMean) {d₁ d₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (σ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef) :
    BddAbove { r : ℝ | ∃ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M.toPetzMean (N.applyMat σ) hNσ (N.applyMat X) /
          petzPrimalNormSq M.toPetzMean σ hσ X } := by
  refine ⟨1, ?_⟩
  rintro r ⟨X, hXH, _, hXne, rfl⟩
  have hden : 0 < petzPrimalNormSq M.toPetzMean σ hσ X :=
    petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ hXne
  rw [div_le_one hden]
  exact M.dpi N σ hσ hNσ X hXH

/-! ### 3. Unconditional Theorem 4(2): Global Product-Reference Failure of SLD -/

/-- Unconditional `n`-copy SLD lower bound on `A_γ^{⊗ n}` at `σ_p^{⊗ n}` (eq. (19)),
with `hbdd` discharged by `sldMonotoneMean.dpi`. -/
theorem etaChiSq_dampPower_sld_lb_uncond {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hNσ : ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)).PosDef) :
    sldCoherenceRatio γ p n ≤
    etaChiSq sldMean (channelPower (damp γ hγ0.le hγ1.le) n)
      (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n) hNσ :=
  etaChiSq_dampPower_sld_lb hγ0 hγ1 hp0 hp1 hn hNσ
    (etaChiSq_set_bddAbove_of_monotoneMean sldMonotoneMean _ _ _ hNσ)

/-- Helper: `matKronPower` of a `PosDef` matrix is `PosDef`. -/
lemma matKronPower_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    ∀ n : ℕ, (matKronPower A n).PosDef
  | 0 => Matrix.PosDef.one
  | n + 1 => kronMat_posDef (matKronPower_posDef hA n) hA

/-- Product-reference global `χ²_κ`-contraction coefficient `η^{prod}_{χ²_κ}(N^{⊗ n})`
over all full-rank product references `σ^{⊗ n}` (specialized to `n`-fold power channels). -/
def etaChiSqProdRefPower (M : PetzMean) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (σ : DensityMatrix d₁) (hσ : σ.mat.PosDef)
    (hNσ : ((channelPower N n).applyMat (matKronPower σ.mat n)).PosDef),
    r = etaChiSq M (channelPower N n) (matKronPower σ.mat n)
          (matKronPower_posDef hσ n) hNσ }

/-- Helper: `(channelPower (damp γ) n).applyMat (matKronPower (diagQubit p) n)` is `PosDef`. -/
lemma dampPower_diagQubit_posDef {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)).PosDef := by
  rw [channelPower_applyMat_kronPower, damp_diagQubit γ p hγ0.le hγ1.le]
  exact matKronPower_diagQubit_posDef (mul_pos (sub_pos.mpr hγ1) hp0) (by nlinarith) n

/-- **Theorem 4(2) (eq. (20)):** Global product-reference SLD failure for every `γ ∈ (0, 1/2)` and `n ≥ 2`:
`η^{prod}_{χ²_SLD}(A_γ^{⊗ n}) ≥ (1 - γ)^n / (γ^n + (1 - γ)^n) > 1 - γ = η_{χ²_SLD}(A_γ)`
and `lim_{n → ∞} η^{prod}_{χ²_SLD}(A_γ^{⊗ n}) = 1`. -/
theorem etaChiSqProdRef_dampPower_sld_lb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    sldBoundaryRatio γ n ≤
      etaChiSqProdRefPower sldMean (damp γ hγ0.le hγ1.le) n := by
  have hbdd : BddAbove { r : ℝ | ∃ (σ : DensityMatrix 2) (hσ : σ.mat.PosDef)
      (hNσ : ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower σ.mat n)).PosDef),
      r = etaChiSq sldMean (channelPower (damp γ hγ0.le hγ1.le) n)
            (matKronPower σ.mat n) (matKronPower_posDef hσ n) hNσ } := by
    refine ⟨1, ?_⟩
    rintro r ⟨σ, hσ, hNσ, rfl⟩
    refine csSup_le ?_ ?_
    · refine ⟨_, coherenceWitness n, coherenceWitness_isHermitian n,
        coherenceWitness_trace hn, coherenceWitness_ne_zero hn, rfl⟩
    · rintro s ⟨X, hXH, _, hXne, rfl⟩
      have hden := petzPrimalNormSq_pos_of_ne_zero sldMean (matKronPower_posDef hσ n) hXne
      rw [div_le_one hden]
      exact sldMonotoneMean.dpi _ _ _ hNσ X hXH
  have hlim := sldCoherenceRatio_limit γ hγ0 hγ1 (by omega : n ≠ 0)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p ⟨hp0, hp1⟩
  let σp : DensityMatrix 2 :=
    { mat := diagQubit p
      posSemidef := (diagQubit_posDef hp0 hp1).posSemidef
      trace_one := by simp [diagQubit, Matrix.trace, Matrix.diag, Fin.sum_univ_two] }
  have hσp : σp.mat.PosDef := diagQubit_posDef hp0 hp1
  have hNσ := dampPower_diagQubit_posDef hγ0 hγ1 hp0 hp1 n
  have hlb := etaChiSq_dampPower_sld_lb_uncond hγ0 hγ1 hp0 hp1 hn hNσ
  have hmem : etaChiSq sldMean (channelPower (damp γ hγ0.le hγ1.le) n)
      (matKronPower σp.mat n) (matKronPower_posDef hσp n) hNσ ≤
      etaChiSqProdRefPower sldMean (damp γ hγ0.le hγ1.le) n :=
    le_csSup hbdd ⟨σp, hσp, hNσ, rfl⟩
  exact le_trans hlb (by convert hmem using 1)

theorem etaChiSqProdRef_dampPower_sld_gt_single {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {n : ℕ} (hn : 2 ≤ n) :
    1 - γ < etaChiSqProdRefPower sldMean (damp γ hγ0.le (by linarith)) n :=
  lt_of_lt_of_le (sldBoundaryRatio_strict γ hγ0 hγ1 hn)
    (etaChiSqProdRef_dampPower_sld_lb hγ0 (by linarith) (by omega))

theorem etaChiSqProdRef_dampPower_sld_tendsto_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    Tendsto (fun n => etaChiSqProdRefPower sldMean (damp γ hγ0.le (by linarith)) n)
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (sldBoundaryRatio_tendsto_one γ hγ0 hγ1)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact etaChiSqProdRef_dampPower_sld_lb hγ0 (by linarith) hn
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : { r : ℝ | ∃ (σ : DensityMatrix 2) (hσ : σ.mat.PosDef)
        (hNσ : ((channelPower (damp γ hγ0.le (by linarith)) n).applyMat (matKronPower σ.mat n)).PosDef),
        r = etaChiSq sldMean (channelPower (damp γ hγ0.le (by linarith)) n)
              (matKronPower σ.mat n) (matKronPower_posDef hσ n) hNσ }.Nonempty := by
      let σp : DensityMatrix 2 :=
        { mat := diagQubit (1 / 2)
          posSemidef := (diagQubit_posDef (by norm_num) (by norm_num)).posSemidef
          trace_one := by simp [diagQubit, Matrix.trace, Matrix.diag, Fin.sum_univ_two] }
      exact ⟨_, σp, diagQubit_posDef (by norm_num) (by norm_num),
        dampPower_diagQubit_posDef hγ0 (by linarith) (by norm_num) (by norm_num) n, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨σ, hσ, hNσ, rfl⟩
    refine csSup_le ⟨_, coherenceWitness n, coherenceWitness_isHermitian n,
      coherenceWitness_trace hn, coherenceWitness_ne_zero hn, rfl⟩ ?_
    rintro s ⟨X, hXH, _, hXne, rfl⟩
    rw [div_le_one (petzPrimalNormSq_pos_of_ne_zero sldMean (matKronPower_posDef hσ n) hXne)]
    exact sldMonotoneMean.dpi _ _ _ hNσ X hXH

/-! ### 4. Unconditional Theorem 4(3): Wigner–Yanase Exact Formula, 2-Copy & `n`-Copy Bounds -/

lemma damp_diagQubit_posDef {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ((damp γ hγ0.le hγ1.le).applyMat (diagQubit p)).PosDef := by
  rw [damp_diagQubit γ p hγ0.le hγ1.le]
  exact diagQubit_posDef (mul_pos (sub_pos.mpr hγ1) hp0) (by nlinarith)

/-- Exact single-copy Wigner–Yanase coefficient at `σ_p` (eq. (21)), combining `etaChiSq_damp_diag`
with `wySingleCopy`. -/
theorem etaChiSq_damp_wy_eq_wySingleCopy {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    etaChiSq wyMean (damp γ hγ0.le hγ1.le) (diagQubit p)
      (diagQubit_posDef hp0 hp1) (damp_diagQubit_posDef hγ0 hγ1 hp0 hp1) =
    wySingleCopy γ p := by
  rw [etaChiSq_damp_diag wyMean hγ0 hγ1 hp0 hp1]
  unfold wySingleCopy
  dsimp only [wyMean]

/-- Unconditional 2-copy Wigner–Yanase lower bound `η_{χ²_WY}(A_γ^{⊗ 2}, σ_p^{⊗ 2}) ≥ (1 - γ)²`
for all `p ∈ (0, 1)`. -/
theorem etaChiSq_dampPower_wy_twoCopy_lb_uncond {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - γ) ^ 2 ≤
    etaChiSq wyMean (channelPower (damp γ hγ0.le hγ1.le) 2)
      (matKronPower (diagQubit p) 2) (matKronPower_diagQubit_posDef hp0 hp1 2)
      (dampPower_diagQubit_posDef hγ0 hγ1 hp0 hp1 2) :=
  etaChiSq_dampPower_wy_twoCopy_lb hγ0 hγ1 hp0 hp1
    (dampPower_diagQubit_posDef hγ0 hγ1 hp0 hp1 2)
    (etaChiSq_set_bddAbove_of_monotoneMean wyMonotoneMean _ _ _ _)

/-- Wigner–Yanase `n`-copy coherence lower bound function for `A_γ^{⊗ n}` at `σ_p^{⊗ n}`. -/
def wyCoherenceRatio (γ p : ℝ) (n : ℕ) : ℝ :=
  (1 - γ) ^ n * (wyMean.m ((1 - p) ^ n) (p ^ n) /
    wyMean.m ((1 - (1 - γ) * p) ^ n) (((1 - γ) * p) ^ n))

/-- Unconditional `n`-copy Wigner–Yanase lower bound for ALL `n ≥ 1` (including `n ≥ 3`). -/
theorem etaChiSq_dampPower_wy_nCopy_lb_uncond {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    wyCoherenceRatio γ p n ≤
    etaChiSq wyMean (channelPower (damp γ hγ0.le hγ1.le) n)
      (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n)
      (dampPower_diagQubit_posDef hγ0 hγ1 hp0 hp1 n) :=
  dampPower_coherence_ratio_lb wyMean hγ0 hγ1 hp0 hp1 hn
    (dampPower_diagQubit_posDef hγ0 hγ1 hp0 hp1 n)
    (etaChiSq_set_bddAbove_of_monotoneMean wyMonotoneMean _ _ _ _)

/-- Exact `p → 1⁻` limit of the `n`-copy Wigner–Yanase lower bound (Theorem 4(3), all `n ≥ 2`):
`wyCoherenceRatio γ p n → (1 + (γ / (1 - γ))^(n/2))⁻²`. -/
theorem wyCoherenceRatio_limit {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p => wyCoherenceRatio γ p n) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 + (Real.sqrt (γ / (1 - γ))) ^ n) ^ (-2 : ℤ))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hval : (1 - γ) ^ n * (((Real.sqrt (0 ^ n) + Real.sqrt (1 ^ n)) / 2) ^ 2 /
      ((Real.sqrt (γ ^ n) + Real.sqrt ((1 - γ) ^ n)) / 2) ^ 2) =
      (1 + (Real.sqrt (γ / (1 - γ))) ^ n) ^ (-2 : ℤ) := by
    have hsqrt_pow : ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → Real.sqrt (x ^ m) = Real.sqrt x ^ m := by
      intro m x hx
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]
    rw [zero_pow (by omega), one_pow, Real.sqrt_zero, Real.sqrt_one, zero_add]
    rw [hsqrt_pow n hγ0.le, hsqrt_pow n h1γ.le, Real.sqrt_div hγ0.le, div_pow]
    have hsq : (Real.sqrt (1 - γ) ^ n) ^ 2 = (1 - γ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h1γ.le]
    have hden1 : Real.sqrt (1 - γ) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr h1γ).ne'
    have hden2 : 1 + Real.sqrt γ ^ n / Real.sqrt (1 - γ) ^ n ≠ 0 := by positivity
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp [hden1, hden2]
    rw [← hsq, div_pow]
    field_simp [hden1]
    ring
  rw [← hval]
  have hc : ContinuousAt (fun p : ℝ => (1 - γ) ^ n * (((Real.sqrt ((1 - p) ^ n) + Real.sqrt (p ^ n)) / 2) ^ 2 /
      ((Real.sqrt ((1 - (1 - γ) * p) ^ n) + Real.sqrt (((1 - γ) * p) ^ n)) / 2) ^ 2)) 1 := by
    have hd_pos : 0 < ((Real.sqrt ((1 - (1 - γ) * 1) ^ n) + Real.sqrt (((1 - γ) * 1) ^ n)) / 2) ^ 2 := by
      have : 1 - (1 - γ) * 1 = γ := by ring
      rw [this, mul_one]; positivity
    refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ hd_pos.ne')
    · exact (((Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).pow n)).add
        (Real.continuous_sqrt.comp (continuous_id.pow n))).div_const 2 |>.pow 2).continuousAt
    · exact (((Real.continuous_sqrt.comp ((continuous_const.sub (continuous_const.mul continuous_id)).pow n)).add
        (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).pow n))).div_const 2 |>.pow 2).continuousAt
  have h1 : (1 - (1 : ℝ)) = 0 := by ring
  have h2 : 1 - (1 - γ) * (1 : ℝ) = γ := by ring
  have h3 : (1 - γ) * (1 : ℝ) = 1 - γ := by ring
  simpa [wyCoherenceRatio, wyMean, h1, h2, h3] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Theorem 4(3) unconditional violation:** for every `γ ∈ (0, 1/2)`, there exists `p ∈ (0, 1)`
such that `η_{χ²_WY}(A_γ, σ_p) < (1 - γ)² ≤ η_{χ²_WY}(A_γ^{⊗ 2}, σ_p^{⊗ 2})`. -/
theorem wy_twoCopy_violation_uncond {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      etaChiSq wyMean (damp γ hγ0.le (by linarith)) (diagQubit p)
        (diagQubit_posDef hp0 hp1) (damp_diagQubit_posDef hγ0 (by linarith) hp0 hp1) <
      etaChiSq wyMean (channelPower (damp γ hγ0.le (by linarith)) 2)
        (matKronPower (diagQubit p) 2) (matKronPower_diagQubit_posDef hp0 hp1 2)
        (dampPower_diagQubit_posDef hγ0 (by linarith) hp0 hp1 2) := by
  obtain ⟨p, hp0, hp1, hlt⟩ := wy_twoCopy_strict_violation_exists hγ0 hγ1
  refine ⟨p, hp0, hp1, ?_⟩
  rw [etaChiSq_damp_wy_eq_wySingleCopy hγ0 (by linarith) hp0 hp1]
  exact lt_of_lt_of_le hlt (etaChiSq_dampPower_wy_twoCopy_lb_uncond hγ0 (by linarith) hp0 hp1)

/-- **Theorem 4(3) unconditional numeric bound (eq. (22)):** at `γ = 0.3, p = 0.99`,
`η_{χ²_WY}(A_{0.3}, σ_{0.99}) < 0.436567 < 0.49 = (1 - 0.3)² ≤ η_{χ²_WY}(A_{0.3}^{⊗ 2}, σ_{0.99}^{⊗ 2})`. -/
theorem wy_twoCopy_numeric_uncond :
    etaChiSq wyMean (damp (3 / 10) (by norm_num) (by norm_num)) (diagQubit (99 / 100))
      (diagQubit_posDef (by norm_num) (by norm_num))
      (damp_diagQubit_posDef (by norm_num) (by norm_num) (by norm_num) (by norm_num)) < 0.436567 ∧
    (0.436567 : ℝ) < (1 - 3 / 10) ^ 2 ∧
    (1 - 3 / 10 : ℝ) ^ 2 ≤
      etaChiSq wyMean (channelPower (damp (3 / 10) (by norm_num) (by norm_num)) 2)
        (matKronPower (diagQubit (99 / 100)) 2) (matKronPower_diagQubit_posDef (by norm_num) (by norm_num) 2)
        (dampPower_diagQubit_posDef (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2) := by
  refine ⟨?_, by norm_num, etaChiSq_dampPower_wy_twoCopy_lb_uncond (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  rw [etaChiSq_damp_wy_eq_wySingleCopy (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simpa [show (3 / 10 : ℝ) = 0.3 by norm_num, show (99 / 100 : ℝ) = 0.99 by norm_num] using
    wySingleCopy_numeric.1

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
