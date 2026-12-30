import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.PerronShape
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.Prod

/-! Symmetry, scaling and comparison of the Perron root, and the penalty for intersymbol
interference. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory Set

variable {p0 p1 : ℝ}

/-- Without interference the Perron root is `2 / √p0`. -/
theorem perronRoot_zero (h0 : 0 < p0) : perronRoot p0 0 = 2 / Real.sqrt p0 := by
  refine perronRoot_eq h0 le_rfl ⟨by positivity, fun _ => 1, continuous_const,
    fun _ => one_pos, fun x hx => ?_⟩
  rw [Kop_one h0 le_rfl hx.1]
  have h1 := Real.sqrt_pos.mpr h0
  have h2 := Real.sq_sqrt h0.le
  simp only [zero_mul, add_zero, Real.sqrt_zero, sub_zero, mul_one]
  conv_lhs => rw [← h2]
  rw [Real.sqrt_sq h1.le]
  field_simp

/-- **Scaling**: `ρ(c p0, c p1) = ρ(p0, p1) / √c`. -/
theorem perronRoot_scale (h0 : 0 < p0) (h1 : 0 ≤ p1) {c : ℝ} (hc : 0 < c) :
    perronRoot (c * p0) (c * p1) = perronRoot p0 p1 / Real.sqrt c := by
  obtain ⟨psi, h⟩ := exists_perronPair h0 h1
  have hr := h.r_pos
  refine perronRoot_eq (by positivity) (by positivity) ⟨by positivity, psi, h.cont, h.pos,
    fun x hx => ?_⟩
  have e : Kop (c * p0) (c * p1) psi x = (Real.sqrt c)⁻¹ * Kop p0 p1 psi x := by
    unfold Kop
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y
    rw [show c * p0 * y + c * p1 * x = c * (p0 * y + p1 * x) by ring, Real.sqrt_mul hc.le,
      mul_inv]; ring
  rw [e, h.eig x hx]; ring

/-- More interference gives a smaller Perron root. -/
theorem perronRoot_anti (h0 : 0 < p0) (h1 : 0 ≤ p1) {p1' : ℝ} (hp : p1 ≤ p1') :
    perronRoot p0 p1' ≤ perronRoot p0 p1 := by
  obtain ⟨psi, h⟩ := exists_perronPair h0 h1
  obtain ⟨B, hB⟩ := h.bdd
  have h1' := h1.trans hp
  refine perron_le_of_Kop_le h0 h1' (perronRoot_spec h0 h1') h.cont.measurable (h.pos 1)
    (fun y hy => h.one_le h0 h1 hy) (fun y hy => (le_abs_self _).trans (hB y hy)) fun x hx => ?_
  rw [← h.eig x hx]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ker_mul_integrable h0 h1' hx.1 h.cont.measurable hB)
    (ker_mul_integrable h0 h1 hx.1 h.cont.measurable hB) fun y hy => ?_
  refine mul_le_mul_of_nonneg_right ?_ (h.pos y).le
  have hpos : 0 < p0 * y + p1 * x := by nlinarith [mul_pos h0 hy.1, mul_nonneg h1 hx.1]
  exact inv_anti₀ (Real.sqrt_pos.mpr hpos)
    (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right hp hx.1]))

/-- **Symmetry**: exchanging the two taps does not change the Perron root. -/
theorem perronRoot_symm (h0 : 0 < p0) (h1 : 0 < p1) : perronRoot p0 p1 = perronRoot p1 p0 := by
  obtain ⟨f, hf⟩ := exists_perronPair h0 h1.le
  obtain ⟨g, hg⟩ := exists_perronPair h1 h0.le
  obtain ⟨B, hB⟩ := hf.bdd
  obtain ⟨B', hB'⟩ := hg.bdd
  have hcf : IntervalIntegrable (fun x => g x * f x) volume 0 1 :=
    (hg.cont.mul hf.cont).intervalIntegrable _ _
  have hpos : 0 < ∫ x in (0 : ℝ)..1, g x * f x :=
    intervalIntegral.integral_pos zero_lt_one (hg.cont.mul hf.cont).continuousOn
      (fun x _ => (mul_pos (hg.pos x) (hf.pos x)).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, mul_pos (hg.pos 0) (hf.pos 0)⟩
  set F : ℝ → ℝ → ℝ := fun x y => g x * ((Real.sqrt (p0 * y + p1 * x))⁻¹ * f y) with hF
  set I : Measure ℝ := volume.restrict (Ioc 0 1)
  have hFm : AEStronglyMeasurable (Function.uncurry F) (I.prod I) := by
    have := hf.cont.measurable; have := hg.cont.measurable
    refine Measurable.aestronglyMeasurable ?_
    simp only [hF]; unfold Function.uncurry; fun_prop
  have hk0 := ker_unit (x := 0) h0 h1.le le_rfl
  have hFi : Integrable (Function.uncurry F) (I.prod I) := by
    have hdom : Integrable (fun z : ℝ × ℝ => (B' : ℝ) *
        ((Real.sqrt (p0 * z.2 + p1 * 0))⁻¹ * B)) (I.prod I) := by
      have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hk0.1).mul_const B
      exact (integrable_const (μ := I) B').mul_prod h2
    refine hdom.mono' hFm ?_
    have hmem : ∀ᵐ z ∂I.prod I, z ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
      rw [show I.prod I = (volume.prod volume).restrict (Ioc 0 1 ×ˢ Ioc 0 1) from
        Measure.prod_restrict _ _]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with z hz
    obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hz
    have h3 := hB' z.1 ⟨hx0.le, hx1⟩
    have h4 := hB z.2 ⟨hy0.le, hy1⟩
    have hB0' : 0 ≤ B' := (abs_nonneg _).trans h3
    have h5 : (Real.sqrt (p0 * z.2 + p1 * z.1))⁻¹ ≤ (Real.sqrt (p0 * z.2 + p1 * 0))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by simpa using mul_pos h0 hy0))
        (Real.sqrt_le_sqrt (by nlinarith))
    simp only [hF, Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    gcongr
  have hswap := integral_integral_swap (μ := I) (ν := I) hFi
  have e1 : ∫ x, ∫ y, F x y ∂I ∂I = perronRoot p0 p1 * ∫ x in (0 : ℝ)..1, g x * f x := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have h2 := hf.eig x ⟨hx.1.le, hx.2⟩
    unfold Kop at h2
    rw [intervalIntegral.integral_of_le zero_le_one] at h2
    simp only [hF]
    rw [integral_const_mul, h2]; ring
  have e2 : ∫ y, ∫ x, F x y ∂I ∂I = perronRoot p1 p0 * ∫ x in (0 : ℝ)..1, g x * f x := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have h2 := hg.eig y ⟨hy.1.le, hy.2⟩
    unfold Kop at h2
    rw [intervalIntegral.integral_of_le zero_le_one] at h2
    have e3 : ∀ x, F x y = f y * ((Real.sqrt (p1 * x + p0 * y))⁻¹ * g x) := fun x => by
      simp only [hF]; rw [add_comm (p1 * x)]; ring
    simp_rw [e3]
    rw [integral_const_mul, h2]; ring
  rw [e1, e2] at hswap
  exact mul_right_cancel₀ hpos.ne' hswap

/-- **Strict loss**: any interference makes the Perron root smaller than `2 / √p0`. -/
theorem perronRoot_lt (h0 : 0 < p0) (h1 : 0 < p1) : perronRoot p0 p1 < 2 / Real.sqrt p0 := by
  obtain ⟨psi, h⟩ := exists_perronPair h0 h1.le
  obtain ⟨B, hB⟩ := h.bdd
  have hr := h.r_pos
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsp := Real.sqrt_pos.mpr h0
  have hsq := Real.sq_sqrt h0.le
  have hone0 : Kop p0 p1 (fun _ => 1) 0 = 2 / Real.sqrt p0 := by
    rw [Kop_one h0 h1.le le_rfl]
    simp only [mul_zero, add_zero, Real.sqrt_zero, sub_zero]
    conv_lhs => rw [← hsq]
    rw [Real.sqrt_sq hsp.le]; field_simp
  have hconst : ∀ c x : ℝ, Kop p0 p1 (fun _ => c) x = c * Kop p0 p1 (fun _ => 1) x := fun c x => by
    rw [← Kop_const_mul]; simp
  have hne : psi 1 < psi 0 := by
    refine lt_of_le_of_ne (h.le_zero h0 h1.le h11) fun heq => ?_
    have hc : ∀ y ∈ Icc (0 : ℝ) 1, psi y = psi 0 := fun y hy =>
      le_antisymm (h.le_zero h0 h1.le hy) (heq ▸ h.one_le h0 h1.le hy)
    have hK : ∀ x ∈ Icc (0 : ℝ) 1, perronRoot p0 p1 = Kop p0 p1 (fun _ => 1) x := fun x hx => by
      have h2 := h.eig x hx
      have h3 : Kop p0 p1 psi x = Kop p0 p1 (fun _ => psi 0) x := by
        unfold Kop
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le zero_le_one] at hy
        simp only [hc y hy]
      rw [h3, hconst, hc x hx, mul_comm] at h2
      exact (mul_right_cancel₀ (h.pos 0).ne' h2).symm
    have h2 := (hK 0 h00).symm.trans (hK 1 h11)
    rw [Kop_one h0 h1.le le_rfl, Kop_one h0 h1.le zero_le_one] at h2
    simp only [mul_zero, add_zero, Real.sqrt_zero, sub_zero, mul_one] at h2
    have h3 := mul_left_cancel₀ (show (2 / p0 : ℝ) ≠ 0 by positivity) h2
    have h4 := Real.sqrt_pos.mpr h1
    have h5 := Real.sq_sqrt h1.le
    have h6 := Real.sq_sqrt (show 0 ≤ p0 + p1 by positivity)
    have h7 : Real.sqrt (p0 + p1) = Real.sqrt p0 + Real.sqrt p1 := by linarith
    rw [h7] at h6
    nlinarith [mul_pos hsp h4]
  have hsub := Kop_sub h0 h1.le (le_refl (0 : ℝ)) (measurable_const (a := psi 0)) (B := |psi 0|)
    (fun _ _ => le_rfl) h.cont.measurable hB
  have hfc : Continuous fun y => psi 0 - psi y := continuous_const.sub h.cont
  have hint : 0 < ∫ y in (0 : ℝ)..1, (psi 0 - psi y) :=
    intervalIntegral.integral_pos zero_lt_one hfc.continuousOn
      (fun y hy => sub_nonneg.mpr (h.le_zero h0 h1.le ⟨hy.1.le, hy.2⟩))
      ⟨1, h11, sub_pos.mpr hne⟩
  have hlow := Kop_lower h0 h1.le hfc.measurable (B := psi 0)
    (fun y hy => by
      rw [abs_of_nonneg (sub_nonneg.mpr (h.le_zero h0 h1.le hy))]; linarith [h.pos y])
    (fun y hy => sub_nonneg.mpr (h.le_zero h0 h1.le hy)) h00
  rw [hsub, hconst, hone0, h.eig 0 h00] at hlow
  have h8 : 0 < (Real.sqrt (p0 + p1))⁻¹ * ∫ y in (0 : ℝ)..1, (psi 0 - psi y) := by positivity
  have h9 : perronRoot p0 p1 * psi 0 < 2 / Real.sqrt p0 * psi 0 := by linarith
  exact lt_of_mul_lt_mul_right h9 (h.pos 0).le

/-- Elementary lower bound for the Perron root. -/
theorem le_perronRoot (h0 : 0 < p0) (h1 : 0 ≤ p1) :
    2 / p0 * (Real.sqrt (p0 + p1) - Real.sqrt p1) ≤ perronRoot p0 p1 := by
  refine le_perron_of_le_Kop h0 h1 (perronRoot_spec h0 h1) (f := fun _ => 1) measurable_const
    one_pos (fun _ _ => le_rfl) (fun _ _ => le_rfl) fun x hx => ?_
  rw [Kop_one h0 h1 hx.1, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha : 0 ≤ p1 * x := mul_nonneg h1 hx.1
  have hb : p1 * x ≤ p1 := by nlinarith [hx.2]
  -- `√(p0 + t) - √t` is nonincreasing in `t`
  have h2 := Real.sqrt_nonneg (p1 * x)
  have h3 := Real.sqrt_le_sqrt hb
  have h5 := Real.sqrt_le_sqrt (show p0 + p1 * x ≤ p0 + p1 by linarith)
  have h6 := Real.sqrt_pos.mpr (show 0 < p0 + p1 * x by positivity)
  have e1 := Real.sq_sqrt ha
  have e2 := Real.sq_sqrt h1
  have e3 := Real.sq_sqrt (show 0 ≤ p0 + p1 * x by positivity)
  have e4 := Real.sq_sqrt (show 0 ≤ p0 + p1 by positivity)
  by_contra hcon
  push Not at hcon
  have h7 : Real.sqrt p1 ≤ Real.sqrt (p0 + p1) := Real.sqrt_le_sqrt (by linarith)
  set a := Real.sqrt (p0 + p1 * x)
  set b := Real.sqrt (p1 * x)
  set c := Real.sqrt (p0 + p1)
  set d := Real.sqrt p1
  have g1 : 0 < ((c - d) - (a - b)) * (a + b) := mul_pos (by linarith) (by linarith)
  have g2 : 0 ≤ (c - d) * ((c + d) - (a + b)) := mul_nonneg (by linarith) (by linarith)
  have g3 : (a - b) * (a + b) = (c - d) * (c + d) := by ring_nf; linarith
  nlinarith

/-- The high-peak capacity penalty for intersymbol interference, `log (2 / (√p0 ρ))`. -/
def penalty (p0 p1 : ℝ) : ℝ := Real.log (2 / (Real.sqrt p0 * perronRoot p0 p1))

theorem penalty_pos (h0 : 0 < p0) (h1 : 0 < p1) : 0 < penalty p0 p1 := by
  have h2 := perronRoot_lt h0 h1
  have h3 := (perronRoot_spec h0 h1.le).1
  have h4 := Real.sqrt_pos.mpr h0
  refine Real.log_pos ((one_lt_div (by positivity)).mpr ?_)
  rw [lt_div_iff₀ h4] at h2; linarith

/-- The penalty is at most `arsinh √(p1/p0)`. -/
theorem penalty_le (h0 : 0 < p0) (h1 : 0 ≤ p1) :
    penalty p0 p1 ≤ Real.arsinh (Real.sqrt (p1 / p0)) := by
  have h2 := le_perronRoot h0 h1
  have h3 := (perronRoot_spec h0 h1).1
  have h4 := Real.sqrt_pos.mpr h0
  have h5 := Real.sq_sqrt h0.le
  have e0 : p1 / p0 * p0 = p1 := by field_simp
  have hx : 0 ≤ p1 / p0 := by positivity
  set t := p1 / p0 with ht
  have e1 : Real.sqrt p1 = Real.sqrt t * Real.sqrt p0 := by rw [← Real.sqrt_mul hx, e0]
  have e2 : Real.sqrt (p0 + p1) = Real.sqrt (1 + t) * Real.sqrt p0 := by
    rw [← Real.sqrt_mul (by positivity), add_mul, e0, one_mul]
  unfold penalty Real.arsinh
  have h6 := Real.sq_sqrt hx
  rw [h6]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  rw [e1, e2] at h2
  have h7 := Real.sq_sqrt (show 0 ≤ 1 + t by positivity)
  have h8 := Real.sqrt_nonneg t
  have h9 := Real.sqrt_nonneg (1 + t)
  have h10 : 2 * (Real.sqrt (1 + t) - Real.sqrt t) ≤ Real.sqrt p0 * perronRoot p0 p1 := by
    have h11 := mul_le_mul_of_nonneg_left h2 h4.le
    have e3 : Real.sqrt p0 * (2 / p0 * (Real.sqrt (1 + t) * Real.sqrt p0 -
        Real.sqrt t * Real.sqrt p0)) = 2 * (Real.sqrt (1 + t) - Real.sqrt t) := by
      have : p0 ≠ 0 := h0.ne'
      have e4 : Real.sqrt p0 * (2 / p0 * (Real.sqrt (1 + t) * Real.sqrt p0 -
        Real.sqrt t * Real.sqrt p0)) = 2 * (Real.sqrt p0 ^ 2 / p0) *
          (Real.sqrt (1 + t) - Real.sqrt t) := by ring
      rw [e4, h5, div_self this, mul_one]
    rwa [e3] at h11
  have h12 := mul_le_mul_of_nonneg_left h10 (add_nonneg h8 h9)
  nlinarith

/-- The penalty grows with the weaker tap. -/
theorem penalty_mono (h0 : 0 < p0) (h1 : 0 ≤ p1) {p1' : ℝ} (hp : p1 ≤ p1') :
    penalty p0 p1 ≤ penalty p0 p1' := by
  have h2 := perronRoot_anti h0 h1 hp
  have h3 := (perronRoot_spec h0 (h1.trans hp)).1
  have h4 := (perronRoot_spec h0 h1).1
  have h5 := Real.sqrt_pos.mpr h0
  unfold penalty
  exact Real.log_le_log (by positivity) (by gcongr)

/-- The penalty depends only on the ratio of the taps. -/
theorem penalty_scale (h0 : 0 < p0) (h1 : 0 ≤ p1) {c : ℝ} (hc : 0 < c) :
    penalty (c * p0) (c * p1) = penalty p0 p1 := by
  unfold penalty
  rw [perronRoot_scale h0 h1 hc, Real.sqrt_mul hc.le]
  have := Real.sqrt_pos.mpr hc
  congr 2; field_simp

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
