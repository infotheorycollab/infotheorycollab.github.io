import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral

/-!
# 1D Sharp Young Convolution Inequality via Gaussian Heat Flow

We prove the 1-dimensional sharp Young convolution inequality (Beckner 1975,
Brascamp–Lieb 1976) in trilinear form: for `p, q, r > 1` with
`1 / p + 1 / q + 1 / r = 2` and nonnegative measurable functions `f, g, h` on `ℝ`,
```
  ∫∫ f(x) g(y) h(x + y) dx dy ≤ C_p C_q C_r ‖f‖_p ‖g‖_q ‖h‖_r,
```
where `C_s = (s^(1/s) / (s')^(1/s'))^(1/2)` with `1/s + 1/s' = 1`.

The proof follows the Gaussian heat-flow monotonicity argument (Barthe /
Bennett–Carbery–Christ–Tao / Lehec): for continuous compactly supported
`f, g, h ≥ 0` with positive norms, `F(t) = ∫∫ u₁(t, x) u₂(t, y) u₃(t, x+y) dx dy`
satisfies `F'(t) = ∫∫ (c₁ w₁ + c₂ w₂ - c₃ w₃)² u₁ u₂ u₃ ≥ 0`, with
`lim_{t → 0⁺} F(t) = ∫∫ f(x) g(y) h(x+y) dx dy` and
`lim_{t → ∞} F(t) = C_p C_q C_r ‖f‖_p ‖g‖_q ‖h‖_r`.
Extension to general nonnegative measurable functions follows by ordinary Young's
inequality (3-way Hölder) and `C_c` density in `L^p(ℝ)`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-- The Beckner–Brascamp–Lieb sharp Young constant `C_s = (s^(1/s) / (s')^(1/s'))^(1/2)`. -/
noncomputable def youngConst (s : ℝ) : ℝ :=
  (s ^ (1 / s) / (s / (s - 1)) ^ (1 / (s / (s - 1)))) ^ ((1 : ℝ) / 2)

lemma youngConst_pos {s : ℝ} (hs : 1 < s) : 0 < youngConst s := by
  unfold youngConst
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  exact Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hs0 _)
    (Real.rpow_pos_of_pos (div_pos hs0 hsm) _)) _

lemma youngConst_conj {s : ℝ} (hs : 1 < s) :
    youngConst (s / (s - 1)) = (youngConst s)⁻¹ := by
  unfold youngConst
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  set s' := s / (s - 1)
  have hs'm : s' - 1 = 1 / (s - 1) := by
    dsimp only [s']; field_simp [hsm.ne']; ring
  have hs'conj : s' / (s' - 1) = s := by
    rw [hs'm]; dsimp only [s']; field_simp [hsm.ne']
  rw [hs'conj, ← Real.inv_rpow (div_nonneg (Real.rpow_nonneg hs0.le _)
    (Real.rpow_nonneg (div_pos hs0 hsm).le _)), inv_div]

/-! ### Part 1: Ordinary 1D Young inequality (constant 1) by 3-way Hölder -/

/-- Three-way Hölder inequality in `ℝ≥0∞` for `1/a + 1/b + 1/c = 1` with `a, b, c > 1`. -/
lemma lintegral_mul_mul_le_three_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hsum : 1 / a + 1 / b + 1 / c = 1)
    {u v w : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ) :
    ∫⁻ x, u x * v x * w x ∂μ ≤
      (∫⁻ x, u x ^ a ∂μ) ^ (1 / a) * (∫⁻ x, v x ^ b ∂μ) ^ (1 / b) *
      (∫⁻ x, w x ^ c ∂μ) ^ (1 / c) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  set d := 1 / (1 / a + 1 / b)
  have hd_inv : 1 / d = 1 / a + 1 / b := by dsimp only [d]; rw [one_div_one_div]
  have hd_gt1 : 1 < d := by
    have h1 : 1 / a + 1 / b < 1 := by linarith [div_pos one_pos hc0]
    have h2 : 0 < 1 / a + 1 / b := add_pos (div_pos one_pos ha0) (div_pos one_pos hb0)
    dsimp only [d]; exact (one_lt_div h2).mpr h1
  have hdc : d.HolderConjugate c := by
    rw [Real.holderConjugate_iff]
    refine ⟨hd_gt1, ?_⟩
    rw [← one_div, ← one_div, hd_inv]; exact hsum
  have h1 : ∫⁻ x, (u x * v x) * w x ∂μ ≤
      (∫⁻ x, (u x * v x) ^ d ∂μ) ^ (1 / d) * (∫⁻ x, w x ^ c ∂μ) ^ (1 / c) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ hdc (hu.mul hv) hw
  -- Now bound `∫⁻ (u * v)^d` using Hölder with exponents `a/d` and `b/d`
  have hd0 : 0 < d := by linarith
  have had_gt1 : 1 < a / d := by
    rw [one_lt_div hd0, div_lt_iff₀ (by positivity : 0 < 1 / a + 1 / b)]
    have : 1 / a * a = 1 := by field_simp [ha0.ne']
    have hba : 0 < a * (1 / b) := mul_pos ha0 (div_pos one_pos hb0)
    nlinarith [mul_one_div_cancel ha0.ne']
  have habd : (a / d).HolderConjugate (b / d) := by
    rw [Real.holderConjugate_iff]
    refine ⟨had_gt1, ?_⟩
    have : (a / d)⁻¹ + (b / d)⁻¹ = d * (1 / a + 1 / b) := by
      field_simp [ha0.ne', hb0.ne', hd0.ne']
    rw [this]; dsimp only [d]; field_simp [(add_pos (div_pos one_pos ha0) (div_pos one_pos hb0)).ne']
  have h2 : ∫⁻ x, (u x * v x) ^ d ∂μ ≤
      (∫⁻ x, u x ^ a ∂μ) ^ (d / a) * (∫⁻ x, v x ^ b ∂μ) ^ (d / b) := by
    have heq : (fun x => (u x * v x) ^ d) = fun x => u x ^ d * v x ^ d := by
      funext x; exact ENNReal.mul_rpow_of_nonneg _ _ hd0.le
    rw [heq]
    have hstep := ENNReal.lintegral_mul_le_Lp_mul_Lq μ habd (hu.pow_const d) (hv.pow_const d)
    have hu_pow : ∀ x, (u x ^ d) ^ (a / d) = u x ^ a := fun x => by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ a hd0.ne']
    have hv_pow : ∀ x, (v x ^ d) ^ (b / d) = v x ^ b := fun x => by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ b hd0.ne']
    simp_rw [hu_pow, hv_pow] at hstep
    rwa [show 1 / (a / d) = d / a by field_simp,
      show 1 / (b / d) = d / b by field_simp] at hstep
  have h3 : (∫⁻ x, (u x * v x) ^ d ∂μ) ^ (1 / d) ≤
      (∫⁻ x, u x ^ a ∂μ) ^ (1 / a) * (∫⁻ x, v x ^ b ∂μ) ^ (1 / b) := by
    calc (∫⁻ x, (u x * v x) ^ d ∂μ) ^ (1 / d)
        ≤ ((∫⁻ x, u x ^ a ∂μ) ^ (d / a) * (∫⁻ x, v x ^ b ∂μ) ^ (d / b)) ^ (1 / d) :=
          ENNReal.rpow_le_rpow h2 (div_nonneg zero_le_one hd0.le)
      _ = (∫⁻ x, u x ^ a ∂μ) ^ (1 / a) * (∫⁻ x, v x ^ b ∂μ) ^ (1 / b) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hd0.le),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hd0.ne']
  exact h1.trans (mul_le_mul_left h3 _)

/-- Addition `(x, y) ↦ x + y` is quasi-measure-preserving from `volume.prod volume` to `volume`. -/
lemma quasiMeasurePreserving_add_prod :
    QuasiMeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2) (volume.prod volume) volume := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' s)) = 0 := fun x => by
    have hpre : Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' s) = (fun y : ℝ => x + y) ⁻¹' s := rfl
    rw [hpre, (measurePreserving_add_left volume x).measure_preimage hs.nullMeasurableSet, hs0]
  simp [hslice]

/-- Ordinary 1D Young inequality in trilinear `ℝ≥0∞` form (constant `1`). -/
theorem trilinear_young_1d_ennreal {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 2)
    {f g h : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hh : AEMeasurable h volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g y * h (x + y) ≤
      (∫⁻ x : ℝ, f x ^ p) ^ (1 / p) * (∫⁻ y : ℝ, g y ^ q) ^ (1 / q) *
      (∫⁻ z : ℝ, h z ^ r) ^ (1 / r) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  set r' := r / (r - 1)
  have hp' : 1 < p' := by dsimp only [p']; rw [one_lt_div (by linarith)]; linarith
  have hq' : 1 < q' := by dsimp only [q']; rw [one_lt_div (by linarith)]; linarith
  have hr' : 1 < r' := by dsimp only [r']; rw [one_lt_div (by linarith)]; linarith
  have h1p' : 1 / p' = 1 - 1 / p := by dsimp only [p']; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]
  have h1q' : 1 / q' = 1 - 1 / q := by dsimp only [q']; field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]
  have h1r' : 1 / r' = 1 - 1 / r := by dsimp only [r']; field_simp [hr0.ne', (by linarith : r - 1 ≠ 0)]
  have hsum' : 1 / p' + 1 / q' + 1 / r' = 1 := by linarith
  have hp'0 : 0 < p' := by linarith
  have hq'0 : 0 < q' := by linarith
  have hr'0 : 0 < r' := by linarith
  -- Rewrite as product integral on ℝ × ℝ
  have hmeas_f : AEMeasurable (fun z : ℝ × ℝ => f z.1) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmeas_g : AEMeasurable (fun z : ℝ × ℝ => g z.2) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas_h : AEMeasurable (fun z : ℝ × ℝ => h (z.1 + z.2)) (volume.prod volume) :=
    hh.comp_quasiMeasurePreserving quasiMeasurePreserving_add_prod
  rw [← lintegral_prod (fun z : ℝ × ℝ => f z.1 * g z.2 * h (z.1 + z.2))
    ((hmeas_f.mul hmeas_g).mul hmeas_h)]
  -- Factor f(x) g(y) h(x+y) = u(x,y) * v(x,y) * w(x,y)
  set u : ℝ × ℝ → ℝ≥0∞ := fun z => (g z.2 ^ q * h (z.1 + z.2) ^ r) ^ (1 / p')
  set v : ℝ × ℝ → ℝ≥0∞ := fun z => (f z.1 ^ p * h (z.1 + z.2) ^ r) ^ (1 / q')
  set w : ℝ × ℝ → ℝ≥0∞ := fun z => (f z.1 ^ p * g z.2 ^ q) ^ (1 / r')
  have hfac : ∀ z : ℝ × ℝ, f z.1 * g z.2 * h (z.1 + z.2) = u z * v z * w z := fun z => by
    dsimp only [u, v, w]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have hfp : p * (1 / q') + p * (1 / r') = 1 := by
      have hqr : 1 / q' + 1 / r' = 1 / p := by linarith
      rw [← mul_add, hqr, mul_one_div_cancel hp0.ne']
    have hgq : q * (1 / p') + q * (1 / r') = 1 := by
      have hpr : 1 / p' + 1 / r' = 1 / q := by linarith
      rw [← mul_add, hpr, mul_one_div_cancel hq0.ne']
    have hhr : r * (1 / p') + r * (1 / q') = 1 := by
      have hpq : 1 / p' + 1 / q' = 1 / r := by linarith
      rw [← mul_add, hpq, mul_one_div_cancel hr0.ne']
    calc f z.1 * g z.2 * h (z.1 + z.2)
        = (f z.1 ^ (p * (1 / q')) * f z.1 ^ (p * (1 / r'))) *
          (g z.2 ^ (q * (1 / p')) * g z.2 ^ (q * (1 / r'))) *
          (h (z.1 + z.2) ^ (r * (1 / p')) * h (z.1 + z.2) ^ (r * (1 / q'))) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hfp, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hgq, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hhr, ENNReal.rpow_one]
      _ = g z.2 ^ (q * (1 / p')) * h (z.1 + z.2) ^ (r * (1 / p')) *
          (f z.1 ^ (p * (1 / q')) * h (z.1 + z.2) ^ (r * (1 / q'))) *
          (f z.1 ^ (p * (1 / r')) * g z.2 ^ (q * (1 / r'))) := by ring
  simp_rw [hfac]
  have hmu_meas : AEMeasurable u (volume.prod volume) :=
    ((hmeas_g.pow_const q).mul (hmeas_h.pow_const r)).pow_const (1 / p')
  have hmv_meas : AEMeasurable v (volume.prod volume) :=
    ((hmeas_f.pow_const p).mul (hmeas_h.pow_const r)).pow_const (1 / q')
  have hmw_meas : AEMeasurable w (volume.prod volume) :=
    ((hmeas_f.pow_const p).mul (hmeas_g.pow_const q)).pow_const (1 / r')
  have hstep := lintegral_mul_mul_le_three_holder (volume.prod volume) hp' hq' hr' hsum'
    hmu_meas hmv_meas hmw_meas
  -- Evaluate the three product integrals
  have hIu : ∫⁻ z : ℝ × ℝ, u z ^ p' ∂(volume.prod volume) =
      (∫⁻ y : ℝ, g y ^ q) * (∫⁻ z : ℝ, h z ^ r) := by
    have hpow : ∀ z : ℝ × ℝ, u z ^ p' = g z.2 ^ q * h (z.1 + z.2) ^ r := fun z => by
      dsimp only [u]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
    simp_rw [hpow]
    have hmu : AEMeasurable (fun z : ℝ × ℝ => g z.2 ^ q * h (z.1 + z.2) ^ r) (volume.prod volume) :=
      (hmeas_g.pow_const q).mul (hmeas_h.pow_const r)
    rw [lintegral_prod_symm _ hmu]
    have htr : ∀ y : ℝ, ∫⁻ x : ℝ, g y ^ q * h (x + y) ^ r = g y ^ q * ∫⁻ z : ℝ, h z ^ r := fun y => by
      have hm_hy : AEMeasurable (fun x : ℝ => h (x + y) ^ r) volume :=
        (hh.comp_quasiMeasurePreserving (measurePreserving_add_right volume y).quasiMeasurePreserving).pow_const r
      rw [lintegral_const_mul'' _ hm_hy]
      rw [lintegral_add_right_eq_self (fun z => h z ^ r) y]
    simp_rw [htr]
    rw [lintegral_mul_const'' _ (hg.pow_const q)]
  have hIv : ∫⁻ z : ℝ × ℝ, v z ^ q' ∂(volume.prod volume) =
      (∫⁻ x : ℝ, f x ^ p) * (∫⁻ z : ℝ, h z ^ r) := by
    have hpow : ∀ z : ℝ × ℝ, v z ^ q' = f z.1 ^ p * h (z.1 + z.2) ^ r := fun z => by
      dsimp only [v]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
    simp_rw [hpow]
    have hmv : AEMeasurable (fun z : ℝ × ℝ => f z.1 ^ p * h (z.1 + z.2) ^ r) (volume.prod volume) :=
      (hmeas_f.pow_const p).mul (hmeas_h.pow_const r)
    rw [lintegral_prod _ hmv]
    have htr : ∀ x : ℝ, ∫⁻ y : ℝ, f x ^ p * h (x + y) ^ r = f x ^ p * ∫⁻ z : ℝ, h z ^ r := fun x => by
      have hm_hx : AEMeasurable (fun y : ℝ => h (x + y) ^ r) volume :=
        (hh.comp_quasiMeasurePreserving (measurePreserving_add_left volume x).quasiMeasurePreserving).pow_const r
      rw [lintegral_const_mul'' _ hm_hx]
      rw [lintegral_add_left_eq_self (fun z => h z ^ r) x]
    simp_rw [htr]
    rw [lintegral_mul_const'' _ (hf.pow_const p)]
  have hIw : ∫⁻ z : ℝ × ℝ, w z ^ r' ∂(volume.prod volume) =
      (∫⁻ x : ℝ, f x ^ p) * (∫⁻ y : ℝ, g y ^ q) := by
    have hpow : ∀ z : ℝ × ℝ, w z ^ r' = f z.1 ^ p * g z.2 ^ q := fun z => by
      dsimp only [w]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr'0.ne', ENNReal.rpow_one]
    simp_rw [hpow]
    have hmw : AEMeasurable (fun z : ℝ × ℝ => f z.1 ^ p * g z.2 ^ q) (volume.prod volume) :=
      (hmeas_f.pow_const p).mul (hmeas_g.pow_const q)
    rw [lintegral_prod _ hmw]
    have htr : ∀ x : ℝ, ∫⁻ y : ℝ, f x ^ p * g y ^ q = f x ^ p * ∫⁻ y : ℝ, g y ^ q := fun x =>
      lintegral_const_mul'' _ (hg.pow_const q)
    simp_rw [htr]
    rw [lintegral_mul_const'' _ (hf.pow_const p)]
  rw [hIu, hIv, hIw] at hstep
  refine hstep.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hexp_f : 1 / q' + 1 / r' = 1 / p := by linarith
  have hexp_g : 1 / p' + 1 / r' = 1 / q := by linarith
  have hexp_h : 1 / p' + 1 / q' = 1 / r := by linarith
  calc (∫⁻ y, g y ^ q) ^ (1 / p') * (∫⁻ z, h z ^ r) ^ (1 / p') *
        ((∫⁻ x, f x ^ p) ^ (1 / q') * (∫⁻ z, h z ^ r) ^ (1 / q')) *
        ((∫⁻ x, f x ^ p) ^ (1 / r') * (∫⁻ y, g y ^ q) ^ (1 / r'))
      = ((∫⁻ x, f x ^ p) ^ (1 / q') * (∫⁻ x, f x ^ p) ^ (1 / r')) *
        ((∫⁻ y, g y ^ q) ^ (1 / p') * (∫⁻ y, g y ^ q) ^ (1 / r')) *
        ((∫⁻ z, h z ^ r) ^ (1 / p') * (∫⁻ z, h z ^ r) ^ (1 / q')) := by ring
    _ = (∫⁻ x, f x ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q) *
        (∫⁻ z, h z ^ r) ^ (1 / r) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hexp_f,
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hexp_g,
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hexp_h]

/-! ### Part 2: 1D Heat Kernel and Regularity of Heat Flow -/

/-- The 1D heat kernel `G_s(x) = (4 π s)^(-1/2) exp(-x^2 / (4 s))` for `s > 0`. -/
noncomputable def heatKernel (s x : ℝ) : ℝ :=
  (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / (4 * s))

lemma heatKernel_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < heatKernel s x := by
  unfold heatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma integral_heatKernel {s : ℝ} (hs : 0 < s) : ∫ x : ℝ, heatKernel s x = 1 := by
  unfold heatKernel
  rw [integral_const_mul]
  have h1 : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * s))) =
      fun x => Real.exp (-(1 / (4 * s)) * x ^ 2) := by
    funext x; congr 1; ring
  rw [h1, integral_gaussian (1 / (4 * s))]
  have hpi : 0 < 4 * Real.pi * s := by positivity
  rw [show Real.pi / (1 / (4 * s)) = 4 * Real.pi * s by field_simp,
    Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
  norm_num

lemma hasDerivAt_heatKernel_x {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (heatKernel s) (-(x / (2 * s)) * heatKernel s x) x := by
  unfold heatKernel
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / (4 * s)) (-(2 * x) / (4 * s)) x := by
    have hd := (((hasDerivAt_pow 2 x).neg).div_const (4 * s))
    convert hd using 1; ring
  have h2 := h1.exp
  have h3 := h2.const_mul ((4 * Real.pi * s) ^ (-(1 : ℝ) / 2))
  convert h3 using 1
  field_simp [hs.ne']; ring

lemma hasDerivAt_heatKernel_xx {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun y => -(y / (2 * s)) * heatKernel s y)
      ((x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y / (2 * s))) (-(1 / (2 * s))) x := by
    have hd := ((hasDerivAt_id' x).div_const (2 * s)).neg
    exact hd
  have h2 := h1.mul (hasDerivAt_heatKernel_x hs x)
  convert h2 using 1
  field_simp [hs.ne']; ring

lemma hasDerivAt_heatKernel_s {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun u => heatKernel u x)
      ((x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s x) s := by
  unfold heatKernel
  have hpi : 0 < 4 * Real.pi * s := by positivity
  have h1 : HasDerivAt (fun u : ℝ => (4 * Real.pi * u) ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * (4 * Real.pi * s) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi)) s := by
    have ha : HasDerivAt (fun u : ℝ => 4 * Real.pi * u) (4 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
    exact (Real.hasDerivAt_rpow_const (Or.inl hpi.ne')).comp s ha
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(x ^ 2) / (4 * u)))
      (Real.exp (-(x ^ 2) / (4 * s)) * (x ^ 2 / (4 * s ^ 2))) s := by
    have ha : HasDerivAt (fun u : ℝ => -(x ^ 2) / (4 * u)) (x ^ 2 / (4 * s ^ 2)) s := by
      have h4u : HasDerivAt (fun u : ℝ => 4 * u) 4 s := by
        simpa using (hasDerivAt_id s).const_mul 4
      have hdiv := (hasDerivAt_const s (-(x ^ 2))).div h4u (by positivity)
      convert hdiv using 1; field_simp [hs.ne']; ring
    exact (Real.hasDerivAt_exp _).comp s ha
  have h3 := h1.mul h2
  convert h3 using 1
  have hrpow : (4 * Real.pi * s) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi * s) =
      (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add_one hpi.ne']; ring_nf
  have hterm : -(1 : ℝ) / 2 * (4 * Real.pi * s) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi) =
      -(1 / (2 * s)) * (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) := by
    calc -(1 : ℝ) / 2 * (4 * Real.pi * s) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi)
        = -(1 / (2 * s)) * ((4 * Real.pi * s) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi * s)) := by
          field_simp [hs.ne', Real.pi_pos.ne']
      _ = -(1 / (2 * s)) * (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) := by rw [hrpow]
  rw [hterm]; ring

/-- Elementary quadratic lower bound `(x - w)^2 ≥ x^2 / 2 - w^2` for all `x, w ∈ ℝ`. -/
lemma sq_sub_ge_half_sq_sub (x w : ℝ) : x ^ 2 / 2 - w ^ 2 ≤ (x - w) ^ 2 := by
  nlinarith [sq_nonneg (x - 2 * w)]

/-- Integrability of `x ↦ |x|^k * exp(-b * x^2)` for `b > 0` and `k : ℕ`. -/
lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-b * x ^ 2)) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(b / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  -- `|x|^k * exp(-(b/2) * x^2)` is bounded on ℝ
  have hbd : ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * Real.exp (-(b / 2) * x ^ 2) ≤ C := by
    have hpol : ∀ x : ℝ, |x| ^ k * Real.exp (-(b / 2) * x ^ 2) ≤
        (1 + (b / 2)⁻¹ * ((b / 2) * x ^ 2)) ^ k * Real.exp (-((b / 2) * x ^ 2)) := fun x => by
      have hle : |x| ≤ 1 + (b / 2)⁻¹ * ((b / 2) * x ^ 2) := by
        rw [inv_mul_cancel_left₀ (by linarith : b / 2 ≠ 0)]
        nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have h1' : |x| ^ k ≤ (1 + (b / 2)⁻¹ * ((b / 2) * x ^ 2)) ^ k :=
        pow_le_pow_left₀ (abs_nonneg x) hle k
      have h2' : Real.exp (-(b / 2) * x ^ 2) = Real.exp (-((b / 2) * x ^ 2)) := by congr 1; ring
      rw [h2']
      exact mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
    have htop : Tendsto (fun u : ℝ => (1 + (b / 2)⁻¹ * u) ^ k * Real.exp (-u)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => (1 + (b / 2)⁻¹ * u) ^ k / Real.exp u) atTop (𝓝 0) := by
        have hsub : ∀ᶠ u : ℝ in atTop,
            (1 + (b / 2)⁻¹ * u) ^ k / Real.exp u ≤
            ((1 + (b / 2)⁻¹) ^ k) * (u ^ k / Real.exp u) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
          have hle : 1 + (b / 2)⁻¹ * u ≤ (1 + (b / 2)⁻¹) * u := by nlinarith [inv_pos.mpr (show 0 < b / 2 by linarith)]
          have hpow := pow_le_pow_left₀ (by positivity) hle k
          rw [mul_pow] at hpow
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hpow (Real.exp_pos u).le
        refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity) hsub ?_
        have hlim0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul ((1 + (b / 2)⁻¹) ^ k)
        rw [mul_zero] at hlim0
        simpa [div_eq_mul_inv, Real.exp_neg] using hlim0
      simpa [div_eq_mul_inv, Real.exp_neg] using h0
    obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp htop) 1 zero_lt_one
    set R := Real.sqrt (max U 0 / (b / 2)) + 1
    have hR : 0 ≤ R := by positivity
    have hcont : Continuous (fun x : ℝ => |x| ^ k * Real.exp (-(b / 2) * x ^ 2)) := by fun_prop
    obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
      ⟨0, by constructor <;> linarith⟩ hcont.continuousOn
    refine ⟨max 1 (|x0| ^ k * Real.exp (-(b / 2) * x0 ^ 2)), fun x => ?_⟩
    by_cases hx : x ∈ Icc (-R) R
    · exact (hx0 hx).trans (le_max_right _ _)
    · have habs : R < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1' | h2'
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hu_ge : U ≤ (b / 2) * x ^ 2 := by
        have h1' : max U 0 / (b / 2) ≤ x ^ 2 := by
          rw [← sq_abs x]
          have hsq : Real.sqrt (max U 0 / (b / 2)) ≤ |x| := by dsimp only [R] at habs; linarith
          calc max U 0 / (b / 2) = (Real.sqrt (max U 0 / (b / 2))) ^ 2 :=
                (Real.sq_sqrt (by positivity)).symm
            _ ≤ |x| ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (max U 0 / (b / 2)), abs_nonneg x]) hsq
        have h2' : max U 0 ≤ (b / 2) * x ^ 2 := by
          rw [mul_comm]; exact (div_le_iff₀ (by linarith : 0 < b / 2)).mp h1'
        exact (le_max_left U 0).trans h2'
      have hdist := hU ((b / 2) * x ^ 2) hu_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact ((hpol x).trans hdist.le).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hbd
  refine (h1.const_mul (max C 0)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (Real.exp_pos _).le

/-- Structure bundling a nonnegative continuous compactly supported function on `ℝ`
with positive integral and support in `[-R, R]`. -/
structure SmoothTestFn where
  φ : ℝ → ℝ
  cont : Continuous φ
  nonneg : ∀ x, 0 ≤ φ x
  R : ℝ
  hR : 0 < R
  supp : ∀ x, R < |x| → φ x = 0
  M : ℝ
  hM : 0 < M
  bound : ∀ x, φ x ≤ M
  int_pos : 0 < ∫ x : ℝ, φ x

lemma SmoothTestFn.integrable (Φ : SmoothTestFn) : Integrable Φ.φ := by
  have hcs : HasCompactSupport Φ.φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Φ.R) (b := Φ.R)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hgt : Φ.R < |x| := by
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith [Φ.hR])]; linarith
      · rw [abs_of_pos (by linarith [Φ.hR])]; linarith
    exact hx (Φ.supp x hgt)
  exact Φ.cont.integrable_of_hasCompactSupport hcs

/-- The heat flow `v(t, x) = ∫ G_{a t}(x - w) φ(w) dw`. -/
noncomputable def heatFlow (φ : ℝ → ℝ) (a t x : ℝ) : ℝ :=
  ∫ w : ℝ, heatKernel (a * t) (x - w) * φ w

lemma heatFlow_integrable (Φ : SmoothTestFn) {a t : ℝ} (_ha : 0 < a) (_ht : 0 < t) (x : ℝ) :
    Integrable (fun w : ℝ => heatKernel (a * t) (x - w) * Φ.φ w) := by
  have hcs : HasCompactSupport (fun w : ℝ => heatKernel (a * t) (x - w) * Φ.φ w) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Φ.R) (b := Φ.R)) ?_
    intro w hw
    rw [Function.mem_support] at hw
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hgt : Φ.R < |w| := by
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith [Φ.hR])]; linarith
      · rw [abs_of_pos (by linarith [Φ.hR])]; linarith
    exact hw (by rw [Φ.supp w hgt, mul_zero])
  have hcont : Continuous (fun w : ℝ => heatKernel (a * t) (x - w) * Φ.φ w) := by
    have hΦ := Φ.cont; unfold heatKernel; fun_prop
  exact hcont.integrable_of_hasCompactSupport hcs

lemma heatFlow_pos (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    0 < heatFlow Φ.φ a t x := by
  have hat : 0 < a * t := mul_pos ha ht
  -- On `[-R, R]`, `heatKernel (a * t) (x - w)` is bounded below by a positive constant `c`
  set c := (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) * Real.exp (-((|x| + Φ.R) ^ 2) / (4 * (a * t)))
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hle : ∀ w : ℝ, c * Φ.φ w ≤ heatKernel (a * t) (x - w) * Φ.φ w := fun w => by
    by_cases hw : |w| ≤ Φ.R
    · refine mul_le_mul_of_nonneg_right ?_ (Φ.nonneg w)
      unfold heatKernel
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [neg_le_neg_iff]
      have hab : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
      have hsq : (x - w) ^ 2 ≤ (|x| + Φ.R) ^ 2 := by
        rw [← sq_abs (x - w)]
        exact sq_le_sq' (by linarith [abs_nonneg (x - w), abs_nonneg x, Φ.hR]) hab
      exact hsq
    · push Not at hw
      rw [Φ.supp w hw, mul_zero, mul_zero]
  have hint := integral_mono (Φ.integrable.const_mul c) (heatFlow_integrable Φ ha ht x) hle
  rw [integral_const_mul] at hint
  exact lt_of_lt_of_le (mul_pos hc Φ.int_pos) hint

lemma heatFlow_le_M (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    heatFlow Φ.φ a t x ≤ Φ.M := by
  have hat : 0 < a * t := mul_pos ha ht
  have hintG : Integrable (fun w : ℝ => heatKernel (a * t) (x - w) * Φ.M) := by
    have h1 : Integrable (fun w : ℝ => heatKernel (a * t) (x - w)) := by
      have : Integrable (fun u : ℝ => heatKernel (a * t) u) := by
        unfold heatKernel
        have h2 : (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (a * t)))) =
            fun u => Real.exp (-(1 / (4 * (a * t))) * u ^ 2) := by
          funext u; congr 1; ring
        have h3 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (a * t)))) := by
          rw [h2]; exact integrable_exp_neg_mul_sq (by positivity)
        exact h3.const_mul _
      exact this.comp_sub_left x
    exact h1.mul_const Φ.M
  have hle : ∀ w : ℝ, heatKernel (a * t) (x - w) * Φ.φ w ≤ heatKernel (a * t) (x - w) * Φ.M :=
    fun w => mul_le_mul_of_nonneg_left (Φ.bound w) (heatKernel_pos hat _).le
  have hmono := integral_mono (heatFlow_integrable Φ ha ht x) hintG hle
  refine hmono.trans_eq ?_
  rw [integral_mul_const]
  have htr : ∫ w : ℝ, heatKernel (a * t) (x - w) = 1 := by
    rw [integral_sub_left_eq_self (heatKernel (a * t)) volume x]
    exact integral_heatKernel hat
  rw [htr, one_mul]

/-- Global Gaussian upper bound on `heatFlow Φ.φ a t x` valid for all `x ∈ ℝ` and `t > 0`. -/
lemma heatFlow_le_gaussian (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    heatFlow Φ.φ a t x ≤
      (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * (a * t))) *
      (∫ w : ℝ, Φ.φ w) * Real.exp (-(x ^ 2) / (8 * (a * t))) := by
  have hat : 0 < a * t := mul_pos ha ht
  set C := (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * (a * t))) *
    Real.exp (-(x ^ 2) / (8 * (a * t)))
  have hle : ∀ w : ℝ, heatKernel (a * t) (x - w) * Φ.φ w ≤ C * Φ.φ w := fun w => by
    by_cases hw : |w| ≤ Φ.R
    · refine mul_le_mul_of_nonneg_right ?_ (Φ.nonneg w)
      unfold heatKernel
      dsimp only [C]
      rw [show (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * (a * t))) *
          Real.exp (-(x ^ 2) / (8 * (a * t))) =
        (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) *
          (Real.exp (Φ.R ^ 2 / (4 * (a * t))) * Real.exp (-(x ^ 2) / (8 * (a * t)))) by ring,
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
      have hsq : w ^ 2 ≤ Φ.R ^ 2 := by
        rw [← sq_abs w]
        exact sq_le_sq' (by linarith [abs_nonneg w, Φ.hR]) hw
      have hquad := sq_sub_ge_half_sq_sub x w
      have h4 : 0 < 4 * (a * t) := by positivity
      have hnum : -(x - w) ^ 2 ≤ Φ.R ^ 2 - x ^ 2 / 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum h4.le
      have hrhs : (Φ.R ^ 2 - x ^ 2 / 2) / (4 * (a * t)) =
          Φ.R ^ 2 / (4 * (a * t)) + -(x ^ 2) / (8 * (a * t)) := by
        field_simp [h4.ne']; ring
      linarith
    · push Not at hw
      rw [Φ.supp w hw, mul_zero, mul_zero]
  have hmono := integral_mono (heatFlow_integrable Φ ha ht x) (Φ.integrable.const_mul C) hle
  rw [integral_const_mul] at hmono
  refine hmono.trans_eq ?_
  dsimp only [C]; ring

/-- Uniform Gaussian upper bound on `heatFlow Φ.φ a t x` for `0 < t ≤ 1`. -/
lemma heatFlow_le_gaussian_small_t (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (x : ℝ) :
    heatFlow Φ.φ a t x ≤
      Φ.M * Real.sqrt 2 * Real.exp (Φ.R ^ 2 / (8 * a)) * Real.exp (-(x ^ 2) / (32 * a)) := by
  have hat : 0 < a * t := mul_pos ha ht0
  by_cases hx : |x| ≤ 2 * Φ.R
  · refine (heatFlow_le_M Φ ha ht0 x).trans ?_
    have hsq : x ^ 2 ≤ 4 * Φ.R ^ 2 := by
      rw [← sq_abs x]
      nlinarith [sq_le_sq' (by linarith [abs_nonneg x, Φ.hR]) hx]
    have hexp1 : 1 ≤ Real.exp (Φ.R ^ 2 / (8 * a)) * Real.exp (-(x ^ 2) / (32 * a)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : Φ.R ^ 2 / (8 * a) + -(x ^ 2) / (32 * a) = (4 * Φ.R ^ 2 - x ^ 2) / (32 * a) := by
        field_simp [ha.ne']; ring
      rw [this]
      exact div_nonneg (by linarith) (by positivity)
    have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc Φ.M = Φ.M * 1 * 1 := by ring
      _ ≤ Φ.M * Real.sqrt 2 * (Real.exp (Φ.R ^ 2 / (8 * a)) * Real.exp (-(x ^ 2) / (32 * a))) := by
          have hM0 := Φ.hM.le
          have h1' : Φ.M * 1 ≤ Φ.M * Real.sqrt 2 := mul_le_mul_of_nonneg_left hrt2 hM0
          exact mul_le_mul h1' hexp1 zero_le_one (by positivity)
      _ = Φ.M * Real.sqrt 2 * Real.exp (Φ.R ^ 2 / (8 * a)) * Real.exp (-(x ^ 2) / (32 * a)) := by ring
  · push Not at hx
    -- For |x| > 2R and |w| ≤ R, |x - w| ≥ |x|/2, so (x - w)^2 ≥ x^2 / 4
    set K := Φ.M * Real.exp (-(x ^ 2) / (32 * a)) * Real.sqrt 2
    have hle : ∀ w : ℝ, heatKernel (a * t) (x - w) * Φ.φ w ≤
        K * heatKernel (2 * (a * t)) (x - w) := fun w => by
      by_cases hw : |w| ≤ Φ.R
      · have hdist : |x| / 2 ≤ |x - w| := by
          have := abs_sub_abs_le_abs_sub x w
          linarith
        have hsq : x ^ 2 / 4 ≤ (x - w) ^ 2 := by
          rw [← sq_abs x, ← sq_abs (x - w)]
          have h1 := sq_le_sq' (by linarith [abs_nonneg x, abs_nonneg (x - w)]) hdist
          linarith
        have hexp_split : Real.exp (-((x - w) ^ 2) / (4 * (a * t))) ≤
            Real.exp (-(x ^ 2) / (32 * a)) * Real.exp (-((x - w) ^ 2) / (4 * (2 * (a * t)))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -((x - w) ^ 2) / (4 * (a * t)) =
              -((x - w) ^ 2) / (8 * (a * t)) + -((x - w) ^ 2) / (4 * (2 * (a * t))) := by
            field_simp [hat.ne']; ring
          have h2 : x ^ 2 / (32 * a) ≤ (x - w) ^ 2 / (8 * (a * t)) := by
            calc x ^ 2 / (32 * a) = (x ^ 2 / 4) / (8 * a) := by ring
              _ ≤ (x - w) ^ 2 / (8 * a) := div_le_div_of_nonneg_right hsq (by positivity)
              _ ≤ (x - w) ^ 2 / (8 * (a * t)) := by
                  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
                  nlinarith [ha, ht1]
          have h3 : -((x - w) ^ 2) / (8 * (a * t)) ≤ -(x ^ 2) / (32 * a) := by
            rw [neg_div, neg_div]; linarith
          linarith
        have hconst : (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) =
            Real.sqrt 2 * (4 * Real.pi * (2 * (a * t))) ^ (-(1 : ℝ) / 2) := by
          have h1 : 4 * Real.pi * (2 * (a * t)) = 2 * (4 * Real.pi * (a * t)) := by ring
          have hmul : (4 * Real.pi * (2 * (a * t))) ^ (-(1 : ℝ) / 2) =
              (2 : ℝ) ^ (-(1 : ℝ) / 2) * (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) := by
            rw [h1, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
          have h2 : Real.sqrt 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            norm_num
          rw [hmul, ← mul_assoc (Real.sqrt 2), h2, one_mul]
        calc heatKernel (a * t) (x - w) * Φ.φ w
            ≤ heatKernel (a * t) (x - w) * Φ.M :=
              mul_le_mul_of_nonneg_left (Φ.bound w) (heatKernel_pos hat _).le
          _ = Φ.M * (Real.sqrt 2 * (4 * Real.pi * (2 * (a * t))) ^ (-(1 : ℝ) / 2) *
                Real.exp (-((x - w) ^ 2) / (4 * (a * t)))) := by
              unfold heatKernel; rw [hconst]; ring
          _ ≤ Φ.M * (Real.sqrt 2 * (4 * Real.pi * (2 * (a * t))) ^ (-(1 : ℝ) / 2) *
                (Real.exp (-(x ^ 2) / (32 * a)) * Real.exp (-((x - w) ^ 2) / (4 * (2 * (a * t)))))) := by
              have hM0 := Φ.hM.le
              gcongr
          _ = K * heatKernel (2 * (a * t)) (x - w) := by unfold heatKernel; dsimp only [K]; ring
      · push Not at hw
        rw [Φ.supp w hw, mul_zero]
        have hM0 := Φ.hM.le
        exact mul_nonneg (by dsimp only [K]; positivity) (heatKernel_pos (by positivity) _).le
    have hintG : Integrable (fun w : ℝ => K * heatKernel (2 * (a * t)) (x - w)) := by
      have h1 : Integrable (fun u : ℝ => heatKernel (2 * (a * t)) u) := by
        unfold heatKernel
        have h2 : (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (2 * (a * t))))) =
            fun u => Real.exp (-(1 / (8 * (a * t))) * u ^ 2) := by funext u; congr 1; ring
        have h3 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (4 * (2 * (a * t))))) := by
          rw [h2]; exact integrable_exp_neg_mul_sq (by positivity)
        exact h3.const_mul _
      exact (h1.comp_sub_left x).const_mul K
    have hmono := integral_mono (heatFlow_integrable Φ ha ht0 x) hintG hle
    rw [integral_const_mul, integral_sub_left_eq_self (heatKernel (2 * (a * t))) volume x,
      integral_heatKernel (by positivity), mul_one] at hmono
    refine hmono.trans ?_
    dsimp only [K]
    have h1 : (1 : ℝ) ≤ Real.exp (Φ.R ^ 2 / (8 * a)) := Real.one_le_exp (by positivity)
    have hM0 := Φ.hM.le
    calc Φ.M * Real.exp (-(x ^ 2) / (32 * a)) * Real.sqrt 2
        = Φ.M * Real.sqrt 2 * 1 * Real.exp (-(x ^ 2) / (32 * a)) := by ring
      _ ≤ Φ.M * Real.sqrt 2 * Real.exp (Φ.R ^ 2 / (8 * a)) * Real.exp (-(x ^ 2) / (32 * a)) := by
          gcongr

/-- First `x`-derivative of `heatFlow`. -/
noncomputable def heatFlowDx (φ : ℝ → ℝ) (a t x : ℝ) : ℝ :=
  ∫ w : ℝ, (-(x - w) / (2 * (a * t))) * heatKernel (a * t) (x - w) * φ w

/-- Second `x`-derivative of `heatFlow` (also `1/a` times `t`-derivative). -/
noncomputable def heatFlowDxx (φ : ℝ → ℝ) (a t x : ℝ) : ℝ :=
  ∫ w : ℝ, ((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
    heatKernel (a * t) (x - w) * φ w

lemma heatFlowDx_bound (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    |heatFlowDx Φ.φ a t x| ≤ ((|x| + Φ.R) / (2 * (a * t))) * heatFlow Φ.φ a t x := by
  have hat : 0 < a * t := mul_pos ha ht
  unfold heatFlowDx
  refine (abs_integral_le_integral_abs).trans ?_
  have hint_abs : Integrable (fun w : ℝ =>
      |(-(x - w) / (2 * (a * t))) * heatKernel (a * t) (x - w) * Φ.φ w|) := by
    refine ((heatFlow_integrable Φ ha ht x).const_mul ((|x| + Φ.R) / (2 * (a * t)))).mono'
      (by
        have hcont : Continuous (fun w : ℝ =>
            |(-(x - w) / (2 * (a * t))) * heatKernel (a * t) (x - w) * Φ.φ w|) := by
          have hΦ := Φ.cont; unfold heatKernel; fun_prop
        exact hcont.aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w),
        abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (a * t))]
      have hab : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
      have hφ0 := Φ.nonneg w
      have hG0 := (heatKernel_pos hat (x - w)).le
      calc |x - w| / (2 * (a * t)) * heatKernel (a * t) (x - w) * Φ.φ w
          ≤ (|x| + Φ.R) / (2 * (a * t)) * heatKernel (a * t) (x - w) * Φ.φ w := by gcongr
        _ = (|x| + Φ.R) / (2 * (a * t)) * (heatKernel (a * t) (x - w) * Φ.φ w) := by ring
    · push Not at hw; rw [Φ.supp w hw]; simp
  have hle : ∀ w : ℝ, |(-(x - w) / (2 * (a * t))) * heatKernel (a * t) (x - w) * Φ.φ w| ≤
      ((|x| + Φ.R) / (2 * (a * t))) * (heatKernel (a * t) (x - w) * Φ.φ w) := fun w => by
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w),
        abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (a * t))]
      have hab : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
      have hφ0 := Φ.nonneg w
      have hG0 := (heatKernel_pos hat (x - w)).le
      calc |x - w| / (2 * (a * t)) * heatKernel (a * t) (x - w) * Φ.φ w
          ≤ (|x| + Φ.R) / (2 * (a * t)) * heatKernel (a * t) (x - w) * Φ.φ w := by gcongr
        _ = (|x| + Φ.R) / (2 * (a * t)) * (heatKernel (a * t) (x - w) * Φ.φ w) := by ring
    · push Not at hw; rw [Φ.supp w hw]; simp
  have hmono := integral_mono hint_abs
    ((heatFlow_integrable Φ ha ht x).const_mul ((|x| + Φ.R) / (2 * (a * t)))) hle
  rwa [integral_const_mul] at hmono

lemma heatFlowDxx_bound (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    |heatFlowDxx Φ.φ a t x| ≤
      (((|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)))) * heatFlow Φ.φ a t x := by
  have hat : 0 < a * t := mul_pos ha ht
  unfold heatFlowDxx
  refine (abs_integral_le_integral_abs).trans ?_
  set B := (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))
  have hle : ∀ w : ℝ, |((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
      heatKernel (a * t) (x - w) * Φ.φ w| ≤
      B * (heatKernel (a * t) (x - w) * Φ.φ w) := fun w => by
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w)]
      have h1 : |(x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))| ≤ B := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        dsimp only [B]
        have hab : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
        have hsq : (x - w) ^ 2 ≤ (|x| + Φ.R) ^ 2 := by
          rw [← sq_abs (x - w)]
          exact sq_le_sq' (by linarith [abs_nonneg (x - w), abs_nonneg x, Φ.hR]) hab
        gcongr
      have hφ0 := Φ.nonneg w
      have hG0 := (heatKernel_pos hat (x - w)).le
      calc |(x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))| *
            heatKernel (a * t) (x - w) * Φ.φ w
          ≤ B * heatKernel (a * t) (x - w) * Φ.φ w := by gcongr
        _ = B * (heatKernel (a * t) (x - w) * Φ.φ w) := by ring
    · push Not at hw; rw [Φ.supp w hw]; simp
  have hint_abs : Integrable (fun w : ℝ =>
      |((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
        heatKernel (a * t) (x - w) * Φ.φ w|) := by
    refine ((heatFlow_integrable Φ ha ht x).const_mul B).mono'
      (by
        have hcont : Continuous (fun w : ℝ =>
            |((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
              heatKernel (a * t) (x - w) * Φ.φ w|) := by
          have hΦ := Φ.cont; unfold heatKernel; fun_prop
        exact hcont.aestronglyMeasurable)
      (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hle w)
  have hmono := integral_mono hint_abs ((heatFlow_integrable Φ ha ht x).const_mul B) hle
  rwa [integral_const_mul] at hmono

lemma hasDerivAt_heatFlow_x (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heatFlow Φ.φ a t y) (heatFlowDx Φ.φ a t x) x := by
  unfold heatFlow heatFlowDx
  have hat : 0 < a * t := mul_pos ha ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y w => heatKernel (a * t) (y - w) * Φ.φ w)
    (F' := fun y w => (-(y - w) / (2 * (a * t))) * heatKernel (a * t) (y - w) * Φ.φ w)
    (bound := fun w => (((|x| + 1 + Φ.R) / (2 * (a * t))) * (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2)) * Φ.φ w)
    (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => (heatFlow_integrable Φ ha ht y).aestronglyMeasurable
  · exact heatFlow_integrable Φ ha ht x
  · have hcont : Continuous (fun w : ℝ =>
        (-(x - w) / (2 * (a * t))) * heatKernel (a * t) (x - w) * Φ.φ w) := by
      have hΦ := Φ.cont; unfold heatKernel; fun_prop
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun w y hy => ?_
    rw [Real.norm_eq_abs]
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w),
        abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (a * t))]
      have hyx : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hyw : |y - w| ≤ |x| + 1 + Φ.R := by
        have h1 : |y - w| ≤ |y - x| + |x - w| := by simpa using abs_sub_le y x w
        have h2 : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
        linarith
      have hG : heatKernel (a * t) (y - w) ≤ (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) := by
        unfold heatKernel
        have : Real.exp (-((y - w) ^ 2) / (4 * (a * t))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * (a * t)) (-(1 : ℝ) / 2)]
      have hφ0 := Φ.nonneg w
      have hG0 := (heatKernel_pos hat (y - w)).le
      have hR0 := Φ.hR.le
      gcongr
    · push Not at hw; rw [Φ.supp w hw]; simp
  · exact Φ.integrable.const_mul _
  · refine Eventually.of_forall fun w y _ => ?_
    have h1 : HasDerivAt (fun z : ℝ => z - w) 1 y := by simpa using (hasDerivAt_id' y).sub_const w
    have h2 := (hasDerivAt_heatKernel_x hat (y - w)).comp y h1
    have h3 : HasDerivAt (fun z => heatKernel (a * t) (z - w) * Φ.φ w)
        ((-( (y - w) / (2 * (a * t))) * heatKernel (a * t) (y - w)) * 1 * Φ.φ w) y :=
      h2.mul_const (Φ.φ w)
    convert h3 using 1; ring

lemma hasDerivAt_heatFlowDx_x (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heatFlowDx Φ.φ a t y) (heatFlowDxx Φ.φ a t x) x := by
  unfold heatFlowDx heatFlowDxx
  have hat : 0 < a * t := mul_pos ha ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y w => (-(y - w) / (2 * (a * t))) * heatKernel (a * t) (y - w) * Φ.φ w)
    (F' := fun y w => ((y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
      heatKernel (a * t) (y - w) * Φ.φ w)
    (bound := fun w => (((|x| + 1 + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) *
      (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2)) * Φ.φ w)
    (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => by
      have hcont : Continuous (fun w : ℝ =>
          (-(y - w) / (2 * (a * t))) * heatKernel (a * t) (y - w) * Φ.φ w) := by
        have hΦ := Φ.cont; unfold heatKernel; fun_prop
      exact hcont.aestronglyMeasurable
  · refine ((heatFlow_integrable Φ ha ht x).const_mul ((|x| + Φ.R) / (2 * (a * t)))).mono'
      (by
        have hcont : Continuous (fun w : ℝ =>
            (-(x - w) / (2 * (a * t))) * heatKernel (a * t) (x - w) * Φ.φ w) := by
          have hΦ := Φ.cont; unfold heatKernel; fun_prop
        exact hcont.aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w),
        abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (a * t))]
      have hab : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
      have hφ0 := Φ.nonneg w
      have hG0 := (heatKernel_pos hat (x - w)).le
      calc |x - w| / (2 * (a * t)) * heatKernel (a * t) (x - w) * Φ.φ w
          ≤ (|x| + Φ.R) / (2 * (a * t)) * heatKernel (a * t) (x - w) * Φ.φ w := by gcongr
        _ = (|x| + Φ.R) / (2 * (a * t)) * (heatKernel (a * t) (x - w) * Φ.φ w) := by ring
    · push Not at hw; rw [Φ.supp w hw]; simp
  · have hcont : Continuous (fun w : ℝ =>
        ((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
          heatKernel (a * t) (x - w) * Φ.φ w) := by
      have hΦ := Φ.cont; unfold heatKernel; fun_prop
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun w y hy => ?_
    rw [Real.norm_eq_abs]
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w)]
      have hyx : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hyw : |y - w| ≤ |x| + 1 + Φ.R := by
        have h1 : |y - w| ≤ |y - x| + |x - w| := by simpa using abs_sub_le y x w
        have h2 : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
        linarith
      have hsq : (y - w) ^ 2 ≤ (|x| + 1 + Φ.R) ^ 2 := by
        rw [← sq_abs (y - w)]
        exact sq_le_sq' (by linarith [abs_nonneg (y - w), abs_nonneg x, Φ.hR]) hyw
      have h1 : |(y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))| ≤
          (|x| + 1 + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        gcongr
      have hG : heatKernel (a * t) (y - w) ≤ (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) := by
        unfold heatKernel
        have : Real.exp (-((y - w) ^ 2) / (4 * (a * t))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * (a * t)) (-(1 : ℝ) / 2)]
      have hφ0 := Φ.nonneg w
      have hG0 := (heatKernel_pos hat (y - w)).le
      gcongr
    · push Not at hw; rw [Φ.supp w hw]; simp
  · exact Φ.integrable.const_mul _
  · refine Eventually.of_forall fun w y _ => ?_
    have h1 : HasDerivAt (fun z : ℝ => z - w) 1 y := by simpa using (hasDerivAt_id' y).sub_const w
    have h2 := (hasDerivAt_heatKernel_xx hat (y - w)).comp y h1
    have h3 : HasDerivAt (fun z => -((z - w) / (2 * (a * t))) * heatKernel (a * t) (z - w) * Φ.φ w)
        (((y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) * heatKernel (a * t) (y - w) * 1 * Φ.φ w) y :=
      h2.mul_const (Φ.φ w)
    have hfn : (fun z => -(z - w) / (2 * (a * t)) * heatKernel (a * t) (z - w) * Φ.φ w) =
        fun z => -((z - w) / (2 * (a * t))) * heatKernel (a * t) (z - w) * Φ.φ w := by
      funext z; ring
    rw [hfn]; convert h3 using 1; ring

lemma hasDerivAt_heatFlow_t (Φ : SmoothTestFn) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => heatFlow Φ.φ a u x) (a * heatFlowDxx Φ.φ a t x) t := by
  unfold heatFlow
  have hat : 0 < a * t := mul_pos ha ht
  have hδ : 0 < t / 2 := by positivity
  have hs0 : 0 < a * (t / 2) := by positivity
  have hres : HasDerivAt (fun u => ∫ w : ℝ, heatKernel (a * u) (x - w) * Φ.φ w)
      (∫ w : ℝ, a * (((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
        heatKernel (a * t) (x - w)) * Φ.φ w) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u w => heatKernel (a * u) (x - w) * Φ.φ w)
      (F' := fun u w => a * (((x - w) ^ 2 / (4 * (a * u) ^ 2) - 1 / (2 * (a * u))) *
        heatKernel (a * u) (x - w)) * Φ.φ w)
      (bound := fun w => (a * (((|x| + Φ.R) ^ 2 / (4 * (a * (t / 2)) ^ 2) + 1 / (2 * (a * (t / 2)))) *
        (4 * Real.pi * (a * (t / 2))) ^ (-(1 : ℝ) / 2))) * Φ.φ w)
      (Metric.ball_mem_nhds t hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
      have hu_pos : 0 < u := by
        have : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        linarith [(abs_lt.mp this).1]
      exact (heatFlow_integrable Φ ha hu_pos x).aestronglyMeasurable
    · exact heatFlow_integrable Φ ha ht x
    · have hcont : Continuous (fun w : ℝ =>
          a * (((x - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
            heatKernel (a * t) (x - w)) * Φ.φ w) := by
        have hΦ := Φ.cont; unfold heatKernel; fun_prop
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun w u hu => ?_
      have hu_ge : t / 2 ≤ u := by
        have : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        linarith [(abs_lt.mp this).1]
      have hau : a * (t / 2) ≤ a * u := by nlinarith
      have hau_pos : 0 < a * u := lt_of_lt_of_le hs0 hau
      rw [Real.norm_eq_abs]
      by_cases hw : |w| ≤ Φ.R
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (heatKernel_pos hau_pos _),
          abs_of_nonneg (Φ.nonneg w)]
        have hab : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
        have hsq : (x - w) ^ 2 ≤ (|x| + Φ.R) ^ 2 := by
          rw [← sq_abs (x - w)]
          exact sq_le_sq' (by linarith [abs_nonneg (x - w), abs_nonneg x, Φ.hR]) hab
        have h1 : |(x - w) ^ 2 / (4 * (a * u) ^ 2) - 1 / (2 * (a * u))| ≤
            (|x| + Φ.R) ^ 2 / (4 * (a * (t / 2)) ^ 2) + 1 / (2 * (a * (t / 2))) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          gcongr
        have hG : heatKernel (a * u) (x - w) ≤ (4 * Real.pi * (a * (t / 2))) ^ (-(1 : ℝ) / 2) := by
          unfold heatKernel
          have h_exp : Real.exp (-((x - w) ^ 2) / (4 * (a * u))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have h_pow : (4 * Real.pi * (a * u)) ^ (-(1 : ℝ) / 2) ≤ (4 * Real.pi * (a * (t / 2))) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
          nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * (a * u)) (-(1 : ℝ) / 2)]
        have hφ0 := Φ.nonneg w
        have hG0 := (heatKernel_pos hau_pos (x - w)).le
        gcongr
      · push Not at hw; rw [Φ.supp w hw]; simp
    · exact Φ.integrable.const_mul _
    · refine Eventually.of_forall fun w u hu => ?_
      have hu_pos : 0 < u := by
        have : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        linarith [(abs_lt.mp this).1]
      have h1 : HasDerivAt (fun z : ℝ => a * z) a u := by simpa using (hasDerivAt_id' u).const_mul a
      have h2 := (hasDerivAt_heatKernel_s (mul_pos ha hu_pos) (x - w)).comp u h1
      have h3 : HasDerivAt (fun z => heatKernel (a * z) (x - w) * Φ.φ w)
          ((((x - w) ^ 2 / (4 * (a * u) ^ 2) - 1 / (2 * (a * u))) * heatKernel (a * u) (x - w) * a) * Φ.φ w) u :=
        h2.mul_const (Φ.φ w)
      convert h3 using 1; ring
  convert hres using 1
  unfold heatFlowDxx
  rw [← integral_const_mul]
  congr 1; funext w; ring

/-! ### Part 3: Heat-Flow Monotonicity `F'(t) ≥ 0` -/

/-- Auxiliary `u(t, x) = heatFlow(φ, a, t, x)^(1/p)`. -/
noncomputable def heatU (φ : ℝ → ℝ) (p a t x : ℝ) : ℝ :=
  (heatFlow φ a t x) ^ (1 / p)

/-- Logarithmic derivative `w(t, x) = u'(t, x) / u(t, x) = (1/p) * v'(t, x) / v(t, x)`. -/
noncomputable def heatW (φ : ℝ → ℝ) (p a t x : ℝ) : ℝ :=
  (1 / p) * (heatFlowDx φ a t x / heatFlow φ a t x)

/-- First `x`-derivative of `u(t, x)`. -/
noncomputable def heatUDx (φ : ℝ → ℝ) (p a t x : ℝ) : ℝ :=
  heatW φ p a t x * heatU φ p a t x

/-- Second `x`-derivative of `u(t, x)`. -/
noncomputable def heatUDxx (φ : ℝ → ℝ) (p a t x : ℝ) : ℝ :=
  ((1 / p) * (heatFlowDxx φ a t x / heatFlow φ a t x) - (p - 1) * (heatW φ p a t x) ^ 2) *
    heatU φ p a t x

/-- `t`-derivative of `u(t, x)`. -/
noncomputable def heatUDt (φ : ℝ → ℝ) (p a t x : ℝ) : ℝ :=
  (a / p) * (heatFlowDxx φ a t x / heatFlow φ a t x) * heatU φ p a t x

lemma heatU_pos (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    0 < heatU Φ.φ p a t x :=
  Real.rpow_pos_of_pos (heatFlow_pos Φ ha ht x) _

lemma heatU_le_gaussian (Φ : SmoothTestFn) {p a t : ℝ} (hp : 0 < p) (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    heatU Φ.φ p a t x ≤
      ((4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Φ.R ^ 2 / (4 * (a * t))) *
        (∫ w : ℝ, Φ.φ w)) ^ (1 / p) * Real.exp (-(x ^ 2) / (8 * p * (a * t))) := by
  unfold heatU
  have h1 := heatFlow_le_gaussian Φ ha ht x
  have h2 := Real.rpow_le_rpow (heatFlow_pos Φ ha ht x).le h1 (div_nonneg zero_le_one hp.le)
  refine h2.trans_eq ?_
  have hint0 := Φ.int_pos.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; field_simp [hp.ne', (mul_pos ha ht).ne']

lemma heatW_bound (Φ : SmoothTestFn) {p a t : ℝ} (hp : 0 < p) (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    |heatW Φ.φ p a t x| ≤ (|x| + Φ.R) / (2 * p * (a * t)) := by
  unfold heatW
  have hv := heatFlow_pos Φ ha ht x
  rw [abs_mul, abs_of_pos (div_pos one_pos hp), abs_div, abs_of_pos hv]
  have hdx := heatFlowDx_bound Φ ha ht x
  have hdiv : |heatFlowDx Φ.φ a t x| / heatFlow Φ.φ a t x ≤ (|x| + Φ.R) / (2 * (a * t)) :=
    (div_le_iff₀ hv).mpr hdx
  calc 1 / p * (|heatFlowDx Φ.φ a t x| / heatFlow Φ.φ a t x)
      ≤ 1 / p * ((|x| + Φ.R) / (2 * (a * t))) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (|x| + Φ.R) / (2 * p * (a * t)) := by ring

lemma hasDerivAt_heatU_x (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heatU Φ.φ p a t y) (heatUDx Φ.φ p a t x) x := by
  unfold heatU heatUDx heatW
  have hv := heatFlow_pos Φ ha ht x
  have h1 := (hasDerivAt_heatFlow_x Φ ha ht x).rpow_const (p := 1 / p) (Or.inl hv.ne')
  convert h1 using 1
  have hrpow : heatFlow Φ.φ a t x ^ (1 / p - 1) * heatFlow Φ.φ a t x =
      heatFlow Φ.φ a t x ^ (1 / p) := by
    rw [← Real.rpow_add_one hv.ne']; ring_nf
  calc 1 / p * (heatFlowDx Φ.φ a t x / heatFlow Φ.φ a t x) * heatFlow Φ.φ a t x ^ (1 / p)
      = 1 / p * (heatFlowDx Φ.φ a t x / heatFlow Φ.φ a t x) *
        (heatFlow Φ.φ a t x ^ (1 / p - 1) * heatFlow Φ.φ a t x) := by rw [hrpow]
    _ = heatFlowDx Φ.φ a t x * (1 / p) * heatFlow Φ.φ a t x ^ (1 / p - 1) := by
        field_simp [hv.ne']

lemma hasDerivAt_heatUDx_x (Φ : SmoothTestFn) {p a t : ℝ} (hp : 0 < p) (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heatUDx Φ.φ p a t y) (heatUDxx Φ.φ p a t x) x := by
  have hv := heatFlow_pos Φ ha ht x
  have hW : HasDerivAt (fun y => heatW Φ.φ p a t y)
      ((1 / p) * (heatFlowDxx Φ.φ a t x / heatFlow Φ.φ a t x) - p * (heatW Φ.φ p a t x) ^ 2) x := by
    unfold heatW
    have hd := ((hasDerivAt_heatFlowDx_x Φ ha ht x).div (hasDerivAt_heatFlow_x Φ ha ht x) hv.ne').const_mul (1 / p)
    convert hd using 1
    field_simp [hp.ne', hv.ne']
  have hprod := hW.mul (hasDerivAt_heatU_x Φ (p := p) ha ht x)
  unfold heatUDx heatUDxx
  convert hprod using 1
  unfold heatUDx; ring

lemma hasDerivAt_heatU_t (Φ : SmoothTestFn) {p a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatU Φ.φ p a s x) (heatUDt Φ.φ p a t x) t := by
  unfold heatU heatUDt
  have hv := heatFlow_pos Φ ha ht x
  have h1 := (hasDerivAt_heatFlow_t Φ ha ht x).rpow_const (p := 1 / p) (Or.inl hv.ne')
  convert h1 using 1
  have hrpow : heatFlow Φ.φ a t x ^ (1 / p - 1) * heatFlow Φ.φ a t x =
      heatFlow Φ.φ a t x ^ (1 / p) := by
    rw [← Real.rpow_add_one hv.ne']; ring_nf
  calc a / p * (heatFlowDxx Φ.φ a t x / heatFlow Φ.φ a t x) * heatFlow Φ.φ a t x ^ (1 / p)
      = a / p * (heatFlowDxx Φ.φ a t x / heatFlow Φ.φ a t x) *
        (heatFlow Φ.φ a t x ^ (1 / p - 1) * heatFlow Φ.φ a t x) := by rw [hrpow]
    _ = a * heatFlowDxx Φ.φ a t x * (1 / p) * heatFlow Φ.φ a t x ^ (1 / p - 1) := by
        field_simp [hv.ne']

/-- Fundamental PDE identity for `u(t, x)`:
`∂_t u = a ∂_{xx} u + a (p - 1) w² u`. -/
lemma heatUDt_eq (φ : ℝ → ℝ) (p a t x : ℝ) :
    heatUDt φ p a t x =
      a * heatUDxx φ p a t x + a * (p - 1) * (heatW φ p a t x) ^ 2 * heatU φ p a t x := by
  unfold heatUDt heatUDxx; ring

/-- Helper: any continuous function bounded by `C * (1 + |x|^2) * (1 + |y|^2) * exp(-b1 x^2 - b2 y^2)`
is integrable on `ℝ × ℝ` and on each slice. -/
lemma integrable_prod_poly_gaussian {b1 b2 : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (C : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      C * ((1 + |z.1| ^ 2) * Real.exp (-b1 * z.1 ^ 2)) *
        ((1 + |z.2| ^ 2) * Real.exp (-b2 * z.2 ^ 2))) (volume.prod volume) := by
  have h1 : Integrable (fun x : ℝ => (1 + |x| ^ 2) * Real.exp (-b1 * x ^ 2)) := by
    have ha := integrable_pow_mul_exp_neg_mul_sq hb1 0
    have hb := integrable_pow_mul_exp_neg_mul_sq hb1 2
    have heq : (fun x : ℝ => (1 + |x| ^ 2) * Real.exp (-b1 * x ^ 2)) =
        fun x => |x| ^ 0 * Real.exp (-b1 * x ^ 2) + |x| ^ 2 * Real.exp (-b1 * x ^ 2) := by
      funext x; ring
    rw [heq]; exact ha.add hb
  have h2 : Integrable (fun y : ℝ => (1 + |y| ^ 2) * Real.exp (-b2 * y ^ 2)) := by
    have ha := integrable_pow_mul_exp_neg_mul_sq hb2 0
    have hb := integrable_pow_mul_exp_neg_mul_sq hb2 2
    have heq : (fun y : ℝ => (1 + |y| ^ 2) * Real.exp (-b2 * y ^ 2)) =
        fun y => |y| ^ 0 * Real.exp (-b2 * y ^ 2) + |y| ^ 2 * Real.exp (-b2 * y ^ 2) := by
      funext y; ring
    rw [heq]; exact ha.add hb
  simpa [mul_assoc] using (h1.mul_prod h2).const_mul C

/-- The heat-flow trilinear functional `F(t) = ∫∫ u₁(t, x) u₂(t, y) u₃(t, x+y) dx dy`. -/
noncomputable def heatTrilinear (φ₁ φ₂ φ₃ : ℝ → ℝ) (p q r a₁ a₂ a₃ t : ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, heatU φ₁ p a₁ t x * heatU φ₂ q a₂ t y * heatU φ₃ r a₃ t (x + y)

set_option maxHeartbeats 800000 in
/-- Integration-by-parts identity for smooth rapidly decaying `u₁, u₂, u₃`:
all three second-derivative integrals equal `I = -∫∫ u₁' u₂ u₃' = -∫∫ u₁ u₂' u₃' = ∫∫ u₁' u₂' u₃`. -/
lemma heat_ibp_identities (Φ₁ Φ₂ Φ₃ : SmoothTestFn)
    {p q r a₁ a₂ a₃ t : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ht : 0 < t) :
    let u₁ := heatU Φ₁.φ p a₁ t
    let u₂ := heatU Φ₂.φ q a₂ t
    let u₃ := heatU Φ₃.φ r a₃ t
    let u₁' := heatUDx Φ₁.φ p a₁ t
    let u₂' := heatUDx Φ₂.φ q a₂ t
    let u₃' := heatUDx Φ₃.φ r a₃ t
    let u₁'' := heatUDxx Φ₁.φ p a₁ t
    let u₂'' := heatUDxx Φ₂.φ q a₂ t
    let u₃'' := heatUDxx Φ₃.φ r a₃ t
    (∫ z : ℝ × ℝ, u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume))) ∧
    (∫ z : ℝ × ℝ, u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume))) ∧
    (∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume))) ∧
    (∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume))) ∧
    (∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume) =
      ∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume)) := by
  intro u₁ u₂ u₃ u₁' u₂' u₃' u₁'' u₂'' u₃''
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  -- Global polynomial-Gaussian bounds on u_i, u_i', u_i''
  set b1 := 1 / (8 * p * (a₁ * t))
  set b2 := 1 / (8 * q * (a₂ * t))
  have hb1 : 0 < b1 := by positivity
  have hb2 : 0 < b2 := by positivity
  obtain ⟨K1, hK1p, hK1⟩ : ∃ K1 > 0, ∀ x, u₁ x ≤ K1 * Real.exp (-b1 * x ^ 2) := by
    have hint1 := Φ₁.int_pos
    refine ⟨((4 * Real.pi * (a₁ * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₁.R ^ 2 / (4 * (a₁ * t))) *
        (∫ w : ℝ, Φ₁.φ w)) ^ (1 / p),
      Real.rpow_pos_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) hint1) _,
      fun x => ?_⟩
    simpa [u₁, b1, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      heatU_le_gaussian Φ₁ hp0 ha₁ ht x
  obtain ⟨K2, hK2p, hK2⟩ : ∃ K2 > 0, ∀ y, u₂ y ≤ K2 * Real.exp (-b2 * y ^ 2) := by
    have hint2 := Φ₂.int_pos
    refine ⟨((4 * Real.pi * (a₂ * t)) ^ (-(1 : ℝ) / 2) * Real.exp (Φ₂.R ^ 2 / (4 * (a₂ * t))) *
        (∫ w : ℝ, Φ₂.φ w)) ^ (1 / q),
      Real.rpow_pos_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) hint2) _,
      fun y => ?_⟩
    simpa [u₂, b2, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      heatU_le_gaussian Φ₂ hq0 ha₂ ht y
  have hK3 : ∀ z, u₃ z ≤ Φ₃.M ^ (1 / r) := fun z =>
    Real.rpow_le_rpow (heatFlow_pos Φ₃ ha₃ ht z).le (heatFlow_le_M Φ₃ ha₃ ht z) (by positivity)
  have hU_pos1 : ∀ x, 0 < u₁ x := heatU_pos Φ₁ ha₁ ht
  have hU_pos2 : ∀ y, 0 < u₂ y := heatU_pos Φ₂ ha₂ ht
  have hU_pos3 : ∀ z, 0 < u₃ z := heatU_pos Φ₃ ha₃ ht
  -- Continuity of u_i, u_i', u_i''
  have hc_u1 : Continuous u₁ := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatU_x Φ₁ ha₁ ht x).continuousAt
  have hc_u2 : Continuous u₂ := continuous_iff_continuousAt.mpr fun y => (hasDerivAt_heatU_x Φ₂ ha₂ ht y).continuousAt
  have hc_u3 : Continuous u₃ := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_heatU_x Φ₃ ha₃ ht z).continuousAt
  have hc_u1' : Continuous u₁' := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatUDx_x Φ₁ hp0 ha₁ ht x).continuousAt
  have hc_u2' : Continuous u₂' := continuous_iff_continuousAt.mpr fun y => (hasDerivAt_heatUDx_x Φ₂ hq0 ha₂ ht y).continuousAt
  have hc_u3' : Continuous u₃' := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_heatUDx_x Φ₃ hr0 ha₃ ht z).continuousAt
  -- Bound helper for |u_i'(x)| and |u_i''(x)| in terms of (1 + |x|^2) * u_i(x)
  have hbd_dx : ∀ (Φ : SmoothTestFn) {s a : ℝ} (hs : 0 < s) (ha : 0 < a),
      ∃ C > 0, ∀ x, |heatUDx Φ.φ s a t x| ≤ C * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
    intro Φ s a hs ha
    have hR0 := Φ.hR.le
    refine ⟨(1 + Φ.R) / (2 * s * (a * t)), by positivity, fun x => ?_⟩
    unfold heatUDx
    rw [abs_mul, abs_of_pos (heatU_pos Φ ha ht x)]
    refine mul_le_mul_of_nonneg_right ((heatW_bound Φ hs ha ht x).trans ?_) (heatU_pos Φ ha ht x).le
    have hlin : |x| + Φ.R ≤ (1 + Φ.R) * (1 + |x| ^ 2) := by
      nlinarith [sq_nonneg (|x| - 1), Φ.hR, abs_nonneg x]
    calc (|x| + Φ.R) / (2 * s * (a * t))
        ≤ ((1 + Φ.R) * (1 + |x| ^ 2)) / (2 * s * (a * t)) :=
          div_le_div_of_nonneg_right hlin (by positivity)
      _ = (1 + Φ.R) / (2 * s * (a * t)) * (1 + |x| ^ 2) := by ring
  have hbd_dxx : ∀ (Φ : SmoothTestFn) {s a : ℝ} (hs : 1 < s) (ha : 0 < a),
      ∃ C > 0, ∀ x, |heatUDxx Φ.φ s a t x| ≤ C * (1 + |x| ^ 2) * heatU Φ.φ s a t x := by
    intro Φ s a hs ha
    have hs0 : 0 < s := by linarith
    have hat : 0 < a * t := mul_pos ha ht
    set A := (1 / s) * ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) +
      (s - 1) * (2 * max 1 (Φ.R ^ 2)) / (2 * s * (a * t)) ^ 2
    refine ⟨A, by positivity, fun x => ?_⟩
    unfold heatUDxx
    rw [abs_mul, abs_of_pos (heatU_pos Φ ha ht x)]
    refine mul_le_mul_of_nonneg_right ?_ (heatU_pos Φ ha ht x).le
    have hv := heatFlow_pos Φ ha ht x
    have hdxx := heatFlowDxx_bound Φ ha ht x
    have hw := heatW_bound Φ hs0 ha ht x
    have hsq : (|x| + Φ.R) ^ 2 ≤ 2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
      have h1 : (|x| + Φ.R) ^ 2 ≤ 2 * (|x| ^ 2 + Φ.R ^ 2) := by nlinarith [sq_nonneg (|x| - Φ.R)]
      have h2 : |x| ^ 2 + Φ.R ^ 2 ≤ max 1 (Φ.R ^ 2) * (1 + |x| ^ 2) := by
        nlinarith [le_max_left (1 : ℝ) (Φ.R ^ 2), le_max_right (1 : ℝ) (Φ.R ^ 2), sq_nonneg |x|]
      linarith
    have hterm1 : |(1 / s) * (heatFlowDxx Φ.φ a t x / heatFlow Φ.φ a t x)| ≤
        (1 / s) * ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2) := by
      rw [abs_mul, abs_of_pos (div_pos one_pos hs0), abs_div, abs_of_pos hv]
      have hdiv : |heatFlowDxx Φ.φ a t x| / heatFlow Φ.φ a t x ≤
          (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) := (div_le_iff₀ hv).mpr hdxx
      have hle1 : (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) ≤
          ((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2) := by
        have h1' : (|x| + Φ.R) ^ 2 / (4 * (a * t) ^ 2) ≤
            (2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) * (1 + |x| ^ 2) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hsq (by positivity)
        have h2' : 1 / (2 * (a * t)) ≤ 1 / (2 * (a * t)) * (1 + |x| ^ 2) := by
          nlinarith [div_pos one_pos (by positivity : 0 < 2 * (a * t)), sq_nonneg |x|]
        linarith
      calc 1 / s * (|heatFlowDxx Φ.φ a t x| / heatFlow Φ.φ a t x)
          ≤ 1 / s * (((2 * max 1 (Φ.R ^ 2)) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2)) :=
            mul_le_mul_of_nonneg_left (hdiv.trans hle1) (by positivity)
        _ = 1 / s * (2 * max 1 (Φ.R ^ 2) / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) * (1 + |x| ^ 2) := by ring
    have hterm2 : |(s - 1) * (heatW Φ.φ s a t x) ^ 2| ≤
        ((s - 1) * (2 * max 1 (Φ.R ^ 2)) / (2 * s * (a * t)) ^ 2) * (1 + |x| ^ 2) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < s - 1), abs_pow]
      have hwsq : |heatW Φ.φ s a t x| ^ 2 ≤ ((|x| + Φ.R) / (2 * s * (a * t))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [div_pow] at hwsq
      calc (s - 1) * |heatW Φ.φ s a t x| ^ 2
          ≤ (s - 1) * ((|x| + Φ.R) ^ 2 / (2 * s * (a * t)) ^ 2) :=
            mul_le_mul_of_nonneg_left hwsq (by linarith)
        _ ≤ (s - 1) * ((2 * max 1 (Φ.R ^ 2) * (1 + |x| ^ 2)) / (2 * s * (a * t)) ^ 2) := by gcongr
        _ = (s - 1) * (2 * max 1 (Φ.R ^ 2)) / (2 * s * (a * t)) ^ 2 * (1 + |x| ^ 2) := by ring
    calc |(1 / s) * (heatFlowDxx Φ.φ a t x / heatFlow Φ.φ a t x) - (s - 1) * heatW Φ.φ s a t x ^ 2|
        ≤ |(1 / s) * (heatFlowDxx Φ.φ a t x / heatFlow Φ.φ a t x)| + |(s - 1) * heatW Φ.φ s a t x ^ 2| :=
          abs_sub _ _
      _ ≤ A * (1 + |x| ^ 2) := by dsimp only [A]; linarith
  obtain ⟨C1', hC1'p, hC1'⟩ := hbd_dx Φ₁ hp0 ha₁
  obtain ⟨C2', hC2'p, hC2'⟩ := hbd_dx Φ₂ hq0 ha₂
  obtain ⟨C3', hC3'p, hC3'⟩ := hbd_dx Φ₃ hr0 ha₃
  obtain ⟨C1'', hC1''p, hC1''⟩ := hbd_dxx Φ₁ hp ha₁
  obtain ⟨C2'', hC2''p, hC2''⟩ := hbd_dxx Φ₂ hq ha₂
  obtain ⟨C3'', hC3''p, hC3''⟩ := hbd_dxx Φ₃ hr ha₃
  -- Helper: any product `f1(x) * f2(y) * f3(x+y)` where `|fi| ≤ Di * (1 + |·|^2) * ui` is integrable on ℝ × ℝ
  -- Notice `1 + |x+y|^2 ≤ 2*(1 + |x|^2)*(1 + |y|^2)` and `(1+|x|^2)^2 ≤ 2*(1+|x|^4)`!
  have hint_prod : ∀ (F1 F2 F3 : ℝ → ℝ),
      AEStronglyMeasurable F1 volume → AEStronglyMeasurable F2 volume → AEStronglyMeasurable F3 volume →
      (∃ D1 ≥ 0, ∀ x, |F1 x| ≤ D1 * (1 + |x| ^ 2) * u₁ x) →
      (∃ D2 ≥ 0, ∀ y, |F2 y| ≤ D2 * (1 + |y| ^ 2) * u₂ y) →
      (∃ D3 ≥ 0, ∀ z, |F3 z| ≤ D3 * (1 + |z| ^ 2) * u₃ z) →
      Integrable (fun z : ℝ × ℝ => F1 z.1 * F2 z.2 * F3 (z.1 + z.2)) (volume.prod volume) := by
    intro F1 F2 F3 hF1m hF2m hF3m ⟨D1, hD1, hF1⟩ ⟨D2, hD2, hF2⟩ ⟨D3, hD3, hF3⟩
    have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => F1 z.1 * F2 z.2 * F3 (z.1 + z.2)) (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun z : ℝ × ℝ => F1 z.1) (volume.prod volume) :=
        hF1m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun z : ℝ × ℝ => F2 z.2) (volume.prod volume) :=
        hF2m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm3 : AEStronglyMeasurable (fun z : ℝ × ℝ => F3 (z.1 + z.2)) (volume.prod volume) :=
        hF3m.comp_quasiMeasurePreserving quasiMeasurePreserving_add_prod
      exact (hm1.mul hm2).mul hm3
    set Ctot := 2 * D1 * D2 * D3 * K1 * K2 * (Φ₃.M ^ (1 / r))
    have hdom1 : Integrable (fun x : ℝ => (1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) := by
      have h0 := integrable_pow_mul_exp_neg_mul_sq hb1 0
      have h2 := integrable_pow_mul_exp_neg_mul_sq hb1 2
      have h4 := integrable_pow_mul_exp_neg_mul_sq hb1 4
      have heq : (fun x : ℝ => (1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) =
          fun x => (|x| ^ 0 * Real.exp (-b1 * x ^ 2)) +
            2 * (|x| ^ 2 * Real.exp (-b1 * x ^ 2)) + (|x| ^ 4 * Real.exp (-b1 * x ^ 2)) := by
        funext x; ring
      rw [heq]; exact (h0.add (h2.const_mul 2)).add h4
    have hdom2 : Integrable (fun y : ℝ => (1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) := by
      have h0 := integrable_pow_mul_exp_neg_mul_sq hb2 0
      have h2 := integrable_pow_mul_exp_neg_mul_sq hb2 2
      have h4 := integrable_pow_mul_exp_neg_mul_sq hb2 4
      have heq : (fun y : ℝ => (1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) =
          fun y => (|y| ^ 0 * Real.exp (-b2 * y ^ 2)) +
            2 * (|y| ^ 2 * Real.exp (-b2 * y ^ 2)) + (|y| ^ 4 * Real.exp (-b2 * y ^ 2)) := by
        funext y; ring
      rw [heq]; exact (h0.add (h2.const_mul 2)).add h4
    refine ((hdom1.mul_prod hdom2).const_mul Ctot).mono' hm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hadd : 1 + |z.1 + z.2| ^ 2 ≤ 2 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2) := by
      have h1 : |z.1 + z.2| ^ 2 ≤ 2 * (|z.1| ^ 2 + |z.2| ^ 2) := by
        have htri := abs_add_le z.1 z.2
        have hsq := sq_le_sq' (by linarith [abs_nonneg (z.1 + z.2), abs_nonneg z.1, abs_nonneg z.2]) htri
        nlinarith [sq_nonneg (|z.1| - |z.2|)]
      nlinarith [sq_nonneg |z.1|, sq_nonneg |z.2|]
    have h1 := hF1 z.1
    have h2 := hF2 z.2
    have h3 := hF3 (z.1 + z.2)
    have hu1 := hK1 z.1
    have hu2 := hK2 z.2
    have hu3 := hK3 (z.1 + z.2)
    calc |F1 z.1| * |F2 z.2| * |F3 (z.1 + z.2)|
        ≤ (D1 * (1 + |z.1| ^ 2) * (K1 * Real.exp (-b1 * z.1 ^ 2))) *
          (D2 * (1 + |z.2| ^ 2) * (K2 * Real.exp (-b2 * z.2 ^ 2))) *
          (D3 * (2 * (1 + |z.1| ^ 2) * (1 + |z.2| ^ 2)) * (Φ₃.M ^ (1 / r))) := by
          have h10 := (hU_pos1 z.1).le
          have h20 := (hU_pos2 z.2).le
          have h30 := (hU_pos3 (z.1 + z.2)).le
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
          · exact h3.trans (by gcongr)
      _ = Ctot * ((1 + |z.1| ^ 2) ^ 2 * Real.exp (-b1 * z.1 ^ 2) *
            ((1 + |z.2| ^ 2) ^ 2 * Real.exp (-b2 * z.2 ^ 2))) := by dsimp only [Ctot]; ring
  -- Helper for 1D slice integrability in x (for fixed y) or in y (for fixed x)
  have htriv1 : ∃ D1 ≥ 0, ∀ x, |u₁ x| ≤ D1 * (1 + |x| ^ 2) * u₁ x :=
    ⟨1, zero_le_one, fun x => by rw [abs_of_pos (hU_pos1 x)]; nlinarith [hU_pos1 x, sq_nonneg |x|]⟩
  have htriv2 : ∃ D2 ≥ 0, ∀ y, |u₂ y| ≤ D2 * (1 + |y| ^ 2) * u₂ y :=
    ⟨1, zero_le_one, fun y => by rw [abs_of_pos (hU_pos2 y)]; nlinarith [hU_pos2 y, sq_nonneg |y|]⟩
  have htriv3 : ∃ D3 ≥ 0, ∀ z, |u₃ z| ≤ D3 * (1 + |z| ^ 2) * u₃ z :=
    ⟨1, zero_le_one, fun z => by rw [abs_of_pos (hU_pos3 z)]; nlinarith [hU_pos3 z, sq_nonneg |z|]⟩
  have hcont_dxx : ∀ (Φ : SmoothTestFn) {a : ℝ} (ha : 0 < a),
      Continuous (fun x => heatFlowDxx Φ.φ a t x) := by
    intro Φ a ha
    have hat : 0 < a * t := mul_pos ha ht
    refine continuous_iff_continuousAt.mpr fun x => ?_
    set bound : ℝ → ℝ := fun w =>
      (((|x| + 1 + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t))) *
        (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2)) * Φ.φ w
    refine continuousAt_of_dominated
      (bound := bound)
      (Eventually.of_forall fun y => by
        have hc : Continuous (fun w : ℝ =>
            ((y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
              heatKernel (a * t) (y - w) * Φ.φ w) := by
          have hΦ := Φ.cont; unfold heatKernel; fun_prop
        exact hc.aestronglyMeasurable)
      ?_ (Φ.integrable.const_mul _)
      (Eventually.of_forall fun w => by
        have hc : Continuous (fun y : ℝ =>
            ((y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))) *
              heatKernel (a * t) (y - w) * Φ.φ w) := by
          unfold heatKernel; fun_prop
        exact hc.continuousAt)
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs]
    by_cases hw : |w| ≤ Φ.R
    · rw [abs_mul, abs_mul, abs_of_pos (heatKernel_pos hat _), abs_of_nonneg (Φ.nonneg w)]
      have hyx : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hyw : |y - w| ≤ |x| + 1 + Φ.R := by
        have h1 : |y - w| ≤ |y - x| + |x - w| := by simpa using abs_sub_le y x w
        have h2 : |x - w| ≤ |x| + Φ.R := by linarith [abs_sub x w]
        linarith
      have hsq : (y - w) ^ 2 ≤ (|x| + 1 + Φ.R) ^ 2 := by
        rw [← sq_abs (y - w)]
        exact sq_le_sq' (by linarith [abs_nonneg (y - w), abs_nonneg x, Φ.hR]) hyw
      have h1 : |(y - w) ^ 2 / (4 * (a * t) ^ 2) - 1 / (2 * (a * t))| ≤
          (|x| + 1 + Φ.R) ^ 2 / (4 * (a * t) ^ 2) + 1 / (2 * (a * t)) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        gcongr
      have hG : heatKernel (a * t) (y - w) ≤ (4 * Real.pi * (a * t)) ^ (-(1 : ℝ) / 2) := by
        unfold heatKernel
        have : Real.exp (-((y - w) ^ 2) / (4 * (a * t))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * (a * t)) (-(1 : ℝ) / 2)]
      have hG0 : 0 ≤ heatKernel (a * t) (y - w) := (heatKernel_pos hat _).le
      have hφ0 := Φ.nonneg w
      dsimp only [bound]; gcongr
    · push Not at hw; rw [Φ.supp w hw]; simp [bound, Φ.supp w hw]
  have hc_u1'' : Continuous u₁'' := by
    unfold u₁'' heatUDxx heatW
    have hc_v : Continuous (heatFlow Φ₁.φ a₁ t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ₁ ha₁ ht x).continuousAt
    have hc_vx : Continuous (heatFlowDx Φ₁.φ a₁ t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlowDx_x Φ₁ ha₁ ht x).continuousAt
    have hc_vxx := hcont_dxx Φ₁ ha₁
    have hne : ∀ x, heatFlow Φ₁.φ a₁ t x ≠ 0 := fun x => (heatFlow_pos Φ₁ ha₁ ht x).ne'
    exact ((continuous_const.mul (hc_vxx.div hc_v hne)).sub
      (continuous_const.mul ((continuous_const.mul (hc_vx.div hc_v hne)).pow 2))).mul hc_u1
  have hc_u2'' : Continuous u₂'' := by
    unfold u₂'' heatUDxx heatW
    have hc_v : Continuous (heatFlow Φ₂.φ a₂ t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ₂ ha₂ ht x).continuousAt
    have hc_vx : Continuous (heatFlowDx Φ₂.φ a₂ t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlowDx_x Φ₂ ha₂ ht x).continuousAt
    have hc_vxx := hcont_dxx Φ₂ ha₂
    have hne : ∀ x, heatFlow Φ₂.φ a₂ t x ≠ 0 := fun x => (heatFlow_pos Φ₂ ha₂ ht x).ne'
    exact ((continuous_const.mul (hc_vxx.div hc_v hne)).sub
      (continuous_const.mul ((continuous_const.mul (hc_vx.div hc_v hne)).pow 2))).mul hc_u2
  have hc_u3'' : Continuous u₃'' := by
    unfold u₃'' heatUDxx heatW
    have hc_v : Continuous (heatFlow Φ₃.φ a₃ t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlow_x Φ₃ ha₃ ht x).continuousAt
    have hc_vx : Continuous (heatFlowDx Φ₃.φ a₃ t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heatFlowDx_x Φ₃ ha₃ ht x).continuousAt
    have hc_vxx := hcont_dxx Φ₃ ha₃
    have hne : ∀ x, heatFlow Φ₃.φ a₃ t x ≠ 0 := fun x => (heatFlow_pos Φ₃ ha₃ ht x).ne'
    exact ((continuous_const.mul (hc_vxx.div hc_v hne)).sub
      (continuous_const.mul ((continuous_const.mul (hc_vx.div hc_v hne)).pow 2))).mul hc_u3
  -- Helper for 1D slice integrability in x (fixed y) and in y (fixed x)
  have hint_x : ∀ (F1 F3 : ℝ → ℝ) (y : ℝ),
      Continuous F1 → Continuous F3 →
      (∃ D1 ≥ 0, ∀ x, |F1 x| ≤ D1 * (1 + |x| ^ 2) * u₁ x) →
      (∃ D3 ≥ 0, ∀ z, |F3 z| ≤ D3 * (1 + |z| ^ 2) * u₃ z) →
      Integrable (fun x : ℝ => F1 x * F3 (x + y)) := by
    intro F1 F3 y hF1c hF3c ⟨D1, hD1, hF1⟩ ⟨D3, hD3, hF3⟩
    have hdom : Integrable (fun x : ℝ => (1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) := by
      have h0 := integrable_pow_mul_exp_neg_mul_sq hb1 0
      have h2 := integrable_pow_mul_exp_neg_mul_sq hb1 2
      have h4 := integrable_pow_mul_exp_neg_mul_sq hb1 4
      have heq : (fun x : ℝ => (1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) =
          fun x => (|x| ^ 0 * Real.exp (-b1 * x ^ 2)) +
            2 * (|x| ^ 2 * Real.exp (-b1 * x ^ 2)) + (|x| ^ 4 * Real.exp (-b1 * x ^ 2)) := by
        funext x; ring
      rw [heq]; exact (h0.add (h2.const_mul 2)).add h4
    set Cy := 2 * D1 * D3 * K1 * (1 + |y| ^ 2) * (Φ₃.M ^ (1 / r))
    refine (hdom.const_mul Cy).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hadd : 1 + |x + y| ^ 2 ≤ 2 * (1 + |x| ^ 2) * (1 + |y| ^ 2) := by
      have h1 : |x + y| ^ 2 ≤ 2 * (|x| ^ 2 + |y| ^ 2) := by
        have htri := abs_add_le x y
        have hsq := sq_le_sq' (by linarith [abs_nonneg (x + y), abs_nonneg x, abs_nonneg y]) htri
        nlinarith [sq_nonneg (|x| - |y|)]
      nlinarith [sq_nonneg |x|, sq_nonneg |y|]
    calc |F1 x| * |F3 (x + y)|
        ≤ (D1 * (1 + |x| ^ 2) * (K1 * Real.exp (-b1 * x ^ 2))) *
          (D3 * (2 * (1 + |x| ^ 2) * (1 + |y| ^ 2)) * (Φ₃.M ^ (1 / r))) := by
          have h30 := (hU_pos3 (x + y)).le
          gcongr
          · exact (hF1 x).trans (by gcongr; exact hK1 x)
          · exact (hF3 (x + y)).trans (by gcongr; exact hK3 (x + y))
      _ = Cy * ((1 + |x| ^ 2) ^ 2 * Real.exp (-b1 * x ^ 2)) := by dsimp only [Cy]; ring
  have hint_y : ∀ (F2 F3 : ℝ → ℝ) (x : ℝ),
      Continuous F2 → Continuous F3 →
      (∃ D2 ≥ 0, ∀ y, |F2 y| ≤ D2 * (1 + |y| ^ 2) * u₂ y) →
      (∃ D3 ≥ 0, ∀ z, |F3 z| ≤ D3 * (1 + |z| ^ 2) * u₃ z) →
      Integrable (fun y : ℝ => F2 y * F3 (x + y)) := by
    intro F2 F3 x hF2c hF3c ⟨D2, hD2, hF2⟩ ⟨D3, hD3, hF3⟩
    have hdom : Integrable (fun y : ℝ => (1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) := by
      have h0 := integrable_pow_mul_exp_neg_mul_sq hb2 0
      have h2 := integrable_pow_mul_exp_neg_mul_sq hb2 2
      have h4 := integrable_pow_mul_exp_neg_mul_sq hb2 4
      have heq : (fun y : ℝ => (1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) =
          fun y => (|y| ^ 0 * Real.exp (-b2 * y ^ 2)) +
            2 * (|y| ^ 2 * Real.exp (-b2 * y ^ 2)) + (|y| ^ 4 * Real.exp (-b2 * y ^ 2)) := by
        funext y; ring
      rw [heq]; exact (h0.add (h2.const_mul 2)).add h4
    set Cx := 2 * D2 * D3 * K2 * (1 + |x| ^ 2) * (Φ₃.M ^ (1 / r))
    refine (hdom.const_mul Cx).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hadd : 1 + |x + y| ^ 2 ≤ 2 * (1 + |x| ^ 2) * (1 + |y| ^ 2) := by
      have h1 : |x + y| ^ 2 ≤ 2 * (|x| ^ 2 + |y| ^ 2) := by
        have htri := abs_add_le x y
        have hsq := sq_le_sq' (by linarith [abs_nonneg (x + y), abs_nonneg x, abs_nonneg y]) htri
        nlinarith [sq_nonneg (|x| - |y|)]
      nlinarith [sq_nonneg |x|, sq_nonneg |y|]
    calc |F2 y| * |F3 (x + y)|
        ≤ (D2 * (1 + |y| ^ 2) * (K2 * Real.exp (-b2 * y ^ 2))) *
          (D3 * (2 * (1 + |x| ^ 2) * (1 + |y| ^ 2)) * (Φ₃.M ^ (1 / r))) := by
          have h30 := (hU_pos3 (x + y)).le
          gcongr
          · exact (hF2 y).trans (by gcongr; exact hK2 y)
          · exact (hF3 (x + y)).trans (by gcongr; exact hK3 (x + y))
      _ = Cx * ((1 + |y| ^ 2) ^ 2 * Real.exp (-b2 * y ^ 2)) := by dsimp only [Cx]; ring
  -- Five integration-by-parts identities!
  have h1 : ∫ z : ℝ × ℝ, u₁'' z.1 * u₂ z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := by
    rw [integral_prod_symm _ (hint_prod u₁'' u₂ u₃ hc_u1''.aestronglyMeasurable hc_u2.aestronglyMeasurable
          hc_u3.aestronglyMeasurable ⟨C1'', hC1''p.le, hC1''⟩ htriv2 htriv3),
      integral_prod_symm _ (hint_prod u₁' u₂ u₃' hc_u1'.aestronglyMeasurable hc_u2.aestronglyMeasurable
          hc_u3'.aestronglyMeasurable ⟨C1', hC1'p.le, hC1'⟩ htriv2 ⟨C3', hC3'p.le, hC3'⟩),
      ← integral_neg]
    congr 1; funext y
    have hpull1 : (fun x => u₁'' x * u₂ y * u₃ (x + y)) = fun x => u₂ y * (u₃ (x + y) * u₁'' x) := by
      funext x; ring
    have hpull2 : (fun x => u₁' x * u₂ y * u₃' (x + y)) = fun x => u₂ y * (u₃' (x + y) * u₁' x) := by
      funext x; ring
    rw [hpull1, hpull2, integral_const_mul, integral_const_mul, ← mul_neg]
    congr 1
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => u₃ (x + y)) (u' := fun x => u₃' (x + y))
      (v := u₁') (v' := u₁'')
      (fun x _ => by
        simpa [Function.comp_def, mul_one] using (hasDerivAt_heatU_x Φ₃ ha₃ ht (x + y)).comp x ((hasDerivAt_id' x).add_const y))
      (fun x _ => hasDerivAt_heatUDx_x Φ₁ hp0 ha₁ ht x)
      (by change Integrable (fun x => u₃ (x + y) * u₁'' x); simpa [mul_comm] using hint_x u₁'' u₃ y hc_u1'' hc_u3 ⟨C1'', hC1''p.le, hC1''⟩ htriv3)
      (by change Integrable (fun x => u₃' (x + y) * u₁' x); simpa [mul_comm] using hint_x u₁' u₃' y hc_u1' hc_u3' ⟨C1', hC1'p.le, hC1'⟩ ⟨C3', hC3'p.le, hC3'⟩)
      (by change Integrable (fun x => u₃ (x + y) * u₁' x); simpa [mul_comm] using hint_x u₁' u₃ y hc_u1' hc_u3 ⟨C1', hC1'p.le, hC1'⟩ htriv3)
    exact hibp
  have h2 : ∫ z : ℝ × ℝ, u₁ z.1 * u₂'' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := by
    rw [integral_prod _ (hint_prod u₁ u₂'' u₃ hc_u1.aestronglyMeasurable hc_u2''.aestronglyMeasurable
          hc_u3.aestronglyMeasurable htriv1 ⟨C2'', hC2''p.le, hC2''⟩ htriv3),
      integral_prod _ (hint_prod u₁ u₂' u₃' hc_u1.aestronglyMeasurable hc_u2'.aestronglyMeasurable
          hc_u3'.aestronglyMeasurable htriv1 ⟨C2', hC2'p.le, hC2'⟩ ⟨C3', hC3'p.le, hC3'⟩),
      ← integral_neg]
    congr 1; funext x
    have hpull1 : (fun y => u₁ x * u₂'' y * u₃ (x + y)) = fun y => u₁ x * (u₃ (x + y) * u₂'' y) := by
      funext y; ring
    have hpull2 : (fun y => u₁ x * u₂' y * u₃' (x + y)) = fun y => u₁ x * (u₃' (x + y) * u₂' y) := by
      funext y; ring
    rw [hpull1, hpull2, integral_const_mul, integral_const_mul, ← mul_neg]
    congr 1
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun y => u₃ (x + y)) (u' := fun y => u₃' (x + y))
      (v := u₂') (v' := u₂'')
      (fun y _ => by
        simpa [Function.comp_def, mul_one] using (hasDerivAt_heatU_x Φ₃ ha₃ ht (x + y)).comp y ((hasDerivAt_id' y).const_add x))
      (fun y _ => hasDerivAt_heatUDx_x Φ₂ hq0 ha₂ ht y)
      (by change Integrable (fun y => u₃ (x + y) * u₂'' y); simpa [mul_comm] using hint_y u₂'' u₃ x hc_u2'' hc_u3 ⟨C2'', hC2''p.le, hC2''⟩ htriv3)
      (by change Integrable (fun y => u₃' (x + y) * u₂' y); simpa [mul_comm] using hint_y u₂' u₃' x hc_u2' hc_u3' ⟨C2', hC2'p.le, hC2'⟩ ⟨C3', hC3'p.le, hC3'⟩)
      (by change Integrable (fun y => u₃ (x + y) * u₂' y); simpa [mul_comm] using hint_y u₂' u₃ x hc_u2' hc_u3 ⟨C2', hC2'p.le, hC2'⟩ htriv3)
  have h3 : ∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁' z.1 * u₂ z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := by
    rw [integral_prod_symm _ (hint_prod u₁ u₂ u₃'' hc_u1.aestronglyMeasurable hc_u2.aestronglyMeasurable
          hc_u3''.aestronglyMeasurable htriv1 htriv2 ⟨C3'', hC3''p.le, hC3''⟩),
      integral_prod_symm _ (hint_prod u₁' u₂ u₃' hc_u1'.aestronglyMeasurable hc_u2.aestronglyMeasurable
          hc_u3'.aestronglyMeasurable ⟨C1', hC1'p.le, hC1'⟩ htriv2 ⟨C3', hC3'p.le, hC3'⟩),
      ← integral_neg]
    congr 1; funext y
    have hpull1 : (fun x => u₁ x * u₂ y * u₃'' (x + y)) = fun x => u₂ y * (u₁ x * u₃'' (x + y)) := by
      funext x; ring
    have hpull2 : (fun x => u₁' x * u₂ y * u₃' (x + y)) = fun x => u₂ y * (u₁' x * u₃' (x + y)) := by
      funext x; ring
    rw [hpull1, hpull2, integral_const_mul, integral_const_mul, ← mul_neg]
    congr 1
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := u₁) (u' := u₁')
      (v := fun x => u₃' (x + y)) (v' := fun x => u₃'' (x + y))
      (fun x _ => hasDerivAt_heatU_x Φ₁ ha₁ ht x)
      (fun x _ => by
        simpa [Function.comp_def, mul_one] using (hasDerivAt_heatUDx_x Φ₃ hr0 ha₃ ht (x + y)).comp x ((hasDerivAt_id' x).add_const y))
      (by change Integrable (fun x => u₁ x * u₃'' (x + y)); exact hint_x u₁ u₃'' y hc_u1 hc_u3'' htriv1 ⟨C3'', hC3''p.le, hC3''⟩)
      (by change Integrable (fun x => u₁' x * u₃' (x + y)); exact hint_x u₁' u₃' y hc_u1' hc_u3' ⟨C1', hC1'p.le, hC1'⟩ ⟨C3', hC3'p.le, hC3'⟩)
      (by change Integrable (fun x => u₁ x * u₃' (x + y)); exact hint_x u₁ u₃' y hc_u1 hc_u3' htriv1 ⟨C3', hC3'p.le, hC3'⟩)
  have h4 : ∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, u₁ z.1 * u₂' z.2 * u₃' (z.1 + z.2) ∂(volume.prod volume)) := by
    rw [integral_prod _ (hint_prod u₁ u₂ u₃'' hc_u1.aestronglyMeasurable hc_u2.aestronglyMeasurable
          hc_u3''.aestronglyMeasurable htriv1 htriv2 ⟨C3'', hC3''p.le, hC3''⟩),
      integral_prod _ (hint_prod u₁ u₂' u₃' hc_u1.aestronglyMeasurable hc_u2'.aestronglyMeasurable
          hc_u3'.aestronglyMeasurable htriv1 ⟨C2', hC2'p.le, hC2'⟩ ⟨C3', hC3'p.le, hC3'⟩),
      ← integral_neg]
    congr 1; funext x
    have hpull1 : (fun y => u₁ x * u₂ y * u₃'' (x + y)) = fun y => u₁ x * (u₂ y * u₃'' (x + y)) := by
      funext y; ring
    have hpull2 : (fun y => u₁ x * u₂' y * u₃' (x + y)) = fun y => u₁ x * (u₂' y * u₃' (x + y)) := by
      funext y; ring
    rw [hpull1, hpull2, integral_const_mul, integral_const_mul, ← mul_neg]
    congr 1
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := u₂) (u' := u₂')
      (v := fun y => u₃' (x + y)) (v' := fun y => u₃'' (x + y))
      (fun y _ => hasDerivAt_heatU_x Φ₂ ha₂ ht y)
      (fun y _ => by
        simpa [Function.comp_def, mul_one] using (hasDerivAt_heatUDx_x Φ₃ hr0 ha₃ ht (x + y)).comp y ((hasDerivAt_id' y).const_add x))
      (by change Integrable (fun y => u₂ y * u₃'' (x + y)); exact hint_y u₂ u₃'' x hc_u2 hc_u3'' htriv2 ⟨C3'', hC3''p.le, hC3''⟩)
      (by change Integrable (fun y => u₂' y * u₃' (x + y)); exact hint_y u₂' u₃' x hc_u2' hc_u3' ⟨C2', hC2'p.le, hC2'⟩ ⟨C3', hC3'p.le, hC3'⟩)
      (by change Integrable (fun y => u₂ y * u₃' (x + y)); exact hint_y u₂ u₃' x hc_u2 hc_u3' htriv2 ⟨C3', hC3'p.le, hC3'⟩)
  have h5 : ∫ z : ℝ × ℝ, u₁ z.1 * u₂ z.2 * u₃'' (z.1 + z.2) ∂(volume.prod volume) =
      ∫ z : ℝ × ℝ, u₁' z.1 * u₂' z.2 * u₃ (z.1 + z.2) ∂(volume.prod volume) := by
    rw [h3]
    rw [integral_prod _ (hint_prod u₁' u₂ u₃' hc_u1'.aestronglyMeasurable hc_u2.aestronglyMeasurable
          hc_u3'.aestronglyMeasurable ⟨C1', hC1'p.le, hC1'⟩ htriv2 ⟨C3', hC3'p.le, hC3'⟩),
      integral_prod _ (hint_prod u₁' u₂' u₃ hc_u1'.aestronglyMeasurable hc_u2'.aestronglyMeasurable
          hc_u3.aestronglyMeasurable ⟨C1', hC1'p.le, hC1'⟩ ⟨C2', hC2'p.le, hC2'⟩ htriv3),
      ← integral_neg]
    congr 1; funext x
    have hpull1 : (fun y => u₁' x * u₂ y * u₃' (x + y)) = fun y => u₁' x * (u₂ y * u₃' (x + y)) := by
      funext y; ring
    have hpull2 : (fun y => u₁' x * u₂' y * u₃ (x + y)) = fun y => u₁' x * (u₂' y * u₃ (x + y)) := by
      funext y; ring
    rw [hpull1, hpull2, integral_const_mul, integral_const_mul, ← mul_neg]
    congr 1
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := u₂) (u' := u₂')
      (v := fun y => u₃ (x + y)) (v' := fun y => u₃' (x + y))
      (fun y _ => hasDerivAt_heatU_x Φ₂ ha₂ ht y)
      (fun y _ => by
        simpa [Function.comp_def, mul_one] using (hasDerivAt_heatU_x Φ₃ ha₃ ht (x + y)).comp y ((hasDerivAt_id' y).const_add x))
      (by change Integrable (fun y => u₂ y * u₃' (x + y)); exact hint_y u₂ u₃' x hc_u2 hc_u3' htriv2 ⟨C3', hC3'p.le, hC3'⟩)
      (by change Integrable (fun y => u₂' y * u₃ (x + y)); exact hint_y u₂' u₃ x hc_u2' hc_u3 ⟨C2', hC2'p.le, hC2'⟩ htriv3)
      (by change Integrable (fun y => u₂ y * u₃ (x + y)); exact hint_y u₂ u₃ x hc_u2 hc_u3 htriv2 htriv3)
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
