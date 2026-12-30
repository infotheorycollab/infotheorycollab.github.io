import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Tilt

/-! # The tilted information density of one channel use -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

section Generic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma var_perturb {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : |Var[fun ω => f ω - g ω; μ] - Var[f; μ]| ≤ e * Var[f; μ] +
      2 / e * ∫ ω, g ω ^ 2 ∂μ := by
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have ha : MemLp (fun ω => f ω - ∫ ω, f ω ∂μ) 2 μ := hf.sub (memLp_const _)
  have hb : MemLp (fun ω => g ω - ∫ ω, g ω ∂μ) 2 μ := hg.sub (memLp_const _)
  have hab : MemLp (fun ω => (f ω - ∫ ω, f ω ∂μ) - (g ω - ∫ ω, g ω ∂μ)) 2 μ := ha.sub hb
  have e1 : Var[fun ω => f ω - g ω; μ] =
      ∫ ω, ((f ω - ∫ ω, f ω ∂μ) - (g ω - ∫ ω, g ω ∂μ)) ^ 2 ∂μ := by
    have hm : AEMeasurable (fun ω => f ω - g ω) μ := hfi.aemeasurable.sub hgi.aemeasurable
    rw [variance_eq_integral hm, integral_sub hfi hgi]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only; ring
  have e2 := variance_eq_integral hfi.aemeasurable
  have e3 := variance_eq_integral hgi.aemeasurable
  have e4 : Var[g; μ] ≤ ∫ ω, g ω ^ 2 ∂μ := by
    have := variance_le_expectation_sq (μ := μ) (X := g) hg.aestronglyMeasurable
    simpa using this
  have hvg : 0 ≤ Var[g; μ] := variance_nonneg _ _
  rw [e1]
  conv_lhs => rw [e2]
  rw [← integral_sub hab.integrable_sq ha.integrable_sq, ← Real.norm_eq_abs]
  have hbd := norm_integral_le_of_norm_le
    (f := fun ω => ((f ω - ∫ ω, f ω ∂μ) - (g ω - ∫ ω, g ω ∂μ)) ^ 2 - (f ω - ∫ ω, f ω ∂μ) ^ 2)
    ((ha.integrable_sq.const_mul e).add (hb.integrable_sq.const_mul (1 + 1 / e)))
    (.of_forall fun ω => by
      set a := f ω - ∫ ω, f ω ∂μ
      set b := g ω - ∫ ω, g ω ∂μ
      have h1 : 2 * |a * b| ≤ e * a ^ 2 + 1 / e * b ^ 2 := by
        have h2 : e * a ^ 2 + 1 / e * b ^ 2 - 2 * |a * b| = (e * |a| - |b|) ^ 2 / e := by
          rw [abs_mul]; field_simp; rw [← sq_abs a, ← sq_abs b]; ring
        have : 0 ≤ (e * |a| - |b|) ^ 2 / e := by positivity
        linarith
      have h3 := abs_le.1 (le_refl |a * b|)
      rw [Real.norm_eq_abs]
      show |(a - b) ^ 2 - a ^ 2| ≤ e * a ^ 2 + (1 + 1 / e) * b ^ 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg b])
  refine hbd.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ha.integrable_sq.const_mul e) (hb.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, ← e2, ← e3]
  have h5 : 1 + 1 / e ≤ 2 / e := by
    have : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h6 : 2 / e = 1 / e + 1 / e := by ring
    linarith
  have h6 : (1 + 1 / e) * Var[g; μ] ≤ 2 / e * ∫ ω, g ω ^ 2 ∂μ :=
    mul_le_mul h5 e4 hvg (by positivity)
  linarith

lemma add_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- A third central moment is at most eight times the third absolute moment. -/
lemma third_central_le {f : Ω → ℝ} (hf : Integrable f μ) (hf3 : Integrable (fun ω => |f ω| ^ 3) μ) :
    ∫ ω, |f ω - ∫ ω, f ω ∂μ| ^ 3 ∂μ ≤ 8 * ∫ ω, |f ω| ^ 3 ∂μ := by
  set m := ∫ ω, |f ω| ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have h1 : m ^ 3 ≤ ∫ ω, |f ω| ^ 3 ∂μ := by
    have h := integral_mono ((hf.abs.const_mul (3 * m ^ 2)).sub (integrable_const (2 * m ^ 3))) hf3
      fun ω => by
        have h0 := abs_nonneg (f ω)
        show 3 * m ^ 2 * |f ω| - 2 * m ^ 3 ≤ |f ω| ^ 3
        nlinarith [mul_nonneg (by linarith : 0 ≤ |f ω| + 2 * m) (sq_nonneg (|f ω| - m))]
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hf.abs.const_mul _) (integrable_const _), integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    change 3 * m ^ 2 * m - _ ≤ _ at h
    linarith
  have h2 : |∫ ω, f ω ∂μ| ≤ m := abs_integral_le_integral_abs
  have hpt : ∀ ω, |f ω - ∫ ω, f ω ∂μ| ^ 3 ≤ 4 * |f ω| ^ 3 + 4 * m ^ 3 := fun ω => by
    calc _ ≤ (|f ω| + m) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 3
      _ ≤ _ := by linarith [add_cube_le (abs_nonneg (f ω)) hm0]
  have hi := (hf3.const_mul 4).add (integrable_const (4 * m ^ 3) (μ := μ))
  have h3 := integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (abs_nonneg _) 3) hi
    (.of_forall hpt)
  refine h3.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hf3.const_mul 4) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith
end Generic

/-- Tilted information density of one use, at input `x`. -/
noncomputable def xi (P : ℝ) (c' : ℝ → ℝ) (ρ u θ η x : ℝ) (o : ℝ × ℝ) : ℝ :=
  idens P c' x (receive x o) - tilt P ρ u θ η (receive x o)

/-- Logarithm of the normalizing constant of the tilt. -/
noncomputable def psi (μH : Measure ℝ) (P ρ u θ η : ℝ) : ℝ :=
  Real.log (∫ o, Real.exp (tilt P ρ u θ η (scale P o)) ∂useLaw μH)

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

set_option maxHeartbeats 4000000 in
/-- **One-use estimates.**  `A` is the quartic slope and `lam` the sextic slope.  The constant `K`
does not depend on `lam`, on the input, on `u`, or on the minorant `c'`. -/
theorem oneUse_estimates {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K, 1 ≤ K ∧ ∀ lam, 0 ≤ lam → ∃ u0, 1 ≤ u0 ∧ ∀ u, u0 ≤ u → ∀ θ, |θ| = A / u ^ 16 →
      (∀ o, |tilt P (rho μH P 2) u θ (lam / u ^ 32) o| ≤ 1) ∧
      psi μH P (rho μH P 2) u θ (lam / u ^ 32) ≤ 3 * P ^ 2 * θ + K * (1 + lam) / u ^ 32 ∧
      ∀ c' κ, IsTrunc μH P c' κ → ∀ x, x ^ 2 ≤ u ^ 4 →
        (∫ o, xi P c' (rho μH P 2) u θ (lam / u ^ 32) x o ∂useLaw μH ≤
          (∫ h, c' h ∂μH) + bbar μH P * (x ^ 2 - P) - θ * x ^ 4 -
            lam / u ^ 32 * (rho μH P 3 / 2 * x ^ 6) + K * (1 + x ^ 2) ^ 3 / u ^ 32) ∧
        |Var[xi P c' (rho μH P 2) u θ (lam / u ^ 32) x; useLaw μH] -
          (disp μH P c' + atwo μH P c' * (x ^ 2 - P) + afour μH P * (x ^ 4 - 3 * P ^ 2))| ≤
            K * (1 + x ^ 2) ^ 3 / u ^ 16 ∧
        Integrable (fun o => |xi P c' (rho μH P 2) u θ (lam / u ^ 32) x o| ^ 3) (useLaw μH) ∧
        ∫ o, |xi P c' (rho μH P 2) u θ (lam / u ^ 32) x o -
          ∫ o, xi P c' (rho μH P 2) u θ (lam / u ^ 32) x o ∂useLaw μH| ^ 3 ∂useLaw μH ≤
            K * (κ + (1 + x ^ 2) ^ 3) := by
  set ρ := rho μH P 2 with hρdef
  have hρ : 0 < ρ := rho_pos hP hH two_ne_zero
  have hPi : 0 < 1 / P := by positivity
  set k := 3 * (1 / P + 1) with hk
  have hk0 : 0 < k := by positivity
  set c1 := 6 / ρ * k ^ 8 * gm 8 with hc1
  set c2 := 6 / ρ * gm 8 with hc2'
  set c4 := (6 / ρ) ^ 2 * k ^ 4 * gm 4 with hc4
  set c5 := (6 / ρ) ^ 2 * gm 4 with hc5
  set c6 := k ^ 6 * gm 6 with hc6
  set E2 := ∫ h, cfun P h ^ 2 ∂μH with hE2
  set c3 := 2 * E2 + 2 * (1 / P + 1) ^ 2 * gm 2 with hc3
  set c7 := (1 / P + 2) ^ 3 * gm 3 with hc7
  have hg := gm_nonneg
  have hE20 : 0 ≤ E2 := integral_nonneg fun h => sq_nonneg _
  have h1' : 0 ≤ c1 := by have := hg 8; positivity
  have h2' : 0 ≤ c2 := by have := hg 8; positivity
  have h3' : 0 ≤ c3 := by have := hg 2; positivity
  have h4' : 0 ≤ c4 := by have := hg 4; positivity
  have h5' : 0 ≤ c5 := by have := hg 4; positivity
  have h6' : 0 ≤ c6 := by have := hg 6; positivity
  have h7' : 0 ≤ c7 := by have := hg 3; positivity
  refine ⟨1 + A * c2 + gm 3 + 2 * A ^ 2 * c5 + 2 * gm 6 + 32 * A * c1 + c3 + 4 * A ^ 2 * c4 +
    16 * c6 + 32 + 32 * c7, ?_, fun lam hlam => ?_⟩
  · have := hg 3; have := hg 6
    have : 0 ≤ A * c2 := by positivity
    have : 0 ≤ A ^ 2 * c5 := by positivity
    have : 0 ≤ A * c1 := by positivity
    have : 0 ≤ A ^ 2 * c4 := by positivity
    linarith
  set K := 1 + A * c2 + gm 3 + 2 * A ^ 2 * c5 + 2 * gm 6 + 32 * A * c1 + c3 + 4 * A ^ 2 * c4 +
    16 * c6 + 32 + 32 * c7 with hK
  have g3 := hg 3
  have g6 := hg 6
  have t1 : 0 ≤ A * c2 := by positivity
  have t2 : 0 ≤ A ^ 2 * c5 := by positivity
  have t3 : 0 ≤ A * c1 := by positivity
  have t4 : 0 ≤ A ^ 2 * c4 := by positivity
  have hAρ : 0 ≤ 48 * A / ρ := by positivity
  refine ⟨2 + 1 / P + 48 * A / ρ + 2 * lam, by linarith, fun u hu θ hθ => ?_⟩
  have hu2 : 2 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hlu : 2 * lam ≤ u := by linarith
  have hlu' : lam ≤ u := by linarith
  have hAu : 48 * A / ρ ≤ u := by linarith
  have hPu : 1 / P ≤ u := by linarith
  have hup (m : ℕ) : 1 ≤ u ^ m := one_le_pow₀ hu1
  set η := lam / u ^ 32 with hη
  have hη0 : 0 ≤ η := by positivity
  -- uniform smallness
  have hw : ∀ o, |tilt P ρ u θ η o| ≤ 1 := fun o => by
    refine (abs_tilt_le hP hρ hu1 hη0 o).trans ?_
    rw [hθ, hη]
    have a1 : A / u ^ 16 * (24 / ρ * u ^ 12) = 48 * A / ρ / u ^ 4 / 2 := by
      field_simp; ring
    have a2 : lam / u ^ 32 * u ^ 18 = 2 * lam / u ^ 14 / 2 := by field_simp
    have a3 : 48 * A / ρ / u ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hAu.trans (le_self_pow₀ hu1 (by norm_num))
    have a4 : 2 * lam / u ^ 14 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hlu.trans (le_self_pow₀ hu1 (by norm_num))
    rw [a1, a2]; linarith
  refine ⟨hw, ?_, fun c' κ hc x hx => ?_⟩
  · -- normalizing constant
    obtain ⟨i1, i2, i3, b1, b2, b3⟩ := tilt_moments (μH := μH) hP hρ hu1 (measurable_scale P)
      zero_le_one (fun o => by rw [tsq_scale hP, one_mul])
    obtain ⟨i4, b4⟩ := b3 θ η
    rw [mean_quartFull_scale hP i1, ← hρdef, div_self hρ.ne', one_mul] at b1
    have iw : Integrable (fun o => tilt P ρ u θ η (scale P o)) (useLaw μH) :=
      (i2.const_mul θ).add (i3.const_mul η)
    have ie : Integrable (fun o => Real.exp (tilt P ρ u θ η (scale P o))) (useLaw μH) :=
      .of_bound ((measurable_tilt P ρ u θ η).comp (measurable_scale P)).exp.aestronglyMeasurable
        (Real.exp 1) (.of_forall fun o => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (hw _)))
    have hpos : 0 < ∫ o, Real.exp (tilt P ρ u θ η (scale P o)) ∂useLaw μH := by
      have := integral_mono (integrable_const (Real.exp (-1))) ie fun o =>
        Real.exp_le_exp.2 (neg_le_of_abs_le (hw (scale P o)))
      simp only [integral_const, probReal_univ, one_smul] at this
      exact (Real.exp_pos _).trans_le this
    have hle : ∫ o, Real.exp (tilt P ρ u θ η (scale P o)) ∂useLaw μH ≤
        1 + (θ * (∫ o, quart P ρ u (scale P o) ∂useLaw μH) +
          η * ∫ o, sext P u (scale P o) ∂useLaw μH) +
          ∫ o, tilt P ρ u θ η (scale P o) ^ 2 ∂useLaw μH := by
      have h := integral_mono ie (((integrable_const 1).add iw).add i4) fun o => by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hw (scale P o)))).2
        show Real.exp _ ≤ 1 + tilt P ρ u θ η (scale P o) + tilt P ρ u θ η (scale P o) ^ 2
        linarith
      refine h.trans_eq ?_
      have k1 : Integrable (fun o => (1 : ℝ) + tilt P ρ u θ η (scale P o)) (useLaw μH) :=
        (integrable_const 1).add iw
      show ∫ o, (1 + tilt P ρ u θ η (scale P o) + tilt P ρ u θ η (scale P o) ^ 2) ∂useLaw μH = _
      rw [integral_add k1 i4, integral_add (integrable_const _) iw]
      have e1 : ∫ o, tilt P ρ u θ η (scale P o) ∂useLaw μH =
          θ * (∫ o, quart P ρ u (scale P o) ∂useLaw μH) +
          η * ∫ o, sext P u (scale P o) ∂useLaw μH := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_add (i2.const_mul θ) (i3.const_mul η)
      rw [e1]; simp
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [psi]
    have q1 : θ * (∫ o, quart P ρ u (scale P o) ∂useLaw μH) ≤ 3 * P ^ 2 * θ + A * c2 / u ^ 32 := by
      have h1 : θ * ((∫ o, quart P ρ u (scale P o) ∂useLaw μH) - 3 * P ^ 2) ≤
          A / u ^ 16 * (6 / ρ * 1 ^ 8 * gm 8 / u ^ 36) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hθ]; gcongr
      have h2 : A / u ^ 16 * (6 / ρ * 1 ^ 8 * gm 8 / u ^ 36) ≤ A * c2 / u ^ 32 := by
        have : A / u ^ 16 * (6 / ρ * 1 ^ 8 * gm 8 / u ^ 36) = A * c2 / u ^ 52 := by
          rw [hc2']; field_simp
        rw [this]
        exact div_le_div_of_nonneg_left t1 (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
      linarith
    have q2 : η * (∫ o, sext P u (scale P o) ∂useLaw μH) ≤ lam * gm 3 / u ^ 32 := by
      rw [one_pow, one_mul] at b2
      calc _ ≤ η * gm 3 := by gcongr
        _ = _ := by rw [hη]; ring
    have q3 : ∫ o, tilt P ρ u θ η (scale P o) ^ 2 ∂useLaw μH ≤
        2 * A ^ 2 * c5 / u ^ 32 + 2 * gm 6 * lam / u ^ 32 := by
      refine b4.trans ?_
      have e1 : θ ^ 2 = A ^ 2 / u ^ 32 := by rw [← sq_abs, hθ]; field_simp
      have e2 : η ^ 2 ≤ lam / u ^ 32 := by
        have : η ^ 2 = lam / u ^ 32 * (lam / u ^ 32) := by rw [hη]; ring
        rw [this]
        refine mul_le_of_le_one_right hη0 ?_
        rw [div_le_one (by positivity)]
        exact hlu'.trans (le_self_pow₀ hu1 (by norm_num))
      rw [e1]
      have e3 : 2 * η ^ 2 * 1 ^ 6 * gm 6 ≤ 2 * gm 6 * lam / u ^ 32 := by
        calc _ = 2 * gm 6 * η ^ 2 := by ring
          _ ≤ 2 * gm 6 * (lam / u ^ 32) := by gcongr
          _ = _ := by ring
      have e4 : 2 * (A ^ 2 / u ^ 32) * (6 / ρ) ^ 2 * 1 ^ 4 * gm 4 = 2 * A ^ 2 * c5 / u ^ 32 := by
        rw [hc5]; ring
      linarith
    have q4 : A * c2 / u ^ 32 + lam * gm 3 / u ^ 32 + (2 * A ^ 2 * c5 / u ^ 32 +
        2 * gm 6 * lam / u ^ 32) ≤ K * (1 + lam) / u ^ 32 := by
      rw [← add_div, ← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hK2 : A * c2 + gm 3 + 2 * A ^ 2 * c5 + 2 * gm 6 ≤ K := by rw [hK]; linarith
      have := mul_le_mul_of_nonneg_right hK2 (by linarith : 0 ≤ 1 + lam)
      nlinarith [mul_nonneg t1 hlam, mul_nonneg t2 hlam]
    linarith
  · -- input `x`
    set X := 1 + x ^ 2 with hX
    have hX1 : 1 ≤ X := by rw [hX]; nlinarith [sq_nonneg x]
    have hX0 : 0 < X := by linarith
    have hXu : X ≤ 2 * u ^ 4 := by have := hup 4; rw [hX]; linarith
    obtain ⟨i1, i2, i3, b1, b2, b3⟩ := tilt_moments (μH := μH) hP hρ hu1 (measurable_receive x)
      (Y := k * X) (by positivity) (fun o => by rw [hk, hX]; exact tsq_receive_le hP x o)
    obtain ⟨i4, b4⟩ := b3 θ η
    rw [mean_quartFull hP x i1, ← hρdef, div_self hρ.ne', one_mul] at b1
    have hsext := mean_sext_lower hP hu1 (hPu.trans (le_self_pow₀ hu1 (by norm_num))) hx i3
    have iw : Integrable (fun o => tilt P ρ u θ η (receive x o)) (useLaw μH) :=
      (i2.const_mul θ).add (i3.const_mul η)
    have iI := integrable_idens hP hc x
    have mI := memLp_idens hP hc x
    have mw : MemLp (fun o => tilt P ρ u θ η (receive x o)) 2 (useLaw μH) :=
      (memLp_two_iff_integrable_sq
        ((measurable_tilt P ρ u θ η).comp (measurable_receive x)).aestronglyMeasurable).2 i4
    have hmeas : Measurable (xi P c' ρ u θ η x) :=
      (measurable_idens_receive hP hc x).sub ((measurable_tilt P ρ u θ η).comp
        (measurable_receive x))
    have ixi : Integrable (xi P c' ρ u θ η x) (useLaw μH) := iI.sub iw
    refine ⟨?_, ?_, ?_⟩
    · -- mean
      have e1 : ∫ o, xi P c' ρ u θ η x o ∂useLaw μH =
          (∫ h, c' h ∂μH) + bbar μH P * (x ^ 2 - P) -
          (θ * (∫ o, quart P ρ u (receive x o) ∂useLaw μH) +
            η * ∫ o, sext P u (receive x o) ∂useLaw μH) := by
        have e2 : ∫ o, tilt P ρ u θ η (receive x o) ∂useLaw μH =
            θ * (∫ o, quart P ρ u (receive x o) ∂useLaw μH) +
            η * ∫ o, sext P u (receive x o) ∂useLaw μH := by
          rw [← integral_const_mul, ← integral_const_mul]
          exact integral_add (i2.const_mul θ) (i3.const_mul η)
        rw [← e2, ← mean_idens hP hc x]
        exact integral_sub iI iw
      rw [e1]
      have q1 : -(θ * ((∫ o, quart P ρ u (receive x o) ∂useLaw μH) - x ^ 4)) ≤
          32 * A * c1 * X ^ 3 / u ^ 32 := by
        have h1 : |(∫ o, quart P ρ u (receive x o) ∂useLaw μH) - x ^ 4| ≤
            32 * c1 * X ^ 3 / u ^ 16 := by
          refine b1.trans ?_
          have h2 : X ^ 8 ≤ X ^ 3 * (32 * u ^ 20) := by
            calc X ^ 8 = X ^ 3 * X ^ 5 := by ring
              _ ≤ X ^ 3 * (2 * u ^ 4) ^ 5 := by gcongr
              _ = _ := by ring
          calc 6 / ρ * (k * X) ^ 8 * gm 8 / u ^ 36 = c1 * X ^ 8 / u ^ 36 := by rw [hc1]; ring
            _ ≤ c1 * (X ^ 3 * (32 * u ^ 20)) / u ^ 36 := by gcongr
            _ = _ := by field_simp
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, hθ]
        calc _ ≤ A / u ^ 16 * (32 * c1 * X ^ 3 / u ^ 16) := by gcongr
          _ = _ := by field_simp
      have q2 : η * (rho μH P 3 / 2 * x ^ 6) ≤ η * ∫ o, sext P u (receive x o) ∂useLaw μH := by
        gcongr
      have q3 : 32 * A * c1 * X ^ 3 / u ^ 32 ≤ K * X ^ 3 / u ^ 32 := by
        gcongr
        rw [hK]; linarith
      linarith
    · -- variance
      rw [← variance_idens hP hc x]
      set e := X / u ^ 16 with he
      have he0 : 0 < e := by positivity
      have he1 : e ≤ 1 := by
        rw [he, div_le_one (by positivity)]
        calc X ≤ 2 * u ^ 4 := hXu
          _ ≤ u * u ^ 4 := by gcongr
          _ = u ^ 5 := by ring
          _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
      refine (var_perturb mI mw he0 he1).trans ?_
      have hVI : Var[fun o => idens P c' x (receive x o); useLaw μH] ≤ c3 * X ^ 2 := by
        have h1 := variance_le_expectation_sq (μ := useLaw μH) mI.aestronglyMeasurable
        refine h1.trans ?_
        have j1 := (integrable_mul_gm hc.int2 0).const_mul 2
        have j2 := integrable_mul_gm (μH := μH)
          (integrable_const (2 * ((1 / P + 1) * X) ^ 2)) 2
        have h2 := integral_mono (integrable_idens_sq hP hc x) (j1.add j2) fun o => by
          have h := pow_le_pow_left₀ (abs_nonneg _) (abs_idens_le hP hc x o) 2
          rw [sq_abs] at h
          show idens P c' x (receive x o) ^ 2 ≤ 2 * (c' o.1 ^ 2 * (1 + o.2 ^ 2) ^ 0) +
            2 * ((1 / P + 1) * X) ^ 2 * (1 + o.2 ^ 2) ^ 2
          rw [pow_zero, mul_one]
          nlinarith [sq_nonneg (c' o.1 - (1 / P + 1) * (1 + x ^ 2) * (1 + o.2 ^ 2))]
        have h3 : ∫ h, c' h ^ 2 ∂μH ≤ E2 := integral_mono hc.int2 hc2 fun h =>
          pow_le_pow_left₀ (hc.nonneg h) (hc.le h) 2
        have h4 : ∫ o : ℝ × ℝ, (2 * (c' o.1 ^ 2 * (1 + o.2 ^ 2) ^ 0) +
            2 * ((1 / P + 1) * X) ^ 2 * (1 + o.2 ^ 2) ^ 2) ∂useLaw μH =
            2 * (∫ h, c' h ^ 2 ∂μH) + 2 * ((1 / P + 1) * X) ^ 2 * gm 2 := by
          rw [integral_add j1 j2, integral_const_mul,
            integral_mul_gm (fun h => c' h ^ 2) 0, integral_mul_gm (fun _ => _) 2]
          simp [gm]
        have h5 : ∫ o, (fun o => idens P c' x (receive x o)) o ^ 2 ∂useLaw μH ≤
            2 * (∫ h, c' h ^ 2 ∂μH) + 2 * ((1 / P + 1) * X) ^ 2 * gm 2 := h2.trans_eq h4
        refine h5.trans ?_
        have h6 : E2 ≤ E2 * X ^ 2 := le_mul_of_one_le_right hE20 (one_le_pow₀ hX1)
        have h7 : c3 * X ^ 2 = 2 * (E2 * X ^ 2) + 2 * ((1 / P + 1) * X) ^ 2 * gm 2 := by
          rw [hc3]; ring
        rw [h7]; linarith
      have q1 : e * Var[fun o => idens P c' x (receive x o); useLaw μH] ≤ c3 * X ^ 3 / u ^ 16 := by
        calc _ ≤ e * (c3 * X ^ 2) := by gcongr
          _ = _ := by rw [he]; ring
      have q2 : 2 / e * ∫ o, tilt P ρ u θ η (receive x o) ^ 2 ∂useLaw μH ≤
          (4 * A ^ 2 * c4 + 16 * c6) * X ^ 3 / u ^ 16 := by
        have e1 : θ ^ 2 = A ^ 2 / u ^ 32 := by rw [← sq_abs, hθ]; field_simp
        have h1 : ∫ o, tilt P ρ u θ η (receive x o) ^ 2 ∂useLaw μH ≤
            2 * A ^ 2 * c4 * X ^ 4 / u ^ 32 + 8 * c6 * X ^ 4 / u ^ 32 := by
          refine b4.trans ?_
          rw [e1]
          have h2 : 2 * η ^ 2 * (k * X) ^ 6 * gm 6 ≤ 8 * c6 * X ^ 4 / u ^ 32 := by
            have h3 : η ^ 2 * X ^ 2 ≤ 4 / u ^ 32 := by
              calc η ^ 2 * X ^ 2 ≤ η ^ 2 * (2 * u ^ 4) ^ 2 := by gcongr
                _ = 4 * (lam ^ 2 / u ^ 56) := by rw [hη]; field_simp; ring
                _ ≤ 4 * (1 / u ^ 32) := by
                    gcongr ?_ * ?_
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    calc lam ^ 2 * u ^ 32 ≤ u ^ 2 * u ^ 32 := by gcongr
                      _ = u ^ 34 := by ring
                      _ ≤ u ^ 56 := pow_le_pow_right₀ hu1 (by norm_num)
                      _ = _ := by ring
                _ = _ := by ring
            calc _ = 2 * c6 * X ^ 4 * (η ^ 2 * X ^ 2) := by rw [hc6]; ring
              _ ≤ 2 * c6 * X ^ 4 * (4 / u ^ 32) := by gcongr
              _ = _ := by ring
          have h3 : 2 * (A ^ 2 / u ^ 32) * (6 / ρ) ^ 2 * (k * X) ^ 4 * gm 4 =
              2 * A ^ 2 * c4 * X ^ 4 / u ^ 32 := by rw [hc4]; ring
          linarith
        calc _ ≤ 2 / e * (2 * A ^ 2 * c4 * X ^ 4 / u ^ 32 + 8 * c6 * X ^ 4 / u ^ 32) := by gcongr
          _ = _ := by rw [he]; field_simp; ring
      have q3 : (c3 + (4 * A ^ 2 * c4 + 16 * c6)) * X ^ 3 / u ^ 16 ≤ K * X ^ 3 / u ^ 16 := by
        gcongr
        rw [hK]; linarith
      have q4 : (c3 + (4 * A ^ 2 * c4 + 16 * c6)) * X ^ 3 / u ^ 16 =
        c3 * X ^ 3 / u ^ 16 + (4 * A ^ 2 * c4 + 16 * c6) * X ^ 3 / u ^ 16 := by ring
      linarith
    · -- third moment
      have hpt : ∀ o, |xi P c' ρ u θ η x o| ^ 3 ≤
          4 * (c' o.1 ^ 3 * (1 + o.2 ^ 2) ^ 0) +
            4 * ((1 / P + 2) * X) ^ 3 * (1 + o.2 ^ 2) ^ 3 := fun o => by
        have hZ : 1 ≤ 1 + o.2 ^ 2 := by nlinarith [sq_nonneg o.2]
        have h1 : |xi P c' ρ u θ η x o| ≤ c' o.1 + (1 / P + 2) * X * (1 + o.2 ^ 2) := by
          refine (abs_sub _ _).trans ?_
          have h2 := abs_idens_le hP hc x o
          have h3 := hw (receive x o)
          have h4 : 1 ≤ X * (1 + o.2 ^ 2) := one_le_mul_of_one_le_of_one_le hX1 hZ
          have h5 : (1 / P + 2) * X * (1 + o.2 ^ 2) =
            (1 / P + 1) * X * (1 + o.2 ^ 2) + X * (1 + o.2 ^ 2) := by ring
          rw [h5]; linarith
        refine (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans ?_
        have := add_cube_le (hc.nonneg o.1) (b := (1 / P + 2) * X * (1 + o.2 ^ 2)) (by positivity)
        rw [pow_zero, mul_one]
        linarith [show ((1 / P + 2) * X * (1 + o.2 ^ 2)) ^ 3 =
          ((1 / P + 2) * X) ^ 3 * (1 + o.2 ^ 2) ^ 3 by ring]
      have j1 := (integrable_mul_gm hc.int3 0).const_mul 4
      have j2 := integrable_mul_gm (μH := μH) (integrable_const (4 * ((1 / P + 2) * X) ^ 3)) 3
      have i3' : Integrable (fun o => |xi P c' ρ u θ η x o| ^ 3) (useLaw μH) := by
        refine (j1.add j2).mono' (by fun_prop) (.of_forall fun o => ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact hpt o
      refine ⟨i3', (third_central_le ixi i3').trans ?_⟩
      have h4 : ∫ o : ℝ × ℝ, (4 * (c' o.1 ^ 3 * (1 + o.2 ^ 2) ^ 0) +
          4 * ((1 / P + 2) * X) ^ 3 * (1 + o.2 ^ 2) ^ 3) ∂useLaw μH =
          4 * (∫ h, c' h ^ 3 ∂μH) + 4 * ((1 / P + 2) * X) ^ 3 * gm 3 := by
        rw [integral_add j1 j2, integral_const_mul,
          integral_mul_gm (fun h => c' h ^ 3) 0, integral_mul_gm (fun _ => _) 3]
        simp [gm]
      have h5 := (integral_mono i3' (j1.add j2) hpt).trans_eq h4
      have h6 := hc.bound
      have hκ : 0 ≤ κ := (integral_nonneg fun h => pow_nonneg (hc.nonneg h) 3).trans h6
      have h7 : 4 * ((1 / P + 2) * X) ^ 3 * gm 3 = 4 * c7 * X ^ 3 := by rw [hc7]; ring
      have h8 : 32 ≤ K := by rw [hK]; linarith
      have h9 : 32 * c7 ≤ K := by rw [hK]; linarith
      have h10 := mul_le_mul_of_nonneg_right h8 hκ
      have h11 := mul_le_mul_of_nonneg_right h9 (pow_nonneg hX0.le 3)
      rw [h7] at h5
      nlinarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
