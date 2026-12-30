import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.OneUseTilt

/-!
# The reference output laws and the resulting upper bound for every codeword

The reference law mixes the tilted Gaussian output with weight `1 - e` and a Gaussian output of
very large input variance `N` with weight `e`.  The second component caps the loss caused by a
large input coordinate.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Density of the reference output law against the zero-input output. -/
noncomputable def refMix (μH : Measure ℝ) (P N e ρ u θ η : ℝ) (o : ℝ × ℝ) : ℝ :=
  (1 - e) * (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η) * refDens (sfun P) o) +
    e * refDens (sfun N) o

lemma measurable_refMix (μH : Measure ℝ) (P N e ρ u θ η : ℝ) :
    Measurable (refMix μH P N e ρ u θ η) := by
  have h1 := measurable_tilt P ρ u θ η
  have h2 := measurable_refDens (measurable_sfun P)
  have h3 := measurable_refDens (measurable_sfun N)
  unfold refMix; fun_prop

lemma refDens_pos (v : ℝ → ℝ) (o : ℝ × ℝ) : 0 < refDens v o := Real.exp_pos _

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

set_option maxHeartbeats 2000000 in
lemma refMix_mass {P N e ρ u θ η : ℝ} (hP : 0 < P) (hN : 0 < N) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hw : ∀ o, |tilt P ρ u θ η o| ≤ 1) :
    ∫⁻ o, ENNReal.ofReal (refMix μH P N e ρ u θ η o) ∂useLaw μH ≤ 1 := by
  have hmt := measurable_tilt P ρ u θ η
  have hms := measurable_scale P
  have m1 := measurable_refDens (measurable_sfun P)
  have m2 := measurable_refDens (measurable_sfun N)
  have hsplit : ∀ o, ENNReal.ofReal (refMix μH P N e ρ u θ η o) =
      ENNReal.ofReal (1 - e) * (ENNReal.ofReal (refDens (sfun P) o) *
        ENNReal.ofReal (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η))) +
      ENNReal.ofReal e * (ENNReal.ofReal (refDens (sfun N) o) * 1) := fun o => by
    have p1 := (refDens_pos (sfun P) o).le
    have p2 := (refDens_pos (sfun N) o).le
    have p3 : 0 ≤ 1 - e := by linarith
    have p4 : 0 ≤ (1 - e) * (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η) *
        refDens (sfun P) o) := mul_nonneg p3 (mul_nonneg (Real.exp_pos _).le p1)
    rw [refMix, ENNReal.ofReal_add p4 (mul_nonneg he p2), ENNReal.ofReal_mul p3,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul he, mul_one,
      mul_comm (ENNReal.ofReal (Real.exp _))]
  simp_rw [hsplit]
  have m3 : Measurable (fun o => ENNReal.ofReal
      (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η))) := by fun_prop
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop),
    lintegral_refDens (measurable_sfun P) (sfun_pos hP) m3,
    lintegral_refDens (measurable_sfun N) (sfun_pos hN) measurable_const]
  have ie : Integrable (fun o => Real.exp (tilt P ρ u θ η (scale P o))) (useLaw μH) :=
    .of_bound (hmt.comp hms).exp.aestronglyMeasurable
      (Real.exp 1) (.of_forall fun o => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hw _)))
  have hpos : 0 < ∫ o, Real.exp (tilt P ρ u θ η (scale P o)) ∂useLaw μH := by
    have := integral_mono (integrable_const (Real.exp (-1))) ie fun o =>
      Real.exp_le_exp.2 (neg_le_of_abs_le (hw (scale P o)))
    simp only [integral_const, probReal_univ, one_smul] at this
    exact (Real.exp_pos _).trans_le this
  have hone : ∫⁻ o, ENNReal.ofReal (Real.exp (tilt P ρ u θ η (scale P o) - psi μH P ρ u θ η))
      ∂useLaw μH = 1 := by
    have h1 : ∀ o, Real.exp (tilt P ρ u θ η (scale P o) - psi μH P ρ u θ η) =
        Real.exp (tilt P ρ u θ η (scale P o)) *
          (∫ o, Real.exp (tilt P ρ u θ η (scale P o)) ∂useLaw μH)⁻¹ := fun o => by
      rw [Real.exp_sub, psi, Real.exp_log hpos, div_eq_mul_inv]
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (ie.mul_const _)
      (.of_forall fun o => by positivity), integral_mul_const, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one]
  have hs : ∀ o : ℝ × ℝ, (o.1, √(sfun P o.1) * o.2) = scale P o := fun o => rfl
  simp only [hs, hone, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) he]
  simp

/-- Small input coordinates are compared with the tilted component. -/
lemma lr_le_tilted {P N e ρ u θ η : ℝ} (hP : 0 < P) (he : 0 ≤ e) (he1 : e < 1) (x : ℝ)
    (o : ℝ × ℝ) : lr x o ≤ Real.exp (idens P (cfun P) x o - tilt P ρ u θ η o +
      (psi μH P ρ u θ η - Real.log (1 - e))) * refMix μH P N e ρ u θ η o := by
  have p2 := (refDens_pos (sfun N) o).le
  have p3 : 0 < 1 - e := by linarith
  calc lr x o = Real.exp (idens P (cfun P) x o - tilt P ρ u θ η o +
      (psi μH P ρ u θ η - Real.log (1 - e))) *
      ((1 - e) * (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η) * refDens (sfun P) o)) := by
        rw [lr_eq_idens hP]
        have h1 : Real.exp (idens P (cfun P) x o - tilt P ρ u θ η o +
            (psi μH P ρ u θ η - Real.log (1 - e))) = Real.exp (idens P (cfun P) x o) *
            (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η))⁻¹ * (1 - e)⁻¹ := by
          have h2 : (1 - e)⁻¹ = Real.exp (-Real.log (1 - e)) := by
            rw [Real.exp_neg, Real.exp_log p3]
          rw [h2, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [h1]
        have := (Real.exp_pos (tilt P ρ u θ η o - psi μH P ρ u θ η)).ne'
        field_simp
    _ ≤ _ := by
        gcongr
        unfold refMix
        have := mul_nonneg he p2
        linarith

/-- **Wide-Gaussian cap.**  No input coordinate within the power budget can beat the reference by
more than a logarithmic term. -/
lemma lr_le_wide {P e ρ u θ η : ℝ} {n : ℝ} (hP : 0 < P) (hn : 1 ≤ n) (he : 0 < e) (he1 : e ≤ 1)
    {x : ℝ} (hx : x ^ 2 ≤ n * P) (o : ℝ × ℝ) :
    lr x o ≤ Real.exp (cfun P o.1 + (Real.log n / 2 + 1 / 2 - Real.log e)) *
      refMix μH P (n * P) e ρ u θ η o := by
  have hN : 0 < n * P := by positivity
  have p1 := (refDens_pos (sfun P) o).le
  have p2 := (refDens_pos (sfun (n * P)) o).le
  have hv := sfun_pos hN o.1
  have h1 : idens (n * P) (cfun (n * P)) x o ≤ cfun P o.1 + (Real.log n / 2 + 1 / 2) := by
    have a1 : cfun (n * P) o.1 ≤ cfun P o.1 + Real.log n / 2 := by
      have : Real.log (1 + n * P * o.1 ^ 2) ≤ Real.log ((1 + P * o.1 ^ 2) * n) := by
        have h0 : 0 < 1 + n * P * o.1 ^ 2 := sfun_pos hN o.1
        apply Real.log_le_log h0
        nlinarith
      have h0 : (1 + P * o.1 ^ 2) ≠ 0 := (sfun_pos hP o.1).ne'
      rw [Real.log_mul h0 (by positivity)] at this
      unfold cfun; linarith
    have a2 : o.2 ^ 2 / (2 * sfun (n * P) o.1) ≤ (o.2 - o.1 * x) ^ 2 / 2 + 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have b1 : (o.1 * x) ^ 2 ≤ n * P * o.1 ^ 2 := by
        have := mul_le_mul_of_nonneg_left hx (sq_nonneg o.1)
        nlinarith
      unfold sfun
      set a := o.1 * x
      set d := o.2 - a with hd
      have b2 : o.2 = d + a := by rw [hd]; ring
      rw [b2]
      nlinarith [sq_nonneg (a * d - 1), mul_nonneg (sub_nonneg.2 b1)
        (by positivity : (0 : ℝ) ≤ d ^ 2 + 1)]
    unfold idens; linarith
  calc lr x o = Real.exp (idens (n * P) (cfun (n * P)) x o) * refDens (sfun (n * P)) o :=
        lr_eq_idens hN x o
    _ ≤ Real.exp (cfun P o.1 + (Real.log n / 2 + 1 / 2)) * refDens (sfun (n * P)) o := by
        gcongr
    _ = Real.exp (cfun P o.1 + (Real.log n / 2 + 1 / 2 - Real.log e)) *
        (e * refDens (sfun (n * P)) o) := by
        have : Real.exp (cfun P o.1 + (Real.log n / 2 + 1 / 2 - Real.log e)) =
            Real.exp (cfun P o.1 + (Real.log n / 2 + 1 / 2)) * e⁻¹ := by
          have h2 : e⁻¹ = Real.exp (-Real.log e) := by rw [Real.exp_neg, Real.exp_log he]
          rw [h2, ← Real.exp_add]; congr 1; ring
        rw [this]; field_simp
    _ ≤ _ := by
        gcongr
        unfold refMix
        have : 0 ≤ (1 - e) * (Real.exp (tilt P ρ u θ η o - psi μH P ρ u θ η) *
          refDens (sfun P) o) :=
          mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le p1)
        linarith

/-- The thirty-second root of the blocklength. -/
noncomputable def root (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 32 : ℝ)

lemma root_pow (n : ℕ) : root n ^ 32 = n := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

lemma root_nonneg (n : ℕ) : 0 ≤ root n := Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma root_pow16 (n : ℕ) : root n ^ 16 = √n := by
  rw [← root_pow n, show root n ^ 32 = (root n ^ 16) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (root_nonneg n) 16)]

lemma tendsto_root : Filter.Tendsto root Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The two quartic slopes. -/
noncomputable def slope (A u : ℝ) (k : Bool) : ℝ := if k then A / u ^ 16 else -(A / u ^ 16)

lemma abs_slope {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) (k : Bool) : |slope A u k| = A / u ^ 16 := by
  have : 0 ≤ A / u ^ 16 := by positivity
  unfold slope; split_ifs
  · exact abs_of_nonneg this
  · rw [abs_neg, abs_of_nonneg this]

/-- Reference density number `k` at blocklength `n`. -/
noncomputable def refK (μH : Measure ℝ) (P A lam : ℝ) (n : ℕ) (k : Bool) : ℝ × ℝ → ℝ :=
  refMix μH P (n * P) (1 / (n : ℝ) ^ 2) (rho μH P 2) (root n) (slope A (root n) k)
    (lam / root n ^ 32)

/-- Upper bound of the block log-likelihood ratio against reference `k`. -/
noncomputable def blockU (μH : Measure ℝ) (P A lam : ℝ) {n : ℕ} (k : Bool) (x : Fin n → ℝ)
    (o : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, if x i ^ 2 ≤ root n ^ 4 then
      idens P (cfun P) (x i) (o i) - tilt P (rho μH P 2) (root n) (slope A (root n) k)
        (lam / root n ^ 32) (o i) +
        (psi μH P (rho μH P 2) (root n) (slope A (root n) k) (lam / root n ^ 32) -
          Real.log (1 - 1 / (n : ℝ) ^ 2))
    else cfun P (o i).1 + (Real.log n / 2 + 1 / 2 - Real.log (1 / (n : ℝ) ^ 2))

lemma measurable_blockU (P A lam : ℝ) {n : ℕ} (k : Bool) (x : Fin n → ℝ) :
    Measurable (blockU μH P A lam k x) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hi : Measurable fun o : Fin n → ℝ × ℝ => o i := measurable_pi_apply i
  split_ifs
  · exact (((measurable_idens P (measurable_cfun P) (x i)).comp hi).sub
      ((measurable_tilt _ _ _ _ _).comp hi)).add_const _
  · exact ((measurable_cfun P).comp (measurable_fst.comp hi)).add_const _

lemma blockU_dominates {P A lam : ℝ} (hP : 0 < P) {n : ℕ} (hn : 2 ≤ n) (k : Bool)
    {x : Fin n → ℝ} (hx : ∑ i, x i ^ 2 ≤ n * P) (o : Fin n → ℝ × ℝ) :
    ∏ i, ENNReal.ofReal (lr (x i) (o i)) ≤ ENNReal.ofReal (Real.exp (blockU μH P A lam k x o)) *
      ∏ i, ENNReal.ofReal (refK μH P A lam n k (o i)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
  have he1 : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  rw [blockU, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs with h
  · exact lr_le_tilted hP he.le he1 _ _
  · exact lr_le_wide hP (by linarith) he he1.le
      ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx) _

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
