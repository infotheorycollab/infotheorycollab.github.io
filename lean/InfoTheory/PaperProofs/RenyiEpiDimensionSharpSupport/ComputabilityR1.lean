import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Computability

/-!
# Appendix B (Completion): Certified Rational Evaluation of `R_1(f, g)` for `CubeStep d`

Builds on `Computability.lean` to provide a genuinely computable rational evaluator
`evalR1Step f g hd p q hq hpq η hη : ℚ` with certified error bound
`|(evalR1Step f g hd p q hq hpq η hη : ℝ) - repiRatio (p / q) 1 f.toDensity g.toDensity| ≤ η`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Hölder Lower Bound and Rational Compact Enclosures on `∫ u^α` -/

/-- If `u` is a `Density d` supported on a measurable set `Q` of finite positive volume `V = (volume Q).toReal`,
and `α > 1`, then `V ^ (-(α - 1)) ≤ renyiNormPow α u`. -/
lemma holder_lower_renyiNormPow {d : ℕ} {α : ℝ} (hα : 1 < α)
    {u : Density d} (hu : HasFiniteRenyiEntropy α u)
    {Q : Set (Fin d → ℝ)} (hQ_meas : MeasurableSet Q)
    (hQ_fin : volume Q ≠ ⊤) (hQ_pos : 0 < (volume Q).toReal)
    (hsupp : ∀ x, x ∉ Q → u.pdf x = 0) :
    ((volume Q).toReal) ^ (-(α - 1)) ≤ renyiNormPow α u := by
  -- Use `∫_Q u ≤ (∫_Q u^α)^(1/α) * (volume Q)^(1 - 1/α)` via Young's inequality:
  -- For any `t > 0`, `u(x) = t^(-1) * (t * u(x)) ≤ (1/α) * t^(α - 1) * u(x)^α + (1 - 1/α) * t^(-1)`!
  -- Integrating over `Q` with `t = (V / I)^(1/α)` gives `1 ≤ I^(1/α) * V^(1 - 1/α)`!
  set V : ℝ := (volume Q).toReal
  set I : ℝ := renyiNormPow α u
  have hI_pos : 0 < I := renyiNormPow_pos (by linarith) hu
  have hα0 : 0 < α := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  set t : ℝ := (V / I) ^ (1 / α)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hQ_pos hI_pos) _
  -- Pointwise Young's inequality: `u(x) ≤ (1/α) * t^(α-1) * u(x)^α + (1 - 1/α) * t^(-1)`!
  have hpt : ∀ x ∈ Q, u.pdf x ≤ (1 / α) * t ^ (α - 1) * (u.pdf x) ^ α + (1 - 1 / α) * t⁻¹ := fun x _ => by
    have hconj : (1 / α) + (1 - 1 / α) = 1 := by ring
    have h1a : 0 < 1 / α := div_pos one_pos hα0
    have h1ma : 0 < 1 - 1 / α := by rw [sub_pos]; exact (div_lt_one hα0).mpr hα
    -- `a * b ≤ a^p / p + b^q / q` with `p = α`, `q = α / (α - 1)`, `a = t^((α-1)/α) * u(x)`, `b = t^(-(α-1)/α)`!
    have hconj' : α.HolderConjugate (α / (α - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hα, ?_⟩
      field_simp [hα0.ne', hαm1.ne']; ring
    have ha_nn : 0 ≤ t ^ ((α - 1) / α) * u.pdf x :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (u.nonneg x)
    have hb_nn : 0 ≤ t ^ (-((α - 1) / α)) := Real.rpow_nonneg ht_pos.le _
    have hy := Real.young_inequality_of_nonneg ha_nn hb_nn hconj'
    have hprod : (t ^ ((α - 1) / α) * u.pdf x) * t ^ (-((α - 1) / α)) = u.pdf x := by
      rw [mul_comm (t ^ ((α - 1) / α)), mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have hpow1 : (t ^ ((α - 1) / α) * u.pdf x) ^ α / α = (1 / α) * t ^ (α - 1) * (u.pdf x) ^ α := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (u.nonneg x),
        ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ _ hα0.ne']; ring
    have hpow2 : (t ^ (-((α - 1) / α))) ^ (α / (α - 1)) / (α / (α - 1)) = (1 - 1 / α) * t⁻¹ := by
      rw [← Real.rpow_mul ht_pos.le]
      have hexp : -((α - 1) / α) * (α / (α - 1)) = -1 := by field_simp [hα0.ne', hαm1.ne']
      rw [hexp, Real.rpow_neg_one]
      have hcoef : (1 : ℝ) / (α / (α - 1)) = 1 - 1 / α := by field_simp [hα0.ne', hαm1.ne']
      rw [div_eq_mul_inv, mul_comm, ← div_eq_mul_inv, div_eq_mul_inv,
        show (α / (α - 1))⁻¹ = 1 - 1 / α by field_simp [hα0.ne', hαm1.ne']]
    rw [hprod, hpow1, hpow2] at hy
    exact hy
  -- Integrate over `Q`!
  have hint_uQ : ∫ x in Q, u.pdf x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, u.integral_one]
  have hint_uaQ : ∫ x in Q, (u.pdf x) ^ α = I := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hsupp x hx, Real.zero_rpow hα0.ne']]
    rfl
  have hint_rhs : IntegrableOn (fun x => (1 / α) * t ^ (α - 1) * (u.pdf x) ^ α + (1 - 1 / α) * t⁻¹) Q :=
    (hu.integrableOn.const_mul _).add (integrableOn_const hQ_fin)
  have hle : (1 : ℝ) ≤ (1 / α) * t ^ (α - 1) * I + (1 - 1 / α) * t⁻¹ * V := by
    calc (1 : ℝ) = ∫ x in Q, u.pdf x := hint_uQ.symm
      _ ≤ ∫ x in Q, ((1 / α) * t ^ (α - 1) * (u.pdf x) ^ α + (1 - 1 / α) * t⁻¹) :=
          setIntegral_mono_on u.integrable.integrableOn hint_rhs hQ_meas hpt
      _ = (∫ x in Q, (1 / α) * t ^ (α - 1) * (u.pdf x) ^ α) + ∫ _x in Q, (1 - 1 / α) * t⁻¹ :=
          integral_add (hu.integrableOn.const_mul _) (integrableOn_const hQ_fin)
      _ = (1 / α) * t ^ (α - 1) * I + (1 - 1 / α) * t⁻¹ * V := by
          rw [integral_const_mul, hint_uaQ, setIntegral_const, Measure.real, smul_eq_mul, mul_comm V]
  -- Simplify RHS: since `t = (V / I)^(1/α)`, `t^(α-1) * I = t⁻¹ * V = V^(1 - 1/α) * I^(1/α)`!
  have hterm1 : t ^ (α - 1) * I = t⁻¹ * V := by
    have htα : t ^ α = V / I := by
      dsimp only [t]
      rw [← Real.rpow_mul (div_nonneg hQ_pos.le hI_pos.le), one_div_mul_cancel hα0.ne', Real.rpow_one]
    have htmul : t ^ (α - 1) * t = V / I := by
      rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel, htα]
    have h1 := congrArg (· * (t⁻¹ * I)) htmul
    have hL : t ^ (α - 1) * t * (t⁻¹ * I) = t ^ (α - 1) * I := by
      rw [mul_assoc (t ^ (α - 1)), ← mul_assoc t, mul_inv_cancel₀ ht_pos.ne', one_mul]
    have hR : V / I * (t⁻¹ * I) = t⁻¹ * V := by field_simp [hI_pos.ne']
    rw [hL, hR] at h1
    exact h1
  have h1_le : 1 ≤ t⁻¹ * V := by
    rw [mul_assoc (1 / α), hterm1] at hle; linarith
  -- `1 ≤ t⁻¹ * V ⇔ t ≤ V ⇔ (V / I)^(1/α) ≤ V ⇔ V / I ≤ V^α ⇔ V^(-(α-1)) ≤ I`!
  have ht_le_V : t ≤ V := by
    have h1 := mul_le_mul_of_nonneg_left h1_le ht_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h1
    exact h1
  have hVI_le : V / I ≤ V ^ α := by
    have htα : t ^ α = V / I := by
      dsimp only [t]
      rw [← Real.rpow_mul (div_nonneg hQ_pos.le hI_pos.le), one_div_mul_cancel hα0.ne', Real.rpow_one]
    have h1 := Real.rpow_le_rpow ht_pos.le ht_le_V hα0.le
    rwa [htα] at h1
  have hV_le : V ≤ V ^ α * I := (div_le_iff₀ hI_pos).mp hVI_le
  have hpow_mul : V ^ (-(α - 1)) * V ^ α = V := by
    rw [← Real.rpow_add hQ_pos, neg_sub, sub_add_cancel, Real.rpow_one]
  have hVα_pos : 0 < V ^ α := Real.rpow_pos_of_pos hQ_pos α
  nlinarith [mul_le_mul_of_nonneg_left hV_le (inv_nonneg.mpr hVα_pos.le), hpow_mul]

/-- Rational enclosure `[lo, hi]` for `renyiNormPow (p/q) f.toDensity`. -/
lemma CubeStep.renyiNormPow_bounds {d : ℕ} (f : CubeStep d) {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    let V : ℚ := (2 * f.R) ^ d
    let lo : ℚ := 1 / (max 1 V) ^ p
    let hi : ℚ := (max 1 f.wMax) ^ p * V
    0 < lo ∧ lo ≤ 1 ∧ (lo : ℝ) ≤ renyiNormPow ((p : ℝ) / (q : ℝ)) f.toDensity ∧
      renyiNormPow ((p : ℝ) / (q : ℝ)) f.toDensity ≤ (hi : ℝ) := by
  intro V lo hi
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  have hV_pos : 0 < V := pow_pos (mul_pos (by norm_num) f.hR) d
  have hmV_ge1 : (1 : ℚ) ≤ max 1 V := le_max_left 1 V
  have hlo_pos : 0 < lo := div_pos one_pos (pow_pos (lt_of_lt_of_le one_pos hmV_ge1) p)
  have hlo_le1 : lo ≤ 1 := by
    dsimp only [lo]
    rw [div_le_one (pow_pos (lt_of_lt_of_le one_pos hmV_ge1) p)]
    exact one_le_pow₀ hmV_ge1
  set Q : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ico (-(f.R : ℝ)) (f.R : ℝ)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_vol : volume Q = ENNReal.ofReal (V : ℝ) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) Q = _
    unfold Q; rw [Measure.pi_pi]
    have h1 : volume (Ico (-(f.R : ℝ)) (f.R : ℝ)) = ENNReal.ofReal (2 * (f.R : ℝ)) := by
      rw [Real.volume_Ico]; congr 1; ring
    have h2R_nn : (0 : ℝ) ≤ 2 * (f.R : ℝ) := mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr f.hR.le)
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h2R_nn]
    congr 1; dsimp only [V]; push_cast; rfl
  have hQ_toReal : (volume Q).toReal = (V : ℝ) := by
    rw [hQ_vol, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hV_pos.le)]
  have hsupp : ∀ x, x ∉ Q → f.toDensity.pdf x = 0 := fun x hx => by
    change f.pdf x = 0
    unfold CubeStep.pdf
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : x ∉ gridCell f.R f.N i := fun hmem => hx fun ℓ _ => by
      have hℓ := hmem ℓ trivial
      have hh_pos : (0 : ℝ) < 2 * (f.R : ℝ) / (f.N : ℝ) :=
        div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr f.hR)) (Nat.cast_pos.mpr f.hN)
      have hi1 : (0 : ℝ) ≤ (i ℓ : ℝ) := Nat.cast_nonneg _
      have hi2 : (i ℓ : ℝ) + 1 ≤ (f.N : ℝ) := by exact_mod_cast (i ℓ).isLt
      have hNh : (f.N : ℝ) * (2 * (f.R : ℝ) / (f.N : ℝ)) = 2 * (f.R : ℝ) :=
        mul_div_cancel₀ _ (Nat.cast_pos.mpr f.hN).ne'
      exact ⟨by nlinarith [hℓ.1], by nlinarith [hℓ.2]⟩
    simp [Set.indicator_of_notMem hnot]
  have hlb_V : (V : ℝ) ^ (-((p : ℝ) / (q : ℝ) - 1)) ≤ renyiNormPow ((p : ℝ) / (q : ℝ)) f.toDensity := by
    rw [← hQ_toReal]
    exact holder_lower_renyiNormPow hα_gt1 (f.hasFiniteRenyiEntropy hα_pos) hQ_meas
      (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top) (by rw [hQ_toReal]; exact Rat.cast_pos.mpr hV_pos) hsupp
  have hlo_le_lb : (lo : ℝ) ≤ (V : ℝ) ^ (-((p : ℝ) / (q : ℝ) - 1)) := by
    dsimp only [lo]; push_cast
    have hmV_ge1_R : (1 : ℝ) ≤ max (1 : ℝ) (V : ℝ) := le_max_left _ _
    have hmV_ge_R : (V : ℝ) ≤ max (1 : ℝ) (V : ℝ) := le_max_right _ _
    have h1 : (max (1 : ℝ) (V : ℝ)) ^ ((p : ℝ) / (q : ℝ) - 1) ≤ (max (1 : ℝ) (V : ℝ)) ^ p := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hmV_ge1_R ?_
      have : (p : ℝ) / (q : ℝ) ≤ (p : ℝ) := div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hq)
      linarith
    have h2 : (V : ℝ) ^ ((p : ℝ) / (q : ℝ) - 1) ≤ (max (1 : ℝ) (V : ℝ)) ^ ((p : ℝ) / (q : ℝ) - 1) :=
      Real.rpow_le_rpow (Rat.cast_nonneg.mpr hV_pos.le) hmV_ge_R (by linarith)
    rw [Real.rpow_neg (Rat.cast_nonneg.mpr hV_pos.le), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Rat.cast_pos.mpr hV_pos) _) (h2.trans h1)
  have hub : renyiNormPow ((p : ℝ) / (q : ℝ)) f.toDensity ≤ (hi : ℝ) := by
    unfold renyiNormPow
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun x hx => by
      rw [hsupp x hx, Real.zero_rpow hα_pos.ne']]
    have hmM_ge1 : (1 : ℝ) ≤ max (1 : ℝ) (f.wMax : ℝ) := le_max_left _ _
    have hmM_ge : (f.wMax : ℝ) ≤ max (1 : ℝ) (f.wMax : ℝ) := le_max_right _ _
    calc ∫ x in Q, (f.toDensity.pdf x) ^ ((p : ℝ) / (q : ℝ))
        ≤ ∫ _x in Q, (max (1 : ℝ) (f.wMax : ℝ)) ^ p := by
          refine setIntegral_mono_on (f.hasFiniteRenyiEntropy hα_pos).integrableOn
            (integrableOn_const (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top)) hQ_meas fun x _ => ?_
          calc (f.pdf x) ^ ((p : ℝ) / (q : ℝ))
              ≤ (max (1 : ℝ) (f.wMax : ℝ)) ^ ((p : ℝ) / (q : ℝ)) :=
                Real.rpow_le_rpow (f.pdf_nonneg x) ((f.pdf_le_wMax x).trans hmM_ge) hα_pos.le
            _ ≤ (max (1 : ℝ) (f.wMax : ℝ)) ^ p := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hmM_ge1
                  (div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hq))
      _ = (hi : ℝ) := by
          rw [setIntegral_const, Measure.real, hQ_toReal, smul_eq_mul, mul_comm]
          dsimp only [hi]; push_cast; rfl
  exact ⟨hlo_pos, hlo_le1, hlo_le_lb.trans hlb_V, hub⟩

/-- Rational enclosure `[lo, hi]` for `renyiNormPow (p/q) (convDensityD f.toDensity g.toDensity)`. -/
lemma CubeStep.conv_renyiNormPow_bounds {d : ℕ} (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    let V : ℚ := (4 * f.R) ^ d
    let lo : ℚ := 1 / (max 1 V) ^ p
    let hi : ℚ := (max 1 f.wMax) ^ p * V
    0 < lo ∧ lo ≤ 1 ∧
      (lo : ℝ) ≤ renyiNormPow ((p : ℝ) / (q : ℝ)) (convDensityD f.toDensity g.toDensity) ∧
      renyiNormPow ((p : ℝ) / (q : ℝ)) (convDensityD f.toDensity g.toDensity) ≤ (hi : ℝ) := by
  intro V lo hi
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  have hV_pos : 0 < V := pow_pos (mul_pos (by norm_num) f.hR) d
  have hmV_ge1 : (1 : ℚ) ≤ max 1 V := le_max_left 1 V
  have hlo_pos : 0 < lo := div_pos one_pos (pow_pos (lt_of_lt_of_le one_pos hmV_ge1) p)
  have hlo_le1 : lo ≤ 1 := by
    dsimp only [lo]
    rw [div_le_one (pow_pos (lt_of_lt_of_le one_pos hmV_ge1) p)]
    exact one_le_pow₀ hmV_ge1
  set H := convDensityD f.toDensity g.toDensity
  set Q : Set (Fin d → ℝ) := Set.univ.pi fun _ => Icc (-(2 * (f.R : ℝ))) (2 * (f.R : ℝ))
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQ_vol : volume Q = ENNReal.ofReal (V : ℝ) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) Q = _
    unfold Q; rw [Measure.pi_pi]
    have h1 : volume (Icc (-(2 * (f.R : ℝ))) (2 * (f.R : ℝ))) = ENNReal.ofReal (4 * (f.R : ℝ)) := by
      rw [Real.volume_Icc]; congr 1; ring
    have h4R_nn : (0 : ℝ) ≤ 4 * (f.R : ℝ) := mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr f.hR.le)
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h4R_nn]
    congr 1; dsimp only [V]; push_cast; rfl
  have hQ_toReal : (volume Q).toReal = (V : ℝ) := by
    rw [hQ_vol, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hV_pos.le)]
  have hsupp : ∀ x, x ∉ Q → H.pdf x = 0 := fun x hx => by
    have ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin d, 2 * (f.R : ℝ) < |x ℓ| := by
      by_contra hall; push Not at hall
      exact hx fun ℓ _ => abs_le.mp (hall ℓ)
    exact f.conv_eq_zero_outside g hR hN ⟨ℓ, hℓ⟩
  have hH_fin : HasFiniteRenyiEntropy ((p : ℝ) / (q : ℝ)) H :=
    (hasFiniteRenyiEntropy_conv (by linarith) (f.hasFiniteRenyiEntropy hα_pos) (g.hasFiniteRenyiEntropy hα_pos)).1
  have hlb_V : (V : ℝ) ^ (-((p : ℝ) / (q : ℝ) - 1)) ≤ renyiNormPow ((p : ℝ) / (q : ℝ)) H := by
    rw [← hQ_toReal]
    exact holder_lower_renyiNormPow hα_gt1 hH_fin hQ_meas
      (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top) (by rw [hQ_toReal]; exact Rat.cast_pos.mpr hV_pos) hsupp
  have hlo_le_lb : (lo : ℝ) ≤ (V : ℝ) ^ (-((p : ℝ) / (q : ℝ) - 1)) := by
    dsimp only [lo]; push_cast
    have hmV_ge1_R : (1 : ℝ) ≤ max (1 : ℝ) (V : ℝ) := le_max_left _ _
    have hmV_ge_R : (V : ℝ) ≤ max (1 : ℝ) (V : ℝ) := le_max_right _ _
    have h1 : (max (1 : ℝ) (V : ℝ)) ^ ((p : ℝ) / (q : ℝ) - 1) ≤ (max (1 : ℝ) (V : ℝ)) ^ p := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hmV_ge1_R ?_
      have : (p : ℝ) / (q : ℝ) ≤ (p : ℝ) := div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hq)
      linarith
    have h2 : (V : ℝ) ^ ((p : ℝ) / (q : ℝ) - 1) ≤ (max (1 : ℝ) (V : ℝ)) ^ ((p : ℝ) / (q : ℝ) - 1) :=
      Real.rpow_le_rpow (Rat.cast_nonneg.mpr hV_pos.le) hmV_ge_R (by linarith)
    rw [Real.rpow_neg (Rat.cast_nonneg.mpr hV_pos.le), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Rat.cast_pos.mpr hV_pos) _) (h2.trans h1)
  have hub : renyiNormPow ((p : ℝ) / (q : ℝ)) H ≤ (hi : ℝ) := by
    unfold renyiNormPow
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun x hx => by
      rw [hsupp x hx, Real.zero_rpow hα_pos.ne']]
    have hmM_ge1 : (1 : ℝ) ≤ max (1 : ℝ) (f.wMax : ℝ) := le_max_left _ _
    have hmM_ge : (f.wMax : ℝ) ≤ max (1 : ℝ) (f.wMax : ℝ) := le_max_right _ _
    calc ∫ x in Q, (H.pdf x) ^ ((p : ℝ) / (q : ℝ))
        ≤ ∫ _x in Q, (max (1 : ℝ) (f.wMax : ℝ)) ^ p := by
          refine setIntegral_mono_on hH_fin.integrableOn
            (integrableOn_const (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top)) hQ_meas fun x _ => ?_
          calc (H.pdf x) ^ ((p : ℝ) / (q : ℝ))
              ≤ (max (1 : ℝ) (f.wMax : ℝ)) ^ ((p : ℝ) / (q : ℝ)) :=
                Real.rpow_le_rpow (H.nonneg x) ((f.conv_le_wMax g x).trans hmM_ge) hα_pos.le
            _ ≤ (max (1 : ℝ) (f.wMax : ℝ)) ^ p := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hmM_ge1
                  (div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hq))
      _ = (hi : ℝ) := by
          rw [setIntegral_const, Measure.real, hQ_toReal, smul_eq_mul, mul_comm]
          dsimp only [hi]; push_cast; rfl
  exact ⟨hlo_pos, hlo_le1, hlo_le_lb.trans hlb_V, hub⟩

/-! ## Negative-Power Lipschitz Lemma and Computable `evalR1Step` -/

/-- For `k > 0` and `0 < c ≤ a, b`, `|a^(-k) - b^(-k)| ≤ k * c^(-(k+1)) * |a - b|`. -/
lemma abs_rpow_neg_sub_le {k c a b : ℝ} (hk : 0 < k) (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |a ^ (-k) - b ^ (-k)| ≤ k * c ^ (-(k + 1)) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ (-k)), abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hderiv : ∀ x ∈ Icc a b, HasDerivAt (fun t : ℝ => t ^ (-k)) ((-k) * x ^ (-k - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc (le_trans ha hx.1)).ne')
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-k)) (Icc a b) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-k))
    (fun t => (-k) * t ^ (-k - 1)) hlt hcont (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  have hba : b ^ (-k) - a ^ (-k) = (-k) * ξ ^ (-k - 1) * (b - a) := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have := congrArg (· * (b - a)) hmv
    rw [div_mul_cancel₀ _ hne] at this
    exact this.symm
  rw [abs_sub_comm (a ^ (-k)), abs_sub_comm a b, hba, abs_mul, abs_mul, abs_neg, abs_of_pos hk,
    abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hc (le_trans ha hξ.1.le)) _),
    abs_of_nonneg (by linarith : 0 ≤ b - a)]
  have hξ_ge : c ≤ ξ := le_trans ha hξ.1.le
  have hξ_le : ξ ^ (-k - 1) ≤ c ^ (-(k + 1)) := by
    have heq : -k - 1 = -(k + 1) := by ring
    rw [heq, Real.rpow_neg (lt_of_lt_of_le hc hξ_ge).le, Real.rpow_neg hc.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hξ_ge (by linarith))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hk.le) (by linarith)

/-- Computable rational evaluator for `R_1(f, g) = N_α(f * g) / (N_α(f) + N_α(g))` for a `CubeStep d` pair
with matching `(R, N)`, certified to rational precision `η > 0`. -/
def evalR1Step {d : ℕ} (f g : CubeStep d) (p q : ℕ) (η : ℚ) : ℚ :=
  let V_fg : ℚ := (2 * f.R) ^ d
  let V_H : ℚ := (4 * f.R) ^ d
  let lo_fg : ℚ := 1 / (max 1 V_fg) ^ p
  let lo_H : ℚ := 1 / (max 1 V_H) ^ p
  let hi_f : ℚ := (max 1 f.wMax) ^ p * V_fg
  let hi_g : ℚ := (max 1 g.wMax) ^ p * V_fg
  let hi_fg : ℚ := max 1 (max hi_f hi_g)
  let num_hi : ℚ := (max 1 (1 / lo_H)) ^ (2 * q)
  let den_lo : ℚ := 2 / hi_fg ^ (2 * q)
  let δ_N : ℚ := min (den_lo / 4) (η / (2 / den_lo + 4 * num_hi / den_lo ^ 2))
  -- Lipschitz constants for `I ↦ I^(-k)` on `[lo / 2, ∞)` (where `k = 2q / (d * (p - q)) ≤ 2q`):
  let K_fg : ℚ := (2 * q : ℚ) * (2 / lo_fg) ^ (2 * q + 1)
  let K_H : ℚ := (2 * q : ℚ) * (2 / lo_H) ^ (2 * q + 1)
  let δ_Ifg : ℚ := min (lo_fg / 2) (δ_N / (2 * K_fg))
  let δ_IH : ℚ := min (lo_H / 2) (δ_N / (2 * K_H))
  let If_hat : ℚ := evalNormPowStep f p q δ_Ifg
  let Ig_hat : ℚ := evalNormPowStep g p q δ_Ifg
  let IH_hat : ℚ := evalNormPowConv f g p q δ_IH
  let Nf_hat : ℚ := ratRpowApprox (1 / If_hat) (2 * q) (d * (p - q)) (δ_N / 2)
  let Ng_hat : ℚ := ratRpowApprox (1 / Ig_hat) (2 * q) (d * (p - q)) (δ_N / 2)
  let NH_hat : ℚ := ratRpowApprox (1 / IH_hat) (2 * q) (d * (p - q)) (δ_N / 2)
  NH_hat / (Nf_hat + Ng_hat)

/-- Certified error bound for `evalR1Step`. -/
lemma evalR1Step_spec {d : ℕ} (hd : 1 ≤ d) (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) {η : ℚ} (hη : 0 < η) :
    |((evalR1Step f g p q η : ℚ) : ℝ) -
      repiRatio ((p : ℝ) / (q : ℝ)) 1 f.toDensity g.toDensity| ≤ (η : ℝ) := by
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  have hpmq : 1 ≤ p - q := by omega
  have hdpq : 1 ≤ d * (p - q) := Nat.mul_pos hd hpmq
  have h2q : 1 ≤ 2 * q := by omega
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set k : ℝ := 2 / ((d : ℝ) * (α - 1))
  have hk_eq : k = ((2 * q : ℕ) : ℝ) / ((d * (p - q) : ℕ) : ℝ) := by
    dsimp only [k, α]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpq.le]
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hpmq0 : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.ne')
    field_simp [hq0, hd0, hpmq0]
  have hk_pos : 0 < k := by
    rw [hk_eq]; exact div_pos (Nat.cast_pos.mpr h2q) (Nat.cast_pos.mpr hdpq)
  have hk_le : k ≤ ((2 * q : ℕ) : ℝ) := by
    rw [hk_eq]; exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hdpq)
  -- Unpack rational constants!
  set V_fg : ℚ := (2 * f.R) ^ d
  set V_H : ℚ := (4 * f.R) ^ d
  set lo_fg : ℚ := 1 / (max 1 V_fg) ^ p
  set lo_H : ℚ := 1 / (max 1 V_H) ^ p
  set hi_f : ℚ := (max 1 f.wMax) ^ p * V_fg
  set hi_g : ℚ := (max 1 g.wMax) ^ p * V_fg
  set hi_fg : ℚ := max 1 (max hi_f hi_g)
  set num_hi : ℚ := (max 1 (1 / lo_H)) ^ (2 * q)
  set den_lo : ℚ := 2 / hi_fg ^ (2 * q)
  set δ_N : ℚ := min (den_lo / 4) (η / (2 / den_lo + 4 * num_hi / den_lo ^ 2))
  set K_fg : ℚ := (2 * q : ℚ) * (2 / lo_fg) ^ (2 * q + 1)
  set K_H : ℚ := (2 * q : ℚ) * (2 / lo_H) ^ (2 * q + 1)
  set δ_Ifg : ℚ := min (lo_fg / 2) (δ_N / (2 * K_fg))
  set δ_IH : ℚ := min (lo_H / 2) (δ_N / (2 * K_H))
  set If_hat : ℚ := evalNormPowStep f p q δ_Ifg
  set Ig_hat : ℚ := evalNormPowStep g p q δ_Ifg
  set IH_hat : ℚ := evalNormPowConv f g p q δ_IH
  set Nf_hat : ℚ := ratRpowApprox (1 / If_hat) (2 * q) (d * (p - q)) (δ_N / 2)
  set Ng_hat : ℚ := ratRpowApprox (1 / Ig_hat) (2 * q) (d * (p - q)) (δ_N / 2)
  set NH_hat : ℚ := ratRpowApprox (1 / IH_hat) (2 * q) (d * (p - q)) (δ_N / 2)
  -- Bounds on `If, Ig, IH`!
  have ⟨hlo_fg_pos, hlo_fg_le1, hIf_lb, hIf_ub⟩ := f.renyiNormPow_bounds hq hpq
  have ⟨_, _, hIg_lb', hIg_ub'⟩ := g.renyiNormPow_bounds hq hpq
  have hIg_lb : (lo_fg : ℝ) ≤ renyiNormPow α g.toDensity := by
    dsimp only [lo_fg, V_fg]; rwa [← hR] at hIg_lb'
  have hIg_ub : renyiNormPow α g.toDensity ≤ (hi_g : ℝ) := by
    dsimp only [hi_g, V_fg]; rwa [← hR] at hIg_ub'
  have ⟨hlo_H_pos, hlo_H_le1, hIH_lb, _⟩ := f.conv_renyiNormPow_bounds g hR hN hq hpq
  have hhi_fg_ge1 : (1 : ℚ) ≤ hi_fg := le_max_left 1 _
  have hden_lo_pos : 0 < den_lo := div_pos (by norm_num) (pow_pos (lt_of_lt_of_le one_pos hhi_fg_ge1) _)
  have hnum_hi_pos : 0 < num_hi := pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 _)) _
  have hδN_pos : 0 < δ_N := lt_min (by positivity) (div_pos hη (by positivity))
  have hKfg_pos : 0 < K_fg := mul_pos (by positivity) (pow_pos (div_pos (by norm_num) hlo_fg_pos) _)
  have hKH_pos : 0 < K_H := mul_pos (by positivity) (pow_pos (div_pos (by norm_num) hlo_H_pos) _)
  have hδIfg_pos : 0 < δ_Ifg := lt_min (by positivity) (div_pos hδN_pos (by positivity))
  have hδIH_pos : 0 < δ_IH := lt_min (by positivity) (div_pos hδN_pos (by positivity))
  -- Generic approximation lemma for `N_α(u) = I^(-k)`!
  have happrox_N : ∀ (u : Density d) (hu : HasFiniteRenyiEntropy α u)
      (lo : ℚ) (hlo_pos : 0 < lo) (hlo_le1 : lo ≤ 1)
      (I_hat : ℚ) (hI_lb : (lo : ℝ) ≤ renyiNormPow α u)
      (hI_err : |((I_hat : ℚ) : ℝ) - renyiNormPow α u| ≤
        ((min (lo / 2) (δ_N / (2 * ((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1)))) : ℚ) : ℝ)),
      |((ratRpowApprox (1 / I_hat) (2 * q) (d * (p - q)) (δ_N / 2) : ℚ) : ℝ) - renyiPower α u| ≤ (δ_N : ℝ) := by
    intro u hu lo hlo_pos hlo_le1 I_hat hI_lb hI_err
    have hI_pos : 0 < renyiNormPow α u := renyiNormPow_pos hα_pos hu
    have hI_err1 : |((I_hat : ℚ) : ℝ) - renyiNormPow α u| ≤ (lo : ℝ) / 2 :=
      hI_err.trans (by exact_mod_cast min_le_left _ _)
    have hIhat_ge : (lo : ℝ) / 2 ≤ (I_hat : ℝ) := by linarith [(abs_le.mp hI_err1).1]
    have hIhat_pos_R : (0 : ℝ) < (I_hat : ℝ) := lt_of_lt_of_le (by positivity) hIhat_ge
    have hIhat_pos : 0 < I_hat := by exact_mod_cast hIhat_pos_R
    have hN_eq : renyiPower α u = (renyiNormPow α u) ^ (-k) :=
      renyiPower_eq_rpow hd hα_gt1 hu
    have hIhat_pow : ((1 / I_hat : ℚ) : ℝ) ^ (((2 * q : ℕ) : ℝ) / ((d * (p - q) : ℕ) : ℝ)) =
        (I_hat : ℝ) ^ (-k) := by
      rw [← hk_eq, Rat.cast_div, Rat.cast_one, one_div, Real.inv_rpow hIhat_pos_R.le,
        ← Real.rpow_neg hIhat_pos_R.le]
    have h1 : |((ratRpowApprox (1 / I_hat) (2 * q) (d * (p - q)) (δ_N / 2) : ℚ) : ℝ) - (I_hat : ℝ) ^ (-k)| ≤
        (δ_N : ℝ) / 2 := by
      rw [← hIhat_pow]
      have := ratRpowApprox_spec (div_nonneg zero_le_one hIhat_pos.le) h2q hdpq (half_pos hδN_pos)
      rwa [show ((δ_N / 2 : ℚ) : ℝ) = (δ_N : ℝ) / 2 by push_cast; rfl] at this
    have h2 : |(I_hat : ℝ) ^ (-k) - (renyiNormPow α u) ^ (-k)| ≤ (δ_N : ℝ) / 2 := by
      have hlip := abs_rpow_neg_sub_le hk_pos (by positivity : (0 : ℝ) < (lo : ℝ) / 2) hIhat_ge
        (by linarith : (lo : ℝ) / 2 ≤ renyiNormPow α u)
      have hK_le : k * ((lo : ℝ) / 2) ^ (-(k + 1)) ≤
          (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ) := by
        push_cast
        have h2lo_ge1 : (1 : ℝ) ≤ 2 / (lo : ℝ) := by
          rw [one_le_div (Rat.cast_pos.mpr hlo_pos)]
          have : (lo : ℝ) ≤ 1 := by exact_mod_cast hlo_le1
          linarith
        have hinv_eq : ((lo : ℝ) / 2) ^ (-(k + 1)) = (2 / (lo : ℝ)) ^ (k + 1) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        rw [hinv_eq]
        have hpow_le : (2 / (lo : ℝ)) ^ (k + 1) ≤ (2 / (lo : ℝ)) ^ (2 * q + 1) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le h2lo_ge1 ?_
          push_cast; linarith [show k ≤ 2 * (q : ℝ) by simpa using hk_le]
        exact mul_le_mul (by simpa using hk_le) hpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      have hI_err2 : |((I_hat : ℚ) : ℝ) - renyiNormPow α u| ≤
          (δ_N : ℝ) / (2 * (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ)) := by
        have hmin : min (lo / 2) (δ_N / (2 * ((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1)))) ≤
            δ_N / (2 * ((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1))) := min_le_right _ _
        have hminR : ((min (lo / 2) (δ_N / (2 * ((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1)))) : ℚ) : ℝ) ≤
            (δ_N : ℝ) / (2 * (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ)) := by
          have hcast : ((δ_N / (2 * ((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1))) : ℚ) : ℝ) =
              (δ_N : ℝ) / (2 * (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ)) := by
            push_cast; rfl
          rw [← hcast]; exact_mod_cast hmin
        exact hI_err.trans hminR
      have hK_pos_R : (0 : ℝ) < (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ) := by
        push_cast; exact mul_pos (by positivity) (pow_pos (div_pos (by norm_num) (Rat.cast_pos.mpr hlo_pos)) _)
      calc |(I_hat : ℝ) ^ (-k) - (renyiNormPow α u) ^ (-k)|
          ≤ k * ((lo : ℝ) / 2) ^ (-(k + 1)) * |(I_hat : ℝ) - renyiNormPow α u| := hlip
        _ ≤ (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ) *
            ((δ_N : ℝ) / (2 * (((2 * q : ℚ) * (2 / lo) ^ (2 * q + 1) : ℚ) : ℝ))) :=
            mul_le_mul hK_le hI_err2 (abs_nonneg _) hK_pos_R.le
        _ = (δ_N : ℝ) / 2 := by field_simp [hK_pos_R.ne']
    rw [hN_eq]
    have htri := abs_sub_le ((ratRpowApprox (1 / I_hat) (2 * q) (d * (p - q)) (δ_N / 2) : ℚ) : ℝ)
      ((I_hat : ℝ) ^ (-k)) ((renyiNormPow α u) ^ (-k))
    linarith
  have hNf_err : |(Nf_hat : ℝ) - renyiPower α f.toDensity| ≤ (δ_N : ℝ) :=
    happrox_N f.toDensity (f.hasFiniteRenyiEntropy hα_pos) lo_fg hlo_fg_pos hlo_fg_le1 If_hat hIf_lb
      (evalNormPowStep_spec f hp hq hδIfg_pos)
  have hNg_err : |(Ng_hat : ℝ) - renyiPower α g.toDensity| ≤ (δ_N : ℝ) :=
    happrox_N g.toDensity (g.hasFiniteRenyiEntropy hα_pos) lo_fg hlo_fg_pos hlo_fg_le1 Ig_hat hIg_lb
      (evalNormPowStep_spec g hp hq hδIfg_pos)
  have hH_fin : HasFiniteRenyiEntropy α (convDensityD f.toDensity g.toDensity) :=
    (hasFiniteRenyiEntropy_conv hα_gt1 (f.hasFiniteRenyiEntropy hα_pos) (g.hasFiniteRenyiEntropy hα_pos)).1
  have hNH_err : |(NH_hat : ℝ) - renyiPower α (convDensityD f.toDensity g.toDensity)| ≤ (δ_N : ℝ) :=
    happrox_N (convDensityD f.toDensity g.toDensity) hH_fin lo_H hlo_H_pos hlo_H_le1 IH_hat hIH_lb
      (evalNormPowConv_spec f g hR hN hq hpq hδIH_pos)
  -- Bounds on `A = N_α(f * g)` and `B = N_α(f) + N_α(g)`!
  set A := renyiPower α (convDensityD f.toDensity g.toDensity)
  set B := renyiPower α f.toDensity + renyiPower α g.toDensity
  have hA_nn : 0 ≤ A := (renyiPower_pos α _).le
  have hA_le : A ≤ (num_hi : ℝ) := by
    dsimp only [A]
    rw [renyiPower_eq_rpow hd hα_gt1 hH_fin]
    have h1 : (renyiNormPow α (convDensityD f.toDensity g.toDensity)) ^ (-(2 / ((d : ℝ) * (α - 1)))) =
        (renyiNormPow α (convDensityD f.toDensity g.toDensity)) ^ (-k) := by dsimp only [k]
    rw [h1, Real.rpow_neg (renyiNormPow_pos hα_pos hH_fin).le, ← Real.inv_rpow (renyiNormPow_pos hα_pos hH_fin).le]
    have hinv_le : (renyiNormPow α (convDensityD f.toDensity g.toDensity))⁻¹ ≤ max (1 : ℝ) (1 / (lo_H : ℝ)) := by
      refine le_trans ?_ (le_max_right 1 _)
      rw [one_div]; exact inv_anti₀ (Rat.cast_pos.mpr hlo_H_pos) hIH_lb
    calc ((renyiNormPow α (convDensityD f.toDensity g.toDensity))⁻¹) ^ k
        ≤ (max (1 : ℝ) (1 / (lo_H : ℝ))) ^ k :=
          Real.rpow_le_rpow (inv_nonneg.mpr (renyiNormPow_pos hα_pos hH_fin).le) hinv_le hk_pos.le
      _ ≤ (max (1 : ℝ) (1 / (lo_H : ℝ))) ^ (2 * q) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hk_le
      _ = (num_hi : ℝ) := by dsimp only [num_hi]; push_cast; rfl
  have hB_ge : (den_lo : ℝ) ≤ B := by
    have hN_ge : ∀ (u : Density d) (hu : HasFiniteRenyiEntropy α u),
        renyiNormPow α u ≤ (hi_fg : ℝ) → (1 : ℝ) / (hi_fg : ℝ) ^ (2 * q) ≤ renyiPower α u := fun u hu hub => by
      rw [renyiPower_eq_rpow hd hα_gt1 hu]
      have h1 : (renyiNormPow α u) ^ (-(2 / ((d : ℝ) * (α - 1)))) = (renyiNormPow α u) ^ (-k) := by
        dsimp only [k]
      rw [h1, Real.rpow_neg (renyiNormPow_pos hα_pos hu).le, one_div]
      have hhi_ge1_R : (1 : ℝ) ≤ (hi_fg : ℝ) := by exact_mod_cast hhi_fg_ge1
      have hpow_le : (renyiNormPow α u) ^ k ≤ (hi_fg : ℝ) ^ (2 * q) := by
        calc (renyiNormPow α u) ^ k ≤ (hi_fg : ℝ) ^ k :=
              Real.rpow_le_rpow (renyiNormPow_pos hα_pos hu).le hub hk_pos.le
          _ ≤ (hi_fg : ℝ) ^ (2 * q) := by
              rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hhi_ge1_R hk_le
      exact inv_anti₀ (Real.rpow_pos_of_pos (renyiNormPow_pos hα_pos hu) k) hpow_le
    have hIf_le_hi : renyiNormPow α f.toDensity ≤ (hi_fg : ℝ) :=
      hIf_ub.trans (by exact_mod_cast (le_max_left hi_f hi_g).trans (le_max_right 1 _))
    have hIg_le_hi : renyiNormPow α g.toDensity ≤ (hi_fg : ℝ) :=
      hIg_ub.trans (by exact_mod_cast (le_max_right hi_f hi_g).trans (le_max_right 1 _))
    have hNf_ge := hN_ge f.toDensity (f.hasFiniteRenyiEntropy hα_pos) hIf_le_hi
    have hNg_ge := hN_ge g.toDensity (g.hasFiniteRenyiEntropy hα_pos) hIg_le_hi
    have hden_eq : (den_lo : ℝ) = 1 / (hi_fg : ℝ) ^ (2 * q) + 1 / (hi_fg : ℝ) ^ (2 * q) := by
      dsimp only [den_lo]; push_cast; ring
    dsimp only [B]; linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (Rat.cast_pos.mpr hden_lo_pos) hB_ge
  have hBhat_err : |((Nf_hat : ℝ) + (Ng_hat : ℝ)) - B| ≤ 2 * (δ_N : ℝ) := by
    have hrew : (Nf_hat : ℝ) + (Ng_hat : ℝ) - B =
        ((Nf_hat : ℝ) - renyiPower α f.toDensity) + ((Ng_hat : ℝ) - renyiPower α g.toDensity) := by
      dsimp only [B]; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by linarith)
  have hδN_le1 : (δ_N : ℝ) ≤ (den_lo : ℝ) / 4 := by exact_mod_cast min_le_left _ _
  have hBhat_ge : (den_lo : ℝ) / 2 ≤ (Nf_hat : ℝ) + (Ng_hat : ℝ) := by linarith [(abs_le.mp hBhat_err).1]
  have hBhat_pos : 0 < (Nf_hat : ℝ) + (Ng_hat : ℝ) := lt_of_lt_of_le (by positivity) hBhat_ge
  -- Combine quotient error bound!
  have hrepi_eq : repiRatio α 1 f.toDensity g.toDensity = A / B := by
    unfold repiRatio
    rw [powerMean_one (renyiPower_pos α _).le (renyiPower_pos α _).le]
  rw [hrepi_eq]
  unfold evalR1Step
  dsimp only []
  push_cast
  have hq_diff : (NH_hat : ℝ) / ((Nf_hat : ℝ) + (Ng_hat : ℝ)) - A / B =
      ((NH_hat : ℝ) - A) / ((Nf_hat : ℝ) + (Ng_hat : ℝ)) +
        A * (B - ((Nf_hat : ℝ) + (Ng_hat : ℝ))) / (((Nf_hat : ℝ) + (Ng_hat : ℝ)) * B) := by
    field_simp [hBhat_pos.ne', hB_pos.ne']; ring
  rw [hq_diff]
  have hden_pos_R : (0 : ℝ) < (den_lo : ℝ) := Rat.cast_pos.mpr hden_lo_pos
  have hterm1 : |((NH_hat : ℝ) - A) / ((Nf_hat : ℝ) + (Ng_hat : ℝ))| ≤ (δ_N : ℝ) * (2 / (den_lo : ℝ)) := by
    rw [abs_div, abs_of_pos hBhat_pos]
    calc |(NH_hat : ℝ) - A| / ((Nf_hat : ℝ) + (Ng_hat : ℝ))
        ≤ (δ_N : ℝ) / ((den_lo : ℝ) / 2) :=
          div_le_div₀ (Rat.cast_nonneg.mpr hδN_pos.le) hNH_err (by positivity) hBhat_ge
      _ = (δ_N : ℝ) * (2 / (den_lo : ℝ)) := by ring
  have hterm2 : |A * (B - ((Nf_hat : ℝ) + (Ng_hat : ℝ))) / (((Nf_hat : ℝ) + (Ng_hat : ℝ)) * B)| ≤
      (δ_N : ℝ) * (4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg hA_nn, abs_of_pos (mul_pos hBhat_pos hB_pos), abs_sub_comm]
    have hnum_le : A * |((Nf_hat : ℝ) + (Ng_hat : ℝ)) - B| ≤ (num_hi : ℝ) * (2 * (δ_N : ℝ)) :=
      mul_le_mul hA_le hBhat_err (abs_nonneg _) (Rat.cast_nonneg.mpr hnum_hi_pos.le)
    have hden_ge : ((den_lo : ℝ) / 2) * (den_lo : ℝ) ≤ ((Nf_hat : ℝ) + (Ng_hat : ℝ)) * B :=
      mul_le_mul hBhat_ge hB_ge hden_pos_R.le hBhat_pos.le
    calc A * |((Nf_hat : ℝ) + (Ng_hat : ℝ)) - B| / (((Nf_hat : ℝ) + (Ng_hat : ℝ)) * B)
        ≤ ((num_hi : ℝ) * (2 * (δ_N : ℝ))) / (((den_lo : ℝ) / 2) * (den_lo : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (δ_N : ℝ) * (4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2) := by field_simp [hden_pos_R.ne']; ring
  have hδN_le2 : (δ_N : ℝ) * (2 / (den_lo : ℝ) + 4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2) ≤ (η : ℝ) := by
    have h1 : (δ_N : ℝ) ≤ (η : ℝ) / (2 / (den_lo : ℝ) + 4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2) := by
      have := min_le_right (den_lo / 4) (η / (2 / den_lo + 4 * num_hi / den_lo ^ 2))
      exact_mod_cast this
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 / (den_lo : ℝ) + 4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2)).mp h1
  calc |((NH_hat : ℝ) - A) / ((Nf_hat : ℝ) + (Ng_hat : ℝ)) +
          A * (B - ((Nf_hat : ℝ) + (Ng_hat : ℝ))) / (((Nf_hat : ℝ) + (Ng_hat : ℝ)) * B)|
      ≤ |((NH_hat : ℝ) - A) / ((Nf_hat : ℝ) + (Ng_hat : ℝ))| +
          |A * (B - ((Nf_hat : ℝ) + (Ng_hat : ℝ))) / (((Nf_hat : ℝ) + (Ng_hat : ℝ)) * B)| := abs_add_le _ _
    _ ≤ (δ_N : ℝ) * (2 / (den_lo : ℝ)) + (δ_N : ℝ) * (4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2) :=
        add_le_add hterm1 hterm2
    _ = (δ_N : ℝ) * (2 / (den_lo : ℝ) + 4 * (num_hi : ℝ) / (den_lo : ℝ) ^ 2) := by ring
    _ ≤ (η : ℝ) := hδN_le2

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
