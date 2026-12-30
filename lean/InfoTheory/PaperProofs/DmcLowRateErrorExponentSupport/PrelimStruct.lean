import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs

/-!
# Proposition 1: Single-Letter Expurgation Evaluation and Closed-Form 2×2 Gallager Function

Formalizes:
- **Proposition 1(1)** (remaining calculus evaluation): for `0 < z < 1`,
  `expurgatedExponent W R = b * dGV R` on `(0, s_W]` and `a_z - R` on `[s_W, a_z]`
  (combining with `expurgatedExponent_binary_eq` and `expurgatedExponent_power` from
  `InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter`).
- **Proposition 1(2)** (exact `2 × 2` formula): for every `2 × 2` channel with rows
  `(p₀, 1 - p₀)` and `(r₀, 1 - r₀)` (`0 ≤ r₀ < p₀ ≤ 1`) and every `ρ > 0`,
  `A_W(ρ) = ρ log₂((A₀/D₀)^{1/(1-γ)} + (B₀/D₀)^{1/(1-γ)})`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Proposition 1(1): Calculus Evaluation of `e_z(R)` -/

/-- The expurgated objective `f(ρ) = -ρ log₂((1 + z^{1/ρ})/2) - ρ R`. -/
def ezObj (z R ρ : ℝ) : ℝ :=
  -ρ * log2 ((1 + z ^ (1 / ρ)) / 2) - ρ * R

/-- Tilted distance `δ(ρ) = z^{1/ρ} / (1 + z^{1/ρ})`. -/
def deltaRho (z ρ : ℝ) : ℝ :=
  z ^ (1 / ρ) / (1 + z ^ (1 / ρ))

lemma deltaRho_mem {z ρ : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hρ : 0 < ρ) :
    0 < deltaRho z ρ ∧ deltaRho z ρ < 1 / 2 := by
  have ht0 : 0 < z ^ (1 / ρ) := Real.rpow_pos_of_pos hz0 _
  have ht1 : z ^ (1 / ρ) < 1 := Real.rpow_lt_one hz0.le hz1 (by positivity)
  unfold deltaRho
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

lemma deltaRho_strictMono {z ρ₁ ρ₂ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hρ₁ : 0 < ρ₁) (h : ρ₁ < ρ₂) : deltaRho z ρ₁ < deltaRho z ρ₂ := by
  have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ h
  have hpow : z ^ (1 / ρ₁) < z ^ (1 / ρ₂) := by
    apply Real.rpow_lt_rpow_of_exponent_gt hz0 hz1
    exact one_div_lt_one_div_of_lt hρ₁ h
  unfold deltaRho
  have h1 : 0 < 1 + z ^ (1 / ρ₁) := by have := Real.rpow_pos_of_pos hz0 (1 / ρ₁); linarith
  have h2 : 0 < 1 + z ^ (1 / ρ₂) := by have := Real.rpow_pos_of_pos hz0 (1 / ρ₂); linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

lemma one_sub_h2_deltaRho {z ρ : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hρ : 0 < ρ) :
    1 - binaryEntropy (deltaRho z ρ) =
      -log2 ((1 + z ^ (1 / ρ)) / 2) + deltaRho z ρ * (1 / ρ) * log2 z := by
  have hm := deltaRho_mem hz0 hz1 hρ
  rw [binaryEntropy_eq_of_mem_Ioo hm.1 (by linarith [hm.2])]
  set t := z ^ (1 / ρ)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hz0 _
  have h1t : 0 < 1 + t := by linarith
  have hd : deltaRho z ρ = t / (1 + t) := rfl
  have h1md : 1 - deltaRho z ρ = 1 / (1 + t) := by
    rw [hd]; field_simp [ne_of_gt h1t]; ring
  rw [h1md, hd, log2_div (ne_of_gt ht0) (ne_of_gt h1t), log2_div one_ne_zero (ne_of_gt h1t),
    log2_one, log2_div (ne_of_gt h1t) two_ne_zero, log2_two]
  have hlogt : log2 t = (1 / ρ) * log2 z := log2_rpow hz0 (1 / ρ)
  rw [hlogt]
  field_simp [ne_of_gt h1t]
  ring

lemma ezObj_eq_b_delta_add {z R ρ : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hρ : 0 < ρ) :
    ezObj z R ρ = bParam z * deltaRho z ρ + ρ * (1 - binaryEntropy (deltaRho z ρ) - R) := by
  rw [one_sub_h2_deltaRho hz0 hz1 hρ]
  unfold ezObj bParam
  field_simp [ne_of_gt hρ]
  ring

lemma hasDerivAt_ezObj {z R ρ : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hρ : 0 < ρ) :
    HasDerivAt (ezObj z R) (1 - binaryEntropy (deltaRho z ρ) - R) ρ := by
  rw [one_sub_h2_deltaRho hz0 hz1 hρ]
  unfold ezObj
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have ht0 : 0 < z ^ (1 / ρ) := Real.rpow_pos_of_pos hz0 _
  have h1t : 0 < 1 + z ^ (1 / ρ) := by linarith
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-1 / ρ ^ 2) ρ := by
    simp_rw [one_div]
    exact ((hasDerivAt_id ρ).inv hρne).congr_deriv (by simp)
  have hrpow : HasDerivAt (fun x : ℝ => z ^ (1 / x)) (z ^ (1 / ρ) * Real.log z * (-1 / ρ ^ 2)) ρ := by
    have h_eq : (fun x : ℝ => z ^ (1 / x)) = fun x => Real.exp (Real.log z * (1 / x)) := by
      ext x; rw [Real.rpow_def_of_pos hz0]
    rw [h_eq]
    have h := (hinv.const_mul (Real.log z)).exp
    refine h.congr_deriv ?_
    rw [← Real.rpow_def_of_pos hz0]; ring
  have hquot : HasDerivAt (fun x : ℝ => (1 + z ^ (1 / x)) / 2)
      ((z ^ (1 / ρ) * Real.log z * (-1 / ρ ^ 2)) / 2) ρ := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + z ^ (1 / x)) (z ^ (1 / ρ) * Real.log z * (-1 / ρ ^ 2)) ρ :=
      hrpow.const_add 1
    exact h1.div_const 2
  have hlog : HasDerivAt (fun x : ℝ => log2 ((1 + z ^ (1 / x)) / 2))
      (((z ^ (1 / ρ) * Real.log z * (-1 / ρ ^ 2)) / 2) / ((1 + z ^ (1 / ρ)) / 2) / Real.log 2) ρ := by
    have hpos : (1 + z ^ (1 / ρ)) / 2 ≠ 0 := by linarith
    exact (hquot.log hpos).div_const (Real.log 2)
  have hprod := (hasDerivAt_id ρ).neg.mul hlog
  have hlin : HasDerivAt (fun x : ℝ => x * R) R ρ := by
    simpa using (hasDerivAt_id ρ).mul_const R
  have htot := hprod.sub hlin
  refine htot.congr_deriv ?_
  unfold deltaRho log2
  simp only [Pi.neg_apply, id_eq]
  have h1tne : 1 + z ^ (1 / ρ) ≠ 0 := ne_of_gt h1t
  field_simp [hρne, hln2, h1tne]

/-- **Proposition 1(1) (low-rate branch):** For `0 < z < 1` and `0 < R ≤ s_W`,
    `e_z(R) = b * δ_GV(R)`. -/
theorem exSet_eq_b_dGV {z R : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hR0 : 0 < R) (hRsW : R ≤ sWParam z) :
    sSup (exSet z R) = bParam z * dGV R := by
  have hq0 : 0 < qParam z := by unfold qParam; positivity
  have hq1 : qParam z < 1 / 2 := by
    unfold qParam; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsW1 : sWParam z < 1 := by
    unfold sWParam
    have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hq0.le, hq1.le⟩ hq0
    rw [binaryEntropy_zero] at this; linarith
  have hR1 : R < 1 := lt_of_le_of_lt hRsW hsW1
  have hδm := dGV_mem hR0 hR1
  have hδs := dGV_spec hR0 hR1
  -- Since `R ≤ sW = 1 - h₂(q)`, `h₂(q) ≤ h₂(dGV R)`, hence `q ≤ dGV R`.
  have hq_le_δ : qParam z ≤ dGV R := by
    by_contra hlt
    push Not at hlt
    have := binaryEntropy_strictMonoOn ⟨hδm.1.le, hδm.2.le⟩ ⟨hq0.le, hq1.le⟩ hlt
    unfold sWParam at hRsW
    linarith
  -- Explicit optimal `ρ* = log z / log (δ / (1 - δ)) ≥ 1`
  set δ := dGV R
  set u := δ / (1 - δ)
  have hu0 : 0 < u := div_pos hδm.1 (by linarith [hδm.2])
  have hu1 : u < 1 := (div_lt_one (by linarith [hδm.2])).mpr (by linarith [hδm.2])
  have hz_le_u : z ≤ u := by
    have hqeq : qParam z = z / (1 + z) := rfl
    have h1 : z / (1 + z) ≤ δ := hq_le_δ
    have h2 : z ≤ δ * (1 + z) := (div_le_iff₀ (by linarith)).mp h1
    rw [le_div_iff₀ (by linarith [hδm.2])]
    nlinarith
  have hlogz : Real.log z < 0 := Real.log_neg hz0 hz1
  have hlogu : Real.log u < 0 := Real.log_neg hu0 hu1
  set ρStar := Real.log z / Real.log u
  have hρStar_ge1 : 1 ≤ ρStar := by
    unfold ρStar
    rw [one_le_div_of_neg hlogu]
    exact Real.log_le_log hz0 hz_le_u
  have hρStar_pos : 0 < ρStar := by linarith
  have hzpow : z ^ (1 / ρStar) = u := by
    rw [Real.rpow_def_of_pos hz0]
    have : Real.log z * (1 / ρStar) = Real.log u := by
      unfold ρStar
      have h1 : Real.log z ≠ 0 := ne_of_lt hlogz
      have h2 : Real.log u ≠ 0 := ne_of_lt hlogu
      field_simp [h1, h2]
    rw [this, Real.exp_log hu0]
  have hdelta_star : deltaRho z ρStar = δ := by
    unfold deltaRho
    rw [hzpow]
    unfold u
    have h1d : 1 - δ ≠ 0 := by linarith [hδm.2]
    field_simp [h1d]
    ring
  have hval_star : ezObj z R ρStar = bParam z * δ := by
    rw [ezObj_eq_b_delta_add hz0 hz1 hρStar_pos, hdelta_star, hδs]
    ring
  -- Show `ezObj z R ρ ≤ ezObj z R ρStar` for all `ρ ≥ 1`
  have hmax : ∀ ρ : ℝ, 1 ≤ ρ → ezObj z R ρ ≤ bParam z * δ := by
    intro ρ hρ1
    rw [← hval_star]
    by_cases hle : ρ ≤ ρStar
    · -- Nondecreasing on `[ρ, ρStar]`
      have hmono : MonotoneOn (ezObj z R) (Set.Icc ρ ρStar) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc ρ ρStar)
        · intro x hx
          exact (hasDerivAt_ezObj hz0 hz1 (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_ezObj hz0 hz1 (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := by linarith [hx.1]
          rw [(hasDerivAt_ezObj hz0 hz1 hxpos).deriv]
          have hdlt : deltaRho z x < δ := by
            rw [← hdelta_star]
            exact deltaRho_strictMono hz0 hz1 hxpos hx.2
          have hxm := deltaRho_mem hz0 hz1 hxpos
          have hbe := binaryEntropy_strictMonoOn ⟨hxm.1.le, hxm.2.le⟩ ⟨hδm.1.le, hδm.2.le⟩ hdlt
          linarith
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · push Not at hle
      -- Nonincreasing on `[ρStar, ρ]`
      have hanti : AntitoneOn (ezObj z R) (Set.Icc ρStar ρ) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc ρStar ρ)
        · intro x hx
          exact (hasDerivAt_ezObj hz0 hz1 (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_ezObj hz0 hz1 (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := by linarith [hx.1]
          rw [(hasDerivAt_ezObj hz0 hz1 hxpos).deriv]
          have hdgt : δ < deltaRho z x := by
            rw [← hdelta_star]
            exact deltaRho_strictMono hz0 hz1 hρStar_pos hx.1
          have hxm := deltaRho_mem hz0 hz1 hxpos
          have hbe := binaryEntropy_strictMonoOn ⟨hδm.1.le, hδm.2.le⟩ ⟨hxm.1.le, hxm.2.le⟩ hdgt
          linarith
      exact hanti ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle.le
  apply le_antisymm
  · refine csSup_le ⟨ezObj z R ρStar, ρStar, hρStar_ge1, rfl⟩ ?_
    rintro v ⟨ρ, hρ1, rfl⟩
    exact hmax ρ hρ1
  · rw [← hval_star]
    refine le_csSup ⟨bParam z * δ, ?_⟩ ⟨ρStar, hρStar_ge1, rfl⟩
    rintro v ⟨ρ, hρ1, rfl⟩
    exact hmax ρ hρ1

/-- **Proposition 1(1) (linear branch):** For `0 < z < 1` and `s_W ≤ R`,
    `e_z(R) = a_z - R`. -/
theorem exSet_eq_az_sub_R {z R : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hRsW : sWParam z ≤ R) :
    sSup (exSet z R) = aParam z - R := by
  have h1eq : ezObj z R 1 = aParam z - R := by
    unfold ezObj aParam
    simp only [div_one, Real.rpow_one, one_mul, neg_one_mul]
    rw [log2_div (by linarith : 1 + z ≠ 0) two_ne_zero, log2_two]
    ring
  have hmax : ∀ ρ : ℝ, 1 ≤ ρ → ezObj z R ρ ≤ aParam z - R := by
    intro ρ hρ1
    rw [← h1eq]
    have hanti : AntitoneOn (ezObj z R) (Set.Icc 1 ρ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 1 ρ)
      · intro x hx
        exact (hasDerivAt_ezObj hz0 hz1 (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_ezObj hz0 hz1 (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < x := by linarith [hx.1]
        rw [(hasDerivAt_ezObj hz0 hz1 hxpos).deriv]
        have hdgt : qParam z < deltaRho z x := by
          have hqeq : qParam z = deltaRho z 1 := by simp [qParam, deltaRho]
          rw [hqeq]
          exact deltaRho_strictMono hz0 hz1 zero_lt_one hx.1
        have hq0 : 0 < qParam z := by unfold qParam; positivity
        have hq1 : qParam z < 1 / 2 := by
          unfold qParam; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hxm := deltaRho_mem hz0 hz1 hxpos
        have hbe := binaryEntropy_strictMonoOn ⟨hq0.le, hq1.le⟩ ⟨hxm.1.le, hxm.2.le⟩ hdgt
        unfold sWParam at hRsW
        linarith
    exact hanti ⟨le_rfl, hρ1⟩ ⟨hρ1, le_rfl⟩ hρ1
  apply le_antisymm
  · refine csSup_le ⟨ezObj z R 1, 1, le_rfl, rfl⟩ ?_
    rintro v ⟨ρ, hρ1, rfl⟩
    exact hmax ρ hρ1
  · rw [← h1eq]
    refine le_csSup ⟨aParam z - R, ?_⟩ ⟨1, le_rfl, rfl⟩
    rintro v ⟨ρ, hρ1, rfl⟩
    exact hmax ρ hρ1

/-- **Proposition 1(1) (complete statement for binary-input DMCs):** -/
theorem prop1_expurgated_eval {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) (R : ℝ) :
    (0 < R → R ≤ sWParam (bhatt W) → expurgatedExponent W R = bParam (bhatt W) * dGV R) ∧
    (sWParam (bhatt W) ≤ R → expurgatedExponent W R = aParam (bhatt W) - R) := by
  rw [expurgatedExponent_binary_eq]
  exact ⟨fun h1 h2 => exSet_eq_b_dGV hW.1 hW.2 h1 h2, fun h => exSet_eq_az_sub_R hW.1 hW.2 h⟩

/-! ### Proposition 1(2): Exact Closed-Form 2×2 Gallager Function -/

/-- The `2 × 2` DMC with rows `(p₀, 1 - p₀)` (for `false`) and `(r₀, 1 - r₀)` (for `true`). -/
def dmc2x2 (p₀ r₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) :
    DMC Bool Bool where
  trans := fun x y => match x, y with
    | false, false => p₀
    | false, true => 1 - p₀
    | true, false => r₀
    | true, true => 1 - r₀
  nonneg := fun x y => by cases x <;> cases y <;> dsimp <;> linarith
  sum_one := fun x => by cases x <;> simp <;> ring

/-- Weighted AM–GM / Young's inequality for two nonnegative reals: `a^γ b^{1-γ} ≤ γ a + (1-γ) b`. -/
lemma rpow_weighted_am_gm {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    a ^ γ * b ^ (1 - γ) ≤ γ * a + (1 - γ) * b := by
  have hp : (1 / γ).HolderConjugate (1 / (1 - γ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hγ0).mpr hγ1, ?_⟩
    field_simp [ne_of_gt hγ0, ne_of_gt (sub_pos.mpr hγ1)]; ring
  have h := Real.young_inequality_of_nonneg (a := a ^ γ) (b := b ^ (1 - γ))
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) hp
  rw [← Real.rpow_mul ha, mul_one_div_cancel (ne_of_gt hγ0), Real.rpow_one,
      ← Real.rpow_mul hb, mul_one_div_cancel (ne_of_gt (sub_pos.mpr hγ1)), Real.rpow_one] at h
  have h1 : a / (1 / γ) = γ * a := by field_simp [ne_of_gt hγ0]
  have h2 : b / (1 / (1 - γ)) = (1 - γ) * b := by field_simp [ne_of_gt (sub_pos.mpr hγ1)]
  linarith

/-- Two-term Hölder inequality: `x₀ u^{1-γ} + x₁ (1-u)^{1-γ} ≤ (x₀^{1/γ} + x₁^{1/γ})^γ`
    for `x₀, x₁ ≥ 0`, `u ∈ [0, 1]`, `γ ∈ (0, 1)`. -/
lemma two_term_holder {x₀ x₁ u γ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    x₀ * u ^ (1 - γ) + x₁ * (1 - u) ^ (1 - γ) ≤ (x₀ ^ (1 / γ) + x₁ ^ (1 / γ)) ^ γ := by
  set S := x₀ ^ (1 / γ) + x₁ ^ (1 / γ)
  have hS0 : 0 ≤ S := add_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hx1 _)
  rcases eq_or_lt_of_le hS0 with hSzero | hSpos
  · have h0 : x₀ ^ (1 / γ) = 0 := by
      have := Real.rpow_nonneg hx0 (1 / γ)
      have := Real.rpow_nonneg hx1 (1 / γ)
      linarith
    have h1 : x₁ ^ (1 / γ) = 0 := by linarith
    have hx0z : x₀ = 0 := by
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne hx0 (Ne.symm hne)) (1 / γ)
      linarith
    have hx1z : x₁ = 0 := by
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne hx1 (Ne.symm hne)) (1 / γ)
      linarith
    rw [hx0z, hx1z, ← hSzero, Real.zero_rpow (ne_of_gt hγ0)]
    norm_num
  · have hSg : 0 < S ^ γ := Real.rpow_pos_of_pos hSpos γ
    rw [← div_le_one hSg]
    have hterm0 : x₀ / S ^ γ * u ^ (1 - γ) ≤ γ * (x₀ ^ (1 / γ) / S) + (1 - γ) * u := by
      have hrew : x₀ / S ^ γ = (x₀ ^ (1 / γ) / S) ^ γ := by
        rw [Real.div_rpow (Real.rpow_nonneg hx0 _) hSpos.le,
            ← Real.rpow_mul hx0, one_div_mul_cancel (ne_of_gt hγ0), Real.rpow_one]
      rw [hrew]
      exact rpow_weighted_am_gm (div_nonneg (Real.rpow_nonneg hx0 _) hSpos.le) hu0 hγ0 hγ1
    have hterm1 : x₁ / S ^ γ * (1 - u) ^ (1 - γ) ≤ γ * (x₁ ^ (1 / γ) / S) + (1 - γ) * (1 - u) := by
      have hrew : x₁ / S ^ γ = (x₁ ^ (1 / γ) / S) ^ γ := by
        rw [Real.div_rpow (Real.rpow_nonneg hx1 _) hSpos.le,
            ← Real.rpow_mul hx1, one_div_mul_cancel (ne_of_gt hγ0), Real.rpow_one]
      rw [hrew]
      exact rpow_weighted_am_gm (div_nonneg (Real.rpow_nonneg hx1 _) hSpos.le) (by linarith) hγ0 hγ1
    have hsum : (x₀ * u ^ (1 - γ) + x₁ * (1 - u) ^ (1 - γ)) / S ^ γ =
        x₀ / S ^ γ * u ^ (1 - γ) + x₁ / S ^ γ * (1 - u) ^ (1 - γ) := by ring
    rw [hsum]
    have hSfrac : x₀ ^ (1 / γ) / S + x₁ ^ (1 / γ) / S = 1 := by
      rw [← add_div, div_self (ne_of_gt hSpos)]
    nlinarith

set_option maxHeartbeats 400000 in
/-- **Proposition 1(2):** Exact closed-form `A_W(ρ)` for any `2 × 2` DMC with `0 ≤ r₀ < p₀ ≤ 1`
    and any `ρ > 0`. -/
theorem prop1_closed_form_2x2 {p₀ r₀ ρ : ℝ}
    (hr0 : 0 ≤ r₀) (hrp : r₀ < p₀) (hp1 : p₀ ≤ 1) (hρ : 0 < ρ) :
    let W := dmc2x2 p₀ r₀ (by linarith) hp1 hr0 (by linarith)
    let γ := 1 / (1 + ρ)
    let A₀ := p₀ ^ γ - r₀ ^ γ
    let B₀ := (1 - r₀) ^ γ - (1 - p₀) ^ γ
    let D₀ := (p₀ * (1 - r₀)) ^ γ - ((1 - p₀) * r₀) ^ γ
    AW W ρ = ρ * log2 ((A₀ / D₀) ^ (1 / (1 - γ)) + (B₀ / D₀) ^ (1 / (1 - γ))) := by
  intro W γ A₀ B₀ D₀
  have hp0 : 0 < p₀ := by linarith
  have h1mr0 : 0 < 1 - r₀ := by linarith
  have h1mp0 : 0 ≤ 1 - p₀ := by linarith
  have hγ0 : 0 < γ := by unfold γ; positivity
  have hγ1 : γ < 1 := by unfold γ; rw [div_lt_one (by linarith)]; linarith
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hA0 : 0 < A₀ := sub_pos.mpr (Real.rpow_lt_rpow hr0 hrp hγ0)
  have hB0 : 0 < B₀ := sub_pos.mpr (Real.rpow_lt_rpow h1mp0 (by linarith) hγ0)
  have hD0_eq1 : D₀ = p₀ ^ γ * B₀ + (1 - p₀) ^ γ * A₀ := by
    unfold D₀ A₀ B₀
    rw [Real.mul_rpow hp0.le h1mr0.le, Real.mul_rpow h1mp0 hr0]
    ring
  have hD0_eq2 : D₀ = r₀ ^ γ * B₀ + (1 - r₀) ^ γ * A₀ := by
    unfold D₀ A₀ B₀
    rw [Real.mul_rpow hp0.le h1mr0.le, Real.mul_rpow h1mp0 hr0]
    ring
  have hD0 : 0 < D₀ := by
    rw [hD0_eq1]
    have h1 : 0 < p₀ ^ γ * B₀ := mul_pos (Real.rpow_pos_of_pos hp0 _) hB0
    have h2 : 0 ≤ (1 - p₀) ^ γ * A₀ := mul_nonneg (Real.rpow_nonneg h1mp0 _) hA0.le
    linarith
  set T := A₀ ^ (1 / (1 - γ)) + B₀ ^ (1 / (1 - γ))
  have hT0 : 0 < T := add_pos (Real.rpow_pos_of_pos hA0 _) (Real.rpow_pos_of_pos hB0 _)
  set S := T ^ (1 - γ)
  have hS0 : 0 < S := Real.rpow_pos_of_pos hT0 _
  set u := B₀ ^ (1 / (1 - γ)) / T
  have hu0 : 0 < u := div_pos (Real.rpow_pos_of_pos hB0 _) hT0
  have h1mu_eq : 1 - u = A₀ ^ (1 / (1 - γ)) / T := by
    unfold u T; field_simp [ne_of_gt hT0]; ring
  have h1mu0 : 0 < 1 - u := by rw [h1mu_eq]; exact div_pos (Real.rpow_pos_of_pos hA0 _) hT0
  have hu1 : u < 1 := by linarith
  have hu_pow : u ^ (1 - γ) = B₀ / S := by
    unfold u S
    rw [Real.div_rpow (Real.rpow_nonneg hB0.le _) hT0.le,
        ← Real.rpow_mul hB0.le, one_div_mul_cancel (ne_of_gt h1mγ), Real.rpow_one]
  have h1mu_pow : (1 - u) ^ (1 - γ) = A₀ / S := by
    rw [h1mu_eq]
    unfold S
    rw [Real.div_rpow (Real.rpow_nonneg hA0.le _) hT0.le,
        ← Real.rpow_mul hA0.le, one_div_mul_cancel (ne_of_gt h1mγ), Real.rpow_one]
  -- Evaluate the target RHS as `-(1 + ρ) * log2 (D₀ / S)`
  have hrhs_eq : ρ * log2 ((A₀ / D₀) ^ (1 / (1 - γ)) + (B₀ / D₀) ^ (1 / (1 - γ))) =
      -(1 + ρ) * log2 (D₀ / S) := by
    have hsum : (A₀ / D₀) ^ (1 / (1 - γ)) + (B₀ / D₀) ^ (1 / (1 - γ)) =
        T / D₀ ^ (1 / (1 - γ)) := by
      rw [Real.div_rpow hA0.le hD0.le, Real.div_rpow hB0.le hD0.le, ← add_div]
    rw [hsum, log2_div (ne_of_gt hT0) (ne_of_gt (Real.rpow_pos_of_pos hD0 _)),
        log2_rpow hD0, log2_div (ne_of_gt hD0) (ne_of_gt hS0)]
    unfold S
    rw [log2_rpow hT0]
    have h1ρne : 1 + ρ ≠ 0 := by linarith
    have h1mγ_val : 1 - γ = ρ / (1 + ρ) := by
      unfold γ; field_simp [h1ρne]; ring
    rw [h1mγ_val]
    have hρne : ρ ≠ 0 := ne_of_gt hρ
    field_simp [hρne, h1ρne]
    ring
  rw [hrhs_eq]
  -- Step 1: Upper bound `gallagerE0 W ρ P ≤ -(1+ρ) log2 (D₀ / S)` for all `P`
  have hupper : ∀ P : ProbDist Bool, gallagerE0 W ρ P ≤ -(1 + ρ) * log2 (D₀ / S) := by
    intro P
    unfold gallagerE0 gallagerZ
    have hsumP : P.pmf false + P.pmf true = 1 := by
      have := P.sum_one; rw [Fintype.sum_bool] at this; linarith
    set x₀ := P.pmf false * p₀ ^ γ + P.pmf true * r₀ ^ γ
    set x₁ := P.pmf false * (1 - p₀) ^ γ + P.pmf true * (1 - r₀) ^ γ
    have hx0 : 0 ≤ x₀ := add_nonneg (mul_nonneg (P.nonneg false) (Real.rpow_nonneg hp0.le _))
      (mul_nonneg (P.nonneg true) (Real.rpow_nonneg hr0 _))
    have hx1 : 0 ≤ x₁ := add_nonneg (mul_nonneg (P.nonneg false) (Real.rpow_nonneg h1mp0 _))
      (mul_nonneg (P.nonneg true) (Real.rpow_nonneg h1mr0.le _))
    have hZeq : ∑ y : Bool, (∑ x : Bool, P.pmf x * (W.trans x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) =
        x₀ ^ (1 / γ) + x₁ ^ (1 / γ) := by
      simp only [Fintype.sum_bool, W, dmc2x2]
      have h1γ : 1 / γ = 1 + ρ := by unfold γ; field_simp [show 1 + ρ ≠ 0 by linarith]
      rw [h1γ]
      have hx0' : P.pmf true * r₀ ^ (1 / (1 + ρ)) + P.pmf false * p₀ ^ (1 / (1 + ρ)) = x₀ := by
        unfold x₀ γ; ring
      have hx1' : P.pmf true * (1 - r₀) ^ (1 / (1 + ρ)) + P.pmf false * (1 - p₀) ^ (1 / (1 + ρ)) = x₁ := by
        unfold x₁ γ; ring
      rw [hx0', hx1', add_comm]
    rw [hZeq]
    have hhold := two_term_holder hx0 hx1 hu0.le hu1.le hγ0 hγ1
    have hlhs : x₀ * u ^ (1 - γ) + x₁ * (1 - u) ^ (1 - γ) = D₀ / S := by
      rw [hu_pow, h1mu_pow]
      have : x₀ * (B₀ / S) + x₁ * (A₀ / S) =
          (P.pmf false * (p₀ ^ γ * B₀ + (1 - p₀) ^ γ * A₀) +
           P.pmf true * (r₀ ^ γ * B₀ + (1 - r₀) ^ γ * A₀)) / S := by
        unfold x₀ x₁; ring
      rw [this, ← hD0_eq1, ← hD0_eq2]
      calc (P.pmf false * D₀ + P.pmf true * D₀) / S = (P.pmf false + P.pmf true) * D₀ / S := by ring
        _ = D₀ / S := by rw [hsumP, one_mul]
    rw [hlhs] at hhold
    have hZ_ge : (D₀ / S) ^ (1 + ρ) ≤ x₀ ^ (1 / γ) + x₁ ^ (1 / γ) := by
      have h1 := Real.rpow_le_rpow (div_nonneg hD0.le hS0.le) hhold (by linarith : (0 : ℝ) ≤ 1 + ρ)
      rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hx1 _))] at h1
      have hγmul : γ * (1 + ρ) = 1 := by unfold γ; field_simp [show 1 + ρ ≠ 0 by linarith]
      rw [hγmul, Real.rpow_one] at h1
      exact h1
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (div_pos hD0 hS0) _) hZ_ge
    rw [log2_rpow (div_pos hD0 hS0)] at hlog
    linarith
  -- Step 2: Explicit attainment `P*` achieving `gallagerE0 W ρ P* = -(1+ρ) log2 (D₀ / S)`
  set denom := A₀ * (1 - u) ^ γ + B₀ * u ^ γ
  have hdenom0 : 0 < denom :=
    add_pos (mul_pos hA0 (Real.rpow_pos_of_pos h1mu0 _)) (mul_pos hB0 (Real.rpow_pos_of_pos hu0 _))
  set num := (1 - r₀) ^ γ * u ^ γ - r₀ ^ γ * (1 - u) ^ γ
  -- Show `0 ≤ num` and `num ≤ denom` (equivalently `r₀ ≤ u ≤ p₀`)
  have hnum_nonneg : 0 ≤ num := by
    -- Equivalently `r₀^γ (1 - u)^γ ≤ (1 - r₀)^γ u^γ`, i.e., `r₀ (1 - u) ≤ (1 - r₀) u`, i.e., `r₀ ≤ u`.
    have hr_le_u : r₀ ≤ u := by
      rcases eq_or_lt_of_le hr0 with rfl | hr0'
      · exact hu0.le
      · -- `B₀ (1-r₀)^(1-γ) ≥ A₀ r₀^(1-γ)` from `1 ≥ p₀^γ r₀^(1-γ) + (1-p₀)^γ (1-r₀)^(1-γ)`
        have ham1 := rpow_weighted_am_gm hp0.le hr0 hγ0 hγ1
        have ham2 := rpow_weighted_am_gm h1mp0 h1mr0.le hγ0 hγ1
        have hsum1 : p₀ ^ γ * r₀ ^ (1 - γ) + (1 - p₀) ^ γ * (1 - r₀) ^ (1 - γ) ≤ 1 := by linarith
        have hBA : A₀ * r₀ ^ (1 - γ) ≤ B₀ * (1 - r₀) ^ (1 - γ) := by
          unfold A₀ B₀
          have hr1 : r₀ ^ γ * r₀ ^ (1 - γ) = r₀ := by
            rw [← Real.rpow_add hr0', add_sub_cancel, Real.rpow_one]
          have h1r1 : (1 - r₀) ^ γ * (1 - r₀) ^ (1 - γ) = 1 - r₀ := by
            rw [← Real.rpow_add h1mr0, add_sub_cancel, Real.rpow_one]
          nlinarith
        have hratio : r₀ / (1 - r₀) ≤ u / (1 - u) := by
          have hpow : (r₀ / (1 - r₀)) ^ (1 - γ) ≤ (u / (1 - u)) ^ (1 - γ) := by
            rw [Real.div_rpow hr0 h1mr0.le, Real.div_rpow hu0.le h1mu0.le, hu_pow, h1mu_pow,
                div_div_div_cancel_right₀ (ne_of_gt hS0)]
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos h1mr0 _) hA0]
            linarith
          exact (Real.rpow_le_rpow_iff (div_nonneg hr0 h1mr0.le) (div_nonneg hu0.le h1mu0.le) h1mγ).mp hpow
        rw [div_le_div_iff₀ h1mr0 h1mu0] at hratio
        nlinarith
    have hprod : r₀ * (1 - u) ≤ (1 - r₀) * u := by nlinarith
    have hpow := Real.rpow_le_rpow (mul_nonneg hr0 h1mu0.le) hprod hγ0.le
    rw [Real.mul_rpow hr0 h1mu0.le, Real.mul_rpow h1mr0.le hu0.le] at hpow
    unfold num; linarith
  have hnum_le_denom : num ≤ denom := by
    have hdiff : denom - num = p₀ ^ γ * (1 - u) ^ γ - (1 - p₀) ^ γ * u ^ γ := by
      unfold denom num A₀ B₀; ring
    suffices h : 0 ≤ denom - num by linarith
    rw [hdiff]
    have hu_le_p : u ≤ p₀ := by
      rcases eq_or_lt_of_le h1mp0 with h1mp0' | h1mp0'
      · have hp1' : p₀ = 1 := by linarith
        linarith
      · have ham1 := rpow_weighted_am_gm hr0 hp0.le hγ0 hγ1
        have ham2 := rpow_weighted_am_gm h1mr0.le h1mp0 hγ0 hγ1
        have hsum1 : r₀ ^ γ * p₀ ^ (1 - γ) + (1 - r₀) ^ γ * (1 - p₀) ^ (1 - γ) ≤ 1 := by linarith
        have hBA : B₀ * (1 - p₀) ^ (1 - γ) ≤ A₀ * p₀ ^ (1 - γ) := by
          unfold A₀ B₀
          have hp1' : p₀ ^ γ * p₀ ^ (1 - γ) = p₀ := by
            rw [← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one]
          have h1p1 : (1 - p₀) ^ γ * (1 - p₀) ^ (1 - γ) = 1 - p₀ := by
            rw [← Real.rpow_add h1mp0', add_sub_cancel, Real.rpow_one]
          nlinarith
        have hratio : u / (1 - u) ≤ p₀ / (1 - p₀) := by
          have hpow : (u / (1 - u)) ^ (1 - γ) ≤ (p₀ / (1 - p₀)) ^ (1 - γ) := by
            rw [Real.div_rpow hu0.le h1mu0.le, Real.div_rpow hp0.le h1mp0, hu_pow, h1mu_pow,
                div_div_div_cancel_right₀ (ne_of_gt hS0)]
            rw [div_le_div_iff₀ hA0 (Real.rpow_pos_of_pos h1mp0' _)]
            linarith
          exact (Real.rpow_le_rpow_iff (div_nonneg hu0.le h1mu0.le) (div_nonneg hp0.le h1mp0) h1mγ).mp hpow
        have hprod' : (1 - p₀) * u ≤ p₀ * (1 - u) := by
          rw [div_le_div_iff₀ h1mu0 h1mp0'] at hratio
          rwa [mul_comm] at hratio
        linarith
    have hprod : (1 - p₀) * u ≤ p₀ * (1 - u) := by
      have : u * (1 - p₀) + u * p₀ ≤ p₀ * (1 - u) + u * p₀ := by linarith
      linarith
    have hpow := Real.rpow_le_rpow (mul_nonneg h1mp0 hu0.le) hprod hγ0.le
    rw [Real.mul_rpow h1mp0 hu0.le, Real.mul_rpow hp0.le h1mu0.le] at hpow
    linarith
  set qStar := num / denom
  have hq0 : 0 ≤ qStar := div_nonneg hnum_nonneg hdenom0.le
  have hq1 : qStar ≤ 1 := (div_le_one hdenom0).mpr hnum_le_denom
  -- Build `PStar` with `PStar.pmf false = qStar`, `PStar.pmf true = 1 - qStar`
  set PStar : ProbDist Bool := ProbDist.bernoulli (1 - qStar) (by linarith) (by linarith)
  have hPStar_eq : gallagerE0 W ρ PStar = -(1 + ρ) * log2 (D₀ / S) := by
    unfold gallagerE0 gallagerZ
    have hpf : PStar.pmf false = qStar := by simp [PStar, ProbDist.bernoulli]
    have hpt : PStar.pmf true = 1 - qStar := by simp [PStar, ProbDist.bernoulli]
    simp only [Fintype.sum_bool, W, dmc2x2, hpf, hpt]
    -- Compute `x₀* = (D₀ / S) * u^γ` and `x₁* = (D₀ / S) * (1 - u)^γ`
    have hx0_val : (1 - qStar) * r₀ ^ γ + qStar * p₀ ^ γ = (D₀ / S) * u ^ γ := by
      have h1 : (1 - qStar) * r₀ ^ γ + qStar * p₀ ^ γ = (D₀ * u ^ γ) / denom := by
        unfold qStar
        have : (1 - num / denom) * r₀ ^ γ + (num / denom) * p₀ ^ γ =
            ((denom - num) * r₀ ^ γ + num * p₀ ^ γ) / denom := by
          field_simp [ne_of_gt hdenom0]
        rw [this]
        congr 1
        unfold denom num A₀ B₀
        rw [hD0_eq1]
        unfold A₀ B₀
        ring
      have hdenom_eq : denom = S := by
        -- `denom = A₀ (1 - u)^γ + B₀ u^γ = S (1-u)^{1-γ} (1-u)^γ + S u^{1-γ} u^γ = S (1 - u + u) = S`
        have hAeq : A₀ = S * (1 - u) ^ (1 - γ) := by rw [h1mu_pow]; field_simp [ne_of_gt hS0]
        have hBeq : B₀ = S * u ^ (1 - γ) := by rw [hu_pow]; field_simp [ne_of_gt hS0]
        unfold denom
        rw [hAeq, hBeq, mul_assoc, mul_assoc, ← Real.rpow_add h1mu0, ← Real.rpow_add hu0]
        have : 1 - γ + γ = 1 := by ring
        rw [this, Real.rpow_one, Real.rpow_one]
        ring
      rw [h1, hdenom_eq]; ring
    have hx1_val : (1 - qStar) * (1 - r₀) ^ γ + qStar * (1 - p₀) ^ γ = (D₀ / S) * (1 - u) ^ γ := by
      have h1 : (1 - qStar) * (1 - r₀) ^ γ + qStar * (1 - p₀) ^ γ = (D₀ * (1 - u) ^ γ) / denom := by
        unfold qStar
        have : (1 - num / denom) * (1 - r₀) ^ γ + (num / denom) * (1 - p₀) ^ γ =
            ((denom - num) * (1 - r₀) ^ γ + num * (1 - p₀) ^ γ) / denom := by
          field_simp [ne_of_gt hdenom0]
        rw [this]
        congr 1
        unfold denom num A₀ B₀
        rw [hD0_eq1]
        unfold A₀ B₀
        ring
      have hdenom_eq : denom = S := by
        have hAeq : A₀ = S * (1 - u) ^ (1 - γ) := by rw [h1mu_pow]; field_simp [ne_of_gt hS0]
        have hBeq : B₀ = S * u ^ (1 - γ) := by rw [hu_pow]; field_simp [ne_of_gt hS0]
        unfold denom
        rw [hAeq, hBeq, mul_assoc, mul_assoc, ← Real.rpow_add h1mu0, ← Real.rpow_add hu0]
        have : 1 - γ + γ = 1 := by ring
        rw [this, Real.rpow_one, Real.rpow_one]
        ring
      rw [h1, hdenom_eq]; ring
    change -log2 (((1 - qStar) * (1 - r₀) ^ γ + qStar * (1 - p₀) ^ γ) ^ (1 + ρ) +
                  ((1 - qStar) * r₀ ^ γ + qStar * p₀ ^ γ) ^ (1 + ρ)) = _
    rw [hx0_val, hx1_val,
        Real.mul_rpow (div_nonneg hD0.le hS0.le) (Real.rpow_nonneg h1mu0.le _),
        Real.mul_rpow (div_nonneg hD0.le hS0.le) (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_mul h1mu0.le, ← Real.rpow_mul hu0.le]
    have hγmul : γ * (1 + ρ) = 1 := by unfold γ; field_simp [show 1 + ρ ≠ 0 by linarith]
    rw [hγmul, Real.rpow_one, Real.rpow_one, ← mul_add]
    have hu_sum : (1 - u) + u = 1 := by ring
    rw [hu_sum, mul_one, log2_rpow (div_pos hD0 hS0)]
    ring
  unfold AW
  apply le_antisymm
  · refine csSup_le ⟨gallagerE0 W ρ PStar, PStar, rfl⟩ ?_
    rintro v ⟨P, rfl⟩
    exact hupper P
  · rw [← hPStar_eq]
    refine le_csSup ⟨-(1 + ρ) * log2 (D₀ / S), ?_⟩ ⟨PStar, rfl⟩
    rintro v ⟨P, rfl⟩
    exact hupper P

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
