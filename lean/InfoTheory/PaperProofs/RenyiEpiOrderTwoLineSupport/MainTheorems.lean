import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Attainment
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Localization
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.EqualScales
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Theorems (Theorems 1, 2, and 3)

Formalizes Section III / Section VII of the paper:
- **Theorem 1 (`thm:main`, Extremizers)**:
  - Existence and uniqueness of the symmetric decreasing unit-norm i.i.d. maximizer `u` of `J`
  - Part (i): `c*(2, 1) = 1 / (2 j²)`
  - Part (ii): Characterization of all minimizing pairs `(f, g)` as common dilations and independent
    translations of `(u, u)` (using cited Burchard's equality theorem [Burchard 1996, Thm. 1])
  - Part (iii): Characterization of all i.i.d. maximizers of `J(f) / ‖f‖₂²`
  - Part (iv): `u` is continuous, has `radius u ≤ 0.73`, is strictly decreasing on `[0, radius u]`,
    satisfies eq. (6), and lies within `L²` distance `1.4 × 10⁻⁴⁶` of `v`.
- **Theorem 2 (`thm:digits`, Value)**:
  - Analytic reduction `0 ≤ j - J(v) ≤ 4 L ε² / 0.42 < 1.9 × 10⁻⁹³` and
    `1 / (2 (J(v) + 4 L ε² / 0.42)²) ≤ c*(2, 1) ≤ 1 / (2 J(v)²)`.
- **Theorem 3 (`thm:iter`, Iteration & Local Uniqueness)**:
  - Part (a): Threshold existence via IVT, unique maximizer of `⟨T_q, z⟩`, symmetric decreasing,
    and fixed point `Ψ(u) = u`.
  - Part (b): Contraction `‖q' - u‖ ≤ (1/5) ‖q - u‖` for `‖q - u‖ ≤ 10⁻³`, geometric decay
    `‖q_n - u‖ ≤ 5⁻ⁿ ‖q_0 - u‖`, and `lim_n 1 / (2 J(q_n)²) = c*(2, 1)`.
  - Part (c): Local uniqueness of even unit-norm Euler–Lagrange solutions in `I` within `10⁻³` of `u`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- **Cited Burchard Equality Theorem** (`Burchard [1996], Thm. 1`, Lemma 4 in the paper):
In dimension one, if densities `f, g ∈ L²(ℝ)` have symmetric decreasing rearrangements equal to
a strictly decreasing compactly supported density `u` (with `u * u` strictly decreasing on `[0, 2ρ)`)
and attain equality in Riesz's rearrangement inequality `‖f * g‖₂² = ‖u * u‖₂²`, then `f` and `g`
are translates of `u` a.e. -/
structure BurchardEquality (riesz : RieszRearrangement) : Prop where
  eq_implies_translates :
    ∀ {f g u : ℝ → ℝ},
      IsDensity f → HasFiniteL2 f →
      IsDensity g → HasFiniteL2 g →
      IsDensity u → HasFiniteL2 u → IsSymmDecr u → Continuous u →
      0 < radius u → BddAbove {x : ℝ | 0 ≤ x ∧ 0 < u x} →
      (∀ x y, 0 ≤ x → x < y → y < 2 * radius u → conv u u y < conv u u x) →
      riesz.rearr f =ᵐ[volume] u →
      riesz.rearr g =ᵐ[volume] u →
      l2Sq (conv f g) = l2Sq (conv u u) →
      (∃ a : ℝ, f =ᵐ[volume] translate a u) ∧ (∃ b : ℝ, g =ᵐ[volume] translate b u)

/-- Helper: `l2Norm (f - g) = 0` implies `f =ᵐ[volume] g`. -/
lemma ae_eq_of_l2Norm_sub_eq_zero {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g)
    (h0 : l2Norm (fun x => f x - g x) = 0) : f =ᵐ[volume] g := by
  have hsq0 : l2Sq (fun x => f x - g x) = 0 := by
    have := congrArg (· ^ 2) h0
    rw [zero_pow (by norm_num), l2Norm, Real.sq_sqrt (l2Sq_nonneg _)] at this
    exact this
  have hdiff_l2 : HasFiniteL2 (fun x => f x - g x) := hasFiniteL2_fun_sub hf hg
  have hae : (fun x => (f x - g x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff_l2.integrable_sq).mp hsq0
  filter_upwards [hae] with x hx
  have : f x - g x = 0 := sq_eq_zero_iff.mp hx
  linarith

/-- Helper: for any density `u` with `‖u‖₂ = 1`, `radius u ≥ 1 / 2`. -/
lemma half_le_radius_of_unit_l2 {u : ℝ → ℝ} (hu : IsDensity u) (hu2 : HasFiniteL2 u)
    (hu_sd : IsSymmDecrOffZero u) (hu_sq : l2Sq u = 1)
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < u x}) :
    1 / 2 ≤ radius u := by
  set ρ := radius u
  have hρ_nn : 0 ≤ ρ := by
    unfold ρ radius
    by_cases hne : ({x : ℝ | 0 ≤ x ∧ 0 < u x}).Nonempty
    · rcases hne with ⟨x, hx⟩; exact hx.1.trans (le_csSup hbdd hx)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hu_zero : ∀ x, ρ < |x| → u x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < u x := lt_of_le_of_ne (hu.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < u |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rwa [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hu_sd.1 x]; exact hpos
    have hle : |x| ≤ ρ := le_csSup hbdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  have hIcc_fin : volume (Icc (-ρ) ρ) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hind2 : HasFiniteL2 ((Icc (-ρ) ρ).indicator (fun _ : ℝ => (1 : ℝ))) :=
    hasFiniteL2_indicator_one measurableSet_Icc hIcc_fin
  have hcs := l2Inner_le_mul_l2Norm hind2 hu2
  have hinner : l2Inner ((Icc (-ρ) ρ).indicator (fun _ : ℝ => (1 : ℝ))) u = 1 := by
    unfold l2Inner
    have heq : (fun x => (Icc (-ρ) ρ).indicator (fun _ : ℝ => (1 : ℝ)) x * u x) = u := by
      ext x
      by_cases hx : x ∈ Icc (-ρ) ρ
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
        have hgt : ρ < |x| := by
          rw [Set.mem_Icc, not_and_or] at hx
          rcases hx with h1 | h2
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
        exact (hu_zero x hgt).symm
    rw [heq]; exact hu.2.2.2
  have hind_sq : l2Sq ((Icc (-ρ) ρ).indicator (fun _ : ℝ => (1 : ℝ))) = 2 * ρ := by
    unfold l2Sq
    have hsq : (fun x => ((Icc (-ρ) ρ).indicator (fun _ : ℝ => (1 : ℝ)) x) ^ 2) =
        (Icc (-ρ) ρ).indicator (fun _ : ℝ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Icc (-ρ) ρ <;> simp [hx]
    rw [hsq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hinner, abs_one] at hcs
  have hu_norm : l2Norm u = 1 := by unfold l2Norm; rw [hu_sq, Real.sqrt_one]
  rw [hu_norm, mul_one] at hcs
  unfold l2Norm at hcs
  rw [hind_sq] at hcs
  have hsq1 : (1 : ℝ) ≤ 2 * ρ := by
    have := mul_self_le_mul_self (by norm_num) hcs
    rwa [one_mul, Real.mul_self_sqrt (by linarith)] at this
  linarith

private lemma M_ge_of_Phi_le {e j M : ℝ} (he0 : 0 ≤ e) (he_lt : e < 1 / 40)
    (hj_pos : 0 < j) (hM_pos : 0 < M)
    (hphi_le : 1 / (M ^ 2 * ((1 + e)⁻¹ ^ 2 + (1 - e)⁻¹ ^ 2)) ≤ 1 / (2 * j ^ 2)) :
    j * (1 - (3 / 2) * e ^ 2) ≤ M := by
  have hU'_pos : 0 < 1 + e := by linarith
  have hV'_pos : 0 < 1 - e := by linarith
  have h1me2_pos : 0 < 1 - e ^ 2 := by nlinarith
  have hinv_sum : ((1 + e)⁻¹ ^ 2 + (1 - e)⁻¹ ^ 2) = 2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2 := by
    field_simp [hU'_pos.ne', hV'_pos.ne', h1me2_pos.ne']; ring
  rw [hinv_sum] at hphi_le
  have hden1 : 0 < M ^ 2 * (2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2) := by positivity
  have hden2 : 0 < 2 * j ^ 2 := by positivity
  rw [one_div_le_one_div hden1 hden2] at hphi_le
  have hM2 : j ^ 2 * (1 - e ^ 2) ^ 2 ≤ M ^ 2 * (1 + e ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hphi_le (sq_nonneg (1 - e ^ 2))
    have hsimp : M ^ 2 * (2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2) * (1 - e ^ 2) ^ 2 =
        2 * M ^ 2 * (1 + e ^ 2) := by field_simp [h1me2_pos.ne']
    linarith
  have hpoly : (1 - 3 / 2 * e ^ 2) ^ 2 * (1 + e ^ 2) ≤ (1 - e ^ 2) ^ 2 := by
    have hdiff : (1 - e ^ 2) ^ 2 - (1 - 3 / 2 * e ^ 2) ^ 2 * (1 + e ^ 2) =
        e ^ 4 * (7 / 4 - 9 / 4 * e ^ 2) := by ring
    have : 0 ≤ e ^ 4 * (7 / 4 - 9 / 4 * e ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hsq_le : (j * (1 - 3 / 2 * e ^ 2)) ^ 2 ≤ M ^ 2 := by
    have h1 : (j * (1 - 3 / 2 * e ^ 2)) ^ 2 * (1 + e ^ 2) ≤ M ^ 2 * (1 + e ^ 2) := by
      have : (j * (1 - 3 / 2 * e ^ 2)) ^ 2 * (1 + e ^ 2) =
          j ^ 2 * ((1 - 3 / 2 * e ^ 2) ^ 2 * (1 + e ^ 2)) := by ring
      rw [this]; nlinarith [sq_nonneg j]
    nlinarith [show 0 < 1 + e ^ 2 by positivity]
  nlinarith only [hsq_le, hM_pos]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2000 in
/-- **Theorem 1 (`thm:main`, parts (i)–(iv), plus uniqueness of `u`)**:
Given the two cited published theorems (`RieszRearrangement`, `BurchardEquality`) and the two
finite exact-rational/interval certificates (`TrialCertificate`, `ImbalanceBoxCover`):
There exists a unique continuous symmetric decreasing density `u` with `‖u‖₂ = 1` and `J(u) = jConst`,
satisfying:
- (i) `cStar = 1 / (2 * jConst ^ 2)`
- (ii) Minimizing pairs `(f, g)` of `Phi` are precisely common dilations and independent translations of `(u, u)`
- (iii) Maximizers of `J(f) / ‖f‖₂²` are precisely dilations and translations of `u`
- (iv) `u` is continuous, `radius u ≤ 0.73`, `u` is strictly decreasing on `[0, radius u]`,
       satisfies eq. (6), and `‖u - v‖ < 1.4 × 10⁻⁴⁶`. -/
theorem theorem1_main
    (cert : TrialCertificate) (cover : ImbalanceBoxCover)
    (riesz : RieszRearrangement) (burch : BurchardEquality riesz) :
    ∃ u : ℝ → ℝ,
      -- Existence & properties of `u` (including part (iv))
      IsDensity u ∧ HasFiniteL2 u ∧ IsSymmDecr u ∧ Continuous u ∧
      l2Sq u = 1 ∧ J u = jConst ∧
      radius u ≤ 73 / 100 ∧
      (∀ x y, 0 ≤ x → x < y → y ≤ radius u → u y < u x) ∧
      (∀ x, u x = max 0 (2 * tripleConv u x / jConst - 1)) ∧
      l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ) ∧
      -- Uniqueness among symmetric decreasing unit-norm maximizers
      (∀ u', IsDensity u' → HasFiniteL2 u' → IsSymmDecr u' → Continuous u' →
        l2Sq u' = 1 → J u' = jConst →
        (∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u') →
        u' = u) ∧
      -- Part (i): `c*(2, 1) = 1 / (2 j²)`
      cStar = 1 / (2 * jConst ^ 2) ∧
      -- Part (ii): Characterization of all minimizing pairs
      (∀ f g : ℝ → ℝ, IsDensity f → HasFiniteL2 f → IsDensity g → HasFiniteL2 g →
        (Phi f g = cStar ↔
          ∃ s a b : ℝ, 0 < s ∧ f =ᵐ[volume] translate a (dilate s u) ∧
            g =ᵐ[volume] translate b (dilate s u))) ∧
      -- Part (iii): Characterization of all i.i.d. maximizers
      (∀ f : ℝ → ℝ, IsDensity f → HasFiniteL2 f →
        (J f / l2Sq f = jConst ↔
          ∃ s a : ℝ, 0 < s ∧ f =ᵐ[volume] translate a (dilate s u))) := by
  -- 1. Obtain continuous symmetric decreasing i.i.d. maximizer `u` from Lemma 1(c)
  obtain ⟨u, hu_dens, hu_l2, hu_sd, hu_cont, hu_supp_k, hu_sq, hu_J, hu_max, hu_EL⟩ :=
    lemma1_c_attainment riesz
  have hj_ge : J cert.v ≤ jConst := by
    rw [← hu_J]
    have := hu_max cert.v cert.v_density cert.v_l2 (by rw [cert.v_l2Sq]; norm_num)
    rwa [cert.v_l2Sq, div_one] at this
  -- 2. Localize `u` using Lemma 9(ii)
  obtain ⟨hu_073, hu_I, hu_loc⟩ := lemma9_local_iid cert hu_dens hu_l2 hu_sd hu_sq hu_max hu_EL
  -- 3. `tripleConv v` is symmetric decreasing (from `conv_isSymmDecr`)
  have hv_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < cert.v x} := by
    refine ⟨cert.r, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have := cert.v_supp x (by rwa [abs_of_nonneg hx.1])
    linarith [hx.2]
  have hvv_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < conv cert.v cert.v x} := by
    refine ⟨2 * cert.r, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have h0 : conv cert.v cert.v x = 0 := by
      unfold conv; apply integral_eq_zero_of_ae
      refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : cert.r < |y|
      · simp [cert.v_supp y hy]
      · push Not at hy
        have htri : |x| ≤ |y| + |x - y| := by
          have := abs_add_le y (x - y); simpa [add_sub_cancel] using this
        rw [abs_of_nonneg hx.1] at htri
        simp [cert.v_supp (x - y) (by linarith)]
    linarith [hx.2]
  have hTv_sd : IsSymmDecr (tripleConv cert.v) := by
    have hvv_sd := conv_isSymmDecr cert.v_density.2.1 cert.v_symmDecr cert.v_l2 hv_bdd
      cert.v_density.2.1 cert.v_symmDecr cert.v_l2 hv_bdd
    have hvv_nn : ∀ x, 0 ≤ conv cert.v cert.v x :=
      fun x => integral_nonneg fun y => mul_nonneg (cert.v_density.2.1 y) (cert.v_density.2.1 (x - y))
    have hvv_l2 : HasFiniteL2 (conv cert.v cert.v) := hasFiniteL2_conv cert.v_density.2.2.1 cert.v_l2
    exact conv_isSymmDecr hvv_nn hvv_sd hvv_l2 hvv_bdd cert.v_density.2.1 cert.v_symmDecr cert.v_l2 hv_bdd
  -- 4. Proposition 1: `‖u - v‖ < 1.4 × 10⁻⁴⁶` and `J(v) ≤ jConst < J(v) + 1.9 × 10⁻⁹³ < 0.724`
  obtain ⟨hu_dist, _, hj_ub1, hj_ub2⟩ :=
    prop1_iid_bounds cert hu_dens hu_l2 hu_sq hu_sd.1 hu_I hu_J hj_ge hu_loc hTv_sd
  have hj_pos : 0 < jConst := by linarith [cert.Jv_gt]
  have hj_lt : jConst < 724 / 1000 := by
    have h19 : (19 / 10 : ℝ) * (10 : ℝ) ^ (-93 : ℤ) < 1 / 100000 := by
      have hpow : (10 : ℝ) ^ (-93 : ℤ) ≤ (10 : ℝ) ^ (-6 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      calc (19 / 10 : ℝ) * (10 : ℝ) ^ (-93 : ℤ)
          ≤ (19 / 10 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) :=
            mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ < 1 / 100000 := by norm_num
    linarith [cert.Jv_lt]
  -- 5. Radius bounds and strict monotonicity on `[0, radius u]`
  have hu_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < u x} := by
    refine ⟨73 / 100, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have := hu_073 x (by rwa [abs_of_nonneg hx.1])
    linarith [hx.2]
  have hρ_le : radius u ≤ 73 / 100 := by
    unfold radius
    by_cases hne : ({x : ℝ | 0 ≤ x ∧ 0 < u x}).Nonempty
    · exact csSup_le hne (fun x hx => by
        by_contra hgt; push Not at hgt
        have := hu_073 x (by rwa [abs_of_nonneg hx.1]); linarith [hx.2])
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
  have hρ_ge : 1 / 2 ≤ radius u := half_le_radius_of_unit_l2 hu_dens hu_l2 hu_sd.offZero hu_sq hu_bdd
  have hρ_pos : 0 < radius u := by linarith
  obtain ⟨_, _, huu_strict⟩ := lemma3_conv_strict_decr hu_dens hu_l2 hu_sd.offZero hρ_pos hu_bdd
  obtain ⟨_, _, hTu_strict⟩ := lemma3_tripleConv_strict_decr hu_dens hu_l2 hu_sd.offZero hρ_pos hu_bdd
  have hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x) := by
    intro x
    have h := hu_EL x
    rw [hu_J] at h
    have hge : 2 * tripleConv u x / jConst - 1 ≤ u x := h ▸ le_max_right _ _
    have h1 : 2 * tripleConv u x / jConst ≤ 1 + u x := by linarith
    have h2 : 2 * tripleConv u x ≤ (1 + u x) * jConst := (div_le_iff₀ hj_pos).mp h1
    linarith
  have hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x) := by
    intro x hpos
    have h := hu_EL x
    rw [hu_J] at h
    have hpos_arg : 0 < 2 * tripleConv u x / jConst - 1 := by
      by_contra hle; push Not at hle
      rw [max_eq_left hle] at h; linarith
    rw [max_eq_right hpos_arg.le] at h
    have h1 : 2 * tripleConv u x / jConst = 1 + u x := by linarith
    have h2 : 2 * tripleConv u x = (1 + u x) * jConst := (div_eq_iff hj_pos.ne').mp h1
    linarith
  have hu_strict : ∀ x y, 0 ≤ x → x < y → y ≤ radius u → u y < u x := by
    intro x y hx hxy hy
    -- Since `x < y ≤ radius u`, `0 < u x`!
    have hux_pos : 0 < u x := by
      have hne : ({z : ℝ | 0 ≤ z ∧ 0 < u z}).Nonempty := by
        by_contra h
        have h0 : radius u = 0 := by unfold radius; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
        linarith
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hne (hxy.trans_le hy)
      exact hz.2.trans_le (hu_sd.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hz.1) hxz.le)
    have hTx := hu_EL_eq x hux_pos
    by_cases huy : 0 < u y
    · have hTy := hu_EL_eq y huy
      have hT_lt : tripleConv u y < tripleConv u x := hTu_strict x y hx hxy (by linarith)
      have hmul : jConst / 2 * (1 + u y) < jConst / 2 * (1 + u x) := by linarith
      nlinarith only [hmul, hj_pos]
    · linarith [hu_dens.2.1 y]
  -- 6. Uniqueness of `u`
  have hu_uniq : ∀ u', IsDensity u' → HasFiniteL2 u' → IsSymmDecr u' → Continuous u' →
      l2Sq u' = 1 → J u' = jConst →
      (∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u') →
      u' = u := by
    intro u' hu'_dens hu'_l2 hu'_sd hu'_cont hu'_sq hu'_J hu'_max
    obtain ⟨_, _, hEL', _, _⟩ := lemma2_b_EL hu'_dens hu'_l2 hu'_sd.1 hu'_sq hu'_max
    have hEL'_all : ∀ x, u' x = max 0 (2 * tripleConv u' x / J u' - 1) := by
      have hcont_rhs : Continuous (fun x => max 0 (2 * tripleConv u' x / J u' - 1)) :=
        continuous_const.max (((continuous_const.mul
          (continuous_conv_of_hasFiniteL2 (hasFiniteL2_conv hu'_dens.2.2.1 hu'_l2) hu'_l2)).div_const (J u')).sub
            continuous_const)
      exact congr_fun ((Continuous.ae_eq_iff_eq volume hu'_cont hcont_rhs).mp hEL')
    obtain ⟨_, hu'_I, hu'_loc⟩ := lemma9_local_iid cert hu'_dens hu'_l2 hu'_sd hu'_sq hu'_max hEL'_all
    have h0 := prop1_iid_unique cert hu_dens hu_l2 hu_sq hu_sd.1 hu_I hu_J hj_ge hu_loc
      hu_EL_le hu_EL_eq hu'_dens hu'_l2 hu'_sq hu'_sd.1 hu'_I hu'_J hu'_loc hTv_sd
    have hae := ae_eq_of_l2Norm_sub_eq_zero hu'_l2 hu_l2 h0
    exact (Continuous.ae_eq_iff_eq volume hu'_cont hu_cont).mp hae
  -- 7. Key helper: any symmetric decreasing minimizing pair `(f, g)` equals `(dilate s u, dilate s u)` a.e.
  have hpair_symmDecr : ∀ {f g : ℝ → ℝ},
      IsDensity f → HasFiniteL2 f → IsSymmDecrOffZero f →
      IsDensity g → HasFiniteL2 g → IsSymmDecrOffZero g →
      (∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' → Phi f g ≤ Phi f' g') →
      ∃ s : ℝ, 0 < s ∧ f =ᵐ[volume] dilate s u ∧ g =ᵐ[volume] dilate s u := by
    intro f₀ g₀ hf₀ hf₀2 hf₀_sd hg₀ hg₀2 hg₀_sd hmin0
    -- Replace `(f₀, g₀)` with its continuous EL version `(f₁, g₁)` via Lemma 2(a)
    obtain ⟨hEL_f0, hEL_g0, hcont_f1, _, hcont_g1, _⟩ :=
      lemma2_a_EL hf₀ hf₀2 hf₀_sd.1 hg₀ hg₀2 hg₀_sd.1 hmin0
    set U₀ := l2Sq f₀; set V₀ := l2Sq g₀; set M₀ := l2Sq (conv f₀ g₀)
    set ω₀ := V₀ ^ 2 / (U₀ ^ 2 + V₀ ^ 2)
    let f₁ := fun x => (U₀ / ω₀) * max 0 (conv (conv f₀ g₀) g₀ x / M₀ - (1 - ω₀))
    let g₁ := fun x => (V₀ / (1 - ω₀)) * max 0 (conv (conv g₀ f₀) f₀ x / M₀ - ω₀)
    have hf₁_ae : f₀ =ᵐ[volume] f₁ := hEL_f0
    have hg₁_ae : g₀ =ᵐ[volume] g₁ := hEL_g0
    have hU₀_pos : 0 < U₀ := l2Sq_pos_of_isDensity hf₀ hf₀2
    have hV₀_pos : 0 < V₀ := l2Sq_pos_of_isDensity hg₀ hg₀2
    have hω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity
    have h1mω₀_pos : 0 < 1 - ω₀ := by dsimp [ω₀]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have hf₁_dens : IsDensity f₁ := by
      refine ⟨hcont_f1.aestronglyMeasurable,
              fun x => mul_nonneg (div_nonneg hU₀_pos.le hω₀_pos.le) (le_max_left _ _),
              hf₀.2.2.1.congr hf₁_ae, ?_⟩
      rw [← integral_congr_ae hf₁_ae]; exact hf₀.2.2.2
    have hg₁_dens : IsDensity g₁ := by
      refine ⟨hcont_g1.aestronglyMeasurable,
              fun x => mul_nonneg (div_nonneg hV₀_pos.le h1mω₀_pos.le) (le_max_left _ _),
              hg₀.2.2.1.congr hg₁_ae, ?_⟩
      rw [← integral_congr_ae hg₁_ae]; exact hg₀.2.2.2
    have hf₁_l2 : HasFiniteL2 f₁ := hf₀2.ae_eq hf₁_ae
    have hg₁_l2 : HasFiniteL2 g₁ := hg₀2.ae_eq hg₁_ae
    have hf₁_sd : IsSymmDecr f₁ := symmDecr_of_cont_ae_Ioi hf₀_sd.1 hf₀_sd.2 hcont_f1 hf₁_ae
    have hg₁_sd : IsSymmDecr g₁ := symmDecr_of_cont_ae_Ioi hg₀_sd.1 hg₀_sd.2 hcont_g1 hg₁_ae
    have hU₁_eq : l2Sq f₁ = U₀ := integral_congr_ae (hf₁_ae.symm.mono fun x hx => by dsimp only; rw [hx])
    have hV₁_eq : l2Sq g₁ = V₀ := integral_congr_ae (hg₁_ae.symm.mono fun x hx => by dsimp only; rw [hx])
    have hconv₁_eq : conv f₁ g₁ = conv f₀ g₀ := by
      ext x; unfold conv
      have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hg₁_ae.symm
      exact integral_congr_ae (hf₁_ae.symm.mp (hgsub.mono fun y hy1 hy2 => by
        simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
    have hPhi₁_eq : Phi f₁ g₁ = Phi f₀ g₀ := by unfold Phi; rw [hU₁_eq, hV₁_eq, hconv₁_eq]
    have hmin₁ : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
        Phi f₁ g₁ ≤ Phi f' g' := fun f' g' hf' hf2' hg' hg2' => hPhi₁_eq ▸ hmin0 f' g' hf' hf2' hg' hg2'
    -- Helper for ordered pair `(p, q)` with `l2Sq p ≥ l2Sq q` and continuous EL
    have hordered : ∀ {p q : ℝ → ℝ},
        IsDensity p → HasFiniteL2 p → IsSymmDecr p → Continuous p →
        IsDensity q → HasFiniteL2 q → IsSymmDecr q → Continuous q →
        l2Sq q ≤ l2Sq p →
        (∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' → Phi p q ≤ Phi f' g') →
        ∃ s : ℝ, 0 < s ∧ p =ᵐ[volume] dilate s u ∧ q =ᵐ[volume] dilate s u := by
      intro p q hp hp2 hp_sd hp_cont hq hq2 hq_sd hq_cont hqp hminp
      set s := (l2Sq p + l2Sq q) / 2
      have hp_pos : 0 < l2Sq p := l2Sq_pos_of_isDensity hp hp2
      have hq_pos : 0 < l2Sq q := l2Sq_pos_of_isDensity hq hq2
      have hs_pos : 0 < s := by dsimp [s]; linarith
      set p' := dilate s⁻¹ p
      set q' := dilate s⁻¹ q
      set e := (l2Sq p - l2Sq q) / (l2Sq p + l2Sq q)
      have he0 : 0 ≤ e := div_nonneg (by linarith) (by linarith)
      have hp'_dens : IsDensity p' := isDensity_dilate (inv_pos.mpr hs_pos) hp
      have hq'_dens : IsDensity q' := isDensity_dilate (inv_pos.mpr hs_pos) hq
      have hp'_l2 : HasFiniteL2 p' := hasFiniteL2_dilate (inv_pos.mpr hs_pos) hp2
      have hq'_l2 : HasFiniteL2 q' := hasFiniteL2_dilate (inv_pos.mpr hs_pos) hq2
      have hp'_sd : IsSymmDecr p' := by
        refine ⟨fun x => by unfold p' dilate; rw [mul_neg, hp_sd.1], fun x hx y hy hxy => ?_⟩
        unfold p' dilate
        exact mul_le_mul_of_nonneg_left
          (hp_sd.2 (Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hs_pos.le) (Set.mem_Ici.mp hx)))
                   (Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hs_pos.le) (Set.mem_Ici.mp hy)))
                   (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hs_pos.le)))
          (inv_nonneg.mpr hs_pos.le)
      have hq'_sd : IsSymmDecr q' := by
        refine ⟨fun x => by unfold q' dilate; rw [mul_neg, hq_sd.1], fun x hx y hy hxy => ?_⟩
        unfold q' dilate
        exact mul_le_mul_of_nonneg_left
          (hq_sd.2 (Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hs_pos.le) (Set.mem_Ici.mp hx)))
                   (Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hs_pos.le) (Set.mem_Ici.mp hy)))
                   (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hs_pos.le)))
          (inv_nonneg.mpr hs_pos.le)
      have hp'_cont : Continuous p' :=
        continuous_const.mul (hp_cont.comp (continuous_const.mul continuous_id))
      have hq'_cont : Continuous q' :=
        continuous_const.mul (hq_cont.comp (continuous_const.mul continuous_id))
      have hp'_sq : l2Sq p' = 1 + e := by
        rw [l2Sq_dilate (inv_pos.mpr hs_pos)]; dsimp [s, e]; field_simp [(show l2Sq p + l2Sq q ≠ 0 by linarith)]; ring
      have hq'_sq : l2Sq q' = 1 - e := by
        rw [l2Sq_dilate (inv_pos.mpr hs_pos)]; dsimp [s, e]; field_simp [(show l2Sq p + l2Sq q ≠ 0 by linarith)]; ring
      have hminp' : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
          Phi p' q' ≤ Phi f' g' := fun f' g' hf' hf2' hg' hg2' => by
        rw [Phi_dilate (inv_pos.mpr hs_pos) p q]; exact hminp f' g' hf' hf2' hg' hg2'
      obtain ⟨hEL_p', hEL_q', hcp', _, hcq', _⟩ :=
        lemma2_a_EL hp'_dens hp'_l2 hp'_sd.1 hq'_dens hq'_l2 hq'_sd.1 hminp'
      rw [hp'_sq, hq'_sq] at hEL_p' hEL_q' hcp' hcq'
      have hEL_p'_all : ∀ x, p' x = ((1 + e) / omega_e e) *
          max 0 (conv (conv p' q') q' x / l2Sq (conv p' q') - (1 - omega_e e)) :=
        congr_fun ((Continuous.ae_eq_iff_eq volume hp'_cont hcp').mp hEL_p')
      have hEL_q'_all : ∀ x, q' x = ((1 - e) / (1 - omega_e e)) *
          max 0 (conv (conv q' p') p' x / l2Sq (conv p' q') - omega_e e) :=
        congr_fun ((Continuous.ae_eq_iff_eq volume hq'_cont hcq').mp hEL_q')
      obtain ⟨he_lt, _, _, hF_supp, hG_supp, hF_v, hG_v⟩ :=
        lemma9_local_pair cert cover he0 hp'_dens hp'_l2 hp'_sd hq'_dens hq'_l2 hq'_sd
          hp'_sq hq'_sq hminp' hEL_p'_all hEL_q'_all
      -- `‖F - u‖ ≤ ‖F - v‖ + ‖u - v‖ < 0.095`
      have hU'_pos : 0 < 1 + e := by linarith
      have hV'_pos : 0 < 1 - e := by linarith
      have ha_le : l2Norm (fun x => dilate (1 + e)⁻¹ p' x - u x) ≤ 95 / 1000 := by
        have htri : l2Norm (fun x => dilate (1 + e)⁻¹ p' x - u x) ≤
            l2Norm (fun x => dilate (1 + e)⁻¹ p' x - cert.v x) + l2Norm (fun x => u x - cert.v x) := by
          have heq : (fun x => dilate (1 + e)⁻¹ p' x - u x) =
              fun x => (dilate (1 + e)⁻¹ p' x - cert.v x) - (u x - cert.v x) := by ext x; ring
          rw [heq]
          exact l2Norm_sub_le (hasFiniteL2_fun_sub (hasFiniteL2_dilate (inv_pos.mpr hU'_pos) hp'_l2) cert.v_l2)
            (hasFiniteL2_fun_sub hu_l2 cert.v_l2)
        have h14 : (14 / 10 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) < 5 / 1000 := by
          have : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have h4 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
          linarith
        rw [one_div] at hF_v
        linarith
      have hb_le : l2Norm (fun x => dilate (1 - e)⁻¹ q' x - u x) ≤ 95 / 1000 := by
        have htri : l2Norm (fun x => dilate (1 - e)⁻¹ q' x - u x) ≤
            l2Norm (fun x => dilate (1 - e)⁻¹ q' x - cert.v x) + l2Norm (fun x => u x - cert.v x) := by
          have heq : (fun x => dilate (1 - e)⁻¹ q' x - u x) =
              fun x => (dilate (1 - e)⁻¹ q' x - cert.v x) - (u x - cert.v x) := by ext x; ring
          rw [heq]
          exact l2Norm_sub_le (hasFiniteL2_fun_sub (hasFiniteL2_dilate (inv_pos.mpr hV'_pos) hq'_l2) cert.v_l2)
            (hasFiniteL2_fun_sub hu_l2 cert.v_l2)
        have h14 : (14 / 10 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) < 5 / 1000 := by
          have : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have h4 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
          linarith
        rw [one_div] at hG_v
        linarith
      -- Compare `Phi p' q' ≤ Phi u u = 1 / (2 j²)` to get `M ≥ j (1 - 1.5 e²)`
      have hM_ge : jConst * (1 - (3 / 2) * e ^ 2) ≤ l2Sq (conv p' q') := by
        have hphi_le := hminp' u u hu_dens hu_l2 hu_dens hu_l2
        rw [Phi_self, hu_sq, div_one, hu_J] at hphi_le
        unfold Phi at hphi_le
        rw [hp'_sq, hq'_sq] at hphi_le
        exact M_ge_of_Phi_le he0 he_lt hj_pos (l2Sq_conv_pos_of_isDensity hp'_dens hq'_dens hq'_l2) hphi_le
      rw [one_div] at hF_supp hG_supp
      obtain ⟨he0_eq, hF_u, hG_u⟩ :=
        prop2_equal_scales cert hu_dens hu_l2 hu_sq hu_sd.1 hu_I hu_J hj_ge hj_lt hu_dist
          hu_EL_le hu_EL_eq
          he0 he_lt hp'_dens hp'_l2 hp'_sd.1 hp'_sq hq'_dens hq'_l2 hq'_sd.1 hq'_sq
          hF_supp hG_supp ha_le hb_le hM_ge
      rw [he0_eq] at hF_u hG_u
      simp only [add_zero, sub_zero, inv_one] at hF_u hG_u
      have hdil1_p : dilate 1 p' = p' := by ext x; unfold dilate; simp
      have hdil1_q : dilate 1 q' = q' := by ext x; unfold dilate; simp
      rw [hdil1_p] at hF_u; rw [hdil1_q] at hG_u
      have hp'_ae : p' =ᵐ[volume] u := ae_eq_of_l2Norm_sub_eq_zero hp'_l2 hu_l2 hF_u
      have hq'_ae : q' =ᵐ[volume] u := ae_eq_of_l2Norm_sub_eq_zero hq'_l2 hu_l2 hG_u
      have hp'_eq : p' = u := (Continuous.ae_eq_iff_eq volume hp'_cont hu_cont).mp hp'_ae
      have hq'_eq : q' = u := (Continuous.ae_eq_iff_eq volume hq'_cont hu_cont).mp hq'_ae
      refine ⟨s, hs_pos, ?_, ?_⟩
      · refine Filter.Eventually.of_forall fun x => ?_
        have hx := congr_fun hp'_eq (s * x)
        unfold p' dilate at hx
        unfold dilate
        rw [inv_mul_cancel_left₀ hs_pos.ne'] at hx
        have := congrArg (s * ·) hx
        rwa [mul_inv_cancel_left₀ hs_pos.ne'] at this
      · refine Filter.Eventually.of_forall fun x => ?_
        have hx := congr_fun hq'_eq (s * x)
        unfold q' dilate at hx
        unfold dilate
        rw [inv_mul_cancel_left₀ hs_pos.ne'] at hx
        have := congrArg (s * ·) hx
        rwa [mul_inv_cancel_left₀ hs_pos.ne'] at this
    rcases le_total (l2Sq g₁) (l2Sq f₁) with hgf | hfg
    · obtain ⟨s, hs, hf1, hg1⟩ := hordered hf₁_dens hf₁_l2 hf₁_sd hcont_f1 hg₁_dens hg₁_l2 hg₁_sd hcont_g1 hgf hmin₁
      exact ⟨s, hs, hf₁_ae.trans hf1, hg₁_ae.trans hg1⟩
    · have hmin₁_swap : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
          Phi g₁ f₁ ≤ Phi f' g' := fun f' g' hf' hf2' hg' hg2' => by
        rw [Phi_comm g₁ f₁]; exact hmin₁ f' g' hf' hf2' hg' hg2'
      obtain ⟨s, hs, hg1, hf1⟩ := hordered hg₁_dens hg₁_l2 hg₁_sd hcont_g1 hf₁_dens hf₁_l2 hf₁_sd hcont_f1 hfg hmin₁_swap
      exact ⟨s, hs, hf₁_ae.trans hf1, hg₁_ae.trans hg1⟩
  -- 8. Part (i): `cStar = 1 / (2 * jConst ^ 2)`
  have hcStar_eq : cStar = 1 / (2 * jConst ^ 2) := by
    obtain ⟨f, g, hf, hf2, hf_sd, _, _, hg, hg2, hg_sd, _, _, hPhi_eq, hmin, _⟩ :=
      lemma1_b_attainment riesz
    obtain ⟨s, hs, hfs, hgs⟩ := hpair_symmDecr hf hf2 hf_sd.offZero hg hg2 hg_sd.offZero hmin
    have hPhi_u : Phi f g = Phi (dilate s u) (dilate s u) := by
      unfold Phi
      have h1 : l2Sq f = l2Sq (dilate s u) := integral_congr_ae (hfs.mono fun x hx => by dsimp only; rw [hx])
      have h2 : l2Sq g = l2Sq (dilate s u) := integral_congr_ae (hgs.mono fun x hx => by dsimp only; rw [hx])
      have h3 : conv f g = conv (dilate s u) (dilate s u) := by
        ext x; unfold conv
        have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hgs
        exact integral_congr_ae (hfs.mp (hgsub.mono fun y hy1 hy2 => by
          simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
      rw [h1, h2, h3]
    rw [← hPhi_eq, hPhi_u, Phi_dilate hs u u, Phi_self, hu_sq, div_one, hu_J]
  -- 9. Part (ii): Characterization of all minimizing pairs
  have hpart_ii : ∀ f g : ℝ → ℝ, IsDensity f → HasFiniteL2 f → IsDensity g → HasFiniteL2 g →
      (Phi f g = cStar ↔
        ∃ s a b : ℝ, 0 < s ∧ f =ᵐ[volume] translate a (dilate s u) ∧
          g =ᵐ[volume] translate b (dilate s u)) := by
    intro f g hf hf2 hg hg2
    constructor
    · intro hPhi_eq
      -- Rearrange `(f, g)` using Lemma 1(a)
      obtain ⟨hM_le, hPhi_rearr_le, _⟩ := lemma1_a_rearrangement riesz hf hf2 hg hg2
      have hmin_rearr : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
          Phi (riesz.rearr f) (riesz.rearr g) ≤ Phi f' g' := by
        intro f' g' hf' hf2' hg' hg2'
        have hle_cStar : cStar ≤ Phi f' g' := by
          obtain ⟨f₀, g₀, _, _, _, _, _, _, _, _, _, _, hPhi0, hmin0, _⟩ := lemma1_b_attainment riesz
          rw [← hPhi0]; exact hmin0 f' g' hf' hf2' hg' hg2'
        linarith
      obtain ⟨s, hs, hfr, hgr⟩ := hpair_symmDecr
        (riesz.rearr_density hf) (riesz.rearr_l2 hf2) (riesz.rearr_symmDecr hf)
        (riesz.rearr_density hg) (riesz.rearr_l2 hg2) (riesz.rearr_symmDecr hg) hmin_rearr
      -- Dilate by `s⁻¹`: `f' = dilate s⁻¹ f`, `g' = dilate s⁻¹ g` have `rearr f' = u`, `rearr g' = u` a.e.
      have hPhi_rearr_eq : Phi (riesz.rearr f) (riesz.rearr g) = Phi f g := by
        have hge : cStar ≤ Phi (riesz.rearr f) (riesz.rearr g) := by
          obtain ⟨f₀, g₀, _, _, _, _, _, _, _, _, _, _, hPhi0, hmin0, _⟩ := lemma1_b_attainment riesz
          rw [← hPhi0]; exact hmin0 _ _ (riesz.rearr_density hf) (riesz.rearr_l2 hf2)
            (riesz.rearr_density hg) (riesz.rearr_l2 hg2)
        linarith
      have hM_eq : l2Sq (conv f g) = l2Sq (conv (riesz.rearr f) (riesz.rearr g)) := by
        unfold Phi at hPhi_rearr_eq
        rw [riesz.rearr_l2Sq hf2, riesz.rearr_l2Sq hg2] at hPhi_rearr_eq
        have hU_pos := l2Sq_pos_of_isDensity hf hf2
        have hV_pos := l2Sq_pos_of_isDensity hg hg2
        have hM1 := l2Sq_conv_pos_of_isDensity hf hg hg2
        have hM2 := l2Sq_conv_pos_of_isDensity (riesz.rearr_density hf) (riesz.rearr_density hg) (riesz.rearr_l2 hg2)
        have hsum_pos : 0 < (l2Sq f)⁻¹ ^ 2 + (l2Sq g)⁻¹ ^ 2 := by positivity
        have hden_eq : l2Sq (conv (riesz.rearr f) (riesz.rearr g)) ^ 2 * ((l2Sq f)⁻¹ ^ 2 + (l2Sq g)⁻¹ ^ 2) =
            l2Sq (conv f g) ^ 2 * ((l2Sq f)⁻¹ ^ 2 + (l2Sq g)⁻¹ ^ 2) := by
          have := congrArg (·⁻¹) hPhi_rearr_eq
          simpa only [one_div, inv_inv] using this
        have hsq_eq : l2Sq (conv (riesz.rearr f) (riesz.rearr g)) ^ 2 = l2Sq (conv f g) ^ 2 :=
          mul_right_cancel₀ hsum_pos.ne' hden_eq
        nlinarith
      -- Apply `burch.eq_implies_translates` to `(f, g)` and `dilate s u`!
      have hdil_dens : IsDensity (dilate s u) := isDensity_dilate hs hu_dens
      have hdil_l2 : HasFiniteL2 (dilate s u) := hasFiniteL2_dilate hs hu_l2
      have hdil_sd : IsSymmDecr (dilate s u) := by
        refine ⟨fun x => by unfold dilate; rw [mul_neg, hu_sd.1], fun x hx y hy hxy => ?_⟩
        unfold dilate
        exact mul_le_mul_of_nonneg_left
          (hu_sd.2 (Set.mem_Ici.mpr (mul_nonneg hs.le (Set.mem_Ici.mp hx)))
                   (Set.mem_Ici.mpr (mul_nonneg hs.le (Set.mem_Ici.mp hy)))
                   (mul_le_mul_of_nonneg_left hxy hs.le)) hs.le
      have hdil_cont : Continuous (dilate s u) :=
        continuous_const.mul (hu_cont.comp (continuous_const.mul continuous_id))
      have hdil_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < dilate s u x} := by
        refine ⟨radius u / s, fun x hx => ?_⟩
        have hpos_ux : 0 < u (s * x) := by
          unfold dilate at hx; nlinarith [hx.2]
        have hle : s * x ≤ radius u := le_csSup hu_bdd ⟨mul_nonneg hs.le hx.1, hpos_ux⟩
        exact (le_div_iff₀ hs).mpr (by linarith)
      have hdil_rad : radius (dilate s u) = radius u / s := by
        apply le_antisymm
        · unfold radius
          by_cases hne : ({x : ℝ | 0 ≤ x ∧ 0 < dilate s u x}).Nonempty
          · exact csSup_le hne (fun x hx => by
              have hpos_ux : 0 < u (s * x) := by unfold dilate at hx; nlinarith [hx.2]
              exact (le_div_iff₀ hs).mpr (by linarith [le_csSup hu_bdd ⟨mul_nonneg hs.le hx.1, hpos_ux⟩]))
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact div_nonneg hρ_pos.le hs.le
        · rw [div_le_iff₀ hs]
          unfold radius
          have hne : ({y : ℝ | 0 ≤ y ∧ 0 < u y}).Nonempty := by
            by_contra h
            have h0 : radius u = 0 := by unfold radius; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
            linarith
          have hle_sup : sSup {y : ℝ | 0 ≤ y ∧ 0 < u y} ≤ radius (dilate s u) * s := by
            refine csSup_le hne (fun y hy => ?_)
            have hmem : y / s ∈ {x : ℝ | 0 ≤ x ∧ 0 < dilate s u x} := by
              refine ⟨div_nonneg hy.1 hs.le, ?_⟩
              unfold dilate; rw [mul_div_cancel₀ _ hs.ne']; exact mul_pos hs hy.2
            have hle_r : y / s ≤ radius (dilate s u) := le_csSup hdil_bdd hmem
            exact (div_le_iff₀ hs).mp hle_r
          exact hle_sup
      have hdil_rad_pos : 0 < radius (dilate s u) := by rw [hdil_rad]; positivity
      have hdil_strict : ∀ x y, 0 ≤ x → x < y → y < 2 * radius (dilate s u) →
          conv (dilate s u) (dilate s u) y < conv (dilate s u) (dilate s u) x :=
        (lemma3_conv_strict_decr hdil_dens hdil_l2 hdil_sd.offZero hdil_rad_pos hdil_bdd).2.2
      have hM_eq' : l2Sq (conv f g) = l2Sq (conv (dilate s u) (dilate s u)) := by
        have hconv_r : conv (riesz.rearr f) (riesz.rearr g) = conv (dilate s u) (dilate s u) := by
          ext x; unfold conv
          have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hgr
          exact integral_congr_ae (hfr.mp (hgsub.mono fun y hy1 hy2 => by
            simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
        rw [hM_eq, hconv_r]
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
        burch.eq_implies_translates hf hf2 hg hg2 hdil_dens hdil_l2 hdil_sd hdil_cont
          hdil_rad_pos hdil_bdd hdil_strict hfr hgr hM_eq'
      exact ⟨s, a, b, hs, ha, hb⟩
    · rintro ⟨s, a, b, hs, ha, hb⟩
      have hPhi_eq : Phi f g = Phi (translate a (dilate s u)) (translate b (dilate s u)) := by
        unfold Phi
        have h1 : l2Sq f = l2Sq (translate a (dilate s u)) :=
          integral_congr_ae (ha.mono fun x hx => by dsimp only; rw [hx])
        have h2 : l2Sq g = l2Sq (translate b (dilate s u)) :=
          integral_congr_ae (hb.mono fun x hx => by dsimp only; rw [hx])
        have h3 : conv f g = conv (translate a (dilate s u)) (translate b (dilate s u)) := by
          ext x; unfold conv
          have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hb
          exact integral_congr_ae (ha.mp (hgsub.mono fun y hy1 hy2 => by
            simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
        rw [h1, h2, h3]
      rw [hPhi_eq, Phi_translate a b (dilate s u) (dilate s u), Phi_dilate hs u u,
          Phi_self, hu_sq, div_one, hu_J, hcStar_eq]
  -- 10. Part (iii): Characterization of all i.i.d. maximizers
  have hpart_iii : ∀ f : ℝ → ℝ, IsDensity f → HasFiniteL2 f →
      (J f / l2Sq f = jConst ↔
        ∃ s a : ℝ, 0 < s ∧ f =ᵐ[volume] translate a (dilate s u)) := by
    intro f hf hf2
    constructor
    · intro hJ_eq
      have hPhi_eq : Phi f f = cStar := by
        rw [Phi_self, hJ_eq, hcStar_eq]
      obtain ⟨s, a, _, hs, ha, _⟩ := (hpart_ii f f hf hf2 hf hf2).mp hPhi_eq
      exact ⟨s, a, hs, ha⟩
    · rintro ⟨s, a, hs, ha⟩
      have h1 : l2Sq f = l2Sq (translate a (dilate s u)) :=
        integral_congr_ae (ha.mono fun x hx => by dsimp only; rw [hx])
      have h2 : J f = J (translate a (dilate s u)) := by
        have hconv_t : conv f f = conv (translate a (dilate s u)) (translate a (dilate s u)) := by
          ext x; unfold conv
          have hsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp ha
          exact integral_congr_ae (ha.mp (hsub.mono fun y hy1 hy2 => by
            simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
        unfold J; rw [hconv_t]
      have hJ_tr : J (translate a (dilate s u)) = J (dilate s u) := by
        unfold J; rw [conv_translate, l2Sq_translate]
      rw [h1, h2, hJ_tr, l2Sq_translate, J_dilate hs u, l2Sq_dilate hs, hu_sq, hu_J]
      field_simp [hs.ne']
  exact ⟨u, hu_dens, hu_l2, hu_sd, hu_cont, hu_sq, hu_J, hρ_le, hu_strict,
         fun x => hu_J ▸ hu_EL x, hu_dist, hu_uniq, hcStar_eq, hpart_ii, hpart_iii⟩

set_option maxRecDepth 2000 in
/-- **Theorem 2 (`thm:digits`, Analytic Value Bounds)**:
Given `cStar = 1 / (2 * jConst ^ 2)` and Proposition 1's bounds on `jConst - J(v)`:
`0 ≤ jConst - J(v) ≤ 4 L ε² / 0.42 < 1.9 × 10⁻⁹³`, and
`1 / (2 (J(v) + 4 L ε² / 0.42)²) ≤ cStar ≤ 1 / (2 J(v)²)`. -/
theorem theorem2_value_bounds (cert : TrialCertificate)
    (hcStar : cStar = 1 / (2 * jConst ^ 2))
    (hj_ge : J cert.v ≤ jConst)
    (hj_ub1 : jConst ≤ J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100))
    (hj_ub2 : jConst < J cert.v + (19 / 10) * (10 : ℝ) ^ (-93 : ℤ)) :
    0 ≤ jConst - J cert.v ∧
    jConst - J cert.v ≤ 4 * L * eps_cert ^ 2 / (42 / 100) ∧
    jConst - J cert.v < (19 / 10) * (10 : ℝ) ^ (-93 : ℤ) ∧
    1 / (2 * (J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100)) ^ 2) ≤ cStar ∧
    cStar ≤ 1 / (2 * J cert.v ^ 2) := by
  have hJv_pos : 0 < J cert.v := by linarith [cert.Jv_gt]
  have hj_pos : 0 < jConst := hJv_pos.trans_le hj_ge
  have hden_hi : 0 < 2 * (J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100)) ^ 2 := by
    have : 0 < J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100) := hj_pos.trans_le hj_ub1
    positivity
  have hden_mid : 0 < 2 * jConst ^ 2 := by positivity
  have hden_lo : 0 < 2 * J cert.v ^ 2 := by positivity
  have hsub_lt : jConst - J cert.v < (19 / 10) * (10 : ℝ) ^ (-93 : ℤ) :=
    sub_lt_iff_lt_add'.mpr hj_ub2
  refine ⟨sub_nonneg.mpr hj_ge, sub_le_iff_le_add'.mpr hj_ub1, hsub_lt, ?_, ?_⟩
  · rw [hcStar, one_div_le_one_div hden_hi hden_mid]
    nlinarith only [hj_pos, hj_ub1]
  · rw [hcStar, one_div_le_one_div hden_mid hden_lo]
    nlinarith only [hJv_pos, hj_ge]

/-- Threshold ratio `φ_q(t) = ‖(T_q - t)_+‖_{L²(I)} / ∫_I (T_q - t)_+` for Theorem 3(a). -/
def iterRatio (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x in I, (max 0 (tripleConv q x - t)) ^ 2) /
    ∫ x in I, max 0 (tripleConv q x - t)

open Classical in
/-- Fixed-point operator `Ψ_t(q)(x) = 1_I(x) * (T_q(x) - t)_+ / ∫_I (T_q - t)_+`. -/
def iterMap (q : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ :=
  if x ∈ I then max 0 (tripleConv q x - t) / ∫ y in I, max 0 (tripleConv q y - t) else 0

set_option maxHeartbeats 600000 in
/-- **Theorem 3(a) (`thm:iter`, Threshold Existence, Maximizer Property, Fixed Point)**:
For any symmetric decreasing density `q ∈ L²(ℝ)` supported in `I` with `l2Sq q = 1`:
1. There exists `t < tripleConv q 0` with `iterRatio q t = 1` (so `iterMap q t` is a symmetric
   decreasing density supported in `I` with `l2Sq (iterMap q t) = 1`).
2. `iterMap q t` is the unique maximizer of `l2Inner (tripleConv q) z` among densities `z ∈ L²`
   supported in `I` with `l2Sq z = 1` (in the sense that `l2Inner (tripleConv q) z ≤ l2Inner (tripleConv q) (iterMap q t)`,
   and equality implies `z =ᵐ[volume] iterMap q t`).
3. If `u` satisfies eq. (6), then `iterMap u (J u / 2) = u` on `I` (and everywhere). -/
theorem theorem3_a_threshold_and_maximizer {q : ℝ → ℝ}
    (hq : IsDensity q) (hq2 : HasFiniteL2 q) (hq_sd : IsSymmDecrOffZero q)
    (hq_sq : l2Sq q = 1) (hq_I : ∀ x, x ∉ I → q x = 0) :
    (∃ t : ℝ, t < tripleConv q 0 ∧
      iterRatio q t = 1 ∧
      IsDensity (iterMap q t) ∧ HasFiniteL2 (iterMap q t) ∧
      IsSymmDecr (iterMap q t) ∧ l2Sq (iterMap q t) = 1 ∧
      (∀ x, x ∉ I → iterMap q t x = 0) ∧
      (∀ z : ℝ → ℝ, IsDensity z → HasFiniteL2 z → l2Sq z = 1 → (∀ x, x ∉ I → z x = 0) →
        l2Inner (tripleConv q) z ≤ l2Inner (tripleConv q) (iterMap q t) ∧
        (l2Inner (tripleConv q) z = l2Inner (tripleConv q) (iterMap q t) →
          z =ᵐ[volume] iterMap q t))) := by
  -- 1. `radius q ≥ 1/2`, so `tripleConv q` is continuous, symmetric decreasing, and strictly
  --    decreasing on `[0, 3/4]` by Lemma 3!
  have hq_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < q x} := by
    refine ⟨3 / 4, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have hnotI : x ∉ I := by unfold I; rw [Set.mem_Icc]; intro h; linarith
    linarith [hq_I x hnotI, hx.2]
  have hρ_ge : 1 / 2 ≤ radius q := half_le_radius_of_unit_l2 hq hq2 hq_sd hq_sq hq_bdd
  have hρ_pos : 0 < radius q := by linarith
  obtain ⟨hTq_cont, hTq_sd, hTq_strict⟩ := lemma3_tripleConv_strict_decr hq hq2 hq_sd hρ_pos hq_bdd
  have hTq_nn : ∀ x, 0 ≤ tripleConv q x := fun x =>
    integral_nonneg fun y => mul_nonneg
      (integral_nonneg fun z => mul_nonneg (hq.2.1 z) (hq.2.1 (y - z))) (hq.2.1 (x - y))
  have hTq_0_gt : tripleConv q (1 / 4) < tripleConv q 0 :=
    hTq_strict 0 (1 / 4) le_rfl (by norm_num) (by linarith)
  -- 2. Choose `t_lo < t_hi < tripleConv q 0` with `iterRatio q t_lo < 1 < iterRatio q t_hi`
  set t_lo : ℝ := -(10 * tripleConv q 0 + 10)
  set t_hi : ℝ := (tripleConv q 0 + tripleConv q (1 / 4)) / 2
  have ht_hi_lt : t_hi < tripleConv q 0 := by dsimp [t_hi]; linarith
  have ht_hi_gt : tripleConv q (1 / 4) < t_hi := by dsimp [t_hi]; linarith
  have ht_lo_lt_hi : t_lo < t_hi := by
    dsimp [t_lo, t_hi]; linarith [hTq_nn 0, hTq_nn (1 / 4)]
  -- Positivity of `∫_I max 0 (T_q - t)` for all `t < tripleConv q 0`
  have hden_pos : ∀ t < tripleConv q 0, 0 < ∫ x in I, max 0 (tripleConv q x - t) := by
    intro t ht
    set ε := (tripleConv q 0 - t) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuous_iff.mp hTq_cont 0 ε hε
    have hcont_pos : Continuous (fun x => max 0 (tripleConv q x - t)) :=
      continuous_const.max (hTq_cont.sub continuous_const)
    let δ₁ := min (δ / 2) (3 / 4)
    have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by norm_num)
    have hsub₁ : Icc (-δ₁) δ₁ ⊆ I := fun x hx => by
      unfold I; exact ⟨by linarith [hx.1, min_le_right (δ / 2) (3 / 4)],
                       by linarith [hx.2, min_le_right (δ / 2) (3 / 4)]⟩
    have hge₁ : ∀ x ∈ Icc (-δ₁) δ₁, ε ≤ max 0 (tripleConv q x - t) := by
      intro x hx
      have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        have : |x| ≤ δ₁ := abs_le.mpr hx
        linarith [min_le_left (δ / 2) (3 / 4)]
      have hq := hδ_spec x hdist
      rw [Real.dist_eq, abs_lt] at hq
      have hε_eq : ε = (tripleConv q 0 - t) / 2 := rfl
      exact (show ε ≤ tripleConv q x - t by linarith).trans (le_max_right _ _)
    have hIcc_fin : volume (Icc (-δ₁) δ₁) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have h1 : 2 * δ₁ * ε ≤ ∫ x in Icc (-δ₁) δ₁, max 0 (tripleConv q x - t) := by
      have hc : ∫ _x in Icc (-δ₁) δ₁, ε = 2 * δ₁ * ε := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]; ring
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := hIcc_fin.ne)) hcont_pos.integrableOn_Icc
        measurableSet_Icc hge₁
    have h2 : ∫ x in Icc (-δ₁) δ₁, max 0 (tripleConv q x - t) ≤ ∫ x in I, max 0 (tripleConv q x - t) :=
      setIntegral_mono_set hcont_pos.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => le_max_left _ _) (Filter.Eventually.of_forall hsub₁)
    nlinarith
  -- 3. `iterRatio q t_lo < 1`
  have hratio_lo : iterRatio q t_lo < 1 := by
    unfold iterRatio
    have hdp := hden_pos t_lo (ht_lo_lt_hi.trans ht_hi_lt)
    rw [div_lt_one hdp]
    have hTq_le0 : ∀ x, tripleConv q x ≤ tripleConv q 0 := fun x => by
      have heq : tripleConv q x = tripleConv q |x| := by
        rcases le_or_gt 0 x with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, hTq_sd.1 x]
      rw [heq]; exact hTq_sd.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
    have hcont_pos : Continuous (fun x => max 0 (tripleConv q x - t_lo)) :=
      continuous_const.max (hTq_cont.sub continuous_const)
    have hI_ne_top : volume I ≠ ⊤ := by unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hnum_le : ∫ x in I, (max 0 (tripleConv q x - t_lo)) ^ 2 ≤
        L * (tripleConv q 0 - t_lo) ^ 2 := by
      have hc : ∫ _x in I, (tripleConv q 0 - t_lo) ^ 2 = L * (tripleConv q 0 - t_lo) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_I]
      rw [← hc]
      refine setIntegral_mono_on (hcont_pos.pow 2).integrableOn_Icc
        (integrableOn_const (hs := hI_ne_top)) measurableSet_I (fun x _ => ?_)
      have h1 : 0 ≤ tripleConv q x - t_lo := by linarith [hTq_nn x, hTq_nn 0]
      have h2 : tripleConv q x - t_lo ≤ tripleConv q 0 - t_lo := by linarith [hTq_le0 x]
      rw [max_eq_right h1]; nlinarith
    have hden_ge : L * (-t_lo) ≤ ∫ x in I, max 0 (tripleConv q x - t_lo) := by
      have hc : ∫ _x in I, (-t_lo) = L * (-t_lo) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_I]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (hs := hI_ne_top))
        hcont_pos.integrableOn_Icc measurableSet_I (fun x _ => ?_)
      exact (show -t_lo ≤ tripleConv q x - t_lo by linarith [hTq_nn x]).trans (le_max_right _ _)
    have hsq_lt : L * (tripleConv q 0 - t_lo) ^ 2 < (L * (-t_lo)) ^ 2 := by
      unfold L; dsimp [t_lo]; nlinarith [hTq_nn 0]
    have hsqrt_lt : Real.sqrt (∫ x in I, (max 0 (tripleConv q x - t_lo)) ^ 2) < L * (-t_lo) := by
      calc Real.sqrt (∫ x in I, (max 0 (tripleConv q x - t_lo)) ^ 2)
          ≤ Real.sqrt (L * (tripleConv q 0 - t_lo) ^ 2) := Real.sqrt_le_sqrt hnum_le
        _ < Real.sqrt ((L * (-t_lo)) ^ 2) := Real.sqrt_lt_sqrt (by unfold L; positivity) hsq_lt
        _ = L * (-t_lo) := Real.sqrt_sq (by unfold L; dsimp [t_lo]; linarith [hTq_nn 0])
    linarith
  -- 4. `1 < iterRatio q t_hi` (support of `(T_q - t_hi)_+` lies in `[-1/4, 1/4]` of measure `1/2`)
  have hratio_hi : 1 < iterRatio q t_hi := by
    unfold iterRatio
    have hdp := hden_pos t_hi ht_hi_lt
    rw [one_lt_div hdp]
    have hvanish : ∀ x, 1 / 4 ≤ |x| → max 0 (tripleConv q x - t_hi) = 0 := by
      intro x hx
      have hle : tripleConv q x ≤ tripleConv q (1 / 4) := by
        have heq : tripleConv q x = tripleConv q |x| := by
          rcases le_or_gt 0 x with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg h0, hTq_sd.1 x]
        rw [heq]; exact hTq_sd.2 (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (abs_nonneg x)) hx
      exact max_eq_left (by linarith)
    let g := I.indicator (fun x => max 0 (tripleConv q x - t_hi))
    have hcont_pos : Continuous (fun x => max 0 (tripleConv q x - t_hi)) :=
      continuous_const.max (hTq_cont.sub continuous_const)
    have hg_l2 : HasFiniteL2 g := by
      have h1 : Integrable (fun x => g x ^ 2) volume := by
        have : (fun x => g x ^ 2) = I.indicator (fun x => (max 0 (tripleConv q x - t_hi)) ^ 2) := by
          ext x; by_cases hx : x ∈ I <;> simp [g, hx]
        rw [this]
        exact (hcont_pos.pow 2).integrableOn_Icc.integrable_indicator measurableSet_I
      exact (memLp_two_iff_integrable_sq (hcont_pos.aestronglyMeasurable.indicator measurableSet_I)).mpr h1
    have hJ_fin : volume (Icc (-(1 / 4 : ℝ)) (1 / 4)) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hind2 := hasFiniteL2_indicator_one (E := Icc (-(1 / 4 : ℝ)) (1 / 4)) measurableSet_Icc hJ_fin
    have hcs := l2Inner_le_mul_l2Norm hind2 hg_l2
    have hinner : l2Inner ((Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (1 : ℝ))) g =
        ∫ x in I, max 0 (tripleConv q x - t_hi) := by
      unfold l2Inner
      rw [← integral_indicator measurableSet_I]
      congr 1; ext x
      by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
      · rw [Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem hx, zero_mul]
        have hgt : 1 / 4 ≤ |x| := by
          rw [Set.mem_Icc, not_and_or] at hx
          rcases hx with h1 | h2
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
        by_cases hxI : x ∈ I <;> simp [g, hxI, hvanish x hgt]
    have hind_norm : l2Norm ((Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ => (1 : ℝ))) = Real.sqrt (1 / 2) := by
      unfold l2Norm l2Sq
      have hsq : (fun x => ((Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ : ℝ => (1 : ℝ)) x) ^ 2) =
          (Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ : ℝ => (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
        · rw [Set.indicator_of_mem hx]; norm_num
        · rw [Set.indicator_of_notMem hx]; norm_num
      rw [hsq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hg_norm : l2Norm g = Real.sqrt (∫ x in I, (max 0 (tripleConv q x - t_hi)) ^ 2) := by
      unfold l2Norm l2Sq
      have : (fun x => g x ^ 2) = I.indicator (fun x => (max 0 (tripleConv q x - t_hi)) ^ 2) := by
        ext x; by_cases hx : x ∈ I <;> simp [g, hx]
      rw [this, integral_indicator measurableSet_I]
    rw [hinner, abs_of_pos hdp, hind_norm, hg_norm] at hcs
    have hsqrt_half : Real.sqrt (1 / 2) < 1 := by
      calc Real.sqrt (1 / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 := Real.sqrt_one
    have hsqrt_pos : 0 < Real.sqrt (∫ x in I, (max 0 (tripleConv q x - t_hi)) ^ 2) := by
      by_contra h; push Not at h
      nlinarith only [hcs, hdp, h, Real.sqrt_nonneg (1 / 2 : ℝ)]
    nlinarith only [hcs, hsqrt_half, hsqrt_pos]
  -- 5. Continuity of `iterRatio q` on `[t_lo, t_hi]` and IVT!
  have hI_ne_top : volume I ≠ ⊤ := by unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hratio_cont : ContinuousOn (iterRatio q) (Icc t_lo t_hi) := by
    have hcont_int1 : Continuous (fun t : ℝ => ∫ x in I, max 0 (tripleConv q x - t)) := by
      rw [Metric.continuous_iff]
      intro t ε hε
      refine ⟨ε / (L + 1), by unfold L; positivity, fun t' ht' => ?_⟩
      rw [Real.dist_eq] at ht' ⊢
      have hi1 : IntegrableOn (fun x => max 0 (tripleConv q x - t')) I volume :=
        (continuous_const.max (hTq_cont.sub continuous_const)).integrableOn_Icc
      have hi2 : IntegrableOn (fun x => max 0 (tripleConv q x - t)) I volume :=
        (continuous_const.max (hTq_cont.sub continuous_const)).integrableOn_Icc
      rw [← integral_sub hi1 hi2]
      calc |∫ x in I, (max 0 (tripleConv q x - t') - max 0 (tripleConv q x - t))|
          ≤ ∫ x in I, |max 0 (tripleConv q x - t') - max 0 (tripleConv q x - t)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in I, |t' - t| :=
            setIntegral_mono_on (hi1.sub hi2).abs (integrableOn_const (hs := hI_ne_top))
              measurableSet_I (fun x _ => by
                have h1 : |max 0 (tripleConv q x - t') - max 0 (tripleConv q x - t)| ≤ |t' - t| := by
                  rw [abs_le]
                  rcases le_total 0 (tripleConv q x - t') with ha | ha <;>
                  rcases le_total 0 (tripleConv q x - t) with hb | hb <;>
                  simp only [max_eq_left, max_eq_right, ha, hb] <;>
                  constructor <;> linarith [le_abs_self (t' - t), neg_le_abs (t' - t)]
                exact h1)
        _ = L * |t' - t| := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_I]
        _ < ε := by
            have hLpos : (0 : ℝ) < L + 1 := by unfold L; norm_num
            have h1 : L * |t' - t| ≤ (L + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
            have h2 : (L + 1) * |t' - t| < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left ht' hLpos
            rw [mul_div_cancel₀ _ hLpos.ne'] at h2; linarith
    have hcont_int2 : Continuous (fun t : ℝ => ∫ x in I, (max 0 (tripleConv q x - t)) ^ 2) := by
      rw [Metric.continuous_iff]
      intro t ε hε
      let M := 2 * (tripleConv q 0 + |t| + 1)
      have hM : 0 < M := by dsimp [M]; linarith [hTq_nn 0, abs_nonneg t]
      refine ⟨min 1 (ε / (L * M + 1)), lt_min one_pos (by unfold L; positivity), fun t' ht' => ?_⟩
      rw [Real.dist_eq] at ht' ⊢
      have ht1 : |t' - t| < 1 := ht'.trans_le (min_le_left _ _)
      have ht2 : |t' - t| < ε / (L * M + 1) := ht'.trans_le (min_le_right _ _)
      have hi1 : IntegrableOn (fun x => (max 0 (tripleConv q x - t')) ^ 2) I volume :=
        ((continuous_const.max (hTq_cont.sub continuous_const)).pow 2).integrableOn_Icc
      have hi2 : IntegrableOn (fun x => (max 0 (tripleConv q x - t)) ^ 2) I volume :=
        ((continuous_const.max (hTq_cont.sub continuous_const)).pow 2).integrableOn_Icc
      rw [← integral_sub hi1 hi2]
      have hTq_le0 : ∀ x, tripleConv q x ≤ tripleConv q 0 := fun x => by
        have heq : tripleConv q x = tripleConv q |x| := by
          rcases le_or_gt 0 x with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg h0, hTq_sd.1 x]
        rw [heq]; exact hTq_sd.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
      calc |∫ x in I, ((max 0 (tripleConv q x - t')) ^ 2 - (max 0 (tripleConv q x - t)) ^ 2)|
          ≤ ∫ x in I, |(max 0 (tripleConv q x - t')) ^ 2 - (max 0 (tripleConv q x - t)) ^ 2| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in I, M * |t' - t| :=
            setIntegral_mono_on
              ((((continuous_const.max (hTq_cont.sub continuous_const)).pow 2).sub
                ((continuous_const.max (hTq_cont.sub continuous_const)).pow 2)).abs.integrableOn_Icc)
              (integrableOn_const (hs := hI_ne_top))
              measurableSet_I (fun x _ => by
                have hdiff : |(max 0 (tripleConv q x - t')) ^ 2 - (max 0 (tripleConv q x - t)) ^ 2| =
                    |max 0 (tripleConv q x - t') + max 0 (tripleConv q x - t)| *
                    |max 0 (tripleConv q x - t') - max 0 (tripleConv q x - t)| := by
                  rw [← abs_mul]; congr 1; ring
                rw [hdiff]
                have hsum : |max 0 (tripleConv q x - t') + max 0 (tripleConv q x - t)| ≤ M := by
                  rw [abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]
                  have hb1 : max 0 (tripleConv q x - t') ≤ tripleConv q 0 + |t| + 1 := by
                    apply max_le (by linarith [hTq_nn 0, abs_nonneg t])
                    have : -t' ≤ |t| + 1 := by
                      have := abs_sub_abs_le_abs_sub t' t
                      linarith [neg_le_abs t', abs_le.mp ht1.le]
                    linarith [hTq_le0 x]
                  have hb2 : max 0 (tripleConv q x - t) ≤ tripleConv q 0 + |t| + 1 := by
                    apply max_le (by linarith [hTq_nn 0, abs_nonneg t])
                    linarith [hTq_le0 x, neg_le_abs t]
                  dsimp [M]; linarith
                have hsub : |max 0 (tripleConv q x - t') - max 0 (tripleConv q x - t)| ≤ |t' - t| := by
                  rw [abs_le]
                  rcases le_total 0 (tripleConv q x - t') with ha | ha <;>
                  rcases le_total 0 (tripleConv q x - t) with hb | hb <;>
                  simp only [max_eq_left, max_eq_right, ha, hb] <;>
                  constructor <;> linarith [le_abs_self (t' - t), neg_le_abs (t' - t)]
                exact mul_le_mul hsum hsub (abs_nonneg _) hM.le)
        _ = L * (M * |t' - t|) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_I]
        _ < ε := by
            have hLM : (0 : ℝ) < L * M + 1 := by unfold L; positivity
            have h1 : L * (M * |t' - t|) ≤ (L * M + 1) * |t' - t| := by nlinarith only [abs_nonneg (t' - t)]
            have h2 : (L * M + 1) * |t' - t| < (L * M + 1) * (ε / (L * M + 1)) := mul_lt_mul_of_pos_left ht2 hLM
            rw [mul_div_cancel₀ _ hLM.ne'] at h2; linarith
    refine (Real.continuous_sqrt.comp hcont_int2).continuousOn.div hcont_int1.continuousOn (fun t ht => ?_)
    exact (hden_pos t (ht.2.trans_lt ht_hi_lt)).ne'
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc ht_lo_lt_hi.le hratio_cont ⟨hratio_lo.le, hratio_hi.le⟩
  have ht_lt : t < tripleConv q 0 := ht_mem.2.trans_lt ht_hi_lt
  set Z := ∫ y in I, max 0 (tripleConv q y - t)
  have hZ_pos : 0 < Z := hden_pos t ht_lt
  have hnorm_eq_Z : Real.sqrt (∫ x in I, (max 0 (tripleConv q x - t)) ^ 2) = Z := by
    unfold iterRatio at ht_eq
    exact (div_eq_one_iff_eq hZ_pos.ne').mp ht_eq
  have hsq_eq_Z2 : ∫ x in I, (max 0 (tripleConv q x - t)) ^ 2 = Z ^ 2 := by
    have := congrArg (· ^ 2) hnorm_eq_Z
    rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_I (fun _ _ => sq_nonneg _))] at this
  have hcont_pos : Continuous (fun x => max 0 (tripleConv q x - t)) :=
    continuous_const.max (hTq_cont.sub continuous_const)
  have hψ_eq_ind : iterMap q t = I.indicator (fun x => max 0 (tripleConv q x - t) / Z) := by
    ext x; unfold iterMap; by_cases hx : x ∈ I <;> simp [hx, Z]
  have hψ_dens : IsDensity (iterMap q t) := by
    have hint : Integrable (iterMap q t) volume := by
      rw [hψ_eq_ind]
      exact (hcont_pos.div_const Z).integrableOn_Icc.integrable_indicator measurableSet_I
    refine ⟨hint.aestronglyMeasurable,
            fun x => by unfold iterMap; split_ifs; exact div_nonneg (le_max_left _ _) hZ_pos.le; exact le_rfl,
            hint, ?_⟩
    rw [hψ_eq_ind, integral_indicator measurableSet_I, integral_div]
    exact div_self hZ_pos.ne'
  have hψ_l2 : HasFiniteL2 (iterMap q t) := by
    have hsq_int : Integrable (fun x => iterMap q t x ^ 2) volume := by
      have : (fun x => iterMap q t x ^ 2) = I.indicator (fun x => (max 0 (tripleConv q x - t) / Z) ^ 2) := by
        ext x; rw [hψ_eq_ind]; by_cases hx : x ∈ I <;> simp [hx]
      rw [this]
      exact ((hcont_pos.div_const Z).pow 2).integrableOn_Icc.integrable_indicator measurableSet_I
    exact (memLp_two_iff_integrable_sq hψ_dens.1).mpr hsq_int
  have hψ_sq : l2Sq (iterMap q t) = 1 := by
    unfold l2Sq
    have : (fun x => iterMap q t x ^ 2) = I.indicator (fun x => (Z ^ 2)⁻¹ * (max 0 (tripleConv q x - t)) ^ 2) := by
      ext x; rw [hψ_eq_ind]
      by_cases hx : x ∈ I
      · simp only [Set.indicator_of_mem hx]; ring
      · simp only [Set.indicator_of_notMem hx]; ring
    rw [this, integral_indicator measurableSet_I, integral_const_mul, hsq_eq_Z2, inv_mul_cancel₀ (sq_pos_of_pos hZ_pos).ne']
  have hψ_sd : IsSymmDecr (iterMap q t) := by
    constructor
    · intro x; unfold iterMap
      have hIneg : -x ∈ I ↔ x ∈ I := by unfold I; simp [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      by_cases hx : x ∈ I
      · rw [if_pos (hIneg.mpr hx), if_pos hx, hTq_sd.1 x]
      · rw [if_neg (fun h => hx (hIneg.mp h)), if_neg hx]
    · intro x hx y hy hxy; unfold iterMap
      by_cases hyI : y ∈ I
      · have hxI : x ∈ I := by
          unfold I at hyI ⊢; exact ⟨by linarith [Set.mem_Ici.mp hx], hxy.trans hyI.2⟩
        rw [if_pos hyI, if_pos hxI]
        apply div_le_div_of_nonneg_right _ hZ_pos.le
        exact max_le_max_left 0 (sub_le_sub_right (hTq_sd.2 hx hy hxy) t)
      · rw [if_neg hyI]
        split_ifs
        · exact div_nonneg (le_max_left _ _) hZ_pos.le
        · exact le_rfl
  -- 6. Maximizer property of `iterMap q t` via Cauchy–Schwarz
  have hmax_prop : ∀ z : ℝ → ℝ, IsDensity z → HasFiniteL2 z → l2Sq z = 1 → (∀ x, x ∉ I → z x = 0) →
      l2Inner (tripleConv q) z ≤ l2Inner (tripleConv q) (iterMap q t) ∧
      (l2Inner (tripleConv q) z = l2Inner (tripleConv q) (iterMap q t) → z =ᵐ[volume] iterMap q t) := by
    intro z hz hz2 hz_sq hz_I
    have hTq_l2 : HasFiniteL2 (tripleConv q) := hasFiniteL2_conv (isDensity_conv hq hq).2.2.1 hq2
    have hval_ψ : l2Inner (tripleConv q) (iterMap q t) = t + Z := by
      unfold l2Inner
      have h1 : (fun x => tripleConv q x * iterMap q t x) =
          fun x => t * iterMap q t x + Z * (iterMap q t x) ^ 2 := by
        ext x; unfold iterMap
        by_cases hx : x ∈ I
        · rw [if_pos hx]
          change tripleConv q x * (max 0 (tripleConv q x - t) / Z) =
            t * (max 0 (tripleConv q x - t) / Z) + Z * (max 0 (tripleConv q x - t) / Z) ^ 2
          by_cases hpos : 0 ≤ tripleConv q x - t
          · rw [max_eq_right hpos]; field_simp [hZ_pos.ne']; ring
          · push Not at hpos; rw [max_eq_left hpos.le]; simp
        · rw [if_neg hx]; simp
      rw [h1, integral_add (hψ_dens.2.2.1.const_mul t) (hψ_l2.integrable_sq.const_mul Z),
          integral_const_mul, integral_const_mul, hψ_dens.2.2.2, mul_one]
      change t + Z * l2Sq (iterMap q t) = t + Z
      rw [hψ_sq, mul_one]
    -- `⟨T_q, z⟩ ≤ t + Z * ⟨iterMap q t, z⟩ = t + Z - (Z / 2) * ‖z - iterMap q t‖²`!
    have hstep : l2Inner (tripleConv q) z ≤ t + Z * l2Inner (iterMap q t) z := by
      unfold l2Inner
      have hi_rhs : Integrable (fun x => t * z x + Z * (iterMap q t x * z x)) volume :=
        integrable_fun_add (hz.2.2.1.const_mul t) ((integrable_fun_mul hψ_l2 hz2).const_mul Z)
      have hmono : ∫ x, tripleConv q x * z x ≤ ∫ x, (t * z x + Z * (iterMap q t x * z x)) := by
        refine integral_mono (integrable_fun_mul hTq_l2 hz2) hi_rhs (fun x => ?_)
        by_cases hx : x ∈ I
        · unfold iterMap; rw [if_pos hx]
          have hZ_cancel : Z * (max 0 (tripleConv q x - t) / Z * z x) = max 0 (tripleConv q x - t) * z x := by
            field_simp [hZ_pos.ne']
          rw [hZ_cancel]
          have hle : tripleConv q x ≤ t + max 0 (tripleConv q x - t) := by
            have := le_max_right 0 (tripleConv q x - t); linarith
          nlinarith [hz.2.1 x]
        · rw [hz_I x hx]; simp
      rw [integral_add (hz.2.2.1.const_mul t) ((integrable_fun_mul hψ_l2 hz2).const_mul Z),
          integral_const_mul, integral_const_mul, hz.2.2.2, mul_one] at hmono
      exact hmono
    have hsub := l2Sq_sub hψ_l2 hz2
    rw [hψ_sq, hz_sq] at hsub
    have hinner_eq : l2Inner (iterMap q t) z = 1 - l2Sq (fun x => iterMap q t x - z x) / 2 := by linarith
    have hgap : l2Inner (tripleConv q) z ≤ l2Inner (tripleConv q) (iterMap q t) -
        (Z / 2) * l2Sq (fun x => iterMap q t x - z x) := by
      rw [hval_ψ]; rw [hinner_eq] at hstep; linarith
    constructor
    · linarith [mul_nonneg (by linarith : 0 ≤ Z / 2) (l2Sq_nonneg (fun x => iterMap q t x - z x))]
    · intro heq
      have hsq0 : l2Sq (fun x => iterMap q t x - z x) = 0 :=
        le_antisymm (by nlinarith) (l2Sq_nonneg _)
      have hnorm0 : l2Norm (fun x => iterMap q t x - z x) = 0 := by
        unfold l2Norm; rw [hsq0, Real.sqrt_zero]
      exact (ae_eq_of_l2Norm_sub_eq_zero hψ_l2 hz2 hnorm0).symm
  exact ⟨t, ht_lt, ht_eq, hψ_dens, hψ_l2, hψ_sd, hψ_sq, fun x hx => by unfold iterMap; rw [if_neg hx], hmax_prop⟩

private lemma conv_assoc {f₁ f₂ f₃ : ℝ → ℝ}
    (h1 : Integrable f₁ volume) (h2 : Integrable f₂ volume) (h3 : Integrable f₃ volume)
    (hf1_2 : HasFiniteL2 f₁) (hf2_2 : HasFiniteL2 f₂) (hf3_2 : HasFiniteL2 f₃) (x : ℝ) :
    conv (conv f₁ f₂) f₃ x = conv f₁ (conv f₂ f₃) x := by
  unfold conv
  have hprod : Integrable (fun p : ℝ × ℝ => f₁ p.1 * (f₂ (p.2 - p.1) * f₃ (x - p.2))) (volume.prod volume) := by
    have h1n : Integrable (fun z => |f₁ z|) volume := h1.abs
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f₁ p.1) (volume.prod volume) :=
      h1.aestronglyMeasurable.comp_fst
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => f₂ (p.2 - p.1)) (volume.prod volume) := by
      have hm_sub : Measurable (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) :=
        measurable_fst.prodMk (measurable_snd.sub measurable_fst)
      have hsub : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (volume.prod volume) (volume.prod volume) := by
        refine ⟨hm_sub, ?_⟩
        ext s hs
        rw [Measure.map_apply hm_sub hs, Measure.prod_apply hs, Measure.prod_apply (hm_sub hs)]
        refine lintegral_congr (fun a => ?_)
        exact (measurePreserving_sub_right volume a).measure_preimage
          (hs.preimage measurable_prodMk_left).nullMeasurableSet
      exact h2.aestronglyMeasurable.comp_snd.comp_measurePreserving hsub
    have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => f₃ (x - p.2)) (volume.prod volume) :=
      (h3.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left_vol x)).comp_snd
    have hm_all : AEStronglyMeasurable (fun p : ℝ × ℝ => f₁ p.1 * (f₂ (p.2 - p.1) * f₃ (x - p.2)))
        (volume.prod volume) := hm1.mul (hm2.mul hm3)
    rw [integrable_prod_iff' hm_all]
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · have : (fun z => f₁ z * (f₂ (y - z) * f₃ (x - y))) =
          fun z => f₃ (x - y) * (f₁ z * f₂ (y - z)) := by ext z; ring
      rw [this]
      exact (integrable_fun_mul hf1_2 (hasFiniteL2_comp_sub_left hf2_2 y)).const_mul _
    · have hle : ∀ y, ∫ z, ‖f₁ z * (f₂ (y - z) * f₃ (x - y))‖ ≤
          |f₃ (x - y)| * conv (fun z => |f₁ z|) (fun z => |f₂ z|) y := by
        intro y
        have heq' : (fun z => ‖f₁ z * (f₂ (y - z) * f₃ (x - y))‖) =
            fun z => |f₃ (x - y)| * (|f₁ z| * |f₂ (y - z)|) := by
          ext z; simp [Real.norm_eq_abs]; ring
        rw [heq', integral_const_mul]; rfl
      have hbound : Integrable (fun y => |f₃ (x - y)| * conv (fun z => |f₁ z|) (fun z => |f₂ z|) y) volume := by
        have h3s : HasFiniteL2 (fun y => |f₃ (x - y)|) :=
          (hasFiniteL2_comp_sub_left hf3_2 x).norm
        have h12_l2 : HasFiniteL2 (conv (fun z => |f₁ z|) (fun z => |f₂ z|)) :=
          hasFiniteL2_conv h1n hf2_2.norm
        exact integrable_fun_mul h3s h12_l2
      have hm_swap : AEStronglyMeasurable
          (fun p : ℝ × ℝ => ‖f₁ p.2 * (f₂ (p.1 - p.2) * f₃ (x - p.1))‖) (volume.prod volume) := by
        have h := hm_all.norm.comp_measurePreserving (Measure.measurePreserving_swap (μ := volume) (ν := volume))
        simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h
      refine hbound.mono' (AEStronglyMeasurable.integral_prod_right' hm_swap)
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hle y
  calc ∫ y, (∫ z, f₁ z * f₂ (y - z)) * f₃ (x - y)
      = ∫ y, ∫ z, f₁ z * (f₂ (y - z) * f₃ (x - y)) := by
        congr 1; ext y; rw [← integral_mul_const]; congr 1; ext z; ring
    _ = ∫ z, ∫ y, f₁ z * (f₂ (y - z) * f₃ (x - y)) := (integral_integral_swap hprod).symm
    _ = ∫ z, f₁ z * ∫ y, f₂ (y - z) * f₃ (x - y) := by
        congr 1; ext z; exact integral_const_mul _ _
    _ = ∫ z, f₁ z * ∫ w, f₂ w * f₃ (x - z - w) := by
        congr 1; ext z; congr 1
        rw [← integral_sub_right_eq_self (fun w => f₂ w * f₃ (x - z - w)) z]
        congr 1; ext y; congr 2; ring

set_option maxHeartbeats 600000 in
/-- **Theorem 3(b) & (c) (One-step contraction `‖q' - u‖ ≤ (1/5) ‖q - u‖`)**:
For any even density `q` supported in `I` with `l2Sq q = 1` and `a = ‖q - u‖ ≤ 10⁻³`,
and any density `q'` supported in `I` with `l2Sq q' = 1` and `⟨T_q, q' - u⟩ ≥ 0`
(in particular `q' = Ψ(q)`, or `q' = q` under the local EL hypothesis of Theorem 3(c)),
we have `‖q' - u‖ ≤ (1 / 5) * ‖q - u‖`. -/
theorem theorem3_bc_one_step_contraction (cert : TrialCertificate) {u q q' : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_I : ∀ x, x ∉ I → u x = 0)
    (hu_J : J u = jConst) (hj_gt : (72388 / 100000 : ℝ) < jConst)
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x))
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_even : IsEvenFn q) (hq_I : ∀ x, x ∉ I → q x = 0)
    (ha_le : l2Norm (fun x => q x - u x) ≤ 1 / 1000)
    (hq'_dens : IsDensity q') (hq'_l2 : HasFiniteL2 q') (hq'_sq : l2Sq q' = 1)
    (hq'_even : IsEvenFn q') (hq'_I : ∀ x, x ∉ I → q' x = 0)
    (hopt : 0 ≤ l2Inner (tripleConv q) (fun x => q' x - u x)) :
    l2Norm (fun x => q' x - u x) ≤ (1 / 5) * l2Norm (fun x => q x - u x) := by
  set h := fun x => q x - u x
  set k := fun x => q' x - u x
  set a := l2Norm h
  set b' := l2Norm k
  have ha_nn : 0 ≤ a := l2Norm_nonneg h
  have hb'_nn : 0 ≤ b' := l2Norm_nonneg k
  have hh_l1 : Integrable h volume := hq_dens.2.2.1.sub hu_dens.2.2.1
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq_l2 hu_l2
  have hh_I : ∀ x, x ∉ I → h x = 0 := fun x hx => by simp [h, hq_I x hx, hu_I x hx]
  have hk_l1 : Integrable k volume := hq'_dens.2.2.1.sub hu_dens.2.2.1
  have hk_l2 : HasFiniteL2 k := hasFiniteL2_fun_sub hq'_l2 hu_l2
  have hk_I : ∀ x, x ∉ I → k x = 0 := fun x hx => by simp [k, hq'_I x hx, hu_I x hx]
  have hTu_l2 : HasFiniteL2 (tripleConv u) := hasFiniteL2_conv (isDensity_conv hu_dens hu_dens).2.2.1 hu_l2
  have hTq_l2 : HasFiniteL2 (tripleConv q) := hasFiniteL2_conv (isDensity_conv hq_dens hq_dens).2.2.1 hq_l2
  -- Step 1: `⟨T_u, k⟩ ≤ -(jConst / 4) * b'²`
  have hTu_k : l2Inner (tripleConv u) k ≤ -(jConst / 4) * b' ^ 2 := by
    have hk_int0 : ∫ x, k x = 0 := by
      dsimp [k]; rw [integral_sub hq'_dens.2.2.1 hu_dens.2.2.1, hq'_dens.2.2.2, hu_dens.2.2.2, sub_self]
    have huk : l2Inner u k = -(b' ^ 2) / 2 := by
      have hsub := l2Sq_sub hq'_l2 hu_l2
      rw [hq'_sq, hu_sq] at hsub
      have hinner_eq : l2Inner u k = l2Inner q' u - l2Sq u := by
        unfold l2Inner k l2Sq
        have heq : (fun x => u x * (q' x - u x)) = fun x => q' x * u x - u x ^ 2 := by ext x; ring
        rw [heq, integral_sub (integrable_fun_mul hq'_l2 hu_l2) hu_l2.integrable_sq]
      rw [hinner_eq, hu_sq]
      have hb2 : b' ^ 2 = l2Sq k := Real.sq_sqrt (l2Sq_nonneg k)
      linarith
    have hmono : l2Inner (tripleConv u) k ≤ (jConst / 2) * (∫ x, k x) + (jConst / 2) * l2Inner u k := by
      unfold l2Inner
      have hi_rhs : Integrable (fun x => (jConst / 2) * k x + (jConst / 2) * (u x * k x)) volume :=
        integrable_fun_add (hk_l1.const_mul _) ((integrable_fun_mul hu_l2 hk_l2).const_mul _)
      have hle : ∫ x, tripleConv u x * k x ≤ ∫ x, ((jConst / 2) * k x + (jConst / 2) * (u x * k x)) := by
        refine integral_mono (integrable_fun_mul hTu_l2 hk_l2) hi_rhs (fun x => ?_)
        dsimp [k]
        have h1 : tripleConv u x * q' x ≤ (jConst / 2) * (1 + u x) * q' x :=
          mul_le_mul_of_nonneg_right (hu_EL_le x) (hq'_dens.2.1 x)
        have h2 : tripleConv u x * u x = (jConst / 2) * (1 + u x) * u x := by
          by_cases hux : 0 < u x
          · rw [hu_EL_eq x hux]
          · have hu0 : u x = 0 := le_antisymm (not_lt.mp hux) (hu_dens.2.1 x)
            simp [hu0]
        linarith
      rw [integral_add (hk_l1.const_mul _) ((integrable_fun_mul hu_l2 hk_l2).const_mul _),
          integral_const_mul, integral_const_mul] at hle
      exact hle
    rw [hk_int0, huk] at hmono
    linarith
  -- Step 2: Expand `T_q - T_u = 3 (u * u * h) + 3 (u * h * h) + h * h * h` and bound `⟨T_q - T_u, k⟩`
  have hdiff_inner : (jConst / 4) * b' ^ 2 ≤ l2Inner (fun x => tripleConv q x - tripleConv u x) k := by
    have hsub : l2Inner (fun x => tripleConv q x - tripleConv u x) k =
        l2Inner (tripleConv q) k - l2Inner (tripleConv u) k := by
      unfold l2Inner
      have heq : (fun x => (tripleConv q x - tripleConv u x) * k x) =
          fun x => tripleConv q x * k x - tripleConv u x * k x := by ext x; ring
      rw [heq, integral_sub (integrable_fun_mul hTq_l2 hk_l2) (integrable_fun_mul hTu_l2 hk_l2)]
    linarith
  -- Pointwise expansion of `tripleConv q - tripleConv u`
  have hqq : conv q q = fun x => conv u u x + 2 * conv u h x + conv h h x := by
    ext x; unfold conv
    have hq_eq : ∀ y, q y = u y + h y := fun y => by dsimp [h]; ring
    have hi1 := integrable_fun_mul hu_l2 (hasFiniteL2_comp_sub_left hu_l2 x)
    have hi2 := integrable_fun_mul hu_l2 (hasFiniteL2_comp_sub_left hh_l2 x)
    have hi3 := integrable_fun_mul hh_l2 (hasFiniteL2_comp_sub_left hu_l2 x)
    have hi4 := integrable_fun_mul hh_l2 (hasFiniteL2_comp_sub_left hh_l2 x)
    have heq : (fun y => q y * q (x - y)) =
        fun y => u y * u (x - y) + u y * h (x - y) + h y * u (x - y) + h y * h (x - y) := by
      ext y; rw [hq_eq y, hq_eq (x - y)]; ring
    rw [heq, integral_add (integrable_fun_add (integrable_fun_add hi1 hi2) hi3) hi4,
        integral_add (integrable_fun_add hi1 hi2) hi3, integral_add hi1 hi2]
    have hcomm : (∫ y, h y * u (x - y)) = conv u h x := congr_fun (conv_comm h u) x
    rw [hcomm]
    change conv u u x + conv u h x + conv u h x + conv h h x = conv u u x + 2 * conv u h x + conv h h x
    ring
  have hTq_exp : (fun x => tripleConv q x - tripleConv u x) =
      fun x => 3 * conv (conv u h) u x + 3 * conv (conv h h) u x + conv (conv h h) h x := by
    ext x
    unfold tripleConv
    rw [hqq]
    have huu_l2 := hasFiniteL2_conv hu_dens.2.2.1 hu_l2
    have huh_l2 := hasFiniteL2_conv hu_dens.2.2.1 hh_l2
    have hhh_l2 := hasFiniteL2_conv hh_l1 hh_l2
    have h1 : conv (fun y => conv u u y + 2 * conv u h y + conv h h y) q x =
        conv (conv u u) u x + conv (conv u u) h x +
        2 * conv (conv u h) u x + 2 * conv (conv u h) h x +
        conv (conv h h) u x + conv (conv h h) h x := by
      change ∫ y, (conv u u y + 2 * conv u h y + conv h h y) * q (x - y) = _
      have hq_eq : ∀ y, q y = u y + h y := fun y => by dsimp [h]; ring
      have ha1 := integrable_fun_mul huu_l2 (hasFiniteL2_comp_sub_left hu_l2 x)
      have ha2 := integrable_fun_mul huu_l2 (hasFiniteL2_comp_sub_left hh_l2 x)
      have ha3 := integrable_fun_mul huh_l2 (hasFiniteL2_comp_sub_left hu_l2 x)
      have ha4 := integrable_fun_mul huh_l2 (hasFiniteL2_comp_sub_left hh_l2 x)
      have ha5 := integrable_fun_mul hhh_l2 (hasFiniteL2_comp_sub_left hu_l2 x)
      have ha6 := integrable_fun_mul hhh_l2 (hasFiniteL2_comp_sub_left hh_l2 x)
      have heq : (fun y => (conv u u y + 2 * conv u h y + conv h h y) * q (x - y)) =
          fun y => (conv u u y * u (x - y) + conv u u y * h (x - y)) +
                   (2 * (conv u h y * u (x - y)) + 2 * (conv u h y * h (x - y))) +
                   (conv h h y * u (x - y) + conv h h y * h (x - y)) := by
        ext y; rw [hq_eq (x - y)]; ring
      rw [heq,
          integral_add (integrable_fun_add (integrable_fun_add ha1 ha2) (integrable_fun_add (ha3.const_mul 2) (ha4.const_mul 2)))
            (integrable_fun_add ha5 ha6),
          integral_add (integrable_fun_add ha1 ha2) (integrable_fun_add (ha3.const_mul 2) (ha4.const_mul 2)),
          integral_add ha1 ha2, integral_add (ha3.const_mul 2) (ha4.const_mul 2),
          integral_add ha5 ha6, integral_const_mul, integral_const_mul]
      change (conv (conv u u) u x + conv (conv u u) h x) +
        (2 * conv (conv u h) u x + 2 * conv (conv u h) h x) +
        (conv (conv h h) u x + conv (conv h h) h x) = _
      ring
    -- Associativity & commutativity of convolution for `(u*u)*h = (u*h)*u` and `(u*h)*h = (h*h)*u`
    have hassoc1 : conv (conv u u) h x = conv (conv u h) u x := by
      rw [conv_assoc hu_dens.2.2.1 hu_dens.2.2.1 hh_l1 hu_l2 hu_l2 hh_l2, conv_comm (conv u h) u]
    have hassoc2 : conv (conv u h) h x = conv (conv h h) u x := by
      rw [conv_assoc hu_dens.2.2.1 hh_l1 hh_l1 hu_l2 hh_l2 hh_l2, conv_comm (conv h h) u]
    rw [h1, hassoc1, hassoc2]; ring
  -- Step 3: Bound each of the 3 terms in `⟨T_q - T_u, k⟩`
  have huh_l2 : HasFiniteL2 (conv u h) := hasFiniteL2_conv hu_dens.2.2.1 hh_l2
  have huk_l2 : HasFiniteL2 (conv u k) := hasFiniteL2_conv hu_dens.2.2.1 hk_l2
  have hhh_l2 : HasFiniteL2 (conv h h) := hasFiniteL2_conv hh_l1 hh_l2
  have hterm1 : l2Inner (conv (conv u h) u) k = l2Inner (conv u h) (conv u k) :=
    l2Inner_conv_right_even (integrable_conv_of_integrable hu_dens.2.2.1 hh_l1) hu_dens.2.2.1 hk_l1
      huh_l2 hu_l2 hk_l2 hu_even
  have hh_l1_norm : ∫ x, |h x| ≤ Real.sqrt L * a := (l1_le_sqrt_L_mul_l2Norm hh_l2 hh_I).2
  have hhh_norm : l2Norm (conv h h) ≤ Real.sqrt L * a ^ 2 := by
    have hsq := l2Sq_conv_le hh_l1 hh_l2
    have hnn : 0 ≤ ∫ x, |h x| := integral_nonneg fun _ => abs_nonneg _
    have h1 : l2Norm (conv h h) ≤ (∫ x, |h x|) * a := by
      unfold l2Norm
      calc Real.sqrt (l2Sq (conv h h))
          ≤ Real.sqrt ((∫ x, |h x|) ^ 2 * l2Sq h) := Real.sqrt_le_sqrt hsq
        _ = (∫ x, |h x|) * a := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]; rfl
    nlinarith
  have hhh_u_norm : l2Norm (conv (conv h h) u) ≤ Real.sqrt L * a ^ 2 := by
    have hsq := l2Sq_conv_le hu_dens.2.2.1 hhh_l2
    rw [conv_comm (conv h h) u]
    have h1 : ∫ x, |u x| = 1 := by
      have : (fun x => |u x|) = u := by ext x; exact abs_of_nonneg (hu_dens.2.1 x)
      rw [this]; exact hu_dens.2.2.2
    rw [h1, one_pow, one_mul] at hsq
    unfold l2Norm
    exact (Real.sqrt_le_sqrt hsq).trans hhh_norm
  have hhhh_norm : l2Norm (conv (conv h h) h) ≤ L * a ^ 3 := by
    have hsq := l2Sq_conv_le hh_l1 hhh_l2
    rw [conv_comm (conv h h) h]
    have hnn : 0 ≤ ∫ x, |h x| := integral_nonneg fun _ => abs_nonneg _
    have h1 : l2Norm (conv h (conv h h)) ≤ (∫ x, |h x|) * l2Norm (conv h h) := by
      unfold l2Norm
      calc Real.sqrt (l2Sq (conv h (conv h h)))
          ≤ Real.sqrt ((∫ x, |h x|) ^ 2 * l2Sq (conv h h)) := Real.sqrt_le_sqrt hsq
        _ = (∫ x, |h x|) * l2Norm (conv h h) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]; rfl
    have h2 : (∫ x, |h x|) * l2Norm (conv h h) ≤ (Real.sqrt L * a) * (Real.sqrt L * a ^ 2) :=
      mul_le_mul hh_l1_norm hhh_norm (l2Norm_nonneg _) (by positivity)
    have h3 : (Real.sqrt L * a) * (Real.sqrt L * a ^ 2) = L * a ^ 3 := by
      have hL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by unfold L; norm_num)
      calc (Real.sqrt L * a) * (Real.sqrt L * a ^ 2) = (Real.sqrt L * Real.sqrt L) * a ^ 3 := by ring
        _ = L * a ^ 3 := by rw [hL]
    linarith
  -- Combine into `(jConst / 4) * b'² ≤ 3 * ‖u * h‖ * ‖u * k‖ + (3 * √L * a² + L * a³) * b'`
  have hmain_ineq : (jConst / 4) * b' ^ 2 ≤
      3 * l2Norm (conv u h) * l2Norm (conv u k) + (3 * Real.sqrt L * a ^ 2 + L * a ^ 3) * b' := by
    rw [hTq_exp] at hdiff_inner
    have hi1 : Integrable (fun x => 3 * (conv (conv u h) u x * k x)) volume :=
      (integrable_fun_mul (hasFiniteL2_conv (integrable_conv_of_integrable hu_dens.2.2.1 hh_l1) hu_l2) hk_l2).const_mul 3
    have hi2 : Integrable (fun x => 3 * (conv (conv h h) u x * k x)) volume :=
      (integrable_fun_mul (hasFiniteL2_conv (integrable_conv_of_integrable hh_l1 hh_l1) hu_l2) hk_l2).const_mul 3
    have hi3 : Integrable (fun x => conv (conv h h) h x * k x) volume :=
      integrable_fun_mul (hasFiniteL2_conv (integrable_conv_of_integrable hh_l1 hh_l1) hh_l2) hk_l2
    have hsplit : l2Inner (fun x => 3 * conv (conv u h) u x + 3 * conv (conv h h) u x + conv (conv h h) h x) k =
        3 * l2Inner (conv (conv u h) u) k + 3 * l2Inner (conv (conv h h) u) k + l2Inner (conv (conv h h) h) k := by
      unfold l2Inner
      have heq : (fun x => (3 * conv (conv u h) u x + 3 * conv (conv h h) u x + conv (conv h h) h x) * k x) =
          fun x => 3 * (conv (conv u h) u x * k x) + 3 * (conv (conv h h) u x * k x) + conv (conv h h) h x * k x := by
        ext x; ring
      rw [heq, integral_add (integrable_fun_add hi1 hi2) hi3, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul]
    rw [hsplit, hterm1] at hdiff_inner
    have hb1 : l2Inner (conv u h) (conv u k) ≤ l2Norm (conv u h) * l2Norm (conv u k) :=
      (le_abs_self _).trans (l2Inner_le_mul_l2Norm huh_l2 huk_l2)
    have hb2 : l2Inner (conv (conv h h) u) k ≤ Real.sqrt L * a ^ 2 * b' :=
      ((le_abs_self _).trans (l2Inner_le_mul_l2Norm
        (hasFiniteL2_conv (integrable_conv_of_integrable hh_l1 hh_l1) hu_l2) hk_l2)).trans
        (mul_le_mul_of_nonneg_right hhh_u_norm hb'_nn)
    have hb3 : l2Inner (conv (conv h h) h) k ≤ L * a ^ 3 * b' :=
      ((le_abs_self _).trans (l2Inner_le_mul_l2Norm
        (hasFiniteL2_conv (integrable_conv_of_integrable hh_l1 hh_l1) hh_l2) hk_l2)).trans
        (mul_le_mul_of_nonneg_right hhhh_norm hb'_nn)
    linarith
  -- Step 4: Apply Lemma 11 (`lemma11_uh_bound`) to `h` and `k`!
  have h14 : 3 * l2Norm (fun x => u x - cert.v x) < 1 / 10000 := by
    have : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h6 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
    linarith
  have huh_le : l2Norm (conv u h) ≤ (101 / 1000) * a := by
    have h1 := lemma11_uh_bound cert hu_dens hu_l2 hu_sq hu_even hu_I hq_dens hq_l2 hq_sq hq_even hq_I
    dsimp only at h1
    nlinarith [h1, ha_le, ha_nn, h14]
  have huk_le1 : l2Norm (conv u k) ≤ b' := by
    have hsq := l2Sq_conv_le hu_dens.2.2.1 hk_l2
    have h1 : ∫ x, |u x| = 1 := by
      have : (fun x => |u x|) = u := by ext x; exact abs_of_nonneg (hu_dens.2.1 x)
      rw [this]; exact hu_dens.2.2.2
    rw [h1, one_pow, one_mul] at hsq
    exact Real.sqrt_le_sqrt hsq
  have hsqrtL_lt : Real.sqrt L < 123 / 100 := by
    calc Real.sqrt L < Real.sqrt ((123 / 100 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by unfold L; norm_num) (by unfold L; norm_num)
      _ = 123 / 100 := Real.sqrt_sq (by norm_num)
  -- First pass: `b' ≤ 2 * a ≤ 0.002`
  have hb'_le_2a : b' ≤ 2 * a := by
    by_cases hb0 : b' = 0
    · linarith
    · have hb_pos : 0 < b' := lt_of_le_of_ne hb'_nn (Ne.symm hb0)
      have h1 : (jConst / 4) * b' ^ 2 ≤ ((3 * (101 / 1000) + 3 * (123 / 100) * (1 / 1000) + L * (1 / 1000) ^ 2) * a) * b' := by
        have hmul1 : 3 * l2Norm (conv u h) * l2Norm (conv u k) ≤ 3 * ((101 / 1000) * a) * b' :=
          mul_le_mul (by linarith) huk_le1 (l2Norm_nonneg _) (by positivity)
        have ha2 : a ^ 2 ≤ (1 / 1000) * a := by nlinarith only [ha_le, ha_nn]
        have ha3 : a ^ 3 ≤ (1 / 1000) ^ 2 * a := by nlinarith only [ha_le, ha_nn, ha2]
        have hL_nn : (0 : ℝ) ≤ L := by unfold L; norm_num
        have hterm2 : 3 * Real.sqrt L * a ^ 2 ≤ 3 * (123 / 100) * ((1 / 1000) * a) := by
          nlinarith only [hsqrtL_lt, ha2, ha_nn, Real.sqrt_nonneg L]
        have hterm3 : L * a ^ 3 ≤ L * ((1 / 1000) ^ 2 * a) := by
          nlinarith only [hL_nn, ha3]
        nlinarith only [hmain_ineq, hmul1, hterm2, hterm3, hb'_nn]
      have h2 : (jConst / 4) * b' ≤ (3 * (101 / 1000) + 3 * (123 / 100) * (1 / 1000) + L * (1 / 1000) ^ 2) * a :=
        le_of_mul_le_mul_right (by linarith only [h1]) hb_pos
      unfold L at h2
      nlinarith only [h2, hj_gt, ha_nn, hb'_nn]
  -- Second pass: apply `lemma11_uh_bound` to `k` (`b' ≤ 0.002 ⇒ ‖u * k‖ ≤ 0.102 b'`)
  have huk_le2 : l2Norm (conv u k) ≤ (102 / 1000) * b' := by
    have h1 := lemma11_uh_bound cert hu_dens hu_l2 hu_sq hu_even hu_I hq'_dens hq'_l2 hq'_sq hq'_even hq'_I
    dsimp only at h1
    nlinarith only [h1, hb'_le_2a, ha_le, hb'_nn, h14]
  by_cases hb0 : b' = 0
  · linarith
  · have hb_pos : 0 < b' := lt_of_le_of_ne hb'_nn (Ne.symm hb0)
    have h1 : (jConst / 4) * b' ^ 2 ≤
        ((3 * (101 / 1000) * (102 / 1000) + 3 * (123 / 100) * (1 / 1000) + L * (1 / 1000) ^ 2) * a) * b' := by
      have hmul1 : 3 * l2Norm (conv u h) * l2Norm (conv u k) ≤ 3 * ((101 / 1000) * a) * ((102 / 1000) * b') :=
        mul_le_mul (by linarith) huk_le2 (l2Norm_nonneg _) (by positivity)
      have ha2 : a ^ 2 ≤ (1 / 1000) * a := by nlinarith only [ha_le, ha_nn]
      have ha3 : a ^ 3 ≤ (1 / 1000) ^ 2 * a := by nlinarith only [ha_le, ha_nn, ha2]
      have hL_nn : (0 : ℝ) ≤ L := by unfold L; norm_num
      have hterm2 : 3 * Real.sqrt L * a ^ 2 ≤ 3 * (123 / 100) * ((1 / 1000) * a) := by
        nlinarith only [hsqrtL_lt, ha2, ha_nn, Real.sqrt_nonneg L]
      have hterm3 : L * a ^ 3 ≤ L * ((1 / 1000) ^ 2 * a) := by
        nlinarith only [hL_nn, ha3]
      nlinarith only [hmain_ineq, hmul1, hterm2, hterm3, hb'_nn]
    have h2 : (jConst / 4) * b' ≤
        (3 * (101 / 1000) * (102 / 1000) + 3 * (123 / 100) * (1 / 1000) + L * (1 / 1000) ^ 2) * a :=
      le_of_mul_le_mul_right (by linarith only [h1]) hb_pos
    unfold L at h2
    nlinarith only [h2, hj_gt, ha_nn, hb'_nn]

/-- **Theorem 3(c) (`thm:iter`, Local Uniqueness of Even EL Solutions)**:
If `q` is an even density supported in `I` with `l2Sq q = 1`, `‖q - u‖ ≤ 10⁻³`, and
`q = (T_q - t)_+ / ∫_I (T_q - t)_+` on `I` for some `t ∈ ℝ`, then `q =ᵐ[volume] u`. -/
theorem theorem3_c_local_uniqueness (cert : TrialCertificate) {u q : ℝ → ℝ} {t : ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_I : ∀ x, x ∉ I → u x = 0)
    (hu_J : J u = jConst) (hj_gt : (72388 / 100000 : ℝ) < jConst)
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x))
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_even : IsEvenFn q) (hq_I : ∀ x, x ∉ I → q x = 0)
    (ha_le : l2Norm (fun x => q x - u x) ≤ 1 / 1000)
    (hZ_pos : 0 < ∫ y in I, max 0 (tripleConv q y - t))
    (hEL_q : ∀ x ∈ I, q x = max 0 (tripleConv q x - t) / ∫ y in I, max 0 (tripleConv q y - t)) :
    q =ᵐ[volume] u := by
  -- Show `⟨T_q, q - u⟩ ≥ 0` by the Cauchy–Schwarz maximizer argument
  set Z := ∫ y in I, max 0 (tripleConv q y - t)
  have hTq_l2 : HasFiniteL2 (tripleConv q) := hasFiniteL2_conv (isDensity_conv hq_dens hq_dens).2.2.1 hq_l2
  have hval_q : l2Inner (tripleConv q) q = t + Z := by
    unfold l2Inner
    have h1 : (fun x => tripleConv q x * q x) = fun x => t * q x + Z * (q x) ^ 2 := by
      ext x
      by_cases hx : x ∈ I
      · rw [hEL_q x hx]
        by_cases hpos : 0 ≤ tripleConv q x - t
        · rw [max_eq_right hpos]; field_simp [hZ_pos.ne']; ring
        · push Not at hpos; rw [max_eq_left hpos.le]; simp
      · rw [hq_I x hx]; simp
    rw [h1, integral_add (hq_dens.2.2.1.const_mul t) (hq_l2.integrable_sq.const_mul Z),
        integral_const_mul, integral_const_mul, hq_dens.2.2.2, mul_one]
    change t + Z * l2Sq q = t + Z
    rw [hq_sq, mul_one]
  have hval_u : l2Inner (tripleConv q) u ≤ t + Z := by
    have hstep : l2Inner (tripleConv q) u ≤ t + Z * l2Inner q u := by
      unfold l2Inner
      have hi_rhs : Integrable (fun x => t * u x + Z * (q x * u x)) volume :=
        integrable_fun_add (hu_dens.2.2.1.const_mul t) ((integrable_fun_mul hq_l2 hu_l2).const_mul Z)
      have hmono : ∫ x, tripleConv q x * u x ≤ ∫ x, (t * u x + Z * (q x * u x)) := by
        refine integral_mono (integrable_fun_mul hTq_l2 hu_l2) hi_rhs (fun x => ?_)
        by_cases hx : x ∈ I
        · rw [hEL_q x hx]
          have hZ_cancel : Z * (max 0 (tripleConv q x - t) / Z * u x) = max 0 (tripleConv q x - t) * u x := by
            field_simp [hZ_pos.ne']
          rw [hZ_cancel]
          have hle : tripleConv q x ≤ t + max 0 (tripleConv q x - t) := by
            have := le_max_right 0 (tripleConv q x - t); linarith
          nlinarith [hu_dens.2.1 x]
        · rw [hu_I x hx]; simp
      rw [integral_add (hu_dens.2.2.1.const_mul t) ((integrable_fun_mul hq_l2 hu_l2).const_mul Z),
          integral_const_mul, integral_const_mul, hu_dens.2.2.2, mul_one] at hmono
      exact hmono
    have hcs : l2Inner q u ≤ 1 := by
      have h := (le_abs_self _).trans (l2Inner_le_mul_l2Norm hq_l2 hu_l2)
      unfold l2Norm at h; rw [hq_sq, hu_sq, Real.sqrt_one, mul_one] at h; exact h
    nlinarith
  have hopt : 0 ≤ l2Inner (tripleConv q) (fun x => q x - u x) := by
    have hsub : l2Inner (tripleConv q) (fun x => q x - u x) =
        l2Inner (tripleConv q) q - l2Inner (tripleConv q) u := by
      unfold l2Inner
      have heq : (fun x => tripleConv q x * (q x - u x)) =
          fun x => tripleConv q x * q x - tripleConv q x * u x := by ext x; ring
      rw [heq, integral_sub (integrable_fun_mul hTq_l2 hq_l2) (integrable_fun_mul hTq_l2 hu_l2)]
    linarith
  have hcontr := theorem3_bc_one_step_contraction cert hu_dens hu_l2 hu_sq hu_even hu_I hu_J hj_gt
    hu_dist hu_EL_le hu_EL_eq hq_dens hq_l2 hq_sq hq_even hq_I ha_le hq_dens hq_l2 hq_sq hq_even hq_I hopt
  have h0 : l2Norm (fun x => q x - u x) = 0 :=
    le_antisymm (by linarith) (l2Norm_nonneg _)
  exact ae_eq_of_l2Norm_sub_eq_zero hq_l2 hu_l2 h0

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
