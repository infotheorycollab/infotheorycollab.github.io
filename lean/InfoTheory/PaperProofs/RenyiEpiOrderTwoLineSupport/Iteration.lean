import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.MainTheorems

/-!
# Theorem 3: Complete Iteration Operator, Fixed Point, n-Step Contraction, and Limit

Closes Handover Item 3 for Theorem 3 (`thm:iter`):
- Defines the canonical iteration operator `iterPsi` (selecting the threshold from
  `theorem3_a_threshold_and_maximizer`) and proves its well-definedness (independence of
  threshold choice up to a.e., and pointwise equality for continuous targets).
- Proves the fixed-point identity `iterPsi u = u` pointwise everywhere (part (a)).
- Proves the `n`-step geometric contraction `‖iterPsi^[n] q₀ - u‖ ≤ 5⁻ⁿ ‖q₀ - u‖` for any
  symmetric decreasing density `q₀` supported in `I` with `l2Sq q₀ = 1` and `‖q₀ - u‖ ≤ 10⁻³`,
  the specialization to `q₀ = v` (`‖iterPsi^[n] v - u‖ ≤ 1.4 × 10⁻⁴⁶ · 5⁻ⁿ`),
  the Lipschitz bound `|J q - J u| ≤ 4 ‖q - u‖`, and the limit
  `Tendsto (fun n => 1 / (2 * J (iterPsi^[n] q₀) ^ 2)) atTop (nhds cStar)` (part (b)).
- Assembles all three parts `(a)`, `(b)`, `(c)` into `theorem3_main`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- Predicate for admissible iterates in Theorem 3: symmetric decreasing density supported
in `I = [-3/4, 3/4]` with unit `L²` norm. -/
def IsIterAdmissible (q : ℝ → ℝ) : Prop :=
  IsDensity q ∧ HasFiniteL2 q ∧ IsSymmDecrOffZero q ∧ l2Sq q = 1 ∧ (∀ x, x ∉ I → q x = 0)

open Classical in
/-- Threshold `t = iterThreshold q` chosen via Theorem 3(a) so that `iterRatio q t = 1`. -/
def iterThreshold (q : ℝ → ℝ) : ℝ :=
  if h : IsIterAdmissible q then
    Classical.choose (theorem3_a_threshold_and_maximizer h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

open Classical in
/-- The iteration operator `Ψ(q)` of Theorem 3. -/
def iterPsi (q : ℝ → ℝ) : ℝ → ℝ :=
  if _h : IsIterAdmissible q then
    iterMap q (iterThreshold q)
  else q

lemma iterPsi_spec {q : ℝ → ℝ} (hq : IsIterAdmissible q) :
    iterThreshold q < tripleConv q 0 ∧
    iterRatio q (iterThreshold q) = 1 ∧
    IsIterAdmissible (iterPsi q) ∧
    (∀ z : ℝ → ℝ, IsDensity z → HasFiniteL2 z → l2Sq z = 1 → (∀ x, x ∉ I → z x = 0) →
      l2Inner (tripleConv q) z ≤ l2Inner (tripleConv q) (iterPsi q) ∧
      (l2Inner (tripleConv q) z = l2Inner (tripleConv q) (iterPsi q) → z =ᵐ[volume] iterPsi q)) := by
  have hspec := Classical.choose_spec
    (theorem3_a_threshold_and_maximizer hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2)
  have ht : iterThreshold q =
      Classical.choose (theorem3_a_threshold_and_maximizer hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2) :=
    dif_pos hq
  have hpsi : iterPsi q = iterMap q (iterThreshold q) := dif_pos hq
  rw [hpsi, ht]
  exact ⟨hspec.1, hspec.2.1, ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1.offZero,
    hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1⟩, hspec.2.2.2.2.2.2.2⟩

/-- **Theorem 3(a) fixed-point identity**: `iterMap u (jConst / 2) = u` pointwise, and
`iterPsi u = u` pointwise everywhere for the continuous i.i.d. maximizer `u`. -/
theorem iterPsi_fixed_point {u : ℝ → ℝ}
    (hu_adm : IsIterAdmissible u) (hu_cont : Continuous u)
    (hj_pos : 0 < jConst)
    (hu_EL : ∀ x, u x = max 0 (2 * tripleConv u x / jConst - 1)) :
    iterMap u (jConst / 2) = u ∧ iterPsi u = u := by
  have hu_dens := hu_adm.1
  have hu_l2 := hu_adm.2.1
  have hu_sd := hu_adm.2.2.1
  have hu_sq := hu_adm.2.2.2.1
  have hu_I := hu_adm.2.2.2.2
  have hhalf_pos : 0 < jConst / 2 := half_pos hj_pos
  -- Step 1: `max 0 (tripleConv u x - jConst / 2) = (jConst / 2) * u x` for all `x`
  have hpos_part : ∀ x, max 0 (tripleConv u x - jConst / 2) = (jConst / 2) * u x := by
    intro x
    rw [hu_EL x]
    have hmul : tripleConv u x - jConst / 2 = (jConst / 2) * (2 * tripleConv u x / jConst - 1) := by
      field_simp [hj_pos.ne']
    rw [hmul, mul_max_of_nonneg _ _ hhalf_pos.le, mul_zero]
  -- Step 2: `∫ y in I, max 0 (tripleConv u y - jConst / 2) = jConst / 2`
  have hint_I : ∫ y in I, u y = 1 := by
    rw [← hu_dens.2.2.2, ← integral_indicator measurableSet_I]
    congr 1; ext y
    by_cases hy : y ∈ I
    · simp [hy]
    · simp [hy, hu_I y hy]
  have hZ_eq : ∫ y in I, max 0 (tripleConv u y - jConst / 2) = jConst / 2 := by
    simp_rw [hpos_part]
    rw [integral_const_mul, hint_I, mul_one]
  -- Step 3: `iterMap u (jConst / 2) = u` pointwise everywhere
  have hmap_eq : iterMap u (jConst / 2) = u := by
    ext x; unfold iterMap
    by_cases hx : x ∈ I
    · rw [if_pos hx, hpos_part x, hZ_eq, mul_div_cancel_left₀ _ hhalf_pos.ne']
    · rw [if_neg hx, hu_I x hx]
  refine ⟨hmap_eq, ?_⟩
  -- Step 4: `u` maximizes `z ↦ ⟨T_u, z⟩`, so `u =ᵐ[volume] iterPsi u`
  obtain ⟨ht_lt, ht_ratio, hpsi_adm, hpsi_max⟩ := iterPsi_spec hu_adm
  have hTu_l2 : HasFiniteL2 (tripleConv u) :=
    hasFiniteL2_conv (isDensity_conv hu_dens hu_dens).2.2.1 hu_l2
  have hle1 : l2Inner (tripleConv u) u ≤ l2Inner (tripleConv u) (iterPsi u) :=
    (hpsi_max u hu_dens hu_l2 hu_sq hu_I).1
  have hle2 : l2Inner (tripleConv u) (iterPsi u) ≤ l2Inner (tripleConv u) u := by
    -- By the EL equation, `T_u x ≤ (j/2)(1 + u x)` everywhere, with equality when `u x > 0`
    have hval_u : l2Inner (tripleConv u) u = jConst := by
      unfold l2Inner
      have heq : (fun x => tripleConv u x * u x) = fun x => (jConst / 2) * u x + (jConst / 2) * (u x) ^ 2 := by
        ext x
        by_cases hux : 0 < u x
        · have hpos : 0 < 2 * tripleConv u x / jConst - 1 := by
            by_contra hle; push Not at hle
            have := hu_EL x; rw [max_eq_left hle] at this; linarith
          have h1 : u x = 2 * tripleConv u x / jConst - 1 := by
            rw [hu_EL x, max_eq_right hpos.le]
          have h2 : tripleConv u x = (jConst / 2) * (1 + u x) := by
            rw [h1]; field_simp [hj_pos.ne']; ring
          rw [h2]; ring
        · have hu0 : u x = 0 := le_antisymm (not_lt.mp hux) (hu_dens.2.1 x)
          simp [hu0]
      rw [heq, integral_add (hu_dens.2.2.1.const_mul _) (hu_l2.integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul, hu_dens.2.2.2]
      change (jConst / 2) * 1 + (jConst / 2) * l2Sq u = jConst
      rw [hu_sq]; ring
    have hval_psi : l2Inner (tripleConv u) (iterPsi u) ≤ jConst := by
      unfold l2Inner
      have hi_rhs : Integrable (fun x => (jConst / 2) * iterPsi u x + (jConst / 2) * (u x * iterPsi u x)) volume :=
        integrable_fun_add (hpsi_adm.1.2.2.1.const_mul _)
          ((integrable_fun_mul hu_l2 hpsi_adm.2.1).const_mul _)
      have hmono : ∫ x, tripleConv u x * iterPsi u x ≤
          ∫ x, ((jConst / 2) * iterPsi u x + (jConst / 2) * (u x * iterPsi u x)) := by
        refine integral_mono (integrable_fun_mul hTu_l2 hpsi_adm.2.1) hi_rhs (fun x => ?_)
        have hEL_le : tripleConv u x ≤ (jConst / 2) * (1 + u x) := by
          have h1 : 2 * tripleConv u x / jConst - 1 ≤ u x := by
            rw [hu_EL x]; exact le_max_right _ _
          have h2 := mul_le_mul_of_nonneg_left h1 hhalf_pos.le
          have h3 : (jConst / 2) * (2 * tripleConv u x / jConst - 1) = tripleConv u x - jConst / 2 := by
            field_simp [hj_pos.ne']
          linarith
        nlinarith [hpsi_adm.1.2.1 x]
      rw [integral_add (hpsi_adm.1.2.2.1.const_mul _)
            ((integrable_fun_mul hu_l2 hpsi_adm.2.1).const_mul _),
          integral_const_mul, integral_const_mul, hpsi_adm.1.2.2.2, mul_one] at hmono
      have hcs : l2Inner u (iterPsi u) ≤ 1 := by
        have h := (le_abs_self _).trans (l2Inner_le_mul_l2Norm hu_l2 hpsi_adm.2.1)
        unfold l2Norm at h
        rw [hu_sq, hpsi_adm.2.2.2.1, Real.sqrt_one, mul_one] at h
        exact h
      change ∫ x, tripleConv u x * iterPsi u x ≤ jConst
      unfold l2Inner at hcs
      nlinarith
    linarith
  have hae : u =ᵐ[volume] iterPsi u := (hpsi_max u hu_dens hu_l2 hu_sq hu_I).2 (le_antisymm hle1 hle2)
  -- Step 5: Upgrade a.e. equality to pointwise equality on `ℝ` using continuity on `I`!
  set t := iterThreshold u
  set Z := ∫ y in I, max 0 (tripleConv u y - t)
  have hpsi_def : iterPsi u = iterMap u t := dif_pos hu_adm
  have hTu_cont : Continuous (tripleConv u) :=
    continuous_conv_of_hasFiniteL2 (hasFiniteL2_conv hu_dens.2.2.1 hu_l2) hu_l2
  have hg_cont : Continuous (fun x => max 0 (tripleConv u x - t) / Z) :=
    (continuous_const.max (hTu_cont.sub continuous_const)).div_const Z
  -- `u` and `g` are continuous on `ℝ` and agree a.e. on `Ioo (-3/4) (3/4)`, hence agree on `Icc (-3/4) (3/4) = I`!
  have hae_Ioo : ∀ᵐ x ∂(volume.restrict (Ioo (-(3 / 4 : ℝ)) (3 / 4))),
      u x = max 0 (tripleConv u x - t) / Z := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, hpsi_def]; unfold iterMap
    have hmemI : x ∈ I := Ioo_subset_Icc_self hmem
    rw [if_pos hmemI]
  have heq_Ioo : EqOn u (fun x => max 0 (tripleConv u x - t) / Z) (Ioo (-(3 / 4 : ℝ)) (3 / 4)) :=
    Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo hu_cont.continuousOn hg_cont.continuousOn
  have heq_I : EqOn u (fun x => max 0 (tripleConv u x - t) / Z) I := by
    have hcl : closure (Ioo (-(3 / 4 : ℝ)) (3 / 4)) = I := by
      unfold I; exact closure_Ioo (by norm_num)
    rw [← hcl]
    exact heq_Ioo.closure hu_cont hg_cont
  ext x
  rw [hpsi_def]; unfold iterMap
  by_cases hx : x ∈ I
  · rw [if_pos hx]; exact (heq_I hx).symm
  · rw [if_neg hx, hu_I x hx]

/-- Lipschitz continuity of `J(q) = ‖q * q‖₂²` on unit-norm densities:
`|J q - J u| ≤ 4 * ‖q - u‖₂`. -/
lemma abs_J_sub_le {q u : ℝ → ℝ}
    (hq : IsDensity q) (hq2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hu : IsDensity u) (hu2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1) :
    |J q - J u| ≤ 4 * l2Norm (fun x => q x - u x) := by
  have hqq_l2 : HasFiniteL2 (conv q q) := hasFiniteL2_conv hq.2.2.1 hq2
  have huu_l2 : HasFiniteL2 (conv u u) := hasFiniteL2_conv hu.2.2.1 hu2
  have hsum_l2 : HasFiniteL2 (fun x => conv q q x + conv u u x) := hasFiniteL2_fun_add hqq_l2 huu_l2
  have hsub_l2 : HasFiniteL2 (fun x => conv q q x - conv u u x) := hasFiniteL2_fun_sub hqq_l2 huu_l2
  -- `J q - J u = ⟨q*q + u*u, q*q - u*u⟩`
  have hdiff_eq : J q - J u =
      l2Inner (fun x => conv q q x + conv u u x) (fun x => conv q q x - conv u u x) := by
    unfold J l2Sq l2Inner
    rw [← integral_sub hqq_l2.integrable_sq huu_l2.integrable_sq]
    congr 1; ext x; ring
  have hcs := l2Inner_le_mul_l2Norm hsum_l2 hsub_l2
  rw [← hdiff_eq] at hcs
  -- `‖q*q‖ ≤ 1` and `‖u*u‖ ≤ 1`, so `‖q*q + u*u‖ ≤ 2`
  have hqq_norm : l2Norm (conv q q) ≤ 1 := by
    have h := l2Sq_conv_le_min hq hq2 hq hq2
    rw [hq_sq, min_self] at h
    unfold l2Norm
    calc Real.sqrt (l2Sq (conv q q)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
      _ = 1 := Real.sqrt_one
  have huu_norm : l2Norm (conv u u) ≤ 1 := by
    have h := l2Sq_conv_le_min hu hu2 hu hu2
    rw [hu_sq, min_self] at h
    unfold l2Norm
    calc Real.sqrt (l2Sq (conv u u)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
      _ = 1 := Real.sqrt_one
  have hsum_norm : l2Norm (fun x => conv q q x + conv u u x) ≤ 2 := by
    have htri := l2Norm_add_le hqq_l2 huu_l2
    linarith
  -- `q*q - u*u = (q + u) * (q - u)`
  have hconv_diff : (fun x => conv q q x - conv u u x) =
      conv (fun x => q x + u x) (fun x => q x - u x) := by
    ext x; unfold conv
    have h1 := integrable_fun_mul hq2 (hasFiniteL2_comp_sub_left hq2 x)
    have h2 := integrable_fun_mul hq2 (hasFiniteL2_comp_sub_left hu2 x)
    have h3 := integrable_fun_mul hu2 (hasFiniteL2_comp_sub_left hq2 x)
    have h4 := integrable_fun_mul hu2 (hasFiniteL2_comp_sub_left hu2 x)
    have hcomm : ∫ y, q y * u (x - y) = ∫ y, u y * q (x - y) := congr_fun (conv_comm q u) x
    have hexp : (fun y => (q y + u y) * (q (x - y) - u (x - y))) =
        fun y => (q y * q (x - y) - u y * u (x - y)) + (u y * q (x - y) - q y * u (x - y)) := by
      ext y; ring
    rw [hexp, integral_add (integrable_fun_sub h1 h4) (integrable_fun_sub h3 h2),
        integral_sub h1 h4, integral_sub h3 h2, hcomm, sub_self, add_zero]
  have hsub_norm : l2Norm (fun x => conv q q x - conv u u x) ≤ 2 * l2Norm (fun x => q x - u x) := by
    rw [hconv_diff]
    have hqu_l1 : Integrable (fun x => q x + u x) volume := hq.2.2.1.add hu.2.2.1
    have hdiff_l2 : HasFiniteL2 (fun x => q x - u x) := hasFiniteL2_fun_sub hq2 hu2
    have hyoung := l2Sq_conv_le hqu_l1 hdiff_l2
    have hl1 : ∫ y, |q y + u y| = 2 := by
      have habs : (fun y => |q y + u y|) = fun y => q y + u y := by
        ext y; exact abs_of_nonneg (add_nonneg (hq.2.1 y) (hu.2.1 y))
      rw [habs, integral_add hq.2.2.1 hu.2.2.1, hq.2.2.2, hu.2.2.2]; norm_num
    rw [hl1] at hyoung
    unfold l2Norm
    calc Real.sqrt (l2Sq (conv (fun x => q x + u x) (fun x => q x - u x)))
        ≤ Real.sqrt (2 ^ 2 * l2Sq (fun x => q x - u x)) := Real.sqrt_le_sqrt hyoung
      _ = 2 * Real.sqrt (l2Sq (fun x => q x - u x)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  calc |J q - J u|
      ≤ l2Norm (fun x => conv q q x + conv u u x) * l2Norm (fun x => conv q q x - conv u u x) := hcs
    _ ≤ 2 * (2 * l2Norm (fun x => q x - u x)) :=
        mul_le_mul hsum_norm hsub_norm (l2Norm_nonneg _) (by norm_num)
    _ = 4 * l2Norm (fun x => q x - u x) := by ring

/-- **Theorem 3(b) (`n`-step geometric contraction and convergence of `1 / (2 J(q_n)²) → c*`)**:
For any symmetric decreasing density `q₀` supported in `I` with `l2Sq q₀ = 1` and
`‖q₀ - u‖ ≤ 10⁻³`, the iterates `q_n = iterPsi^[n] q₀` stay admissible, satisfy
`‖q_n - u‖ ≤ 5⁻ⁿ ‖q₀ - u‖` for all `n : ℕ`, and `1 / (2 * J(q_n)²) → cStar`. -/
theorem theorem3_b_n_step_and_limit (cert : TrialCertificate) {u q₀ : ℝ → ℝ}
    (hu_adm : IsIterAdmissible u)
    (hu_J : J u = jConst) (hj_gt : (72388 / 100000 : ℝ) < jConst)
    (hcStar : cStar = 1 / (2 * jConst ^ 2))
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x))
    (hq0_adm : IsIterAdmissible q₀)
    (hq0_dist : l2Norm (fun x => q₀ x - u x) ≤ 1 / 1000) :
    (∀ n : ℕ, IsIterAdmissible (iterPsi^[n] q₀) ∧
      l2Norm (fun x => iterPsi^[n] q₀ x - u x) ≤
        (1 / 5 : ℝ) ^ n * l2Norm (fun x => q₀ x - u x)) ∧
    Tendsto (fun n : ℕ => 1 / (2 * J (iterPsi^[n] q₀) ^ 2)) atTop (nhds cStar) := by
  have hind : ∀ n : ℕ, IsIterAdmissible (iterPsi^[n] q₀) ∧
      l2Norm (fun x => iterPsi^[n] q₀ x - u x) ≤
        (1 / 5 : ℝ) ^ n * l2Norm (fun x => q₀ x - u x) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hq0_adm, le_rfl⟩
    | succ k ih =>
      obtain ⟨hk_adm, hk_dist⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨_, _, hnext_adm, hnext_max⟩ := iterPsi_spec hk_adm
      have hk_le : l2Norm (fun x => iterPsi^[k] q₀ x - u x) ≤ 1 / 1000 := by
        have hpow : (1 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc l2Norm (fun x => iterPsi^[k] q₀ x - u x)
            ≤ (1 / 5 : ℝ) ^ k * l2Norm (fun x => q₀ x - u x) := hk_dist
          _ ≤ 1 * (1 / 1000) := mul_le_mul hpow hq0_dist (l2Norm_nonneg _) (by norm_num)
          _ = 1 / 1000 := one_mul _
      have hopt : 0 ≤ l2Inner (tripleConv (iterPsi^[k] q₀)) (fun x => iterPsi (iterPsi^[k] q₀) x - u x) := by
        have hTq_l2 : HasFiniteL2 (tripleConv (iterPsi^[k] q₀)) :=
          hasFiniteL2_conv (isDensity_conv hk_adm.1 hk_adm.1).2.2.1 hk_adm.2.1
        have hsub : l2Inner (tripleConv (iterPsi^[k] q₀)) (fun x => iterPsi (iterPsi^[k] q₀) x - u x) =
            l2Inner (tripleConv (iterPsi^[k] q₀)) (iterPsi (iterPsi^[k] q₀)) -
            l2Inner (tripleConv (iterPsi^[k] q₀)) u := by
          unfold l2Inner
          have heq : (fun x => tripleConv (iterPsi^[k] q₀) x * (iterPsi (iterPsi^[k] q₀) x - u x)) =
              fun x => tripleConv (iterPsi^[k] q₀) x * iterPsi (iterPsi^[k] q₀) x -
                tripleConv (iterPsi^[k] q₀) x * u x := by ext x; ring
          rw [heq, integral_sub (integrable_fun_mul hTq_l2 hnext_adm.2.1)
            (integrable_fun_mul hTq_l2 hu_adm.2.1)]
        have hle := (hnext_max u hu_adm.1 hu_adm.2.1 hu_adm.2.2.2.1 hu_adm.2.2.2.2).1
        linarith
      have hstep := theorem3_bc_one_step_contraction cert
        hu_adm.1 hu_adm.2.1 hu_adm.2.2.2.1 hu_adm.2.2.1.1 hu_adm.2.2.2.2
        hu_J hj_gt hu_dist hu_EL_le hu_EL_eq
        hk_adm.1 hk_adm.2.1 hk_adm.2.2.2.1 hk_adm.2.2.1.1 hk_adm.2.2.2.2 hk_le
        hnext_adm.1 hnext_adm.2.1 hnext_adm.2.2.2.1 hnext_adm.2.2.1.1 hnext_adm.2.2.2.2 hopt
      refine ⟨hnext_adm, ?_⟩
      calc l2Norm (fun x => iterPsi (iterPsi^[k] q₀) x - u x)
          ≤ (1 / 5 : ℝ) * l2Norm (fun x => iterPsi^[k] q₀ x - u x) := hstep
        _ ≤ (1 / 5 : ℝ) * ((1 / 5 : ℝ) ^ k * l2Norm (fun x => q₀ x - u x)) :=
            mul_le_mul_of_nonneg_left hk_dist (by norm_num)
        _ = (1 / 5 : ℝ) ^ (k + 1) * l2Norm (fun x => q₀ x - u x) := by rw [pow_succ']; ring
  refine ⟨hind, ?_⟩
  -- Show `J (iterPsi^[n] q₀) → jConst` via `|J q_n - J u| ≤ 4 ‖q_n - u‖`
  have hJ_tend : Tendsto (fun n : ℕ => J (iterPsi^[n] q₀)) atTop (nhds jConst) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_tend : Tendsto (fun n : ℕ => (1 / 5 : ℝ) ^ n * (4 * l2Norm (fun x => q₀ x - u x))) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 5 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h0.mul_const (4 * l2Norm (fun x => q₀ x - u x))
    rw [Metric.tendsto_atTop] at hpow_tend
    obtain ⟨N, hN⟩ := hpow_tend ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, ← hu_J]
    have hlip := abs_J_sub_le (hind n).1.1 (hind n).1.2.1 (hind n).1.2.2.2.1
      hu_adm.1 hu_adm.2.1 hu_adm.2.2.2.1
    have hdist_n := (hind n).2
    have hbound : |J (iterPsi^[n] q₀) - J u| ≤ (1 / 5 : ℝ) ^ n * (4 * l2Norm (fun x => q₀ x - u x)) := by
      linarith
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity [l2Norm_nonneg (fun x => q₀ x - u x)])] at hlt
    exact hbound.trans_lt hlt
  rw [hcStar]
  have hden_tend : Tendsto (fun n : ℕ => 2 * J (iterPsi^[n] q₀) ^ 2) atTop (nhds (2 * jConst ^ 2)) :=
    (hJ_tend.pow 2).const_mul 2
  have hden_ne : 2 * jConst ^ 2 ≠ 0 := by positivity
  simpa only [one_div] using hden_tend.inv₀ hden_ne

/-- Specialization of Theorem 3(b) to `q₀ = v`:
`‖iterPsi^[n] v - u‖ ≤ 1.4 × 10⁻⁴⁶ · 5⁻ⁿ` and `1 / (2 J(iterPsi^[n] v)²) → c*`. -/
theorem theorem3_b_from_trial (cert : TrialCertificate) {u : ℝ → ℝ}
    (hu_adm : IsIterAdmissible u)
    (hu_J : J u = jConst) (hj_gt : (72388 / 100000 : ℝ) < jConst)
    (hcStar : cStar = 1 / (2 * jConst ^ 2))
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x)) :
    (∀ n : ℕ, IsIterAdmissible (iterPsi^[n] cert.v) ∧
      l2Norm (fun x => iterPsi^[n] cert.v x - u x) ≤
        ((14 / 10) * (10 : ℝ) ^ (-46 : ℤ)) * (1 / 5 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => 1 / (2 * J (iterPsi^[n] cert.v) ^ 2)) atTop (nhds cStar) := by
  have hv_I : ∀ x, x ∉ I → cert.v x = 0 := fun x hx => by
    apply cert.v_supp x
    unfold I at hx; rw [Set.mem_Icc, not_and_or] at hx
    rcases hx with h1 | h2
    · push Not at h1; rw [abs_of_neg (by linarith)]; linarith [cert.r_lt]
    · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith [cert.r_lt]
  have hv_adm : IsIterAdmissible cert.v :=
    ⟨cert.v_density, cert.v_l2, cert.v_symmDecr.offZero, cert.v_l2Sq, hv_I⟩
  have hsymm : l2Norm (fun x => cert.v x - u x) = l2Norm (fun x => u x - cert.v x) := by
    unfold l2Norm l2Sq; congr 2; ext x; ring
  have hv_le : l2Norm (fun x => cert.v x - u x) ≤ 1 / 1000 := by
    rw [hsymm]
    have hpow : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-6 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h6 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
    linarith
  obtain ⟨hind, hlim⟩ := theorem3_b_n_step_and_limit cert hu_adm hu_J hj_gt hcStar
    hu_dist hu_EL_le hu_EL_eq hv_adm hv_le
  refine ⟨fun n => ⟨(hind n).1, ?_⟩, hlim⟩
  have h1 := (hind n).2
  rw [hsymm] at h1
  calc l2Norm (fun x => iterPsi^[n] cert.v x - u x)
      ≤ (1 / 5 : ℝ) ^ n * l2Norm (fun x => u x - cert.v x) := h1
    _ ≤ (1 / 5 : ℝ) ^ n * ((14 / 10) * (10 : ℝ) ^ (-46 : ℤ)) :=
        mul_le_mul_of_nonneg_left hu_dist.le (by positivity)
    _ = ((14 / 10) * (10 : ℝ) ^ (-46 : ℤ)) * (1 / 5 : ℝ) ^ n := by ring

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
