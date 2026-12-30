import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Iteration
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ImbalanceBoxes
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Burchard

/-!
# Complete Top-Level Assembly of Lemma 8 and Theorems 1, 2, and 3

Closes Handover Items 1–4 by assembling the complete top-level declarations from the base
hypotheses (`TrialCertificate`, `ImbalanceBoxCertificate`, `RieszRearrangement` +
`RieszEquimeasurable`, and `BurchardSetEquality`):
- `lemma8_imbalance_cert`: Lemma 8 directly from the finite box certificate `ImbalanceBoxCertificate`.
- `theorem1_complete`: Theorem 1 (parts (i)–(iv) and uniqueness of `u`) directly from
  `ImbalanceBoxCertificate` and set-level `BurchardSetEquality`.
- `theorem2_complete`: Theorem 2 assembled from `theorem1_complete`, `prop1_iid_bounds`, and
  `theorem2_value_bounds` in a single declaration.
- `theorem3_complete`: Theorem 3 (parts (a), (b) with `Ψ(u) = u`, `n`-step contraction,
  `q₀ = v` specialization, `1 / (2 J(q_n)²) → c*`, and (c) local uniqueness) in a single declaration.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- **Lemma 8 (`lem:imbalance`, from finite box certificate)**:
Every symmetric decreasing minimizing pair `(f, g)` satisfies
`max (l2Sq f) (l2Sq g) / min (l2Sq f) (l2Sq g) < 1.05`. -/
theorem lemma8_imbalance_cert (cert : TrialCertificate) (boxCert : ImbalanceBoxCertificate)
    {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecr g)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g') :
    max (l2Sq f) (l2Sq g) / min (l2Sq f) (l2Sq g) < 105 / 100 :=
  lemma8_imbalance cert (imbalanceBoxCover_of_certificate boxCert) hf hf2 hf_sd hg hg2 hg_sd hmin

/-- **Theorem 1 (`thm:main`, Complete)**:
From the two finite numeric certificates (`TrialCertificate`, `ImbalanceBoxCertificate`)
and the two cited published theorems (`RieszRearrangement` + `RieszEquimeasurable` [Lieb–Loss Thm. 3.7],
and set-level `BurchardSetEquality` [Burchard 1996, Thm. 1]):
Establishes existence and uniqueness of `u` and parts (i)–(iv) of Theorem 1. -/
theorem theorem1_complete
    (cert : TrialCertificate) (boxCert : ImbalanceBoxCertificate)
    (riesz : RieszRearrangement) (heq : RieszEquimeasurable riesz)
    (burch : BurchardSetEquality) :
    ∃ u : ℝ → ℝ,
      IsDensity u ∧ HasFiniteL2 u ∧ IsSymmDecr u ∧ Continuous u ∧
      l2Sq u = 1 ∧ J u = jConst ∧
      radius u ≤ 73 / 100 ∧
      (∀ x y, 0 ≤ x → x < y → y ≤ radius u → u y < u x) ∧
      (∀ x, u x = max 0 (2 * tripleConv u x / jConst - 1)) ∧
      l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ) ∧
      (∀ u', IsDensity u' → HasFiniteL2 u' → IsSymmDecrOffZero u' →
        l2Sq u' = 1 → J u' = jConst → u' =ᵐ[volume] u) ∧
      cStar = 1 / (2 * jConst ^ 2) ∧
      (∀ f g : ℝ → ℝ, IsDensity f → HasFiniteL2 f → IsDensity g → HasFiniteL2 g →
        (Phi f g = cStar ↔
          ∃ s a b : ℝ, 0 < s ∧ f =ᵐ[volume] translate a (dilate s u) ∧
            g =ᵐ[volume] translate b (dilate s u))) ∧
      (∀ f : ℝ → ℝ, IsDensity f → HasFiniteL2 f →
        (J f / l2Sq f = jConst ↔
          ∃ s a : ℝ, 0 < s ∧ f =ᵐ[volume] translate a (dilate s u))) := by
  obtain ⟨u, hd, h2, hsd, hc, hn, hj, hr, hstrict, hel, hdist, huniq, hrest⟩ :=
    theorem1_main cert (imbalanceBoxCover_of_certificate boxCert) riesz
      (burchardEquality_of_set heq burch)
  refine ⟨u, hd, h2, hsd, hc, hn, hj, hr, hstrict, hel, hdist, ?_, hrest⟩
  -- The competitor has no assumed continuity or finite bound at zero.
  intro f hf hf2 hfs hfn hfj
  obtain ⟨_, _, _, _, _, _, _, hJ, hmax, _⟩ := lemma1_c_attainment riesz
  rw [hJ] at hmax
  have hfmax : ∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J f := by
    rw [hfj]; exact hmax
  obtain ⟨_, _, hae, hcont, _⟩ := lemma2_b_EL hf hf2 hfs.1 hfn hfmax
  let g := fun x => max 0 (2 * tripleConv f x / J f - 1)
  change f =ᵐ[volume] g at hae
  have hg : IsDensity g :=
    ⟨hcont.aestronglyMeasurable, fun _ => le_max_left _ _, hf.2.2.1.congr hae,
      (integral_congr_ae hae.symm).trans hf.2.2.2⟩
  have hgn : l2Sq g = 1 := by
    refine Eq.trans (b := l2Sq f) ?_ hfn
    unfold l2Sq
    exact integral_congr_ae (hae.symm.mono fun x hx => by dsimp only; rw [hx])
  have hconv : conv g g = conv f f := by
    ext x; unfold conv
    have hsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hae.symm
    exact integral_congr_ae (hae.symm.mp (hsub.mono fun y hy hz => by
      simp only [Function.comp_apply] at hy
      dsimp only
      rw [hy, hz]))
  have hgj : J g = jConst := by unfold J; rw [hconv]; exact hfj
  have he := huniq g hg (hf2.ae_eq hae) (symmDecr_of_cont_ae_Ioi hfs.1 hfs.2 hcont hae)
    hcont hgn hgj (by rw [hgj]; exact hmax)
  rw [← he]; exact hae

/-- Helper: `tripleConv cert.v` is symmetric decreasing. -/
private lemma tripleConv_v_symmDecr (cert : TrialCertificate) :
    IsSymmDecr (tripleConv cert.v) := by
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
  have hvv_sd := conv_isSymmDecr cert.v_density.2.1 cert.v_symmDecr cert.v_l2 hv_bdd
    cert.v_density.2.1 cert.v_symmDecr cert.v_l2 hv_bdd
  have hvv_nn : ∀ x, 0 ≤ conv cert.v cert.v x :=
    fun x => integral_nonneg fun y => mul_nonneg (cert.v_density.2.1 y) (cert.v_density.2.1 (x - y))
  have hvv_l2 : HasFiniteL2 (conv cert.v cert.v) := hasFiniteL2_conv cert.v_density.2.2.1 cert.v_l2
  exact conv_isSymmDecr hvv_nn hvv_sd hvv_l2 hvv_bdd cert.v_density.2.1 cert.v_symmDecr cert.v_l2 hv_bdd

set_option maxRecDepth 2000 in
/-- **Theorem 2 (`thm:digits`, Complete Analytic Value Bounds)**:
Assembles `theorem1_complete`, `prop1_iid_bounds`, and `theorem2_value_bounds` from the base
hypotheses into a single top-level declaration:
`0 ≤ j - J(v) ≤ 4 L ε² / 0.42 < 1.9 × 10⁻⁹³`, `c* = 1 / (2 j²)`, and
`1 / (2 (J(v) + 4 L ε² / 0.42)²) ≤ c* ≤ 1 / (2 J(v)²)`. -/
theorem theorem2_complete
    (cert : TrialCertificate) (boxCert : ImbalanceBoxCertificate)
    (riesz : RieszRearrangement) (heq : RieszEquimeasurable riesz)
    (burch : BurchardSetEquality) :
    0 ≤ jConst - J cert.v ∧
    jConst - J cert.v ≤ 4 * L * eps_cert ^ 2 / (42 / 100) ∧
    jConst - J cert.v < (19 / 10) * (10 : ℝ) ^ (-93 : ℤ) ∧
    cStar = 1 / (2 * jConst ^ 2) ∧
    1 / (2 * (J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100)) ^ 2) ≤ cStar ∧
    cStar ≤ 1 / (2 * J cert.v ^ 2) := by
  obtain ⟨u, hu_dens, hu_l2, hu_sd, _, hu_sq, hu_J, _, _, _, _, _, hcStar_eq, _, _⟩ :=
    theorem1_complete cert boxCert riesz heq burch
  obtain ⟨u₀, hu₀_dens, hu₀_l2, hu₀_sd, _, _, hu₀_sq, hu₀_J, hu₀_max, hu₀_EL⟩ :=
    lemma1_c_attainment riesz
  have hj_ge : J cert.v ≤ jConst := by
    rw [← hu₀_J]
    have := hu₀_max cert.v cert.v_density cert.v_l2 (by rw [cert.v_l2Sq]; norm_num)
    rwa [cert.v_l2Sq, div_one] at this
  obtain ⟨_, hu₀_I, hu₀_loc⟩ := lemma9_local_iid cert hu₀_dens hu₀_l2 hu₀_sd hu₀_sq hu₀_max hu₀_EL
  obtain ⟨_, _, hj_ub1, hj_ub2⟩ :=
    prop1_iid_bounds cert hu₀_dens hu₀_l2 hu₀_sq hu₀_sd.1 hu₀_I hu₀_J hj_ge hu₀_loc
      (tripleConv_v_symmDecr cert)
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem2_value_bounds cert hcStar_eq hj_ge hj_ub1 (hj_ub1.trans_lt hj_ub2)
  exact ⟨h1, h2, h3, hcStar_eq, h4, h5⟩

/-- **Theorem 3 (`thm:iter`, Complete Parts (a), (b), and (c))**:
Assembles all three parts of Theorem 3 from the base hypotheses for the unique maximizer `u`:
- (a) For every admissible `q`, threshold exists, `iterPsi q` is the unique maximizer of
  `⟨T_q, z⟩` on admissible densities in `I`, is symmetric decreasing, and `iterPsi u = u`.
- (b) For every admissible `q₀` with `‖q₀ - u‖ ≤ 10⁻³`, `q_n = iterPsi^[n] q₀` satisfies
  `‖q_n - u‖ ≤ 5⁻ⁿ ‖q₀ - u‖` and `1 / (2 J(q_n)²) → c*`; in particular for `q₀ = v`,
  `‖iterPsi^[n] v - u‖ ≤ 1.4 × 10⁻⁴⁶ · 5⁻ⁿ` and `1 / (2 J(iterPsi^[n] v)²) → c*`.
- (c) Any even density `q` supported in `I` with `l2Sq q = 1`, `‖q - u‖ ≤ 10⁻³`, and
  `q = (T_q - t)_+ / ∫_I (T_q - t)_+` on `I` satisfies `q =ᵐ[volume] u`. -/
theorem theorem3_complete
    (cert : TrialCertificate) (boxCert : ImbalanceBoxCertificate)
    (riesz : RieszRearrangement) (heq : RieszEquimeasurable riesz)
    (burch : BurchardSetEquality) :
    ∃ u : ℝ → ℝ,
      IsIterAdmissible u ∧ Continuous u ∧ J u = jConst ∧
      -- Part (a): threshold existence, unique maximizer, symmetric decreasing, and `Ψ(u) = u`
      (∀ q, IsIterAdmissible q →
        iterThreshold q < tripleConv q 0 ∧
        iterRatio q (iterThreshold q) = 1 ∧
        IsIterAdmissible (iterPsi q) ∧
        (∀ z, IsDensity z → HasFiniteL2 z → l2Sq z = 1 → (∀ x, x ∉ I → z x = 0) →
          l2Inner (tripleConv q) z ≤ l2Inner (tripleConv q) (iterPsi q) ∧
          (l2Inner (tripleConv q) z = l2Inner (tripleConv q) (iterPsi q) → z =ᵐ[volume] iterPsi q))) ∧
      iterPsi u = u ∧
      -- Part (b): `n`-step contraction + limit `1 / (2 J(q_n)²) → c*`, and `q₀ = v` specialization
      (∀ q₀, IsIterAdmissible q₀ → l2Norm (fun x => q₀ x - u x) ≤ 1 / 1000 →
        (∀ n : ℕ, IsIterAdmissible (iterPsi^[n] q₀) ∧
          l2Norm (fun x => iterPsi^[n] q₀ x - u x) ≤ (1 / 5 : ℝ) ^ n * l2Norm (fun x => q₀ x - u x)) ∧
        Tendsto (fun n : ℕ => 1 / (2 * J (iterPsi^[n] q₀) ^ 2)) atTop (nhds cStar)) ∧
      ((∀ n : ℕ, IsIterAdmissible (iterPsi^[n] cert.v) ∧
          l2Norm (fun x => iterPsi^[n] cert.v x - u x) ≤
            ((14 / 10) * (10 : ℝ) ^ (-46 : ℤ)) * (1 / 5 : ℝ) ^ n) ∧
        Tendsto (fun n : ℕ => 1 / (2 * J (iterPsi^[n] cert.v) ^ 2)) atTop (nhds cStar)) ∧
      -- Part (c): local uniqueness of even EL solutions
      (∀ q t, IsDensity q → HasFiniteL2 q → l2Sq q = 1 → IsEvenFn q → (∀ x, x ∉ I → q x = 0) →
        l2Norm (fun x => q x - u x) ≤ 1 / 1000 →
        0 < ∫ y in I, max 0 (tripleConv q y - t) →
        (∀ x ∈ I, q x = max 0 (tripleConv q x - t) / ∫ y in I, max 0 (tripleConv q y - t)) →
        q =ᵐ[volume] u) := by
  obtain ⟨u, hu_dens, hu_l2, hu_sd, hu_cont, hu_sq, hu_J, hρ_le, _, hu_EL, hu_dist, _, hcStar_eq, _, _⟩ :=
    theorem1_complete cert boxCert riesz heq burch
  obtain ⟨hJv_le, _, _, _, _, _⟩ := theorem2_complete cert boxCert riesz heq burch
  have hj_gt : (72388 / 100000 : ℝ) < jConst := by linarith [cert.Jv_gt]
  have hj_pos : 0 < jConst := by linarith
  have hu_I : ∀ x, x ∉ I → u x = 0 := fun x hx => by
    -- `radius u ≤ 73/100 < 3/4`, and `u` is continuous & symmetric decreasing
    have hgt : 73 / 100 < |x| := by
      unfold I at hx; rw [Set.mem_Icc, not_and_or] at hx
      rcases hx with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
    -- Show `u` vanishes for `|x| > 73/100` using `hu_EL` and `radius u ≤ 73/100`!
    by_contra hne
    have hpos : 0 < u x := lt_of_le_of_ne (hu_dens.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < u |x| := by
      rcases le_or_gt 0 x with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_neg h0, hu_sd.1 x]; exact hpos
    have hu_bdd : BddAbove {y : ℝ | 0 ≤ y ∧ 0 < u y} := by
      -- `tripleConv u` vanishes at infinity so `u = max 0 (2 T_u / j - 1)` has compact support
      have hvan := conv_vanishes_at_infty (hasFiniteL2_conv hu_dens.2.2.1 hu_l2) hu_l2 (ε := jConst / 4) (by linarith)
      obtain ⟨R, _, hR⟩ := hvan
      refine ⟨max R 0, fun y hy => ?_⟩
      by_contra hy_gt; push Not at hy_gt
      have hlt := hR y (by rw [abs_of_nonneg hy.1]; exact lt_of_le_of_lt (le_max_left R 0) hy_gt)
      have hTu_le : tripleConv u y < jConst / 4 := (le_abs_self _).trans_lt hlt
      have h0 : u y = 0 := by
        rw [hu_EL y]; apply max_eq_left
        have : 2 * tripleConv u y / jConst < 1 := by
          rw [div_lt_one hj_pos]; linarith
        linarith
      linarith [hy.2]
    have hle : |x| ≤ radius u := le_csSup hu_bdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  have hu_adm : IsIterAdmissible u := ⟨hu_dens, hu_l2, hu_sd.offZero, hu_sq, hu_I⟩
  have hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x) := fun x => by
    have h1 : 2 * tripleConv u x / jConst - 1 ≤ u x := by rw [hu_EL x]; exact le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hj_pos).le
    have h3 : (jConst / 2) * (2 * tripleConv u x / jConst - 1) = tripleConv u x - jConst / 2 := by
      field_simp [hj_pos.ne']
    linarith
  have hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x) := fun x hx => by
    have hpos : 0 < 2 * tripleConv u x / jConst - 1 := by
      by_contra hle; push Not at hle
      have := hu_EL x; rw [max_eq_left hle] at this; linarith
    have h1 : u x = 2 * tripleConv u x / jConst - 1 := by rw [hu_EL x, max_eq_right hpos.le]
    rw [h1]; field_simp [hj_pos.ne']; ring
  refine ⟨u, hu_adm, hu_cont, hu_J,
    fun q hq => iterPsi_spec hq,
    (iterPsi_fixed_point hu_adm hu_cont hj_pos hu_EL).2,
    fun q₀ hq₀ hdist => theorem3_b_n_step_and_limit cert hu_adm hu_J hj_gt hcStar_eq
      hu_dist hu_EL_le hu_EL_eq hq₀ hdist,
    theorem3_b_from_trial cert hu_adm hu_J hj_gt hcStar_eq hu_dist hu_EL_le hu_EL_eq,
    fun q t hq hq2 hq_sq hq_even hq_I ha hZ hEL_q =>
      theorem3_c_local_uniqueness cert hu_dens hu_l2 hu_sq hu_sd.1 hu_I hu_J hj_gt
        hu_dist hu_EL_le hu_EL_eq hq hq2 hq_sq hq_even hq_I ha hZ hEL_q⟩

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
