import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Structure

/-!
# Theorem 2 (Part 3): Four-Level Profile Reduction (`thm:structure`)

Formalizes Part 3 of Theorem 2 in `main.tex`:
- `fourLevelMI_strictConcave`: For fixed `0 < a < A`, `α ↦ I(P_{a,α})` is strictly concave on `[0, 1]`.
- `hasDerivWithinAt_fourLevelMI_alpha`: Its derivative on `[0, 1]` is `G_{P_{a,α}}(a)`.
- `fourLevel_maximizer_interior_iff`: Its unique maximizer `α⋆(a) ∈ [0, 1]` lies in `(0, 1)` iff
  `G_{B_A}(a) > 0`.
- `hasDerivAt_fourLevelProfile`: On `U_A = {a ∈ (0, A) | G_{B_A}(a) > 0}`, the profile
  `J_A(a) = max_{α ∈ [0,1]} I(P_{a,α})` is `C^1` with `J_A'(a) = α⋆(a) * i'_{P_{a,α⋆(a)}}(a)`,
  so the symmetric four-level stationary inputs at amplitude `A` are precisely the critical points
  of `J_A` on `U_A`.
-/

open scoped BigOperators Real
open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-- Mutual information of the symmetric four-level law `P_{a,α} = (1-α) B_A + α B_a` on `[0, 1]`. -/
noncomputable def fourLevelMI (A a α : ℝ) : ℝ :=
  if h : 0 ≤ α ∧ α ≤ 1 then (DiscreteLaw.fourLevelLaw A a α h.1 h.2).mutualInfo else 0

lemma fourLevelMI_eq {A a α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    fourLevelMI A a α = (DiscreteLaw.fourLevelLaw A a α h0 h1).mutualInfo := by
  unfold fourLevelMI
  rw [dif_pos ⟨h0, h1⟩]

lemma fourLevelLaw_symm (A a α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (DiscreteLaw.fourLevelLaw A a α h0 h1).IsSymmetric := by
  intro i
  fin_cases i <;> simp [DiscreteLaw.fourLevelLaw]

lemma integrable_sub_fun {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x => f x - g x) volume := hf.sub hg

lemma fourLevelLaw_sum (A a α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (f : ℝ → ℝ) :
    ∑ i, (DiscreteLaw.fourLevelLaw A a α h0 h1).w i * f ((DiscreteLaw.fourLevelLaw A a α h0 h1).x i) =
      (1 - α) / 2 * f (-A) + α / 2 * f (-a) + α / 2 * f a + (1 - α) / 2 * f A := by
  change ∑ i : Fin 4, (![(1 - α) / 2, α / 2, α / 2, (1 - α) / 2] : Fin 4 → ℝ) i *
      f ((![-A, -a, a, A] : Fin 4 → ℝ) i) = _
  simp [Fin.sum_univ_four]

lemma fourLevelLaw_outPdf_eq (A a α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (y : ℝ) :
    (DiscreteLaw.fourLevelLaw A a α h0 h1).outPdf y =
      (1 - α) * (DiscreteLaw.binaryLaw A).outPdf y + α * (DiscreteLaw.binaryLaw a).outPdf y := by
  have hbin : ∀ B : ℝ, (DiscreteLaw.binaryLaw B).outPdf y =
      (1 / 2 : ℝ) * stdGauss (y + B) + (1 / 2 : ℝ) * stdGauss (y - B) := fun B => by
    rw [DiscreteLaw.outPdf_eq_sum]
    change ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
        stdGauss (y - (![-B, B] : Fin 2 → ℝ) i) = _
    simp [Fin.sum_univ_two, sub_neg_eq_add]
  rw [DiscreteLaw.outPdf_eq_sum, fourLevelLaw_sum A a α h0 h1 (fun x => stdGauss (y - x)),
    hbin A, hbin a]
  simp only [sub_neg_eq_add]
  ring

lemma fourLevelLaw_MFun_eq (A a α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (y : ℝ) :
    (DiscreteLaw.fourLevelLaw A a α h0 h1).MFun y =
      (1 - α) * (DiscreteLaw.binaryLaw A).MFun y + α * (DiscreteLaw.binaryLaw a).MFun y := by
  have h := fourLevelLaw_outPdf_eq A a α h0 h1 y
  unfold DiscreteLaw.outPdf at h
  have hpos := (stdGauss_pos y).ne'
  nlinarith [mul_left_cancel₀ hpos (by linarith :
    stdGauss y * (DiscreteLaw.fourLevelLaw A a α h0 h1).MFun y =
      stdGauss y * ((1 - α) * (DiscreteLaw.binaryLaw A).MFun y + α * (DiscreteLaw.binaryLaw a).MFun y))]

/-- Strict positivity of KL divergence when output densities differ at some point. -/
lemma kl_outPdf_pos_of_ne {P Q : DiscreteLaw} {y₀ : ℝ} (hne : P.outPdf y₀ ≠ Q.outPdf y₀) :
    0 < ∫ y : ℝ, P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) := by
  let f : ℝ → ℝ := fun y => P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) - (P.outPdf y - Q.outPdf y)
  have hf_eq : ∀ y, f y = Q.outPdf y * InformationTheory.klFun (P.outPdf y / Q.outPdf y) := by
    intro y
    dsimp only [f, InformationTheory.klFun]
    have hQ : Q.outPdf y ≠ 0 := (Q.outPdf_pos y).ne'
    field_simp [hQ]; ring
  have hf_nn : ∀ y, 0 ≤ f y := fun y => by
    rw [hf_eq y]
    exact mul_nonneg (Q.outPdf_pos y).le
      (InformationTheory.klFun_nonneg (div_nonneg (P.outPdf_pos y).le (Q.outPdf_pos y).le))
  have hf_pos : 0 < f y₀ := by
    rw [hf_eq y₀]
    refine mul_pos (Q.outPdf_pos y₀) ?_
    have hdiv_ne : P.outPdf y₀ / Q.outPdf y₀ ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq (Q.outPdf_pos y₀).ne').mp h1)
    have hnn := InformationTheory.klFun_nonneg (div_nonneg (P.outPdf_pos y₀).le (Q.outPdf_pos y₀).le)
    exact lt_of_le_of_ne hnn fun h0 =>
      hdiv_ne ((InformationTheory.klFun_eq_zero_iff (div_nonneg (P.outPdf_pos y₀).le (Q.outPdf_pos y₀).le)).mp h0.symm)
  have hf_cont : Continuous f := by
    have hPcont : Continuous P.outPdf := continuous_stdGauss.mul P.continuous_MFun
    have hQcont : Continuous Q.outPdf := continuous_stdGauss.mul Q.continuous_MFun
    exact (hPcont.mul ((hPcont.div hQcont (fun y => (Q.outPdf_pos y).ne')).log
      (fun y => (div_pos (P.outPdf_pos y) (Q.outPdf_pos y)).ne'))).sub (hPcont.sub hQcont)
  have hf_int : Integrable f volume :=
    integrable_sub_fun (P.integrable_outPdf_mul_log_div Q) (integrable_sub_fun P.integrable_outPdf Q.integrable_outPdf)
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (f := f) (x := y₀) hf_cont hf_int hf_nn hf_pos.ne'
  have hsub : ∫ y : ℝ, f y = ∫ y : ℝ, P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) := by
    dsimp only [f]
    rw [integral_sub (P.integrable_outPdf_mul_log_div Q) (integrable_sub_fun P.integrable_outPdf Q.integrable_outPdf),
      integral_sub P.integrable_outPdf Q.integrable_outPdf, P.integral_outPdf, Q.integral_outPdf,
      sub_self, sub_zero]
  linarith

/-- Binary output densities at `a` and `A` (`0 < a < A`) differ at `y = 0`. -/
lemma binaryLaw_outPdf_ne_zero_of_lt {A a : ℝ} (ha : 0 < a) (haA : a < A) :
    (DiscreteLaw.binaryLaw a).outPdf 0 ≠ (DiscreteLaw.binaryLaw A).outPdf 0 := by
  unfold DiscreteLaw.outPdf DiscreteLaw.MFun DiscreteLaw.binaryLaw
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    mul_zero, zero_sub, neg_sq]
  intro h
  have h1 : Real.exp (-(a ^ 2 / 2)) = Real.exp (-(A ^ 2 / 2)) := by
    have hstd := (stdGauss_pos 0).ne'
    have := mul_left_cancel₀ hstd h
    linarith
  have h2 := Real.exp_injective h1
  nlinarith

/-- Theorem 2(3a): `α ↦ I(P_{a,α})` is strictly concave on `[0, 1]`. -/
theorem fourLevelMI_strictConcave {A a : ℝ} (ha : 0 < a) (haA : a < A) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (fourLevelMI A a) := by
  refine ⟨convex_Icc 0 1, fun α₀ hα₀ α₁ hα₁ hne t₀ t₁ ht₀ ht₁ ht => ?_⟩
  let α := t₀ * α₀ + t₁ * α₁
  have hα0 : 0 ≤ α := by dsimp [α]; nlinarith [hα₀.1, hα₁.1]
  have hα1 : α ≤ 1 := by dsimp [α]; nlinarith [hα₀.2, hα₁.2]
  simp only [smul_eq_mul]
  rw [fourLevelMI_eq hα₀.1 hα₀.2, fourLevelMI_eq hα₁.1 hα₁.2, fourLevelMI_eq hα0 hα1]
  let P₀ := DiscreteLaw.fourLevelLaw A a α₀ hα₀.1 hα₀.2
  let P₁ := DiscreteLaw.fourLevelLaw A a α₁ hα₁.1 hα₁.2
  let P := DiscreteLaw.fourLevelLaw A a α hα0 hα1
  have hT₀ := P₀.topsoe_identity P
  have hT₁ := P₁.topsoe_identity P
  have hlin : t₀ * (∑ i, P₀.w i * P.infoDensity (P₀.x i)) +
      t₁ * (∑ i, P₁.w i * P.infoDensity (P₁.x i)) = P.mutualInfo := by
    unfold DiscreteLaw.mutualInfo
    rw [fourLevelLaw_sum A a α₀ hα₀.1 hα₀.2 P.infoDensity,
      fourLevelLaw_sum A a α₁ hα₁.1 hα₁.2 P.infoDensity,
      fourLevelLaw_sum A a α hα0 hα1 P.infoDensity]
    dsimp only [α]
    have ht₀' : t₀ = 1 - t₁ := by linarith
    rw [ht₀']; ring
  have hne0 : P₀.outPdf 0 ≠ P.outPdf 0 := by
    rw [fourLevelLaw_outPdf_eq, fourLevelLaw_outPdf_eq]
    intro heq
    have hdiff : (α₀ - α) * ((DiscreteLaw.binaryLaw a).outPdf 0 - (DiscreteLaw.binaryLaw A).outPdf 0) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · have : α₀ - α = t₁ * (α₀ - α₁) := by dsimp [α]; nlinarith
      rw [this] at h1
      rcases mul_eq_zero.mp h1 with ht1' | hne'
      · linarith
      · exact hne (sub_eq_zero.mp hne')
    · exact binaryLaw_outPdf_ne_zero_of_lt ha haA (sub_eq_zero.mp h2)
  have hkl₀ : 0 < ∫ y : ℝ, P₀.outPdf y * Real.log (P₀.outPdf y / P.outPdf y) := kl_outPdf_pos_of_ne hne0
  have hkl₁ : 0 ≤ ∫ y : ℝ, P₁.outPdf y * Real.log (P₁.outPdf y / P.outPdf y) := P₁.kl_outPdf_nonneg P
  nlinarith

/-- Linear identity for Topsøe's cross-term on the four-level family. -/
lemma fourLevel_topsoe_diff {A a α α' : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (h0' : 0 ≤ α') (h1' : α' ≤ 1) :
    (DiscreteLaw.fourLevelLaw A a α' h0' h1').mutualInfo -
      (DiscreteLaw.fourLevelLaw A a α h0 h1).mutualInfo =
    (α' - α) * (DiscreteLaw.fourLevelLaw A a α h0 h1).shiftedKKT A a -
      ∫ y : ℝ, (DiscreteLaw.fourLevelLaw A a α' h0' h1').outPdf y *
        Real.log ((DiscreteLaw.fourLevelLaw A a α' h0' h1').outPdf y /
          (DiscreteLaw.fourLevelLaw A a α h0 h1).outPdf y) := by
  let P := DiscreteLaw.fourLevelLaw A a α h0 h1
  let P' := DiscreteLaw.fourLevelLaw A a α' h0' h1'
  have hT := P'.topsoe_identity P
  have heven := DiscreteLaw.infoDensity_even_of_symm (fourLevelLaw_symm A a α h0 h1)
  have hsumP : P.mutualInfo = (1 - α) * P.infoDensity A + α * P.infoDensity a := by
    unfold DiscreteLaw.mutualInfo
    dsimp only [P]
    rw [fourLevelLaw_sum, heven A, heven a]; ring
  have hsumP' : ∑ i, P'.w i * P.infoDensity (P'.x i) = (1 - α') * P.infoDensity A + α' * P.infoDensity a := by
    dsimp only [P']
    rw [fourLevelLaw_sum, heven A, heven a]; ring
  unfold DiscreteLaw.shiftedKKT
  linarith

/-- Key `klFun` convexity bound: for `t ∈ (0, 1]` and `u > 0`, `klFun ((1 - t) + t * u) ≤ t * klFun u`. -/
lemma klFun_convex_one {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    InformationTheory.klFun ((1 - t) + t * u) ≤ t * InformationTheory.klFun u := by
  have hconv := InformationTheory.convexOn_klFun.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.mpr hu) (show 0 ≤ 1 - t by linarith) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_one, InformationTheory.klFun_one, mul_zero, zero_add] at hconv
  exact hconv

/-- One-sided KL vanishing: for any `P, Q`, `D((1-t)P + tQ ‖ P) / t → 0` as `t → 0⁺`. -/
lemma tendsto_kl_mix_div_zero (P Q : DiscreteLaw) :
    Tendsto (fun t : ℝ =>
      (∫ y : ℝ, ((1 - t) * P.outPdf y + t * Q.outPdf y) *
        Real.log (((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y)) / t)
      (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ → ℝ := fun t y =>
    t⁻¹ * (P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)))
  let bound : ℝ → ℝ := fun y =>
    P.outPdf y * InformationTheory.klFun (Q.outPdf y / P.outPdf y)
  have hbound_eq : ∀ y, bound y = Q.outPdf y * Real.log (Q.outPdf y / P.outPdf y) + P.outPdf y - Q.outPdf y := by
    intro y; dsimp only [bound, InformationTheory.klFun]
    have hP : P.outPdf y ≠ 0 := (P.outPdf_pos y).ne'
    field_simp [hP]
  have hbound_int : Integrable bound volume := by
    have heq : bound = fun y => Q.outPdf y * Real.log (Q.outPdf y / P.outPdf y) + (P.outPdf y - Q.outPdf y) := by
      ext y; rw [hbound_eq y]; ring
    rw [heq]
    exact integrable_add_fun (Q.integrable_outPdf_mul_log_div P) (P.integrable_outPdf.sub Q.integrable_outPdf)
  have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ y : ℝ, ((1 - t) * P.outPdf y + t * Q.outPdf y) *
        Real.log (((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y)) / t = ∫ y : ℝ, g t y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hrew_y : ∀ y, g t y =
        t⁻¹ * (((1 - t) * P.outPdf y + t * Q.outPdf y) *
          Real.log (((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y) -
          t * (Q.outPdf y - P.outPdf y)) := by
      intro y; dsimp only [g, InformationTheory.klFun]
      have hP : P.outPdf y ≠ 0 := (P.outPdf_pos y).ne'
      have harg : (1 - t) + t * (Q.outPdf y / P.outPdf y) =
          ((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y := by field_simp [hP]
      rw [harg]; field_simp [hP]; ring
    have hint_kl : Integrable (fun y => ((1 - t) * P.outPdf y + t * Q.outPdf y) *
        Real.log (((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y)) volume := by
      have hbound_t : Integrable (fun y => t * bound y + t * (Q.outPdf y - P.outPdf y)) volume :=
        integrable_add_fun (hbound_int.const_mul t) ((Q.integrable_outPdf.sub P.integrable_outPdf).const_mul t)
      have hmeas : AEStronglyMeasurable (fun y => ((1 - t) * P.outPdf y + t * Q.outPdf y) *
          Real.log (((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y)) volume := by
        have hPc : Continuous P.outPdf := continuous_stdGauss.mul P.continuous_MFun
        have hQc : Continuous Q.outPdf := continuous_stdGauss.mul Q.continuous_MFun
        have hmc : Continuous (fun y => (1 - t) * P.outPdf y + t * Q.outPdf y) :=
          (continuous_const.mul hPc).add (continuous_const.mul hQc)
        refine (hmc.mul ((hmc.div hPc (fun y => (P.outPdf_pos y).ne')).log fun y => ?_)).aestronglyMeasurable
        exact (div_pos (by nlinarith [P.outPdf_pos y, Q.outPdf_pos y, ht.1, ht.2]) (P.outPdf_pos y)).ne'
      refine ((hbound_int.const_mul t).add ((Q.integrable_outPdf.sub P.integrable_outPdf).const_mul t).abs).mono'
        hmeas (ae_of_all _ fun y => ?_)
      have hP := P.outPdf_pos y
      have hQ := Q.outPdf_pos y
      have hkl_nn : 0 ≤ P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)) :=
        mul_nonneg hP.le (InformationTheory.klFun_nonneg (by nlinarith [div_nonneg hQ.le hP.le, ht.1, ht.2]))
      have hkl_le : P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)) ≤ t * bound y := by
        have := mul_le_mul_of_nonneg_left (klFun_convex_one ht.1.le ht.2.le (div_nonneg hQ.le hP.le)) hP.le
        dsimp only [bound]; linarith
      have hid : ((1 - t) * P.outPdf y + t * Q.outPdf y) *
          Real.log (((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y) =
          P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)) +
            t * (Q.outPdf y - P.outPdf y) := by
        dsimp only [InformationTheory.klFun]
        have harg : (1 - t) + t * (Q.outPdf y / P.outPdf y) =
            ((1 - t) * P.outPdf y + t * Q.outPdf y) / P.outPdf y := by field_simp [hP.ne']
        rw [harg]; field_simp [hP.ne']; ring
      rw [hid, Real.norm_eq_abs]
      calc |P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)) +
              t * (Q.outPdf y - P.outPdf y)|
          ≤ |P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y))| +
              |t * (Q.outPdf y - P.outPdf y)| := abs_add_le _ _
        _ = P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)) +
              |t * (Q.outPdf y - P.outPdf y)| := by rw [abs_of_nonneg hkl_nn]
        _ ≤ t * bound y + |t * (Q.outPdf y - P.outPdf y)| := by linarith
    simp_rw [hrew_y]
    rw [integral_const_mul, integral_sub hint_kl ((integrable_sub_fun Q.integrable_outPdf P.integrable_outPdf).const_mul t),
      integral_const_mul, integral_sub Q.integrable_outPdf P.integrable_outPdf, Q.integral_outPdf,
      P.integral_outPdf, sub_self, mul_zero, sub_zero, div_eq_inv_mul]
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun t : ℝ => ∫ y : ℝ, g t y) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have hPc : Continuous P.outPdf := continuous_stdGauss.mul P.continuous_MFun
      have hQc : Continuous Q.outPdf := continuous_stdGauss.mul Q.continuous_MFun
      have huc : Continuous (fun y => (1 - t) + t * (Q.outPdf y / P.outPdf y)) :=
        continuous_const.add (continuous_const.mul (hQc.div hPc fun y => (P.outPdf_pos y).ne'))
      exact (continuous_const.mul (hPc.mul (InformationTheory.continuous_klFun.comp huc))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      refine ae_of_all _ fun y => ?_
      have hP := P.outPdf_pos y
      have hQ := Q.outPdf_pos y
      have hnn : 0 ≤ g t y :=
        mul_nonneg (inv_nonneg.mpr ht.1.le) (mul_nonneg hP.le
          (InformationTheory.klFun_nonneg (by nlinarith [div_nonneg hQ.le hP.le, ht.1, ht.2])))
      rw [Real.norm_of_nonneg hnn]
      dsimp only [g, bound]
      have hconv := klFun_convex_one ht.1.le ht.2.le (div_nonneg hQ.le hP.le)
      have h1 := mul_le_mul_of_nonneg_left hconv hP.le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.1.le)
      have hne : t ≠ 0 := ht.1.ne'
      calc t⁻¹ * (P.outPdf y * InformationTheory.klFun ((1 - t) + t * (Q.outPdf y / P.outPdf y)))
          ≤ t⁻¹ * (P.outPdf y * (t * InformationTheory.klFun (Q.outPdf y / P.outPdf y))) := h2
        _ = P.outPdf y * InformationTheory.klFun (Q.outPdf y / P.outPdf y) := by field_simp [hne]
    · refine ae_of_all _ fun y => ?_
      have hkl_d : HasDerivAt InformationTheory.klFun 0 1 := by
        simpa using InformationTheory.hasDerivAt_klFun (by norm_num : (1 : ℝ) ≠ 0)
      let r := Q.outPdf y / P.outPdf y - 1
      by_cases hr : r = 0
      · have hconst : ∀ t : ℝ, g t y = 0 := fun t => by
          have hdiv : Q.outPdf y / P.outPdf y = 1 := by dsimp [r] at hr; linarith
          have hu : (1 - t) + t * (Q.outPdf y / P.outPdf y) = 1 := by rw [hdiv]; ring
          dsimp only [g]; rw [hu, InformationTheory.klFun_one, mul_zero, mul_zero]
        simp_rw [hconst]; exact tendsto_const_nhds
      · have hslope : Tendsto (slope InformationTheory.klFun 1) (𝓝[≠] 1) (𝓝 0) :=
          hasDerivAt_iff_tendsto_slope.mp hkl_d
        have hmap : Tendsto (fun t : ℝ => 1 + t * r) (𝓝[>] 0) (𝓝[≠] 1) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have hc : Continuous (fun t : ℝ => 1 + t * r) := continuous_const.add (continuous_id.mul continuous_const)
            have := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
            simpa using this
          · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            intro heq; exact hr ((mul_eq_zero.mp (by linarith : t * r = 0)).resolve_left ht.ne')
        have hres := ((hslope.comp hmap).const_mul (P.outPdf y * r))
        rw [mul_zero] at hres
        refine hres.congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
        simp only [Function.comp_apply, slope_def_field, InformationTheory.klFun_one, sub_zero, add_sub_cancel_left]
        dsimp only [g]
        have harg : 1 + t * r = (1 - t) + t * (Q.outPdf y / P.outPdf y) := by dsimp [r]; ring
        rw [harg]
        have htne : t ≠ 0 := ht.ne'
        field_simp [htne, hr]
  simpa using hlim

/-- Theorem 2(3b): `α ↦ I(P_{a,α})` has derivative `G_{P_{a,α}}(a)` on `[0, 1]`. -/
theorem hasDerivWithinAt_fourLevelMI_alpha {A a α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    HasDerivWithinAt (fourLevelMI A a)
      ((DiscreteLaw.fourLevelLaw A a α h0 h1).shiftedKKT A a) (Set.Icc 0 1) α := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let P := DiscreteLaw.fourLevelLaw A a α h0 h1
  have hright : Tendsto (slope (fourLevelMI A a) α) (𝓝[>] α ⊓ 𝓟 (Set.Icc 0 1)) (𝓝 (P.shiftedKKT A a)) := by
    by_cases hα1 : α = 1
    · subst hα1
      have hemp : (𝓝[>] (1 : ℝ) ⊓ 𝓟 (Set.Icc (0 : ℝ) 1)) = ⊥ := by
        have h_empty : (Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨hx1, _, hx2⟩; linarith
        rw [nhdsWithin, inf_assoc, inf_principal, h_empty, principal_empty, inf_bot_eq]
      rw [hemp]; exact tendsto_bot
    · have hlt1 : α < 1 := lt_of_le_of_ne h1 hα1
      have hsub : 0 < 1 - α := sub_pos.mpr hlt1
      have hkl := tendsto_kl_mix_div_zero P (DiscreteLaw.binaryLaw a)
      have hmap : Tendsto (fun α' : ℝ => (α' - α) / (1 - α)) (𝓝[>] α ⊓ 𝓟 (Set.Icc 0 1)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous (fun α' : ℝ => (α' - α) / (1 - α)) := (continuous_id.sub continuous_const).div_const _
          have h0' : (α - α) / (1 - α) = 0 := by simp
          rw [← h0']
          exact hc.continuousAt.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
        · filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Ioi α))] with α' hα'
          exact div_pos (sub_pos.mpr hα') hsub
      have hcomp := (hkl.comp hmap).const_mul (1 - α)⁻¹
      rw [mul_zero] at hcomp
      have hconst : Tendsto (fun _ : ℝ => P.shiftedKKT A a) (𝓝[>] α ⊓ 𝓟 (Set.Icc 0 1)) (𝓝 (P.shiftedKKT A a)) :=
        tendsto_const_nhds
      have hres := hconst.sub hcomp
      rw [sub_zero] at hres
      refine hres.congr' ?_
      filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Ioi α)),
        Filter.mem_inf_of_right (mem_principal_self (Set.Icc (0 : ℝ) 1))] with α' hα' hmem
      simp only [slope_def_field, Function.comp_apply]
      rw [fourLevelMI_eq hmem.1 hmem.2, fourLevelMI_eq h0 h1, fourLevel_topsoe_diff h0 h1 hmem.1 hmem.2]
      have hne : α' - α ≠ 0 := (sub_pos.mpr hα').ne'
      have hmix : ∀ y, (DiscreteLaw.fourLevelLaw A a α' hmem.1 hmem.2).outPdf y =
          (1 - (α' - α) / (1 - α)) * P.outPdf y + ((α' - α) / (1 - α)) * (DiscreteLaw.binaryLaw a).outPdf y := by
        intro y
        rw [fourLevelLaw_outPdf_eq, fourLevelLaw_outPdf_eq]
        field_simp [hsub.ne']; ring
      simp_rw [hmix]
      field_simp [hne, hsub.ne']
      ring
  have hleft : Tendsto (slope (fourLevelMI A a) α) (𝓝[<] α ⊓ 𝓟 (Set.Icc 0 1)) (𝓝 (P.shiftedKKT A a)) := by
    by_cases hα0 : α = 0
    · subst hα0
      have hemp : (𝓝[<] (0 : ℝ) ⊓ 𝓟 (Set.Icc (0 : ℝ) 1)) = ⊥ := by
        have h_empty : (Set.Iio (0 : ℝ) ∩ Set.Icc 0 1) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          intro ⟨hx1, hx2, _⟩; linarith
        rw [nhdsWithin, inf_assoc, inf_principal, h_empty, principal_empty, inf_bot_eq]
      rw [hemp]; exact tendsto_bot
    · have hgt0 : 0 < α := lt_of_le_of_ne h0 (Ne.symm hα0)
      have hkl := tendsto_kl_mix_div_zero P (DiscreteLaw.binaryLaw A)
      have hmap : Tendsto (fun α' : ℝ => (α - α') / α) (𝓝[<] α ⊓ 𝓟 (Set.Icc 0 1)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous (fun α' : ℝ => (α - α') / α) := (continuous_const.sub continuous_id).div_const _
          have h0' : (α - α) / α = 0 := by simp
          rw [← h0']
          exact hc.continuousAt.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
        · filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Iio α))] with α' hα'
          exact div_pos (sub_pos.mpr hα') hgt0
      have hcomp := (hkl.comp hmap).const_mul α⁻¹
      rw [mul_zero] at hcomp
      have hconst : Tendsto (fun _ : ℝ => P.shiftedKKT A a) (𝓝[<] α ⊓ 𝓟 (Set.Icc 0 1)) (𝓝 (P.shiftedKKT A a)) :=
        tendsto_const_nhds
      have hres := hconst.add hcomp
      rw [add_zero] at hres
      refine hres.congr' ?_
      filter_upwards [Filter.mem_inf_of_left (self_mem_nhdsWithin (s := Set.Iio α)),
        Filter.mem_inf_of_right (mem_principal_self (Set.Icc (0 : ℝ) 1))] with α' hα' hmem
      simp only [slope_def_field, Function.comp_apply]
      rw [fourLevelMI_eq hmem.1 hmem.2, fourLevelMI_eq h0 h1, fourLevel_topsoe_diff h0 h1 hmem.1 hmem.2]
      have hne : α' - α ≠ 0 := (sub_neg.mpr hα').ne
      have hne2 : α - α' ≠ 0 := (sub_pos.mpr hα').ne'
      have hmix : ∀ y, (DiscreteLaw.fourLevelLaw A a α' hmem.1 hmem.2).outPdf y =
          (1 - (α - α') / α) * P.outPdf y + ((α - α') / α) * (DiscreteLaw.binaryLaw A).outPdf y := by
        intro y
        rw [fourLevelLaw_outPdf_eq, fourLevelLaw_outPdf_eq]
        field_simp [hgt0.ne']; ring
      simp_rw [hmix]
      field_simp [hne, hne2, hgt0.ne']
      ring
  have hsplit : 𝓝[Set.Icc (0 : ℝ) 1 \ {α}] α = (𝓝[<] α ⊓ 𝓟 (Set.Icc 0 1)) ⊔ (𝓝[>] α ⊓ 𝓟 (Set.Icc 0 1)) := by
    rw [← inf_sup_right, ← nhdsWithin_union, Set.Iio_union_Ioi, nhdsWithin, nhdsWithin,
      inf_assoc, inf_principal, Set.inter_comm]
    rfl
  rw [hsplit]
  exact hleft.sup hright

/-- Continuity of `α ↦ fourLevelMI A a α` on `[0, 1]`. -/
lemma continuousOn_fourLevelMI (A a : ℝ) : ContinuousOn (fourLevelMI A a) (Set.Icc 0 1) :=
  fun α hα => (hasDerivWithinAt_fourLevelMI_alpha hα.1 hα.2).continuousWithinAt

/-- At `α = 1` (`P = B_a`), `G_{B_a}(a) = i_{B_a}(a) - i_{B_a}(A) < 0` for `0 < a < A`. -/
lemma binaryLaw_shiftedKKT_lt_zero {A a : ℝ} (ha : 0 < a) (haA : a < A) :
    (DiscreteLaw.binaryLaw a).shiftedKKT A a < 0 := by
  unfold DiscreteLaw.shiftedKKT
  have hderiv_pos : ∀ x ≥ a, 0 < deriv (DiscreteLaw.binaryLaw a).infoDensity x := by
    intro x hx
    rw [((DiscreteLaw.binaryLaw a).hasDerivAt_infoDensity x).deriv]
    have hpm : ∀ y : ℝ, (DiscreteLaw.binaryLaw a).postMean y < x := by
      intro y
      have hlt : (DiscreteLaw.binaryLaw a).postMean y < a := by
        unfold DiscreteLaw.postMean DiscreteLaw.MFunDeriv DiscreteLaw.MFun DiscreteLaw.binaryLaw
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hpos1 : 0 < (1 / 2 : ℝ) * Real.exp (-a * y - (-a) ^ 2 / 2) := by positivity
        have hpos2 : 0 < (1 / 2 : ℝ) * Real.exp (a * y - a ^ 2 / 2) := by positivity
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hpm_cont : Continuous (DiscreteLaw.binaryLaw a).postMean :=
      continuous_iff_continuousAt.mpr fun y => ((DiscreteLaw.binaryLaw a).hasDerivAt_postMean y).continuousAt
    have hcont : Continuous (fun z : ℝ => stdGauss z * (x - (DiscreteLaw.binaryLaw a).postMean (x + z))) :=
      continuous_stdGauss.mul (continuous_const.sub (hpm_cont.comp (continuous_const.add continuous_id)))
    have hint : Integrable (fun z : ℝ => stdGauss z * (x - (DiscreteLaw.binaryLaw a).postMean (x + z))) volume := by
      have hrew : (fun z : ℝ => stdGauss z * (x - (DiscreteLaw.binaryLaw a).postMean (x + z))) =
          fun z => x * stdGauss z - stdGauss z * (DiscreteLaw.binaryLaw a).postMean (x + z) := by ext z; ring
      rw [hrew]
      exact (integrable_stdGauss.const_mul x).sub ((DiscreteLaw.binaryLaw a).integrable_stdGauss_mul_postMean x)
    have hpos : 0 < ∫ z : ℝ, stdGauss z * (x - (DiscreteLaw.binaryLaw a).postMean (x + z)) :=
      integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont hint
        (fun z => mul_nonneg (stdGauss_nonneg z) (sub_nonneg.mpr (hpm _).le))
        (mul_pos (stdGauss_pos 0) (sub_pos.mpr (hpm (x + 0)))).ne'
    have hrew : ∫ z : ℝ, stdGauss z * (x - (DiscreteLaw.binaryLaw a).postMean (x + z)) =
        x - ∫ z : ℝ, stdGauss z * (DiscreteLaw.binaryLaw a).postMean (x + z) := by
      have heq : (fun z : ℝ => stdGauss z * (x - (DiscreteLaw.binaryLaw a).postMean (x + z))) =
          fun z => x * stdGauss z - stdGauss z * (DiscreteLaw.binaryLaw a).postMean (x + z) := by ext z; ring
      rw [heq, integral_sub (integrable_stdGauss.const_mul x)
        ((DiscreteLaw.binaryLaw a).integrable_stdGauss_mul_postMean x),
        integral_const_mul, integral_stdGauss, mul_one]
    linarith
  obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (DiscreteLaw.binaryLaw a).infoDensity haA
    (fun x _ => ((DiscreteLaw.binaryLaw a).hasDerivAt_infoDensity x).continuousAt.continuousWithinAt)
    (fun x _ => ((DiscreteLaw.binaryLaw a).hasDerivAt_infoDensity x).differentiableAt.differentiableWithinAt)
  rw [eq_div_iff (sub_pos.mpr haA).ne'] at hmv
  have := hderiv_pos ξ hξ.1.le
  nlinarith

/-- `fourLevelLaw A a 0` has the same `MFun` and `infoDensity` as `binaryLaw A`. -/
lemma fourLevelLaw_zero_infoDensity (A a x : ℝ) :
    (DiscreteLaw.fourLevelLaw A a 0 le_rfl (by norm_num)).infoDensity x =
      (DiscreteLaw.binaryLaw A).infoDensity x := by
  unfold DiscreteLaw.infoDensity
  have h : (fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.fourLevelLaw A a 0 le_rfl (by norm_num)).MFun (x + z))) =
      fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.binaryLaw A).MFun (x + z)) := by
    ext z; rw [fourLevelLaw_MFun_eq]; ring_nf
  rw [h]

/-- `fourLevelLaw A a 1` has the same `MFun` and `infoDensity` as `binaryLaw a`. -/
lemma fourLevelLaw_one_infoDensity (A a x : ℝ) :
    (DiscreteLaw.fourLevelLaw A a 1 (by norm_num) le_rfl).infoDensity x =
      (DiscreteLaw.binaryLaw a).infoDensity x := by
  unfold DiscreteLaw.infoDensity
  have h : (fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.fourLevelLaw A a 1 (by norm_num) le_rfl).MFun (x + z))) =
      fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.binaryLaw a).MFun (x + z)) := by
    ext z; rw [fourLevelLaw_MFun_eq]; ring_nf
  rw [h]

/-- Existence and uniqueness of the maximizer `α⋆(a) ∈ [0, 1]` of `fourLevelMI A a`. -/
theorem fourLevelMI_existsUnique_max {A a : ℝ} (ha : 0 < a) (haA : a < A) :
    ∃! α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (fourLevelMI A a) (Set.Icc 0 1) α := by
  obtain ⟨α, hα, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (continuousOn_fourLevelMI A a)
  refine ⟨α, ⟨hα, hmax⟩, fun α' ⟨hα', hmax'⟩ => ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) * α' + (1 / 2 : ℝ) * α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hα'.1, hα.1], by linarith [hα'.2, hα.2]⟩
  have hsc := (fourLevelMI_strictConcave ha haA).2 hα' hα hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have h1 : fourLevelMI A a α ≤ fourLevelMI A a α' := hmax' hα
  have h2 : fourLevelMI A a α' ≤ fourLevelMI A a α := hmax hα'
  have h3 : fourLevelMI A a ((1 / 2 : ℝ) * α' + (1 / 2 : ℝ) * α) ≤ fourLevelMI A a α := hmax hmid_mem
  linarith

/-- Theorem 2(3c): `α⋆(a) ∈ (0, 1)` iff `G_{B_A}(a) > 0`. -/
theorem fourLevel_maximizer_interior_iff {A a α : ℝ} (ha : 0 < a) (haA : a < A)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hmax : IsMaxOn (fourLevelMI A a) (Set.Icc 0 1) α) :
    α ∈ Set.Ioo (0 : ℝ) 1 ↔ 0 < (DiscreteLaw.binaryLaw A).shiftedKKT A a := by
  have hd0 : HasDerivWithinAt (fourLevelMI A a) ((DiscreteLaw.binaryLaw A).shiftedKKT A a) (Set.Icc 0 1) 0 := by
    have h := hasDerivWithinAt_fourLevelMI_alpha (A := A) (a := a) (α := 0) le_rfl (by norm_num)
    simpa only [DiscreteLaw.shiftedKKT, fourLevelLaw_zero_infoDensity] using h
  have hd1 : HasDerivWithinAt (fourLevelMI A a) ((DiscreteLaw.binaryLaw a).shiftedKKT A a) (Set.Icc 0 1) 1 := by
    have h := hasDerivWithinAt_fourLevelMI_alpha (A := A) (a := a) (α := 1) (by norm_num) le_rfl
    simpa only [DiscreteLaw.shiftedKKT, fourLevelLaw_one_infoDensity] using h
  have hα_lt1 : α < 1 := by
    by_contra hge
    have hα1 : α = 1 := le_antisymm hα.2 (not_lt.mp hge)
    subst hα1
    have hneg := binaryLaw_shiftedKKT_lt_zero ha haA
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd1
    have hev : ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1 \ {1}] (1 : ℝ),
        slope (fourLevelMI A a) 1 x < 0 := hslope.eventually (gt_mem_nhds hneg)
    have hmem : ∃ x ∈ Set.Icc (0 : ℝ) 1 \ {1}, slope (fourLevelMI A a) 1 x < 0 := by
      have hne_bot : (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] (1 : ℝ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        refine Metric.mem_closure_iff.mpr fun ε hε => ⟨1 - min (1 / 2) (ε / 2), ?_, ?_⟩
        · constructor
          · constructor <;> linarith [min_le_left (1 / 2 : ℝ) (ε / 2), lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]
          · simp only [Set.mem_singleton_iff]
            linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]
        · rw [Real.dist_eq, show (1 : ℝ) - (1 - min (1 / 2) (ε / 2)) = min (1 / 2) (ε / 2) by ring,
            abs_of_pos (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε))]
          linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
      exact hne_bot.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hev)
    obtain ⟨x, ⟨hx_icc, hx_ne⟩, hlt⟩ := hmem
    rw [slope_def_field] at hlt
    have hx_lt : x < 1 := lt_of_le_of_ne hx_icc.2 hx_ne
    have hfx_le : fourLevelMI A a x ≤ fourLevelMI A a 1 := hmax hx_icc
    have hge0 : 0 ≤ (fourLevelMI A a x - fourLevelMI A a 1) / (x - 1) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr hfx_le) (sub_neg.mpr hx_lt).le
    linarith
  constructor
  · intro hioo
    have hgt0 : 0 < α := hioo.1
    have hle : fourLevelMI A a 0 < fourLevelMI A a α := by
      by_contra hge
      have heq : fourLevelMI A a 0 = fourLevelMI A a α := le_antisymm (hmax ⟨le_rfl, by norm_num⟩) (not_lt.mp hge)
      obtain ⟨_, _, huniq⟩ := fourLevelMI_existsUnique_max ha haA
      have hmax0 : IsMaxOn (fourLevelMI A a) (Set.Icc 0 1) 0 := fun x hx => by
        rw [heq]; exact hmax hx
      have : (0 : ℝ) = α := (huniq 0 ⟨⟨le_rfl, by norm_num⟩, hmax0⟩).trans (huniq α ⟨hα, hmax⟩).symm
      linarith
    have hT := fourLevel_topsoe_diff (A := A) (a := a) le_rfl (by norm_num) hα.1 hα.2
    rw [← fourLevelMI_eq le_rfl (by norm_num), ← fourLevelMI_eq hα.1 hα.2] at hT
    have hkl := (DiscreteLaw.fourLevelLaw A a α hα.1 hα.2).kl_outPdf_nonneg
      (DiscreteLaw.fourLevelLaw A a 0 le_rfl (by norm_num))
    simp only [DiscreteLaw.shiftedKKT, fourLevelLaw_zero_infoDensity, sub_zero] at hT
    unfold DiscreteLaw.shiftedKKT
    nlinarith
  · intro hGpos
    refine ⟨?_, hα_lt1⟩
    by_contra hle0
    have hα0 : α = 0 := le_antisymm (not_lt.mp hle0) hα.1
    subst hα0
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd0
    have hev : ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ),
        0 < slope (fourLevelMI A a) 0 x := hslope.eventually (lt_mem_nhds hGpos)
    have hne_bot : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      refine Metric.mem_closure_iff.mpr fun ε hε => ⟨min (1 / 2) (ε / 2), ?_, ?_⟩
      · constructor
        · exact ⟨(lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)).le,
            (min_le_left _ _).trans (by norm_num)⟩
        · simp only [Set.mem_singleton_iff]
          exact (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)).ne'
      · rw [Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε))]
        linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
    obtain ⟨x, ⟨hx_icc, hx_ne⟩, hgt⟩ := hne_bot.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hev)
    change 0 < slope (fourLevelMI A a) 0 x at hgt
    rw [slope_def_field] at hgt
    have hx_pos : 0 < x := lt_of_le_of_ne hx_icc.1 (Ne.symm hx_ne)
    have hfx_le : fourLevelMI A a x ≤ fourLevelMI A a 0 := hmax hx_icc
    have hle0' : (fourLevelMI A a x - fourLevelMI A a 0) / (x - 0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx_le) (by linarith)
    linarith

/-- The four-level profile `J_A(a) = max_{α ∈ [0, 1]} I(P_{a,α})`. -/
noncomputable def fourLevelProfile (A a : ℝ) : ℝ :=
  sSup ((fourLevelMI A a) '' Set.Icc 0 1)

/-- The unique maximizer `α⋆(a) ∈ [0, 1]` for `0 < a < A` (and `0` outside). -/
noncomputable def fourLevelAlphaStar (A a : ℝ) : ℝ :=
  if h : 0 < a ∧ a < A then
    Classical.choose (fourLevelMI_existsUnique_max h.1 h.2)
  else 0

lemma fourLevelAlphaStar_spec {A a : ℝ} (ha : 0 < a) (haA : a < A) :
    fourLevelAlphaStar A a ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMaxOn (fourLevelMI A a) (Set.Icc 0 1) (fourLevelAlphaStar A a) := by
  unfold fourLevelAlphaStar
  rw [dif_pos ⟨ha, haA⟩]
  exact (Classical.choose_spec (fourLevelMI_existsUnique_max ha haA)).1

lemma fourLevelProfile_eq {A a : ℝ} (ha : 0 < a) (haA : a < A) :
    fourLevelProfile A a = fourLevelMI A a (fourLevelAlphaStar A a) := by
  obtain ⟨hmem, hmax⟩ := fourLevelAlphaStar_spec ha haA
  unfold fourLevelProfile
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨fourLevelMI A a (fourLevelAlphaStar A a), ⟨_, hmem, rfl⟩⟩ ?_
    rintro _ ⟨α, hα, rfl⟩; exact hmax hα
  · exact le_csSup ⟨fourLevelMI A a (fourLevelAlphaStar A a),
      fun _ ⟨α, hα, hy⟩ => hy ▸ hmax hα⟩ ⟨_, hmem, rfl⟩

/-- At an interior maximizer `α⋆ ∈ (0, 1)`, `G_{P_{a,α⋆}}(a) = 0`. -/
lemma fourLevelAlphaStar_shiftedKKT_zero {A a : ℝ} (ha : 0 < a) (haA : a < A)
    (hG : 0 < (DiscreteLaw.binaryLaw A).shiftedKKT A a) :
    let α := fourLevelAlphaStar A a
    have hmem := (fourLevelAlphaStar_spec ha haA).1
    (DiscreteLaw.fourLevelLaw A a α hmem.1 hmem.2).shiftedKKT A a = 0 := by
  intro α hmem
  have hmax := (fourLevelAlphaStar_spec ha haA).2
  have hioo : α ∈ Set.Ioo (0 : ℝ) 1 := (fourLevel_maximizer_interior_iff ha haA hmem hmax).mpr hG
  have hd : HasDerivAt (fourLevelMI A a) ((DiscreteLaw.fourLevelLaw A a α hmem.1 hmem.2).shiftedKKT A a) α :=
    (hasDerivWithinAt_fourLevelMI_alpha hmem.1 hmem.2).hasDerivAt (Icc_mem_nhds hioo.1 hioo.2)
  have hloc : IsLocalMax (fourLevelMI A a) α :=
    Filter.eventually_of_mem (Icc_mem_nhds hioo.1 hioo.2) fun x hx => hmax hx
  rw [← hd.deriv]
  exact hloc.deriv_eq_zero

/-- Joint continuity of `(a, α) ↦ fourLevelMI A a α` on `(0, A) × [0, 1]`. -/
lemma continuousOn_fourLevelMI_joint (A : ℝ) (hA : 0 < A) :
    ContinuousOn (fun p : ℝ × ℝ => fourLevelMI A p.1 p.2) (Set.Ioo 0 A ×ˢ Set.Icc 0 1) := by
  -- Use `I(P) = (1-α) i_P(A) + α i_P(a)` and dominated convergence for `i_P(x)`
  have hlog_bound : ∀ (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) A) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (y : ℝ),
      |Real.log ((DiscreteLaw.fourLevelLaw A a α hα.1 hα.2).MFun y)| ≤ A ^ 2 / 2 + A * |y| := by
    intro a ha α hα y
    have hM_lo : Real.exp (-(A ^ 2 / 2)) ≤ (DiscreteLaw.fourLevelLaw A a α hα.1 hα.2).MFun y := by
      rw [fourLevelLaw_MFun_eq]
      have h1 : Real.exp (-(A ^ 2 / 2)) ≤ (DiscreteLaw.binaryLaw A).MFun y := by
        unfold DiscreteLaw.MFun DiscreteLaw.binaryLaw
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_sq]
        have : Real.exp (-(A ^ 2 / 2)) * ((Real.exp (-A * y) + Real.exp (A * y)) / 2) =
            (1 / 2) * Real.exp (-A * y - A ^ 2 / 2) + (1 / 2) * Real.exp (A * y - A ^ 2 / 2) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
        rw [← this]
        have hcosh : 1 ≤ (Real.exp (-A * y) + Real.exp (A * y)) / 2 := by
          have := Real.one_le_cosh (A * y); rw [Real.cosh_eq] at this; rw [neg_mul]; linarith
        nlinarith [Real.exp_pos (-(A ^ 2 / 2))]
      have h2 : Real.exp (-(A ^ 2 / 2)) ≤ (DiscreteLaw.binaryLaw a).MFun y := by
        unfold DiscreteLaw.MFun DiscreteLaw.binaryLaw
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_sq]
        have : Real.exp (-(a ^ 2 / 2)) * ((Real.exp (-a * y) + Real.exp (a * y)) / 2) =
            (1 / 2) * Real.exp (-a * y - a ^ 2 / 2) + (1 / 2) * Real.exp (a * y - a ^ 2 / 2) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
        rw [← this]
        have hcosh : 1 ≤ (Real.exp (-a * y) + Real.exp (a * y)) / 2 := by
          have := Real.one_le_cosh (a * y); rw [Real.cosh_eq] at this; rw [neg_mul]; linarith
        have hexp : Real.exp (-(A ^ 2 / 2)) ≤ Real.exp (-(a ^ 2 / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [ha.1, ha.2])
        nlinarith [Real.exp_pos (-(a ^ 2 / 2))]
      nlinarith [hα.1, hα.2]
    have hM_hi : (DiscreteLaw.fourLevelLaw A a α hα.1 hα.2).MFun y ≤ Real.exp (A * |y|) := by
      unfold DiscreteLaw.MFun
      rw [fourLevelLaw_sum A a α hα.1 hα.2 (fun x => Real.exp (x * y - x ^ 2 / 2))]
      have hb : ∀ x : ℝ, |x| ≤ A → Real.exp (x * y - x ^ 2 / 2) ≤ Real.exp (A * |y|) := fun x hx =>
        Real.exp_le_exp.mpr (by
          have h1 : x * y ≤ |x * y| := le_abs_self _
          rw [abs_mul] at h1
          have h2 : |x| * |y| ≤ A * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg y)
          nlinarith [sq_nonneg x])
      have h1 := hb (-A) (by rw [abs_neg, abs_of_pos hA])
      have h2 := hb (-a) (by rw [abs_neg, abs_of_pos ha.1]; exact ha.2.le)
      have h3 := hb a (by rw [abs_of_pos ha.1]; exact ha.2.le)
      have h4 := hb A (by rw [abs_of_pos hA])
      nlinarith [hα.1, hα.2]
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hM_lo
      rw [Real.log_exp] at this; linarith [mul_nonneg hA.le (abs_nonneg y)]
    · have := Real.log_le_log ((DiscreteLaw.fourLevelLaw A a α hα.1 hα.2).MFun_pos y) hM_hi
      rw [Real.log_exp] at this; linarith [sq_nonneg A]
  -- Define continuous extension of `MFun(a, α, y)` to all `(a, α)`
  let Mext : ℝ × ℝ → ℝ → ℝ := fun p y =>
    (1 - p.2) * (DiscreteLaw.binaryLaw A).MFun y + p.2 * (DiscreteLaw.binaryLaw p.1).MFun y
  have hMext_cont : ∀ y : ℝ, Continuous (fun p : ℝ × ℝ => Mext p y) := fun y => by
    dsimp only [Mext, DiscreteLaw.MFun, DiscreteLaw.binaryLaw]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    fun_prop
  have hMext_eq : ∀ p : ℝ × ℝ, ∀ h0 : 0 ≤ p.2, ∀ h1 : p.2 ≤ 1, ∀ y : ℝ,
      Mext p y = (DiscreteLaw.fourLevelLaw A p.1 p.2 h0 h1).MFun y :=
    fun p h0 h1 y => (fourLevelLaw_MFun_eq A p.1 p.2 h0 h1 y).symm
  -- Continuity of `(p, x) ↦ ∫ φ(z) log(Mext p (x + z)) dz` on `(Ioo 0 A ×ˢ Icc 0 1)` for `x = A` and `x = p.1`
  have hint_cont : ∀ (x : ℝ × ℝ → ℝ), ContinuousOn x (Set.Ioo 0 A ×ˢ Set.Icc 0 1) →
      (∀ p ∈ Set.Ioo 0 A ×ˢ Set.Icc 0 1, |x p| ≤ A) →
      ContinuousOn (fun p : ℝ × ℝ => ∫ z : ℝ, stdGauss z * Real.log (Mext p (x p + z)))
        (Set.Ioo 0 A ×ˢ Set.Icc 0 1) := by
    intro x hx_cont hx_bd p₀ hp₀
    refine continuousWithinAt_of_dominated
      (bound := fun z => (3 * A ^ 2 / 2) * stdGauss z + A * (|z| ^ 1 * stdGauss z)) ?_ ?_ ?_ ?_
    · refine eventually_of_mem self_mem_nhdsWithin fun p hp => ?_
      have hcont_z : Continuous (fun z : ℝ => stdGauss z * Real.log (Mext p (x p + z))) := by
        have hM_z : Continuous (fun z : ℝ => Mext p (x p + z)) := by
          dsimp only [Mext, DiscreteLaw.MFun, DiscreteLaw.binaryLaw]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          fun_prop
        refine continuous_stdGauss.mul (hM_z.log fun z => ?_)
        rw [hMext_eq p hp.2.1 hp.2.2]
        exact ((DiscreteLaw.fourLevelLaw A p.1 p.2 hp.2.1 hp.2.2).MFun_pos _).ne'
      exact hcont_z.aestronglyMeasurable
    · refine eventually_of_mem self_mem_nhdsWithin fun p hp => ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z), pow_one, hMext_eq p hp.2.1 hp.2.2]
      have h1 := hlog_bound p.1 hp.1 p.2 hp.2 (x p + z)
      have h2 : |x p + z| ≤ A + |z| := (abs_add_le _ _).trans (by linarith [hx_bd p hp])
      have h3 : A ^ 2 / 2 + A * |x p + z| ≤ 3 * A ^ 2 / 2 + A * |z| := by nlinarith [hA]
      have := mul_le_mul_of_nonneg_left (h1.trans h3) (stdGauss_nonneg z)
      linarith
    · exact integrable_add_fun (integrable_stdGauss.const_mul _) ((integrable_abs_pow_mul_stdGauss 1).const_mul _)
    · refine ae_of_all _ fun z => ?_
      have hcomp : ContinuousWithinAt (fun p : ℝ × ℝ => Mext p (x p + z))
          (Set.Ioo 0 A ×ˢ Set.Icc 0 1) p₀ := by
        dsimp only [Mext, DiscreteLaw.MFun, DiscreteLaw.binaryLaw]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hx' := hx_cont p₀ hp₀
        have hp1 : ContinuousWithinAt (fun p : ℝ × ℝ => p.1) (Set.Ioo 0 A ×ˢ Set.Icc 0 1) p₀ :=
          continuous_fst.continuousWithinAt
        have hp2 : ContinuousWithinAt (fun p : ℝ × ℝ => p.2) (Set.Ioo 0 A ×ˢ Set.Icc 0 1) p₀ :=
          continuous_snd.continuousWithinAt
        have hxz : ContinuousWithinAt (fun p : ℝ × ℝ => x p + z) (Set.Ioo 0 A ×ˢ Set.Icc 0 1) p₀ :=
          hx'.add continuousWithinAt_const
        fun_prop (disch := assumption)
      have hpos : Mext p₀ (x p₀ + z) ≠ 0 := by
        rw [hMext_eq p₀ hp₀.2.1 hp₀.2.2]
        exact ((DiscreteLaw.fourLevelLaw A p₀.1 p₀.2 hp₀.2.1 hp₀.2.2).MFun_pos _).ne'
      exact continuousWithinAt_const.mul (hcomp.log hpos)
  have hcA := hint_cont (fun _ => A) continuousOn_const (fun _ _ => by rw [abs_of_pos hA])
  have hca := hint_cont (fun p => p.1) continuous_fst.continuousOn (fun p hp => by rw [abs_of_pos hp.1.1]; exact hp.1.2.le)
  have heq_on : Set.EqOn (fun p : ℝ × ℝ => fourLevelMI A p.1 p.2)
      (fun p : ℝ × ℝ => (1 - p.2) * (A ^ 2 / 2 - ∫ z : ℝ, stdGauss z * Real.log (Mext p (A + z))) +
        p.2 * (p.1 ^ 2 / 2 - ∫ z : ℝ, stdGauss z * Real.log (Mext p (p.1 + z))))
      (Set.Ioo 0 A ×ˢ Set.Icc 0 1) := by
    intro p hp
    dsimp only
    rw [fourLevelMI_eq hp.2.1 hp.2.2]
    let P := DiscreteLaw.fourLevelLaw A p.1 p.2 hp.2.1 hp.2.2
    have heven : ∀ x, P.infoDensity (-x) = P.infoDensity x :=
      DiscreteLaw.infoDensity_even_of_symm (fourLevelLaw_symm A p.1 p.2 hp.2.1 hp.2.2)
    have hsum : P.mutualInfo = (1 - p.2) * P.infoDensity A + p.2 * P.infoDensity p.1 := by
      unfold DiscreteLaw.mutualInfo
      rw [fourLevelLaw_sum A p.1 p.2 hp.2.1 hp.2.2 P.infoDensity, heven A, heven p.1]; ring
    rw [hsum]
    unfold DiscreteLaw.infoDensity
    simp_rw [hMext_eq p hp.2.1 hp.2.2]
    rfl
  refine ContinuousOn.congr ?_ heq_on
  exact (((continuousOn_const.sub continuous_snd.continuousOn).mul (continuousOn_const.sub hcA)).add
    (continuous_snd.continuousOn.mul ((continuous_fst.continuousOn.pow 2 |>.div_const 2).sub hca)))

/-- Continuity of the unique maximizer `a ↦ fourLevelAlphaStar A a` on `(0, A)`. -/
lemma continuousOn_fourLevelAlphaStar {A : ℝ} (hA : 0 < A) :
    ContinuousOn (fourLevelAlphaStar A) (Set.Ioo 0 A) := by
  intro a₀ ha₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let α₀ := fourLevelAlphaStar A a₀
  have hα₀_spec := fourLevelAlphaStar_spec ha₀.1 ha₀.2
  -- On the compact set `K = [0, 1] \ (α₀ - ε, α₀ + ε)`, `fourLevelMI A a₀` is strictly below its max at `α₀`
  let K : Set ℝ := Set.Icc 0 1 \ Metric.ball α₀ ε
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    obtain ⟨β, hβK, hβ_max⟩ := hK_comp.exists_isMaxOn hK ((continuousOn_fourLevelMI A a₀).mono Set.diff_subset)
    have hβ_lt : fourLevelMI A a₀ β < fourLevelMI A a₀ α₀ := by
      have hle := hα₀_spec.2 hβK.1
      refine lt_of_le_of_ne hle fun heq => ?_
      have hmaxβ : IsMaxOn (fourLevelMI A a₀) (Set.Icc 0 1) β := fun x hx => by
        rw [heq]; exact hα₀_spec.2 hx
      obtain ⟨_, _, huniq⟩ := fourLevelMI_existsUnique_max ha₀.1 ha₀.2
      have : β = α₀ := (huniq β ⟨hβK.1, hmaxβ⟩).trans (huniq α₀ hα₀_spec).symm
      rw [this] at hβK
      exact hβK.2 (Metric.mem_ball_self hε)
    let gap := fourLevelMI A a₀ α₀ - fourLevelMI A a₀ β
    have hgap : 0 < gap := sub_pos.mpr hβ_lt
    -- By joint continuity on compact `{a₀} × [0, 1]`, there is `δ > 0` such that for `|a - a₀| < δ`
    -- and all `α ∈ [0, 1]`, `|fourLevelMI A a α - fourLevelMI A a₀ α| < gap / 3`.
    have hcont_joint := continuousOn_fourLevelMI_joint A hA
    have hunif : ∃ δ > 0, ∀ a ∈ Set.Ioo (0 : ℝ) A, |a - a₀| < δ → ∀ α ∈ Set.Icc (0 : ℝ) 1,
        |fourLevelMI A a α - fourLevelMI A a₀ α| < gap / 3 := by
      -- Compactness of `[0, 1]` cover
      have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ p ∈ Set.Ioo 0 A ×ˢ Set.Icc 0 1,
          dist p (a₀, α) < δ → |fourLevelMI A p.1 p.2 - fourLevelMI A a₀ α| < gap / 6 := fun α hα => by
        have hc := Metric.continuousWithinAt_iff.mp (hcont_joint (a₀, α) ⟨ha₀, hα⟩) (gap / 6) (by linarith)
        simpa only [Real.dist_eq] using hc
      choose δ_f hδ_pos hδ_bd using fun α : Set.Icc (0 : ℝ) 1 => hpt α.1 α.2
      have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ α : Set.Icc (0 : ℝ) 1, Metric.ball α.1 (δ_f α / 2) := fun α hα =>
        Set.mem_iUnion.mpr ⟨⟨α, hα⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨α, hα⟩))⟩
      obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun α : Set.Icc (0 : ℝ) 1 => Metric.ball α.1 (δ_f α / 2))
        (fun _ => Metric.isOpen_ball) hcov
      have hs_ne : s.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
        have := hs h0; simp [hemp] at this
      let δ := s.inf' hs_ne fun α => δ_f α / 2
      have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun α _ => half_pos (hδ_pos α)
      refine ⟨δ, hδ, fun a ha hdist α hα => ?_⟩
      have hmem := hs hα
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨αc, hαc_s, hα_ball⟩ := hmem
      have hδ_le : δ ≤ δ_f αc / 2 := Finset.inf'_le (fun α => δ_f α / 2) hαc_s
      have hd1 : dist (a, α) (a₀, αc.1) < δ_f αc := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq]; linarith, lt_trans (Metric.mem_ball.mp hα_ball) (by linarith [hδ_pos αc])⟩
      have hd2 : dist (a₀, α) (a₀, αc.1) < δ_f αc := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simp [hδ_pos αc], lt_trans (Metric.mem_ball.mp hα_ball) (by linarith [hδ_pos αc])⟩
      have h1 := hδ_bd αc (a, α) ⟨ha, hα⟩ hd1
      have h2 := hδ_bd αc (a₀, α) ⟨ha₀, hα⟩ hd2
      have htri := abs_sub_le (fourLevelMI A a α) (fourLevelMI A a₀ αc.1) (fourLevelMI A a₀ α)
      rw [abs_sub_comm (fourLevelMI A a₀ αc.1)] at htri
      linarith
    obtain ⟨δ, hδ, hunif⟩ := hunif
    refine ⟨δ, hδ, fun a ha hdist => ?_⟩
    rw [Real.dist_eq] at hdist
    have hα_spec := fourLevelAlphaStar_spec ha.1 ha.2
    by_contra hfar
    have hmemK : fourLevelAlphaStar A a ∈ K := ⟨hα_spec.1, hfar⟩
    have h1 := hβ_max hmemK
    have h2 := hunif a ha hdist (fourLevelAlphaStar A a) hα_spec.1
    have h3 := hunif a ha hdist α₀ hα₀_spec.1
    have h4 := hα_spec.2 hα₀_spec.1
    have h2' := (abs_lt.mp h2).2
    have h3' := (abs_lt.mp h3).1
    dsimp only [gap] at h2' h3'
    have h4' : fourLevelMI A a α₀ ≤ fourLevelMI A a (fourLevelAlphaStar A a) := h4
    have h1' : fourLevelMI A a₀ (fourLevelAlphaStar A a) ≤ fourLevelMI A a₀ β := h1
    linarith
  · -- `K` is empty, so `[0, 1] ⊆ ball α₀ ε`, hence every `α⋆(a) ∈ [0, 1]` is within `ε` of `α₀`
    refine ⟨1, one_pos, fun a ha _ => ?_⟩
    have hα_spec := fourLevelAlphaStar_spec ha.1 ha.2
    by_contra hfar
    exact hK ⟨fourLevelAlphaStar A a, hα_spec.1, hfar⟩

/-- Elementary KL upper bound: `klFun u ≤ (u - 1)^2` for `u > 0`. -/
lemma klFun_le_sq {u : ℝ} (hu : 0 < u) : InformationTheory.klFun u ≤ (u - 1) ^ 2 := by
  unfold InformationTheory.klFun
  have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  nlinarith

/-- Theorem 2(3d): Envelope derivative `J_A'(a) = α⋆(a) * i'_{P_{a, α⋆(a)}}(a)` on `U_A`. -/
theorem hasDerivAt_fourLevelProfile {A a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀A : a₀ < A)
    (hG : 0 < (DiscreteLaw.binaryLaw A).shiftedKKT A a₀) :
    let α₀ := fourLevelAlphaStar A a₀
    have hmem := (fourLevelAlphaStar_spec ha₀ ha₀A).1
    HasDerivAt (fourLevelProfile A)
      (α₀ * deriv (DiscreteLaw.fourLevelLaw A a₀ α₀ hmem.1 hmem.2).infoDensity a₀) a₀ := by
  intro α₀ hmem
  have hA : 0 < A := lt_trans ha₀ ha₀A
  have hmax₀ := (fourLevelAlphaStar_spec ha₀ ha₀A).2
  have hioo : α₀ ∈ Set.Ioo (0 : ℝ) 1 := (fourLevel_maximizer_interior_iff ha₀ ha₀A hmem hmax₀).mpr hG
  let P₀ := DiscreteLaw.fourLevelLaw A a₀ α₀ hmem.1 hmem.2
  have hG₀ : P₀.shiftedKKT A a₀ = 0 := fourLevelAlphaStar_shiftedKKT_zero ha₀ ha₀A hG
  have heven₀ : ∀ x, P₀.infoDensity (-x) = P₀.infoDensity x :=
    DiscreteLaw.infoDensity_even_of_symm (fourLevelLaw_symm A a₀ α₀ hmem.1 hmem.2)
  have hI₀ : fourLevelProfile A a₀ = P₀.infoDensity A := by
    rw [fourLevelProfile_eq ha₀ ha₀A, fourLevelMI_eq hmem.1 hmem.2]
    unfold DiscreteLaw.mutualInfo
    rw [fourLevelLaw_sum A a₀ α₀ hmem.1 hmem.2 P₀.infoDensity, heven₀ A, heven₀ a₀]
    unfold DiscreteLaw.shiftedKKT at hG₀
    have hi : P₀.infoDensity a₀ = P₀.infoDensity A := by linarith
    rw [hi]; ring
  have hi₀_eq : P₀.infoDensity a₀ = P₀.infoDensity A := by
    unfold DiscreteLaw.shiftedKKT at hG₀; linarith
  -- Upper bound on `J_A(a) - J_A(a₀)` via Topsøe duality against `P₀`
  have hub : ∀ a ∈ Set.Ioo (0 : ℝ) A,
      fourLevelProfile A a - fourLevelProfile A a₀ ≤
        fourLevelAlphaStar A a * (P₀.infoDensity a - P₀.infoDensity a₀) := by
    intro a ha
    have hspec := fourLevelAlphaStar_spec ha.1 ha.2
    rw [fourLevelProfile_eq ha.1 ha.2, fourLevelMI_eq hspec.1.1 hspec.1.2, hI₀]
    have hT := (DiscreteLaw.fourLevelLaw A a (fourLevelAlphaStar A a) hspec.1.1 hspec.1.2).topsoe_le P₀
    rw [fourLevelLaw_sum A a (fourLevelAlphaStar A a) hspec.1.1 hspec.1.2 P₀.infoDensity,
      heven₀ A, heven₀ a] at hT
    rw [hi₀_eq]; nlinarith
  -- Lower bound on `J_A(a) - J_A(a₀)` via `J_A(a) ≥ I(P_{a, α₀})` and Topsøe identity
  have hlb : ∀ a ∈ Set.Ioo (0 : ℝ) A,
      α₀ * (P₀.infoDensity a - P₀.infoDensity a₀) -
        ∫ y : ℝ, (DiscreteLaw.fourLevelLaw A a α₀ hmem.1 hmem.2).outPdf y *
          Real.log ((DiscreteLaw.fourLevelLaw A a α₀ hmem.1 hmem.2).outPdf y / P₀.outPdf y) ≤
        fourLevelProfile A a - fourLevelProfile A a₀ := by
    intro a ha
    have hspec := fourLevelAlphaStar_spec ha.1 ha.2
    have hge : fourLevelMI A a α₀ ≤ fourLevelProfile A a := by
      rw [fourLevelProfile_eq ha.1 ha.2]; exact hspec.2 hmem
    rw [fourLevelMI_eq hmem.1 hmem.2] at hge
    have hT := (DiscreteLaw.fourLevelLaw A a α₀ hmem.1 hmem.2).topsoe_identity P₀
    rw [fourLevelLaw_sum A a α₀ hmem.1 hmem.2 P₀.infoDensity, heven₀ A, heven₀ a] at hT
    rw [hI₀, hi₀_eq]; nlinarith
  -- Quadratic bound `D(P_{a, α₀} ‖ P₀) ≤ C * (a - a₀)^2` for `a` near `a₀`
  let δ := min (a₀ / 2) ((A - a₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos ha₀) (half_pos (sub_pos.mpr ha₀A))
  let aMax := a₀ + δ
  have haMax_lt : aMax < A := by dsimp [aMax, δ]; linarith [min_le_right (a₀ / 2) ((A - a₀) / 2)]
  have hkl_quad : ∃ C > 0, ∀ a ∈ Set.Ioo (a₀ - δ) (a₀ + δ),
      ∫ y : ℝ, (DiscreteLaw.fourLevelLaw A a α₀ hmem.1 hmem.2).outPdf y *
        Real.log ((DiscreteLaw.fourLevelLaw A a α₀ hmem.1 hmem.2).outPdf y / P₀.outPdf y) ≤
        C * (a - a₀) ^ 2 := by
    -- Pointwise: `|g_a(y) - g_{a₀}(y)| ≤ |a - a₀| * (A + |y|) * stdGauss y * exp(aMax * |y|)`
    -- and `P₀.outPdf y ≥ (1 - α₀) * g_A(y) ≥ (1 - α₀)/2 * stdGauss y * exp(A * |y| - A^2/2)`.
    -- Hence `(P_a.outPdf y - P₀.outPdf y)^2 / P₀.outPdf y ≤ C₀ * (a - a₀)^2 * (A + |y|)^2 * stdGauss y * exp((2*aMax - A) * |y|)`
    -- Wait: `2 * aMax - A` could be positive, so multiply by `stdGauss y` (which decays as `exp(-y^2/2)`!) — STILL INTEGRABLE!
    have hbd_int : Integrable (fun y : ℝ => (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) volume := by
      have hrew : (fun y : ℝ => (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) =
          fun y => A ^ 2 * (|y| ^ 0 * Real.exp (2 * A * |y|) * stdGauss y) +
            (2 * A * (|y| ^ 1 * Real.exp (2 * A * |y|) * stdGauss y) +
              |y| ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
        ext y; simp only [pow_zero, pow_one]; ring
      rw [hrew]
      exact integrable_add_fun ((integrable_poly_exp_abs_mul_stdGauss 0 (2 * A)).const_mul _)
        (integrable_add_fun ((integrable_poly_exp_abs_mul_stdGauss 1 (2 * A)).const_mul _)
          (integrable_poly_exp_abs_mul_stdGauss 2 (2 * A)))
    let K_const := 2 * Real.exp (A ^ 2 / 2) / (1 - α₀)
    have hK_pos : 0 < K_const := by dsimp [K_const]; have : 0 < 1 - α₀ := sub_pos.mpr hioo.2; positivity
    let C := K_const * (∫ y : ℝ, (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) + 1
    have hC_pos' : 0 < C := by
      have hint_nn : 0 ≤ ∫ y : ℝ, (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y :=
        integral_nonneg fun y => by have := stdGauss_nonneg y; positivity
      dsimp [C]; nlinarith
    refine ⟨C, hC_pos', fun a ha => ?_⟩
    have ha_pos : 0 < a := by dsimp [δ] at ha; linarith [min_le_left (a₀ / 2) ((A - a₀) / 2), ha.1]
    have ha_ltA : a < A := lt_trans ha.2 haMax_lt
    let Pa := DiscreteLaw.fourLevelLaw A a α₀ hmem.1 hmem.2
    have hkl_le_chi2 : ∫ y : ℝ, Pa.outPdf y * Real.log (Pa.outPdf y / P₀.outPdf y) ≤
        ∫ y : ℝ, K_const * (a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
      have hsub_zero : ∫ y : ℝ, (Pa.outPdf y - P₀.outPdf y) = 0 := by
        rw [integral_sub Pa.integrable_outPdf P₀.integrable_outPdf, Pa.integral_outPdf, P₀.integral_outPdf, sub_self]
      have hle : ∫ y : ℝ, (Pa.outPdf y * Real.log (Pa.outPdf y / P₀.outPdf y) - (Pa.outPdf y - P₀.outPdf y)) ≤
          ∫ y : ℝ, K_const * (a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
        refine integral_mono (integrable_sub_fun (Pa.integrable_outPdf_mul_log_div P₀)
          (integrable_sub_fun Pa.integrable_outPdf P₀.integrable_outPdf))
          (hbd_int.const_mul _) fun y => ?_
        have hP₀_pos := P₀.outPdf_pos y
        have hPa_pos := Pa.outPdf_pos y
        have hkl_eq : Pa.outPdf y * Real.log (Pa.outPdf y / P₀.outPdf y) - (Pa.outPdf y - P₀.outPdf y) =
            P₀.outPdf y * InformationTheory.klFun (Pa.outPdf y / P₀.outPdf y) := by
          unfold InformationTheory.klFun; field_simp [hP₀_pos.ne']; ring
        rw [hkl_eq]
        have hkl_sq : P₀.outPdf y * InformationTheory.klFun (Pa.outPdf y / P₀.outPdf y) ≤
            (Pa.outPdf y - P₀.outPdf y) ^ 2 / P₀.outPdf y := by
          have := mul_le_mul_of_nonneg_left (klFun_le_sq (div_pos hPa_pos hP₀_pos)) hP₀_pos.le
          have hid : P₀.outPdf y * (Pa.outPdf y / P₀.outPdf y - 1) ^ 2 =
              (Pa.outPdf y - P₀.outPdf y) ^ 2 / P₀.outPdf y := by field_simp [hP₀_pos.ne']
          linarith
        -- Lower bound `P₀.outPdf y ≥ (1 - α₀) * stdGauss y * exp(-A^2 / 2)`
        have hP₀_lb : (1 - α₀) * Real.exp (-(A ^ 2 / 2)) * stdGauss y ≤ P₀.outPdf y := by
          rw [fourLevelLaw_outPdf_eq]
          have hba_nn : 0 ≤ α₀ * (DiscreteLaw.binaryLaw a₀).outPdf y :=
            mul_nonneg hmem.1 ((DiscreteLaw.binaryLaw a₀).outPdf_pos y).le
          have hbA_lb : Real.exp (-(A ^ 2 / 2)) * stdGauss y ≤ (DiscreteLaw.binaryLaw A).outPdf y := by
            unfold DiscreteLaw.outPdf DiscreteLaw.MFun DiscreteLaw.binaryLaw
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_sq]
            have : Real.exp (-(A ^ 2 / 2)) * ((Real.exp (-A * y) + Real.exp (A * y)) / 2) =
                (1 / 2) * Real.exp (-A * y - A ^ 2 / 2) + (1 / 2) * Real.exp (A * y - A ^ 2 / 2) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
            rw [← this]
            have hcosh : 1 ≤ (Real.exp (-A * y) + Real.exp (A * y)) / 2 := by
              have := Real.one_le_cosh (A * y); rw [Real.cosh_eq] at this; rw [neg_mul]; linarith
            have hprod : Real.exp (-(A ^ 2 / 2)) ≤ Real.exp (-(A ^ 2 / 2)) * ((Real.exp (-A * y) + Real.exp (A * y)) / 2) := by
              nlinarith [Real.exp_pos (-(A ^ 2 / 2))]
            nlinarith [stdGauss_pos y]
          nlinarith [sub_pos.mpr hioo.2]
        -- Upper bound `|Pa.outPdf y - P₀.outPdf y| ≤ |a - a₀| * (A + |y|) * exp(A * |y|) * stdGauss y`
        have hdiff_ub : |Pa.outPdf y - P₀.outPdf y| ≤
            |a - a₀| * (A + |y|) * Real.exp (A * |y|) * stdGauss y := by
          have hdiff_eq : Pa.outPdf y - P₀.outPdf y =
              α₀ * stdGauss y * ((DiscreteLaw.binaryLaw a).MFun y - (DiscreteLaw.binaryLaw a₀).MFun y) := by
            rw [fourLevelLaw_outPdf_eq, fourLevelLaw_outPdf_eq]
            unfold DiscreteLaw.outPdf; ring
          rw [hdiff_eq, abs_mul, abs_mul, abs_of_nonneg hmem.1, abs_of_pos (stdGauss_pos y)]
          -- MVT on `t ↦ (binaryLaw t).MFun y` between `a` and `a₀`
          have hmvt : |(DiscreteLaw.binaryLaw a).MFun y - (DiscreteLaw.binaryLaw a₀).MFun y| ≤
              (A + |y|) * Real.exp (A * |y|) * |a - a₀| := by
            let f : ℝ → ℝ := fun t => (DiscreteLaw.binaryLaw t).MFun y
            have hf_deriv : ∀ t : ℝ, HasDerivAt f
                ((1 / 2 : ℝ) * ((-y - t) * Real.exp (-t * y - t ^ 2 / 2) +
                  (y - t) * Real.exp (t * y - t ^ 2 / 2))) t := fun t => by
              have heq : f = fun t => (1 / 2 : ℝ) * Real.exp (-t * y - t ^ 2 / 2) +
                  (1 / 2 : ℝ) * Real.exp (t * y - t ^ 2 / 2) := by
                ext u; dsimp [f, DiscreteLaw.MFun, DiscreteLaw.binaryLaw]
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_sq]
              rw [heq]
              have h1 : HasDerivAt (fun u : ℝ => -u * y - u ^ 2 / 2) (-y - t) t := by
                convert ((hasDerivAt_id' t).neg.mul_const y).sub (((hasDerivAt_pow 2 t).div_const 2)) using 1; ring
              have h2 : HasDerivAt (fun u : ℝ => u * y - u ^ 2 / 2) (y - t) t := by
                convert ((hasDerivAt_id' t).mul_const y).sub (((hasDerivAt_pow 2 t).div_const 2)) using 1; ring
              convert ((h1.exp.const_mul (1 / 2 : ℝ)).add (h2.exp.const_mul (1 / 2 : ℝ))) using 1; ring
            have hbd_f' : ∀ t ∈ Set.Icc (min a a₀) (max a a₀),
                |deriv f t| ≤ (A + |y|) * Real.exp (A * |y|) := fun t ht => by
              rw [(hf_deriv t).deriv]
              have ht0 : 0 ≤ t := le_trans (le_min ha_pos.le ha₀.le) ht.1
              have htA : t ≤ A := le_trans ht.2 (max_le ha_ltA.le ha₀A.le)
              have he1 : Real.exp (-t * y - t ^ 2 / 2) ≤ Real.exp (A * |y|) :=
                Real.exp_le_exp.mpr (by
                  have : -t * y ≤ t * |y| := by
                    have := neg_le_abs y; nlinarith
                  nlinarith [sq_nonneg t, abs_nonneg y])
              have he2 : Real.exp (t * y - t ^ 2 / 2) ≤ Real.exp (A * |y|) :=
                Real.exp_le_exp.mpr (by
                  have : t * y ≤ t * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) ht0
                  nlinarith [sq_nonneg t, abs_nonneg y])
              have hb1 : |-y - t| ≤ A + |y| := by
                calc |-y - t| = |-(y + t)| := by ring_nf
                  _ = |y + t| := abs_neg _
                  _ ≤ |y| + |t| := abs_add_le _ _
                  _ = |y| + t := by rw [abs_of_nonneg ht0]
                  _ ≤ A + |y| := by linarith
              have hb2 : |y - t| ≤ A + |y| := by
                calc |y - t| ≤ |y| + |t| := abs_sub _ _
                  _ = |y| + t := by rw [abs_of_nonneg ht0]
                  _ ≤ A + |y| := by linarith
              calc |(1 / 2 : ℝ) * ((-y - t) * Real.exp (-t * y - t ^ 2 / 2) +
                      (y - t) * Real.exp (t * y - t ^ 2 / 2))|
                  = (1 / 2 : ℝ) * |(-y - t) * Real.exp (-t * y - t ^ 2 / 2) +
                      (y - t) * Real.exp (t * y - t ^ 2 / 2)| := by rw [abs_mul, abs_of_pos (by norm_num)]
                _ ≤ (1 / 2 : ℝ) * (|(-y - t) * Real.exp (-t * y - t ^ 2 / 2)| +
                      |(y - t) * Real.exp (t * y - t ^ 2 / 2)|) := by
                    gcongr; exact abs_add_le _ _
                _ = (1 / 2 : ℝ) * (|-y - t| * Real.exp (-t * y - t ^ 2 / 2) +
                      |y - t| * Real.exp (t * y - t ^ 2 / 2)) := by
                    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
                _ ≤ (1 / 2 : ℝ) * ((A + |y|) * Real.exp (A * |y|) + (A + |y|) * Real.exp (A * |y|)) := by
                    gcongr
                _ = (A + |y|) * Real.exp (A * |y|) := by ring
            by_cases heq : a = a₀
            · subst heq; simp
            · rcases lt_or_gt_of_ne heq with hlt | hgt
              · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope f hlt
                  (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
                  (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
                rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
                have hξ' : ξ ∈ Set.Icc (min a a₀) (max a a₀) := by
                  rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨hξ.1.le, hξ.2.le⟩
                have hbd := hbd_f' ξ hξ'
                have hrew : |f a - f a₀| = |deriv f ξ| * |a - a₀| := by
                  rw [abs_sub_comm, ← hmv, abs_mul, abs_sub_comm]
                rw [hrew]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
              · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope f hgt
                  (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
                  (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
                rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
                have hξ' : ξ ∈ Set.Icc (min a a₀) (max a a₀) := by
                  rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨hξ.1.le, hξ.2.le⟩
                have hbd := hbd_f' ξ hξ'
                have hrew : |f a - f a₀| = |deriv f ξ| * |a - a₀| := by
                  rw [← hmv, abs_mul]
                rw [hrew]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
          have hα_le1 : α₀ ≤ 1 := hmem.2
          have h1 := mul_le_mul_of_nonneg_left hmvt (mul_nonneg hmem.1 (stdGauss_nonneg y))
          have h2 : α₀ * stdGauss y * ((A + |y|) * Real.exp (A * |y|) * |a - a₀|) ≤
              1 * stdGauss y * ((A + |y|) * Real.exp (A * |y|) * |a - a₀|) := by
            gcongr; exact stdGauss_nonneg y
          linarith
        have hsq_ub : (Pa.outPdf y - P₀.outPdf y) ^ 2 ≤
            (a - a₀) ^ 2 * (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y ^ 2 := by
          have h1 : (Pa.outPdf y - P₀.outPdf y) ^ 2 = |Pa.outPdf y - P₀.outPdf y| ^ 2 := (sq_abs _).symm
          rw [h1]
          have h2 : |Pa.outPdf y - P₀.outPdf y| ^ 2 ≤
              (|a - a₀| * (A + |y|) * Real.exp (A * |y|) * stdGauss y) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hdiff_ub 2
          have h3 : (|a - a₀| * (A + |y|) * Real.exp (A * |y|) * stdGauss y) ^ 2 =
              (a - a₀) ^ 2 * (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]; push_cast; ring_nf
          linarith
        have hdiv_ub : (Pa.outPdf y - P₀.outPdf y) ^ 2 / P₀.outPdf y ≤
            K_const * (a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
          have hden_pos : 0 < (1 - α₀) * Real.exp (-(A ^ 2 / 2)) * stdGauss y := by
            have : 0 < 1 - α₀ := sub_pos.mpr hioo.2
            have := stdGauss_pos y
            positivity
          calc (Pa.outPdf y - P₀.outPdf y) ^ 2 / P₀.outPdf y
              ≤ ((a - a₀) ^ 2 * (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y ^ 2) /
                  ((1 - α₀) * Real.exp (-(A ^ 2 / 2)) * stdGauss y) :=
                div_le_div₀ (by positivity) hsq_ub hden_pos hP₀_lb
            _ = (Real.exp (A ^ 2 / 2) / (1 - α₀)) * (a - a₀) ^ 2 *
                  ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
                have hsg : stdGauss y ≠ 0 := (stdGauss_pos y).ne'
                have h1a : 1 - α₀ ≠ 0 := (sub_pos.mpr hioo.2).ne'
                rw [Real.exp_neg]; field_simp [hsg, h1a]
            _ ≤ K_const * (a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
                dsimp [K_const]
                have hnn : 0 ≤ (a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by
                  have := stdGauss_nonneg y; positivity
                have hle' : Real.exp (A ^ 2 / 2) / (1 - α₀) ≤ 2 * Real.exp (A ^ 2 / 2) / (1 - α₀) := by
                  have : 0 < 1 - α₀ := sub_pos.mpr hioo.2
                  rw [div_le_div_iff_of_pos_right this]; linarith [Real.exp_pos (A ^ 2 / 2)]
                calc (Real.exp (A ^ 2 / 2) / (1 - α₀)) * (a - a₀) ^ 2 *
                      ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y)
                    = (Real.exp (A ^ 2 / 2) / (1 - α₀)) *
                        ((a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y)) := by ring
                  _ ≤ (2 * Real.exp (A ^ 2 / 2) / (1 - α₀)) *
                        ((a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y)) :=
                      mul_le_mul_of_nonneg_right hle' hnn
                  _ = (2 * Real.exp (A ^ 2 / 2) / (1 - α₀)) * (a - a₀) ^ 2 *
                        ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) := by ring
        exact hkl_sq.trans hdiv_ub
      rw [integral_sub (Pa.integrable_outPdf_mul_log_div P₀) (integrable_sub_fun Pa.integrable_outPdf P₀.integrable_outPdf),
        hsub_zero, sub_zero] at hle
      exact hle
    have hmul : ∫ y : ℝ, K_const * (a - a₀) ^ 2 * ((A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) =
        (K_const * ∫ y : ℝ, (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) * (a - a₀) ^ 2 := by
      rw [integral_const_mul]; ring
    rw [hmul] at hkl_le_chi2
    have hC_ge : K_const * (∫ y : ℝ, (A + |y|) ^ 2 * Real.exp (2 * A * |y|) * stdGauss y) ≤ C := by
      dsimp [C]; linarith
    exact hkl_le_chi2.trans (mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _))
  obtain ⟨C, hC_pos, hkl_quad⟩ := hkl_quad
  -- Combine upper and lower bounds to prove `HasDerivAt`
  rw [hasDerivAt_iff_tendsto_slope]
  have hi_sl : Tendsto (slope P₀.infoDensity a₀) (𝓝[≠] a₀) (𝓝 (deriv P₀.infoDensity a₀)) := by
    have hd := P₀.hasDerivAt_infoDensity a₀
    rw [hd.deriv]
    exact hasDerivAt_iff_tendsto_slope.mp hd
  have hα_cont : Tendsto (fourLevelAlphaStar A) (𝓝[≠] a₀) (𝓝 α₀) :=
    ((continuousOn_fourLevelAlphaStar hA).continuousAt (Ioo_mem_nhds ha₀ ha₀A)).tendsto.mono_left nhdsWithin_le_nhds
  have hupper_lim : Tendsto (fun a => fourLevelAlphaStar A a * slope P₀.infoDensity a₀ a)
      (𝓝[≠] a₀) (𝓝 (α₀ * deriv P₀.infoDensity a₀)) := hα_cont.mul hi_sl
  have hlower_lim : Tendsto (fun a => α₀ * slope P₀.infoDensity a₀ a - C * |a - a₀|)
      (𝓝[≠] a₀) (𝓝 (α₀ * deriv P₀.infoDensity a₀)) := by
    have h1 := hi_sl.const_mul α₀
    have h2 : Tendsto (fun a : ℝ => C * |a - a₀|) (𝓝[≠] a₀) (𝓝 0) := by
      have hc : Continuous (fun a : ℝ => C * |a - a₀|) :=
        continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
      have := (hc.continuousAt (x := a₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := {a₀}ᶜ))
      simpa using this
    simpa using h1.sub h2
  have hupper_lim2 : Tendsto (fun a => α₀ * slope P₀.infoDensity a₀ a + C * |a - a₀|)
      (𝓝[≠] a₀) (𝓝 (α₀ * deriv P₀.infoDensity a₀)) := by
    have h1 := hi_sl.const_mul α₀
    have h2 : Tendsto (fun a : ℝ => C * |a - a₀|) (𝓝[≠] a₀) (𝓝 0) := by
      have hc : Continuous (fun a : ℝ => C * |a - a₀|) :=
        continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
      have := (hc.continuousAt (x := a₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := {a₀}ᶜ))
      simpa using this
    simpa using h1.add h2
  -- Squeeze on right (`a > a₀`) and left (`a < a₀`)
  have hright : Tendsto (slope (fourLevelProfile A) a₀) (𝓝[>] a₀) (𝓝 (α₀ * deriv P₀.infoDensity a₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlower_lim.mono_left (nhdsWithin_mono a₀ fun _ hx => ne_of_gt hx))
      (hupper_lim.mono_left (nhdsWithin_mono a₀ fun _ hx => ne_of_gt hx)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right a₀ (lt_min hδ (sub_pos.mpr ha₀A)))] with a ha
      have ha_ioo : a ∈ Set.Ioo (0 : ℝ) A := ⟨lt_trans ha₀ ha.1, by linarith [ha.2, min_le_right δ (A - a₀)]⟩
      have ha_δ : a ∈ Set.Ioo (a₀ - δ) (a₀ + δ) := ⟨by linarith [ha.1], by linarith [ha.2, min_le_left δ (A - a₀)]⟩
      have hpos : 0 < a - a₀ := sub_pos.mpr ha.1
      simp only [slope_def_field]
      have h1 := hlb a ha_ioo
      have h2 := hkl_quad a ha_δ
      rw [abs_of_pos hpos]
      have h3 : (α₀ * (P₀.infoDensity a - P₀.infoDensity a₀) - C * (a - a₀) ^ 2) / (a - a₀) ≤
          (fourLevelProfile A a - fourLevelProfile A a₀) / (a - a₀) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
      have h4 : (α₀ * (P₀.infoDensity a - P₀.infoDensity a₀) - C * (a - a₀) ^ 2) / (a - a₀) =
          α₀ * ((P₀.infoDensity a - P₀.infoDensity a₀) / (a - a₀)) - C * (a - a₀) := by
        field_simp [hpos.ne']
      linarith
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right a₀ (lt_min hδ (sub_pos.mpr ha₀A)))] with a ha
      have ha_ioo : a ∈ Set.Ioo (0 : ℝ) A := ⟨lt_trans ha₀ ha.1, by linarith [ha.2, min_le_right δ (A - a₀)]⟩
      have hpos : 0 < a - a₀ := sub_pos.mpr ha.1
      simp only [slope_def_field]
      have h1 := hub a ha_ioo
      have h2 : (fourLevelProfile A a - fourLevelProfile A a₀) / (a - a₀) ≤
          fourLevelAlphaStar A a * (P₀.infoDensity a - P₀.infoDensity a₀) / (a - a₀) :=
        div_le_div_of_nonneg_right h1 hpos.le
      linarith [mul_div_assoc (fourLevelAlphaStar A a) (P₀.infoDensity a - P₀.infoDensity a₀) (a - a₀)]
  have hleft : Tendsto (slope (fourLevelProfile A) a₀) (𝓝[<] a₀) (𝓝 (α₀ * deriv P₀.infoDensity a₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hupper_lim.mono_left (nhdsWithin_mono a₀ fun _ hx => ne_of_lt hx))
      (hupper_lim2.mono_left (nhdsWithin_mono a₀ fun _ hx => ne_of_lt hx)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self a₀ (lt_min hδ ha₀))] with a ha
      have ha_ioo : a ∈ Set.Ioo (0 : ℝ) A := ⟨by linarith [ha.1, min_le_right δ a₀], lt_trans ha.2 ha₀A⟩
      have hneg : a - a₀ < 0 := sub_neg.mpr ha.2
      simp only [slope_def_field]
      have h1 := hub a ha_ioo
      have h2 : fourLevelAlphaStar A a * (P₀.infoDensity a - P₀.infoDensity a₀) / (a - a₀) ≤
          (fourLevelProfile A a - fourLevelProfile A a₀) / (a - a₀) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right h1 (inv_nonpos.mpr hneg.le)
      linarith [mul_div_assoc (fourLevelAlphaStar A a) (P₀.infoDensity a - P₀.infoDensity a₀) (a - a₀)]
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self a₀ (lt_min hδ ha₀))] with a ha
      have ha_ioo : a ∈ Set.Ioo (0 : ℝ) A := ⟨by linarith [ha.1, min_le_right δ a₀], lt_trans ha.2 ha₀A⟩
      have ha_δ : a ∈ Set.Ioo (a₀ - δ) (a₀ + δ) := ⟨by linarith [ha.1, min_le_left δ a₀], by linarith [ha.2]⟩
      have hneg : a - a₀ < 0 := sub_neg.mpr ha.2
      simp only [slope_def_field]
      have h1 := hlb a ha_ioo
      have h2 := hkl_quad a ha_δ
      rw [abs_of_neg hneg]
      have h3 : (fourLevelProfile A a - fourLevelProfile A a₀) / (a - a₀) ≤
          (α₀ * (P₀.infoDensity a - P₀.infoDensity a₀) - C * (a - a₀) ^ 2) / (a - a₀) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr hneg.le)
      have h4 : (α₀ * (P₀.infoDensity a - P₀.infoDensity a₀) - C * (a - a₀) ^ 2) / (a - a₀) =
          α₀ * ((P₀.infoDensity a - P₀.infoDensity a₀) / (a - a₀)) + C * -(a - a₀) := by
        field_simp [hneg.ne]; ring
      linarith
  have hsplit : 𝓝[≠] a₀ = 𝓝[<] a₀ ⊔ 𝓝[>] a₀ := by
    rw [← nhdsWithin_union, Set.Iio_union_Ioi]
  rw [hsplit]
  exact hleft.sup hright

/-- Critical points of `J_A` on `U_A` are precisely the symmetric four-level stationary inputs. -/
theorem fourLevelProfile_critical_iff_stationary {A a : ℝ} (ha : 0 < a) (haA : a < A)
    (hG : 0 < (DiscreteLaw.binaryLaw A).shiftedKKT A a) :
    let α := fourLevelAlphaStar A a
    have hmem := (fourLevelAlphaStar_spec ha haA).1
    deriv (fourLevelProfile A) a = 0 ↔ (DiscreteLaw.fourLevelLaw A a α hmem.1 hmem.2).IsStationary A := by
  intro α hmem
  have hmax := (fourLevelAlphaStar_spec ha haA).2
  have hioo : α ∈ Set.Ioo (0 : ℝ) 1 := (fourLevel_maximizer_interior_iff ha haA hmem hmax).mpr hG
  have hd := (hasDerivAt_fourLevelProfile ha haA hG).deriv
  have hG0 := fourLevelAlphaStar_shiftedKKT_zero ha haA hG
  let P := DiscreteLaw.fourLevelLaw A a α hmem.1 hmem.2
  have heven := DiscreteLaw.infoDensity_even_of_symm (fourLevelLaw_symm A a α hmem.1 hmem.2)
  have hd_odd : deriv P.infoDensity (-a) = -deriv P.infoDensity a := by
    have hda_neg := P.hasDerivAt_infoDensity (-a)
    have hda_pos := P.hasDerivAt_infoDensity a
    have h1 : HasDerivAt (fun x => P.infoDensity (-x)) (deriv P.infoDensity (-a) * (-1)) a := by
      rw [hda_neg.deriv]
      exact hda_neg.comp a (hasDerivAt_neg a)
    have heq : (fun x => P.infoDensity (-x)) = P.infoDensity := funext heven
    rw [heq] at h1
    have h2 := h1.unique hda_pos
    rw [hda_pos.deriv]
    linarith
  constructor
  · intro hcrit
    rw [hd] at hcrit
    have hda : deriv P.infoDensity a = 0 := (mul_eq_zero.mp hcrit).resolve_left hioo.1.ne'
    refine ⟨⟨?_, ?_⟩, fourLevelLaw_symm A a α hmem.1 hmem.2, by change 2 ≤ 4; norm_num, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [DiscreteLaw.fourLevelLaw] <;> linarith
    · intro i
      fin_cases i <;> (dsimp [DiscreteLaw.fourLevelLaw]; linarith [hioo.1, hioo.2])
    · simp [DiscreteLaw.fourLevelLaw]
    · intro i
      fin_cases i
      · change P.shiftedKKT A (-A) = 0
        rw [DiscreteLaw.shiftedKKT_even_of_symm (fourLevelLaw_symm A a α hmem.1 hmem.2)]
        simp [DiscreteLaw.shiftedKKT]
      · change P.shiftedKKT A (-a) = 0
        rw [DiscreteLaw.shiftedKKT_even_of_symm (fourLevelLaw_symm A a α hmem.1 hmem.2)]
        exact hG0
      · exact hG0
      · simp [DiscreteLaw.fourLevelLaw, DiscreteLaw.shiftedKKT]
    · intro i hi
      have hd_shift : ∀ x, deriv (P.shiftedKKT A) x = deriv P.infoDensity x := fun x => by
        unfold DiscreteLaw.shiftedKKT; exact deriv_sub_const _
      fin_cases i
      · simp [DiscreteLaw.fourLevelLaw, abs_of_pos (lt_trans ha haA)] at hi
      · change deriv (P.shiftedKKT A) (-a) = 0; rw [hd_shift, hd_odd, hda, neg_zero]
      · change deriv (P.shiftedKKT A) a = 0; rw [hd_shift, hda]
      · simp [DiscreteLaw.fourLevelLaw, abs_of_pos (lt_trans ha haA)] at hi
  · intro hstat
    rw [hd]
    have hda := hstat.kkt_deriv ⟨2, by change 2 < 4; norm_num⟩ (by dsimp [DiscreteLaw.fourLevelLaw]; rw [abs_of_pos ha]; exact haA)
    have hd_shift : deriv (P.shiftedKKT A) a = deriv P.infoDensity a := by
      unfold DiscreteLaw.shiftedKKT; exact deriv_sub_const _
    change deriv (P.shiftedKKT A) a = 0 at hda
    rw [hd_shift] at hda
    rw [hda, mul_zero]

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
