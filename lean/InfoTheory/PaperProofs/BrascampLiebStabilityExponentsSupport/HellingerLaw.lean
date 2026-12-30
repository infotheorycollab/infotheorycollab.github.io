import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.L1Law

/-! # Pointwise Hellinger transfer (Theorem 4, part (c)) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- `(√t - 1)² ≤ t log t + 1 - t`. -/
theorem sqrt_sub_one_sq_le_klFun {t : ℝ} (ht : 0 ≤ t) : (√t - 1) ^ 2 ≤ klFun t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [klFun]
  · set s := √t with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr h
    have hts : t = s ^ 2 := (Real.sq_sqrt ht).symm
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr hs0)
    rw [log_inv] at h1
    have h2 : s ^ 2 * (1 - s⁻¹) ≤ s ^ 2 * log s :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    have h3 : s ^ 2 * (1 - s⁻¹) = s ^ 2 - s := by field_simp
    unfold klFun
    rw [hts, log_pow]
    push_cast
    nlinarith

/-- The two positive parts recombine to a squared difference of square roots. -/
theorem ratio_parts_le {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f * max 0 (1 - √(g / f)) ^ 2 + g * max 0 (1 - √(f / g)) ^ 2 ≤ (√f - √g) ^ 2 := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a * max 0 (1 - √(b / a)) ^ 2 = max 0 (√a - √b) ^ 2 := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha'
    · have : max 0 (√(0 : ℝ) - √b) = 0 := max_eq_left (by simp [Real.sqrt_nonneg])
      rw [this]; simp
    · have h1 : √a * max 0 (1 - √(b / a)) = max 0 (√a - √b) := by
        rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg a), mul_zero, mul_sub, mul_one,
          ← Real.sqrt_mul ha, mul_div_cancel₀ _ ha'.ne']
      rw [← h1, mul_pow, Real.sq_sqrt ha]
  rw [key hf hg, key hg hf]
  rcases le_total √f √g with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; apply le_of_eq; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; apply le_of_eq; ring

namespace Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D : Datum ι V H}

theorem toReal_integrand (f : ∀ j, H j → ℝ≥0∞) (x : V) :
    (D.integrand f x).toReal = ∏ j, (f j (D.B j x)).toReal ^ D.c j := by
  unfold integrand
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => (ENNReal.toReal_rpow _ _).symm

theorem IsGeom.compF_eq (hG : D.IsGeom) (μ : Measure V) :
    D.compF μ = D.integrand (D.margDens μ) := by
  ext x; rw [compF, hG.bl, inv_one, one_mul]

/-- `H(p, F)² ≤ δ(X)` for `F = ∏ f_j(P_j x)^{c_j}`. -/
theorem IsGeom.hell_compF_le (hG : D.IsGeom) {μ : Measure V} (h : IsAdm μ) :
    ∫⁻ x, ENNReal.ofReal ((√(dens μ x) - √(D.integrand (D.margDens μ) x).toReal) ^ 2) ≤
      ENNReal.ofReal (D.deficit μ) := by
  have := h.prob
  obtain ⟨hac, hint, hd⟩ := deficit_eq_integral h hG.BL_ne_top
  have hZ1 := compZ_le_one (D := D) h hG.BL_ne_top
  have hFm := D.measurable_compF μ
  rw [← hG.compF_eq]
  set F := D.compF μ with hF
  set ν := volume.withDensity F with hν
  have hνuniv : ν Set.univ = D.compZ μ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl
  have hfin : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact hZ1.trans_lt ENNReal.one_lt_top⟩
  have hFt : ∀ᵐ x, F x < ∞ := ae_lt_top hFm (ne_top_of_le_ne_top ENNReal.one_ne_top hZ1)
  set t : V → ℝ := fun x => (μ.rnDeriv ν x).toReal with ht
  have hmt : Measurable t := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp : ∀ᵐ x, dens μ x = t x * (F x).toReal := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := (volume : Measure V)) hac,
      Measure.rnDeriv_withDensity volume hFm] with x hx hx2
    unfold dens
    rw [← hx, Pi.mul_apply, ENNReal.toReal_mul, hx2]
  have h1 : ∫⁻ x, ENNReal.ofReal ((√(dens μ x) - √(F x).toReal) ^ 2) =
      ∫⁻ x, ENNReal.ofReal ((√(t x) - 1) ^ 2) ∂ν := by
    have hmg : Measurable fun x => ENNReal.ofReal ((√(t x) - 1) ^ 2) :=
      ((hmt.sqrt.sub_const 1).pow_const 2).ennreal_ofReal
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hFm hmg]
    refine lintegral_congr_ae ?_
    filter_upwards [hp, hFt] with x hx hx2
    rw [Pi.mul_apply, hx]
    conv_rhs => rw [← ENNReal.ofReal_toReal hx2.ne]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
    congr 1
    have h3 : √(F x).toReal ^ 2 = (F x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    calc (√(t x) * √(F x).toReal - √(F x).toReal) ^ 2
        = √(F x).toReal ^ 2 * (√(t x) - 1) ^ 2 := by ring
      _ = _ := by rw [h3]
  have hkl : klDiv μ ν ≠ ∞ := klDiv_ne_top hac hint
  calc _ = ∫⁻ x, ENNReal.ofReal ((√(t x) - 1) ^ 2) ∂ν := h1
    _ ≤ ∫⁻ x, ENNReal.ofReal (klFun (t x)) ∂ν := lintegral_mono fun x =>
        ENNReal.ofReal_le_ofReal (sqrt_sub_one_sq_le_klFun ENNReal.toReal_nonneg)
    _ = klDiv μ ν := by rw [klDiv_eq_lintegral_klFun, if_pos hac]
    _ = ENNReal.ofReal (klDiv μ ν).toReal := (ENNReal.ofReal_toReal hkl).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [toReal_klDiv hac hint, ← hd]
        have h4 : ν.real Set.univ ≤ 1 := by
          rw [measureReal_def, hνuniv]
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hZ1
        have h5 : μ.real Set.univ = 1 := probReal_univ
        linarith

/-- `1 - Z ≤ δ(X)`. -/
theorem IsGeom.one_sub_form_le (hG : D.IsGeom) {μ : Measure V} (h : IsAdm μ) :
    1 - D.form (D.margDens μ) ≤ ENNReal.ofReal (D.deficit μ) := by
  obtain ⟨h0, h1, _, h2, _, _⟩ := deficit_identity h hG.BL_ne_top
  have hZ : D.compZ μ = D.form (D.margDens μ) := by rw [compZ, hG.compF_eq]; rfl
  rw [← hZ]
  have hZt : D.compZ μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hr : 0 < (D.compZ μ).toReal := ENNReal.toReal_pos h0.ne' hZt
  have h3 := log_le_sub_one_of_pos hr
  have h4 : 0 ≤ (klDiv μ ((D.compZ μ)⁻¹ • volume.withDensity (D.compF μ))).toReal :=
    ENNReal.toReal_nonneg
  rw [one_div, log_inv] at h2
  rw [← ENNReal.ofReal_toReal hZt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 4(c), the core estimate** for one normalized extremizing tuple `g`:
`H(p, q) ≤ √δ + (∑ c_j⁻¹ ∑ c_j H(f_j, g_j)²)^{1/2}` with `q = ∏ g_j(P_j x)^{c_j}`. -/
theorem IsGeom.hellDist_productLaw_le [∀ j, Nontrivial (H j)] (hG : D.IsGeom) {μ : Measure V}
    (h : IsAdm μ) {g : ∀ j, H j → ℝ≥0∞} (hg : g ∈ D.extTuples) :
    hellDist μ (D.productLaw g) ≤ ENNReal.ofReal (D.deficit μ) ^ (1 / 2 : ℝ) +
      (ENNReal.ofReal (∑ j, (D.c j)⁻¹) *
        ∑ j, ENNReal.ofReal (D.c j) * hellSq (D.margDens μ j) (g j)) ^ (1 / 2 : ℝ) := by
  have := h.prob
  have hQ := productLaw_prob hg
  let f := D.margDens μ
  have hfm : ∀ j, Measurable (f j) := D.measurable_margDens μ
  let p : V → ℝ := dens μ
  let F : V → ℝ := fun x => (D.integrand f x).toReal
  let q : V → ℝ := fun x => (D.integrand g x).toReal
  have mp : Measurable p := measurable_dens μ
  have mF : Measurable F := (D.measurable_integrand hfm).ennreal_toReal
  have mq : Measurable q := (D.measurable_integrand hg.1).ennreal_toReal
  have hp0 : ∀ x, 0 ≤ p x := dens_nonneg μ
  have hq0 : ∀ x, 0 ≤ q x := fun x => ENNReal.toReal_nonneg
  let fr : ∀ j, H j → ℝ := fun j y => (f j y).toReal
  let gr : ∀ j, H j → ℝ := fun j y => (g j y).toReal
  have mfr : ∀ j, Measurable (fr j) := fun j => (hfm j).ennreal_toReal
  have mgr : ∀ j, Measurable (gr j) := fun j => (hg.1 j).ennreal_toReal
  let M : ∀ j, H j → ℝ := fun j y => max 0 (1 - √(gr j y / fr j y))
  let N : ∀ j, H j → ℝ := fun j y => max 0 (1 - √(fr j y / gr j y))
  have mM : ∀ j, Measurable (M j) := fun j =>
    measurable_const.max (measurable_const.sub ((mgr j).div (mfr j)).sqrt)
  have mN : ∀ j, Measurable (N j) := fun j =>
    measurable_const.max (measurable_const.sub ((mfr j).div (mgr j)).sqrt)
  let R : V → ℝ := fun x =>
    (if q x < p x then √(p x) * ∑ j, M j (D.B j x) else 0) +
      (if p x < q x then √(q x) * ∑ j, N j (D.B j x) else 0)
  have mR : Measurable R := by
    refine Measurable.add (Measurable.ite (measurableSet_lt mq mp) ?_ measurable_const)
      (Measurable.ite (measurableSet_lt mp mq) ?_ measurable_const)
    · exact mp.sqrt.mul (Finset.measurable_sum _ fun j _ => (mM j).comp (D.B j).measurable)
    · exact mq.sqrt.mul (Finset.measurable_sum _ fun j _ => (mN j).comp (D.B j).measurable)
  -- densities
  have hdq : ∀ᵐ x, dens (D.productLaw g) x = q x := by
    filter_upwards [Measure.rnDeriv_withDensity volume (D.measurable_integrand hg.1)] with x hx
    unfold dens productLaw
    rw [hx]
  have hpos : ∀ᵐ x, 0 < p x → ∀ j, 0 < fr j (D.B j x) := by
    have h1 := margDens_pos (D := D) h
    rw [← Measure.withDensity_rnDeriv_eq μ volume h.ac,
      ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at h1
    filter_upwards [h1] with x hx hpx j
    have h2 : μ.rnDeriv volume x ≠ 0 := by
      intro h0
      have : p x = 0 := by simp only [p, dens, h0, ENNReal.toReal_zero]
      linarith
    have h3 := hx h2 j
    rw [Measure.withDensity_rnDeriv_eq μ volume h.ac] at h3
    exact ENNReal.toReal_pos h3.1 h3.2
  -- pointwise bound
  have hpt : ∀ᵐ x, |√(p x) - √(dens (D.productLaw g) x)| ≤ |√(p x) - √(F x)| + R x := by
    filter_upwards [hdq, hpos] with x hx hx2
    rw [hx]
    have h1 := pointwise_sqrt_sub_bound D.c D.cpos
      (fun j => weight_le_one hG.coisom hG.resolve j) (hp0 x) (hq0 x)
      (fun j => fr j (D.B j x)) (fun j => gr j (D.B j x)) (fun j => ENNReal.toReal_nonneg)
      (fun j => ENNReal.toReal_nonneg) (F x) (toReal_integrand f x) (toReal_integrand g x)
      (fun hh => hx2 hh)
    rw [add_assoc] at h1
    exact h1
  -- residual bound
  have hR0 : ∀ x, 0 ≤ R x := fun x => by
    refine add_nonneg ?_ ?_ <;> split_ifs <;> first
      | exact le_rfl
      | exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => le_max_left _ _)
  set C := ∑ j, (D.c j)⁻¹ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => (inv_pos.mpr (D.cpos j)).le
  have hRsq : ∀ x, R x ^ 2 ≤
      C * ∑ j, D.c j * (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) := by
    intro x
    have cs : ∀ (w : ℝ) (a : ι → ℝ), 0 ≤ w → (√w * ∑ j, a j) ^ 2 ≤
        C * ∑ j, D.c j * (w * a j ^ 2) := fun w a hw => by
      have h1 := weighted_cauchy_schwarz Finset.univ D.c a fun j _ => D.cpos j
      rw [mul_pow, Real.sq_sqrt hw]
      calc w * (∑ j, a j) ^ 2 ≤ w * (C * ∑ j, D.c j * a j ^ 2) := by gcongr
        _ = C * (w * ∑ j, D.c j * a j ^ 2) := by ring
        _ = _ := by
            rw [Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun j _ => by ring
    have h1 := cs (p x) (fun j => M j (D.B j x)) (hp0 x)
    have h2 := cs (q x) (fun j => N j (D.B j x)) (hq0 x)
    have e : C * ∑ j, D.c j * (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) =
        C * ∑ j, D.c j * (p x * M j (D.B j x) ^ 2) + C * ∑ j, D.c j * (q x * N j (D.B j x) ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := (sq_nonneg _).trans h1
    have h4 := (sq_nonneg _).trans h2
    rw [e]
    simp only [R]
    split_ifs with a b b
    · linarith
    · rw [add_zero]; linarith
    · rw [zero_add]; linarith
    · rw [add_zero, zero_pow two_ne_zero]; linarith
  have hint : ∀ j, ∫⁻ x, ENNReal.ofReal (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) ≤
      hellSq (f j) (g j) := by
    intro j
    have mM2 : Measurable fun y => ENNReal.ofReal (M j y ^ 2) := ((mM j).pow_const 2).ennreal_ofReal
    have mN2 : Measurable fun y => ENNReal.ofReal (N j y ^ 2) := ((mN j).pow_const 2).ennreal_ofReal
    have mM3 : Measurable fun x => ENNReal.ofReal (M j (D.B j x) ^ 2) :=
      mM2.comp (D.B j).measurable
    have mN3 : Measurable fun x => ENNReal.ofReal (N j (D.B j x) ^ 2) :=
      mN2.comp (D.B j).measurable
    have mpM : Measurable fun x => ENNReal.ofReal (p x * M j (D.B j x) ^ 2) :=
      (mp.mul (((mM j).comp (D.B j).measurable).pow_const 2)).ennreal_ofReal
    have mfM : Measurable fun y => f j y * ENNReal.ofReal (M j y ^ 2) := (hfm j).mul mM2
    have i1 : ∫⁻ x, ENNReal.ofReal (p x * M j (D.B j x) ^ 2) =
        ∫⁻ y, f j y * ENNReal.ofReal (M j y ^ 2) := by
      have a1 : ∫⁻ x, ENNReal.ofReal (p x * M j (D.B j x) ^ 2) =
          ∫⁻ x, μ.rnDeriv volume x * ENNReal.ofReal (M j (D.B j x) ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
        rw [ENNReal.ofReal_mul (hp0 x)]
        congr 1
        exact ENNReal.ofReal_toReal hx.ne
      rw [a1, lintegral_rnDeriv_mul h.ac mM3.aemeasurable]
      have a2 : ∫⁻ x, ENNReal.ofReal (M j (D.B j x) ^ 2) ∂μ =
          ∫⁻ y, ENNReal.ofReal (M j y ^ 2) ∂(μ.map (D.B j)) :=
        (lintegral_map mM2 (D.B j).measurable).symm
      have := (isAdm_marg (D := D) h j).prob
      rw [a2, ← lintegral_rnDeriv_mul (isAdm_marg (D := D) h j).ac mM2.aemeasurable]
      rfl
    have i2 : ∫⁻ x, ENNReal.ofReal (q x * N j (D.B j x) ^ 2) =
        ∫⁻ y, g j y * ENNReal.ofReal (N j y ^ 2) := by
      have hfinq : ∀ᵐ x, D.integrand g x < ∞ := by
        refine ae_lt_top (D.measurable_integrand hg.1) ?_
        have := hg.2.2
        unfold form at this
        rw [this]; exact ENNReal.one_ne_top
      have a1 : ∫⁻ x, ENNReal.ofReal (q x * N j (D.B j x) ^ 2) =
          ∫⁻ x, (D.integrand g * fun x => ENNReal.ofReal (N j (D.B j x) ^ 2)) x := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfinq] with x hx
        rw [ENNReal.ofReal_mul (hq0 x), Pi.mul_apply]
        congr 1
        exact ENNReal.ofReal_toReal hx.ne
      rw [a1, ← lintegral_withDensity_eq_lintegral_mul _ (D.measurable_integrand hg.1)
        mN3]
      have a2 : ∫⁻ x, ENNReal.ofReal (N j (D.B j x) ^ 2) ∂(D.productLaw g) =
          ∫⁻ y, ENNReal.ofReal (N j y ^ 2) ∂((D.productLaw g).map (D.B j)) :=
        (lintegral_map mN2 (D.B j).measurable).symm
      change ∫⁻ x, ENNReal.ofReal (N j (D.B j x) ^ 2) ∂(D.productLaw g) = _
      rw [a2, hG.map_productLaw hg, lintegral_withDensity_eq_lintegral_mul _ (hg.1 j) mN2]
      rfl
    have hsum : ∫⁻ x, ENNReal.ofReal (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) =
        (∫⁻ x, ENNReal.ofReal (p x * M j (D.B j x) ^ 2)) +
          ∫⁻ x, ENNReal.ofReal (q x * N j (D.B j x) ^ 2) := by
      rw [← lintegral_add_left mpM]
      refine lintegral_congr fun x => ?_
      exact ENNReal.ofReal_add (mul_nonneg (hp0 x) (sq_nonneg _)) (mul_nonneg (hq0 x) (sq_nonneg _))
    rw [hsum, i1, i2, ← lintegral_add_left mfM]
    have hf1 : ∀ᵐ y, f j y < ∞ := ae_lt_top (hfm j)
      (by rw [lintegral_margDens h j]; exact ENNReal.one_ne_top)
    have hg1 : ∀ᵐ y, g j y < ∞ := ae_lt_top (hg.1 j) (by rw [hg.2.1 j]; exact ENNReal.one_ne_top)
    refine lintegral_mono_ae ?_
    filter_upwards [hf1, hg1] with y a b
    calc f j y * ENNReal.ofReal (M j y ^ 2) + g j y * ENNReal.ofReal (N j y ^ 2)
        = ENNReal.ofReal (fr j y * M j y ^ 2 + gr j y * N j y ^ 2) := by
          rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
            (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal a.ne, ENNReal.ofReal_toReal b.ne]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (ratio_parts_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have esq : ∀ y : ℝ, ‖y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y => by
    rw [enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), rpow_two,
      sq_abs]
  have hRint : ∫⁻ x, ENNReal.ofReal (R x ^ 2) ≤
      ENNReal.ofReal C * ∑ j, ENNReal.ofReal (D.c j) * hellSq (f j) (g j) := by
    have mt : ∀ j, Measurable fun x =>
        ENNReal.ofReal (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) := fun j =>
      ((mp.mul (((mM j).comp (D.B j).measurable).pow_const 2)).add
        (mq.mul (((mN j).comp (D.B j).measurable).pow_const 2))).ennreal_ofReal
    have hnn : ∀ j x, 0 ≤ p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2 := fun j x =>
      add_nonneg (mul_nonneg (hp0 x) (sq_nonneg _)) (mul_nonneg (hq0 x) (sq_nonneg _))
    calc _ ≤ ∫⁻ x, ENNReal.ofReal C * ∑ j, ENNReal.ofReal (D.c j) *
          ENNReal.ofReal (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) := by
          refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hRsq x)).trans_eq ?_
          rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (D.cpos j).le (hnn j x)]
          congr 1
          exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (D.cpos j).le
      _ = ENNReal.ofReal C * ∑ j, ENNReal.ofReal (D.c j) *
          ∫⁻ x, ENNReal.ofReal (p x * M j (D.B j x) ^ 2 + q x * N j (D.B j x) ^ 2) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (mt j).const_mul _),
            lintegral_finsetSum _ fun j _ => (mt j).const_mul _]
          congr 1
          exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (mt j)
      _ ≤ _ := by gcongr with j _; exact hint j
  -- assembly
  have m1 : Measurable fun x => |√(p x) - √(F x)| :=
    continuous_abs.measurable.comp (mp.sqrt.sub mF.sqrt)
  calc hellDist μ (D.productLaw g)
      ≤ eLpNorm ((fun x => |√(p x) - √(F x)|) + R) 2 volume := by
        refine eLpNorm_mono_ae (measurable_sqrt_dens_sub _ _).aestronglyMeasurable ?_
        filter_upwards [hpt] with x hx
        rw [Pi.add_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (hR0 x))]
        exact hx
    _ ≤ eLpNorm (fun x => |√(p x) - √(F x)|) 2 volume + eLpNorm R 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [eLpNorm_two_eq m1.aestronglyMeasurable]
          gcongr
          refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hG.hell_compF_le h)
          rw [esq, sq_abs]
        · rw [eLpNorm_two_eq mR.aestronglyMeasurable]
          gcongr
          simp_rw [esq]
          exact hRint

/-- Hellinger distance to `E` is at most the distance to any law built from an extremizing
tuple, by truncation. -/
theorem IsGeom.hellE_le_productLaw (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (μ : Measure V) {g : ∀ j, H j → ℝ≥0∞} (hg : g ∈ D.extTuples) :
    D.hellE μ ≤ hellDist μ (D.productLaw g) := by
  obtain ⟨Q, hQ, _, hlim⟩ := hG.blockForm_limit hV ((hV D hG).1 g hg)
  have h1 : Tendsto (fun k => hellDist μ (D.productLaw g) + hellDist (D.productLaw g) (Q k)) atTop
      (𝓝 (hellDist μ (D.productLaw g) + 0)) := hlim.const_add _
  rw [add_zero] at h1
  exact ge_of_tendsto h1 (Eventually.of_forall fun k =>
    (iInf₂_le _ (hQ k)).trans (hellDist_triangle _ _ _))

/-- **Theorem 4(c), Hellinger bound.** -/
theorem IsGeom.hellE_le [∀ j, Nontrivial (H j)] (hV : ValdimarssonCharacterization ι V H)
    (hG : D.IsGeom) {a : ℝ} (ha : 0 < a) (hS : D.HellingerStable a) {μ : Measure V}
    (h : IsAdm μ) :
    D.hellE μ ≤ ENNReal.ofReal ((1 + √(a⁻¹ * ∑ j, (D.c j)⁻¹)) * √(D.deficit μ)) := by
  set δ := D.deficit μ with hδdef
  set C := ∑ j, (D.c j)⁻¹ with hC
  have hδ : 0 ≤ δ := deficit_nonneg h hG.BL_ne_top
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => (inv_pos.mpr (D.cpos j)).le
  have hZ0 : D.form (D.margDens μ) ≠ 0 := by
    have := compZ_ne_zero (D := D) h hG.BL_ne_top
    rw [compZ, hG.compF_eq] at this
    exact this
  have key : ∀ η : ℝ, 0 < η → D.hellE μ ≤ ENNReal.ofReal (√δ + √(C * (a⁻¹ * (δ + η)))) := by
    intro η hη
    have h1 := hS (D.margDens μ) (D.measurable_margDens μ) (lintegral_margDens h) hZ0
    have h2 : (⨅ g ∈ D.extTuples, ENNReal.ofReal a *
        ∑ j, ENNReal.ofReal (D.c j) * hellSq (D.margDens μ j) (g j)) < ENNReal.ofReal (δ + η) :=
      (h1.trans (hG.one_sub_form_le h)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    obtain ⟨g, hg, h3⟩ := (by simpa only [iInf_lt_iff] using h2 :
      ∃ g, ∃ _ : g ∈ D.extTuples, ENNReal.ofReal a *
        ∑ j, ENNReal.ofReal (D.c j) * hellSq (D.margDens μ j) (g j) < ENNReal.ofReal (δ + η))
    set S := ∑ j, ENNReal.ofReal (D.c j) * hellSq (D.margDens μ j) (g j)
    have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    have h4 : S ≤ ENNReal.ofReal (a⁻¹ * (δ + η)) := by
      rw [ENNReal.ofReal_mul (inv_pos.mpr ha).le, ENNReal.ofReal_inv_of_pos ha]
      calc S = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * S) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := by gcongr
    have hpos : 0 ≤ a⁻¹ * (δ + η) := by positivity
    calc D.hellE μ ≤ hellDist μ (D.productLaw g) := hG.hellE_le_productLaw hV μ hg
      _ ≤ ENNReal.ofReal δ ^ (1 / 2 : ℝ) + (ENNReal.ofReal C * S) ^ (1 / 2 : ℝ) :=
          hG.hellDist_productLaw_le h hg
      _ ≤ ENNReal.ofReal δ ^ (1 / 2 : ℝ) +
          (ENNReal.ofReal C * ENNReal.ofReal (a⁻¹ * (δ + η))) ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC0, ENNReal.ofReal_rpow_of_nonneg hδ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0 hpos) (by norm_num),
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (√δ + √(C * (a⁻¹ * (δ + η)))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (ENNReal.ofReal (√δ + √(C * (a⁻¹ * (δ + 0)))))) := by
    have hc : ContinuousAt (fun η : ℝ => √δ + √(C * (a⁻¹ * (δ + η)))) 0 := by fun_prop
    exact ENNReal.tendsto_ofReal (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h5 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)
  refine h5.trans_eq ?_
  congr 1
  rw [add_zero, show C * (a⁻¹ * δ) = (a⁻¹ * C) * δ by ring, Real.sqrt_mul (by positivity)]
  ring

/-- **Theorem 4(c), `L¹` bound.** -/
theorem IsGeom.l1E_le_of_hellinger [∀ j, Nontrivial (H j)]
    (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom) {a : ℝ} (ha : 0 < a)
    (hS : D.HellingerStable a) {μ : Measure V} (h : IsAdm μ) :
    D.l1E μ ≤ ENNReal.ofReal (2 * (1 + √(a⁻¹ * ∑ j, (D.c j)⁻¹)) * √(D.deficit μ)) := by
  have := h.prob
  have h1 : D.l1E μ ≤ 2 * D.hellE μ := by
    unfold hellE
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun ν => ?_
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun hν => ?_
    have := hν.1.prob
    exact (iInf₂_le ν hν).trans (l1Dist_le_two_hellDist h.ac hν.1.ac)
  refine h1.trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr
  exact hG.hellE_le hV ha hS h

/-- **Theorem 4(c), exponent.** -/
theorem IsGeom.stabExp_l1_of_hellinger [∀ j, Nontrivial (H j)]
    (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom) (hnt : D.dep ≠ ⊥ ∨ 2 ≤ D.r) {a : ℝ}
    (ha : 0 < a) (hS : D.HellingerStable a) : D.stabExp D.l1E = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm (hG.stabExp_l1_le (fun _ => hV) hnt) ?_
  refine le_stabExp ⟨by norm_num, 2 * (1 + √(a⁻¹ * ∑ j, (D.c j)⁻¹)), by positivity,
    fun μ hμ _ => ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact hG.l1E_le_of_hellinger hV ha hS hμ

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
