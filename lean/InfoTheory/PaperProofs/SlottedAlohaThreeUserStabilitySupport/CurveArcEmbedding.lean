import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBranchCount

/-! The upper and reflected kernel arcs form an explicit simple closed
parametrized curve. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Set

variable {P : Params3}

theorem xPlusCurve_continuousOn (hB1 : P.Branch1) (law : ArrivalLaw)
    {l r : ℝ} (hl : 0 < l) (hr : r ≤ 1) : ContinuousOn (P.xPlusCurve law) (Icc l r) := by
  let J := Icc l r
  have hA : ContinuousOn (P.coeffA law) J := by
    cases law
    · change ContinuousOn (fun y : ℝ => P.lam2 * (1 - P.s2 + P.s3 * (y⁻¹ - 1))) J
      have hi : ContinuousOn (fun y : ℝ => y⁻¹) J :=
        continuousOn_id.inv₀ fun _ hy => (hl.trans_le hy.1).ne'
      exact continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hi.sub continuousOn_const)))
    · change ContinuousOn (fun y : ℝ => P.lam2 * (1 + P.lam3 * (1 - y))) J
      fun_prop
  have hB : ContinuousOn (P.coeffB law) J :=
    (coeffB_continuousOn_pos (P.lam3_lt_one hB1) law).mono (fun _ hy => hl.trans_le hy.1)
  have hC : ContinuousOn (P.coeffC law) J := by cases law <;> exact continuousOn_const
  have hD : ContinuousOn (P.discX law) J :=
    (hB.pow 2).sub ((continuousOn_const.mul hA).mul hC)
  have hden : ContinuousOn (fun y => 2 * P.coeffA law y) J := continuousOn_const.mul hA
  have hden_ne y (hy : y ∈ J) : 2 * P.coeffA law y ≠ 0 :=
    mul_ne_zero (by norm_num) (P.coeffA_pos_of_mem_Ioc law (hl.trans_le hy.1) (hy.2.trans hr)).ne'
  have hX := hB.neg.div hden hden_ne
  have hY := (Real.continuous_sqrt.comp_continuousOn hD.neg).div hden hden_ne
  refine ((Complex.continuous_ofReal.comp_continuousOn hX).add
    ((Complex.continuous_ofReal.comp_continuousOn hY).mul
      (continuousOn_const (c := Complex.I)))).congr ?_
  intro y _
  change P.xPlusCurve law y =
    ((-P.coeffB law y / (2 * P.coeffA law y) : ℝ) : ℂ) +
      ((Real.sqrt (-P.discX law y) / (2 * P.coeffA law y) : ℝ) : ℂ) * Complex.I
  apply Complex.ext <;>
    simp only [xPlusCurve, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]

private lemma xPlusCurve_im_zero (law : ArrivalLaw) {y : ℝ} (hy : P.discX law y = 0) :
    (P.xPlusCurve law y).im = 0 := by simp [xPlusCurve, hy]

private lemma xPlusCurve_im_pos (law : ArrivalLaw) {y : ℝ} (hy : y ∈ Ioc 0 1)
    (hneg : P.discX law y < 0) : 0 < (P.xPlusCurve law y).im := by
  change 0 < Real.sqrt (-P.discX law y) / (2 * P.coeffA law y)
  exact div_pos (Real.sqrt_pos_of_pos (neg_pos.mpr hneg))
    (mul_pos (by norm_num) (P.coeffA_pos_of_mem_Ioc law hy.1 hy.2))

private lemma xPlusCurve_conj_eq (law : ArrivalLaw) {y : ℝ} (hy : P.discX law y = 0) :
    starRingEnd ℂ (P.xPlusCurve law y) = P.xPlusCurve law y := by
  apply Complex.ext <;> simp [xPlusCurve_im_zero law hy]

/-- A continuous parametrization of both arcs, injective until the two
parameter endpoints are identified. Its intersection with the real axis
consists exactly of the two branch endpoint images. -/
theorem lemma1_jordan_curve_parametrization_of_interval (hB1 : P.Branch1) (law : ArrivalLaw)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hneg : ∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 2) ∧ f 0 = f 2 ∧ InjOn f (Ico 0 2) ∧
      f '' Icc 0 2 = P.xPlusCurve law '' Icc l r ∪
        (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
      (∀ z ∈ f '' Icc 0 2, z.im = 0 ↔ z = P.xPlusCurve law l ∨ z = P.xPlusCurve law r) := by
  let X := P.xPlusCurve law
  let g : ℝ → ℝ := fun t => l + (r - l) * t
  let f : ℝ → ℂ := fun t => if t ≤ 1 then X (g t) else starRingEnd ℂ (X (g (2 - t)))
  have hg1 : g 1 = r := by dsimp [g]; ring
  have hr1 := hr.le.trans (yMax_le_one law)
  have hdelta : 0 < r - l := sub_pos.mpr hlr
  have hmap : MapsTo g (Icc 0 1) (Icc l r) := by
    intro t ht
    have hmono := mul_le_mul_of_nonneg_left ht.2 hdelta.le
    exact ⟨by dsimp [g]; linarith [mul_nonneg hdelta.le ht.1], by dsimp [g]; linarith⟩
  have hmap' : MapsTo (fun t => g (2 - t)) (Icc 1 2) (Icc l r) := by
    intro t ht
    exact hmap (show 2 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hcont := xPlusCurve_continuousOn hB1 law hl hr1
  have hf_left : ContinuousOn f (Icc 0 1) := by
    refine (hcont.comp (show ContinuousOn g (Icc 0 1) by dsimp [g]; fun_prop) hmap).congr ?_
    intro t ht
    exact if_pos ht.2
  have hf_right : ContinuousOn f (Icc 1 2) := by
    refine (Complex.continuous_conj.comp_continuousOn (hcont.comp
      (show ContinuousOn (fun t => g (2 - t)) (Icc 1 2) by dsimp [g]; fun_prop) hmap')).congr ?_
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simpa [f, X, hg1, show (2 : ℝ) - 1 = 1 by norm_num] using (xPlusCurve_conj_eq law hDr).symm
    · exact if_neg h.not_ge
  have hclosed : f 0 = f 2 := by
    dsimp [f, g, X]
    simpa only [if_pos zero_le_one, if_neg (by norm_num : ¬ (2 : ℝ) ≤ 1),
      mul_zero, add_zero, sub_self] using (xPlusCurve_conj_eq law hDl).symm
  have hDle (y : ℝ) (hy : y ∈ Icc l r) : P.discX law y ≤ 0 := by
    have hy0 := hl.trans_le hy.1
    rcases eq_or_lt_of_le hy.1 with h | h
    · rwa [← h, hDl]
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · rwa [h', hDr]
    exact ((hneg y ⟨hy0, h'.trans hr⟩).mpr ⟨h, h'⟩).le
  have hnorm (y : ℝ) (hy : y ∈ Icc l r) :
      Complex.normSq (X y) = P.coeffC law y / P.coeffA law y :=
    xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law (hl.trans_le hy.1) (hy.2.trans hr1)) (hDle y hy)
  have hstrict : StrictMonoOn (fun y => Complex.normSq (X y)) (Icc l r) := by
    intro y hy z hz h
    change Complex.normSq (X y) < Complex.normSq (X z)
    rw [hnorm y hy, hnorm z hz]
    exact lemma1_normSq_strictMono hB1 law
      ⟨hl.trans_le hy.1, hy.2.trans hr1⟩ ⟨hl.trans_le hz.1, hz.2.trans hr1⟩ h
  have hXinj : InjOn X (Icc l r) := fun _ hy _ hz h => hstrict.injOn hy hz (congrArg Complex.normSq h)
  have hgeIm (y : ℝ) (hy : y ∈ Icc l r) : 0 ≤ (X y).im := by
    exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
      (P.coeffA_pos_of_mem_Ioc law (hl.trans_le hy.1) (hy.2.trans hr1)).le)
  have him_pos (y : ℝ) (hy : y ∈ Ioo l r) : 0 < (X y).im :=
    xPlusCurve_im_pos law ⟨hl.trans hy.1, hy.2.le.trans hr1⟩
      ((hneg y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy)
  have hgtIm (t : ℝ) (ht1 : 1 < t) (ht2 : t < 2) : (f t).im < 0 := by
    have hy : g (2 - t) ∈ Ioo l r := by
      have h0 : 0 < 2 - t := by linarith
      have h1 : 2 - t < 1 := by linarith
      have hh := mul_lt_mul_of_pos_left h1 hdelta
      dsimp only [g]
      exact ⟨by linarith [mul_pos hdelta h0], by linarith⟩
    dsimp only [f]
    rw [if_neg ht1.not_ge, Complex.conj_im]
    exact neg_lt_zero.mpr (him_pos _ hy)
  have hf_inj : InjOn f (Ico 0 2) := by
    intro t ht u hu he
    change 0 ≤ t ∧ t < 2 at ht
    change 0 ≤ u ∧ u < 2 at hu
    by_cases ht1 : t ≤ 1 <;> by_cases hu1 : u ≤ 1
    · have he' : g t = g u := hXinj (hmap ⟨ht.1, ht1⟩) (hmap ⟨hu.1, hu1⟩)
        (by simpa [f, ht1, hu1] using he)
      dsimp only [g] at he'
      apply mul_left_cancel₀ hdelta.ne'
      linarith
    · have htge : 0 ≤ (f t).im := by simpa [f, ht1] using hgeIm _ (hmap ⟨ht.1, ht1⟩)
      exact False.elim ((hgtIm u (lt_of_not_ge hu1) hu.2).not_ge (he ▸ htge))
    · have huge : 0 ≤ (f u).im := by simpa [f, hu1] using hgeIm _ (hmap ⟨hu.1, hu1⟩)
      exact False.elim ((hgtIm t (lt_of_not_ge ht1) ht.2).not_ge (he.symm ▸ huge))
    · have hconj : X (g (2 - t)) = X (g (2 - u)) := by
        have hh := congrArg (starRingEnd ℂ) he
        simpa [f, ht1, hu1, Complex.conj_conj] using hh
      have he' := hXinj (hmap' ⟨(lt_of_not_ge ht1).le, ht.2.le⟩)
        (hmap' ⟨(lt_of_not_ge hu1).le, hu.2.le⟩) hconj
      dsimp only [g] at he'
      have hre : 2 - t = 2 - u := by
        apply mul_left_cancel₀ hdelta.ne'
        linarith
      linarith
  have hsurj (y : ℝ) (hy : y ∈ Icc l r) : ∃ a ∈ Icc (0 : ℝ) 1, g a = y := by
    refine ⟨(y-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr hy.1) hdelta.le,
      (div_le_one₀ hdelta).mpr (by linarith [hy.2])⟩, ?_⟩
    dsimp only [g]
    field_simp [hdelta.ne']
    ring
  have himage : f '' Icc 0 2 = X '' Icc l r ∪ (starRingEnd ℂ) '' (X '' Icc l r) := by
    apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      by_cases h : t ≤ 1
      · exact Or.inl ⟨g t, hmap ⟨ht.1, h⟩, by simp [f, h]⟩
      · exact Or.inr ⟨X (g (2 - t)), ⟨g (2 - t), hmap' ⟨(lt_of_not_ge h).le, ht.2⟩, rfl⟩,
          by simp [f, h]⟩
    · intro z hz
      rcases hz with ⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · obtain ⟨a, ha, he⟩ := hsurj y hy
        exact ⟨a, ⟨ha.1, ha.2.trans (by norm_num)⟩, by simp [f, ha.2, he]⟩
      · obtain ⟨a, ha, he⟩ := hsurj y hy
        refine ⟨2 - a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
        have hre : 2 - (2 - a) = a := by ring
        rcases eq_or_lt_of_le ha.2 with rfl | h
        · rw [hg1] at he
          rw [← he]
          simpa [f, X, hg1, show (2 : ℝ) - 1 = 1 by norm_num] using (xPlusCurve_conj_eq law hDr).symm
        · have hn : ¬ 2 - a ≤ 1 := by linarith
          simp [f, hn, hre, he]
  refine ⟨f, ?_, hclosed, hf_inj, himage, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)]
    exact hf_left.union_of_isClosed hf_right isClosed_Icc isClosed_Icc
  · intro z hz
    rw [himage] at hz
    have hreal (y : ℝ) (hy : y ∈ Icc l r) (hi : (X y).im = 0) : y = l ∨ y = r := by
      by_contra! hn
      exact (him_pos y ⟨lt_of_le_of_ne hy.1 hn.1.symm, lt_of_le_of_ne hy.2 hn.2⟩).ne' hi
    constructor
    · intro h
      rcases hz with ⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · rcases hreal y hy h with rfl | rfl <;> simp [X]
      · rw [Complex.conj_im, neg_eq_zero] at h
        rcases hreal y hy h with rfl | rfl <;>
          simp [X, xPlusCurve_conj_eq law hDl, xPlusCurve_conj_eq law hDr]
    · rintro (rfl | rfl)
      · exact xPlusCurve_im_zero law hDl
      · exact xPlusCurve_im_zero law hDr

/-- A simple closed parametrization of the actual two kernel arcs. -/
theorem lemma1_jordan_curve_parametrization (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 2) ∧ f 0 = f 2 ∧ InjOn f (Ico 0 2) ∧
        f '' Icc 0 2 = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        (∀ z ∈ f '' Icc 0 2, z.im = 0 ↔ z = P.xPlusCurve law l ∨ z = P.xPlusCurve law r) := by
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hneg⟩ :=
    lemma1_unique_negative_discriminant_interval hB1 law
  exact ⟨l, r, hl, hlr, hr, lemma1_jordan_curve_parametrization_of_interval hB1 law
    hl hlr hr hDl hDr hneg⟩

end

open Lean Elab Command in
run_cmd do
  for n in [``xPlusCurve_continuousOn, ``lemma1_jordan_curve_parametrization_of_interval,
    ``lemma1_jordan_curve_parametrization] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
