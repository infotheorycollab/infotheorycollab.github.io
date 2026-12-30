import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBranchSeeds
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDiscriminantPolynomial
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveOuterWitness

/-! Counting all the complex roots of the direct kernel discriminant. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Polynomial Set Filter Topology

variable {P : Params3}

theorem kernelDiscriminantPolynomial_pos_scale (hlam3 : P.lam3 < 1) (law : ArrivalLaw)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ (P.kernelDiscriminantPolynomial law).eval r = c * P.discX law r := by
  rw [kernelDiscriminantPolynomial_eval_of_lam3_lt_one hlam3 law hr]
  cases law
  · refine ⟨r ^ 2 * (arrivalPGFReal .bernoulli P.lam3 r) ^ 2, ?_, rfl⟩
    have hphi : 0 < arrivalPGFReal .bernoulli P.lam3 r := by
      unfold arrivalPGFReal
      linarith [mul_pos P.hlam3_pos hr]
    exact mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hphi)
  · exact ⟨r ^ 2, sq_pos_of_pos hr, rfl⟩

theorem roots_eq_image_of_card_le (p : ℝ[X]) (hp : p ≠ 0) (s : Finset ℝ)
    (hcard : p.natDegree ≤ s.card) (hzero : ∀ r ∈ s, p.eval r = 0) :
    (p.map Complex.ofRealHom).roots = (s.image ((↑) : ℝ → ℂ)).val := by
  classical
  let S := s.image ((↑) : ℝ → ℂ)
  have hinj : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hle : S.val ≤ (p.map Complex.ofRealHom).roots := by
    apply (Multiset.le_iff_subset S.nodup).mpr
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (show z ∈ S from hz)
    apply (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff hinj).mpr hp)).mpr
    change (p.map Complex.ofRealHom).eval (Complex.ofRealHom r) = 0
    rw [eval_map_apply, hzero r hr, map_zero]
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  have hS : S.card = s.card := Finset.card_image_of_injective _ Complex.ofReal_injective
  exact (Polynomial.card_roots' _).trans (by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, show S.val.card = S.card from rfl, hS]
    exact hcard)

/-- Every root is positive and simple, and exactly two lie below the cutoff.
The roots are taken over the complex numbers. -/
theorem lemma1_discriminant_simple_positive_roots (hB1 : P.Branch1) (law : ArrivalLaw) :
    let p := P.kernelDiscriminantPolynomial law
    ∃ y1 y2 : ℝ, 0 < y1 ∧ y1 < y2 ∧ y2 < P.yMax law ∧
      (p.map Complex.ofRealHom).roots.Nodup ∧
      (∀ z ∈ (p.map Complex.ofRealHom).roots, 0 < z.re ∧ z.im = 0) ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y = 0 ↔ y = y1 ∨ y = y2) := by
  classical
  let p := P.kernelDiscriminantPolynomial law
  let m := P.yMax law
  have hm : 0 < m := yMax_pos hB1 law
  have hscale (r : ℝ) (hr : 0 < r) :
      ∃ c : ℝ, 0 < c ∧ p.eval r = c * P.discX law r :=
    kernelDiscriminantPolynomial_pos_scale (P.lam3_lt_one hB1) law hr
  have hroot (r : ℝ) (hr : 0 < r) : p.eval r = 0 ↔ P.discX law r = 0 := by
    obtain ⟨c, hc, he⟩ := hscale r hr
    rw [he, mul_eq_zero, or_iff_right hc.ne']
  obtain ⟨y1, y2, hy1, h12, hy2, -, -, hd1, hd2, -, -⟩ :=
    lemma1_exists_extreme_discriminant_zeros hB1 law
  have hy2p := hy1.trans h12
  have hz1 := (hroot y1 hy1).mpr hd1
  have hz2 := (hroot y2 hy2p).mpr hd2
  have hdm : 0 < p.eval m := by
    obtain ⟨c, hc, he⟩ := hscale m hm
    have hs := coeff_sum_yMax_eq_zero hB1 law
    have ha := (coeffC_gt_coeffA_yMax hB1 law).1
    rw [he]
    apply mul_pos hc
    unfold discX
    have heq : P.coeffB law m = -(P.coeffA law m + P.coeffC law m) := by linarith [hs]
    rw [heq]
    nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, eval_zero] at hdm
    exact (lt_irrefl _) hdm
  obtain ⟨v, hv, hdv⟩ := lemma1_exists_outer_negative_discriminant hB1 law
  have hvp := hm.trans hv
  have hPv : p.eval v < 0 := by
    obtain ⟨c, hc, he⟩ := hscale v hvp
    rw [he]
    exact mul_neg_of_pos_of_neg hc hdv
  have hcont : Continuous p.eval := p.continuous
  obtain ⟨z3, hz3, he3⟩ := intermediate_value_Icc' hv.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (p.eval v) (p.eval m) from ⟨hPv.le, hdm.le⟩)
  have h3lo : m < z3 := lt_of_le_of_ne hz3.1 (by rintro rfl; linarith)
  have h3hi : z3 < v := lt_of_le_of_ne hz3.2 (by rintro rfl; linarith)
  have h23 : y2 < z3 := hy2.trans h3lo
  have hdeg : p.natDegree ≤ 4 := kernelDiscriminantPolynomial_degree_le law
  have hdata : ∃ s : Finset ℝ,
      (p.map Complex.ofRealHom).roots = (s.image ((↑) : ℝ → ℂ)).val ∧
      (∀ r ∈ s, 0 < r) ∧ ∀ r ∈ Ioo 0 m, r ∈ s ↔ r = y1 ∨ r = y2 := by
    by_cases h4 : p.coeff 4 = 0
    · let s : Finset ℝ := {y1, y2, z3}
      have hdeg3 : p.natDegree ≤ 3 := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
        by_cases hn4 : n = 4
        · rwa [hn4]
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hcard : s.card = 3 := by
        simp [s, h12.ne, h23.ne, (h12.trans h23).ne]
      refine ⟨s, roots_eq_image_of_card_le p hp s (by rwa [hcard]) ?_, ?_, ?_⟩
      · intro r hr
        simp [s] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
      · intro r hr
        simp [s] at hr
        rcases hr with rfl | rfl | rfl
        · exact hy1
        · exact hy2p
        · exact hm.trans h3lo
      · intro r hr
        have hn : r ≠ z3 := (hr.2.trans h3lo).ne
        simp [s, hn]
    · have heq : p.natDegree = 4 := natDegree_eq_of_le_of_coeff_ne_zero hdeg h4
      have hpdeg : (0 : WithBot ℕ) < p.degree := by
        rw [degree_eq_natDegree hp, heq]
        decide
      have hlc : 0 ≤ p.leadingCoeff := by
        rw [← coeff_natDegree, heq]
        exact kernelDiscriminantPolynomial_coeff_four law
      have htop := p.tendsto_atTop_of_leadingCoeff_nonneg hpdeg hlc
      obtain ⟨e, he, hPe⟩ : ∃ e > v, 0 < p.eval e :=
        ((eventually_gt_atTop v).and (htop.eventually_gt_atTop 0)).exists
      obtain ⟨z4, hz4, he4⟩ := intermediate_value_Icc he.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval v) (p.eval e) from ⟨hPv.le, hPe.le⟩)
      have hv4 : v < z4 := lt_of_le_of_ne hz4.1 (by rintro rfl; linarith)
      have h34 := h3hi.trans hv4
      let s : Finset ℝ := {y1, y2, z3, z4}
      have hcard : s.card = 4 := by
        simp [s, h12.ne, h23.ne, h34.ne, (h12.trans h23).ne,
          (h23.trans h34).ne, (h12.trans (h23.trans h34)).ne]
      refine ⟨s, roots_eq_image_of_card_le p hp s (by rw [hcard, heq]) ?_, ?_, ?_⟩
      · intro r hr
        simp [s] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> assumption
      · intro r hr
        simp [s] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hy1
        · exact hy2p
        · exact hm.trans h3lo
        · exact hvp.trans hv4
      · intro r hr
        have hn3 : r ≠ z3 := (hr.2.trans h3lo).ne
        have hn4 : r ≠ z4 := (hr.2.trans (hv.trans hv4)).ne
        simp [s, hn3, hn4]
  obtain ⟨s, hs, hs_pos, hs_cut⟩ := hdata
  refine ⟨y1, y2, hy1, h12, hy2, ?_, ?_, ?_⟩
  · rw [hs]
    exact (s.image ((↑) : ℝ → ℂ)).nodup
  · intro z hz
    rw [hs] at hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (show z ∈ s.image ((↑) : ℝ → ℂ) from hz)
    simpa using hs_pos r hr
  · intro y hy
    have hmem : (y : ℂ) ∈ (p.map Complex.ofRealHom).roots ↔ p.eval y = 0 := by
      rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp)]
      change (p.map Complex.ofRealHom).eval (Complex.ofRealHom y) = 0 ↔ _
      rw [eval_map_apply]
      simp
    rw [← hroot y hy.1, ← hmem, hs]
    change ((y : ℂ) ∈ s.image ((↑) : ℝ → ℂ)) ↔ _
    constructor
    · intro h
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
      rw [Complex.ofReal_injective he] at hr
      exact (hs_cut y hy).mp hr
    · intro h
      exact Finset.mem_image.mpr ⟨y, (hs_cut y hy).mpr h, rfl⟩

/-- In the admissible interval the direct discriminant is negative exactly
between its two simple roots. -/
theorem lemma1_unique_negative_discriminant_interval (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧ P.discX law l = 0 ∧
      P.discX law r = 0 ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) := by
  let p := P.kernelDiscriminantPolynomial law
  let m := P.yMax law
  have hp0 : 0 < p.eval 0 :=
    kernelDiscriminantPolynomial_eval_zero_pos (P.lam2_lt_one hB1) (P.lam3_lt_one hB1) law
  obtain ⟨y1, y2, hy1, h12, hy2, -, -, hzeros⟩ :=
    lemma1_discriminant_simple_positive_roots hB1 law
  obtain ⟨l, r, hl, hlr, hr, -, -, hDl, hDr, hrpos, u, hu, hDu⟩ :=
    lemma1_exists_extreme_discriminant_zeros hB1 law
  have hleft := (hzeros l ⟨hl, hlr.trans hr⟩).mp hDl
  have hright := (hzeros r ⟨hl.trans hlr, hr⟩).mp hDr
  have hel : l = y1 := by
    rcases hleft with h | h
    · exact h
    · rcases hright with h' | h' <;> linarith
  have her : r = y2 := by
    rcases hright with h | h
    · linarith
    · exact h
  subst y1
  subst y2
  have hroot (y : ℝ) (hy : 0 < y) : p.eval y = 0 ↔ P.discX law y = 0 := by
    obtain ⟨c, hc, he⟩ := kernelDiscriminantPolynomial_pos_scale (P.lam3_lt_one hB1) law hy
    change p.eval y = c * P.discX law y at he
    rw [he, mul_eq_zero, or_iff_right hc.ne']
  have heval_neg (y : ℝ) (hy : 0 < y) (hd : P.discX law y < 0) : p.eval y < 0 := by
    obtain ⟨c, hc, he⟩ := kernelDiscriminantPolynomial_pos_scale (P.lam3_lt_one hB1) law hy
    change p.eval y = c * P.discX law y at he
    rw [he]
    exact mul_neg_of_pos_of_neg hc hd
  have hcont : Continuous p.eval := p.continuous
  refine ⟨l, r, hl, hlr, hr, hDl, hDr, ?_⟩
  intro y hy
  constructor
  · intro hneg
    have hly : l < y := by
      by_contra! hyl
      have hpyn := heval_neg y hy.1 hneg
      obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' hy.1.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval y) (p.eval 0) from ⟨hpyn.le, hp0.le⟩)
      have hz0 : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
      have hzy : z < y := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
      have hzl := hzy.trans_le hyl
      have hzroots := (hzeros z ⟨hz0, hzl.trans (hlr.trans hr)⟩).mp ((hroot z hz0).mp hpz)
      rcases hzroots with h | h <;> linarith
    have hyr : y < r := by
      by_contra! h
      exact hneg.not_ge (hrpos y ⟨h, hy.2.le⟩)
    exact ⟨hly, hyr⟩
  · intro hyin
    by_contra! hnonneg
    have hyne : P.discX law y ≠ 0 := fun he =>
      ((hzeros y hy).mp he).elim hyin.1.ne' hyin.2.ne
    have hypos := lt_of_le_of_ne hnonneg hyne.symm
    have hpy : 0 < p.eval y := by
      obtain ⟨c, hc, he⟩ := kernelDiscriminantPolynomial_pos_scale (P.lam3_lt_one hB1) law hy.1
      change p.eval y = c * P.discX law y at he
      rw [he]
      exact mul_pos hc hypos
    have hpu := heval_neg u (hl.trans hu.1) hDu
    have hnoroot (z : ℝ) (hz : z ∈ Ioo l r) (hpz : p.eval z = 0) : False := by
      have hz0 := hl.trans hz.1
      have he := (hzeros z ⟨hz0, hz.2.trans hr⟩).mp ((hroot z hz0).mp hpz)
      exact he.elim hz.1.ne' hz.2.ne
    rcases lt_trichotomy u y with h | h | h
    · obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc h.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval u) (p.eval y) from ⟨hpu.le, hpy.le⟩)
      exact hnoroot z ⟨hu.1.trans_le hz.1, hz.2.trans_lt hyin.2⟩ hpz
    · rw [h] at hpu
      linarith
    · obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' h.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval u) (p.eval y) from ⟨hpu.le, hpy.le⟩)
      exact hnoroot z ⟨hyin.1.trans_le hz.1, hz.2.trans_lt hu.2⟩ hpz

end

open Lean Elab Command in
run_cmd do
  for n in [``kernelDiscriminantPolynomial_pos_scale, ``roots_eq_image_of_card_le,
      ``lemma1_discriminant_simple_positive_roots,
      ``lemma1_unique_negative_discriminant_interval] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
