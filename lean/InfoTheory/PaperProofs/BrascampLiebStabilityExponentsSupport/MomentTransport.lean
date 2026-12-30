import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.L1Law

/-! # Quadratic Wasserstein stability under a moment above the second

`W₂² ≤ 2 ∫ |x|² |p - q|` for laws with densities `p`, `q`; interpolation with a `p`-th moment;
and the resulting stability bound for commuting data. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

theorem enorm_sub_sq_le (x y : V) :
    ‖x - y‖ₑ ^ (2 : ℝ) ≤ 2 * (‖x‖ₑ ^ (2 : ℝ) + ‖y‖ₑ ^ (2 : ℝ)) := by
  have h : ‖x - y‖₊ ^ 2 ≤ 2 * (‖x‖₊ ^ 2 + ‖y‖₊ ^ 2) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have h1 := norm_sub_le x y
    have h2 := norm_nonneg (x - y)
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
  simp only [ENNReal.rpow_two, eNorm_eq_nnNorm]
  exact_mod_cast h

/-- Transport cost of the coupling that keeps the common mass in place. -/
theorem w2Dist_sq_le_density {f g : V → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x = 1) (hg1 : ∫⁻ x, g x = 1) :
    w2Dist (volume.withDensity f) (volume.withDensity g) ^ (2 : ℝ) ≤
      2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ((f x - g x) + (g x - f x)) := by
  let m : V → ℝ≥0∞ := fun x => min (f x) (g x)
  let a : V → ℝ≥0∞ := fun x => f x - g x
  let b : V → ℝ≥0∞ := fun x => g x - f x
  have hm : Measurable m := hf.min hg
  have ha : Measurable a := hf.sub hg
  have hb : Measurable b := hg.sub hf
  have hfa : f = m + a := by
    ext x; simp only [m, a, Pi.add_apply]
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have hgb : g = m + b := by
    ext x; simp only [m, b, Pi.add_apply]
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
  have hma : (∫⁻ x, m x) + ∫⁻ x, a x = 1 := by
    rw [← lintegral_add_left hm, ← hf1]; exact lintegral_congr fun x => (congrFun hfa x).symm
  have hmb : (∫⁻ x, m x) + ∫⁻ x, b x = 1 := by
    rw [← lintegral_add_left hm, ← hg1]; exact lintegral_congr fun x => (congrFun hgb x).symm
  have hmt : ∫⁻ x, m x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hma ▸ le_self_add)
  have hab : ∫⁻ x, a x = ∫⁻ x, b x := (ENNReal.add_right_inj hmt).mp (hma.trans hmb.symm)
  have hat : ∫⁻ x, a x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hma ▸ le_add_self)
  let M : Measure V := volume.withDensity m
  let Ma : Measure V := volume.withDensity a
  let Mb : Measure V := volume.withDensity b
  have hMa : Ma univ = ∫⁻ x, a x := by simp [Ma]
  have hMb : Mb univ = ∫⁻ x, a x := by rw [hab]; simp [Mb]
  have fa : IsFiniteMeasure Ma := ⟨by rw [hMa]; exact hat.lt_top⟩
  have fb : IsFiniteMeasure Mb := ⟨by rw [hMb]; exact hat.lt_top⟩
  have eμ : volume.withDensity f = M + Ma := by
    rw [← withDensity_add_left hm]; exact congrArg _ hfa
  have eν : volume.withDensity g = M + Mb := by
    rw [← withDensity_add_left hm]; exact congrArg _ hgb
  let T := ∫⁻ x, a x
  let diag : V → V × V := fun x => (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let κ : Measure (V × V) := M.map diag + T⁻¹ • Ma.prod Mb
  have key : ∀ N : Measure V, N univ = T → (T⁻¹ * T) • N = N := fun N hN => by
    by_cases h0 : T = 0
    · have : N = 0 := Measure.measure_univ_eq_zero.mp (hN.trans h0)
      rw [this, smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 hat, one_smul]
  have hκ : κ ∈ couplings (volume.withDensity f) (volume.withDensity g) := by
    constructor
    · rw [eμ, Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
        Measure.map_smul, Measure.map_fst_prod, hMb, smul_smul, key _ hMa]
      · congr 1; exact Measure.map_id
      · exact measurable_fst.aemeasurable
    · rw [eν, Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
        Measure.map_smul, Measure.map_snd_prod, hMa, smul_smul, key _ hMb]
      · congr 1; exact Measure.map_id
      · exact measurable_snd.aemeasurable
  have hn : Measurable fun x : V => ‖x‖ₑ ^ (2 : ℝ) := measurable_eNorm.pow_const _
  have hc : Measurable fun z : V × V => ‖z.1 - z.2‖ₑ ^ (2 : ℝ) :=
    (measurable_fst.sub measurable_snd).eNorm.pow_const _
  calc w2Dist (volume.withDensity f) (volume.withDensity g) ^ (2 : ℝ)
      ≤ eLpNorm (fun z : V × V => z.1 - z.2) 2 κ ^ (2 : ℝ) := by
        gcongr; exact iInf₂_le κ hκ
    _ = ∫⁻ z, ‖z.1 - z.2‖ₑ ^ (2 : ℝ) ∂κ := by
        rw [eLpNorm_two_eq (f := fun z : V × V => z.1 - z.2) (measurable_fst.sub measurable_snd).aestronglyMeasurable,
          ← ENNReal.rpow_mul]
        norm_num
    _ = T⁻¹ * ∫⁻ z, ‖z.1 - z.2‖ₑ ^ (2 : ℝ) ∂(Ma.prod Mb) := by
        rw [lintegral_add_measure, lintegral_map hc hdiag, lintegral_smul_measure]
        simp [diag]
    _ ≤ T⁻¹ * ∫⁻ z : V × V, 2 * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) ∂(Ma.prod Mb) := by
        gcongr with z; exact enorm_sub_sq_le _ _
    _ = T⁻¹ * (2 * (T * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Ma + T * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Mb)) := by
        have e1 : ∫⁻ z : V × V, ‖z.1‖ₑ ^ (2 : ℝ) ∂(Ma.prod Mb) = T * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Ma := by
          rw [← lintegral_map (f := fun x : V => ‖x‖ₑ ^ (2 : ℝ)) (g := Prod.fst) hn measurable_fst,
            Measure.map_fst_prod, lintegral_smul_measure, hMb]; rfl
        have e2 : ∫⁻ z : V × V, ‖z.2‖ₑ ^ (2 : ℝ) ∂(Ma.prod Mb) = T * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Mb := by
          rw [← lintegral_map (f := fun x : V => ‖x‖ₑ ^ (2 : ℝ)) (g := Prod.snd) hn measurable_snd,
            Measure.map_snd_prod, lintegral_smul_measure, hMa]; rfl
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), e1, e2]
    _ = (T⁻¹ * T) * (2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Ma + ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Mb)) := by ring
    _ ≤ 1 * (2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Ma + ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Mb)) := by
        gcongr; exact ENNReal.inv_mul_le_one _
    _ = 2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ((f x - g x) + (g x - f x)) := by
        rw [one_mul, lintegral_withDensity_eq_lintegral_mul _ ha hn,
          lintegral_withDensity_eq_lintegral_mul _ hb hn, ← lintegral_add_left (ha.mul hn)]
        congr 1
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply, a, b]; ring

/-- `W₂(μ, ν)² ≤ 2 ∫ |x|² |p(x) - q(x)| dx`. -/
theorem w2Dist_sq_le {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    w2Dist μ ν ^ (2 : ℝ) ≤
      2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |dens μ x - dens ν x| := by
  have h := w2Dist_sq_le_density (Measure.measurable_rnDeriv μ volume)
    (Measure.measurable_rnDeriv ν volume) (by rw [Measure.lintegral_rnDeriv hμ, measure_univ])
    (by rw [Measure.lintegral_rnDeriv hν, measure_univ])
  rw [Measure.withDensity_rnDeriv_eq _ _ hμ, Measure.withDensity_rnDeriv_eq _ _ hν] at h
  refine h.trans_eq ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ volume, Measure.rnDeriv_lt_top ν volume] with x h1 h2
  congr 1
  rw [← ENNReal.ofReal_toReal h1.ne, ← ENNReal.ofReal_toReal h2.ne,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  change ENNReal.ofReal (dens μ x - dens ν x) + ENNReal.ofReal (dens ν x - dens μ x) = _
  rcases le_total (dens μ x) (dens ν x) with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, abs_of_nonpos (by linarith), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (p := dens ν x - dens μ x) (by linarith), add_zero,
      abs_of_nonneg (by linarith)]

/-- **Interpolation.** For `p > 2`,
`W₂(μ,ν)² ≤ 2 ‖p_μ - p_ν‖₁^{1-2/p} (E_μ|x|^p + E_ν|x|^p)^{2/p}`. -/
theorem w2Dist_sq_le_moment {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) {p : ℝ} (hp : 2 < p) :
    w2Dist μ ν ^ (2 : ℝ) ≤ 2 * (l1Dist μ ν ^ (1 - 2 / p) *
      (∫⁻ x, ‖x‖ₑ ^ p ∂μ + ∫⁻ x, ‖x‖ₑ ^ p ∂ν) ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  refine (w2Dist_sq_le hμ hν).trans ?_
  gcongr
  let d : V → ℝ≥0∞ := fun x => ENNReal.ofReal |dens μ x - dens ν x|
  have hd : Measurable d :=
    (continuous_abs.measurable.comp ((measurable_dens μ).sub (measurable_dens ν))).ennreal_ofReal
  have hn : Measurable fun x : V => ‖x‖ₑ ^ p := measurable_eNorm.pow_const _
  have hq : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact hp.le
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure V)) (f := d)
    (g := fun x => ‖x‖ₑ ^ p * d x) hd.aemeasurable (hn.mul hd).aemeasurable
    (p := 1 - 2 / p) (q := 2 / p) (by linarith) (by positivity) (by ring)
  have hl : ∀ x, ‖x‖ₑ ^ (2 : ℝ) * d x = d x ^ (1 - 2 / p) * (‖x‖ₑ ^ p * d x) ^ (2 / p) := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ hp0.ne', mul_left_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by positivity)]
    simp
  have hmom : ∫⁻ x, ‖x‖ₑ ^ p * d x ≤ (∫⁻ x, ‖x‖ₑ ^ p ∂μ) + ∫⁻ x, ‖x‖ₑ ^ p ∂ν := by
    have e : ∀ τ : Measure V, [IsProbabilityMeasure τ] → τ ≪ volume →
        ∫⁻ x, ‖x‖ₑ ^ p ∂τ = ∫⁻ x, ‖x‖ₑ ^ p * ENNReal.ofReal (dens τ x) := fun τ _ hτ => by
      rw [← lintegral_rnDeriv_mul hτ hn.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top τ volume] with x hx
      rw [mul_comm]; congr 1; exact (ENNReal.ofReal_toReal hx.ne).symm
    rw [e μ hμ, e ν hν, ← lintegral_add_left (f := fun x => ‖x‖ₑ ^ p * ENNReal.ofReal (dens μ x))
      (hn.mul (measurable_dens μ).ennreal_ofReal)]
    refine lintegral_mono fun x => ?_
    rw [← mul_add, ← ENNReal.ofReal_add (dens_nonneg _ _) (dens_nonneg _ _)]
    gcongr
    refine ENNReal.ofReal_le_ofReal ?_
    have := dens_nonneg μ x
    have := dens_nonneg ν x
    rw [abs_le]; constructor <;> linarith
  calc ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * d x
      = ∫⁻ x, d x ^ (1 - 2 / p) * (‖x‖ₑ ^ p * d x) ^ (2 / p) := lintegral_congr hl
    _ ≤ _ := hh
    _ ≤ _ := by gcongr; exact le_rfl

/-! ### Moments of the product of the block marginals -/

theorem sum_rpow_le {κ : Type*} (s : Finset κ) (f : κ → ℝ≥0) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (NNReal.add_rpow_le_rpow_add _ _ hq)

namespace Datum
variable {D : Datum ι V H} (hU : D.dep = ⊥)

include hU in
theorem nnnorm_rpow_blocks (x : V) {p : ℝ} (hp : 2 ≤ p) :
    ‖x‖₊ ^ p ≤ (D.r : ℝ≥0) ^ (p / 2 - 1) * ∑ i, ‖D.pr i x‖₊ ^ p ∧
      ∑ i, ‖D.pr i x‖₊ ^ p ≤ ‖x‖₊ ^ p := by
  have h2 : ‖x‖₊ ^ (2 : ℝ) = ∑ i, ‖D.pr i x‖₊ ^ (2 : ℝ) := by
    rw [← NNReal.coe_inj]
    push_cast
    simp only [Real.rpow_two]
    exact (isDecomp_Vb hU).norm_sq x
  have h3 : ∀ y : ℝ≥0, y ^ p = (y ^ (2 : ℝ)) ^ (p / 2) := fun y => by
    rw [← NNReal.rpow_mul]; congr 1; ring
  have h4 : ∑ i, ‖D.pr i x‖₊ ^ p = ∑ i, (‖D.pr i x‖₊ ^ (2 : ℝ)) ^ (p / 2) :=
    Finset.sum_congr rfl fun i _ => h3 _
  rw [h3 ‖x‖₊, h2, h4]
  constructor
  · simpa using NNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin D.r))
      (fun i => ‖D.pr i x‖₊ ^ (2 : ℝ)) (p := p / 2) (by linarith)
  · exact sum_rpow_le _ _ (by linarith)

/-- `E|Y|^p ≤ r^{p/2-1} E|X|^p` when `Y` has the block marginals of `X` and independent blocks. -/
theorem lintegral_margProd_le {μ : Measure V} [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 ≤ p) :
    ∫⁻ x, ‖x‖ₑ ^ p ∂(D.margProd hU μ) ≤ (D.r : ℝ≥0∞) ^ (p / 2 - 1) * ∫⁻ x, ‖x‖ₑ ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have hpr (i : Fin D.r) := isProb_map μ (D.pr i).measurable
  have hm : ∀ i, Measurable fun x : V => ‖D.pr i x‖ₑ ^ p := fun i =>
    (D.pr i).measurable.eNorm.pow_const _
  have c1 : ∀ x : V, ‖x‖ₑ ^ p ≤ (D.r : ℝ≥0∞) ^ (p / 2 - 1) * ∑ i, ‖D.pr i x‖ₑ ^ p := fun x => by
    have h := (nnnorm_rpow_blocks hU x hp).1
    have h' := ENNReal.coe_le_coe.mpr h
    push_cast [ENNReal.coe_rpow_of_nonneg _ hp0,
      ENNReal.coe_rpow_of_nonneg _ (by linarith : 0 ≤ p / 2 - 1)] at h'
    simpa only [eNorm_eq_nnNorm] using h'
  have c2 : ∀ x : V, ∑ i, ‖D.pr i x‖ₑ ^ p ≤ ‖x‖ₑ ^ p := fun x => by
    have h' := ENNReal.coe_le_coe.mpr (nnnorm_rpow_blocks hU x hp).2
    push_cast [ENNReal.coe_rpow_of_nonneg _ hp0] at h'
    simpa only [eNorm_eq_nnNorm] using h'
  have c3 : ∀ i, ∫⁻ x, ‖D.pr i x‖ₑ ^ p ∂(D.margProd hU μ) = ∫⁻ x, ‖D.pr i x‖ₑ ^ p ∂μ := fun i => by
    have hn : Measurable fun y : D.Vb i => ‖y‖ₑ ^ p := measurable_eNorm.pow_const _
    rw [← lintegral_map hn (D.pr i).measurable, ← lintegral_map hn (D.pr i).measurable]
    congr 1
    exact map_pr_blockProd hU (fun i => μ.map (D.pr i)) i
  calc ∫⁻ x, ‖x‖ₑ ^ p ∂(D.margProd hU μ)
      ≤ ∫⁻ x, (D.r : ℝ≥0∞) ^ (p / 2 - 1) * ∑ i, ‖D.pr i x‖ₑ ^ p ∂(D.margProd hU μ) :=
        lintegral_mono c1
    _ = (D.r : ℝ≥0∞) ^ (p / 2 - 1) * ∑ i, ∫⁻ x, ‖D.pr i x‖ₑ ^ p ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finsetSum _ fun i _ => hm i]
        simp only [c3]
    _ = (D.r : ℝ≥0∞) ^ (p / 2 - 1) * ∫⁻ x, ∑ i, ‖D.pr i x‖ₑ ^ p ∂μ := by
        rw [lintegral_finsetSum _ fun i _ => hm i]
    _ ≤ _ := by gcongr with x; exact c2 x

include hU in
/-- **`W₂` stability under a `p`-th moment, `p > 2`.** For commuting data with at least two
blocks, `W₂(X,E)² ≤ 2 (√(2 K_* δ(X)))^{1-2/p} ((1 + r^{p/2-1}) E|X|^p)^{2/p}`. -/
theorem IsGeom.w2E_sq_le_moment (hG : D.IsGeom) (hr : 2 ≤ D.r) {μ : Measure V} (h : IsAdm μ)
    {p : ℝ} (hp : 2 < p) :
    D.w2E μ ^ (2 : ℝ) ≤ 2 * (ENNReal.ofReal √(2 * D.Kstar hr * D.deficit μ) ^ (1 - 2 / p) *
      ((1 + (D.r : ℝ≥0∞) ^ (p / 2 - 1)) * ∫⁻ x, ‖x‖ₑ ^ p ∂μ) ^ (2 / p)) := by
  have := h.prob
  have hmem := hG.margProd_mem hU h
  have := hmem.1.prob
  have hK := (hG.Kstar_pos hr).le
  have hδ := deficit_nonneg h hG.BL_ne_top
  have hq : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp.le
  have hl1 : l1Dist μ (D.margProd hU μ) ≤ ENNReal.ofReal √(2 * D.Kstar hr * D.deficit μ) := by
    refine (l1Dist_le_pinsker hmem.1.ac).trans ?_
    rw [klDiv_margProd hU h, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), mul_assoc,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact hG.blkTC_le hU hr h
  calc D.w2E μ ^ (2 : ℝ) ≤ w2Dist μ (D.margProd hU μ) ^ (2 : ℝ) := by
        gcongr; exact iInf₂_le _ hmem
    _ ≤ _ := w2Dist_sq_le_moment h.ac hmem.1.ac hp
    _ ≤ _ := by
        rw [add_mul, one_mul]
        gcongr
        exact lintegral_margProd_le hU hp.le

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
