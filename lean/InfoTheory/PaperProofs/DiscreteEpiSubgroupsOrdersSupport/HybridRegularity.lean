import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.HybridMonotonicity

/-!
# Bounded compactly supported hybrid densities are regular

Bounds and support intervals propagate through convolution and finite mixtures.
They give integrable second moments and entropy summands, allowing application
of hybrid entropy monotonicity at arbitrary convolution order.
-/

open MeasureTheory Filter Topology InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

/-- Pointwise bound and compact support interval for a one-dimensional density. -/
structure BoundedCompactPdf (f : Density 1) (M B : ℝ) : Prop where
  bound : ∀ x, f.pdf x ≤ B
  zero_outside : ∀ x, x 0 ∉ Set.Icc (-M) M → f.pdf x = 0

private theorem BoundedCompactPdf.mono {f : Density 1} {M₁ M₂ B₁ B₂ : ℝ}
    (hf : BoundedCompactPdf f M₁ B₁) (hM : M₁ ≤ M₂) (hB : B₁ ≤ B₂) :
    BoundedCompactPdf f M₂ B₂ :=
  ⟨fun x => (hf.bound x).trans hB, fun x hx => hf.zero_outside x fun ht =>
    hx ⟨by linarith [ht.1], ht.2.trans hM⟩⟩

private theorem BoundedCompactPdf.conv {f g : Density 1} {M₁ M₂ B₁ B₂ : ℝ}
    (hf : BoundedCompactPdf f M₁ B₁) (hg : BoundedCompactPdf g M₂ B₂) :
    BoundedCompactPdf (convDensity f g) (M₁ + M₂) B₂ := by
  constructor
  · intro x
    change (∫ y, f.pdf y * g.pdf (x - y)) ≤ B₂
    calc
      _ ≤ ∫ y, B₂ * f.pdf y :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun y => mul_nonneg (f.nonneg y) (g.nonneg (x - y)))
          (f.integrable.const_mul B₂) (Eventually.of_forall fun y => by
            change f.pdf y * g.pdf (x - y) ≤ B₂ * f.pdf y
            rw [mul_comm B₂]
            exact mul_le_mul_of_nonneg_left (hg.bound (x - y)) (f.nonneg y))
      _ = B₂ := by rw [integral_const_mul, f.integral_one, mul_one]
  · intro x hx
    change (∫ y, f.pdf y * g.pdf (x - y)) = 0
    have he (y : Fin 1 → ℝ) : f.pdf y * g.pdf (x - y) = 0 := by
      by_cases hy : y 0 ∈ Set.Icc (-M₁) M₁
      · have hxy : (x - y) 0 ∉ Set.Icc (-M₂) M₂ := by
          intro hz
          apply hx
          change -M₂ ≤ x 0 - y 0 ∧ x 0 - y 0 ≤ M₂ at hz
          exact ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
        rw [hg.zero_outside _ hxy, mul_zero]
      · rw [hf.zero_outside y hy, zero_mul]
    simp [he]

private theorem density_pdf_at_fin1 (f : Density 1) (x : Fin 1 → ℝ) :
    f.pdf (fun _ => x 0) = f.pdf x := by
  apply congrArg f.pdf
  funext i
  fin_cases i
  rfl

/-- Bounding the support by a closed interval is equivalent to bounding it
by an arbitrary compact subset of the real line. -/
theorem boundedCompactPdf_iff_compact_support (f : Density 1) :
    (∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ BoundedCompactPdf f M B) ↔
      ∃ (B : ℝ) (K : Set ℝ), IsCompact K ∧
        (∀ y : ℝ, f.pdf (fun _ => y) ≤ B) ∧
        (∀ y : ℝ, y ∉ K → f.pdf (fun _ => y) = 0) := by
  constructor
  · rintro ⟨M, B, _, _, h⟩
    exact ⟨B, Set.Icc (-M) M, isCompact_Icc, fun y => h.bound _, fun y hy =>
      h.zero_outside (fun _ => y) hy⟩
  · rintro ⟨B, K, hK, hB, hzero⟩
    obtain ⟨M, hM, hsub⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℝ)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
    have hB₀ : 0 ≤ B := (f.nonneg (fun _ => 0)).trans (hB 0)
    refine ⟨M, B, hM.le, hB₀, ⟨?_, ?_⟩⟩
    · intro x
      rw [← density_pdf_at_fin1 f x]
      exact hB _
    · intro x hx
      rw [← density_pdf_at_fin1 f x]
      exact hzero _ (fun hy => hx (hsub hy))

private theorem density_pdf_integrable_fin1 (f : Density 1) :
    Integrable (fun t : ℝ => f.pdf (fun _ => t)) volume :=
  (integrable_fin1_iff _).mp
    (f.integrable.congr (Eventually.of_forall fun x => (density_pdf_at_fin1 f x).symm))

private theorem BoundedCompactPdf.integrable_weight {f : Density 1} {M B : ℝ}
    (hf : BoundedCompactPdf f M B) {w : ℝ → ℝ} (hw : Continuous w)
    (hw₀ : w 0 = 0) :
    Integrable (fun x : Fin 1 → ℝ => w (f.pdf x)) volume := by
  have hB : 0 ≤ B := (f.nonneg 0).trans (hf.bound 0)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) B) hw.continuousOn
  let f₁ (t : ℝ) := f.pdf (fun _ => t)
  have hf₁ : Integrable f₁ volume := density_pdf_integrable_fin1 f
  have hi : Integrable (fun t : ℝ => w (f₁ t)) volume := by
    refine ((integrableOn_const (μ := volume) (C := C) (s := Set.Icc (-M) M)
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
      (hw.comp_aestronglyMeasurable hf₁.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem ht]
        exact hC _ ⟨f.nonneg _, hf.bound _⟩
      · have hz : f₁ t = 0 := hf.zero_outside _ ht
        rw [Set.indicator_of_notMem ht, hz, hw₀, norm_zero]
  refine ((integrable_fin1_iff (fun t : ℝ => w (f₁ t))).mpr hi).congr
    (Eventually.of_forall fun x => ?_)
  simp only [f₁, density_pdf_at_fin1]

private theorem BoundedCompactPdf.hasFiniteDiffEntropy {f : Density 1} {M B : ℝ}
    (hf : BoundedCompactPdf f M B) : HasFiniteDiffEntropy f := by
  unfold HasFiniteDiffEntropy
  refine (hf.integrable_weight Real.continuous_negMulLog Real.negMulLog_zero).congr
    (Eventually.of_forall fun x => ?_)
  exact (entTerm_eq_negMulLog (f.nonneg x)).symm

private theorem BoundedCompactPdf.hasFiniteSecondMoment {f : Density 1} {M B : ℝ}
    (hf : BoundedCompactPdf f M B) : HasFiniteSecondMoment f := by
  unfold HasFiniteSecondMoment
  let f₁ (t : ℝ) := f.pdf (fun _ => t)
  have hf₁ : Integrable f₁ volume := density_pdf_integrable_fin1 f
  have hi : Integrable (fun t : ℝ => t ^ 2 * f₁ t) volume := by
    refine ((integrableOn_const (μ := volume) (C := M ^ 2 * B) (s := Set.Icc (-M) M)
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
      ((continuous_pow 2).aestronglyMeasurable.mul hf₁.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (f.nonneg (fun _ => t)))]
      change t ^ 2 * f₁ t ≤ (Set.Icc (-M) M).indicator (fun _ => M ^ 2 * B) t
      by_cases ht : t ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem ht]
        exact mul_le_mul (sq_le_sq' ht.1 ht.2) (hf.bound _) (f.nonneg _) (sq_nonneg M)
      · have hz : f₁ t = 0 := hf.zero_outside _ ht
        rw [Set.indicator_of_notMem ht, hz, mul_zero]
  refine ((integrable_fin1_iff (fun t : ℝ => t ^ 2 * f₁ t)).mpr hi).congr
    (Eventually.of_forall fun x => ?_)
  simp only [f₁, density_pdf_at_fin1, Fin.sum_univ_one]

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

private theorem HybridLaw.boundedCompactPdf_conv (U W : HybridLaw Γ) {M₁ M₂ B₁ B₂ : ℝ}
    (hU : ∀ c, 0 < U.disc.pmf c → BoundedCompactPdf (U.cond c) M₁ B₁)
    (hW : ∀ c, 0 < W.disc.pmf c → BoundedCompactPdf (W.cond c) M₂ B₂)
    (c : Γ) (hc : 0 < (U.conv W).disc.pmf c) :
    BoundedCompactPdf ((U.conv W).cond c) (M₁ + M₂) B₂ := by
  unfold HybridLaw.conv at hc ⊢
  dsimp only at hc ⊢
  rw [dite_eq_left hc]
  let w (j : Γ) := U.disc.pmf j * W.disc.pmf (c - j) / (probDistConv U.disc W.disc).pmf c
  have hw₀ (j : Γ) : 0 ≤ w j := div_nonneg (mul_nonneg (U.disc.nonneg j) (W.disc.nonneg _)) hc.le
  have hw₁ : ∑ j : Γ, w j = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact div_self hc.ne'
  have hpos (j : Γ) (hj : 0 < w j) :
      0 < U.disc.pmf j ∧ 0 < W.disc.pmf (c - j) := by
    have hprod : 0 < U.disc.pmf j * W.disc.pmf (c - j) := (div_pos_iff_of_pos_right hc).mp hj
    exact ⟨lt_of_le_of_ne (U.disc.nonneg j) (fun he => (ne_of_gt hprod) (by rw [← he, zero_mul])),
      lt_of_le_of_ne (W.disc.nonneg _) (fun he => (ne_of_gt hprod) (by rw [← he, mul_zero]))⟩
  constructor
  · intro x
    change (∑ j : Γ, w j * (convDensity (U.cond j) (W.cond (c - j))).pdf x) ≤ B₂
    calc
      _ ≤ ∑ j : Γ, w j * B₂ := by
        apply Finset.sum_le_sum
        intro j _
        rcases (hw₀ j).eq_or_lt with hz | hp
        · simp [← hz]
        · obtain ⟨hUj, hWj⟩ := hpos j hp
          exact mul_le_mul_of_nonneg_left (((hU _ hUj).conv (hW _ hWj)).bound x) hp.le
      _ = B₂ := by rw [← Finset.sum_mul, hw₁, one_mul]
  · intro x hx
    change (∑ j : Γ, w j * (convDensity (U.cond j) (W.cond (c - j))).pdf x) = 0
    apply Finset.sum_eq_zero
    intro j _
    rcases (hw₀ j).eq_or_lt with hz | hp
    · simp [← hz]
    · obtain ⟨hUj, hWj⟩ := hpos j hp
      rw [((hU _ hUj).conv (hW _ hWj)).zero_outside x hx, mul_zero]

private theorem HybridLaw.boundedCompactPdf_convPow (V : HybridLaw Γ) {M B : ℝ}
    (hV : ∀ c, 0 < V.disc.pmf c → BoundedCompactPdf (V.cond c) M B) :
    ∀ k : ℕ, 1 ≤ k → ∃ R : ℝ, ∀ c, 0 < (V.convPow k).disc.pmf c →
      BoundedCompactPdf ((V.convPow k).cond c) R B := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨M, hV⟩
    | succ k =>
      obtain ⟨R, hR⟩ := ih (by omega)
      exact ⟨R + M, (V.convPow (k + 1)).boundedCompactPdf_conv V hR hV⟩

/-- Bounded compactly supported active densities suffice for regularity at
every convolution order. Bounds may depend on the active label. -/
theorem HybridLaw.convPow_isRegular_of_boundedCompact (V : HybridLaw Γ)
    (hV : ∀ c, 0 < V.disc.pmf c → ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ BoundedCompactPdf (V.cond c) M B)
    (k : ℕ) (hk : 1 ≤ k) : (V.convPow k).IsRegular := by
  classical
  have hBounds (c : Γ) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (0 < V.disc.pmf c → BoundedCompactPdf (V.cond c) p.1 p.2) := by
    by_cases hc : 0 < V.disc.pmf c
    · obtain ⟨M, B, hM, hB, hF⟩ := hV c hc
      exact ⟨(M, B), hM, hB, fun _ => hF⟩
    · exact ⟨(0, 0), le_rfl, le_rfl, fun h => (hc h).elim⟩
  let p (c : Γ) := Classical.choose (hBounds c)
  have hp (c : Γ) : 0 ≤ (p c).1 ∧ 0 ≤ (p c).2 ∧
      (0 < V.disc.pmf c → BoundedCompactPdf (V.cond c) (p c).1 (p c).2) :=
    Classical.choose_spec (hBounds c)
  let M := ∑ c : Γ, (p c).1
  let B := ∑ c : Γ, (p c).2
  have hV' (c : Γ) (hc : 0 < V.disc.pmf c) : BoundedCompactPdf (V.cond c) M B :=
    ((hp c).2.2 hc).mono
      (Finset.single_le_sum (fun j _ => (hp j).1) (Finset.mem_univ c))
      (Finset.single_le_sum (fun j _ => (hp j).2.1) (Finset.mem_univ c))
  obtain ⟨R, hR⟩ := V.boundedCompactPdf_convPow hV' k hk
  intro c hc
  exact ⟨(hR c hc).hasFiniteSecondMoment, (hR c hc).hasFiniteDiffEntropy⟩

/-- The entropy of a regular hybrid law also equals the integral of the
negative density times its logarithm against Lebesgue times counting measure. -/
theorem HybridLaw.mixedEntropy_eq_jointPdf (V : HybridLaw Γ) (hV : V.IsRegular) :
    V.mixedEntropy = ∑ c : Γ, ∫ y : ℝ, Real.negMulLog (V.jointPdf y c) := by
  unfold HybridLaw.mixedEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  let f := V.cond c
  let p := V.disc.pmf c
  let g (y : ℝ) := f.pdf (fun _ => y)
  change entTerm p + p * diffEntropy f = ∫ y : ℝ, Real.negMulLog (p * g y)
  by_cases hp : 0 < p
  · have hg : Integrable g volume := density_pdf_integrable_fin1 f
    have hg_one : ∫ y : ℝ, g y = 1 := by
      rw [← integral_fin1_eq g]
      exact (integral_congr_ae (Eventually.of_forall fun x => density_pdf_at_fin1 f x)).trans
        f.integral_one
    have hterm (x : Fin 1 → ℝ) : Real.negMulLog (g (x 0)) = entTerm (f.pdf x) := by
      change Real.negMulLog (f.pdf (fun _ => x 0)) = _
      rw [density_pdf_at_fin1, entTerm_eq_negMulLog (f.nonneg x)]
    have hlog : Integrable (fun y : ℝ => Real.negMulLog (g y)) volume :=
      (integrable_fin1_iff _).mp
        ((hV c hp).2.congr (Eventually.of_forall fun x => (hterm x).symm))
    have hlog_eq : (∫ y : ℝ, Real.negMulLog (g y)) = diffEntropy f := by
      rw [← integral_fin1_eq (fun y : ℝ => Real.negMulLog (g y))]
      exact integral_congr_ae (Eventually.of_forall hterm)
    simp_rw [Real.negMulLog_mul]
    rw [integral_add (hg.mul_const _) (hlog.const_mul _), integral_mul_const, integral_const_mul,
      hg_one, one_mul, hlog_eq, entTerm_eq_negMulLog hp.le]
  · have hp₀ : p = 0 := le_antisymm (not_lt.mp hp) (V.disc.nonneg c)
    simp [hp₀, entTerm_zero]

/-- Hybrid entropy monotonicity under the bounded compact-support assumptions
of Proposition 1. -/
theorem hybrid_entropy_monotonicity_boundedCompact (V : HybridLaw Γ)
    (hV : ∀ c, 0 < V.disc.pmf c → ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ BoundedCompactPdf (V.cond c) M B)
    {n : ℕ} (hn : 1 ≤ n) :
    bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy) ≤
      (V.convPow (n + 1)).mixedEntropy - (V.convPow n).mixedEntropy ∧
    bSeq n ≤ bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy) := by
  refine ⟨(hybrid_entropy_monotonicity V (V.convPow_isRegular_of_boundedCompact hV) hn).1, ?_⟩
  let toPMF (P : ProbDist Γ) : GroupPMF Γ :=
    { pmf := P.pmf
      nonneg := P.nonneg
      summable := (hasSum_fintype _).summable
      tsum_one := by rw [tsum_fintype]; exact P.sum_one }
  have hEnt (P : ProbDist Γ) : (toPMF P).entropy = ∑ c : Γ, entTerm (P.pmf c) := by
    unfold GroupPMF.entropy
    rw [tsum_fintype]
  have hConv : toPMF (probDistConv (V.convPow n).disc V.disc) =
      (toPMF (V.convPow n).disc).conv (toPMF V.disc) := by
    ext c
    rw [conv_pmf_eq, tsum_fintype]
    rfl
  have hsucc : (V.convPow (n + 1)).disc = probDistConv (V.convPow n).disc V.disc := by
    cases n with
    | zero => omega
    | succ n => rfl
  have hmono : (V.convPow n).discEntropy ≤ (V.convPow (n + 1)).discEntropy := by
    unfold HybridLaw.discEntropy
    rw [hsucc, ← hEnt, ← hEnt, hConv]
    exact entropy_conv_ge_left _ _ (hasSum_fintype _).summable (hasSum_fintype _).summable
  exact le_add_of_nonneg_right (sub_nonneg.mpr hmono)

run_cmd do
  for result in #[``HybridLaw.convPow_isRegular_of_boundedCompact,
      ``boundedCompactPdf_iff_compact_support, ``HybridLaw.mixedEntropy_eq_jointPdf,
      ``hybrid_entropy_monotonicity_boundedCompact] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
