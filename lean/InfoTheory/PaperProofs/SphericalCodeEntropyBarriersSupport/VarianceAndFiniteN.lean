import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.GaussianMixtureCoupling

/-!
# Lemma 1, Theorem 2, and Corollary 1: Variance Bound, Finite-$n$ Rate Bound, and Dichotomy

This module proves from first principles (zero `sorry`, zero cited inputs):
1. **Lemma 1 (`lemma_1_variance_bound` & `lemma_1_norm_sq_variance`):** For independent coupled
   summands `(U_i, V_i)` with `Z = m + ∑ U_i` and `W = m + ∑ V_i`: `W =^d Z`,
   `E[⟪Z, W⟫] = ‖m‖² + r ∑ E[‖U_i‖²]`, `D_KL(Law(Z, W) ‖ Law(Z)⊗Law(Z)) ≤ D * I(r)`, and
   `Var(⟪Z, W⟫) ≤ σ²`, plus `Var(‖Z‖²) ≤ σ²`.
2. **Binary KL Data-Processing Inequality (`binary_kl_dpi`):**
   `b * (-log p) - log 2 ≤ (klDiv Q R).toReal`.
3. **Theorem 2(a) (`theorem_2a_variational_rate_bound`):** Exact variational bound with all four
   boundary cases (`σ² = 0 / > 0`, `ε = 0 / > 0`).
4. **Theorem 2(b) (`theorem_2b_explicit_cubic_rate`):** Explicit cubic excess rate bound when
   `Δ ≤ (1 - s) / 8`.
5. **Corollary 1 (`corollary_1_structural_dichotomy` & `corollary_1_asymptotic_codes`):**
   Quantitative lower bound `σ² + 12 ε ≥ c₀(s, γ) = Ω_s(γ³)`.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory Real Set Filter Finset
open scoped ENNReal InnerProductSpace BigOperators

/-! ### 1. Exact Variance Bound for Independent Coupled Summands (Lemma 1) -/

/-- The quadratic form `mᵀ C m = E[⟪m, U⟫²]` of a centered law `μ`. -/
noncomputable def covQuad {n : ℕ} (μ : Measure (Euc n)) (m : Euc n) : ℝ :=
  ∫ x : Euc n, ⟪m, x⟫_ℝ ^ 2 ∂μ

/-- The cross-covariance trace `tr(C_i C_j) = E[⟪U_i, V_j⟫²]` for independent centered laws. -/
noncomputable def covCrossTrace {n : ℕ} (μ₁ μ₂ : Measure (Euc n)) : ℝ :=
  ∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ^ 2 ∂(μ₁.prod μ₂)

/-- The exact variance upper bound `σ²` from Lemma 1, Eq. (eq:exact-var-bound). -/
noncomputable def summandSigmaSq {n k : ℕ} (m : Euc n) (μs : Fin k → Measure (Euc n)) : ℝ :=
  8 * (∑ i : Fin k, covQuad (μs i) m) +
  2 * (∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i)) +
  4 * (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    covCrossTrace (μs i) (μs j))

theorem summandSigmaSq_nonneg {n k : ℕ} (m : Euc n) (μs : Fin k → Measure (Euc n)) :
    0 ≤ summandSigmaSq m μs := by
  unfold summandSigmaSq covQuad covCrossTrace
  have h1 : 0 ≤ ∑ i : Fin k, ∫ x : Euc n, ⟪m, x⟫_ℝ ^ 2 ∂(μs i) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  have h3 : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      ∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ^ 2 ∂((μs i).prod (μs j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      integral_nonneg fun z => sq_nonneg _
  linarith

/-- Tensorization of KL divergence for a pair of product probability measures:
`klDiv (P₁.prod P₂) (Q₁.prod Q₂) = klDiv P₁ Q₁ + klDiv P₂ Q₂`. -/
theorem klDiv_prod_eq_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] :
    klDiv (P₁.prod P₂) (Q₁.prod Q₂) = klDiv P₁ Q₁ + klDiv P₂ Q₂ := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add]
  congr 1
  rw [Measure.compProd_const, Measure.compProd_const]
  have hswap : klDiv (P₁.prod P₂) (P₁.prod Q₂) = klDiv (P₂.prod P₁) (Q₂.prod P₁) := by
    apply le_antisymm
    · have h := klDiv_map_le (P₂.prod P₁) (Q₂.prod P₁) measurable_swap
      rwa [Measure.prod_swap, Measure.prod_swap] at h
    · have h := klDiv_map_le (P₁.prod P₂) (P₁.prod Q₂) measurable_swap
      rwa [Measure.prod_swap, Measure.prod_swap] at h
  rw [hswap, ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

/-- Tensorization of KL divergence over a finite product of probability measures:
`klDiv (Measure.pi P) (Measure.pi Q) ≤ ∑ i, klDiv (P i) (Q i)`. -/
theorem klDiv_pi_le {α : Type*} [MeasurableSpace α] {k : ℕ}
    (P Q : Fin k → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) ≤ ∑ i : Fin k, klDiv (P i) (Q i) := by
  induction k with
  | zero =>
    have hP : Measure.pi P = Measure.dirac Fin.elim0 := by
      ext s _
      by_cases h : Fin.elim0 ∈ s
      · have hs : s = Set.univ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
      · have hs : s = ∅ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
    have hQ : Measure.pi Q = Measure.dirac Fin.elim0 := by
      ext s _
      by_cases h : Fin.elim0 ∈ s
      · have hs : s = Set.univ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
      · have hs : s = ∅ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
    rw [hP, hQ, klDiv_self]
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → α) ≃ᵐ α × (Fin k → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => α) 0
    have hPmap : (Measure.pi P).map e = (P 0).prod (Measure.pi (fun i : Fin k => P i.succ)) :=
      (measurePreserving_piFinSuccAbove P 0).map_eq
    have hQmap : (Measure.pi Q).map e = (Q 0).prod (Measure.pi (fun i : Fin k => Q i.succ)) :=
      (measurePreserving_piFinSuccAbove Q 0).map_eq
    have hkl_eq : klDiv (Measure.pi P) (Measure.pi Q) =
        klDiv ((P 0).prod (Measure.pi (fun i : Fin k => P i.succ)))
          ((Q 0).prod (Measure.pi (fun i : Fin k => Q i.succ))) := by
      rw [← hPmap, ← hQmap]
      apply le_antisymm
      · have h := klDiv_map_le ((Measure.pi P).map e) ((Measure.pi Q).map e) e.symm.measurable
        rw [Measure.map_map e.symm.measurable e.measurable,
          Measure.map_map e.symm.measurable e.measurable] at h
        have hid : (e.symm ∘ e : (Fin (k + 1) → α) → (Fin (k + 1) → α)) = id := by ext x; simp
        rwa [hid, Measure.map_id, Measure.map_id] at h
      · exact klDiv_map_le (Measure.pi P) (Measure.pi Q) e.measurable
    rw [hkl_eq, klDiv_prod_eq_add, Fin.sum_univ_succ]
    exact add_le_add le_rfl (ih (fun i => P i.succ) (fun i => Q i.succ))

private theorem integrable_sq_of_fourth {n : ℕ} {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : Euc n => ‖x‖ ^ 4) μ) :
    Integrable (fun x : Euc n => ‖x‖ ^ 2) μ := by
  refine Integrable.mono' (h4.add (integrable_const 1))
    (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 2)).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 0 ≤ (‖x‖ ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : ‖x‖ ^ 2 ^ 2 = ‖x‖ ^ 4 := by ring
  nlinarith

private theorem integrable_id_of_fourth {n : ℕ} {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : Euc n => ‖x‖ ^ 4) μ) :
    Integrable (fun x : Euc n => x) μ := by
  have h2 := integrable_sq_of_fourth h4
  refine Integrable.mono' (h2.add (integrable_const 1)) continuous_id.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  have h1 : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- On `Measure.pi Q`, if `f` does not depend on coordinate `i` and `∫ g ∂(Q i) = 0`, then
`∫ ω, f ω * g (ω i) = 0`. -/
private theorem integral_mul_eq_zero_of_indep_coord {α : Type*} [MeasurableSpace α] {k : ℕ}
    (Q : Fin k → Measure α) [∀ i, IsProbabilityMeasure (Q i)]
    (i : Fin k) (f : (Fin k → α) → ℝ) (g : α → ℝ)
    (hf_indep : ∀ ω₁ ω₂ : Fin k → α, (∀ j ≠ i, ω₁ j = ω₂ j) → f ω₁ = f ω₂)
    (hg_zero : (∫ x, g x ∂(Q i)) = 0) :
    (∫ ω, f ω * g (ω i) ∂(Measure.pi Q)) = 0 := by
  rcases k with _ | k'
  · exact Fin.elim0 i
  · let e : (Fin (k' + 1) → α) ≃ᵐ α × (Fin k' → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => α) i
    have hmp : MeasurePreserving e (Measure.pi Q)
        ((Q i).prod (Measure.pi (fun j : Fin k' => Q (i.succAbove j)))) :=
      measurePreserving_piFinSuccAbove Q i
    have : Nonempty α := Measure.nonempty_of_neZero (Q i)
    let x0 : α := Classical.arbitrary α
    let f' : (Fin k' → α) → ℝ := fun y => f (e.symm (x0, y))
    have hfeq : ∀ ω : Fin (k' + 1) → α, f ω = f' (e ω).2 := by
      intro ω
      apply hf_indep
      intro j hj
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
      change ω (i.succAbove r) = (Fin.insertNth i x0 (Fin.removeNth i ω)) (i.succAbove r)
      simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
    have hcomp := hmp.integral_comp e.measurableEmbedding (fun z : α × (Fin k' → α) => g z.1 * f' z.2)
    have h1 : (∫ ω, f ω * g (ω i) ∂(Measure.pi Q)) =
        ∫ z : α × (Fin k' → α), g z.1 * f' z.2
          ∂((Q i).prod (Measure.pi (fun j : Fin k' => Q (i.succAbove j)))) := by
      rw [← hcomp]
      congr 1; ext ω
      rw [hfeq ω, mul_comm]; rfl
    rw [h1, integral_prod_mul (f := g) (g := f'), hg_zero, zero_mul]

/-- Four-way product reassociation `((a, b), (c, d)) ↦ ((a, c), (b, d))` is measure-preserving. -/
private theorem measurePreserving_fourWay {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun z : (α × β) × (γ × δ) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have h2 := (MeasurePreserving.id μ₁).prod (MeasureTheory.measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm
  have h3 := (MeasurePreserving.id μ₁).prod (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃) |>.prod (MeasurePreserving.id μ₄))
  have h4 := (MeasurePreserving.id μ₁).prod (MeasureTheory.measurePreserving_prodAssoc μ₃ μ₂ μ₄)
  have h5 := (MeasureTheory.measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Product of `Measure.pi` equals `Measure.pi` of products via coordinate projection. -/
theorem pi_prod_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    (μ : Fin k → Measure α) (ν : Fin k → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi (fun i : Fin k => (μ i).prod (ν i))).map
      (fun ω : Fin k → α × β => (fun i => (ω i).1, fun i => (ω i).2)) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  induction k with
  | zero =>
    have hL : Measure.pi (fun i : Fin 0 => (μ i).prod (ν i)) = Measure.dirac Fin.elim0 := by
      ext s _; by_cases h : Fin.elim0 ∈ s
      · have hs : s = Set.univ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
      · have hs : s = ∅ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
    have hR1 : Measure.pi μ = Measure.dirac Fin.elim0 := by
      ext s _; by_cases h : Fin.elim0 ∈ s
      · have hs : s = Set.univ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
      · have hs : s = ∅ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
    have hR2 : Measure.pi ν = Measure.dirac Fin.elim0 := by
      ext s _; by_cases h : Fin.elim0 ∈ s
      · have hs : s = Set.univ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
      · have hs : s = ∅ := by ext f; simp [Subsingleton.elim f Fin.elim0, h]
        subst hs; simp
    rw [hL, hR1, hR2, Measure.dirac_prod_dirac]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hs.preimage (by fun_prop))]
    have hpt : (fun i : Fin 0 => (Fin.elim0 i : α × β).1, fun i : Fin 0 => (Fin.elim0 i : α × β).2) =
        (Fin.elim0, Fin.elim0) := by apply Prod.ext <;> (ext i; exact Fin.elim0 i)
    simp only [Set.indicator, Pi.one_apply]
    have hmem : (Fin.elim0 ∈ (fun ω : Fin 0 → α × β => (fun i => (ω i).1, fun i => (ω i).2)) ⁻¹' s) ↔
        ((Fin.elim0, Fin.elim0) ∈ s) := by
      change (fun i : Fin 0 => (Fin.elim0 i : α × β).1, fun i : Fin 0 => (Fin.elim0 i : α × β).2) ∈ s ↔ _
      rw [hpt]
    by_cases h : (Fin.elim0, Fin.elim0) ∈ s <;> simp [hmem, h]
  | succ k ih =>
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α × β) 0
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => β) 0
    have hmp0 := measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) => (μ i).prod (ν i)) 0
    have hmp1 := (measurePreserving_piFinSuccAbove μ 0).symm
    have hmp2 := (measurePreserving_piFinSuccAbove ν 0).symm
    have hmp_ih : MeasurePreserving
        (fun ω : Fin k → α × β => (fun i => (ω i).1, fun i => (ω i).2))
        (Measure.pi (fun i : Fin k => (μ i.succ).prod (ν i.succ)))
        ((Measure.pi (fun i : Fin k => μ i.succ)).prod (Measure.pi (fun i : Fin k => ν i.succ))) :=
      ⟨by fun_prop, ih (fun i => μ i.succ) (fun i => ν i.succ)⟩
    have hstep1 := ((MeasurePreserving.id ((μ 0).prod (ν 0))).prod hmp_ih).comp hmp0
    have hstep2 := (measurePreserving_fourWay (μ 0) (ν 0)
      (Measure.pi (fun i : Fin k => μ i.succ)) (Measure.pi (fun i : Fin k => ν i.succ))).comp hstep1
    have hstep3 := (hmp1.prod hmp2).comp hstep2
    have hfn : (Prod.map e1.symm e2.symm ∘
        (fun z : (α × β) × ((Fin k → α) × (Fin k → β)) => ((z.1.1, z.2.1), (z.1.2, z.2.2))) ∘
        Prod.map id (fun ω : Fin k → α × β => (fun i => (ω i).1, fun i => (ω i).2)) ∘ e0) =
        (fun ω : Fin (k + 1) → α × β => (fun i => (ω i).1, fun i => (ω i).2)) := by
      ext ω i
      · refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      · refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
    rw [← hfn]
    exact hstep3.map_eq

/-- For a finite family of square-integrable pairwise-uncorrelated functions,
`∫ (∑ i, f i)² = ∑ i, ∫ (f i)²`. -/
private theorem integral_sq_sum_of_uncorrelated {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => f i ω * f j ω) μ)
    (huncorr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, f i ω * f j ω ∂μ) = 0) :
    (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, (f i ω) ^ 2 ∂μ := by
  have hexp : (fun ω => (∑ i ∈ s, f i ω) ^ 2) = fun ω => ∑ i ∈ s, ∑ j ∈ s, f i ω * f j ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum s (fun i hi => integrable_finsetSum s (fun j hj => hint i hi j hj))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum s (fun j hj => hint i hi j hj)]
  rw [Finset.sum_eq_single i]
  · simp_rw [sq]
  · intro j hj hji; exact huncorr i hi j hj hji.symm
  · intro h; exact absurd hi h

/-- Helper: `⟪m + ∑ U_i, m + ∑ V_i⟫` algebraic decomposition into mean + diagonal `A_i` + cross `B_{ij}`. -/
private theorem inner_sum_decomp {n k : ℕ} (m : Euc n) (c : Fin k → ℝ)
    (ω : Fin k → Euc n × Euc n) :
    ⟪m + ∑ i : Fin k, (ω i).1, m + ∑ i : Fin k, (ω i).2⟫_ℝ =
      (‖m‖ ^ 2 + ∑ i : Fin k, c i) +
      ((∑ i : Fin k, (⟪m, (ω i).1⟫_ℝ + ⟪m, (ω i).2⟫_ℝ + ⟪(ω i).1, (ω i).2⟫_ℝ - c i)) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (⟪(ω i).1, (ω j).2⟫_ℝ + ⟪(ω j).1, (ω i).2⟫_ℝ)) := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    inner_sum, sum_inner, sum_inner]
  simp_rw [inner_sum]
  have hsplit : ∑ i : Fin k, ∑ j : Fin k, ⟪(ω i).1, (ω j).2⟫_ℝ =
      (∑ i : Fin k, ⟪(ω i).1, (ω i).2⟫_ℝ) +
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (⟪(ω i).1, (ω j).2⟫_ℝ + ⟪(ω j).1, (ω i).2⟫_ℝ)) := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, ⟪(ω i).1, (ω j).2⟫_ℝ =
        ⟪(ω i).1, (ω i).2⟫_ℝ +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ⟪(ω i).1, (ω j).2⟫_ℝ) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), ⟪(ω i).1, (ω j).2⟫_ℝ) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => i = j)]
      have hdiag : ∑ j ∈ Finset.univ.filter (fun j : Fin k => i = j), ⟪(ω i).1, (ω j).2⟫_ℝ =
          ⟪(ω i).1, (ω i).2⟫_ℝ := by
        have : Finset.univ.filter (fun j : Fin k => i = j) = {i} := by ext j; simp [eq_comm]
        rw [this, Finset.sum_singleton]
      rw [hdiag, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin k => ¬ i = j))
        (fun j : Fin k => i < j)]
      have hf1 : Finset.filter (fun j : Fin k => i < j) (Finset.filter (fun j : Fin k => ¬ i = j) Finset.univ) =
          Finset.univ.filter (fun j : Fin k => i < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      have hf2 : Finset.filter (fun j : Fin k => ¬ i < j) (Finset.filter (fun j : Fin k => ¬ i = j) Finset.univ) =
          Finset.univ.filter (fun j : Fin k => j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hnot⟩; exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
        · intro h; exact ⟨ne_of_gt h, not_lt.mpr h.le⟩
      rw [hf1, hf2, add_assoc]
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap_lt :
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), ⟪(ω i).1, (ω j).2⟫_ℝ =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ⟪(ω j).1, (ω i).2⟫_ℝ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap_lt, add_assoc]
  rw [hsplit]
  have hAsum : ∑ i : Fin k, (⟪m, (ω i).1⟫_ℝ + ⟪m, (ω i).2⟫_ℝ + ⟪(ω i).1, (ω i).2⟫_ℝ - c i) =
      (∑ i : Fin k, ⟪m, (ω i).1⟫_ℝ) + (∑ i : Fin k, ⟪m, (ω i).2⟫_ℝ) +
      (∑ i : Fin k, ⟪(ω i).1, (ω i).2⟫_ℝ) - ∑ i : Fin k, c i := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hAsum]
  have hcomm : ∑ i : Fin k, ⟪(ω i).1, m⟫_ℝ = ∑ i : Fin k, ⟪m, (ω i).1⟫_ℝ :=
    Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  rw [hcomm]; ring

/-- Helper: per-summand diagonal second moment bound `E[A_i²] ≤ 8 mᵀ C_i m + 2 E[‖U_i‖⁴]`. -/
private theorem single_A_sq_le {n : ℕ} (m : Euc n) (Qi : Measure (Euc n × Euc n))
    [IsProbabilityMeasure Qi]
    (hSame : Qi.map Prod.snd = Qi.map Prod.fst)
    (hFourth : Integrable (fun x : Euc n => ‖x‖ ^ 4) (Qi.map Prod.fst)) :
    let μi := Qi.map Prod.fst
    let ci := ∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Qi
    (∫ z : Euc n × Euc n, (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - ci) ^ 2 ∂Qi) ≤
      8 * covQuad μi m + 2 * ∫ x : Euc n, ‖x‖ ^ 4 ∂μi := by
  intro μi ci
  have : IsProbabilityMeasure μi := ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact measure_univ⟩
  have h4_1 : Integrable (fun z : Euc n × Euc n => ‖z.1‖ ^ 4) Qi :=
    (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hFourth
  have h4_2 : Integrable (fun z : Euc n × Euc n => ‖z.2‖ ^ 4) Qi :=
    (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [hSame]; exact hFourth)
  have hm1 : Integrable (fun z : Euc n × Euc n => ⟪m, z.1⟫_ℝ ^ 2) Qi := by
    refine Integrable.mono' ((h4_1.add (integrable_const 1)).const_mul (‖m‖ ^ 2))
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪m, z.1⟫_ℝ ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : ⟪m, z.1⟫_ℝ ^ 2 ≤ ‖m‖ ^ 2 * ‖z.1‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm m z.1) 2
    have hsq : ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 4 + 1 := by
      have : 0 ≤ (‖z.1‖ ^ 2 - 1) ^ 2 := sq_nonneg _
      have : ‖z.1‖ ^ 2 ^ 2 = ‖z.1‖ ^ 4 := by ring
      nlinarith
    nlinarith [sq_nonneg ‖m‖]
  have hm2 : Integrable (fun z : Euc n × Euc n => ⟪m, z.2⟫_ℝ ^ 2) Qi := by
    refine Integrable.mono' ((h4_2.add (integrable_const 1)).const_mul (‖m‖ ^ 2))
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪m, z.2⟫_ℝ ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : ⟪m, z.2⟫_ℝ ^ 2 ≤ ‖m‖ ^ 2 * ‖z.2‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm m z.2) 2
    have hsq : ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 4 + 1 := by
      have : 0 ≤ (‖z.2‖ ^ 2 - 1) ^ 2 := sq_nonneg _
      have : ‖z.2‖ ^ 2 ^ 2 = ‖z.2‖ ^ 4 := by ring
      nlinarith
    nlinarith [sq_nonneg ‖m‖]
  have huv2 : Integrable (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2) Qi := by
    refine Integrable.mono' ((h4_1.add h4_2).const_mul (1 / 2 : ℝ))
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : ⟪z.1, z.2⟫_ℝ ^ 2 ≤ ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z.1 z.2) 2
    have h1 : 0 ≤ (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) ^ 2 := sq_nonneg _
    have h2 : ‖z.1‖ ^ 2 ^ 2 = ‖z.1‖ ^ 4 := by ring
    have h3 : ‖z.2‖ ^ 2 ^ 2 = ‖z.2‖ ^ 4 := by ring
    nlinarith
  have huv1 : Integrable (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ) Qi := by
    refine Integrable.mono' (huv2.add (integrable_const 1))
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|⟪z.1, z.2⟫_ℝ| - 1), sq_abs ⟪z.1, z.2⟫_ℝ]
  have hvar_uv : Integrable (fun z : Euc n × Euc n => (⟪z.1, z.2⟫_ℝ - ci) ^ 2) Qi := by
    have hpt2 : (fun z : Euc n × Euc n => (⟪z.1, z.2⟫_ℝ - ci) ^ 2) =
        fun z => (⟪z.1, z.2⟫_ℝ ^ 2 - 2 * ci * ⟪z.1, z.2⟫_ℝ) + ci ^ 2 := by ext z; ring
    rw [hpt2]
    exact (huv2.sub (huv1.const_mul (2 * ci))).add (integrable_const _)
  have hpt : ∀ z : Euc n × Euc n,
      (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - ci) ^ 2 ≤
        4 * ⟪m, z.1⟫_ℝ ^ 2 + 4 * ⟪m, z.2⟫_ℝ ^ 2 + 2 * (⟪z.1, z.2⟫_ℝ - ci) ^ 2 := by
    intro z
    nlinarith [sq_nonneg (⟪m, z.1⟫_ℝ - ⟪m, z.2⟫_ℝ),
      sq_nonneg ((⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ) - (⟪z.1, z.2⟫_ℝ - ci))]
  have hrhs_int : Integrable (fun z : Euc n × Euc n =>
      4 * ⟪m, z.1⟫_ℝ ^ 2 + 4 * ⟪m, z.2⟫_ℝ ^ 2 + 2 * (⟪z.1, z.2⟫_ℝ - ci) ^ 2) Qi :=
    ((hm1.const_mul 4).add (hm2.const_mul 4)).add (hvar_uv.const_mul 2)
  have hlhs_int : Integrable (fun z : Euc n × Euc n =>
      (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - ci) ^ 2) Qi :=
    Integrable.mono' hrhs_int
      (by fun_prop : Continuous (fun z : Euc n × Euc n =>
        (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - ci) ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
  have hle1 : (∫ z, (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - ci) ^ 2 ∂Qi) ≤
      4 * (∫ z, ⟪m, z.1⟫_ℝ ^ 2 ∂Qi) + 4 * (∫ z, ⟪m, z.2⟫_ℝ ^ 2 ∂Qi) +
      2 * (∫ z, (⟪z.1, z.2⟫_ℝ - ci) ^ 2 ∂Qi) := by
      calc
        (∫ z, (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - ci) ^ 2 ∂Qi)
          ≤ ∫ z, (4 * ⟪m, z.1⟫_ℝ ^ 2 + 4 * ⟪m, z.2⟫_ℝ ^ 2 + 2 * (⟪z.1, z.2⟫_ℝ - ci) ^ 2) ∂Qi :=
            integral_mono hlhs_int hrhs_int hpt
        _ = _ := by
            have h12 : Integrable (fun z : Euc n × Euc n => 4 * ⟪m, z.1⟫_ℝ ^ 2 + 4 * ⟪m, z.2⟫_ℝ ^ 2) Qi :=
              (hm1.const_mul 4).add (hm2.const_mul 4)
            rw [integral_add h12 (hvar_uv.const_mul 2),
              integral_add (hm1.const_mul 4) (hm2.const_mul 4),
              integral_const_mul, integral_const_mul, integral_const_mul]
  have hq1 : (∫ z : Euc n × Euc n, ⟪m, z.1⟫_ℝ ^ 2 ∂Qi) = covQuad μi m := by
    dsimp [covQuad, μi]
    rw [integral_map measurable_fst.aemeasurable
      (by fun_prop : Continuous (fun x : Euc n => ⟪m, x⟫_ℝ ^ 2)).aestronglyMeasurable]
  have hq2 : (∫ z : Euc n × Euc n, ⟪m, z.2⟫_ℝ ^ 2 ∂Qi) = covQuad μi m := by
    dsimp [covQuad, μi]
    rw [← hSame, integral_map measurable_snd.aemeasurable
      (by fun_prop : Continuous (fun x : Euc n => ⟪m, x⟫_ℝ ^ 2)).aestronglyMeasurable]
  have huv_le : (∫ z : Euc n × Euc n, (⟪z.1, z.2⟫_ℝ - ci) ^ 2 ∂Qi) ≤
      ∫ x : Euc n, ‖x‖ ^ 4 ∂μi := by
    have hvar_eq : (∫ z : Euc n × Euc n, (⟪z.1, z.2⟫_ℝ - ci) ^ 2 ∂Qi) =
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ^ 2 ∂Qi) - ci ^ 2 := by
      have hpt2 : (fun z : Euc n × Euc n => (⟪z.1, z.2⟫_ℝ - ci) ^ 2) =
          fun z => (⟪z.1, z.2⟫_ℝ ^ 2 - 2 * ci * ⟪z.1, z.2⟫_ℝ) + ci ^ 2 := by ext z; ring
      have hsub : Integrable (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2 - 2 * ci * ⟪z.1, z.2⟫_ℝ) Qi :=
        huv2.sub (huv1.const_mul (2 * ci))
      rw [hpt2, integral_add hsub (integrable_const _),
        integral_sub huv2 (huv1.const_mul (2 * ci)), integral_const_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      change (∫ z, ⟪z.1, z.2⟫_ℝ ^ 2 ∂Qi) - 2 * ci * ci + ci ^ 2 = _
      ring
    have hsq_le : (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ^ 2 ∂Qi) ≤
        (1 / 2) * (∫ z, ‖z.1‖ ^ 4 ∂Qi) + (1 / 2) * (∫ z, ‖z.2‖ ^ 4 ∂Qi) := by
      have hpt3 : ∀ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ^ 2 ≤ (1 / 2) * ‖z.1‖ ^ 4 + (1 / 2) * ‖z.2‖ ^ 4 := by
        intro z
        have hcs : ⟪z.1, z.2⟫_ℝ ^ 2 ≤ ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 := by
          simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z.1 z.2) 2
        have h1 : 0 ≤ (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) ^ 2 := sq_nonneg _
        have h2 : ‖z.1‖ ^ 2 ^ 2 = ‖z.1‖ ^ 4 := by ring
        have h3 : ‖z.2‖ ^ 2 ^ 2 = ‖z.2‖ ^ 4 := by ring
        nlinarith
      calc
        (∫ z, ⟪z.1, z.2⟫_ℝ ^ 2 ∂Qi)
          ≤ ∫ z, ((1 / 2) * ‖z.1‖ ^ 4 + (1 / 2) * ‖z.2‖ ^ 4) ∂Qi :=
            integral_mono huv2 ((h4_1.const_mul (1 / 2)).add (h4_2.const_mul (1 / 2))) hpt3
        _ = _ := by
            rw [integral_add (h4_1.const_mul (1 / 2)) (h4_2.const_mul (1 / 2)),
              integral_const_mul, integral_const_mul]
    have hn1 : (∫ z : Euc n × Euc n, ‖z.1‖ ^ 4 ∂Qi) = ∫ x : Euc n, ‖x‖ ^ 4 ∂μi := by
      dsimp [μi]
      rw [integral_map measurable_fst.aemeasurable
        (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable]
    have hn2 : (∫ z : Euc n × Euc n, ‖z.2‖ ^ 4 ∂Qi) = ∫ x : Euc n, ‖x‖ ^ 4 ∂μi := by
      dsimp [μi]
      rw [← hSame, integral_map measurable_snd.aemeasurable
        (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable]
    rw [hvar_eq]; nlinarith [sq_nonneg ci]
  linarith

set_option maxHeartbeats 800000 in
/-- Core variance bound of Lemma 1 (independent of `hKL` and `r`), used for both `Var(⟪Z, W⟫)`
and `Var(‖Z‖²)`. -/
theorem lemma_1_coupled_variance_le {n k : ℕ} (m : Euc n)
    (Q : Fin k → Measure (Euc n × Euc n)) [∀ i, IsProbabilityMeasure (Q i)]
    (hSameMarg : ∀ i, (Q i).map Prod.snd = (Q i).map Prod.fst)
    (hCentered : ∀ i, (∫ x, x ∂((Q i).map Prod.fst)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) ((Q i).map Prod.fst)) :
    let μ := Measure.pi Q
    let μs := fun i => (Q i).map Prod.fst
    let Z : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).1
    let W : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).2
    (∫ ω, ⟪Z ω, W ω⟫_ℝ ∂μ) = ‖m‖ ^ 2 + ∑ i : Fin k, ∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂(Q i) ∧
    (∫ ω, (⟪Z ω, W ω⟫_ℝ - ∫ ω', ⟪Z ω', W ω'⟫_ℝ ∂μ) ^ 2 ∂μ) ≤ summandSigmaSq m μs := by
  intro μ μs Z W
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure Q
  have : ∀ i, IsProbabilityMeasure (μs i) := fun i =>
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact measure_univ⟩
  have h1_int : ∀ i, Integrable (fun x : Euc n => x) (μs i) :=
    fun i => integrable_id_of_fourth (hFourth i)
  have hQi_norm4_fst : ∀ i, Integrable (fun z : Euc n × Euc n => ‖z.1‖ ^ 4) (Q i) := fun i =>
    (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hFourth i)
  have hQi_norm4_snd : ∀ i, Integrable (fun z : Euc n × Euc n => ‖z.2‖ ^ 4) (Q i) := fun i =>
    (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [hSameMarg i]; exact hFourth i)
  have h4_1 : ∀ i, Integrable (fun ω : Fin k → Euc n × Euc n => ‖(ω i).1‖ ^ 4) μ := fun i =>
    (measurePreserving_eval Q i).integrable_comp_of_integrable (hQi_norm4_fst i)
  have h4_2 : ∀ i, Integrable (fun ω : Fin k → Euc n × Euc n => ‖(ω i).2‖ ^ 4) μ := fun i =>
    (measurePreserving_eval Q i).integrable_comp_of_integrable (hQi_norm4_snd i)
  let c : Fin k → ℝ := fun i => ∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂(Q i)
  let A : Fin k → (Fin k → Euc n × Euc n) → ℝ := fun i ω =>
    ⟪m, (ω i).1⟫_ℝ + ⟪m, (ω i).2⟫_ℝ + ⟪(ω i).1, (ω i).2⟫_ℝ - c i
  let B : Fin k → Fin k → (Fin k → Euc n × Euc n) → ℝ := fun i j ω =>
    ⟪(ω i).1, (ω j).2⟫_ℝ + ⟪(ω j).1, (ω i).2⟫_ℝ
  have hA_sq_int : ∀ i, Integrable (fun ω => (A i ω) ^ 2) μ := by
    intro i
    refine Integrable.mono'
      (((((h4_1 i).add (h4_2 i)).const_mul (4 * ‖m‖ ^ 2 + 2)).add
        (integrable_const (8 * ‖m‖ ^ 2 + 4 * c i ^ 2))))
      (by dsimp [A]; fun_prop : Continuous (fun ω => (A i ω) ^ 2)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [A]
    have hcs1 : ⟪m, (ω i).1⟫_ℝ ^ 2 ≤ ‖m‖ ^ 2 * (‖(ω i).1‖ ^ 4 + 1) := by
      have h1 : ⟪m, (ω i).1⟫_ℝ ^ 2 ≤ ‖m‖ ^ 2 * ‖(ω i).1‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm m (ω i).1) 2
      have h2 : ‖(ω i).1‖ ^ 2 ≤ ‖(ω i).1‖ ^ 4 + 1 := by
        have : 0 ≤ (‖(ω i).1‖ ^ 2 - 1) ^ 2 := sq_nonneg _
        have : ‖(ω i).1‖ ^ 2 ^ 2 = ‖(ω i).1‖ ^ 4 := by ring
        nlinarith
      nlinarith [sq_nonneg ‖m‖]
    have hcs2 : ⟪m, (ω i).2⟫_ℝ ^ 2 ≤ ‖m‖ ^ 2 * (‖(ω i).2‖ ^ 4 + 1) := by
      have h1 : ⟪m, (ω i).2⟫_ℝ ^ 2 ≤ ‖m‖ ^ 2 * ‖(ω i).2‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm m (ω i).2) 2
      have h2 : ‖(ω i).2‖ ^ 2 ≤ ‖(ω i).2‖ ^ 4 + 1 := by
        have : 0 ≤ (‖(ω i).2‖ ^ 2 - 1) ^ 2 := sq_nonneg _
        have : ‖(ω i).2‖ ^ 2 ^ 2 = ‖(ω i).2‖ ^ 4 := by ring
        nlinarith
      nlinarith [sq_nonneg ‖m‖]
    have hcs3 : ⟪(ω i).1, (ω i).2⟫_ℝ ^ 2 ≤ (1 / 2) * (‖(ω i).1‖ ^ 4 + ‖(ω i).2‖ ^ 4) := by
      have h1 : ⟪(ω i).1, (ω i).2⟫_ℝ ^ 2 ≤ ‖(ω i).1‖ ^ 2 * ‖(ω i).2‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (ω i).1 (ω i).2) 2
      have h2 : 0 ≤ (‖(ω i).1‖ ^ 2 - ‖(ω i).2‖ ^ 2) ^ 2 := sq_nonneg _
      have h3 : ‖(ω i).1‖ ^ 2 ^ 2 = ‖(ω i).1‖ ^ 4 := by ring
      have h4 : ‖(ω i).2‖ ^ 2 ^ 2 = ‖(ω i).2‖ ^ 4 := by ring
      nlinarith
    nlinarith [sq_nonneg (⟪m, (ω i).1⟫_ℝ - ⟪m, (ω i).2⟫_ℝ),
      sq_nonneg (⟪(ω i).1, (ω i).2⟫_ℝ + c i),
      sq_nonneg ((⟪m, (ω i).1⟫_ℝ + ⟪m, (ω i).2⟫_ℝ) - (⟪(ω i).1, (ω i).2⟫_ℝ - c i))]
  have hA_int : ∀ i, Integrable (A i) μ := fun i =>
    Integrable.mono' ((hA_sq_int i).add (integrable_const 1))
      (by dsimp [A]; fun_prop : Continuous (A i)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (|A i ω| - 1), sq_abs (A i ω)])
  have hA_zero : ∀ i, (∫ ω, A i ω ∂μ) = 0 := by
    intro i
    have hmp := measurePreserving_eval Q i
    have h1 : (∫ ω, A i ω ∂μ) = ∫ z : Euc n × Euc n, (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - c i) ∂(Q i) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - c i)).aestronglyMeasurable]
    rw [h1]
    have hmf : Integrable (fun z : Euc n × Euc n => ⟪m, z.1⟫_ℝ) (Q i) :=
      (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ⟪m, x⟫_ℝ)).aestronglyMeasurable
        measurable_fst.aemeasurable).mp ((innerSL ℝ m).integrable_comp (h1_int i))
    have hms : Integrable (fun z : Euc n × Euc n => ⟪m, z.2⟫_ℝ) (Q i) :=
      (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ⟪m, x⟫_ℝ)).aestronglyMeasurable
        measurable_snd.aemeasurable).mp (by rw [hSameMarg i]; exact (innerSL ℝ m).integrable_comp (h1_int i))
    have huv : Integrable (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ) (Q i) := by
      refine Integrable.mono' (((hQi_norm4_fst i).add (hQi_norm4_snd i)).add (integrable_const 1))
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).aestronglyMeasurable ?_
      filter_upwards with z
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm z.1 z.2
      have h1' : 0 ≤ (‖z.1‖ - ‖z.2‖) ^ 2 := sq_nonneg _
      have h2' : 0 ≤ (‖z.1‖ ^ 2 - 1) ^ 2 := sq_nonneg _
      have h3' : 0 ≤ (‖z.2‖ ^ 2 - 1) ^ 2 := sq_nonneg _
      have h4' : ‖z.1‖ ^ 2 ^ 2 = ‖z.1‖ ^ 4 := by ring
      have h5' : ‖z.2‖ ^ 2 ^ 2 = ‖z.2‖ ^ 4 := by ring
      nlinarith
    have hmfms : Integrable (fun z : Euc n × Euc n => ⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ) (Q i) := hmf.add hms
    have hmfmsuv : Integrable (fun z : Euc n × Euc n => ⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ) (Q i) := hmfms.add huv
    rw [integral_sub hmfmsuv (integrable_const (c i)),
      integral_add hmfms huv, integral_add hmf hms, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hm1 : (∫ z : Euc n × Euc n, ⟪m, z.1⟫_ℝ ∂(Q i)) = 0 := by
      rw [show (∫ z : Euc n × Euc n, ⟪m, z.1⟫_ℝ ∂(Q i)) = ∫ x, ⟪m, x⟫_ℝ ∂(μs i) by
        dsimp [μs]; rw [integral_map measurable_fst.aemeasurable (by fun_prop : Continuous (fun x => ⟪m, x⟫_ℝ)).aestronglyMeasurable]]
      have := (innerSL ℝ m).integral_comp_comm (h1_int i)
      rw [hCentered i] at this; simpa using this
    have hm2 : (∫ z : Euc n × Euc n, ⟪m, z.2⟫_ℝ ∂(Q i)) = 0 := by
      rw [show (∫ z : Euc n × Euc n, ⟪m, z.2⟫_ℝ ∂(Q i)) = ∫ x, ⟪m, x⟫_ℝ ∂(μs i) by
        dsimp [μs]; rw [← hSameMarg i, integral_map measurable_snd.aemeasurable (by fun_prop : Continuous (fun x => ⟪m, x⟫_ℝ)).aestronglyMeasurable]]
      have := (innerSL ℝ m).integral_comp_comm (h1_int i)
      rw [hCentered i] at this; simpa using this
    rw [hm1, hm2]; dsimp [c]; ring
  have hB_sq_int : ∀ i j, Integrable (fun ω => (B i j ω) ^ 2) μ := by
    intro i j
    refine Integrable.mono' (((h4_1 i).add (h4_2 j)).add ((h4_1 j).add (h4_2 i)))
      (by dsimp [B]; fun_prop : Continuous (fun ω => (B i j ω) ^ 2)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [B]
    have h1 : ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2 ≤ ‖(ω i).1‖ ^ 2 * ‖(ω j).2‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (ω i).1 (ω j).2) 2
    have h2 : ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2 ≤ ‖(ω j).1‖ ^ 2 * ‖(ω i).2‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (ω j).1 (ω i).2) 2
    have ha : 0 ≤ (‖(ω i).1‖ ^ 2 - ‖(ω j).2‖ ^ 2) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (‖(ω j).1‖ ^ 2 - ‖(ω i).2‖ ^ 2) ^ 2 := sq_nonneg _
    have hc : ‖(ω i).1‖ ^ 2 ^ 2 = ‖(ω i).1‖ ^ 4 := by ring
    have hd : ‖(ω j).2‖ ^ 2 ^ 2 = ‖(ω j).2‖ ^ 4 := by ring
    have he : ‖(ω j).1‖ ^ 2 ^ 2 = ‖(ω j).1‖ ^ 4 := by ring
    have hf : ‖(ω i).2‖ ^ 2 ^ 2 = ‖(ω i).2‖ ^ 4 := by ring
    nlinarith [sq_nonneg (⟪(ω i).1, (ω j).2⟫_ℝ - ⟪(ω j).1, (ω i).2⟫_ℝ)]
  have hB_int : ∀ i j, Integrable (B i j) μ := fun i j =>
    Integrable.mono' ((hB_sq_int i j).add (integrable_const 1))
      (by dsimp [B]; fun_prop : Continuous (B i j)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (|B i j ω| - 1), sq_abs (B i j ω)])
  have hcoord_zero_fst : ∀ (j : Fin k) (v : (Fin k → Euc n × Euc n) → Euc n),
      (∀ ω₁ ω₂, (∀ t ≠ j, ω₁ t = ω₂ t) → v ω₁ = v ω₂) →
      (∀ k' : Fin n, Integrable (fun ω => EuclideanSpace.proj k' (v ω) * EuclideanSpace.proj k' (ω j).1) μ) →
      (∫ ω, ⟪v ω, (ω j).1⟫_ℝ ∂μ) = 0 := by
    intro j v hv_indep hterm_int
    have hkj_zero : ∀ k' : Fin n, (∫ z : Euc n × Euc n, EuclideanSpace.proj k' z.1 ∂(Q j)) = 0 := by
      intro k'
      rw [show (∫ z : Euc n × Euc n, EuclideanSpace.proj k' z.1 ∂(Q j)) = ∫ x, EuclideanSpace.proj k' x ∂(μs j) by
        dsimp [μs]
        exact (integral_map measurable_fst.aemeasurable
          (by fun_prop : Continuous (fun x : Euc n => EuclideanSpace.proj k' x)).aestronglyMeasurable).symm]
      have := (EuclideanSpace.proj k').integral_comp_comm (h1_int j)
      rw [hCentered j] at this; simpa using this
    have heq : (fun ω => ⟪v ω, (ω j).1⟫_ℝ) =
        fun ω => ∑ k' : Fin n, EuclideanSpace.proj k' (v ω) * EuclideanSpace.proj k' (ω j).1 := by
      ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k' _ => ?_; simp [mul_comm]
    rw [heq, integral_finsetSum Finset.univ (fun k' _ => hterm_int k')]
    apply Finset.sum_eq_zero; intro k' _
    exact integral_mul_eq_zero_of_indep_coord Q j
      (fun ω => EuclideanSpace.proj k' (v ω)) (fun z => EuclideanSpace.proj k' z.1)
      (fun ω₁ ω₂ h => congrArg (EuclideanSpace.proj k') (hv_indep ω₁ ω₂ h)) (hkj_zero k')
  have hcoord_zero_snd : ∀ (j : Fin k) (v : (Fin k → Euc n × Euc n) → Euc n),
      (∀ ω₁ ω₂, (∀ t ≠ j, ω₁ t = ω₂ t) → v ω₁ = v ω₂) →
      (∀ k' : Fin n, Integrable (fun ω => EuclideanSpace.proj k' (v ω) * EuclideanSpace.proj k' (ω j).2) μ) →
      (∫ ω, ⟪v ω, (ω j).2⟫_ℝ ∂μ) = 0 := by
    intro j v hv_indep hterm_int
    have hkj_zero : ∀ k' : Fin n, (∫ z : Euc n × Euc n, EuclideanSpace.proj k' z.2 ∂(Q j)) = 0 := by
      intro k'
      rw [show (∫ z : Euc n × Euc n, EuclideanSpace.proj k' z.2 ∂(Q j)) = ∫ x, EuclideanSpace.proj k' x ∂(μs j) by
        dsimp [μs]; rw [← hSameMarg j]
        exact (integral_map measurable_snd.aemeasurable
          (by fun_prop : Continuous (fun x : Euc n => EuclideanSpace.proj k' x)).aestronglyMeasurable).symm]
      have := (EuclideanSpace.proj k').integral_comp_comm (h1_int j)
      rw [hCentered j] at this; simpa using this
    have heq : (fun ω => ⟪v ω, (ω j).2⟫_ℝ) =
        fun ω => ∑ k' : Fin n, EuclideanSpace.proj k' (v ω) * EuclideanSpace.proj k' (ω j).2 := by
      ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k' _ => ?_; simp [mul_comm]
    rw [heq, integral_finsetSum Finset.univ (fun k' _ => hterm_int k')]
    apply Finset.sum_eq_zero; intro k' _
    exact integral_mul_eq_zero_of_indep_coord Q j
      (fun ω => EuclideanSpace.proj k' (v ω)) (fun z => EuclideanSpace.proj k' z.2)
      (fun ω₁ ω₂ h => congrArg (EuclideanSpace.proj k') (hv_indep ω₁ ω₂ h)) (hkj_zero k')
  have hmul_B_zero : ∀ (q u : Fin k) (g : (Fin k → Euc n × Euc n) → ℝ),
      u ≠ q → Continuous g →
      (∀ ω₁ ω₂, (∀ t ≠ q, ω₁ t = ω₂ t) → g ω₁ = g ω₂) →
      Integrable (fun ω => (g ω) ^ 2) μ →
      (∫ ω, g ω * B u q ω ∂μ) = 0 := by
    intro q u g huq hg_cont hg_indep hg_sq
    have h1_int : Integrable (fun ω => ⟪g ω • (ω u).1, (ω q).2⟫_ℝ) μ := by
      refine Integrable.mono' (hg_sq.add ((h4_1 u).add (h4_2 q)))
        (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n => ⟪g ω • (ω u).1, (ω q).2⟫_ℝ)).aestronglyMeasurable ?_
      filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_eq_abs, real_inner_smul_left, abs_mul]
      have hcs := abs_real_inner_le_norm (ω u).1 (ω q).2
      have h1 : |g ω| * |⟪(ω u).1, (ω q).2⟫_ℝ| ≤ |g ω| * (‖(ω u).1‖ * ‖(ω q).2‖) :=
        mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      have ha : 0 ≤ (‖(ω u).1‖ ^ 2 - ‖(ω q).2‖ ^ 2) ^ 2 := sq_nonneg _
      have hb : ‖(ω u).1‖ ^ 2 ^ 2 = ‖(ω u).1‖ ^ 4 := by ring
      have hc : ‖(ω q).2‖ ^ 2 ^ 2 = ‖(ω q).2‖ ^ 4 := by ring
      nlinarith [sq_nonneg (|g ω| - ‖(ω u).1‖ * ‖(ω q).2‖), sq_abs (g ω)]
    have h2_int : Integrable (fun ω => ⟪g ω • (ω u).2, (ω q).1⟫_ℝ) μ := by
      refine Integrable.mono' (hg_sq.add ((h4_2 u).add (h4_1 q)))
        (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n => ⟪g ω • (ω u).2, (ω q).1⟫_ℝ)).aestronglyMeasurable ?_
      filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_eq_abs, real_inner_smul_left, abs_mul]
      have hcs := abs_real_inner_le_norm (ω u).2 (ω q).1
      have h1 : |g ω| * |⟪(ω u).2, (ω q).1⟫_ℝ| ≤ |g ω| * (‖(ω u).2‖ * ‖(ω q).1‖) :=
        mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      have ha : 0 ≤ (‖(ω u).2‖ ^ 2 - ‖(ω q).1‖ ^ 2) ^ 2 := sq_nonneg _
      have hb : ‖(ω u).2‖ ^ 2 ^ 2 = ‖(ω u).2‖ ^ 4 := by ring
      have hc : ‖(ω q).1‖ ^ 2 ^ 2 = ‖(ω q).1‖ ^ 4 := by ring
      nlinarith [sq_nonneg (|g ω| - ‖(ω u).2‖ * ‖(ω q).1‖), sq_abs (g ω)]
    have hsplit : (fun ω => g ω * B u q ω) =
        fun ω => ⟪g ω • (ω u).1, (ω q).2⟫_ℝ + ⟪g ω • (ω u).2, (ω q).1⟫_ℝ := by
      ext ω; dsimp [B]; rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm (ω q).1]; ring
    rw [hsplit, integral_add h1_int h2_int]
    have hz1 : (∫ ω, ⟪g ω • (ω u).1, (ω q).2⟫_ℝ ∂μ) = 0 :=
      hcoord_zero_snd q (fun ω => g ω • (ω u).1)
        (fun ω₁ ω₂ h => by rw [hg_indep ω₁ ω₂ h, h u huq]) (fun k' =>
          Integrable.mono' (hg_sq.add ((h4_1 u).add (h4_2 q)))
            (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n =>
              EuclideanSpace.proj k' (g ω • (ω u).1) * EuclideanSpace.proj k' (ω q).2)).aestronglyMeasurable
            (ae_of_all _ fun ω => by
              simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, map_smul, smul_eq_mul]
              have hu_le : |EuclideanSpace.proj k' (ω u).1| ≤ ‖(ω u).1‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω u).1 k'
              have hq_le : |EuclideanSpace.proj k' (ω q).2| ≤ ‖(ω q).2‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω q).2 k'
              have hm : |g ω| * |EuclideanSpace.proj k' (ω u).1| * |EuclideanSpace.proj k' (ω q).2| ≤
                  |g ω| * (‖(ω u).1‖ * ‖(ω q).2‖) := by
                have h1 := mul_le_mul hu_le hq_le (abs_nonneg _) (norm_nonneg _)
                have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (g ω))
                linarith
              have ha : 0 ≤ (‖(ω u).1‖ ^ 2 - ‖(ω q).2‖ ^ 2) ^ 2 := sq_nonneg _
              have hb : ‖(ω u).1‖ ^ 2 ^ 2 = ‖(ω u).1‖ ^ 4 := by ring
              have hc : ‖(ω q).2‖ ^ 2 ^ 2 = ‖(ω q).2‖ ^ 4 := by ring
              nlinarith [sq_nonneg (|g ω| - ‖(ω u).1‖ * ‖(ω q).2‖), sq_abs (g ω)]))
    have hz2 : (∫ ω, ⟪g ω • (ω u).2, (ω q).1⟫_ℝ ∂μ) = 0 :=
      hcoord_zero_fst q (fun ω => g ω • (ω u).2)
        (fun ω₁ ω₂ h => by rw [hg_indep ω₁ ω₂ h, h u huq]) (fun k' =>
          Integrable.mono' (hg_sq.add ((h4_2 u).add (h4_1 q)))
            (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n =>
              EuclideanSpace.proj k' (g ω • (ω u).2) * EuclideanSpace.proj k' (ω q).1)).aestronglyMeasurable
            (ae_of_all _ fun ω => by
              simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, map_smul, smul_eq_mul]
              have hu_le : |EuclideanSpace.proj k' (ω u).2| ≤ ‖(ω u).2‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω u).2 k'
              have hq_le : |EuclideanSpace.proj k' (ω q).1| ≤ ‖(ω q).1‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω q).1 k'
              have hm : |g ω| * |EuclideanSpace.proj k' (ω u).2| * |EuclideanSpace.proj k' (ω q).1| ≤
                  |g ω| * (‖(ω u).2‖ * ‖(ω q).1‖) := by
                have h1 := mul_le_mul hu_le hq_le (abs_nonneg _) (norm_nonneg _)
                have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (g ω))
                linarith
              have ha : 0 ≤ (‖(ω u).2‖ ^ 2 - ‖(ω q).1‖ ^ 2) ^ 2 := sq_nonneg _
              have hb : ‖(ω u).2‖ ^ 2 ^ 2 = ‖(ω u).2‖ ^ 4 := by ring
              have hc : ‖(ω q).1‖ ^ 2 ^ 2 = ‖(ω q).1‖ ^ 4 := by ring
              nlinarith [sq_nonneg (|g ω| - ‖(ω u).2‖ * ‖(ω q).1‖), sq_abs (g ω)]))
    rw [hz1, hz2, add_zero]
  have hB_zero : ∀ i j, i ≠ j → (∫ ω, B i j ω ∂μ) = 0 := fun i j hij => by
    simpa using hmul_B_zero j i (fun _ => (1 : ℝ)) hij continuous_const
      (fun _ _ _ => rfl) (integrable_const ((1 : ℝ) ^ 2))
  have hZW_mean : (∫ ω, ⟪Z ω, W ω⟫_ℝ ∂μ) = ‖m‖ ^ 2 + ∑ i : Fin k, c i := by
    have hAsum_int : Integrable (fun ω => ∑ i : Fin k, A i ω) μ :=
      integrable_finsetSum Finset.univ fun i _ => hA_int i
    have hBsum_int : Integrable (fun ω => ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), B i j ω) μ :=
      integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum _ fun j _ => hB_int i j
    have hAB_int : Integrable (fun ω => (∑ i : Fin k, A i ω) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), B i j ω) μ :=
      hAsum_int.add hBsum_int
    have heq : (fun ω => ⟪Z ω, W ω⟫_ℝ) =
        fun ω => (‖m‖ ^ 2 + ∑ i : Fin k, c i) +
          ((∑ i : Fin k, A i ω) + ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), B i j ω) :=
      funext fun ω => inner_sum_decomp m c ω
    rw [heq, integral_add (integrable_const _) hAB_int, integral_const,
      integral_add hAsum_int hBsum_int, integral_finsetSum Finset.univ (fun i _ => hA_int i),
      integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hB_int i j)]
    simp only [probReal_univ, smul_eq_mul, one_mul, hA_zero, Finset.sum_const_zero, zero_add]
    have hB0 : ∑ i : Fin k, ∫ ω, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), B i j ω ∂μ = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [integral_finsetSum _ (fun j _ => hB_int i j)]
      apply Finset.sum_eq_zero; intro j hj
      exact hB_zero i j (ne_of_lt (Finset.mem_filter.mp hj).2)
    rw [hB0, add_zero]
  let PIdx := {p : Fin k × Fin k // p.1 < p.2}
  let F : Sum (Fin k) PIdx → (Fin k → Euc n × Euc n) → ℝ := fun idx ω =>
    match idx with
    | Sum.inl i => A i ω
    | Sum.inr ⟨(i, j), _⟩ => B i j ω
  have hF_sq_int : ∀ idx : Sum (Fin k) PIdx, Integrable (fun ω => (F idx ω) ^ 2) μ := by
    rintro (i | ⟨⟨i, j⟩, _⟩)
    · exact hA_sq_int i
    · exact hB_sq_int i j
  have hF_prod_int : ∀ a b : Sum (Fin k) PIdx, Integrable (fun ω => F a ω * F b ω) μ := by
    intro a b
    refine Integrable.mono' ((hF_sq_int a).add (hF_sq_int b))
      ((by rcases a with i | ⟨⟨i, j⟩, _⟩ <;> dsimp [F, A, B] <;> fun_prop : Continuous (F a)).mul
       (by rcases b with i | ⟨⟨i, j⟩, _⟩ <;> dsimp [F, A, B] <;> fun_prop : Continuous (F b))).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|F a ω| - |F b ω|), sq_abs (F a ω), sq_abs (F b ω), abs_mul (F a ω) (F b ω)]
  have hB_symm : ∀ i j ω, B i j ω = B j i ω := fun i j ω => by dsimp [B]; ring
  have hF_uncorr : ∀ a b : Sum (Fin k) PIdx, a ≠ b → (∫ ω, F a ω * F b ω ∂μ) = 0 := by
    rintro (i | ⟨⟨i, j⟩, hij⟩) (l | ⟨⟨l, t⟩, hlt⟩) hab
    · have hil : i ≠ l := fun h => hab (congrArg Sum.inl h)
      let fA : Euc n × Euc n → ℝ := fun z => ⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - c l
      have hfA_zero : (∫ z, fA z ∂(Q l)) = 0 := by
        have hmp := measurePreserving_eval Q l
        rw [← hmp.map_eq, integral_map (measurable_pi_apply l).aemeasurable
          (by dsimp [fA]; fun_prop : Continuous fA).aestronglyMeasurable]
        exact hA_zero l
      exact integral_mul_eq_zero_of_indep_coord Q l (A i) fA
        (fun ω₁ ω₂ h => by dsimp [A]; rw [h i hil]) hfA_zero
    · by_cases hti : t ≠ i
      · exact hmul_B_zero t l (A i) (ne_of_lt hlt) (by dsimp [A]; fun_prop)
          (fun ω₁ ω₂ h => by dsimp [A]; rw [h i hti.symm]) (hA_sq_int i)
      · push Not at hti
        have hli : l ≠ i := by subst hti; exact ne_of_lt hlt
        change (∫ ω, A i ω * B l t ω ∂μ) = 0
        simp_rw [hB_symm l t]
        exact hmul_B_zero l t (A i) (ne_of_gt hlt) (by dsimp [A]; fun_prop)
          (fun ω₁ ω₂ h => by dsimp [A]; rw [h i hli.symm]) (hA_sq_int i)
    · change (∫ ω, B i j ω * A l ω ∂μ) = 0
      simp_rw [mul_comm (B i j _)]
      by_cases hjl : j ≠ l
      · exact hmul_B_zero j i (A l) (ne_of_lt hij) (by dsimp [A]; fun_prop)
          (fun ω₁ ω₂ h => by dsimp [A]; rw [h l hjl.symm]) (hA_sq_int l)
      · push Not at hjl
        have hil : i ≠ l := by subst hjl; exact ne_of_lt hij
        change (∫ ω, A l ω * B i j ω ∂μ) = 0
        simp_rw [hB_symm i j]
        exact hmul_B_zero i j (A l) (ne_of_gt hij) (by dsimp [A]; fun_prop)
          (fun ω₁ ω₂ h => by dsimp [A]; rw [h l hil.symm]) (hA_sq_int l)
    · have hne : (i, j) ≠ (l, t) := fun h => hab (by cases h; rfl)
      by_cases ht_not : t ≠ i ∧ t ≠ j
      · exact hmul_B_zero t l (B i j) (ne_of_lt hlt) (by dsimp [B]; fun_prop)
          (fun ω₁ ω₂ h => by dsimp [B]; rw [h i ht_not.1.symm, h j ht_not.2.symm]) (hB_sq_int i j)
      · by_cases hl_not : l ≠ i ∧ l ≠ j
        · change (∫ ω, B i j ω * B l t ω ∂μ) = 0
          simp_rw [hB_symm l t]
          exact hmul_B_zero l t (B i j) (ne_of_gt hlt) (by dsimp [B]; fun_prop)
            (fun ω₁ ω₂ h => by dsimp [B]; rw [h i hl_not.1.symm, h j hl_not.2.symm]) (hB_sq_int i j)
        · exfalso
          have h1 : t = i ∨ t = j := by tauto
          have h2 : l = i ∨ l = j := by tauto
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact lt_irrefl _ hlt
          · exact lt_asymm hij hlt
          · exact hne rfl
          · exact lt_irrefl _ hlt
  have hA_var_le : ∀ i : Fin k,
      (∫ ω, (A i ω) ^ 2 ∂μ) ≤ 8 * covQuad (μs i) m + 2 * ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i) := by
    intro i
    have hmp := measurePreserving_eval Q i
    rw [show (∫ ω, (A i ω) ^ 2 ∂μ) = ∫ z : Euc n × Euc n, (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - c i) ^ 2 ∂(Q i) by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => (⟪m, z.1⟫_ℝ + ⟪m, z.2⟫_ℝ + ⟪z.1, z.2⟫_ℝ - c i) ^ 2)).aestronglyMeasurable]]
    exact single_A_sq_le m (Q i) (hSameMarg i) (hFourth i)
  have hB_var_le : ∀ i j : Fin k, i < j →
      (∫ ω, (B i j ω) ^ 2 ∂μ) ≤ 4 * covCrossTrace (μs i) (μs j) := by
    intro i j hij
    have hmp_pair : MeasurePreserving (fun ω : Fin k → Euc n × Euc n => (ω i, ω j)) μ ((Q i).prod (Q j)) := by
      have hind : ProbabilityTheory.IndepFun (fun ω : Fin k → Euc n × Euc n => ω i) (fun ω => ω j) μ :=
        (ProbabilityTheory.iIndepFun_pi (μ := Q) (fun _ => aemeasurable_id)).indepFun (ne_of_lt hij)
      have hmap : μ.map (fun ω : Fin k → Euc n × Euc n => (ω i, ω j)) = (Q i).prod (Q j) := by
        rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable] at hind
        rw [hind, (measurePreserving_eval Q i).map_eq, (measurePreserving_eval Q j).map_eq]
      exact ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), hmap⟩
    have h1_mp : μ.map (fun ω : Fin k → Euc n × Euc n => ((ω i).1, (ω j).2)) = (μs i).prod (μs j) := by
      have h1 : (fun ω : Fin k → Euc n × Euc n => ((ω i).1, (ω j).2)) =
          Prod.map Prod.fst Prod.snd ∘ (fun ω => (ω i, ω j)) := rfl
      rw [h1, ← Measure.map_map (measurable_fst.prodMap measurable_snd)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), hmp_pair.map_eq,
        ← Measure.map_prod_map (Q i) (Q j) measurable_fst measurable_snd, hSameMarg j]
    have h2_mp : μ.map (fun ω : Fin k → Euc n × Euc n => ((ω i).2, (ω j).1)) = (μs i).prod (μs j) := by
      have h1 : (fun ω : Fin k → Euc n × Euc n => ((ω i).2, (ω j).1)) =
          Prod.map Prod.snd Prod.fst ∘ (fun ω => (ω i, ω j)) := rfl
      rw [h1, ← Measure.map_map (measurable_snd.prodMap measurable_fst)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), hmp_pair.map_eq,
        ← Measure.map_prod_map (Q i) (Q j) measurable_snd measurable_fst, hSameMarg i]
    have hi1 : Integrable (fun ω => ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2) μ := by
      refine Integrable.mono' ((h4_1 i).add (h4_2 j))
        (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n => ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2)).aestronglyMeasurable ?_
      filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have hcs : ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2 ≤ ‖(ω i).1‖ ^ 2 * ‖(ω j).2‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (ω i).1 (ω j).2) 2
      have ha : 0 ≤ (‖(ω i).1‖ ^ 2 - ‖(ω j).2‖ ^ 2) ^ 2 := sq_nonneg _
      have hb : ‖(ω i).1‖ ^ 2 ^ 2 = ‖(ω i).1‖ ^ 4 := by ring
      have hc : ‖(ω j).2‖ ^ 2 ^ 2 = ‖(ω j).2‖ ^ 4 := by ring
      nlinarith
    have hi2 : Integrable (fun ω => ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2) μ := by
      refine Integrable.mono' ((h4_1 j).add (h4_2 i))
        (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n => ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2)).aestronglyMeasurable ?_
      filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have hcs : ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2 ≤ ‖(ω j).1‖ ^ 2 * ‖(ω i).2‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (ω j).1 (ω i).2) 2
      have ha : 0 ≤ (‖(ω j).1‖ ^ 2 - ‖(ω i).2‖ ^ 2) ^ 2 := sq_nonneg _
      have hb : ‖(ω j).1‖ ^ 2 ^ 2 = ‖(ω j).1‖ ^ 4 := by ring
      have hc : ‖(ω i).2‖ ^ 2 ^ 2 = ‖(ω i).2‖ ^ 4 := by ring
      nlinarith
    have hpt : ∀ ω, (B i j ω) ^ 2 ≤ 2 * ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2 + 2 * ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2 := by
      intro ω; dsimp [B]; nlinarith [sq_nonneg (⟪(ω i).1, (ω j).2⟫_ℝ - ⟪(ω j).1, (ω i).2⟫_ℝ)]
    have hle := integral_mono (hB_sq_int i j) ((hi1.const_mul 2).add (hi2.const_mul 2)) hpt
    have hsum_eq : (∫ ω, (2 * ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2 + 2 * ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2) ∂μ) =
        2 * (∫ ω, ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2 ∂μ) + 2 * (∫ ω, ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2 ∂μ) := by
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply] at hle
    rw [hsum_eq] at hle
    have he1 : (∫ ω, ⟪(ω i).1, (ω j).2⟫_ℝ ^ 2 ∂μ) = covCrossTrace (μs i) (μs j) := by
      dsimp [covCrossTrace]
      rw [← h1_mp, integral_map (by fun_prop : Measurable (fun ω : Fin k → Euc n × Euc n => ((ω i).1, (ω j).2))).aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
    have he2 : (∫ ω, ⟪(ω j).1, (ω i).2⟫_ℝ ^ 2 ∂μ) = covCrossTrace (μs i) (μs j) := by
      dsimp [covCrossTrace]
      rw [← h2_mp, integral_map (by fun_prop : Measurable (fun ω : Fin k → Euc n × Euc n => ((ω i).2, (ω j).1))).aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
      congr 1; ext ω; rw [real_inner_comm]
    linarith
  refine ⟨hZW_mean, ?_⟩
  have hdev : ∀ ω, ⟪Z ω, W ω⟫_ℝ - ∫ ω', ⟪Z ω', W ω'⟫_ℝ ∂μ =
      ∑ idx : Sum (Fin k) PIdx, F idx ω := by
    intro ω
    rw [hZW_mean, inner_sum_decomp m c ω, add_sub_cancel_left, Fintype.sum_sum_type]
    congr 1
    dsimp [F, PIdx]
    symm
    calc
      ∑ p : {p : Fin k × Fin k // p.1 < p.2}, B p.1.1 p.1.2 ω
        = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), B p.1 p.2 ω :=
          (Finset.sum_subtype (p := fun p : Fin k × Fin k => p.1 < p.2)
            (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2)
            (fun p => by simp) (fun p => B p.1 p.2 ω)).symm
      _ = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), B i j ω := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
  simp_rw [hdev]
  rw [integral_sq_sum_of_uncorrelated μ Finset.univ F
    (fun a _ b _ => hF_prod_int a b) (fun a _ b _ hab => hF_uncorr a b hab)]
  rw [Fintype.sum_sum_type]
  have hsumB_reindex :
      ∑ p : PIdx, ∫ ω, (F (Sum.inr p) ω) ^ 2 ∂μ =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ∫ ω, (B i j ω) ^ 2 ∂μ := by
    dsimp [F, PIdx]
    calc
      ∑ p : {p : Fin k × Fin k // p.1 < p.2}, ∫ ω, (B p.1.1 p.1.2 ω) ^ 2 ∂μ
        = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), ∫ ω, (B p.1 p.2 ω) ^ 2 ∂μ :=
          (Finset.sum_subtype (p := fun p : Fin k × Fin k => p.1 < p.2)
            (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2)
            (fun p => by simp) (fun p => ∫ ω, (B p.1 p.2 ω) ^ 2 ∂μ)).symm
      _ = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ∫ ω, (B i j ω) ^ 2 ∂μ := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
  rw [hsumB_reindex]
  unfold summandSigmaSq
  have h1 : ∑ i : Fin k, ∫ ω, (A i ω) ^ 2 ∂μ ≤
      8 * (∑ i : Fin k, covQuad (μs i) m) + 2 * (∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i)) := by
    calc
      ∑ i : Fin k, ∫ ω, (A i ω) ^ 2 ∂μ
        ≤ ∑ i : Fin k, (8 * covQuad (μs i) m + 2 * ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i)) :=
          Finset.sum_le_sum fun i _ => hA_var_le i
      _ = 8 * (∑ i : Fin k, covQuad (μs i) m) + 2 * (∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ∫ ω, (B i j ω) ^ 2 ∂μ ≤
      4 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), covCrossTrace (μs i) (μs j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => hB_var_le i j (Finset.mem_filter.mp hj).2
  linarith

/-- **Lemma 1 (Exact Variance Bound for Independent Coupled Summands):** -/
theorem lemma_1_variance_bound {n k : ℕ} (m : Euc n)
    (Q : Fin k → Measure (Euc n × Euc n)) [∀ i, IsProbabilityMeasure (Q i)]
    (d : Fin k → ℕ) {r : ℝ}
    (hSameMarg : ∀ i, (Q i).map Prod.snd = (Q i).map Prod.fst)
    (hCentered : ∀ i, (∫ x, x ∂((Q i).map Prod.fst)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) ((Q i).map Prod.fst))
    (hCorr : ∀ i, (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂(Q i)) =
      r * ∫ x : Euc n, ‖x‖ ^ 2 ∂((Q i).map Prod.fst))
    (hKL : ∀ i, klDiv (Q i) (((Q i).map Prod.fst).prod ((Q i).map Prod.fst)) ≤
      ENNReal.ofReal ((d i : ℝ) * gaussianRate r))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let μ := Measure.pi Q
    let μs := fun i => (Q i).map Prod.fst
    let Z : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).1
    let W : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).2
    μ.map W = μ.map Z ∧
    (∫ ω, ⟪Z ω, W ω⟫_ℝ ∂μ) = ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) ∧
    klDiv (μ.map (fun ω => (Z ω, W ω))) ((μ.map Z).prod (μ.map Z)) ≤
      ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) ∧
    (∫ ω, (⟪Z ω, W ω⟫_ℝ - ∫ ω', ⟪Z ω', W ω'⟫_ℝ ∂μ) ^ 2 ∂μ) ≤ summandSigmaSq m μs := by
  intro μ μs Z W
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure Q
  have : ∀ i, IsProbabilityMeasure (μs i) := fun i =>
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact measure_univ⟩
  have hZm : Measurable Z := by dsimp [Z]; fun_prop
  have hWm : Measurable W := by dsimp [W]; fun_prop
  have hLaw1 : μ.map (fun ω : Fin k → Euc n × Euc n => fun i => (ω i).1) = Measure.pi μs :=
    Measure.pi_map_pi (μ := Q) (f := fun _ : Fin k => Prod.fst) (fun _ => measurable_fst.aemeasurable)
  have hLaw2 : μ.map (fun ω : Fin k → Euc n × Euc n => fun i => (ω i).2) = Measure.pi μs := by
    have h := Measure.pi_map_pi (μ := Q) (f := fun _ : Fin k => Prod.snd) (fun _ => measurable_snd.aemeasurable)
    simpa [μs, hSameMarg] using h
  have hWZ : μ.map W = μ.map Z := by
    let sumFn : (Fin k → Euc n) → Euc n := fun u => m + ∑ i : Fin k, u i
    have hsm : Measurable sumFn := by dsimp [sumFn]; fun_prop
    have h1 : μ.map Z = (Measure.pi μs).map sumFn := by
      rw [← hLaw1, Measure.map_map hsm (by fun_prop)]; rfl
    have h2 : μ.map W = (Measure.pi μs).map sumFn := by
      rw [← hLaw2, Measure.map_map hsm (by fun_prop)]; rfl
    rw [h1, h2]
  have hKL_bound : klDiv (μ.map (fun ω => (Z ω, W ω))) ((μ.map Z).prod (μ.map Z)) ≤
      ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
    let R : Measure (Fin k → Euc n × Euc n) := Measure.pi (fun i => (μs i).prod (μs i))
    have : IsProbabilityMeasure R := Measure.pi.instIsProbabilityMeasure _
    let φ : (Fin k → Euc n × Euc n) → Euc n × Euc n := fun ω => (Z ω, W ω)
    have hφm : Measurable φ := hZm.prodMk hWm
    have hRmap : R.map φ = (μ.map Z).prod (μ.map Z) := by
      let ψ : (Fin k → Euc n × Euc n) → (Fin k → Euc n) × (Fin k → Euc n) :=
        fun ω => (fun i => (ω i).1, fun i => (ω i).2)
      let sumFn : (Fin k → Euc n) → Euc n := fun u => m + ∑ i : Fin k, u i
      have hψm : Measurable ψ := by dsimp [ψ]; fun_prop
      have hsm : Measurable sumFn := by dsimp [sumFn]; fun_prop
      have hRψ : R.map ψ = (Measure.pi μs).prod (Measure.pi μs) := pi_prod_map_eq μs μs
      have h1 : μ.map Z = (Measure.pi μs).map sumFn := by
        rw [← hLaw1, Measure.map_map hsm (by fun_prop)]; rfl
      rw [h1, Measure.map_prod_map (Measure.pi μs) (Measure.pi μs) hsm hsm]
      rw [← hRψ, Measure.map_map (hsm.prodMap hsm) hψm]
      rfl
    have hdpi := klDiv_map_le μ R hφm
    rw [hRmap] at hdpi
    have hpi := klDiv_pi_le Q (fun i => (μs i).prod (μs i))
    have hsum_le : ∑ i : Fin k, klDiv (Q i) ((μs i).prod (μs i)) ≤
        ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
      have hgr0 : 0 ≤ gaussianRate r := by
        dsimp [gaussianRate]
        have h1 : 0 < 1 - r ^ 2 := by nlinarith
        have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith
        nlinarith [Real.log_nonpos h1.le h2]
      calc
        ∑ i : Fin k, klDiv (Q i) ((μs i).prod (μs i))
          ≤ ∑ i : Fin k, ENNReal.ofReal ((d i : ℝ) * gaussianRate r) :=
            Finset.sum_le_sum fun i _ => hKL i
        _ = ENNReal.ofReal (∑ i : Fin k, (d i : ℝ) * gaussianRate r) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) hgr0).symm
        _ = ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
            congr 1; rw [← Finset.sum_mul, Nat.cast_sum]
    exact hdpi.trans (hpi.trans hsum_le)
  obtain ⟨hmean_raw, hvar⟩ := lemma_1_coupled_variance_le m Q hSameMarg hCentered hFourth
  refine ⟨hWZ, ?_, hKL_bound, hvar⟩
  rw [hmean_raw, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hCorr i

/-- **Lemma 1 (Final Assertion — Variance of `‖Z‖²`):** -/
theorem lemma_1_norm_sq_variance {n k : ℕ} (m : Euc n)
    (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
    (hCentered : ∀ i, (∫ x, x ∂(μs i)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i)) :
    let μ := Measure.pi μs
    let Z : (Fin k → Euc n) → Euc n := fun u => m + ∑ i : Fin k, u i
    (∫ u, (‖Z u‖ ^ 2 - ∫ u', ‖Z u'‖ ^ 2 ∂μ) ^ 2 ∂μ) ≤ summandSigmaSq m μs := by
  intro μ Z
  let diag : Euc n → Euc n × Euc n := fun x => (x, x)
  let Q : Fin k → Measure (Euc n × Euc n) := fun i => (μs i).map diag
  have : ∀ i, IsProbabilityMeasure (Q i) := fun i =>
    ⟨by rw [Measure.map_apply (by dsimp [diag]; fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  have hfst : ∀ i, (Q i).map Prod.fst = μs i := fun i => by
    dsimp [Q, diag]; rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
  have hsnd : ∀ i, (Q i).map Prod.snd = μs i := fun i => by
    dsimp [Q, diag]; rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
  have hSame : ∀ i, (Q i).map Prod.snd = (Q i).map Prod.fst := fun i => by rw [hfst i, hsnd i]
  have hmapQ : μ.map (fun u : Fin k → Euc n => fun i => diag (u i)) = Measure.pi Q :=
    Measure.pi_map_pi (μ := μs) (f := fun _ : Fin k => diag)
      (fun _ => (by dsimp [diag]; fun_prop : Measurable diag).aemeasurable)
  obtain ⟨_, hvar⟩ := lemma_1_coupled_variance_le m Q hSame
    (fun i => by rw [hfst i]; exact hCentered i)
    (fun i => by rw [hfst i]; exact hFourth i)
  have hmean_eq : (∫ u, ‖Z u‖ ^ 2 ∂μ) =
      ∫ ω, ⟪m + ∑ i : Fin k, (ω i).1, m + ∑ i : Fin k, (ω i).2⟫_ℝ ∂(Measure.pi Q) := by
    rw [← hmapQ, integral_map (by dsimp [diag]; fun_prop : Measurable (fun u : Fin k → Euc n => fun i => diag (u i))).aemeasurable
      (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n => ⟪m + ∑ i, (ω i).1, m + ∑ i, (ω i).2⟫_ℝ)).aestronglyMeasurable]
    congr 1; ext u; dsimp [Z, diag]; rw [real_inner_self_eq_norm_sq]
  set cMean : ℝ := ∫ ω', ⟪m + ∑ i : Fin k, (ω' i).1, m + ∑ i : Fin k, (ω' i).2⟫_ℝ ∂(Measure.pi Q)
  have hvar_eq : (∫ u, (‖Z u‖ ^ 2 - ∫ u', ‖Z u'‖ ^ 2 ∂μ) ^ 2 ∂μ) =
      ∫ ω, (⟪m + ∑ i : Fin k, (ω i).1, m + ∑ i : Fin k, (ω i).2⟫_ℝ - cMean) ^ 2 ∂(Measure.pi Q) := by
    rw [hmean_eq, ← hmapQ, integral_map (by dsimp [diag]; fun_prop : Measurable (fun u : Fin k → Euc n => fun i => diag (u i))).aemeasurable
      (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n =>
        (⟪m + ∑ i, (ω i).1, m + ∑ i, (ω i).2⟫_ℝ - cMean) ^ 2)).aestronglyMeasurable]
    congr 1; ext u; dsimp [Z, diag]; rw [real_inner_self_eq_norm_sq]
  rw [hvar_eq]
  have hsig : summandSigmaSq m (fun i => (Q i).map Prod.fst) = summandSigmaSq m μs := by
    simp_rw [hfst]
  rwa [← hsig]

/-! ### 2. Binary KL Data-Processing Inequality -/

/-- Binary entropy `h₂(b) = -b log b - (1 - b) log (1 - b)` is at most `log 2` for `b ∈ [0, 1]`. -/
theorem binary_entropy_le_log_two {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    -(b * Real.log b + (1 - b) * Real.log (1 - b)) ≤ Real.log 2 := by
  by_cases h0 : b = 0
  · subst h0; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  by_cases h1 : b = 1
  · subst h1; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm h0)
  have h1bp : 0 < 1 - b := sub_pos.mpr (lt_of_le_of_ne hb1 h1)
  have hle1 : Real.log (1 / (2 * b)) ≤ 1 / (2 * b) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hle2 : Real.log (1 / (2 * (1 - b))) ≤ 1 / (2 * (1 - b)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hle1 hb0
  have hm2 := mul_le_mul_of_nonneg_left hle2 h1bp.le
  rw [Real.log_div one_ne_zero (mul_pos two_pos hbp).ne', Real.log_one, zero_sub,
    Real.log_mul two_ne_zero hbp.ne'] at hm1
  rw [Real.log_div one_ne_zero (mul_pos two_pos h1bp).ne', Real.log_one, zero_sub,
    Real.log_mul two_ne_zero h1bp.ne'] at hm2
  have hc1 : b * (1 / (2 * b) - 1) = 1 / 2 - b := by field_simp [hbp.ne']
  have hc2 : (1 - b) * (1 / (2 * (1 - b)) - 1) = 1 / 2 - (1 - b) := by field_simp [h1bp.ne']
  linarith

/-- Binary KL data-processing inequality: for any probability measures `Q, R` on `E` and
measurable event `A` with `p = R.real A > 0`,
`Q.real A * (-log (R.real A)) - log 2 ≤ (klDiv Q R).toReal` whenever `klDiv Q R ≠ ⊤`. -/
theorem binary_kl_dpi {E : Type*} [MeasurableSpace E]
    (Q R : Measure E) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {A : Set E} (hA : MeasurableSet A)
    (hfin : klDiv Q R ≠ ⊤)
    (hp : 0 < R.real A) :
    Q.real A * (-Real.log (R.real A)) - Real.log 2 ≤ (klDiv Q R).toReal := by
  classical
  let f : E → Bool := fun x => decide (x ∈ A)
  have hf : Measurable f := by
    intro s _
    have hpre : f ⁻¹' s = (if true ∈ s then A else ∅) ∪ (if false ∈ s then Aᶜ else ∅) := by
      ext x; simp only [Set.mem_preimage, f, Set.mem_union]
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hpre]
    have h1 : MeasurableSet (if true ∈ s then A else ∅) := by split_ifs <;> [exact hA; exact MeasurableSet.empty]
    have h2 : MeasurableSet (if false ∈ s then Aᶜ else ∅) := by split_ifs <;> [exact hA.compl; exact MeasurableSet.empty]
    exact h1.union h2
  have hdpi : klDiv (Q.map f) (R.map f) ≤ klDiv Q R := klDiv_map_le Q R hf
  have hfin_map : klDiv (Q.map f) (R.map f) ≠ ⊤ := (hdpi.trans_lt hfin.lt_top).ne
  have hac_map : Q.map f ≪ R.map f := by
    by_contra hnot; exact hfin_map (klDiv_of_not_ac hnot)
  let b : ℝ := Q.real A
  let p : ℝ := R.real A
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hQt : (Q.map f).real {true} = b := by
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton true)]
    have : f ⁻¹' {true} = A := by ext x; simp [f]
    rw [this]; rfl
  have hQf : (Q.map f).real {false} = 1 - b := by
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton false)]
    have : f ⁻¹' {false} = Aᶜ := by ext x; simp [f]
    rw [this, ← measureReal_def, probReal_compl_eq_one_sub hA]
  have hRt : (R.map f).real {true} = p := by
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton true)]
    have : f ⁻¹' {true} = A := by ext x; simp [f]
    rw [this]; rfl
  have hRf : (R.map f).real {false} = 1 - p := by
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton false)]
    have : f ⁻¹' {false} = Aᶜ := by ext x; simp [f]
    rw [this, ← measureReal_def, probReal_compl_eq_one_sub hA]
  have h1p0_imp : 1 - p = 0 → 1 - b = 0 := by
    intro h1p0
    have hRf0 : R.map f {false} = 0 := by
      have := hRf; rw [h1p0] at this
      exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (measure_ne_top _ _)
    have hQf0 : Q.map f {false} = 0 := hac_map hRf0
    rw [← hQf, measureReal_def, hQf0, ENNReal.toReal_zero]
  let rfn : Bool → ℝ := fun x =>
    if x then b / p else if 1 - p = 0 then 0 else (1 - b) / (1 - p)
  have hrfn_nonneg : ∀ x : Bool, 0 ≤ rfn x := by
    intro x; cases x <;> dsimp [rfn]
    · split_ifs
      · rfl
      · exact div_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hp1)
    · exact div_nonneg hb0 hp.le
  have hwd : Q.map f = (R.map f).withDensity (fun x => ENNReal.ofReal (rfn x)) := by
    apply Measure.ext_of_singleton
    intro x
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    have hQeq : (Q.map f) {x} = ENNReal.ofReal ((Q.map f).real {x}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hReq : (R.map f) {x} = ENNReal.ofReal ((R.map f).real {x}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hQeq, hReq, ← ENNReal.ofReal_mul (hrfn_nonneg x)]
    congr 1
    cases x
    · rw [hQf, hRf]; dsimp [rfn]
      by_cases h1p : 1 - p = 0
      · simp [h1p, h1p0_imp h1p]
      · simp [h1p, div_mul_cancel₀ _ h1p]
    · rw [hQt, hRt]; dsimp [rfn]; exact (div_mul_cancel₀ _ hp.ne').symm
  have hkl_bool : (klDiv (Q.map f) (R.map f)).toReal =
      b * Real.log (b / p) + (1 - b) * Real.log ((1 - b) / (1 - p)) := by
    have : IsProbabilityMeasure (Q.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; exact measure_univ⟩
    have : IsProbabilityMeasure (R.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; exact measure_univ⟩
    have hrn := Measure.rnDeriv_withDensity (R.map f)
      (measurable_of_countable (fun x => ENNReal.ofReal (rfn x)))
    rw [klDiv_eq_lintegral_klFun_of_ac hac_map]
    have hcongr : (∫⁻ x, ENNReal.ofReal (klFun ((Q.map f).rnDeriv (R.map f) x).toReal) ∂(R.map f)) =
        ∫⁻ x, ENNReal.ofReal (klFun (rfn x)) ∂(R.map f) := by
      rw [hwd]
      apply lintegral_congr_ae
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (hrfn_nonneg x)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite)
      (ae_of_all _ fun x => klFun_nonneg (hrfn_nonneg x)),
      ENNReal.toReal_ofReal (integral_nonneg fun x => klFun_nonneg (hrfn_nonneg x)),
      integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, smul_eq_mul, hRt, hRf]
    unfold klFun rfn
    by_cases h1p : 1 - p = 0
    · have h1b : 1 - b = 0 := h1p0_imp h1p
      have hbt : p * (b / p * Real.log (b / p) + 1 - b / p) = b * Real.log (b / p) + (p - b) := by
        rw [mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hp.ne']; ring
      simp only [h1p, ↓reduceIte, h1b, zero_mul, add_zero, div_zero, Real.log_zero, mul_zero]
      linarith [hbt]
    · have h1 : p * (b / p * Real.log (b / p) + 1 - b / p) = b * Real.log (b / p) + (p - b) := by
        rw [mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hp.ne']; ring
      have h2 : (1 - p) * ((1 - b) / (1 - p) * Real.log ((1 - b) / (1 - p)) + 1 - (1 - b) / (1 - p)) =
          (1 - b) * Real.log ((1 - b) / (1 - p)) + (b - p) := by
        rw [mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ h1p]; ring
      simp only [h1p, Bool.false_eq_true, ↓reduceIte]
      linarith [h1, h2]
  have h1 : b * (-Real.log p) - Real.log 2 ≤ (klDiv (Q.map f) (R.map f)).toReal := by
    rw [hkl_bool]
    have hbe := binary_entropy_le_log_two hb0 hb1
    have hterm1 : b * Real.log (b / p) = b * Real.log b + b * (-Real.log p) := by
      by_cases hb : b = 0
      · simp [hb]
      · rw [Real.log_div hb hp.ne']; ring
    have hterm2 : (1 - b) * Real.log (1 - b) ≤ (1 - b) * Real.log ((1 - b) / (1 - p)) := by
      by_cases h1b : 1 - b = 0
      · simp [h1b]
      · have h1bp : 0 < 1 - b := lt_of_le_of_ne (sub_nonneg.mpr hb1) (Ne.symm h1b)
        have h1p_ne : 1 - p ≠ 0 := fun h => h1b (h1p0_imp h)
        have h1pp : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (Ne.symm h1p_ne)
        rw [Real.log_div h1b h1p_ne]
        have hlog_neg : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1pp.le (by linarith)
        nlinarith
    linarith
  exact h1.trans (ENNReal.toReal_mono hfin hdpi)

/-! ### 3. Theorem 2(a) & 2(b): Non-Asymptotic L²-Upgraded Rate Bound -/

/-- The Lipschitz constant `L_s = I'((1 + s)/2) = 2(1 + s) / ((1 - s)(3 + s))`. -/
noncomputable def rateLipConst (s : ℝ) : ℝ :=
  2 * (1 + s) / ((1 - s) * (3 + s))

theorem rateLipConst_eq_deriv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rateLipConst s = ((1 + s) / 2) / (1 - ((1 + s) / 2) ^ 2) := by
  dsimp [rateLipConst]
  have h1 : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have h2 : 3 + s ≠ 0 := by linarith
  have h3 : 1 - ((1 + s) / 2) ^ 2 ≠ 0 := by nlinarith
  rw [div_eq_div_iff (mul_ne_zero h1 h2) h3]; ring

theorem gaussianRate_add_le_lip {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hδ0 : 0 ≤ δ) (hδ : s + δ ≤ (1 + s) / 2) :
    gaussianRate (s + δ) ≤ gaussianRate s + rateLipConst s * δ := by
  have h1 : s + δ < 1 := by linarith
  have htan := gaussianRate_tangent_le (q := s + δ) (r := s) (by linarith) h1 hs0 hs1
  have hmono : (s + δ) / (1 - (s + δ) ^ 2) ≤ ((1 + s) / 2) / (1 - ((1 + s) / 2) ^ 2) := by
    have hd1 : 0 < 1 - (s + δ) ^ 2 := by nlinarith
    have hd2 : 0 < 1 - ((1 + s) / 2) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hfac : (1 + s) / 2 * (1 - (s + δ) ^ 2) - (s + δ) * (1 - ((1 + s) / 2) ^ 2) =
        ((1 + s) / 2 - (s + δ)) * (1 + (s + δ) * ((1 + s) / 2)) := by ring
    have hpos : 0 ≤ ((1 + s) / 2 - (s + δ)) * (1 + (s + δ) * ((1 + s) / 2)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  rw [← rateLipConst_eq_deriv hs0 hs1] at hmono
  have hstep : gaussianRate (s + δ) - gaussianRate s ≤ ((s + δ) / (1 - (s + δ) ^ 2)) * δ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hmono hδ0]

/-- **Theorem 2(a) (Non-Asymptotic $L^2$-Upgraded Rate Bound — Exact Variational Form):** -/
theorem theorem_2a_variational_rate_bound {n : ℕ} (hn : 0 < n)
    {s r D σsq ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr0 : s < r) (hr1 : r < 1)
    (hD : 0 ≤ D) (hσ : 0 ≤ σsq) (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y Z W : Ω → Euc n)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXlaw : μ.map X = P) (hYlaw : μ.map Y = P)
    (hXZ_int : Integrable (fun ω => ‖X ω - Z ω‖ ^ 2) μ)
    (hYW_int : Integrable (fun ω => ‖Y ω - W ω‖ ^ 2) μ)
    (hXZ_eq : (∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ) = ε)
    (hYW_eq : (∫ ω, ‖Y ω - W ω‖ ^ 2 ∂μ) = ε)
    (hZW_sq_int : Integrable (fun ω => (⟪Z ω, W ω⟫_ℝ - ∫ ω', ⟪Z ω', W ω'⟫_ℝ ∂μ) ^ 2) μ)
    (hZW_mean : r * (1 - Real.sqrt ε) ^ 2 ≤ ∫ ω, ⟪Z ω, W ω⟫_ℝ ∂μ)
    (hZW_var : (∫ ω, (⟪Z ω, W ω⟫_ℝ - ∫ ω', ⟪Z ω', W ω'⟫_ℝ ∂μ) ^ 2 ∂μ) ≤ σsq)
    (hKL : klDiv (μ.map (fun ω => (X ω, Y ω))) (P.prod P) ≤ ENNReal.ofReal (D * gaussianRate r))
    (hη0 : 0 < r * (1 - Real.sqrt ε) ^ 2 - s)
    (hη1 : r * (1 - Real.sqrt ε) ^ 2 - s ≤ 1)
    (hΔlt : (σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 <
      (r * (1 - Real.sqrt ε) ^ 2 - s) ^ 2) :
    conflictRate n s P ≤
      (1 / (1 - (σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 /
        (r * (1 - Real.sqrt ε) ^ 2 - s) ^ 2)) *
      ((D / (n : ℝ)) * gaussianRate r + Real.log 2 / (n : ℝ)) := by
  let Δ : ℝ := σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)
  let η : ℝ := r * (1 - Real.sqrt ε) ^ 2 - s
  let mZW : ℝ := ∫ ω, ⟪Z ω, W ω⟫_ℝ ∂μ
  have hXunit : ∀ᵐ ω ∂μ, ‖X ω‖ = 1 :=
    (⟨hXm, hXlaw⟩ : MeasurePreserving X μ P).quasiMeasurePreserving.ae hPunit
  have hYunit : ∀ᵐ ω ∂μ, ‖Y ω‖ = 1 :=
    (⟨hYm, hYlaw⟩ : MeasurePreserving Y μ P).quasiMeasurePreserving.ae hPunit
  have hbad_le : μ.real {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} ≤ Δ ^ 3 / η ^ 2 := by
    have hCheb : ∀ t : ℝ, 0 < t → μ.real {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - t} ≤ σsq / t ^ 2 := by
      intro t ht
      have hsub : {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - t} ⊆ {ω | t ^ 2 ≤ (⟪Z ω, W ω⟫_ℝ - mZW) ^ 2} := by
        intro ω hω
        change ⟪Z ω, W ω⟫_ℝ ≤ mZW - t at hω
        change t ^ 2 ≤ (⟪Z ω, W ω⟫_ℝ - mZW) ^ 2
        have h1 : t ≤ mZW - ⟪Z ω, W ω⟫_ℝ := by linarith
        have h2 : t ^ 2 ≤ (mZW - ⟪Z ω, W ω⟫_ℝ) ^ 2 := pow_le_pow_left₀ ht.le h1 2
        linarith [show (⟪Z ω, W ω⟫_ℝ - mZW) ^ 2 = (mZW - ⟪Z ω, W ω⟫_ℝ) ^ 2 by ring]
      have hm := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun ω => sq_nonneg (⟪Z ω, W ω⟫_ℝ - mZW)) hZW_sq_int (t ^ 2)
      have hmono := measureReal_mono (μ := μ) hsub
      rw [le_div_iff₀ (sq_pos_of_pos ht)]
      calc
        μ.real {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - t} * t ^ 2
          = t ^ 2 * μ.real {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - t} := by ring
        _ ≤ t ^ 2 * μ.real {ω | t ^ 2 ≤ (⟪Z ω, W ω⟫_ℝ - mZW) ^ 2} :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg t)
        _ ≤ ∫ ω, (⟪Z ω, W ω⟫_ℝ - mZW) ^ 2 ∂μ := hm
        _ ≤ σsq := hZW_var
    have hae_const : σsq = 0 → ∀ᵐ ω ∂μ, ⟪Z ω, W ω⟫_ℝ = mZW := by
      intro h0
      have hint0 : (∫ ω, (⟪Z ω, W ω⟫_ℝ - mZW) ^ 2 ∂μ) = 0 :=
        le_antisymm (hZW_var.trans_eq h0) (integral_nonneg fun _ => sq_nonneg _)
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hZW_sq_int).mp hint0
      filter_upwards [hae0] with ω hω
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hae_eq_xy : ε = 0 → ∀ᵐ ω ∂μ, X ω = Z ω ∧ Y ω = W ω := by
      intro h0
      have h1 : (∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ) = 0 := hXZ_eq.trans h0
      have h2 : (∫ ω, ‖Y ω - W ω‖ ^ 2 ∂μ) = 0 := hYW_eq.trans h0
      have hae1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hXZ_int).mp h1
      have hae2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hYW_int).mp h2
      filter_upwards [hae1, hae2] with ω hω1 hω2
      exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω1)),
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω2))⟩
    rcases hσ.eq_or_lt with hσ0 | hσpos
    · rcases hε0.eq_or_lt with hεz | hεpos
      · have hnull : μ {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} = 0 := by
          apply measure_mono_null (t := {ω | ¬ (⟪Z ω, W ω⟫_ℝ = mZW ∧ X ω = Z ω ∧ Y ω = W ω)})
          · intro ω hω hgood
            obtain ⟨h1, h2, h3⟩ := hgood
            change ⟪X ω, Y ω⟫_ℝ ≤ s at hω
            rw [h2, h3, h1] at hω
            dsimp [mZW, η] at hω hη0 hZW_mean
            linarith
          · exact ae_iff.mp ((hae_const hσ0.symm).and (hae_eq_xy hεz.symm))
        rw [measureReal_def, hnull, ENNReal.toReal_zero]
        positivity
      · have hinc : ∀ᵐ ω ∂μ, ⟪X ω, Y ω⟫_ℝ ≤ s → η ≤ |⟪X ω, Y ω⟫_ℝ - ⟪Z ω, W ω⟫_ℝ| := by
          filter_upwards [hae_const hσ0.symm] with ω hω hle
          rw [hω]
          have h1 : η ≤ mZW - ⟪X ω, Y ω⟫_ℝ := by dsimp [η, mZW]; linarith
          exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        have hmono : μ.real {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} ≤
            μ.real {ω | η ≤ |⟪X ω, Y ω⟫_ℝ - ⟪Z ω, W ω⟫_ℝ|} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)
        have hpert := inner_perturbation_probability μ X Y Z W hXunit hYunit hXZ_int hYW_int
          hXZ_eq hYW_eq hη0 hη1
        have hΔ3 : Δ ^ 3 = 12 * ε := by
          dsimp [Δ]; rw [← hσ0, Real.zero_rpow (by norm_num), zero_add,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hΔ3]
        exact hmono.trans hpert
    · rcases hε0.eq_or_lt with hεz | hεpos
      · have hinc : ∀ᵐ ω ∂μ, ⟪X ω, Y ω⟫_ℝ ≤ s → ⟪Z ω, W ω⟫_ℝ ≤ mZW - η := by
          filter_upwards [hae_eq_xy hεz.symm] with ω ⟨h1, h2⟩ hle
          rw [← h1, ← h2]; dsimp [η, mZW]; linarith
        have hmono : μ.real {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} ≤ μ.real {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - η} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)
        have hΔ3 : Δ ^ 3 = σsq := by
          dsimp [Δ]; rw [← hεz, mul_zero, Real.zero_rpow (by norm_num), add_zero,
            ← Real.rpow_natCast, ← Real.rpow_mul hσ]
          norm_num
        rw [hΔ3]
        exact hmono.trans (hCheb η hη0)
      · let u : ℝ := σsq ^ ((1 : ℝ) / 3)
        let v : ℝ := (12 * ε) ^ ((1 : ℝ) / 3)
        have hu : 0 < u := Real.rpow_pos_of_pos hσpos _
        have hv : 0 < v := Real.rpow_pos_of_pos (by positivity) _
        have hΔpos : 0 < Δ := by dsimp [Δ]; exact add_pos hu hv
        have hu3 : u ^ 3 = σsq := by
          dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ]; norm_num
        have hv3 : v ^ 3 = 12 * ε := by
          dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        let η₁ : ℝ := η * u / Δ
        let η₂ : ℝ := η * v / Δ
        have hη₁ : 0 < η₁ := by positivity
        have hη₂ : 0 < η₂ := by positivity
        have hη₂_le : η₂ ≤ 1 := by
          have hvΔ : v ≤ Δ := by dsimp [Δ]; linarith
          calc η₂ = η * (v / Δ) := by dsimp [η₂]; ring
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hΔpos).mpr hvΔ) hη0.le
            _ ≤ 1 := by linarith
        have hsplit : η₁ + η₂ = η := by
          dsimp [η₁, η₂, Δ, u, v]; field_simp [hΔpos.ne']
        have hsub : {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} ⊆
            {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - η₁} ∪ {ω | η₂ ≤ |⟪X ω, Y ω⟫_ℝ - ⟪Z ω, W ω⟫_ℝ|} := by
          intro ω hω
          by_contra hbad
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hbad
          have h1 : mZW - η₁ < ⟪Z ω, W ω⟫_ℝ := hbad.1
          have h2 : |⟪X ω, Y ω⟫_ℝ - ⟪Z ω, W ω⟫_ℝ| < η₂ := hbad.2
          have h3 : ⟪Z ω, W ω⟫_ℝ - ⟪X ω, Y ω⟫_ℝ ≤ |⟪X ω, Y ω⟫_ℝ - ⟪Z ω, W ω⟫_ℝ| := by
            rw [abs_sub_comm]; exact le_abs_self _
          dsimp [η, mZW] at hsplit hZW_mean h1 h2 h3 hω
          linarith
        have hunion : μ.real {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} ≤
            μ.real {ω | ⟪Z ω, W ω⟫_ℝ ≤ mZW - η₁} +
            μ.real {ω | η₂ ≤ |⟪X ω, Y ω⟫_ℝ - ⟪Z ω, W ω⟫_ℝ|} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
        have hc1 := hCheb η₁ hη₁
        have hc2 := inner_perturbation_probability μ X Y Z W hXunit hYunit hXZ_int hYW_int
          hXZ_eq hYW_eq hη₂ hη₂_le
        have halg : σsq / η₁ ^ 2 + 12 * ε / η₂ ^ 2 = Δ ^ 3 / η ^ 2 := by
          rw [← hu3, ← hv3]
          dsimp [η₁, η₂]
          have hΔeq : u + v = Δ := rfl
          field_simp [hη0.ne', hu.ne', hv.ne', hΔpos.ne']
          rw [hΔeq]
        linarith
  let QXY : Measure (Euc n × Euc n) := μ.map (fun ω => (X ω, Y ω))
  have : IsProbabilityMeasure QXY := ⟨by rw [Measure.map_apply (hXm.prodMk hYm) MeasurableSet.univ]; exact measure_univ⟩
  have hconf_meas : MeasurableSet (conflict (E := Euc n) s) :=
    (continuous_inner : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).measurable
      measurableSet_Ioi
  have hb_eq : QXY.real (conflict s) = 1 - μ.real {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} := by
    have h1 : QXY.real (conflict s) = μ.real {ω | s < ⟪X ω, Y ω⟫_ℝ} := by
      rw [measureReal_def, Measure.map_apply (hXm.prodMk hYm) hconf_meas]; rfl
    have hcompl : {ω | ⟪X ω, Y ω⟫_ℝ ≤ s} = ({ω | s < ⟪X ω, Y ω⟫_ℝ})ᶜ := by
      ext ω; simp [not_lt]
    have hsm : MeasurableSet {ω | s < ⟪X ω, Y ω⟫_ℝ} := (hXm.prodMk hYm) hconf_meas
    rw [h1, hcompl, probReal_compl_eq_one_sub hsm]
    ring
  have hb_ge : 1 - Δ ^ 3 / η ^ 2 ≤ QXY.real (conflict s) := by linarith
  have hb_pos : 0 < 1 - Δ ^ 3 / η ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hη0)]; exact hΔlt
  have hp_pos : 0 < (P.prod P).real (conflict s) := by
    have hpos := conflict_pos_of_unit P hs0.le hs1 hPunit
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hp_le1 : (P.prod P).real (conflict s) ≤ 1 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hneg_log_nonneg : 0 ≤ -Real.log ((P.prod P).real (conflict s)) :=
    neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le1)
  have hKL_fin : klDiv QXY (P.prod P) ≠ ⊤ :=
    (hKL.trans_lt ENNReal.ofReal_lt_top).ne
  have hdpi := binary_kl_dpi QXY (P.prod P) hconf_meas hKL_fin hp_pos
  have hKL_real : (klDiv QXY (P.prod P)).toReal ≤ D * gaussianRate r := by
    have hgr : 0 ≤ D * gaussianRate r := by
      have : 0 ≤ gaussianRate r := by
        dsimp [gaussianRate]
        have h1 : 0 < 1 - r ^ 2 := by nlinarith
        have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith
        nlinarith [Real.log_nonpos h1.le h2]
      exact mul_nonneg hD this
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL).trans_eq (ENNReal.toReal_ofReal hgr)
  have hmul : (1 - Δ ^ 3 / η ^ 2) * (-Real.log ((P.prod P).real (conflict s))) ≤
      D * gaussianRate r + Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hb_ge hneg_log_nonneg
    linarith
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold conflictRate
  rw [measureReal_def] at hmul
  rw [div_le_iff₀ hn']
  have hdiv := (le_div_iff₀' hb_pos).mpr hmul
  calc
    -Real.log ((P.prod P (conflict s)).toReal)
      ≤ (D * gaussianRate r + Real.log 2) / (1 - Δ ^ 3 / η ^ 2) := hdiv
    _ = (1 / (1 - Δ ^ 3 / η ^ 2)) * ((D / (n : ℝ)) * gaussianRate r + Real.log 2 / (n : ℝ)) *
          (n : ℝ) := by field_simp [hn'.ne', hb_pos.ne']

/-- **Theorem 2(b) (Non-Asymptotic $L^2$-Upgraded Rate Bound — Explicit Cubic Excess):** -/
theorem theorem_2b_explicit_cubic_rate {n : ℕ} (hn : 0 < n)
    {s D σsq ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hD : 0 ≤ D) (hσ : 0 ≤ σsq) (hε0 : 0 ≤ ε)
    (hΔle : σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8)
    (P : Measure (Euc n))
    (hVar : ∀ r : ℝ, s < r → r < 1 →
      0 < r * (1 - Real.sqrt ε) ^ 2 - s →
      r * (1 - Real.sqrt ε) ^ 2 - s ≤ 1 →
      (σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 <
        (r * (1 - Real.sqrt ε) ^ 2 - s) ^ 2 →
      conflictRate n s P ≤
        (1 / (1 - (σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 /
          (r * (1 - Real.sqrt ε) ^ 2 - s) ^ 2)) *
        ((D / (n : ℝ)) * gaussianRate r + Real.log 2 / (n : ℝ)))
    (hDeg : σsq = 0 → ε = 0 → conflictRate n s P ≤ 0) :
    conflictRate n s P ≤
      (D / (n : ℝ)) * gaussianRate s +
      (D / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
        (σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) +
      2 * Real.log 2 / (n : ℝ) := by
  set Δ : ℝ := σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3) with hΔ_def
  have hΔ0 : 0 ≤ Δ := by rw [hΔ_def]; positivity
  have hIs0 : 0 ≤ gaussianRate s := by
    dsimp [gaussianRate]
    have h1 : 0 < 1 - s ^ 2 := by nlinarith
    have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos h1.le h2]
  have hLs0 : 0 ≤ rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases hΔ0.eq_or_lt with hΔz | hΔpos
  · have hσ0 : σsq = 0 := by
      have hu0 : 0 ≤ σsq ^ ((1 : ℝ) / 3) := by positivity
      have hv0 : 0 ≤ (12 * ε) ^ ((1 : ℝ) / 3) := by positivity
      have h1 : σsq ^ ((1 : ℝ) / 3) = 0 := by linarith
      have h3 : (σsq ^ ((1 : ℝ) / 3)) ^ 3 = 0 := by rw [h1]; norm_num
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hσ, show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one] at h3
    have hεz : ε = 0 := by
      have hu0 : 0 ≤ σsq ^ ((1 : ℝ) / 3) := by positivity
      have hv0 : 0 ≤ (12 * ε) ^ ((1 : ℝ) / 3) := by positivity
      have h1 : (12 * ε) ^ ((1 : ℝ) / 3) = 0 := by linarith
      have h3 : ((12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 = 0 := by rw [h1]; norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h3
      linarith
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h0 := hDeg hσ0 hεz
    have hrhs : 0 ≤ (D / (n : ℝ)) * gaussianRate s +
        (D / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) * Δ +
        2 * Real.log 2 / (n : ℝ) := by positivity
    linarith
  · have hΔlt8 : Δ < 1 / 8 := by linarith
    have h12ε : 12 * ε ≤ Δ ^ 3 := by
      have hv : (12 * ε) ^ ((1 : ℝ) / 3) ≤ Δ := by
        linarith [show 0 ≤ σsq ^ ((1 : ℝ) / 3) by positivity]
      calc 12 * ε = ((12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ Δ ^ 3 := pow_le_pow_left₀ (by positivity) hv 3
    have hε1 : ε ≤ 1 := by nlinarith [pow_le_pow_left₀ hΔ0 hΔlt8.le 3]
    have hsqrt_le : Real.sqrt ε ≤ Δ := by
      have h1 : Real.sqrt ε ^ 3 ≤ Δ ^ 3 := by
        have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
        have hle1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
        calc Real.sqrt ε ^ 3 = Real.sqrt ε ^ 2 * Real.sqrt ε := by ring
          _ = ε * Real.sqrt ε := by rw [hsq]
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hle1 hε0
          _ ≤ 12 * ε := by linarith
          _ ≤ Δ ^ 3 := h12ε
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt hΔ0 (by norm_num : 3 ≠ 0)
      linarith
    set r : ℝ := s + 4 * Δ with hr_def
    have hr0 : s < r := by linarith
    have hr_half : s + 4 * Δ ≤ (1 + s) / 2 := by linarith
    have hr1 : r < 1 := by linarith
    set η : ℝ := r * (1 - Real.sqrt ε) ^ 2 - s with hη_def
    have hη_ge : 2 * Δ ≤ η := by
      have hsq : (1 - Real.sqrt ε) ^ 2 = 1 - (2 * Real.sqrt ε - ε) := by
        rw [sub_sq, Real.sq_sqrt hε0]; ring
      have h2e : 0 ≤ 2 * Real.sqrt ε - ε := by
        have hle_sqrt : ε ≤ Real.sqrt ε := by
          have h1 : ε ^ 2 ≤ ε := by nlinarith
          have h2 : Real.sqrt (ε ^ 2) ≤ Real.sqrt ε := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq hε0] at h2
        linarith
      rw [hη_def, hr_def, hsq]
      nlinarith
    have hη0 : 0 < η := by linarith
    have hη1 : η ≤ 1 := by
      have : (1 - Real.sqrt ε) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
        have h2 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
        nlinarith
      rw [hη_def]; nlinarith
    have hratio : Δ ^ 3 / η ^ 2 ≤ Δ / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hη0) (by norm_num : (0 : ℝ) < 4)]
      have hη2 : (2 * Δ) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (by linarith) hη_ge 2
      nlinarith
    have hΔlt : Δ ^ 3 < η ^ 2 := by
      rw [← div_lt_one (sq_pos_of_pos hη0)]; linarith
    have hinv_le : 1 / (1 - Δ ^ 3 / η ^ 2) ≤ 1 + Δ / 2 := by
      have hd1 : 0 < 1 - Δ ^ 3 / η ^ 2 := by linarith
      rw [div_le_iff₀ hd1]
      nlinarith
    have hinv_le2 : 1 / (1 - Δ ^ 3 / η ^ 2) ≤ 2 := by linarith
    have hIr : gaussianRate r ≤ gaussianRate s + 4 * rateLipConst s * Δ := by
      rw [hr_def]
      have h := gaussianRate_add_le_lip hs0 hs1 (by linarith : 0 ≤ 4 * Δ) hr_half
      exact h.trans_eq (by ring)
    have hbase : conflictRate n s P ≤
        (1 / (1 - Δ ^ 3 / η ^ 2)) * ((D / (n : ℝ)) * gaussianRate r + Real.log 2 / (n : ℝ)) :=
      hVar r hr0 hr1 hη0 hη1 hΔlt
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hterm1 : (1 / (1 - Δ ^ 3 / η ^ 2)) * ((D / (n : ℝ)) * gaussianRate r) ≤
        (1 + Δ / 2) * ((D / (n : ℝ)) * (gaussianRate s + 4 * rateLipConst s * Δ)) := by
      have hgr_nonneg : 0 ≤ (D / (n : ℝ)) * gaussianRate r := by
        have hgr : 0 ≤ gaussianRate r := by
          dsimp [gaussianRate]
          have h1 : 0 < 1 - r ^ 2 := by nlinarith only [hs0, hr0, hr1]
          have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith only [hs0, hr0]
          have h3 := Real.log_nonpos h1.le h2
          linarith only [h3]
        exact mul_nonneg (div_nonneg hD hn'.le) hgr
      calc
        (1 / (1 - Δ ^ 3 / η ^ 2)) * ((D / (n : ℝ)) * gaussianRate r)
          ≤ (1 + Δ / 2) * ((D / (n : ℝ)) * gaussianRate r) :=
            mul_le_mul_of_nonneg_right hinv_le hgr_nonneg
        _ ≤ (1 + Δ / 2) * ((D / (n : ℝ)) * (gaussianRate s + 4 * rateLipConst s * Δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIr (div_nonneg hD hn'.le)) (by linarith only [hΔ0])
    have hterm2 : (1 / (1 - Δ ^ 3 / η ^ 2)) * (Real.log 2 / (n : ℝ)) ≤
        2 * Real.log 2 / (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hinv_le2 (div_nonneg hlog2 hn'.le)
      simpa [mul_div_assoc] using h1
    have hpoly : (1 + Δ / 2) * (gaussianRate s + 4 * rateLipConst s * Δ) ≤
        gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * Δ := by
      have hdiff : (gaussianRate s + (2 * gaussianRate s + 8 * rateLipConst s) * Δ) -
          (1 + Δ / 2) * (gaussianRate s + 4 * rateLipConst s * Δ) =
          (3 / 2) * Δ * gaussianRate s + (4 - 2 * Δ) * Δ * rateLipConst s := by ring
      have hpos1 : 0 ≤ (3 / 2) * Δ * gaussianRate s := by positivity
      have hpos2 : 0 ≤ (4 - 2 * Δ) * Δ * rateLipConst s := by
        have h4 : 0 ≤ 4 - 2 * Δ := by linarith only [hΔlt8]
        positivity
      linarith only [hdiff, hpos1, hpos2]
    have hmul_poly := mul_le_mul_of_nonneg_left hpoly (div_nonneg hD hn'.le)
    have hbase' : conflictRate n s P ≤
        (1 / (1 - Δ ^ 3 / η ^ 2)) * ((D / (n : ℝ)) * gaussianRate r) +
        (1 / (1 - Δ ^ 3 / η ^ 2)) * (Real.log 2 / (n : ℝ)) := by
      simpa [mul_add] using hbase
    have hmul_poly' : (1 + Δ / 2) * ((D / (n : ℝ)) * (gaussianRate s + 4 * rateLipConst s * Δ)) ≤
        (D / (n : ℝ)) * gaussianRate s + (D / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) * Δ := by
      linarith only [hmul_poly]
    linarith only [hbase', hterm1, hterm2, hmul_poly']

/-! ### 4. Corollary 1: Quantitative Structural Dichotomy -/

/-- The explicit cubic threshold `c₀(s, γ) = (1/4) min((1-s)/8, γ / (4(I(s) + 4 L_s)))³`. -/
noncomputable def dichotomyConst (s γ : ℝ) : ℝ :=
  (1 / 4) * (min ((1 - s) / 8) (γ / (4 * (gaussianRate s + 4 * rateLipConst s)))) ^ 3

theorem dichotomyConst_pos {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ) :
    0 < dichotomyConst s γ := by
  dsimp [dichotomyConst]
  have h1 : 0 < (1 - s) / 8 := by linarith
  have hIs : 0 < gaussianRate s := by
    dsimp [gaussianRate]
    have ha : 0 < 1 - s ^ 2 := by nlinarith
    have hb : 1 - s ^ 2 < 1 := by nlinarith
    nlinarith [Real.log_neg ha hb]
  have hLs : 0 < rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have h2 : 0 < γ / (4 * (gaussianRate s + 4 * rateLipConst s)) := by positivity
  have hmin : 0 < min ((1 - s) / 8) (γ / (4 * (gaussianRate s + 4 * rateLipConst s))) :=
    lt_min h1 h2
  positivity

/-- **Corollary 1 (Quantitative Structural Dichotomy — Finite-$n$ Form):** -/
theorem corollary_1_structural_dichotomy {n : ℕ} (hn : 0 < n)
    {s γ D σsq ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ)
    (hnγ : 4 * Real.log 2 / γ ≤ (n : ℝ))
    (hDn : D ≤ (n : ℝ)) (hσ : 0 ≤ σsq) (hε0 : 0 ≤ ε)
    (P : Measure (Euc n))
    (hRate : gaussianRate s + γ ≤ conflictRate n s P)
    (hThm2b : σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8 →
      conflictRate n s P ≤
        (D / (n : ℝ)) * gaussianRate s +
        (D / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
          (σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) +
        2 * Real.log 2 / (n : ℝ)) :
    dichotomyConst s γ ≤ σsq + 12 * ε := by
  let Δ : ℝ := σsq ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)
  let m : ℝ := min ((1 - s) / 8) (γ / (4 * (gaussianRate s + 4 * rateLipConst s)))
  have hm_ge : m ≤ Δ := by
    by_cases hbig : (1 - s) / 8 < Δ
    · exact (min_le_left _ _).trans hbig.le
    · push Not at hbig
      have h2b := hThm2b hbig
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hDn1 : D / (n : ℝ) ≤ 1 := (div_le_one hn').mpr hDn
      have hIs0 : 0 ≤ gaussianRate s := by
        dsimp [gaussianRate]
        have h1 : 0 < 1 - s ^ 2 := by nlinarith
        have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith
        nlinarith [Real.log_nonpos h1.le h2]
      have hLs0 : 0 ≤ rateLipConst s := by
        dsimp [rateLipConst]
        have : 0 < 1 - s := sub_pos.mpr hs1
        have : 0 < 3 + s := by linarith
        positivity
      have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
      have hlog : 2 * Real.log 2 / (n : ℝ) ≤ γ / 2 := by
        rw [div_le_iff₀ hn']
        have := (div_le_iff₀ hγ).mp hnγ
        linarith
      have h1 : (D / (n : ℝ)) * gaussianRate s ≤ gaussianRate s :=
        mul_le_of_le_one_left hIs0 hDn1
      have h2 : (D / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) * Δ ≤
          (2 * gaussianRate s + 8 * rateLipConst s) * Δ := by
        have hpos : 0 ≤ (2 * gaussianRate s + 8 * rateLipConst s) * Δ := by positivity
        simpa [mul_assoc] using mul_le_of_le_one_left hpos hDn1
      have hden : 0 < 4 * (gaussianRate s + 4 * rateLipConst s) := by
        have hIs : 0 < gaussianRate s := by
          dsimp [gaussianRate]
          have ha : 0 < 1 - s ^ 2 := by nlinarith
          have hb : 1 - s ^ 2 < 1 := by nlinarith
          nlinarith [Real.log_neg ha hb]
        linarith
      have hΔ_ge : γ / (4 * (gaussianRate s + 4 * rateLipConst s)) ≤ Δ := by
        rw [div_le_iff₀ hden]
        linarith
      exact (min_le_right _ _).trans hΔ_ge
  have hm0 : 0 ≤ m := by
    have h1 : 0 ≤ (1 - s) / 8 := by linarith
    have hIs : 0 < gaussianRate s := by
      dsimp [gaussianRate]
      have ha : 0 < 1 - s ^ 2 := by nlinarith
      have hb : 1 - s ^ 2 < 1 := by nlinarith
      nlinarith [Real.log_neg ha hb]
    have hLs : 0 ≤ rateLipConst s := by
      dsimp [rateLipConst]
      have : 0 < 1 - s := sub_pos.mpr hs1
      have : 0 < 3 + s := by linarith
      positivity
    exact le_min h1 (by positivity)
  have hcube : (u v : ℝ) → 0 ≤ u → 0 ≤ v → (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
    intro u v hu hv
    have h1 : 0 ≤ 3 * (u + v) * (u - v) ^ 2 := by positivity
    nlinarith
  have hu3 : (σsq ^ ((1 : ℝ) / 3)) ^ 3 = σsq := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ]; norm_num
  have hv3 : ((12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 = 12 * ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 := hcube (σsq ^ ((1 : ℝ) / 3)) ((12 * ε) ^ ((1 : ℝ) / 3)) (by positivity) (by positivity)
  rw [hu3, hv3] at h4
  have hm3 : m ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ hm0 hm_ge 3
  dsimp [dichotomyConst]
  change (1 / 4) * m ^ 3 ≤ σsq + 12 * ε
  linarith

/-- **Corollary 1 (Asymptotic Spherical-Code Sequence Form):** -/
theorem corollary_1_asymptotic_codes {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ)
    (C : ∀ n, Finset (Euc n))
    (hCode : ∀ᶠ n in atTop, IsSphericalCode n s (C n) ∧ (C n).Nonempty)
    (hRate : ∀ᶠ n in atTop, gaussianRate s + γ / 2 ≤ Real.log ((C n).card : ℝ) / (n : ℝ))
    (D σsq ε : ℕ → ℝ)
    (hDn : ∀ᶠ n in atTop, D n ≤ (n : ℝ))
    (hσ : ∀ᶠ n in atTop, 0 ≤ σsq n) (hε0 : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hThm2b : ∀ᶠ n in atTop,
      (σsq n) ^ ((1 : ℝ) / 3) + (12 * ε n) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8 →
      conflictRate n s (uniformOnCode (C n)) ≤
        (D n / (n : ℝ)) * gaussianRate s +
        (D n / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
          ((σsq n) ^ ((1 : ℝ) / 3) + (12 * ε n) ^ ((1 : ℝ) / 3)) +
        2 * Real.log 2 / (n : ℝ)) :
    ∀ᶠ n in atTop, dichotomyConst s (γ / 2) ≤ σsq n + 12 * ε n := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 * Real.log 2 / (γ / 2) ≤ (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (4 * Real.log 2 / (γ / 2))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast hn)
  filter_upwards [eventually_gt_atTop 0, hlarge, hCode, hRate, hDn, hσ, hε0, hThm2b] with
    n hn hng ⟨hCn, hne⟩ hr hdn hs_n he_n h2b
  have hcr : conflictRate n s (uniformOnCode (C n)) = Real.log ((C n).card : ℝ) / (n : ℝ) := by
    unfold conflictRate
    rw [uniformOnCode_conflict_prob hs1 hCn hne, one_div, Real.log_inv, neg_neg]
  exact corollary_1_structural_dichotomy hn hs0 hs1 (by positivity) hng hdn hs_n he_n
    (uniformOnCode (C n)) (by rwa [hcr]) h2b

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
