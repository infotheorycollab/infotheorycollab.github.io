import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy
import InfoTheory.Bridge.EntropyPower
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hybrid Entropy Monotonicity on `ℝ × Γ` (Proposition 1)

This module proves **Proposition 1** (`prop:hybrid`) of *Discrete Entropy Power Inequalities:
Subgroup Transfer, All-Order Thresholds, and Discrete Gaussian Obstructions*:
for any finite abelian group `Γ` and i.i.d. random variables `V_i = (Y_i, C_i)` on `ℝ × Γ`
whose conditional densities given `C_1 = c` are bounded and compactly supported,
writing `T_k^hyb := ∑_{i=1}^k V_i` and `Σ_k := ∑_{i=1}^k C_i`, for every `n ≥ 1`:
`h(T_{n+1}^hyb) - h(T_n^hyb) ≥ b_n + H(Σ_{n+1}) - H(Σ_n) ≥ b_n`.

Key ingredients:
1. **ABBN ANOVA variance-drop lemma** (`abbn_variance_drop`) proved by direct induction on `m`
   on the product probability space `(Fin m → Ω, Measure.pi μ)`.
2. **Score-projection identity** on `ℝ × Γ` via `Bridge.hasDerivAt_awgnOutputDensity_pdf`
   and Cauchy–Schwarz, yielding `(n + 1) J_mix(T_{n+1}^t) ≤ n J_mix(T_n^t)`.
3. **De Bruijn's identity** (`Bridge.de_bruijn_identity`), continuity at `t = 0`
   (`Bridge.diffEntropy_awgnOutput_tendsto_zero`), and Gaussian large-`t` asymptotics
   (`Bridge.tendsto_awgnDiffEntropy_sub_gaussian`).
-/

open MeasureTheory Filter Topology InfoTheory.Bridge
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

section ABBNVarianceDrop

/-- Helper: `Integrable` on `Finset` sum. -/
private lemma hm_integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (integrable_zero α ℝ μ)
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hm_integral_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (hm_integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma hm_memLp_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (memLp_zero (p := 2) (μ := μ) (E := ℝ))
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hm_tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hm_lintegral_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha, lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma hm_awgn_congr_time (f : Density 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    awgnOutputDensity f a ha = awgnOutputDensity f b hb := by
  subst h; rfl

private lemma hm_density_ext {d₁ d₂ : Density 1} (h : d₁.pdf = d₂.pdf) : d₁ = d₂ := by
  cases d₁; cases d₂; congr

private lemma hm_integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)]

/-- Elementary Cauchy–Schwarz for a finite sum of reals: `(∑_{j : Fin m} u j)^2 ≤ m * ∑_j (u j)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {m : ℕ} (u : Fin m → ℝ) :
    (∑ j : Fin m, u j) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, (u j) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 =
      2 * ((m : ℝ) * ∑ j : Fin m, (u j) ^ 2 - (∑ j : Fin m, u j) ^ 2) := by
    have h1 : ∀ i j : Fin m, (u i - u j) ^ 2 = (u i) ^ 2 + (u j) ^ 2 - 2 * (u i * u j) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← sq]
    ring
  linarith

/-- Elementary weighted Young's inequality: for `k ≥ 1` and `u, v : ℝ`,
    `(u + v)^2 ≤ (k + 1) * u^2 + ((k + 1) / k) * v^2`. -/
lemma sq_add_le_weighted {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    (u + v) ^ 2 ≤ ((k : ℝ) + 1) * u ^ 2 + (((k : ℝ) + 1) / (k : ℝ)) * v ^ 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsq : 0 ≤ ((k : ℝ) * u - v) ^ 2 / (k : ℝ) := div_nonneg (sq_nonneg _) hkpos.le
  have hEq : ((k : ℝ) + 1) * u ^ 2 + (((k : ℝ) + 1) / (k : ℝ)) * v ^ 2 - (u + v) ^ 2 =
      ((k : ℝ) * u - v) ^ 2 / (k : ℝ) := by
    field_simp [hkpos.ne']; ring
  linarith

set_option maxHeartbeats 400000 in
/-- **ABBN / Madiman–Barron ANOVA Variance-Drop Lemma**:
    On a finite product probability space `(Fin m → Ω, μ^m)` (with `m ≥ 1`), if `ψ : Fin m → (Fin m → Ω) → ℝ`
    satisfies that for every `j`, `ψ j` is `L²` (in `MemLp 2`), has mean zero (`∫ ψ j = 0`),
    and does not depend on coordinate `j`, then
    `∫ x, (∑ j, ψ j x)^2 ∂μ^m ≤ (m - 1) * ∑ j, ∫ x, (ψ j x)^2 ∂μ^m`.

    Proved by direct induction on `m` using the orthogonal decomposition along coordinate `0`:
    `ψ_j = a_j + b_j` with `a_j = E_0[ψ_j]` and `b_j = ψ_j - a_j`. -/
theorem abbn_variance_drop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (ψ : Fin m → (Fin m → Ω) → ℝ),
      (∀ j : Fin m, MemLp (ψ j) 2 (Measure.pi fun _ : Fin m => μ)) →
      (∀ j : Fin m, ∫ x, ψ j x ∂(Measure.pi fun _ : Fin m => μ) = 0) →
      (∀ (j : Fin m) (x x' : Fin m → Ω), (∀ i : Fin m, i ≠ j → x i = x' i) → ψ j x = ψ j x') →
      ∫ x, (∑ j : Fin m, ψ j x) ^ 2 ∂(Measure.pi fun _ : Fin m => μ) ≤
        ((m : ℝ) - 1) * ∑ j : Fin m, ∫ x, (ψ j x) ^ 2 ∂(Measure.pi fun _ : Fin m => μ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro ψ hL2 hmean hindep
    by_cases hm0 : m = 0
    · -- Base case `m + 1 = 1`: `ψ 0` does not depend on coordinate `0`, so `ψ 0` is constant `= E[ψ 0] = 0`!
      subst hm0
      have hconst : ∀ x y : Fin 1 → Ω, ψ 0 x = ψ 0 y := fun x y =>
        hindep 0 x y fun i hi => by fin_cases i; exact absurd rfl hi
      have hzero : ∀ x : Fin 1 → Ω, ψ 0 x = 0 := by
        intro x
        have h1 : ∫ y, ψ 0 y ∂(Measure.pi fun _ : Fin 1 => μ) = ψ 0 x := by
          have : (fun y : Fin 1 → Ω => ψ 0 y) = fun _ => ψ 0 x := funext fun y => hconst y x
          rw [this, integral_const, probReal_univ, one_smul]
        linarith [hmean 0]
      simp [hzero]
    · -- Inductive step: `m ≥ 1`, split `(Fin (m + 1) → Ω)` via `MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0`
      -- into `Ω × (Fin m → Ω)` with product measure `μ.prod μm`!
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      let μm : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => μ)
      let μS : Measure (Fin (m + 1) → Ω) := Measure.pi (fun _ : Fin (m + 1) => μ)
      let e : (Fin (m + 1) → Ω) ≃ᵐ Ω × (Fin m → Ω) := MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0
      have hmp : MeasurePreserving e μS (μ.prod μm) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
      -- Define `ψ'_j(ω₀, y) := ψ j (e.symm (ω₀, y))`
      let ψ' : Fin (m + 1) → Ω × (Fin m → Ω) → ℝ := fun j p => ψ j (e.symm p)
      have hL2' : ∀ j : Fin (m + 1), MemLp (ψ' j) 2 (μ.prod μm) := fun j =>
        (hL2 j).comp_measurePreserving hmp.symm
      have hint_sq' : ∀ j : Fin (m + 1), Integrable (fun p => (ψ' j p) ^ 2) (μ.prod μm) := fun j =>
        (hL2' j).integrable_sq
      have hint_prod' : ∀ i j : Fin (m + 1), Integrable (fun p => ψ' i p * ψ' j p) (μ.prod μm) := fun i j =>
        (hL2' i).integrable_mul (hL2' j)
      have hint' : ∀ j : Fin (m + 1), Integrable (ψ' j) (μ.prod μm) := fun j =>
        (hL2' j).integrable one_le_two
      -- Notice `ψ' 0 (ω₀, y)` does NOT depend on `ω₀`! Define `g₀(y) := ψ' 0 (ω_ref, y)` via `∫ ω₀, ψ' 0 (ω₀, y) ∂μ`!
      let g₀ : (Fin m → Ω) → ℝ := fun y => ∫ ω₀, ψ' 0 (ω₀, y) ∂μ
      have hg₀_eq : ∀ p : Ω × (Fin m → Ω), ψ' 0 p = g₀ p.2 := by
        intro ⟨ω₀, y⟩
        have hconst : ∀ ω : Ω, ψ' 0 (ω, y) = ψ' 0 (ω₀, y) := fun ω => by
          apply hindep 0
          intro i hi
          revert hi
          refine Fin.cases (fun h => absurd rfl h) (fun i' _ => ?_) i
          simp [e]
        dsimp only [g₀]
        simp_rw [hconst, integral_const, probReal_univ, one_smul]
      -- For `j : Fin m`, define `a j (y) := ∫ ω₀, ψ' j.succ (ω₀, y) ∂μ` and `b j (ω₀, y) := ψ' j.succ (ω₀, y) - a j y`
      let a : Fin m → (Fin m → Ω) → ℝ := fun j y => ∫ ω₀, ψ' j.succ (ω₀, y) ∂μ
      let b : Fin m → Ω × (Fin m → Ω) → ℝ := fun j p => ψ' j.succ p - a j p.2
      -- Each `a j` is `MemLp 2 μm` (by Jensen `(∫ f dμ)^2 ≤ ∫ f^2 dμ`!)
      have ha_sq_le : ∀ j : Fin m, ∀ᵐ y ∂μm, (a j y) ^ 2 ≤ ∫ ω₀, (ψ' j.succ (ω₀, y)) ^ 2 ∂μ := by
        intro j
        filter_upwards [(hint_sq' j.succ).prod_left_ae, (hint' j.succ).prod_left_ae] with y hsq_y hint_y
        -- `0 ≤ ∫ (f - c)^2 = ∫ f^2 - c^2` for `c = ∫ f`!
        have hnn : 0 ≤ ∫ ω₀, (ψ' j.succ (ω₀, y) - a j y) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun ω₀ => (ψ' j.succ (ω₀, y) - a j y) ^ 2) =
            fun ω₀ => (ψ' j.succ (ω₀, y)) ^ 2 - 2 * a j y * ψ' j.succ (ω₀, y) + (a j y) ^ 2 := by
          funext ω₀; ring
        have hsub_int : Integrable (fun ω₀ => (ψ' j.succ (ω₀, y)) ^ 2 - 2 * a j y * ψ' j.succ (ω₀, y)) μ :=
          hsq_y.sub (hint_y.const_mul _)
        rw [hexp, integral_add hsub_int (integrable_const _),
            integral_sub hsq_y (hint_y.const_mul _), integral_const_mul, integral_const,
            probReal_univ, one_smul] at hnn
        have ha_def : ∫ ω₀, ψ' j.succ (ω₀, y) ∂μ = a j y := rfl
        rw [ha_def] at hnn
        linarith
      have ha_L2 : ∀ j : Fin m, MemLp (a j) 2 μm := by
        intro j
        have ha_asm : AEStronglyMeasurable (a j) μm := (hint' j.succ).integral_prod_right.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq ha_asm]
        refine (hint_sq' j.succ).integral_prod_right.mono' (ha_asm.pow 2) ?_
        filter_upwards [ha_sq_le j] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hy
      have ha_L2_prod : ∀ j : Fin m, MemLp (fun p : Ω × (Fin m → Ω) => a j p.2) 2 (μ.prod μm) := fun j =>
        (ha_L2 j).comp_measurePreserving MeasureTheory.measurePreserving_snd
      have hb_L2 : ∀ j : Fin m, MemLp (b j) 2 (μ.prod μm) := fun j =>
        (hL2' j.succ).sub (ha_L2_prod j)
      have hg₀_L2 : MemLp g₀ 2 μm := by
        have hg₀_asm : AEStronglyMeasurable g₀ μm := (hint' 0).integral_prod_right.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq hg₀_asm]
        have h2 : Integrable (fun y => ∫ ω₀, (ψ' 0 (ω₀, y)) ^ 2 ∂μ) μm := (hint_sq' 0).integral_prod_right
        refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
        simp_rw [hg₀_eq, integral_const, probReal_univ, one_smul]
      -- Each `a j` has mean 0 and does not depend on coordinate `j`!
      have ha_mean : ∀ j : Fin m, ∫ y, a j y ∂μm = 0 := by
        intro j
        dsimp only [a]
        rw [← MeasureTheory.integral_prod_symm _ (hint' j.succ)]
        have hEq := hmp.symm.integral_comp' (g := ψ j.succ)
        change ∫ p, ψ' j.succ p ∂(μ.prod μm) = 0
        rw [hEq]; exact hmean j.succ
      have ha_indep : ∀ (j : Fin m) (y y' : Fin m → Ω), (∀ i : Fin m, i ≠ j → y i = y' i) → a j y = a j y' := by
        intro j y y' hy
        dsimp only [a]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => ?_)
        apply hindep j.succ
        intro i hi
        revert hi
        refine Fin.cases (fun _ => by simp [e]) (fun i' hi => ?_) i
        have hi' : i' ≠ j := fun h => hi (congrArg Fin.succ h)
        simp [e, hy i' hi']
      -- Apply Induction Hypothesis to `a`!
      have hIH := ih hm1 a ha_L2 ha_mean ha_indep
      -- Orthogonality: for ANY `h : (Fin m → Ω) → ℝ` with `MemLp h 2 μm` and any `j : Fin m`,
      -- `∫ p, h p.2 * b j p ∂(μ.prod μm) = 0`!
      have horth : ∀ (h : (Fin m → Ω) → ℝ), MemLp h 2 μm → ∀ j : Fin m,
          ∫ p : Ω × (Fin m → Ω), h p.2 * b j p ∂(μ.prod μm) = 0 := by
        intro h hh j
        have hint_hb : Integrable (fun p : Ω × (Fin m → Ω) => h p.2 * b j p) (μ.prod μm) :=
          (hh.comp_measurePreserving MeasureTheory.measurePreserving_snd).integrable_mul (hb_L2 j)
        rw [MeasureTheory.integral_prod_symm _ hint_hb]
        have hzero_ae : ∀ᵐ y ∂μm, ∫ ω₀, h y * b j (ω₀, y) ∂μ = 0 := by
          filter_upwards [(hint' j.succ).prod_left_ae] with y hy
          rw [integral_const_mul]
          dsimp only [b]
          rw [integral_sub hy (integrable_const _), integral_const, probReal_univ, one_smul]
          have ha_def : ∫ ω₀, ψ' j.succ (ω₀, y) ∂μ = a j y := rfl
          rw [ha_def, sub_self, mul_zero]
        rw [integral_congr_ae hzero_ae, integral_zero]
      -- Pythagoras for each `j`: `∫ (ψ' j.succ)^2 = ∫ (a j)^2 + ∫ (b j)^2`
      have hpyth_j : ∀ j : Fin m,
          ∫ p, (ψ' j.succ p) ^ 2 ∂(μ.prod μm) =
            (∫ y, (a j y) ^ 2 ∂μm) + ∫ p, (b j p) ^ 2 ∂(μ.prod μm) := by
        intro j
        have hrew : (fun p => (ψ' j.succ p) ^ 2) =
            fun p => (a j p.2) ^ 2 + (b j p) ^ 2 + 2 * (a j p.2 * b j p) := by
          funext p; dsimp only [b]; ring
        have hi1 : Integrable (fun p : Ω × (Fin m → Ω) => (a j p.2) ^ 2) (μ.prod μm) :=
          (ha_L2_prod j).integrable_sq
        have hi2 : Integrable (fun p : Ω × (Fin m → Ω) => (b j p) ^ 2) (μ.prod μm) :=
          (hb_L2 j).integrable_sq
        have hi12 : Integrable (fun p : Ω × (Fin m → Ω) => (a j p.2) ^ 2 + (b j p) ^ 2) (μ.prod μm) :=
          hi1.add hi2
        have hi3 : Integrable (fun p : Ω × (Fin m → Ω) => 2 * (a j p.2 * b j p)) (μ.prod μm) :=
          ((ha_L2_prod j).integrable_mul (hb_L2 j)).const_mul 2
        rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
            horth (a j) (ha_L2 j) j, mul_zero, add_zero]
        congr 1
        exact hm_integral_comp_mp MeasureTheory.measurePreserving_snd ((ha_L2 j).integrable_sq.aestronglyMeasurable)
      -- Pythagoras for the total sum `∑_{j : Fin (m+1)} ψ' j = (g₀ + ∑ a_j) + (∑ b_j)`!
      let A : (Fin m → Ω) → ℝ := fun y => ∑ j : Fin m, a j y
      let B : Ω × (Fin m → Ω) → ℝ := fun p => ∑ j : Fin m, b j p
      have hA_L2 : MemLp A 2 μm := hm_memLp_sum Finset.univ a fun j _ => ha_L2 j
      have hB_L2 : MemLp B 2 (μ.prod μm) := hm_memLp_sum Finset.univ b fun j _ => hb_L2 j
      have hgA_L2 : MemLp (fun y => g₀ y + A y) 2 μm := hg₀_L2.add hA_L2
      have hcross_tot : ∫ p : Ω × (Fin m → Ω), (g₀ p.2 + A p.2) * B p ∂(μ.prod μm) = 0 := by
        have hrew : (fun p : Ω × (Fin m → Ω) => (g₀ p.2 + A p.2) * B p) =
            fun p => ∑ j : Fin m, (g₀ p.2 + A p.2) * b j p := by
          funext p; dsimp only [B]; rw [Finset.mul_sum]
        rw [hrew, hm_integral_sum Finset.univ (fun j p => (g₀ p.2 + A p.2) * b j p) fun j _ =>
          (hgA_L2.comp_measurePreserving MeasureTheory.measurePreserving_snd).integrable_mul (hb_L2 j)]
        exact Finset.sum_eq_zero fun j _ => horth (fun y => g₀ y + A y) hgA_L2 j
      have htot_split : ∫ p : Ω × (Fin m → Ω), (∑ j : Fin (m + 1), ψ' j p) ^ 2 ∂(μ.prod μm) =
          (∫ y, (g₀ y + A y) ^ 2 ∂μm) + ∫ p, (B p) ^ 2 ∂(μ.prod μm) := by
        have hsum_eq : ∀ p : Ω × (Fin m → Ω), ∑ j : Fin (m + 1), ψ' j p = (g₀ p.2 + A p.2) + B p := by
          intro p
          rw [Fin.sum_univ_succ, hg₀_eq p]
          dsimp only [A, B, b]
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
        have hsq_eq : (fun p : Ω × (Fin m → Ω) => (∑ j : Fin (m + 1), ψ' j p) ^ 2) =
            fun p => (g₀ p.2 + A p.2) ^ 2 + (B p) ^ 2 + 2 * ((g₀ p.2 + A p.2) * B p) := by
          funext p; rw [hsum_eq p]; ring
        have hi1 : Integrable (fun p : Ω × (Fin m → Ω) => (g₀ p.2 + A p.2) ^ 2) (μ.prod μm) :=
          (hgA_L2.comp_measurePreserving MeasureTheory.measurePreserving_snd).integrable_sq
        have hi2 : Integrable (fun p : Ω × (Fin m → Ω) => (B p) ^ 2) (μ.prod μm) := hB_L2.integrable_sq
        have hi12 : Integrable (fun p : Ω × (Fin m → Ω) => (g₀ p.2 + A p.2) ^ 2 + (B p) ^ 2) (μ.prod μm) :=
          hi1.add hi2
        have hi3 : Integrable (fun p : Ω × (Fin m → Ω) => 2 * ((g₀ p.2 + A p.2) * B p)) (μ.prod μm) :=
          ((hgA_L2.comp_measurePreserving MeasureTheory.measurePreserving_snd).integrable_mul hB_L2).const_mul 2
        rw [hsq_eq, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
            hcross_tot, mul_zero, add_zero]
        congr 1
        exact hm_integral_comp_mp MeasureTheory.measurePreserving_snd (hgA_L2.integrable_sq.aestronglyMeasurable)
      -- Bound `∫ B^2 ≤ m * ∑_j ∫ (b_j)^2` by `sq_sum_le_card_mul_sum_sq`!
      have hB_bound : ∫ p, (B p) ^ 2 ∂(μ.prod μm) ≤ (m : ℝ) * ∑ j : Fin m, ∫ p, (b j p) ^ 2 ∂(μ.prod μm) := by
        calc ∫ p, (B p) ^ 2 ∂(μ.prod μm)
            ≤ ∫ p, (m : ℝ) * ∑ j : Fin m, (b j p) ^ 2 ∂(μ.prod μm) :=
              integral_mono hB_L2.integrable_sq
                ((hm_integrable_sum Finset.univ _ fun j _ => (hb_L2 j).integrable_sq).const_mul _)
                (fun p => sq_sum_le_card_mul_sum_sq (fun j => b j p))
          _ = (m : ℝ) * ∑ j : Fin m, ∫ p, (b j p) ^ 2 ∂(μ.prod μm) := by
              rw [integral_const_mul, hm_integral_sum Finset.univ _ fun j _ => (hb_L2 j).integrable_sq]
      -- Bound `∫ (g₀ + A)^2 ≤ m * ∫ g₀^2 + m * ∑_j ∫ (a_j)^2`!
      have hgA_bound : ∫ y, (g₀ y + A y) ^ 2 ∂μm ≤
          (m : ℝ) * (∫ y, (g₀ y) ^ 2 ∂μm) + (m : ℝ) * ∑ j : Fin m, ∫ y, (a j y) ^ 2 ∂μm := by
        by_cases hm_eq1 : m = 1
        · -- When `m = 1`, `hIH` gives `∫ A^2 ≤ 0`, so `A = 0` a.e., hence `∫ (g₀ + A)^2 = ∫ g₀^2`!
          have hA0 : ∫ y, (A y) ^ 2 ∂μm ≤ 0 := by
            have h1 : ((m : ℝ) - 1) = 0 := by rw [hm_eq1]; norm_num
            have h2 := hIH
            rw [h1, zero_mul] at h2
            exact h2
          have hA_eq0 : ∫ y, (A y) ^ 2 ∂μm = 0 := le_antisymm hA0 (integral_nonneg fun _ => sq_nonneg _)
          have hA_ae0 : A =ᵐ[μm] 0 := by
            have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hA_L2.integrable_sq).mp hA_eq0
            filter_upwards [h] with y hy
            exact sq_eq_zero_iff.mp hy
          have h1 : ∫ y, (g₀ y + A y) ^ 2 ∂μm = ∫ y, (g₀ y) ^ 2 ∂μm := by
            refine integral_congr_ae ?_
            filter_upwards [hA_ae0] with y hy; simp [hy]
          rw [h1]
          have hm1R : (m : ℝ) = 1 := by exact_mod_cast hm_eq1
          rw [hm1R, one_mul, one_mul]
          have hnn : 0 ≤ ∑ j : Fin m, ∫ y, (a j y) ^ 2 ∂μm :=
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
          linarith
        · -- When `m ≥ 2`, apply `sq_add_le_weighted` with `k = m - 1 ≥ 1`!
          have hk1 : 1 ≤ m - 1 := by omega
          have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            rw [Nat.cast_sub hm1, Nat.cast_one]; ring
          have hcast2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm1, Nat.cast_one]
          have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
            linarith
          have hpt : ∀ y : Fin m → Ω, (g₀ y + A y) ^ 2 ≤
              (m : ℝ) * (g₀ y) ^ 2 + ((m : ℝ) / ((m : ℝ) - 1)) * (A y) ^ 2 := fun y => by
            have h := sq_add_le_weighted hk1 (g₀ y) (A y)
            rwa [hcast, hcast2] at h
          have hi_g0 : Integrable (fun y => (m : ℝ) * (g₀ y) ^ 2) μm := hg₀_L2.integrable_sq.const_mul _
          have hi_A : Integrable (fun y => ((m : ℝ) / ((m : ℝ) - 1)) * (A y) ^ 2) μm := hA_L2.integrable_sq.const_mul _
          have hi_sum : Integrable (fun y => (m : ℝ) * (g₀ y) ^ 2 + ((m : ℝ) / ((m : ℝ) - 1)) * (A y) ^ 2) μm :=
            hi_g0.add hi_A
          calc ∫ y, (g₀ y + A y) ^ 2 ∂μm
              ≤ ∫ y, ((m : ℝ) * (g₀ y) ^ 2 + ((m : ℝ) / ((m : ℝ) - 1)) * (A y) ^ 2) ∂μm :=
                integral_mono hgA_L2.integrable_sq hi_sum hpt
            _ = (m : ℝ) * (∫ y, (g₀ y) ^ 2 ∂μm) + ((m : ℝ) / ((m : ℝ) - 1)) * ∫ y, (A y) ^ 2 ∂μm := by
                rw [integral_add hi_g0 hi_A, integral_const_mul, integral_const_mul]
            _ ≤ (m : ℝ) * (∫ y, (g₀ y) ^ 2 ∂μm) +
                  ((m : ℝ) / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * ∑ j : Fin m, ∫ y, (a j y) ^ 2 ∂μm) := by
                linarith [mul_le_mul_of_nonneg_left hIH (div_nonneg (Nat.cast_nonneg m) hm1_pos.le)]
            _ = (m : ℝ) * (∫ y, (g₀ y) ^ 2 ∂μm) + (m : ℝ) * ∑ j : Fin m, ∫ y, (a j y) ^ 2 ∂μm := by
                congr 1; field_simp [hm1_pos.ne']
      -- Transport LHS and RHS back from `μ.prod μm` to `μS` via `hmp.symm`!
      have hLHS_eq : ∫ x, (∑ j : Fin (m + 1), ψ j x) ^ 2 ∂μS =
          ∫ p, (∑ j : Fin (m + 1), ψ' j p) ^ 2 ∂(μ.prod μm) :=
        (hmp.symm.integral_comp' (g := fun x => (∑ j : Fin (m + 1), ψ j x) ^ 2)).symm
      have hRHS_eq : ∀ j : Fin (m + 1), ∫ x, (ψ j x) ^ 2 ∂μS = ∫ p, (ψ' j p) ^ 2 ∂(μ.prod μm) :=
        fun j => (hmp.symm.integral_comp' (g := fun x => (ψ j x) ^ 2)).symm
      have hg₀_eq_int : ∫ y, (g₀ y) ^ 2 ∂μm = ∫ p, (ψ' 0 p) ^ 2 ∂(μ.prod μm) := by
        rw [← hm_integral_comp_mp (μ := μ.prod μm) (f := Prod.snd) MeasureTheory.measurePreserving_snd
          (hg₀_L2.integrable_sq.aestronglyMeasurable)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only; rw [← hg₀_eq p])
      change ∫ x, (∑ j : Fin (m + 1), ψ j x) ^ 2 ∂μS ≤
        (((m + 1 : ℕ) : ℝ) - 1) * ∑ j : Fin (m + 1), ∫ x, (ψ j x) ^ 2 ∂μS
      rw [hLHS_eq, htot_split]
      simp_rw [hRHS_eq]
      rw [Fin.sum_univ_succ]
      simp_rw [hpyth_j, Finset.sum_add_distrib]
      have hm_cast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hm_cast, ← hg₀_eq_int]
      linarith

end ABBNVarianceDrop

section HybridLawDefs

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- A hybrid probability law on `ℝ × Γ` (`Γ` finite abelian group):
    a discrete marginal `disc : ProbDist Γ` and conditional 1D densities `cond : Γ → Density 1`. -/
structure HybridLaw (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] where
  disc : ProbDist Γ
  cond : Γ → Density 1

/-- Joint hybrid density `f_V(y, c) = π(c) * f_{Y|C}(y | c)`. -/
noncomputable def HybridLaw.jointPdf (V : HybridLaw Γ) (y : ℝ) (c : Γ) : ℝ :=
  V.disc.pmf c * (V.cond c).pdf (fun _ => y)

/-- Mixed entropy `h(V) = H(C) + ∑_c π(c) h(Y | C = c)`. -/
noncomputable def HybridLaw.mixedEntropy (V : HybridLaw Γ) : ℝ :=
  (∑ c : Γ, entTerm (V.disc.pmf c)) + ∑ c : Γ, V.disc.pmf c * diffEntropy (V.cond c)

/-- Mixed Fisher information `J_mix(V) = ∑_c π(c) J(Y | C = c)`. -/
noncomputable def HybridLaw.mixedFisher (V : HybridLaw Γ) : ℝ :=
  ∑ c : Γ, V.disc.pmf c * fisherInfo (V.cond c)

/-- Discrete entropy `H(C)` of the `Γ`-marginal. -/
noncomputable def HybridLaw.discEntropy (V : HybridLaw Γ) : ℝ :=
  ∑ c : Γ, entTerm (V.disc.pmf c)

/-- A hybrid law has finite second moments and finite conditional differential entropies
    (for every active label `c` with `π(c) > 0`). -/
def HybridLaw.IsRegular (V : HybridLaw Γ) : Prop :=
  ∀ c : Γ, 0 < V.disc.pmf c →
    HasFiniteSecondMoment (V.cond c) ∧ HasFiniteDiffEntropy (V.cond c)

/-- Discrete convolution of two `ProbDist Γ` on a finite abelian group `Γ`. -/
noncomputable def probDistConv (P Q : ProbDist Γ) : ProbDist Γ where
  pmf c := ∑ c₁ : Γ, P.pmf c₁ * Q.pmf (c - c₁)
  nonneg c := Finset.sum_nonneg fun c₁ _ => mul_nonneg (P.nonneg c₁) (Q.nonneg _)
  sum_one := by
    rw [Finset.sum_comm]
    have hshift : ∀ c₁ : Γ, ∑ c : Γ, P.pmf c₁ * Q.pmf (c - c₁) = P.pmf c₁ := fun c₁ => by
      rw [← Finset.mul_sum]
      have hbij : ∑ c : Γ, Q.pmf (c - c₁) = ∑ c : Γ, Q.pmf c :=
        Fintype.sum_equiv (Equiv.subRight c₁) _ _ (fun _ => rfl)
      rw [hbij, Q.sum_one, mul_one]
    simp_rw [hshift]
    exact P.sum_one

/-- Gaussian smoothing of a hybrid law at variance `t > 0`:
    `V^t = V + (√t G, 0)`. -/
noncomputable def HybridLaw.smooth (V : HybridLaw Γ) (t : ℝ) (ht : 0 < t) : HybridLaw Γ where
  disc := V.disc
  cond c := awgnOutputDensity (V.cond c) t ht

/-- Convolution of two independent hybrid laws `U, W` on `ℝ × Γ`. -/
noncomputable def HybridLaw.conv (U W : HybridLaw Γ) : HybridLaw Γ where
  disc := probDistConv U.disc W.disc
  cond c :=
    if h : 0 < (probDistConv U.disc W.disc).pmf c then
      let P_c : ProbDist Γ := {
        pmf := fun c₁ => U.disc.pmf c₁ * W.disc.pmf (c - c₁) / (probDistConv U.disc W.disc).pmf c
        nonneg := fun c₁ => div_nonneg (mul_nonneg (U.disc.nonneg c₁) (W.disc.nonneg _)) h.le
        sum_one := by
          rw [← Finset.sum_div]
          exact div_self h.ne'
      }
      mixDensity P_c (fun c₁ => convDensity (U.cond c₁) (W.cond (c - c₁)))
    else
      gaussianDensity1D 1 zero_lt_one

/-- `k`-fold convolution power of a hybrid law `V` for `k ≥ 1` (`convPow V 1 = V`). -/
noncomputable def HybridLaw.convPow (V : HybridLaw Γ) : ℕ → HybridLaw Γ
  | 0 => V
  | 1 => V
  | k + 2 => (HybridLaw.convPow V (k + 1)).conv V

/-- Exact joint density of `U.conv W`:
    `jointPdf (U.conv W) y c = ∑_{c₁} ∫ u, jointPdf U (y - u) (c - c₁) * jointPdf W u c₁`. -/
lemma HybridLaw.jointPdf_conv (U W : HybridLaw Γ) (y : ℝ) (c : Γ) :
    (U.conv W).jointPdf y c =
      ∑ c₁ : Γ, U.disc.pmf c₁ * W.disc.pmf (c - c₁) *
        (convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => y) := by
  unfold HybridLaw.jointPdf HybridLaw.conv
  dsimp only
  split_ifs with h
  · unfold mixDensity
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    field_simp [h.ne']
  · have h0 : (probDistConv U.disc W.disc).pmf c = 0 :=
      le_antisymm (not_lt.mp h) ((probDistConv U.disc W.disc).nonneg c)
    rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    have hterm0 : U.disc.pmf c₁ * W.disc.pmf (c - c₁) = 0 := by
      have hle := Finset.single_le_sum (f := fun c' => U.disc.pmf c' * W.disc.pmf (c - c'))
        (fun c' _ => mul_nonneg (U.disc.nonneg c') (W.disc.nonneg _)) (Finset.mem_univ c₁)
      exact le_antisymm (h0 ▸ hle) (mul_nonneg (U.disc.nonneg c₁) (W.disc.nonneg _))
    rw [hterm0, zero_mul]

/-- Gaussian smoothing commutes with hybrid convolution:
    `(U.smooth a).conv (W.smooth b)` has the exact same `disc` and active `cond` as `(U.conv W).smooth (a + b)`. -/
lemma HybridLaw.smooth_conv_cond (U W : HybridLaw Γ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : Γ)
    (hc : 0 < (probDistConv U.disc W.disc).pmf c) :
    ((U.smooth a ha).conv (W.smooth b hb)).cond c =
      ((U.conv W).smooth (a + b) (add_pos ha hb)).cond c := by
  unfold HybridLaw.conv HybridLaw.smooth
  dsimp only
  rw [dif_pos hc, dif_pos hc, ← mixDensity_awgnOutputDensity]
  congr 1
  funext c₁
  exact convDensity_awgn (U.cond c₁) (W.cond (c - c₁)) ha hb

/-- Convolution preserves `HasFiniteSecondMoment` on active labels! -/
lemma HybridLaw.conv_hasFiniteSecondMoment (U W : HybridLaw Γ)
    (hU : ∀ c, 0 < U.disc.pmf c → HasFiniteSecondMoment (U.cond c))
    (hW : ∀ c, 0 < W.disc.pmf c → HasFiniteSecondMoment (W.cond c)) :
    ∀ c, 0 < (U.conv W).disc.pmf c → HasFiniteSecondMoment ((U.conv W).cond c) := by
  intro c hc
  unfold HybridLaw.conv at hc ⊢
  dsimp only at hc ⊢
  rw [dif_pos hc]
  unfold HasFiniteSecondMoment mixDensity
  dsimp only
  have hrew : (fun x : Fin 1 → ℝ => (∑ i : Fin 1, (x i) ^ 2) *
      ∑ c₁ : Γ, (U.disc.pmf c₁ * W.disc.pmf (c - c₁) / (probDistConv U.disc W.disc).pmf c) *
        (convDensity (U.cond c₁) (W.cond (c - c₁))).pdf x) =
      fun x : Fin 1 → ℝ => ∑ c₁ : Γ,
        (U.disc.pmf c₁ * W.disc.pmf (c - c₁) / (probDistConv U.disc W.disc).pmf c) *
          ((∑ i : Fin 1, (x i) ^ 2) * (convDensity (U.cond c₁) (W.cond (c - c₁))).pdf x) := by
    funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  refine hm_integrable_sum Finset.univ _ fun c₁ _ => ?_
  by_cases h1 : 0 < U.disc.pmf c₁
  · by_cases h2 : 0 < W.disc.pmf (c - c₁)
    · exact (hasFiniteSecondMoment_convDensity (U.cond c₁) (W.cond (c - c₁)) (hU c₁ h1) (hW (c - c₁) h2)).const_mul _
    · have h0 : W.disc.pmf (c - c₁) = 0 := le_antisymm (not_lt.mp h2) (W.disc.nonneg _)
      simp [h0]
  · have h0 : U.disc.pmf c₁ = 0 := le_antisymm (not_lt.mp h1) (U.disc.nonneg _)
    simp [h0]

/-- `convPow V k` preserves `HasFiniteSecondMoment` on active labels for all `k ≥ 1`. -/
lemma HybridLaw.convPow_hasFiniteSecondMoment (V : HybridLaw Γ)
    (hV : ∀ c, 0 < V.disc.pmf c → HasFiniteSecondMoment (V.cond c)) :
    ∀ k : ℕ, 1 ≤ k → ∀ c, 0 < (V.convPow k).disc.pmf c → HasFiniteSecondMoment ((V.convPow k).cond c) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hV
    | succ k' =>
      exact HybridLaw.conv_hasFiniteSecondMoment (V.convPow (k' + 1)) V (ih (by omega)) hV

section HybridMeasure

variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

/-- Probability measure on `ℝ × Γ` induced by a `HybridLaw Γ`:
    `μ_V(A) = ∑_{c : Γ} π(c) * ∫ y, (V.cond c).pdf (fun _ => y) * 1_A(y, c)`. -/
noncomputable def HybridLaw.toMeasure (V : HybridLaw Γ) : Measure (ℝ × Γ) :=
  Measure.sum fun c : Γ =>
    (ENNReal.ofReal (V.disc.pmf c)) •
      ((volume.withDensity (fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf (fun _ => y)))).map (fun y => (y, c)))

lemma HybridLaw.toMeasure_isProbability (V : HybridLaw Γ) : IsProbabilityMeasure V.toMeasure := by
  constructor
  unfold HybridLaw.toMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ c : Γ,
      ((ENNReal.ofReal (V.disc.pmf c)) •
        ((volume.withDensity (fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf (fun _ => y)))).map (fun y => (y, c)))) Set.univ =
      ENNReal.ofReal (V.disc.pmf c) := by
    intro c
    rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (by measurability : Measurable (fun y : ℝ => (y, c))) MeasurableSet.univ,
        Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlint : ∫⁻ y : ℝ, ENNReal.ofReal ((V.cond c).pdf (fun _ => y)) = 1 := by
      have hint : Integrable (fun y : ℝ => (V.cond c).pdf (fun _ => y)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff (fun y : ℝ => (V.cond c).pdf (fun _ => y))]
        convert (V.cond c).integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y => (V.cond c).nonneg _)]
      have h1 : ∫ y : ℝ, (V.cond c).pdf (fun _ => y) = 1 := by
        rw [← InfoTheory.Bridge.integral_fin1_eq (fun y : ℝ => (V.cond c).pdf (fun _ => y))]
        convert (V.cond c).integral_one using 2
        ext x; congr 1; ext i; fin_cases i; rfl
      rw [h1, ENNReal.ofReal_one]
    rw [hlint, mul_one]
  simp_rw [hterm, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => V.disc.nonneg c),
    V.disc.sum_one, ENNReal.ofReal_one]

/-- Integral against `V.toMeasure` expands explicitly as `∑ c, π(c) * ∫ y, f_c(y) * g(y, c)`. -/
lemma HybridLaw.integral_toMeasure (V : HybridLaw Γ) (g : ℝ × Γ → ℝ)
    (hg : Integrable g V.toMeasure) :
    ∫ p, g p ∂V.toMeasure =
      ∑ c : Γ, V.disc.pmf c * ∫ y : ℝ, (V.cond c).pdf (fun _ => y) * g (y, c) := by
  unfold HybridLaw.toMeasure at hg ⊢
  rw [integral_sum_measure hg, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (V.disc.nonneg c), smul_eq_mul]
  by_cases hc : V.disc.pmf c = 0
  · simp [hc]
  · congr 1
    have hsmul : Integrable g ((ENNReal.ofReal (V.disc.pmf c)) •
        ((volume.withDensity (fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf (fun _ => y)))).map (fun y => (y, c)))) :=
      hg.mono_measure (Measure.le_sum (fun c => (ENNReal.ofReal (V.disc.pmf c)) •
        ((volume.withDensity (fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf (fun _ => y)))).map (fun y => (y, c)))) c)
    have hc_pos : 0 < V.disc.pmf c := lt_of_le_of_ne (V.disc.nonneg c) (Ne.symm hc)
    have hne0 : ENNReal.ofReal (V.disc.pmf c) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hneTop : ENNReal.ofReal (V.disc.pmf c) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hg_c : Integrable g ((volume.withDensity (fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf (fun _ => y)))).map (fun y => (y, c))) :=
      (integrable_smul_measure hne0 hneTop).mp hsmul
    rw [integral_map (by measurability : Measurable (fun y : ℝ => (y, c))).aemeasurable hg_c.aestronglyMeasurable]
    have hint_f : Integrable (fun y : ℝ => (V.cond c).pdf (fun _ => y)) volume := by
      rw [← InfoTheory.Bridge.integrable_fin1_iff (fun y : ℝ => (V.cond c).pdf (fun _ => y))]
      convert (V.cond c).integrable using 1
      funext x; congr 1; ext i; fin_cases i; rfl
    rw [integral_withDensity_eq_integral_toReal_smul₀ hint_f.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal ((V.cond c).nonneg _), smul_eq_mul]

/-- Characterization of `Integrable g V.toMeasure`: it holds iff for each active `c`,
    `y ↦ (V.cond c).pdf (fun _ => y) * g (y, c)` is integrable on `ℝ`. -/
lemma HybridLaw.integrable_toMeasure_of (V : HybridLaw Γ) (g : ℝ × Γ → ℝ)
    (hg_meas : ∀ c : Γ, AEStronglyMeasurable (fun y : ℝ => g (y, c)) volume)
    (hg_int : ∀ c : Γ, 0 < V.disc.pmf c →
      Integrable (fun y : ℝ => (V.cond c).pdf (fun _ => y) * g (y, c)) volume) :
    Integrable g V.toMeasure := by
  unfold HybridLaw.toMeasure
  refine integrable_sum_measure (fun c => ?_) (hasSum_fintype _).summable
  by_cases hc : V.disc.pmf c = 0
  · simp [hc]
  · have hc_pos : 0 < V.disc.pmf c := lt_of_le_of_ne (V.disc.nonneg c) (Ne.symm hc)
    rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top]
    have hint_f : Integrable (fun y : ℝ => (V.cond c).pdf (fun _ => y)) volume := by
      rw [← InfoTheory.Bridge.integrable_fin1_iff (fun y : ℝ => (V.cond c).pdf (fun _ => y))]
      convert (V.cond c).integrable using 1
      funext x; congr 1; ext i; fin_cases i; rfl
    have hemb : MeasurableEmbedding (fun y : ℝ => (y, c)) := by
      refine ⟨fun _ _ h => congrArg Prod.fst h, by measurability, fun s hs => ?_⟩
      have himg : (fun y : ℝ => (y, c)) '' s = s ×ˢ ({c} : Set Γ) := by
        ext ⟨y, d⟩; simp [eq_comm]
      rw [himg]
      exact hs.prod (MeasurableSet.singleton c)
    rw [hemb.integrable_map_iff]
    have hrew_wd : (volume.withDensity fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf fun _ => y)) =
        volume.withDensity (fun y : ℝ => ↑(Real.toNNReal ((V.cond c).pdf fun _ => y))) := rfl
    rw [hrew_wd, integrable_withDensity_iff_integrable_smul₀ hint_f.aemeasurable.real_toNNReal]
    refine (hg_int c hc_pos).congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Function.comp_def]
    rw [NNReal.smul_def, Real.coe_toNNReal _ ((V.cond c).nonneg _), smul_eq_mul]

set_option maxHeartbeats 600000 in
/-- Pushforward of `U.toMeasure.prod W.toMeasure` under `(p, q) ↦ (p.1 + q.1, p.2 + q.2)`
    equals `(U.conv W).toMeasure`! -/
lemma HybridLaw.map_add_toMeasure (U W : HybridLaw Γ) :
    (U.toMeasure.prod W.toMeasure).map (fun pq : (ℝ × Γ) × (ℝ × Γ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)) =
      (U.conv W).toMeasure := by
  haveI := U.toMeasure_isProbability
  haveI := W.toMeasure_isProbability
  -- Check equality on all measurable sets `A : Set (ℝ × Γ)` by direct `lintegral` / `Measure.ext`!
  ext A hA
  rw [Measure.map_apply (by measurability) hA]
  -- Compute LHS using `Measure.prod_apply` and `HybridLaw.toMeasure`
  let fA : (ℝ × Γ) → ℝ≥0∞ := A.indicator 1
  have hfA : Measurable fA := measurable_const.indicator hA
  have hLHS : (U.toMeasure.prod W.toMeasure) ((fun pq : (ℝ × Γ) × (ℝ × Γ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)) ⁻¹' A) =
      ∫⁻ p, ∫⁻ q, fA (p.1 + q.1, p.2 + q.2) ∂W.toMeasure ∂U.toMeasure := by
    rw [← lintegral_indicator_one (hA.preimage (by measurability)), MeasureTheory.lintegral_prod]
    · rfl
    · exact (hfA.comp (by measurability : Measurable (fun pq : (ℝ × Γ) × (ℝ × Γ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)))).aemeasurable
  have hlint_toM : ∀ (V : HybridLaw Γ) (φ : ℝ × Γ → ℝ≥0∞), Measurable φ →
      ∫⁻ p, φ p ∂V.toMeasure =
        ∑ c : Γ, ENNReal.ofReal (V.disc.pmf c) *
          ∫⁻ y : ℝ, ENNReal.ofReal ((V.cond c).pdf (fun _ => y)) * φ (y, c) := by
    intro V φ hφ
    unfold HybridLaw.toMeasure
    rw [lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [lintegral_map hφ (by measurability : Measurable (fun y : ℝ => (y, c)))]
    have hmeas_f : AEMeasurable (fun y : ℝ => ENNReal.ofReal ((V.cond c).pdf (fun _ => y))) volume := by
      have hint_f : Integrable (fun y : ℝ => (V.cond c).pdf (fun _ => y)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff (fun y : ℝ => (V.cond c).pdf (fun _ => y))]
        convert (V.cond c).integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      exact hint_f.aemeasurable.ennreal_ofReal
    exact lintegral_withDensity_eq_lintegral_mul₀ hmeas_f (hφ.comp (by measurability : Measurable (fun y : ℝ => (y, c)))).aemeasurable
  have hmeas_in : Measurable (fun p : ℝ × Γ => ∫⁻ q, fA (p.1 + q.1, p.2 + q.2) ∂W.toMeasure) :=
    Measurable.lintegral_prod_right' (hfA.comp (by measurability : Measurable (fun pq : (ℝ × Γ) × (ℝ × Γ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))))
  rw [hLHS, hlint_toM U _ hmeas_in]
  have hinner : ∀ p : ℝ × Γ, ∫⁻ q, fA (p.1 + q.1, p.2 + q.2) ∂W.toMeasure =
      ∑ c₂ : Γ, ENNReal.ofReal (W.disc.pmf c₂) *
        ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (p.1 + u, p.2 + c₂) := fun p =>
    hlint_toM W (fun q => fA (p.1 + q.1, p.2 + q.2)) (hfA.comp (by measurability))
  have hLHS_rew : ∑ c₁ : Γ, ENNReal.ofReal (U.disc.pmf c₁) *
        ∫⁻ y : ℝ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          ∫⁻ q, fA (y + q.1, c₁ + q.2) ∂W.toMeasure =
      ∑ c₁ : Γ, ENNReal.ofReal (U.disc.pmf c₁) *
        ∫⁻ y : ℝ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          ∑ c₂ : Γ, ENNReal.ofReal (W.disc.pmf c₂) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂) := by
    refine Finset.sum_congr rfl fun c₁ _ => congrArg _ (lintegral_congr fun y => congrArg _ (hinner (y, c₁)))
  rw [hLHS_rew]
  -- Also expand RHS `(U.conv W).toMeasure A = ∫⁻ p, fA p ∂(U.conv W).toMeasure`
  have hRHS : (U.conv W).toMeasure A =
      ∑ c : Γ, ∫⁻ z : ℝ, ENNReal.ofReal ((U.conv W).jointPdf z c) * fA (z, c) := by
    rw [← lintegral_indicator_one hA, hlint_toM (U.conv W) fA hfA]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul ((U.conv W).disc.nonneg c)]
    rfl
  rw [hRHS]
  -- Expand LHS by linearity of `lintegral`, Fubini, translation `z = y + u`, and reindex `c = c₁ + c₂`!
  have hstep1 : ∀ c₁ : Γ,
      ENNReal.ofReal (U.disc.pmf c₁) *
        ∫⁻ y : ℝ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          ∑ c₂ : Γ, ENNReal.ofReal (W.disc.pmf c₂) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂) =
      ∑ c₂ : Γ, ENNReal.ofReal (U.disc.pmf c₁ * W.disc.pmf c₂) *
        ∫⁻ z : ℝ, ENNReal.ofReal ((convDensity (U.cond c₁) (W.cond c₂)).pdf (fun _ => z)) * fA (z, c₁ + c₂) := by
    intro c₁
    have hmul_in : ∀ y : ℝ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          ∑ c₂ : Γ, ENNReal.ofReal (W.disc.pmf c₂) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂) =
        ∑ c₂ : Γ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          (ENNReal.ofReal (W.disc.pmf c₂) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂)) := fun y =>
      Finset.mul_sum _ _ _
    simp_rw [hmul_in]
    rw [hm_lintegral_sum Finset.univ
      (fun c₂ y => ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
        (ENNReal.ofReal (W.disc.pmf c₂) * ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂)))
      fun c₂ _ => by
      have hint_f : Integrable (fun y : ℝ => (U.cond c₁).pdf (fun _ => y)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff (fun y : ℝ => (U.cond c₁).pdf (fun _ => y))]
        convert (U.cond c₁).integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      have hint_g : Integrable (fun u : ℝ => (W.cond c₂).pdf (fun _ => u)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff (fun u : ℝ => (W.cond c₂).pdf (fun _ => u))]
        convert (W.cond c₂).integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      refine hint_f.aemeasurable.ennreal_ofReal.mul (aemeasurable_const.mul ?_)
      exact AEMeasurable.lintegral_prod_right' ((hint_g.aemeasurable.ennreal_ofReal.comp_snd).mul
        (hfA.comp ((measurable_fst.add measurable_snd).prodMk measurable_const)).aemeasurable)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [ENNReal.ofReal_mul (U.disc.nonneg c₁), mul_assoc]
    congr 1
    have hpull : ∫⁻ y : ℝ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
        (ENNReal.ofReal (W.disc.pmf c₂) * ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂)) =
        ENNReal.ofReal (W.disc.pmf c₂) *
          ∫⁻ y : ℝ, ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => by ring
    rw [hpull]
    congr 1
    -- Translate `u = z - y` in the inner integral and swap `y` and `z`!
    have htrans : ∀ y : ℝ,
        ∫⁻ u : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => u)) * fA (y + u, c₁ + c₂) =
        ∫⁻ z : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => z - y)) * fA (z, c₁ + c₂) := by
      intro y
      rw [← MeasureTheory.lintegral_add_left_eq_self
        (fun z : ℝ => ENNReal.ofReal ((W.cond c₂).pdf (fun _ => z - y)) * fA (z, c₁ + c₂)) y]
      refine lintegral_congr fun u => by simp [add_sub_cancel_left]
    simp_rw [htrans]
    have hmul_in : ∀ y : ℝ,
        ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          ∫⁻ z : ℝ, ENNReal.ofReal ((W.cond c₂).pdf (fun _ => z - y)) * fA (z, c₁ + c₂) =
        ∫⁻ z : ℝ, (ENNReal.ofReal ((U.cond c₁).pdf (fun _ => y)) *
          ENNReal.ofReal ((W.cond c₂).pdf (fun _ => z - y))) * fA (z, c₁ + c₂) := by
      intro y
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => by ring
    simp_rw [hmul_in]
    have hint_f : Integrable (fun y : ℝ => (U.cond c₁).pdf (fun _ => y)) volume := by
      rw [← InfoTheory.Bridge.integrable_fin1_iff (fun y : ℝ => (U.cond c₁).pdf (fun _ => y))]
      convert (U.cond c₁).integrable using 1; funext x; congr 1; ext i; fin_cases i; rfl
    have hint_g : Integrable (fun u : ℝ => (W.cond c₂).pdf (fun _ => u)) volume := by
      rw [← InfoTheory.Bridge.integrable_fin1_iff (fun u : ℝ => (W.cond c₂).pdf (fun _ => u))]
      convert (W.cond c₂).integrable using 1; funext x; congr 1; ext i; fin_cases i; rfl
    have hprod_am : AEMeasurable (fun p : ℝ × ℝ =>
        (ENNReal.ofReal ((U.cond c₁).pdf (fun _ => p.1)) *
          ENNReal.ofReal ((W.cond c₂).pdf (fun _ => p.2 - p.1))) * fA (p.2, c₁ + c₂))
        (volume.prod volume) := by
      refine ((hint_f.aemeasurable.ennreal_ofReal.comp_fst).mul ?_).mul
        ((hfA.comp (measurable_snd.prodMk measurable_const)).aemeasurable)
      exact (hint_g.aemeasurable.ennreal_ofReal.comp_snd).comp_quasiMeasurePreserving
        (MeasureTheory.measurePreserving_prod_sub volume volume).quasiMeasurePreserving
    rw [MeasureTheory.lintegral_lintegral_swap hprod_am]
    refine lintegral_congr_ae ?_
    -- For a.e. `z`, `∫⁻ y, ofReal(f(y)) * ofReal(g(z-y)) = ofReal((convDensity f g).pdf z)`!
    have hconv_ae : ∀ᵐ z : ℝ,
        Integrable (fun y : ℝ => (U.cond c₁).pdf (fun _ => y) * (W.cond c₂).pdf (fun _ => z - y)) volume := by
      have hprod_int : Integrable (fun p : ℝ × ℝ => (U.cond c₁).pdf (fun _ => p.1) * (W.cond c₂).pdf (fun _ => p.2 - p.1))
          (volume.prod volume) := by
        have h1 : Integrable (fun p : ℝ × ℝ => (U.cond c₁).pdf (fun _ => p.1) * (W.cond c₂).pdf (fun _ => p.2))
            (volume.prod volume) := hint_f.mul_prod hint_g
        have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (volume.prod volume) (volume.prod volume) :=
          MeasureTheory.measurePreserving_prod_sub volume volume
        let eSub : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
          { toFun := fun p => (p.1, p.2 - p.1)
            invFun := fun p => (p.1, p.2 + p.1)
            left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
            right_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
            measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
            measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
        exact (hmp.integrable_comp_emb eSub.measurableEmbedding).mpr h1
      exact hprod_int.prod_left_ae
    filter_upwards [hconv_ae] with z hz
    rw [lintegral_mul_const' _ _ (by
      dsimp only [fA]; by_cases h : (z, c₁ + c₂) ∈ A <;> simp [h])]
    congr 1
    have hconv_eq : (convDensity (U.cond c₁) (W.cond c₂)).pdf (fun _ => z) =
        ∫ y : ℝ, (U.cond c₁).pdf (fun _ => y) * (W.cond c₂).pdf (fun _ => z - y) := by
      rw [convDensity_pdf_eq]
    rw [hconv_eq, ofReal_integral_eq_lintegral_ofReal hz
      (Filter.Eventually.of_forall fun y => mul_nonneg ((U.cond c₁).nonneg _) ((W.cond c₂).nonneg _))]
    refine lintegral_congr fun y => (ENNReal.ofReal_mul ((U.cond c₁).nonneg _)).symm
  simp_rw [hstep1]
  -- Reindex `(c₁, c₂) ↦ (c₁, c - c₁)` where `c = c₁ + c₂`!
  have hreindex : ∑ c₁ : Γ, ∑ c₂ : Γ, ENNReal.ofReal (U.disc.pmf c₁ * W.disc.pmf c₂) *
        ∫⁻ z : ℝ, ENNReal.ofReal ((convDensity (U.cond c₁) (W.cond c₂)).pdf (fun _ => z)) * fA (z, c₁ + c₂) =
      ∑ c : Γ, ∑ c₁ : Γ, ENNReal.ofReal (U.disc.pmf c₁ * W.disc.pmf (c - c₁)) *
        ∫⁻ z : ℝ, ENNReal.ofReal ((convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => z)) * fA (z, c) := by
    trans ∑ c₁ : Γ, ∑ c : Γ, ENNReal.ofReal (U.disc.pmf c₁ * W.disc.pmf (c - c₁)) *
        ∫⁻ z : ℝ, ENNReal.ofReal ((convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => z)) * fA (z, c)
    · refine Finset.sum_congr rfl fun c₁ _ => ?_
      refine Fintype.sum_equiv (Equiv.addLeft c₁) _ _ fun c₂ => ?_
      simp [add_sub_cancel_left]
    · exact Finset.sum_comm
  rw [hreindex]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [HybridLaw.jointPdf_conv]
  have hsum_z : ∀ z : ℝ, ENNReal.ofReal (∑ c₁ : Γ, U.disc.pmf c₁ * W.disc.pmf (c - c₁) *
        (convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => z)) * fA (z, c) =
      ∑ c₁ : Γ, ENNReal.ofReal (U.disc.pmf c₁ * W.disc.pmf (c - c₁)) *
        (ENNReal.ofReal ((convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => z)) * fA (z, c)) := by
    intro z
    rw [ENNReal.ofReal_sum_of_nonneg (fun c₁ _ => mul_nonneg (mul_nonneg (U.disc.nonneg c₁) (W.disc.nonneg _))
      ((convDensity _ _).nonneg _)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (U.disc.nonneg c₁) (W.disc.nonneg _)), mul_assoc]
  simp_rw [hsum_z]
  rw [hm_lintegral_sum Finset.univ
    (fun c₁ z => ENNReal.ofReal (U.disc.pmf c₁ * W.disc.pmf (c - c₁)) *
      (ENNReal.ofReal ((convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => z)) * fA (z, c)))
    fun c₁ _ => by
    have hint_c : Integrable (fun z : ℝ => (convDensity (U.cond c₁) (W.cond (c - c₁))).pdf (fun _ => z)) volume := by
      rw [← InfoTheory.Bridge.integrable_fin1_iff]
      convert (convDensity (U.cond c₁) (W.cond (c - c₁))).integrable using 1
      funext x; congr 1; ext i; fin_cases i; rfl
    exact aemeasurable_const.mul (hint_c.aemeasurable.ennreal_ofReal.mul
      (hfA.comp (measurable_id.prodMk measurable_const)).aemeasurable)]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Pushforward of the `k`-fold product measure `Measure.pi (fun _ : Fin k => V.toMeasure)`
    under summation `x ↦ (∑ i, (x i).1, ∑ i, (x i).2)` equals `(V.convPow k).toMeasure` for `k ≥ 1`. -/
lemma HybridLaw.map_sum_toMeasure (V : HybridLaw Γ) :
    ∀ k : ℕ, 1 ≤ k →
      (Measure.pi fun _ : Fin k => V.toMeasure).map
        (fun x : Fin k → ℝ × Γ => (∑ i : Fin k, (x i).1, ∑ i : Fin k, (x i).2)) =
      (V.convPow k).toMeasure := by
  intro k hk
  haveI := V.toMeasure_isProbability
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- `k + 1 = 1`
      change (Measure.pi fun _ : Fin 1 => V.toMeasure).map
        (fun x : Fin 1 → ℝ × Γ => (∑ i : Fin 1, (x i).1, ∑ i : Fin 1, (x i).2)) = V.toMeasure
      have hrew : (fun x : Fin 1 → ℝ × Γ => (∑ i : Fin 1, (x i).1, ∑ i : Fin 1, (x i).2)) =
          fun x : Fin 1 → ℝ × Γ => x 0 := by
        funext x; simp
      rw [hrew]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => V.toMeasure) 0).map_eq
    | succ k' =>
      -- `k' + 2 = (k' + 1) + 1`: split off `Fin.last (k' + 1)` via `measurePreserving_piFinSuccAbove`
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 2) => ℝ × Γ) (Fin.last (k' + 1))
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k' + 2) => V.toMeasure) (Fin.last (k' + 1))
      let sumK : (Fin (k' + 1) → ℝ × Γ) → ℝ × Γ := fun y => (∑ i : Fin (k' + 1), (y i).1, ∑ i : Fin (k' + 1), (y i).2)
      let add2 : (ℝ × Γ) × (ℝ × Γ) → ℝ × Γ := fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
      have hfact : (fun x : Fin (k' + 2) → ℝ × Γ => (∑ i : Fin (k' + 2), (x i).1, ∑ i : Fin (k' + 2), (x i).2)) =
          add2 ∘ (Prod.map sumK id) ∘ Prod.swap ∘ e := by
        funext x
        have h1 : ∑ i : Fin (k' + 2), (x i).1 = (∑ i : Fin (k' + 1), (x i.castSucc).1) + (x (Fin.last (k' + 1))).1 :=
          Fin.sum_univ_castSucc (fun i : Fin (k' + 2) => (x i).1)
        have h2 : ∑ i : Fin (k' + 2), (x i).2 = (∑ i : Fin (k' + 1), (x i.castSucc).2) + (x (Fin.last (k' + 1))).2 :=
          Fin.sum_univ_castSucc (fun i : Fin (k' + 2) => (x i).2)
        change (∑ i : Fin (k' + 2), (x i).1, ∑ i : Fin (k' + 2), (x i).2) =
          ((∑ i : Fin (k' + 1), (x ((Fin.last (k' + 1)).succAbove i)).1) + (x (Fin.last (k' + 1))).1,
           (∑ i : Fin (k' + 1), (x ((Fin.last (k' + 1)).succAbove i)).2) + (x (Fin.last (k' + 1))).2)
        simp only [Fin.succAbove_last]
        exact Prod.ext h1 h2
      have hm_add2 : Measurable add2 :=
        (measurable_fst.comp measurable_fst |>.add (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst |>.add (measurable_snd.comp measurable_snd))
      have hm_sumK : Measurable sumK :=
        (Finset.measurable_sum Finset.univ fun i _ => measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Finset.measurable_sum Finset.univ fun i _ => measurable_snd.comp (measurable_pi_apply i))
      rw [hfact, ← Measure.map_map hm_add2 ((hm_sumK.prodMap measurable_id).comp (measurable_swap.comp e.measurable)),
          ← Measure.map_map (hm_sumK.prodMap measurable_id) (measurable_swap.comp e.measurable),
          ← Measure.map_map measurable_swap e.measurable,
          hmp.map_eq, Measure.prod_swap,
          ← Measure.map_prod_map _ _ hm_sumK measurable_id,
          Measure.map_id, ih (by omega), HybridLaw.map_add_toMeasure]
      rfl

end HybridMeasure

end HybridLawDefs

section HybridFisherAndMono

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- Measurable equivalence `(u, v) ↦ (u, v - u)` on `ℝ × ℝ`. -/
private def shearSubEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := Prod.ext rfl (sub_add_cancel _ _)
  right_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)

private lemma shearSubEquiv_apply (p : ℝ × ℝ) : shearSubEquiv p = (p.1, p.2 - p.1) := rfl

private lemma shearSub_measurePreserving :
    MeasurePreserving shearSubEquiv (volume.prod volume) (volume.prod volume) :=
  MeasureTheory.measurePreserving_prod_sub volume volume

private lemma awgnOutputDensity_pdf_eq' (f : Density 1) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (awgnOutputDensity f s hs).pdf (fun _ => z) =
      ∫ x : ℝ, f.pdf (fun _ => x) * gaussianPdf1D s (z - x) := by
  exact convDensity_pdf_eq f (gaussianDensity1D s hs) z

/-- Score function `ρ_V(y, c) = ∂_y f_{Y|C}(y|c) / f_{Y|C}(y|c)` on active labels `π(c) > 0`, `0` otherwise. -/
noncomputable def HybridLaw.score (V : HybridLaw Γ) (p : ℝ × Γ) : ℝ :=
  if 0 < V.disc.pmf p.2 then
    deriv (fun z : ℝ => (V.cond p.2).pdf (fun _ => z)) p.1 / (V.cond p.2).pdf (fun _ => p.1)
  else 0

/-- Helper: for any Gaussian-smoothed density `g = awgnOutputDensity f s hs`,
    `∫ y, deriv g y = 0` (since `g(y) → 0` as `|y| → ∞` and `deriv g` is integrable). -/
lemma integral_deriv_awgnOutputDensity_eq_zero (f : Density 1) {s : ℝ} (hs : 0 < s) :
    ∫ y : ℝ, deriv (fun z : ℝ => (awgnOutputDensity f s hs).pdf (fun _ => z)) y = 0 := by
  let g : ℝ → ℝ := fun z => (awgnOutputDensity f s hs).pdf (fun _ => z)
  have hderiv : ∀ y : ℝ, HasDerivAt g (deriv g y) y := fun y => by
    have hd := hasDerivAt_awgnOutputDensity_pdf f hs y
    rw [hd.deriv]; exact hd
  have hint_g : Integrable g volume := by
    rw [← InfoTheory.Bridge.integrable_fin1_iff g]
    convert (awgnOutputDensity f s hs).integrable using 1
    funext x; dsimp only [g]; congr 1; ext i; fin_cases i; rfl
  have hint_dg : Integrable (deriv g) volume := by
    have hdom : Integrable (fun y : ℝ => ∫ x : ℝ, f.pdf (fun _ => x) * (|y - x| / s * gaussianPdf1D s (y - x))) volume := by
      have hf1 : Integrable (fun x : ℝ => f.pdf (fun _ => x)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert f.integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      have hker : Integrable (fun u : ℝ => |u| / s * gaussianPdf1D s u) volume := by
        have hgauss := integrable_exp_neg_mul_sq (b := 1 / (4 * s)) (by positivity)
        refine (hgauss.const_mul (2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s)))).mono' ?_
          (Filter.Eventually.of_forall fun u => ?_)
        · exact (((continuous_abs.div_const s).mul (continuous_const.mul
            (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const (2 * s))))).aestronglyMeasurable)
        · unfold gaussianPdf1D
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hr : |u| / (2 * Real.sqrt s) ≤ 1 + (|u| / (2 * Real.sqrt s)) ^ 2 := by
            nlinarith [sq_nonneg (|u| / (2 * Real.sqrt s) - 1)]
          have hexp : 1 + (|u| / (2 * Real.sqrt s)) ^ 2 ≤ Real.exp ((|u| / (2 * Real.sqrt s)) ^ 2) := by
            linarith [Real.add_one_le_exp ((|u| / (2 * Real.sqrt s)) ^ 2)]
          have hsq : (|u| / (2 * Real.sqrt s)) ^ 2 = u ^ 2 / (4 * s) := by
            rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hs.le]; ring
          rw [hsq] at hr hexp
          have h1 : |u| / (2 * Real.sqrt s) ≤ Real.exp (u ^ 2 / (4 * s)) := le_trans hr hexp
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(u ^ 2) / (2 * s))).le
          rw [← Real.exp_add] at h2
          have h3 : u ^ 2 / (4 * s) + -(u ^ 2) / (2 * s) = -(1 / (4 * s)) * u ^ 2 := by
            field_simp [hs.ne']; ring
          rw [h3] at h2
          have hfac : |u| / s * (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(u ^ 2) / (2 * s))) =
              (2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s))) *
                (|u| / (2 * Real.sqrt s) * Real.exp (-(u ^ 2) / (2 * s))) := by
            have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
            field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * s)).ne']
            rw [hsq_s]
          rw [hfac]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hprod : Integrable (fun p : ℝ × ℝ => f.pdf (fun _ => p.1) * (|p.2 - p.1| / s * gaussianPdf1D s (p.2 - p.1)))
          (volume.prod volume) :=
        (shearSub_measurePreserving.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr (hf1.mul_prod hker)
      exact hprod.integral_prod_right
    refine hdom.mono' (measurable_deriv g).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, (hasDerivAt_awgnOutputDensity_pdf f hs y).deriv]
    calc |∫ x : ℝ, f.pdf (fun _ => x) * (-((y - x) / s) * gaussianPdf1D s (y - x))|
        ≤ ∫ x : ℝ, |f.pdf (fun _ => x) * (-((y - x) / s) * gaussianPdf1D s (y - x))| :=
          abs_integral_le_integral_abs
      _ = ∫ x : ℝ, f.pdf (fun _ => x) * (|y - x| / s * gaussianPdf1D s (y - x)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (f.nonneg _), abs_mul, abs_neg, abs_div,
              abs_of_pos hs, abs_of_nonneg (gaussianPdf1D_nonneg hs.le _)]
  have hg_tend_top : Tendsto g atTop (𝓝 0) := by
    have hftc : ∀ x : ℝ, g x = g 0 + ∫ t in (0 : ℝ)..x, deriv g t := fun x => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => hderiv t) hint_dg.intervalIntegrable
      linarith
    have hlim : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, deriv g t) atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), deriv g t)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint_dg.integrableOn tendsto_id
    set L := g 0 + ∫ t in Set.Ioi (0 : ℝ), deriv g t
    have hg_lim : Tendsto g atTop (𝓝 L) := by
      have h1 : Tendsto (fun x : ℝ => g 0 + ∫ t in (0 : ℝ)..x, deriv g t) atTop (𝓝 L) :=
        tendsto_const_nhds.add hlim
      exact h1.congr fun x => (hftc x).symm
    have hL0 : L = 0 := by
      by_contra hne
      have hLpos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hg_lim fun x => (awgnOutputDensity f s hs).nonneg _) (Ne.symm hne)
      have hev : ∀ᶠ x : ℝ in atTop, L / 2 ≤ g x :=
        hg_lim.eventually (Ici_mem_nhds (by linarith))
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨M, hM⟩
      have hnot : ¬ IntegrableOn (fun _ : ℝ => L / 2) (Set.Ici M) volume := by
        intro h
        have hvol := (integrableOn_const_iff).mp h
        rcases hvol with h0 | hfin
        · have : L / 2 = 0 := by simpa using h0
          linarith
        · exact hfin.ne (Real.volume_Ici (a := M))
      apply hnot
      exact (hint_g.integrableOn).mono' measurable_const.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L / 2)]; exact hM x hx)
    rwa [hL0] at hg_lim
  have hg_tend_bot : Tendsto g atBot (𝓝 0) := by
    have hftc : ∀ x : ℝ, g x = g 0 - ∫ t in x..(0 : ℝ), deriv g t := fun x => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 0) (fun t _ => hderiv t) hint_dg.intervalIntegrable
      linarith
    have hlim : Tendsto (fun x : ℝ => ∫ t in x..(0 : ℝ), deriv g t) atBot (𝓝 (∫ t in Set.Iic (0 : ℝ), deriv g t)) :=
      intervalIntegral_tendsto_integral_Iic 0 hint_dg.integrableOn tendsto_id
    set L := g 0 - ∫ t in Set.Iic (0 : ℝ), deriv g t
    have hg_lim : Tendsto g atBot (𝓝 L) := by
      have h1 : Tendsto (fun x : ℝ => g 0 - ∫ t in x..(0 : ℝ), deriv g t) atBot (𝓝 L) :=
        tendsto_const_nhds.sub hlim
      exact h1.congr fun x => (hftc x).symm
    have hL0 : L = 0 := by
      by_contra hne
      have hLpos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hg_lim fun x => (awgnOutputDensity f s hs).nonneg _) (Ne.symm hne)
      have hev : ∀ᶠ x : ℝ in atBot, L / 2 ≤ g x :=
        hg_lim.eventually (Ici_mem_nhds (by linarith))
      rw [Filter.eventually_atBot] at hev
      rcases hev with ⟨M, hM⟩
      have hnot : ¬ IntegrableOn (fun _ : ℝ => L / 2) (Set.Iic M) volume := by
        intro h
        have hvol := (integrableOn_const_iff).mp h
        rcases hvol with h0 | hfin
        · have : L / 2 = 0 := by simpa using h0
          linarith
        · exact hfin.ne (Real.volume_Iic (a := M))
      apply hnot
      exact (hint_g.integrableOn).mono' measurable_const.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Iic fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L / 2)]; exact hM x hx)
    rwa [hL0] at hg_lim
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_dg hg_tend_bot hg_tend_top
  simpa using hzero

set_option maxHeartbeats 400000 in
/-- Differentiation of a convolution with a Gaussian-smoothed density:
    `deriv (convDensity f₁ (awgnOutputDensity f₂ s)) y = ∫ u, f₁(u) * deriv (awgnOutputDensity f₂ s) (y - u)`. -/
lemma deriv_convDensity_awgnOutput (f₁ f₂ : Density 1) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    deriv (fun z : ℝ => (convDensity f₁ (awgnOutputDensity f₂ s hs)).pdf (fun _ => z)) y =
      ∫ u : ℝ, f₁.pdf (fun _ => u) *
        deriv (fun z : ℝ => (awgnOutputDensity f₂ s hs).pdf (fun _ => z)) (y - u) := by
  have hf₁ : Integrable (fun u : ℝ => f₁.pdf (fun _ => u)) volume := by
    rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert f₁.integrable using 1
    funext x; congr 1; ext i; fin_cases i; rfl
  have hf₂ : Integrable (fun x : ℝ => f₂.pdf (fun _ => x)) volume := by
    rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert f₂.integrable using 1
    funext x; congr 1; ext i; fin_cases i; rfl
  -- Step 1: `convDensity f₁ (awgnOutputDensity f₂ s) = awgnOutputDensity (convDensity f₁ f₂) s` pointwise!
  have hpdf_eq : (fun z : ℝ => (convDensity f₁ (awgnOutputDensity f₂ s hs)).pdf (fun _ => z)) =
      fun z : ℝ => (awgnOutputDensity (convDensity f₁ f₂) s hs).pdf (fun _ => z) := by
    funext z
    rw [convDensity_pdf_eq, awgnOutputDensity_pdf_eq']
    -- Both sides equal `∫ p : ℝ × ℝ, f₁(p.1) * f₂(p.2) * φ_s(z - p.1 - p.2)`!
    have hφ_bdd : ∀ t : ℝ, gaussianPdf1D s t ≤ 1 / Real.sqrt (2 * Real.pi * s) := fun t => by
      unfold gaussianPdf1D
      have h1 : Real.exp (-(t ^ 2) / (2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
      calc 1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(t ^ 2) / (2 * s))
          ≤ 1 / Real.sqrt (2 * Real.pi * s) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / Real.sqrt (2 * Real.pi * s) := mul_one _
    have hprod_int : Integrable (fun p : ℝ × ℝ => f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * gaussianPdf1D s (z - p.1 - p.2))
        (volume.prod volume) := by
      have hbase := (hf₁.mul_prod hf₂).const_mul (1 / Real.sqrt (2 * Real.pi * s))
      refine hbase.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
      · exact (((hf₁.aestronglyMeasurable.comp_fst).mul (hf₂.aestronglyMeasurable.comp_snd)).mul
          ((continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub continuous_fst).sub continuous_snd).pow 2 |>.neg.div_const (2 * s)))).aestronglyMeasurable))
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (f₁.nonneg _) (f₂.nonneg _)) (gaussianPdf1D_nonneg hs.le _))]
        calc f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * gaussianPdf1D s (z - p.1 - p.2)
            ≤ f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * (1 / Real.sqrt (2 * Real.pi * s)) :=
              mul_le_mul_of_nonneg_left (hφ_bdd _) (mul_nonneg (f₁.nonneg _) (f₂.nonneg _))
          _ = 1 / Real.sqrt (2 * Real.pi * s) * (f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2)) := by ring
    -- LHS = `∫ u, ∫ x, f₁(u) * f₂(x) * φ_s(z - u - x)`
    have hL : ∫ u : ℝ, f₁.pdf (fun _ => u) * (awgnOutputDensity f₂ s hs).pdf (fun _ => z - u) =
        ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * gaussianPdf1D s (z - p.1 - p.2) ∂(volume.prod volume) := by
      rw [MeasureTheory.integral_prod _ hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [awgnOutputDensity_pdf_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    -- RHS: substitute `w = u + x` (`x = w - u`)!
    have hR : ∫ w : ℝ, (convDensity f₁ f₂).pdf (fun _ => w) * gaussianPdf1D s (z - w) =
        ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * gaussianPdf1D s (z - p.1 - p.2) ∂(volume.prod volume) := by
      have hprod2 : Integrable (fun p : ℝ × ℝ => f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) * gaussianPdf1D s (z - p.2))
          (volume.prod volume) := by
        have hcomp := (shearSub_measurePreserving.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr hprod_int
        refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
        change f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) * gaussianPdf1D s (z - p.1 - (p.2 - p.1)) =
          f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) * gaussianPdf1D s (z - p.2)
        congr 2; ring
      have hmp_eq : ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) * gaussianPdf1D s (z - p.1 - (p.2 - p.1)) ∂(volume.prod volume) =
          ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * gaussianPdf1D s (z - p.1 - p.2) ∂(volume.prod volume) := by
        have h := hm_integral_comp_mp shearSub_measurePreserving
          (g := fun p : ℝ × ℝ => f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * gaussianPdf1D s (z - p.1 - p.2))
          hprod_int.aestronglyMeasurable
        simpa only [shearSubEquiv_apply] using h
      have hrew : ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) * gaussianPdf1D s (z - p.1 - (p.2 - p.1)) ∂(volume.prod volume) =
          ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) * gaussianPdf1D s (z - p.2) ∂(volume.prod volume) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => by
          dsimp only
          have heq : z - p.1 - (p.2 - p.1) = z - p.2 := by ring
          rw [heq])
      rw [← hmp_eq, hrew, MeasureTheory.integral_prod_symm _ hprod2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [convDensity_pdf_eq, ← integral_mul_const]
    rw [hL, hR]
  rw [hpdf_eq, (hasDerivAt_awgnOutputDensity_pdf (convDensity f₁ f₂) hs y).deriv]
  -- Step 2: expand `deriv (awgnOutputDensity f₂ s) (y - u)` via `hasDerivAt_awgnOutputDensity_pdf` and apply Fubini!
  have hker_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |-(t / s) * gaussianPdf1D s t| ≤ C := by
    -- `|t|/s * φ_s(t) ≤ (2 / (√s * √(2πs))) * exp(-t^2/(4s)) ≤ 2 / (√s * √(2πs))`!
    refine ⟨2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s)), by positivity, fun t => ?_⟩
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hs, abs_of_nonneg (gaussianPdf1D_nonneg hs.le _)]
    unfold gaussianPdf1D
    have hr : |t| / (2 * Real.sqrt s) ≤ 1 + (|t| / (2 * Real.sqrt s)) ^ 2 := by
      nlinarith [sq_nonneg (|t| / (2 * Real.sqrt s) - 1)]
    have hexp : 1 + (|t| / (2 * Real.sqrt s)) ^ 2 ≤ Real.exp ((|t| / (2 * Real.sqrt s)) ^ 2) := by
      linarith [Real.add_one_le_exp ((|t| / (2 * Real.sqrt s)) ^ 2)]
    have hsq : (|t| / (2 * Real.sqrt s)) ^ 2 = t ^ 2 / (4 * s) := by
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hs.le]; ring
    rw [hsq] at hr hexp
    have h1 : |t| / (2 * Real.sqrt s) ≤ Real.exp (t ^ 2 / (4 * s)) := le_trans hr hexp
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t ^ 2) / (2 * s))).le
    rw [← Real.exp_add] at h2
    have h3 : t ^ 2 / (4 * s) + -(t ^ 2) / (2 * s) = -(t ^ 2) / (4 * s) := by field_simp [hs.ne']; ring
    rw [h3] at h2
    have h4 : Real.exp (-(t ^ 2) / (4 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
    have h5 : |t| / (2 * Real.sqrt s) * Real.exp (-(t ^ 2) / (2 * s)) ≤ 1 := le_trans h2 h4
    have hfac : |t| / s * (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(t ^ 2) / (2 * s))) =
        (2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s))) *
          (|t| / (2 * Real.sqrt s) * Real.exp (-(t ^ 2) / (2 * s))) := by
      have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * s)).ne']
      rw [hsq_s]
    rw [hfac]
    calc (2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s))) * (|t| / (2 * Real.sqrt s) * Real.exp (-(t ^ 2) / (2 * s)))
        ≤ (2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s))) * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 / (Real.sqrt s * Real.sqrt (2 * Real.pi * s)) := mul_one _
  rcases hker_bdd with ⟨C, hC_nn, hC_le⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ => f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) *
      (-((y - p.1 - p.2) / s) * gaussianPdf1D s (y - p.1 - p.2))) (volume.prod volume) := by
    have hbase := (hf₁.mul_prod hf₂).const_mul C
    refine hbase.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hf₁.aestronglyMeasurable.comp_fst).mul (hf₂.aestronglyMeasurable.comp_snd)).mul
        ((((((continuous_const.sub continuous_fst).sub continuous_snd).div_const s).neg).mul
          (continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub continuous_fst).sub continuous_snd).pow 2 |>.neg.div_const (2 * s))))).aestronglyMeasurable))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (f₁.nonneg _) (f₂.nonneg _))]
      calc f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * |-((y - p.1 - p.2) / s) * gaussianPdf1D s (y - p.1 - p.2)|
          ≤ f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) * C :=
            mul_le_mul_of_nonneg_left (hC_le _) (mul_nonneg (f₁.nonneg _) (f₂.nonneg _))
        _ = C * (f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2)) := by ring
  have hprod2 : Integrable (fun p : ℝ × ℝ => f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) *
      (-((y - p.2) / s) * gaussianPdf1D s (y - p.2))) (volume.prod volume) := by
    have hcomp := (shearSub_measurePreserving.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr hprod_int
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    change f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) *
        (-((y - p.1 - (p.2 - p.1)) / s) * gaussianPdf1D s (y - p.1 - (p.2 - p.1))) = _
    congr 2 <;> congr 1 <;> ring
  have hL : ∫ w : ℝ, (convDensity f₁ f₂).pdf (fun _ => w) * (-((y - w) / s) * gaussianPdf1D s (y - w)) =
      ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) *
        (-((y - p.1 - p.2) / s) * gaussianPdf1D s (y - p.1 - p.2)) ∂(volume.prod volume) := by
    have hmp_eq : ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) *
        (-((y - p.1 - (p.2 - p.1)) / s) * gaussianPdf1D s (y - p.1 - (p.2 - p.1))) ∂(volume.prod volume) =
        ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) *
        (-((y - p.1 - p.2) / s) * gaussianPdf1D s (y - p.1 - p.2)) ∂(volume.prod volume) := by
      have h := hm_integral_comp_mp shearSub_measurePreserving
        (g := fun p : ℝ × ℝ => f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2) *
          (-((y - p.1 - p.2) / s) * gaussianPdf1D s (y - p.1 - p.2)))
        hprod_int.aestronglyMeasurable
      simpa only [shearSubEquiv_apply] using h
    have hrew : ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) *
        (-((y - p.1 - (p.2 - p.1)) / s) * gaussianPdf1D s (y - p.1 - (p.2 - p.1))) ∂(volume.prod volume) =
        ∫ p : ℝ × ℝ, f₁.pdf (fun _ => p.1) * f₂.pdf (fun _ => p.2 - p.1) *
        (-((y - p.2) / s) * gaussianPdf1D s (y - p.2)) ∂(volume.prod volume) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => by
        dsimp only
        have heq : y - p.1 - (p.2 - p.1) = y - p.2 := by ring
        rw [heq])
    rw [← hmp_eq, hrew, MeasureTheory.integral_prod_symm _ hprod2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [convDensity_pdf_eq, ← integral_mul_const]
  rw [hL, MeasureTheory.integral_prod _ hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [(hasDerivAt_awgnOutputDensity_pdf f₂ hs (y - u)).deriv, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

set_option maxHeartbeats 1600000 in
/-- **Hybrid Fisher-information monotonicity** (ABBN on `ℝ × Γ`):
    For any `V : HybridLaw Γ`, `n ≥ 1`, and `t > 0`,
    `((n + 1 : ℝ)) * J_mix((V.convPow (n + 1)).smooth ((n + 1) * t)) ≤ (n : ℝ) * J_mix((V.convPow n).smooth (n * t))`. -/
theorem hybrid_fisher_mono (V : HybridLaw Γ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ((n + 1 : ℕ) : ℝ) * ((V.convPow (n + 1)).smooth (((n + 1 : ℕ) : ℝ) * t) (by positivity)).mixedFisher ≤
      (n : ℝ) * ((V.convPow n).smooth ((n : ℝ) * t) (by positivity)).mixedFisher := by
  let _ : MeasurableSpace Γ := ⊤
  have _ : DiscreteMeasurableSpace Γ := ⟨fun _ => trivial⟩
  let m : ℕ := n + 1
  have hm : 1 ≤ m := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let Vt := V.smooth t ht
  let Tn := (V.convPow n).smooth ((n : ℝ) * t) (mul_pos hnR ht)
  let Tm := (V.convPow m).smooth ((m : ℝ) * t) (mul_pos hmR ht)
  -- Key identity: `Vt.convPow k` has the same `disc` and active `cond` as `(V.convPow k).smooth (k * t)`!
  have hpow_smooth : ∀ (k : ℕ) (hk : 1 ≤ k),
      (Vt.convPow k).disc = (V.convPow k).disc ∧
      ∀ c : Γ, 0 < (V.convPow k).disc.pmf c →
        (Vt.convPow k).cond c = ((V.convPow k).smooth ((k : ℝ) * t) (mul_pos (by exact_mod_cast (by omega : 0 < k)) ht)).cond c := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨rfl, fun c _ => ?_⟩
        unfold HybridLaw.convPow HybridLaw.smooth Vt
        dsimp only
        exact hm_awgn_congr_time (V.cond c) ht _ (by simp)
      | succ k' =>
        obtain ⟨hdisc_prev, hcond_prev⟩ := ih (by omega)
        have hdisc_eq : (Vt.convPow (k' + 2)).disc = (V.convPow (k' + 2)).disc := by
          change probDistConv (Vt.convPow (k' + 1)).disc Vt.disc = probDistConv (V.convPow (k' + 1)).disc V.disc
          rw [hdisc_prev]; rfl
        refine ⟨hdisc_eq, fun c hc => ?_⟩
        have h1 : (Vt.convPow (k' + 2)).cond c =
            (((V.convPow (k' + 1)).smooth (((k' + 1 : ℕ) : ℝ) * t) (by positivity)).conv (V.smooth t ht)).cond c := by
          change ((Vt.convPow (k' + 1)).conv Vt).cond c = _
          unfold HybridLaw.conv
          have hc' : 0 < (probDistConv (Vt.convPow (k' + 1)).disc Vt.disc).pmf c := by
            rw [hdisc_prev]; exact hc
          have hc'' : 0 < (probDistConv ((V.convPow (k' + 1)).smooth (((k' + 1 : ℕ) : ℝ) * t) (by positivity)).disc (V.smooth t ht).disc).pmf c := hc
          dsimp only
          rw [dif_pos hc', dif_pos hc'']
          refine hm_density_ext ?_
          funext x
          unfold mixDensity; dsimp only
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          have hd_eq : (Vt.convPow (k' + 1)).disc.pmf c₁ = (V.convPow (k' + 1)).disc.pmf c₁ := by rw [hdisc_prev]
          have hd_tot : (probDistConv (Vt.convPow (k' + 1)).disc Vt.disc).pmf c =
              (probDistConv (V.convPow (k' + 1)).disc V.disc).pmf c := by rw [hdisc_prev]; rfl
          by_cases hc₁ : 0 < (V.convPow (k' + 1)).disc.pmf c₁
          · rw [hcond_prev c₁ hc₁, hd_eq, hd_tot]; rfl
          · have h0 : (V.convPow (k' + 1)).disc.pmf c₁ = 0 :=
              le_antisymm (not_lt.mp hc₁) ((V.convPow (k' + 1)).disc.nonneg c₁)
            simp [hd_eq, h0, HybridLaw.smooth]
        rw [h1, HybridLaw.smooth_conv_cond _ _ _ _ c hc]
        have htime : ((k' + 1 : ℕ) : ℝ) * t + t = ((k' + 2 : ℕ) : ℝ) * t := by push_cast; ring
        unfold HybridLaw.smooth; dsimp only
        exact hm_awgn_congr_time ((V.convPow (k' + 2)).cond c) _ _ htime
  have hTn_meas : (Vt.convPow n).toMeasure = Tn.toMeasure := by
    obtain ⟨hd, hc⟩ := hpow_smooth n hn
    unfold HybridLaw.toMeasure
    congr 1; funext c
    by_cases hpos : 0 < (V.convPow n).disc.pmf c
    · rw [hd, hc c hpos]; rfl
    · have h0 : (V.convPow n).disc.pmf c = 0 := le_antisymm (not_lt.mp hpos) ((V.convPow n).disc.nonneg c)
      rw [hd, h0]; simp [Tn, HybridLaw.smooth, h0]
  have hTm_meas : (Vt.convPow m).toMeasure = Tm.toMeasure := by
    obtain ⟨hd, hc⟩ := hpow_smooth m hm
    unfold HybridLaw.toMeasure
    congr 1; funext c
    by_cases hpos : 0 < (V.convPow m).disc.pmf c
    · rw [hd, hc c hpos]; rfl
    · have h0 : (V.convPow m).disc.pmf c = 0 := le_antisymm (not_lt.mp hpos) ((V.convPow m).disc.nonneg c)
      rw [hd, h0]; simp [Tm, HybridLaw.smooth, h0]
  -- Define product probability measure `μm := Measure.pi (fun _ : Fin m => Vt.toMeasure)`
  have := Vt.toMeasure_isProbability
  have := Tn.toMeasure_isProbability
  have := Tm.toMeasure_isProbability
  let μm : Measure (Fin m → ℝ × Γ) := Measure.pi (fun _ : Fin m => Vt.toMeasure)
  let W : (Fin m → ℝ × Γ) → ℝ × Γ := fun x => (∑ i : Fin m, (x i).1, ∑ i : Fin m, (x i).2)
  let Wj : Fin m → (Fin m → ℝ × Γ) → ℝ × Γ := fun j x =>
    (∑ i : Fin n, (x (j.succAbove i)).1, ∑ i : Fin n, (x (j.succAbove i)).2)
  let ψ : Fin m → (Fin m → ℝ × Γ) → ℝ := fun j x => Tn.score (Wj j x)
  let ρW : (Fin m → ℝ × Γ) → ℝ := fun x => Tm.score (W x)
  have hm_sumM : Measurable W :=
    (Finset.measurable_sum Finset.univ fun i _ => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Finset.measurable_sum Finset.univ fun i _ => measurable_snd.comp (measurable_pi_apply i))
  have hm_sumN : Measurable (fun y : Fin n → ℝ × Γ => (∑ i : Fin n, (y i).1, ∑ i : Fin n, (y i).2)) :=
    (Finset.measurable_sum Finset.univ fun i _ => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Finset.measurable_sum Finset.univ fun i _ => measurable_snd.comp (measurable_pi_apply i))
  -- Measure-preserving maps `W : μm → Tm.toMeasure` and `Wj j : μm → Tn.toMeasure`
  have hmp_W : MeasurePreserving W μm Tm.toMeasure :=
    ⟨hm_sumM, by rw [← hTm_meas]; exact HybridLaw.map_sum_toMeasure Vt m hm⟩
  have hmp_Wj : ∀ j : Fin m, MeasurePreserving (Wj j) μm Tn.toMeasure := by
    intro j
    let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin m => ℝ × Γ) j
    have hmp_e := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin m => Vt.toMeasure) j
    have hfact : Wj j = (fun y : Fin n → ℝ × Γ => (∑ i : Fin n, (y i).1, ∑ i : Fin n, (y i).2)) ∘ Prod.snd ∘ e_j := by
      funext x; rfl
    refine ⟨by rw [hfact]; exact hm_sumN.comp (measurable_snd.comp e_j.measurable), ?_⟩
    rw [hfact, ← Measure.map_map hm_sumN (measurable_snd.comp e_j.measurable),
        ← Measure.map_map measurable_snd e_j.measurable,
        hmp_e.map_eq, Measure.map_snd_prod, measure_univ, one_smul, ← hTn_meas]
    exact HybridLaw.map_sum_toMeasure Vt n hn
  -- Helper: `score` of any smoothed law `S = L.smooth s hs` is in `MemLp 2 S.toMeasure`,
  -- with `∫ score^2 = S.mixedFisher` and `∫ score = 0`!
  have hscore_props : ∀ (L : HybridLaw Γ) {s : ℝ} (hs : 0 < s),
      let S := L.smooth s hs
      MemLp S.score 2 S.toMeasure ∧
      (∫ p, (S.score p) ^ 2 ∂S.toMeasure = S.mixedFisher) ∧
      (∫ p, S.score p ∂S.toMeasure = 0) := by
    intro L s hs S
    have := S.toMeasure_isProbability
    have hmeas_sc : ∀ c : Γ, Measurable (fun y : ℝ => S.score (y, c)) := by
      intro c
      by_cases hc : 0 < S.disc.pmf c
      · have hrew : (fun y : ℝ => S.score (y, c)) = fun y =>
            deriv (fun z : ℝ => (S.cond c).pdf (fun _ => z)) y / (S.cond c).pdf (fun _ => y) := by
          funext y; unfold HybridLaw.score; rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        rw [hrew]
        exact (measurable_deriv _).div (by
          have hcont : Continuous (fun z : ℝ => (S.cond c).pdf (fun _ => z)) :=
            continuous_iff_continuousAt.mpr fun z => (hasDerivAt_awgnOutputDensity_pdf (L.cond c) hs z).continuousAt
          exact hcont.measurable)
      · have hrew : (fun y : ℝ => S.score (y, c)) = fun _ => 0 := by
          funext y; unfold HybridLaw.score; rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        rw [hrew]; exact measurable_const
    have hint_sq_c : ∀ c : Γ, 0 < S.disc.pmf c →
        Integrable (fun y : ℝ => (S.cond c).pdf (fun _ => y) * (S.score (y, c)) ^ 2) volume := by
      intro c hc
      -- `(S.cond c).pdf y * (deriv f y / f y)^2 = (deriv f y)^2 / f y`!
      have hrew : (fun y : ℝ => (S.cond c).pdf (fun _ => y) * (S.score (y, c)) ^ 2) =
          fun y : ℝ => (deriv (fun z : ℝ => (S.cond c).pdf (fun _ => z)) y) ^ 2 / (S.cond c).pdf (fun _ => y) := by
        funext y
        unfold HybridLaw.score
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        have hpos : 0 < (S.cond c).pdf (fun _ => y) := awgnOutputDensity_pdf_pos (L.cond c) hs y
        field_simp [hpos.ne']
      rw [hrew]
      -- Use `fisherInfo_awgnOutput_le_inv` or direct `L²` bound: wait, `deriv f y / f y` is bounded by `|y|/s + ...`?
      -- Even better: `fisherInfo (awgnOutputDensity f s hs)` is integrable because `fisherInfo_awgnOutput_le_inv`
      -- already exists, AND `integral_nonneg`? Wait: in Lean `∫ h ≤ 1/s` alone doesn't prove `Integrable h`,
      -- we need `Integrable ((deriv g)^2 / g)` directly!
      -- By Cauchy–Schwarz on `g(y) = ∫ f(x) φ_s(y-x) dx` and `deriv g(y) = ∫ f(x) (-(y-x)/s) φ_s(y-x) dx`:
      -- `(deriv g(y))^2 / g(y) ≤ ∫ f(x) ((y-x)/s)^2 φ_s(y-x) dx` (which has integral `1 / s`!)
      have hdom : Integrable (fun y : ℝ => ∫ x : ℝ, (L.cond c).pdf (fun _ => x) *
          (((y - x) / s) ^ 2 * gaussianPdf1D s (y - x))) volume := by
        have hf1 : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x)) volume := by
          rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert (L.cond c).integrable using 1
          funext x; congr 1; ext i; fin_cases i; rfl
        have hker : Integrable (fun u : ℝ => (u / s) ^ 2 * gaussianPdf1D s u) volume := by
          have hgauss := integrable_exp_neg_mul_sq (b := 1 / (4 * s)) (by positivity)
          refine (hgauss.const_mul (4 / (s * Real.sqrt (2 * Real.pi * s)))).mono' ?_
            (Filter.Eventually.of_forall fun u => ?_)
          · exact (((continuous_id.div_const s).pow 2).mul (continuous_const.mul
              (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const (2 * s))))).aestronglyMeasurable
          · unfold gaussianPdf1D
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 : u ^ 2 / (4 * s) ≤ Real.exp (u ^ 2 / (4 * s)) := by
              linarith [Real.add_one_le_exp (u ^ 2 / (4 * s))]
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(u ^ 2) / (2 * s))).le
            rw [← Real.exp_add] at h2
            have h3 : u ^ 2 / (4 * s) + -(u ^ 2) / (2 * s) = -(1 / (4 * s)) * u ^ 2 := by
              field_simp [hs.ne']; ring
            rw [h3] at h2
            have hfac : (u / s) ^ 2 * (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-(u ^ 2) / (2 * s))) =
                (4 / (s * Real.sqrt (2 * Real.pi * s))) * (u ^ 2 / (4 * s) * Real.exp (-(u ^ 2) / (2 * s))) := by
              field_simp [hs.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * s)).ne']
            rw [hfac]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have hprod : Integrable (fun p : ℝ × ℝ => (L.cond c).pdf (fun _ => p.1) *
            (((p.2 - p.1) / s) ^ 2 * gaussianPdf1D s (p.2 - p.1))) (volume.prod volume) :=
          (shearSub_measurePreserving.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr (hf1.mul_prod hker)
        exact hprod.integral_prod_right
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact ((measurable_deriv _).pow_const 2 |>.div (continuous_iff_continuousAt.mpr fun z =>
          (hasDerivAt_awgnOutputDensity_pdf (L.cond c) hs z).continuousAt).measurable).aestronglyMeasurable
      · have hpos : 0 < (S.cond c).pdf (fun _ => y) := awgnOutputDensity_pdf_pos (L.cond c) hs y
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
        -- Pointwise Cauchy–Schwarz: `(deriv g y)^2 ≤ g(y) * ∫ f(x) ((y-x)/s)^2 φ_s(y-x) dx`!
        rw [div_le_iff₀ hpos]
        change (deriv (fun z : ℝ => (awgnOutputDensity (L.cond c) s hs).pdf (fun _ => z)) y) ^ 2 ≤
          (∫ x : ℝ, (L.cond c).pdf (fun _ => x) * (((y - x) / s) ^ 2 * gaussianPdf1D s (y - x))) *
            (awgnOutputDensity (L.cond c) s hs).pdf (fun _ => y)
        have hg_eq : (awgnOutputDensity (L.cond c) s hs).pdf (fun _ => y) =
            ∫ x : ℝ, (L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x) := awgnOutputDensity_pdf_eq' (L.cond c) hs y
        have hdg_eq := (hasDerivAt_awgnOutputDensity_pdf (L.cond c) hs y).deriv
        rw [hdg_eq, hg_eq]
        -- For every `t : ℝ`, `0 ≤ ∫ x, f(x) φ_s(y-x) (t - (y-x)/s)^2 dx`, which is a nonnegative quadratic in `t`!
        let A := ∫ x : ℝ, (L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x)
        let B := ∫ x : ℝ, (L.cond c).pdf (fun _ => x) * (-((y - x) / s) * gaussianPdf1D s (y - x))
        let C := ∫ x : ℝ, (L.cond c).pdf (fun _ => x) * (((y - x) / s) ^ 2 * gaussianPdf1D s (y - x))
        have hApos : 0 < A := by dsimp only [A]; rw [← hg_eq]; exact awgnOutputDensity_pdf_pos (L.cond c) hs y
        have hintA : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x)) volume := by
          have hf1 : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x)) volume := by
            rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert (L.cond c).integrable using 1
            funext x; congr 1; ext i; fin_cases i; rfl
          refine (hf1.const_mul (1 / Real.sqrt (2 * Real.pi * s))).mono'
            (hf1.aestronglyMeasurable.mul (continuous_const.mul (Real.continuous_exp.comp
              (((continuous_const.sub continuous_id).pow 2).neg.div_const (2 * s)))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((L.cond c).nonneg _) (gaussianPdf1D_nonneg hs.le _))]
          have hexp : Real.exp (-((y - x) ^ 2) / (2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          unfold gaussianPdf1D
          have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi * s))
          nlinarith [(L.cond c).nonneg (fun _ => x)]
        have hintC : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x) * (((y - x) / s) ^ 2 * gaussianPdf1D s (y - x))) volume := by
          have hf1 : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x)) volume := by
            rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert (L.cond c).integrable using 1
            funext x; congr 1; ext i; fin_cases i; rfl
          -- `((y-x)/s)^2 * exp(-(y-x)^2/(2s)) ≤ 2 / (e * s) ≤ 2 / s`!
          refine (hf1.const_mul (2 / (s * Real.sqrt (2 * Real.pi * s)))).mono'
            (hf1.aestronglyMeasurable.mul ((((continuous_const.sub continuous_id).div_const s).pow 2).mul
              (continuous_const.mul (Real.continuous_exp.comp
                (((continuous_const.sub continuous_id).pow 2).neg.div_const (2 * s))))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((L.cond c).nonneg _) (mul_nonneg (sq_nonneg _) (gaussianPdf1D_nonneg hs.le _)))]
          unfold gaussianPdf1D
          have h1 : (y - x) ^ 2 / (2 * s) ≤ Real.exp ((y - x) ^ 2 / (2 * s)) := by
            linarith [Real.add_one_le_exp ((y - x) ^ 2 / (2 * s))]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((y - x) ^ 2) / (2 * s))).le
          rw [← Real.exp_add] at h2
          have h3 : (y - x) ^ 2 / (2 * s) + -((y - x) ^ 2) / (2 * s) = 0 := by ring
          rw [h3, Real.exp_zero] at h2
          have h4 : ((y - x) / s) ^ 2 * (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-((y - x) ^ 2) / (2 * s))) ≤
              2 / (s * Real.sqrt (2 * Real.pi * s)) := by
            have hfac : ((y - x) / s) ^ 2 * (1 / Real.sqrt (2 * Real.pi * s) * Real.exp (-((y - x) ^ 2) / (2 * s))) =
                (2 / (s * Real.sqrt (2 * Real.pi * s))) * ((y - x) ^ 2 / (2 * s) * Real.exp (-((y - x) ^ 2) / (2 * s))) := by
              field_simp [hs.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * s)).ne']
            rw [hfac]
            nlinarith [show 0 ≤ 2 / (s * Real.sqrt (2 * Real.pi * s)) by positivity]
          nlinarith [(L.cond c).nonneg (fun _ => x)]
        have hintB : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x) * (-((y - x) / s) * gaussianPdf1D s (y - x))) volume := by
          refine (hintA.add hintC).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
          · have hf1 : Integrable (fun x : ℝ => (L.cond c).pdf (fun _ => x)) volume := by
              rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert (L.cond c).integrable using 1
              funext x; congr 1; ext i; fin_cases i; rfl
            exact hf1.aestronglyMeasurable.mul ((((continuous_const.sub continuous_id).div_const s).neg).mul
              (continuous_const.mul (Real.continuous_exp.comp
                (((continuous_const.sub continuous_id).pow 2).neg.div_const (2 * s))))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((L.cond c).nonneg _), abs_mul, abs_neg,
                abs_of_nonneg (gaussianPdf1D_nonneg hs.le _)]
            have hsq : |(y - x) / s| ≤ 1 + ((y - x) / s) ^ 2 := by
              nlinarith [sq_nonneg (|(y - x) / s| - 1), sq_abs ((y - x) / s)]
            have hnn : 0 ≤ (L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x) :=
              mul_nonneg ((L.cond c).nonneg _) (gaussianPdf1D_nonneg hs.le _)
            change (L.cond c).pdf (fun _ => x) * (|(y - x) / s| * gaussianPdf1D s (y - x)) ≤
              (L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x) +
                (L.cond c).pdf (fun _ => x) * (((y - x) / s) ^ 2 * gaussianPdf1D s (y - x))
            nlinarith
        have hquad : 0 ≤ ∫ x : ℝ, (L.cond c).pdf (fun _ => x) *
            ((B / A - (-((y - x) / s))) ^ 2 * gaussianPdf1D s (y - x)) :=
          integral_nonneg fun x => mul_nonneg ((L.cond c).nonneg _) (mul_nonneg (sq_nonneg _) (gaussianPdf1D_nonneg hs.le _))
        have hexp : (fun x : ℝ => (L.cond c).pdf (fun _ => x) * ((B / A - (-((y - x) / s))) ^ 2 * gaussianPdf1D s (y - x))) =
            fun x => (B / A) ^ 2 * ((L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x)) -
              2 * (B / A) * ((L.cond c).pdf (fun _ => x) * (-((y - x) / s) * gaussianPdf1D s (y - x))) +
              ((L.cond c).pdf (fun _ => x) * (((y - x) / s) ^ 2 * gaussianPdf1D s (y - x))) := by
          funext x; ring
        have hAB : Integrable (fun x : ℝ => (B / A) ^ 2 * ((L.cond c).pdf (fun _ => x) * gaussianPdf1D s (y - x)) -
            2 * (B / A) * ((L.cond c).pdf (fun _ => x) * (-((y - x) / s) * gaussianPdf1D s (y - x)))) volume :=
          (hintA.const_mul _).sub (hintB.const_mul _)
        rw [hexp, integral_add hAB hintC,
            integral_sub (hintA.const_mul _) (hintB.const_mul _), integral_const_mul, integral_const_mul] at hquad
        have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
          field_simp [hApos.ne']; ring
        have h2 : 0 ≤ C - B ^ 2 / A := by linarith
        have h3 : B ^ 2 / A ≤ C := by linarith
        rwa [div_le_iff₀ hApos] at h3
    have hL2 : MemLp S.score 2 S.toMeasure := by
      rw [memLp_two_iff_integrable_sq]
      · exact S.integrable_toMeasure_of (fun p => (S.score p) ^ 2)
          (fun c => ((hmeas_sc c).pow_const 2).aestronglyMeasurable) hint_sq_c
      · refine Measurable.aestronglyMeasurable fun s hs_m => ?_
        have hpre : S.score ⁻¹' s = ⋃ c : Γ, ((fun y : ℝ => S.score (y, c)) ⁻¹' s) ×ˢ ({c} : Set Γ) := by
          ext ⟨y, c⟩; simp
        rw [hpre]
        exact MeasurableSet.iUnion fun c => (hmeas_sc c hs_m).prod (MeasurableSet.singleton c)
    have hInt_sq : ∫ p, (S.score p) ^ 2 ∂S.toMeasure = S.mixedFisher := by
      rw [S.integral_toMeasure _ hL2.integrable_sq]
      unfold HybridLaw.mixedFisher
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : 0 < S.disc.pmf c
      · congr 1
        unfold fisherInfo
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        unfold HybridLaw.score
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        have hpos : 0 < (S.cond c).pdf (fun _ => y) := awgnOutputDensity_pdf_pos (L.cond c) hs y
        field_simp [hpos.ne']
      · have h0 : S.disc.pmf c = 0 := le_antisymm (not_lt.mp hc) (S.disc.nonneg c)
        simp [h0]
    have hInt_mean : ∫ p, S.score p ∂S.toMeasure = 0 := by
      rw [S.integral_toMeasure _ (hL2.integrable one_le_two)]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : 0 < S.disc.pmf c
      · have hrew : (fun y : ℝ => (S.cond c).pdf (fun _ => y) * S.score (y, c)) =
            deriv (fun z : ℝ => (S.cond c).pdf (fun _ => z)) := by
          funext y; unfold HybridLaw.score
          rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          have hpos := awgnOutputDensity_pdf_pos (L.cond c) hs y
          exact mul_div_cancel₀ _ hpos.ne'
        rw [hrew]
        change S.disc.pmf c * ∫ y : ℝ, deriv (fun z : ℝ => (awgnOutputDensity (L.cond c) s hs).pdf (fun _ => z)) y = 0
        rw [integral_deriv_awgnOutputDensity_eq_zero (L.cond c) hs, mul_zero]
      · have h0 : S.disc.pmf c = 0 := le_antisymm (not_lt.mp hc) (S.disc.nonneg c)
        simp [h0]
    exact ⟨hL2, hInt_sq, hInt_mean⟩
  obtain ⟨hTn_L2, hTn_sq, hTn_mean⟩ := hscore_props (V.convPow n) (mul_pos hnR ht)
  obtain ⟨hTm_L2, hTm_sq, _⟩ := hscore_props (V.convPow m) (mul_pos hmR ht)
  -- Pull back `hTn_L2`, `hTn_sq`, `hTn_mean` to `ψ j` via `hmp_Wj j`!
  have hψ_L2 : ∀ j : Fin m, MemLp (ψ j) 2 μm := fun j => hTn_L2.comp_measurePreserving (hmp_Wj j)
  have hψ_sq : ∀ j : Fin m, ∫ x, (ψ j x) ^ 2 ∂μm = Tn.mixedFisher := fun j => by
    rw [← hTn_sq]; exact hm_integral_comp_mp (hmp_Wj j) hTn_L2.integrable_sq.aestronglyMeasurable
  have hψ_mean : ∀ j : Fin m, ∫ x, ψ j x ∂μm = 0 := fun j => by
    rw [← hTn_mean]; exact hm_integral_comp_mp (hmp_Wj j) (hTn_L2.integrable one_le_two).aestronglyMeasurable
  have hψ_indep : ∀ (j : Fin m) (x x' : Fin m → ℝ × Γ), (∀ i : Fin m, i ≠ j → x i = x' i) → ψ j x = ψ j x' := by
    intro j x x' hxx
    dsimp only [ψ, Wj]
    congr 1
    have h1 : ∑ i : Fin n, (x (j.succAbove i)).1 = ∑ i : Fin n, (x' (j.succAbove i)).1 :=
      Finset.sum_congr rfl fun i _ => congrArg Prod.fst (hxx _ (Fin.succAbove_ne j i))
    have h2 : ∑ i : Fin n, (x (j.succAbove i)).2 = ∑ i : Fin n, (x' (j.succAbove i)).2 :=
      Finset.sum_congr rfl fun i _ => congrArg Prod.snd (hxx _ (Fin.succAbove_ne j i))
    exact Prod.ext h1 h2
  have hρW_L2 : MemLp ρW 2 μm := hTm_L2.comp_measurePreserving hmp_W
  have hρW_sq : ∫ x, (ρW x) ^ 2 ∂μm = Tm.mixedFisher := by
    change ∫ x, (Tm.score (W x)) ^ 2 ∂μm = Tm.mixedFisher
    rw [← hTm_sq]
    exact hm_integral_comp_mp hmp_W (g := fun p => (Tm.score p) ^ 2) hTm_L2.integrable_sq.aestronglyMeasurable
  -- **Score-projection identity**: `∫ x, ρW x * ψ j x ∂μm = Tm.mixedFisher` for every `j : Fin m`!
  have hproj : ∀ j : Fin m, ∫ x, ρW x * ψ j x ∂μm = Tm.mixedFisher := by
    intro j
    -- Split `x` into `(x j, Wj j x)` with joint distribution `Vt.toMeasure.prod Tn.toMeasure`!
    let e_j := MeasurableEquiv.piFinSuccAbove (fun _ : Fin m => ℝ × Γ) j
    have hmp_e := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin m => Vt.toMeasure) j
    let sumN : (Fin n → ℝ × Γ) → ℝ × Γ := fun y => (∑ i : Fin n, (y i).1, ∑ i : Fin n, (y i).2)
    have hmp_pair : MeasurePreserving (fun x : Fin m → ℝ × Γ => (x j, Wj j x)) μm (Vt.toMeasure.prod Tn.toMeasure) := by
      have hfact : (fun x : Fin m → ℝ × Γ => (x j, Wj j x)) = (Prod.map id sumN) ∘ e_j := by
        funext x; rfl
      refine ⟨by rw [hfact]; exact (measurable_id.prodMap hm_sumN).comp e_j.measurable, ?_⟩
      rw [hfact, ← Measure.map_map (measurable_id.prodMap hm_sumN) e_j.measurable, hmp_e.map_eq,
          ← Measure.map_prod_map _ _ measurable_id hm_sumN, Measure.map_id, ← hTn_meas]
      congr 1; exact HybridLaw.map_sum_toMeasure Vt n hn
    have hW_split : ∀ x : Fin m → ℝ × Γ,
        W x = ((x j).1 + (Wj j x).1, (x j).2 + (Wj j x).2) := by
      intro x; dsimp only [W, Wj]
      exact Prod.ext (Fin.sum_univ_succAbove (fun i => (x i).1) j)
        (Fin.sum_univ_succAbove (fun i => (x i).2) j)
    have hrew : (fun x : Fin m → ℝ × Γ => ρW x * ψ j x) =
        (fun pq : (ℝ × Γ) × (ℝ × Γ) => Tm.score (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2) * Tn.score pq.2) ∘
          (fun x => (x j, Wj j x)) := by
      funext x; simp only [Function.comp_def, ρW, ψ, hW_split x]
    let add2 : (ℝ × Γ) × (ℝ × Γ) → ℝ × Γ := fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
    have hm_add2 : Measurable add2 :=
      (measurable_fst.comp measurable_fst |>.add (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst |>.add (measurable_snd.comp measurable_snd))
    have hmp_add : MeasurePreserving add2 (Vt.toMeasure.prod Tn.toMeasure) Tm.toMeasure := by
      refine ⟨hm_add2, ?_⟩
      rw [← hmp_pair.map_eq, Measure.map_map hm_add2 hmp_pair.measurable]
      have hcomp : add2 ∘ (fun x : Fin m → ℝ × Γ => (x j, Wj j x)) = W := by
        funext x; exact (hW_split x).symm
      rw [hcomp, hmp_W.map_eq]
    have hint_pq : Integrable (fun pq : (ℝ × Γ) × (ℝ × Γ) => Tm.score (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2) * Tn.score pq.2)
        (Vt.toMeasure.prod Tn.toMeasure) := by
      have h1 : MemLp (fun pq : (ℝ × Γ) × (ℝ × Γ) => Tm.score (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)) 2
          (Vt.toMeasure.prod Tn.toMeasure) := hTm_L2.comp_measurePreserving hmp_add
      have h2 : MemLp (fun pq : (ℝ × Γ) × (ℝ × Γ) => Tn.score pq.2) 2
          (Vt.toMeasure.prod Tn.toMeasure) := hTn_L2.comp_measurePreserving MeasureTheory.measurePreserving_snd
      exact h1.integrable_mul h2
    have hrew' : ∀ x : Fin m → ℝ × Γ, ρW x * ψ j x =
        Tm.score ((x j).1 + (Wj j x).1, (x j).2 + (Wj j x).2) * Tn.score (Wj j x) := fun x => congrFun hrew x
    simp_rw [hrew']
    rw [hm_integral_comp_mp hmp_pair (g := fun pq : (ℝ × Γ) × (ℝ × Γ) => Tm.score (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2) * Tn.score pq.2)
      hint_pq.aestronglyMeasurable]
    -- Extract slice integrability for each active `(c₁, c₂)`:
    have hslice_int : ∀ c₁ c₂ : Γ, 0 < Vt.disc.pmf c₁ → 0 < Tn.disc.pmf c₂ →
        Integrable (fun p : ℝ × ℝ => (Vt.cond c₁).pdf (fun _ => p.1) *
          deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) p.2 *
          Tm.score (p.1 + p.2, c₁ + c₂)) (volume.prod volume) := by
      intro c₁ c₂ hc₁ hc₂
      have hf₁ : Integrable (fun u : ℝ => (Vt.cond c₁).pdf (fun _ => u)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert (Vt.cond c₁).integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      have hf₂ : Integrable (fun v : ℝ => (Tn.cond c₂).pdf (fun _ => v)) volume := by
        rw [← InfoTheory.Bridge.integrable_fin1_iff]; convert (Tn.cond c₂).integrable using 1
        funext x; congr 1; ext i; fin_cases i; rfl
      haveI : IsFiniteMeasure (volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))) := by
        constructor
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hf₁ (Filter.Eventually.of_forall fun _ => (Vt.cond c₁).nonneg _)]
        exact ENNReal.ofReal_lt_top
      haveI : IsFiniteMeasure (volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v)))) := by
        constructor
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hf₂ (Filter.Eventually.of_forall fun _ => (Tn.cond c₂).nonneg _)]
        exact ENNReal.ofReal_lt_top
      have hprod_le : (ENNReal.ofReal (Vt.disc.pmf c₁ * Tn.disc.pmf c₂)) •
          (((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).prod
            (volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v))))).map
            (fun uv : ℝ × ℝ => ((uv.1, c₁), (uv.2, c₂)))) ≤ Vt.toMeasure.prod Tn.toMeasure := by
        have h1 : (ENNReal.ofReal (Vt.disc.pmf c₁)) •
            ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).map (fun u => (u, c₁))) ≤
            Vt.toMeasure := Measure.le_sum (fun c => (ENNReal.ofReal (Vt.disc.pmf c)) •
              ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c).pdf (fun _ => u)))).map (fun u => (u, c)))) c₁
        have h2 : (ENNReal.ofReal (Tn.disc.pmf c₂)) •
            ((volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v)))).map (fun v => (v, c₂))) ≤
            Tn.toMeasure := Measure.le_sum (fun c => (ENNReal.ofReal (Tn.disc.pmf c)) •
              ((volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c).pdf (fun _ => v)))).map (fun v => (v, c)))) c₂
        have h3 := Measure.prod_mono h1 h2
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (Vt.disc.nonneg c₁)] at h3
        have hmap_prod : ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).prod
            (volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v))))).map
            (fun uv : ℝ × ℝ => ((uv.1, c₁), (uv.2, c₂))) =
          ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).map (fun u => (u, c₁))).prod
            ((volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v)))).map (fun v => (v, c₂))) := by
          refine Measure.ext_prod fun {s t} hs ht => ?_
          have hm1 : Measurable (fun u : ℝ => (u, c₁)) := measurable_id.prodMk measurable_const
          have hm2 : Measurable (fun v : ℝ => (v, c₂)) := measurable_id.prodMk measurable_const
          have hm12 : Measurable (fun uv : ℝ × ℝ => ((uv.1, c₁), (uv.2, c₂))) := hm1.prodMap hm2
          rw [Measure.map_apply hm12 (hs.prod ht), Measure.prod_prod,
              Measure.map_apply hm1 hs, Measure.map_apply hm2 ht]
          have hpre : (fun uv : ℝ × ℝ => ((uv.1, c₁), (uv.2, c₂))) ⁻¹' (s ×ˢ t) =
              ((fun u : ℝ => (u, c₁)) ⁻¹' s) ×ˢ ((fun v : ℝ => (v, c₂)) ⁻¹' t) := rfl
          rw [hpre, Measure.prod_prod]
        rwa [← hmap_prod] at h3
      have hint_sub := hint_pq.mono_measure hprod_le
      have hpos12 : 0 < Vt.disc.pmf c₁ * Tn.disc.pmf c₂ := mul_pos hc₁ hc₂
      rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos12).ne' ENNReal.ofReal_ne_top] at hint_sub
      have hint_uv : Integrable (fun uv : ℝ × ℝ => Tm.score (uv.1 + uv.2, c₁ + c₂) * Tn.score (uv.2, c₂))
          ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).prod
           (volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v))))) :=
        (integrable_map_measure hint_sub.aestronglyMeasurable
          ((measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)).aemeasurable).mp hint_sub
      have hwd_prod : (volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).prod
          (volume.withDensity (fun v : ℝ => ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => v)))) =
          (volume.prod volume).withDensity (fun uv : ℝ × ℝ =>
            ↑(Real.toNNReal ((Vt.cond c₁).pdf (fun _ => uv.1) * (Tn.cond c₂).pdf (fun _ => uv.2)))) := by
        refine Measure.ext_prod fun {s t} hs ht => ?_
        rw [Measure.prod_prod, withDensity_apply _ hs, withDensity_apply _ ht,
            withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict (μ := volume) (ν := volume)]
        have hrew_prod : (fun uv : ℝ × ℝ => (↑(Real.toNNReal ((Vt.cond c₁).pdf (fun _ => uv.1) * (Tn.cond c₂).pdf (fun _ => uv.2))) : ℝ≥0∞)) =
            fun uv => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => uv.1)) * ENNReal.ofReal ((Tn.cond c₂).pdf (fun _ => uv.2)) := by
          funext uv; exact ENNReal.ofReal_mul ((Vt.cond c₁).nonneg _)
        rw [hrew_prod, MeasureTheory.lintegral_prod_mul hf₁.aemeasurable.ennreal_ofReal.restrict hf₂.aemeasurable.ennreal_ofReal.restrict]
      rw [hwd_prod] at hint_uv
      have hmeas_fg : AEMeasurable (fun uv : ℝ × ℝ =>
          Real.toNNReal ((Vt.cond c₁).pdf (fun _ => uv.1) * (Tn.cond c₂).pdf (fun _ => uv.2))) (volume.prod volume) :=
        ((hf₁.aemeasurable.comp_fst).mul (hf₂.aemeasurable.comp_snd)).real_toNNReal
      rw [integrable_withDensity_iff_integrable_smul₀ hmeas_fg] at hint_uv
      refine hint_uv.congr (Filter.Eventually.of_forall fun uv => ?_)
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg ((Vt.cond c₁).nonneg _) ((Tn.cond c₂).nonneg _)), smul_eq_mul]
      have hscore_n : Tn.score (uv.2, c₂) =
          deriv (fun z => (Tn.cond c₂).pdf (fun _ => z)) uv.2 / (Tn.cond c₂).pdf (fun _ => uv.2) := by
        unfold HybridLaw.score
        rw [ite_eq_left_iff.mpr (fun h => absurd hc₂ h)]
      rw [hscore_n]
      have hpos2 : 0 < (Tn.cond c₂).pdf (fun _ => uv.2) :=
        awgnOutputDensity_pdf_pos ((V.convPow n).cond c₂) (mul_pos hnR ht) uv.2
      field_simp [hpos2.ne']
    -- Expand `∫ pq, ... ∂(Vt.toMeasure.prod Tn.toMeasure)` into the double sum over `(c₁, c₂)`!
    rw [MeasureTheory.integral_prod _ hint_pq, HybridLaw.integral_toMeasure Vt _ hint_pq.integral_prod_left]
    have hinner_eval : ∀ c₁ : Γ, Vt.disc.pmf c₁ *
        ∫ u : ℝ, (Vt.cond c₁).pdf (fun _ => u) *
          (∫ q : ℝ × Γ, Tm.score (u + q.1, c₁ + q.2) * Tn.score q ∂Tn.toMeasure) =
        ∑ c₂ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf c₂ *
          ∫ y : ℝ, Tm.score (y, c₁ + c₂) *
            deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond c₂)).pdf (fun _ => z)) y := by
      intro c₁
      by_cases hc₁ : 0 < Vt.disc.pmf c₁
      · -- For a.e. `u`, `q ↦ Tm.score (u + q.1, c₁ + q.2) * Tn.score q` is `Tn.toMeasure`-integrable
        have hterm_eq : ∀ c₂ : Γ, 0 < Tn.disc.pmf c₂ →
            ∫ u : ℝ, (Vt.cond c₁).pdf (fun _ => u) *
              (∫ v : ℝ, (Tn.cond c₂).pdf (fun _ => v) * (Tm.score (u + v, c₁ + c₂) * Tn.score (v, c₂))) =
            ∫ y : ℝ, Tm.score (y, c₁ + c₂) *
              deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond c₂)).pdf (fun _ => z)) y := by
          intro c₂ hc₂
          have hsl := hslice_int c₁ c₂ hc₁ hc₂
          have hL : ∫ u : ℝ, (Vt.cond c₁).pdf (fun _ => u) *
              (∫ v : ℝ, (Tn.cond c₂).pdf (fun _ => v) * (Tm.score (u + v, c₁ + c₂) * Tn.score (v, c₂))) =
              ∫ p : ℝ × ℝ, (Vt.cond c₁).pdf (fun _ => p.1) *
                deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) p.2 *
                Tm.score (p.1 + p.2, c₁ + c₂) ∂(volume.prod volume) := by
            rw [MeasureTheory.integral_prod _ hsl]
            refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
            dsimp only
            have hscore_n : Tn.score (v, c₂) =
                deriv (fun z => (Tn.cond c₂).pdf (fun _ => z)) v / (Tn.cond c₂).pdf (fun _ => v) := by
              unfold HybridLaw.score
              rw [ite_eq_left_iff.mpr (fun h => absurd hc₂ h)]
            rw [hscore_n]
            have hpos2 : 0 < (Tn.cond c₂).pdf (fun _ => v) :=
              awgnOutputDensity_pdf_pos ((V.convPow n).cond c₂) (mul_pos hnR ht) v
            field_simp [hpos2.ne']
          rw [hL]
          -- Shear `(u, y) ↦ (u, y - u)` so `u + v = y`, then swap `u` and `y`!
          have hsl2 : Integrable (fun p : ℝ × ℝ => (Vt.cond c₁).pdf (fun _ => p.1) *
              deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) (p.2 - p.1) *
              Tm.score (p.2, c₁ + c₂)) (volume.prod volume) := by
            have hcomp := (shearSub_measurePreserving.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr hsl
            refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
            change (Vt.cond c₁).pdf (fun _ => p.1) *
                deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) (p.2 - p.1) *
                Tm.score (p.1 + (p.2 - p.1), c₁ + c₂) = _
            rw [add_sub_cancel]
          rw [← hm_integral_comp_mp shearSub_measurePreserving hsl.aestronglyMeasurable]
          have hrew2 : ∫ p : ℝ × ℝ, (Vt.cond c₁).pdf (fun _ => p.1) *
              deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) (p.2 - p.1) *
              Tm.score (p.1 + (p.2 - p.1), c₁ + c₂) ∂(volume.prod volume) =
              ∫ p : ℝ × ℝ, (Vt.cond c₁).pdf (fun _ => p.1) *
              deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) (p.2 - p.1) *
              Tm.score (p.2, c₁ + c₂) ∂(volume.prod volume) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => by simp [add_sub_cancel])
          change ∫ p : ℝ × ℝ, (Vt.cond c₁).pdf (fun _ => p.1) *
              deriv (fun z : ℝ => (Tn.cond c₂).pdf (fun _ => z)) (p.2 - p.1) *
              Tm.score (p.1 + (p.2 - p.1), c₁ + c₂) ∂(volume.prod volume) = _
          rw [hrew2, MeasureTheory.integral_prod_symm _ hsl2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [integral_mul_const, mul_comm]
          congr 1
          exact (deriv_convDensity_awgnOutput (Vt.cond c₁) ((V.convPow n).cond c₂) (mul_pos hnR ht) y).symm
        -- Expand `∫ q, ... ∂Tn.toMeasure` for a.e. `u`!
        have hae_u : ∀ᵐ u : ℝ, Integrable (fun q : ℝ × Γ => Tm.score (u + q.1, c₁ + q.2) * Tn.score q) Tn.toMeasure := by
          have h1 := hint_pq.prod_right_ae
          have hsub : (ENNReal.ofReal (Vt.disc.pmf c₁)) •
              ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).map (fun u => (u, c₁))) ≤
              Vt.toMeasure := Measure.le_sum (fun c => (ENNReal.ofReal (Vt.disc.pmf c)) •
                ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c).pdf (fun _ => u)))).map (fun u => (u, c)))) c₁
          have h2 : ∀ᵐ p : ℝ × Γ ∂((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).map (fun u => (u, c₁))),
              Integrable (fun q : ℝ × Γ => Tm.score (p.1 + q.1, p.2 + q.2) * Tn.score q) Tn.toMeasure := by
            have h3 : ∀ᵐ p : ℝ × Γ ∂((ENNReal.ofReal (Vt.disc.pmf c₁)) •
                ((volume.withDensity (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)))).map (fun u => (u, c₁)))),
                Integrable (fun q : ℝ × Γ => Tm.score (p.1 + q.1, p.2 + q.2) * Tn.score q) Tn.toMeasure := ae_mono hsub h1
            rw [ae_iff] at h3 ⊢
            rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h3
            exact h3.resolve_left (ENNReal.ofReal_pos.mpr hc₁).ne'
          have h4 := ae_of_ae_map (measurable_id.prodMk measurable_const).aemeasurable h2
          -- Since `(Vt.cond c₁).pdf u > 0` everywhere (`awgnOutputDensity_pdf_pos`), `withDensity` has same null sets as `volume`!
          have hpos_ae : ∀ᵐ u : ℝ, ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u)) ≠ 0 :=
            Filter.Eventually.of_forall fun u => (ENNReal.ofReal_pos.mpr (awgnOutputDensity_pdf_pos (V.cond c₁) ht u)).ne'
          have hmeas_vt : Measurable (fun u : ℝ => ENNReal.ofReal ((Vt.cond c₁).pdf (fun _ => u))) := by
            have hcont : Continuous (fun u : ℝ => (Vt.cond c₁).pdf (fun _ => u)) :=
              continuous_iff_continuousAt.mpr fun u => (hasDerivAt_awgnOutputDensity_pdf (V.cond c₁) ht u).continuousAt
            exact hcont.measurable.ennreal_ofReal
          exact (ae_withDensity_iff hmeas_vt).mp h4 |>.mp (hpos_ae.mono fun u hu h => h hu)
        have hstep : ∫ u : ℝ, (Vt.cond c₁).pdf (fun _ => u) *
              (∫ q : ℝ × Γ, Tm.score (u + q.1, c₁ + q.2) * Tn.score q ∂Tn.toMeasure) =
            ∫ u : ℝ, ∑ c₂ : Γ, Tn.disc.pmf c₂ *
              ((Vt.cond c₁).pdf (fun _ => u) *
                ∫ v : ℝ, (Tn.cond c₂).pdf (fun _ => v) * (Tm.score (u + v, c₁ + c₂) * Tn.score (v, c₂))) := by
          refine integral_congr_ae (hae_u.mono fun u hu => ?_)
          dsimp only
          rw [HybridLaw.integral_toMeasure Tn _ hu, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₂ _ => by ring
        rw [hstep, hm_integral_sum Finset.univ _ fun c₂ _ => ?_]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          rw [integral_const_mul, ← mul_assoc]
          by_cases hc₂ : 0 < Tn.disc.pmf c₂
          · rw [hterm_eq c₂ hc₂]
          · have h0 : Tn.disc.pmf c₂ = 0 := le_antisymm (not_lt.mp hc₂) (Tn.disc.nonneg c₂)
            simp [h0]
        · by_cases hc₂ : 0 < Tn.disc.pmf c₂
          · refine ((hslice_int c₁ c₂ hc₁ hc₂).integral_prod_left.congr (Filter.Eventually.of_forall fun u => ?_)).const_mul _
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
            dsimp only
            have hscore_n : Tn.score (v, c₂) =
                deriv (fun z => (Tn.cond c₂).pdf (fun _ => z)) v / (Tn.cond c₂).pdf (fun _ => v) := by
              unfold HybridLaw.score
              rw [ite_eq_left_iff.mpr (fun h => absurd hc₂ h)]
            rw [hscore_n]
            have hpos2 : 0 < (Tn.cond c₂).pdf (fun _ => v) :=
              awgnOutputDensity_pdf_pos ((V.convPow n).cond c₂) (mul_pos hnR ht) v
            field_simp [hpos2.ne']
          · have h0 : Tn.disc.pmf c₂ = 0 := le_antisymm (not_lt.mp hc₂) (Tn.disc.nonneg c₂)
            simp [h0]
      · have h0 : Vt.disc.pmf c₁ = 0 := le_antisymm (not_lt.mp hc₁) (Vt.disc.nonneg c₁)
        simp [h0]
    simp_rw [hinner_eval]
    -- Reindex `(c₁, c₂) ↦ (c₁, c - c₁)` where `c = c₁ + c₂`!
    have hreindex : ∑ c₁ : Γ, ∑ c₂ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf c₂ *
          ∫ y : ℝ, Tm.score (y, c₁ + c₂) *
            deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond c₂)).pdf (fun _ => z)) y =
        ∑ c : Γ, ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
          ∫ y : ℝ, Tm.score (y, c) *
            deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y := by
      trans ∑ c₁ : Γ, ∑ c : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
          ∫ y : ℝ, Tm.score (y, c) *
            deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y
      · refine Finset.sum_congr rfl fun c₁ _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft c₁) _ _ fun c₂ => ?_
        simp [add_sub_cancel_left]
      · exact Finset.sum_comm
    rw [hreindex]
    -- Now for each `c : Γ`, combine the inner sum into `Tm.disc.pmf c * fisherInfo (Tm.cond c)`!
    unfold HybridLaw.mixedFisher
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : 0 < Tm.disc.pmf c
    · -- First check integrability of each summand in `y`, so we can pull `∑ c₁` inside `∫ y`!
      have hint_y : ∀ c₁ : Γ, 0 < Vt.disc.pmf c₁ → 0 < Tn.disc.pmf (c - c₁) →
          Integrable (fun y : ℝ => Tm.score (y, c) *
            deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y) volume := by
        intro c₁ hc₁ hc₂
        have hsl := hslice_int c₁ (c - c₁) hc₁ hc₂
        have hsl2 : Integrable (fun p : ℝ × ℝ => (Vt.cond c₁).pdf (fun _ => p.1) *
            deriv (fun z : ℝ => (Tn.cond (c - c₁)).pdf (fun _ => z)) (p.2 - p.1) *
            Tm.score (p.2, c)) (volume.prod volume) := by
          have hcomp := (shearSub_measurePreserving.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr hsl
          refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
          change (Vt.cond c₁).pdf (fun _ => p.1) *
              deriv (fun z : ℝ => (Tn.cond (c - c₁)).pdf (fun _ => z)) (p.2 - p.1) *
              Tm.score (p.1 + (p.2 - p.1), c₁ + (c - c₁)) = _
          rw [add_sub_cancel, add_sub_cancel]
        refine hsl2.integral_prod_right.congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [integral_mul_const, mul_comm]
        congr 1
        exact (deriv_convDensity_awgnOutput (Vt.cond c₁) ((V.convPow n).cond (c - c₁)) (mul_pos hnR ht) y).symm
      have hpull : ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
            ∫ y : ℝ, Tm.score (y, c) *
              deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y =
          ∫ y : ℝ, Tm.score (y, c) *
            ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
              deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y := by
        have h1 : ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
              ∫ y : ℝ, Tm.score (y, c) *
                deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y =
            ∑ c₁ : Γ, ∫ y : ℝ, (Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁)) *
              (Tm.score (y, c) *
                deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y) := by
          refine Finset.sum_congr rfl fun c₁ _ => (integral_const_mul _ _).symm
        rw [h1, ← hm_integral_sum Finset.univ _ fun c₁ _ => ?_]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₁ _ => by ring
        · by_cases hc₁ : 0 < Vt.disc.pmf c₁
          · by_cases hc₂ : 0 < Tn.disc.pmf (c - c₁)
            · exact (hint_y c₁ hc₁ hc₂).const_mul _
            · have h0 : Tn.disc.pmf (c - c₁) = 0 := le_antisymm (not_lt.mp hc₂) (Tn.disc.nonneg _)
              simp [h0]
          · have h0 : Vt.disc.pmf c₁ = 0 := le_antisymm (not_lt.mp hc₁) (Vt.disc.nonneg _)
            simp [h0]
      rw [hpull]
      -- Now show `∑ c₁, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) * deriv (convDensity ...) y = Tm.disc.pmf c * deriv (Tm.cond c) y`!
      have hpdf_tm : (fun z : ℝ => Tm.disc.pmf c * (Tm.cond c).pdf (fun _ => z)) =
          fun z : ℝ => ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
            (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z) := by
        -- Compare `(Vt.conv Tn).jointPdf z c` and `Tm.jointPdf z c`!
        -- Actually we know `(Vt.convPow m).disc = Tm.disc` and `(Vt.convPow m).cond c = Tm.cond c` (from `hpow_smooth`),
        -- and `Vt.convPow m = (Vt.convPow n).conv Vt` (which has same jointPdf as `Vt.conv Tn` by commutativity)!
        funext z
        have h1 : Tm.disc.pmf c * (Tm.cond c).pdf (fun _ => z) = (Vt.convPow m).jointPdf z c := by
          obtain ⟨hd, hcond⟩ := hpow_smooth m hm
          unfold HybridLaw.jointPdf
          have hc' : 0 < (V.convPow m).disc.pmf c := hc
          rw [hd, hcond c hc']; rfl
        have h2 : (Vt.convPow m).jointPdf z c = ((Vt.convPow n).conv Vt).jointPdf z c := by
          change (Vt.convPow (n + 1)).jointPdf z c = _
          cases n with
          | zero => omega
          | succ n' => rfl
        rw [h1, h2, HybridLaw.jointPdf_conv]
        -- Reindex `c₂ ↦ c - c₁` and commute `convDensity`!
        refine Fintype.sum_equiv (Equiv.subLeft c) _ _ fun c₁ => ?_
        have hsub : c - (c - c₁) = c₁ := sub_sub_cancel c c₁
        obtain ⟨hdn, hcondn⟩ := hpow_smooth n hn
        have hd_eq : (Vt.convPow n).disc.pmf c₁ = Tn.disc.pmf c₁ := by rw [hdn]; rfl
        rw [Equiv.subLeft_apply, hsub, hd_eq]
        by_cases hc₂ : 0 < Tn.disc.pmf c₁
        · have hc₂' : 0 < (V.convPow n).disc.pmf c₁ := hc₂
          have hcond_eq : (Vt.convPow n).cond c₁ = Tn.cond c₁ := hcondn c₁ hc₂'
          rw [hcond_eq]
          have hmc : Tn.disc.pmf c₁ * Vt.disc.pmf (c - c₁) = Vt.disc.pmf (c - c₁) * Tn.disc.pmf c₁ := mul_comm _ _
          rw [hmc]
          refine congrArg (Vt.disc.pmf (c - c₁) * Tn.disc.pmf c₁ * ·) ?_
          -- `convDensity A B = convDensity B A`
          rw [convDensity_pdf_eq, convDensity_pdf_eq]
          rw [← MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => (Tn.cond c₁).pdf (fun _ => u) * (Vt.cond (c - c₁)).pdf (fun _ => z - u)) volume z]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [sub_sub_cancel, mul_comm])
        · have h0 : Tn.disc.pmf c₁ = 0 := le_antisymm (not_lt.mp hc₂) (Tn.disc.nonneg _)
          rw [h0]; ring
      have hderiv_tm : ∀ y : ℝ,
          ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
            deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y =
          Tm.disc.pmf c * deriv (fun z : ℝ => (Tm.cond c).pdf (fun _ => z)) y := by
        intro y
        have hsum_hd : HasDerivAt
            (fun z : ℝ => ∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
              (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z))
            (∑ c₁ : Γ, Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) *
              deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y) y := by
          refine HasDerivAt.fun_sum fun c₁ _ => ?_
          have hconv_awgn : convDensity (Vt.cond c₁) (Tn.cond (c - c₁)) =
              awgnOutputDensity (convDensity (V.cond c₁) ((V.convPow n).cond (c - c₁)))
                (t + (n : ℝ) * t) (add_pos ht (mul_pos hnR ht)) :=
            convDensity_awgn (V.cond c₁) ((V.convPow n).cond (c - c₁)) ht (mul_pos hnR ht)
          have hhd : HasDerivAt (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z))
              (deriv (fun z : ℝ => (convDensity (Vt.cond c₁) (Tn.cond (c - c₁))).pdf (fun _ => z)) y) y := by
            rw [hconv_awgn]
            have hd := hasDerivAt_awgnOutputDensity_pdf (convDensity (V.cond c₁) ((V.convPow n).cond (c - c₁)))
              (add_pos ht (mul_pos hnR ht)) y
            rw [hd.deriv]; exact hd
          exact hhd.const_mul _
        have htm_hd : HasDerivAt (fun z : ℝ => Tm.disc.pmf c * (Tm.cond c).pdf (fun _ => z))
            (Tm.disc.pmf c * deriv (fun z : ℝ => (Tm.cond c).pdf (fun _ => z)) y) y := by
          have hd := hasDerivAt_awgnOutputDensity_pdf ((V.convPow m).cond c) (mul_pos hmR ht) y
          have hdef : (fun z : ℝ => (Tm.cond c).pdf (fun _ => z)) =
              fun z : ℝ => (awgnOutputDensity ((V.convPow m).cond c) ((m : ℝ) * t) (mul_pos hmR ht)).pdf (fun _ => z) := rfl
          have hd' : HasDerivAt (fun z : ℝ => (Tm.cond c).pdf (fun _ => z))
              (deriv (fun z : ℝ => (Tm.cond c).pdf (fun _ => z)) y) y := by
            rw [hdef, hd.deriv]; exact hd
          exact hd'.const_mul _
        rw [← hpdf_tm] at hsum_hd
        exact hsum_hd.unique htm_hd
      simp_rw [hderiv_tm]
      have hrew_fi : (fun y : ℝ => Tm.score (y, c) * (Tm.disc.pmf c * deriv (fun z : ℝ => (Tm.cond c).pdf (fun _ => z)) y)) =
          fun y : ℝ => Tm.disc.pmf c * ((deriv (fun z : ℝ => (Tm.cond c).pdf (fun _ => z)) y) ^ 2 / (Tm.cond c).pdf (fun _ => y)) := by
        funext y
        unfold HybridLaw.score
        rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        ring
      rw [hrew_fi, integral_const_mul]
      rfl
    · -- `Tm.disc.pmf c = 0`, so every `Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) = 0`!
      have h0 : Tm.disc.pmf c = 0 := le_antisymm (not_lt.mp hc) (Tm.disc.nonneg c)
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun c₁ _ => ?_
      have hprod0 : Vt.disc.pmf c₁ * Tn.disc.pmf (c - c₁) = 0 := by
        have hsum0 : ∑ a : Γ, Tn.disc.pmf a * Vt.disc.pmf (c - a) = 0 := by
          have hd : Tm.disc = probDistConv Tn.disc Vt.disc := by
            change (V.convPow (n + 1)).disc = probDistConv (V.convPow n).disc V.disc
            cases n with
            | zero => omega
            | succ n' => rfl
          rw [← h0, hd]; rfl
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (Tn.disc.nonneg a) (Vt.disc.nonneg (c - a)))).mp hsum0 (c - c₁) (Finset.mem_univ _)
        rw [sub_sub_cancel, mul_comm] at hterm0
        exact hterm0
      rw [hprod0, zero_mul]
  -- Apply Cauchy–Schwarz + `abbn_variance_drop`!
  -- `Tm.mixedFisher = ∫ ρW * (1/m ∑ ψ_j)`
  -- `Tm.mixedFisher^2 ≤ (∫ ρW^2) * (∫ (1/m ∑ ψ_j)^2) ≤ Tm.mixedFisher * ((m - 1) / m * Tn.mixedFisher)`!
  have hsum_L2 : MemLp (fun x => ∑ j : Fin m, ψ j x) 2 μm := hm_memLp_sum Finset.univ ψ fun j _ => hψ_L2 j
  have hinner_eq : ∫ x, ρW x * (∑ j : Fin m, ψ j x) ∂μm = (m : ℝ) * Tm.mixedFisher := by
    have hrew : (fun x => ρW x * (∑ j : Fin m, ψ j x)) = fun x => ∑ j : Fin m, ρW x * ψ j x := by
      funext x; rw [Finset.mul_sum]
    rw [hrew, hm_integral_sum Finset.univ (fun j x => ρW x * ψ j x) fun j _ => hρW_L2.integrable_mul (hψ_L2 j)]
    simp_rw [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcs : ((m : ℝ) * Tm.mixedFisher) ^ 2 ≤
      Tm.mixedFisher * (∫ x, (∑ j : Fin m, ψ j x) ^ 2 ∂μm) := by
    rw [← hinner_eq, ← hρW_sq]
    -- Elementary Cauchy–Schwarz via `0 ≤ ∫ (a * ρW - b * ∑ ψ)^2`!
    by_cases hA0 : ∫ x, (ρW x) ^ 2 ∂μm = 0
    · have hae : ρW =ᵐ[μm] 0 := by
        have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hρW_L2.integrable_sq).mp hA0
        filter_upwards [h] with x hx; exact sq_eq_zero_iff.mp hx
      have h0 : ∫ x, ρW x * ∑ j : Fin m, ψ j x ∂μm = 0 := by
        have hae0 : (fun x => ρW x * ∑ j : Fin m, ψ j x) =ᵐ[μm] (fun _ => (0 : ℝ)) :=
          hae.mono fun x hx => by change ρW x * ∑ j : Fin m, ψ j x = 0; rw [hx]; simp
        rw [integral_congr_ae hae0, integral_zero]
      rw [h0, hA0]; norm_num
    · let A := ∫ x, (ρW x) ^ 2 ∂μm
      let B := ∫ x, ρW x * ∑ j : Fin m, ψ j x ∂μm
      let C := ∫ x, (∑ j : Fin m, ψ j x) ^ 2 ∂μm
      have hApos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hA0)
      have hnn : 0 ≤ ∫ x, (B / A * ρW x - ∑ j : Fin m, ψ j x) ^ 2 ∂μm :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x => (B / A * ρW x - ∑ j : Fin m, ψ j x) ^ 2) =
          fun x => (B / A) ^ 2 * (ρW x) ^ 2 - 2 * (B / A) * (ρW x * ∑ j : Fin m, ψ j x) + (∑ j : Fin m, ψ j x) ^ 2 := by
        funext x; ring
      have hi1 : Integrable (fun x => (B / A) ^ 2 * (ρW x) ^ 2) μm := hρW_L2.integrable_sq.const_mul _
      have hi2 : Integrable (fun x => 2 * (B / A) * (ρW x * ∑ j : Fin m, ψ j x)) μm :=
        (hρW_L2.integrable_mul hsum_L2).const_mul _
      have hi12 : Integrable (fun x => (B / A) ^ 2 * (ρW x) ^ 2 - 2 * (B / A) * (ρW x * ∑ j : Fin m, ψ j x)) μm :=
        hi1.sub hi2
      rw [hexp, integral_add hi12 hsum_L2.integrable_sq,
          integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hnn
      change 0 ≤ (B / A) ^ 2 * A - 2 * (B / A) * B + C at hnn
      have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      have h2 : B ^ 2 / A ≤ C := by linarith
      change B ^ 2 ≤ A * C
      rwa [div_le_iff₀ hApos, mul_comm] at h2
  have habbn := abbn_variance_drop Vt.toMeasure m hm ψ hψ_L2 hψ_mean hψ_indep
  have hψ_sq' : ∀ j : Fin m, ∫ x, (ψ j x) ^ 2 ∂(Measure.pi fun _ : Fin m => Vt.toMeasure) = Tn.mixedFisher := hψ_sq
  simp_rw [hψ_sq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at habbn
  have hTm_nn : 0 ≤ Tm.mixedFisher :=
    Finset.sum_nonneg fun c _ => mul_nonneg (Tm.disc.nonneg c) (fisherInfo_nonneg _)
  have hTn_nn : 0 ≤ Tn.mixedFisher :=
    Finset.sum_nonneg fun c _ => mul_nonneg (Tn.disc.nonneg c) (fisherInfo_nonneg _)
  by_cases hTm0 : Tm.mixedFisher = 0
  · rw [hTm0, mul_zero]; positivity
  · have hTm_pos : 0 < Tm.mixedFisher := lt_of_le_of_ne hTm_nn (Ne.symm hTm0)
    have h1 : ((m : ℝ) * Tm.mixedFisher) ^ 2 ≤ Tm.mixedFisher * (((m : ℝ) - 1) * ((m : ℝ) * Tn.mixedFisher)) :=
      le_trans hcs (mul_le_mul_of_nonneg_left habbn hTm_nn)
    have h2 : (m : ℝ) * Tm.mixedFisher ≤ ((m : ℝ) - 1) * Tn.mixedFisher := by
      have hprod_pos : 0 < (m : ℝ) * Tm.mixedFisher := mul_pos hmR hTm_pos
      have h1' : ((m : ℝ) * Tm.mixedFisher) * ((m : ℝ) * Tm.mixedFisher) ≤
          ((m : ℝ) * Tm.mixedFisher) * (((m : ℝ) - 1) * Tn.mixedFisher) := by
        calc ((m : ℝ) * Tm.mixedFisher) * ((m : ℝ) * Tm.mixedFisher)
            = ((m : ℝ) * Tm.mixedFisher) ^ 2 := (sq _).symm
          _ ≤ Tm.mixedFisher * (((m : ℝ) - 1) * ((m : ℝ) * Tn.mixedFisher)) := h1
          _ = ((m : ℝ) * Tm.mixedFisher) * (((m : ℝ) - 1) * Tn.mixedFisher) := by ring
      exact le_of_mul_le_mul_left h1' hprod_pos
    have hm_sub : (m : ℝ) - 1 = (n : ℝ) := by dsimp only [m]; push_cast; ring
    rwa [hm_sub] at h2

/-- **Proposition 1 (Hybrid Entropy Monotonicity on `ℝ × Γ`, eq. (9))**:
    Let `Γ` be a finite abelian group and `V : HybridLaw Γ` be a regular hybrid law on `ℝ × Γ`
    (every active conditional density has finite second moment and finite differential entropy,
    e.g., bounded and compactly supported). Then for every `n ≥ 1`:
    `h(T_{n+1}^hyb) - h(T_n^hyb) ≥ b_n + H(Σ_{n+1}) - H(Σ_n) ≥ b_n`. -/
theorem hybrid_entropy_monotonicity (V : HybridLaw Γ)
    (hReg : ∀ k : ℕ, 1 ≤ k → (V.convPow k).IsRegular)
    {n : ℕ} (hn : 1 ≤ n) :
    bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy) ≤
      (V.convPow (n + 1)).mixedEntropy - (V.convPow n).mixedEntropy ∧
    bSeq n ≤ (V.convPow (n + 1)).mixedEntropy - (V.convPow n).mixedEntropy := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  -- Define `Φ_k(t) := H(Σ_k) + ∑_c π_k(c) * awgnDiffEntropy ((V.convPow k).cond c) (k * t)` for `k ≥ 1`
  let Φ : ℕ → ℝ → ℝ := fun k t =>
    (V.convPow k).discEntropy + ∑ c : Γ, (V.convPow k).disc.pmf c * awgnDiffEntropy ((V.convPow k).cond c) ((k : ℝ) * t)
  let g : ℝ → ℝ := fun t => Φ (n + 1) t - Φ n t
  -- 1. `g'(t) ≤ 0` on `(0, ∞)` by `de_bruijn_identity` + `hybrid_fisher_mono`!
  have hderiv_Φ : ∀ (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t),
      HasDerivAt (Φ k) (((k : ℝ) / 2) * ((V.convPow k).smooth ((k : ℝ) * t) (by positivity)).mixedFisher) t := by
    intro k hk t ht
    have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hsum : HasDerivAt (fun s : ℝ => ∑ c : Γ, (V.convPow k).disc.pmf c * awgnDiffEntropy ((V.convPow k).cond c) ((k : ℝ) * s))
        (∑ c : Γ, (V.convPow k).disc.pmf c * (((1 / 2 : ℝ) * fisherInfo (awgnOutputDensity ((V.convPow k).cond c) ((k : ℝ) * t) (mul_pos hkR ht))) * (k : ℝ))) t := by
      refine HasDerivAt.fun_sum fun c _ => ?_
      by_cases hc : 0 < (V.convPow k).disc.pmf c
      · have hdb := de_bruijn_identity ((V.convPow k).cond c) ((hReg k hk c hc).1) (mul_pos hkR ht)
        have hlin : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (k : ℝ)
        exact (hdb.comp t hlin).const_mul ((V.convPow k).disc.pmf c)
      · have h0 : (V.convPow k).disc.pmf c = 0 := le_antisymm (not_lt.mp hc) ((V.convPow k).disc.nonneg c)
        simp only [h0, zero_mul]
        exact hasDerivAt_const t (0 : ℝ)
    have htotal := (hasDerivAt_const t (V.convPow k).discEntropy).add hsum
    convert htotal using 1
    unfold HybridLaw.mixedFisher HybridLaw.smooth; dsimp only
    rw [Finset.mul_sum, zero_add]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hderiv_g : ∀ (t : ℝ) (ht : 0 < t),
      HasDerivAt g
        ((((n + 1 : ℕ) : ℝ) / 2) * ((V.convPow (n + 1)).smooth (((n + 1 : ℕ) : ℝ) * t) (mul_pos hmR ht)).mixedFisher -
          ((n : ℝ) / 2) * ((V.convPow n).smooth ((n : ℝ) * t) (mul_pos hnR ht)).mixedFisher) t := by
    intro t ht
    exact (hderiv_Φ (n + 1) (by omega) ht).sub (hderiv_Φ n hn ht)
  have hg_anti : AntitoneOn g (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hderiv_g t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv_g t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht0 : 0 < t := by simpa [interior_Ioi] using ht
    rw [(hderiv_g t ht0).deriv]
    have hfm := hybrid_fisher_mono V hn ht0
    linarith
  -- 2. `g(t) → h(T_{n+1}) - h(T_n)` as `t → 0⁺` via `diffEntropy_awgnOutput_tendsto_zero`!
  have hΦ_zero : ∀ (k : ℕ) (hk : 1 ≤ k),
      Tendsto (Φ k) (𝓝[>] 0) (𝓝 (V.convPow k).mixedEntropy) := by
    intro k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    unfold Φ HybridLaw.mixedEntropy
    refine tendsto_const_nhds.add (hm_tendsto_sum Finset.univ _ _ fun c _ => ?_)
    by_cases hc : 0 < (V.convPow k).disc.pmf c
    · have ht0 := diffEntropy_awgnOutput_tendsto_zero ((V.convPow k).cond c) (hReg k hk c hc).2 (hReg k hk c hc).1
      have hscale : Tendsto (fun t : ℝ => (k : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h : Tendsto (fun t : ℝ => (k : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
            have h0 : Tendsto (fun t : ℝ => (k : ℝ) * t) (𝓝 0) (𝓝 ((k : ℝ) * 0)) :=
              (tendsto_id.const_mul (k : ℝ))
            rw [mul_zero] at h0
            exact h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          exact h
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact mul_pos hkR ht
      exact (ht0.comp hscale).const_mul ((V.convPow k).disc.pmf c)
    · have h0 : (V.convPow k).disc.pmf c = 0 := le_antisymm (not_lt.mp hc) ((V.convPow k).disc.nonneg c)
      simp [h0]
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 ((V.convPow (n + 1)).mixedEntropy - (V.convPow n).mixedEntropy)) :=
    (hΦ_zero (n + 1) (by omega)).sub (hΦ_zero n hn)
  -- 3. `g(t) → bSeq n + H(Σ_{n+1}) - H(Σ_n)` as `t → ∞` via `tendsto_awgnDiffEntropy_sub_gaussian`!
  have hΦ_inf : ∀ (k : ℕ) (hk : 1 ≤ k),
      Tendsto (fun t : ℝ => Φ k t - (V.convPow k).discEntropy - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k : ℝ) * t)))
        atTop (𝓝 0) := by
    intro k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hrew : (fun t : ℝ => Φ k t - (V.convPow k).discEntropy - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k : ℝ) * t))) =
        fun t : ℝ => ∑ c : Γ, (V.convPow k).disc.pmf c *
          (awgnDiffEntropy ((V.convPow k).cond c) ((k : ℝ) * t) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k : ℝ) * t))) := by
      funext t
      dsimp only [Φ]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (V.convPow k).disc.sum_one, one_mul]
      ring
    rw [hrew]
    have hzero : (0 : ℝ) = ∑ _c : Γ, (0 : ℝ) := by simp
    rw [hzero]
    refine hm_tendsto_sum Finset.univ _ _ fun c _ => ?_
    by_cases hc : 0 < (V.convPow k).disc.pmf c
    · have hinf := tendsto_awgnDiffEntropy_sub_gaussian ((V.convPow k).cond c) (hReg k hk c hc).1
      have hscale : Tendsto (fun t : ℝ => (k : ℝ) * t) atTop atTop :=
        Tendsto.const_mul_atTop hkR tendsto_id
      simpa using (hinf.comp hscale).const_mul ((V.convPow k).disc.pmf c)
    · have h0 : (V.convPow k).disc.pmf c = 0 := le_antisymm (not_lt.mp hc) ((V.convPow k).disc.nonneg c)
      simp [h0]
  have hg_inf : Tendsto g atTop (𝓝 (bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy))) := by
    have hdiff := (hΦ_inf (n + 1) (by omega)).sub (hΦ_inf n hn)
    simp only [sub_self] at hdiff
    have hev : ∀ᶠ t : ℝ in atTop,
        g t - (bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy)) =
        (Φ (n + 1) t - (V.convPow (n + 1)).discEntropy - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (((n + 1 : ℕ) : ℝ) * t))) -
        (Φ n t - (V.convPow n).discEntropy - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((n : ℝ) * t))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlog : Real.log (2 * Real.pi * Real.exp 1 * (((n + 1 : ℕ) : ℝ) * t)) -
          Real.log (2 * Real.pi * Real.exp 1 * ((n : ℝ) * t)) = Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp [ht.ne', hnR.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
      unfold bSeq g
      push_cast at hlog ⊢
      linarith
    have h0 := hdiff.congr' (hev.mono fun t ht => ht.symm)
    have h1 := h0.add_const (bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy))
    simpa using h1
  -- 4. Combine `hg_anti`, `hg_zero`, `hg_inf`!
  have hmain : bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy) ≤
      (V.convPow (n + 1)).mixedEntropy - (V.convPow n).mixedEntropy := by
    -- For every `t > 0`: `lim_{s→∞} g(s) ≤ g(t) ≤ lim_{s→0⁺} g(s)`!
    have hle1 : bSeq n + ((V.convPow (n + 1)).discEntropy - (V.convPow n).discEntropy) ≤ g 1 := by
      refine le_of_tendsto hg_inf ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      exact hg_anti (by norm_num : (0 : ℝ) < 1) (lt_of_lt_of_le zero_lt_one hs) hs
    have hle2 : g 1 ≤ (V.convPow (n + 1)).mixedEntropy - (V.convPow n).mixedEntropy := by
      refine ge_of_tendsto hg_zero ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact hg_anti hs.1 (by norm_num : (0 : ℝ) < 1) hs.2.le
    exact le_trans hle1 hle2
  refine ⟨hmain, ?_⟩
  -- 5. Finally `H(Σ_{n+1}) ≥ H(Σ_n)` via `entropy_conv_ge_left` on `GroupPMF Γ`!
  have hdisc_mono : (V.convPow n).discEntropy ≤ (V.convPow (n + 1)).discEntropy := by
    let toG : ProbDist Γ → GroupPMF Γ := fun P =>
      { pmf := P.pmf, nonneg := P.nonneg, summable := (hasSum_fintype _).summable, tsum_one := by rw [tsum_fintype]; exact P.sum_one }
    have hEnt : ∀ P : ProbDist Γ, (toG P).entropy = ∑ c : Γ, entTerm (P.pmf c) := fun P => by
      unfold GroupPMF.entropy; rw [tsum_fintype]
    have hConv : toG (probDistConv (V.convPow n).disc V.disc) = (toG (V.convPow n).disc).conv (toG V.disc) := by
      ext c; rw [conv_pmf_eq, tsum_fintype]; rfl
    have hdisc_succ : (V.convPow (n + 1)).disc = probDistConv (V.convPow n).disc V.disc := by
      cases n with
      | zero => omega
      | succ n' => rfl
    unfold HybridLaw.discEntropy
    rw [hdisc_succ, ← hEnt, ← hEnt, hConv]
    exact entropy_conv_ge_left _ _ (hasSum_fintype _).summable (hasSum_fintype _).summable
  linarith

end HybridFisherAndMono

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
