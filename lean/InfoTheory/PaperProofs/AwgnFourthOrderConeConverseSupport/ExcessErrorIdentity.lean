import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 2: Excess-Error Identity (Section V-A)

This module proves **Lemma 2** of `paper/awgn-fourth-order-cone-converse/main.tex`:

For an equal-power code with unit codeword directions `u : Fin M → Fin n → ℝ` (`M ≥ 1`, `n ≥ 4`),
define on `[0, M]`:
- `c_code n M t = v_n⁻¹(t / M)` (with `c(0) = 1`, `c(M) = -1`),
- `A_code u t = coveredArea u (c_code n M t)`,
- `g_code P n M t = psi_n P n (c_code n M t)`,
- `D_code u t = min t 1 - A_code u t`,
- `negG_stieltjes P n M`: the continuous nondecreasing Stieltjes function `-g` on `[0, M]`,
  whose Lebesgue–Stieltjes measure `-dg` is nonnegative and atomless.

We prove:
1. `g_code_continuousOn` and `g_code_antitoneOn`.
2. `A_code_increments`, `D_code_lipschitz`, `D_code_continuousOn`, `D_code_bounds`,
   `D_code_zero`, `D_code_M`.
3. `lemma2_excess_error_identity` (eq. (10)):
   `ε_ML - F_n(ln M) = (1 / M) ∫_{[0, M]} D(t) (-dg(t)) ≥ 0`.
4. `lemma2_g_div_M_eq_deriv` (eq. (11)):
   for `0 < t < M`, `g(t) / M = deriv (F_n P n) (ln M - ln t) / t`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-- Cap threshold `c(t) = v_n⁻¹(t / M)` for `t ∈ [0, M]`. -/
def c_code (n M : ℕ) (t : ℝ) : ℝ :=
  v_n_inv n (t / (M : ℝ))

/-- Covered area `A(t) = σ_n(⋃_m {θ : ⟨u_m, θ⟩ ≥ c(t)})`. -/
def A_code {n M : ℕ} (u : Fin M → Fin n → ℝ) (t : ℝ) : ℝ :=
  coveredArea u (c_code n M t)

/-- Ray density `g(t) = ψ_n(c(t))` on `[0, M]`. -/
def g_code (P : ℝ) (n M : ℕ) (t : ℝ) : ℝ :=
  psi_n P n (c_code n M t)

/-- Coverage defect `D(t) = min(t, 1) - A(t)` on `[0, M]`. -/
def D_code {n M : ℕ} (u : Fin M → Fin n → ℝ) (t : ℝ) : ℝ :=
  min t 1 - A_code u t

/-! ### 1. Regularity and Monotonicity of `g`, `A`, and `D` -/

lemma g_code_continuousOn (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) :
    ContinuousOn (g_code P n M) (Icc (0 : ℝ) (M : ℝ)) := by
  unfold g_code c_code
  refine (psi_n_continuous hP (by omega)).comp_continuousOn ?_
  have hdiv : MapsTo (fun t : ℝ => t / (M : ℝ)) (Icc 0 (M : ℝ)) (Icc 0 1) := by
    intro t ht
    have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact ⟨div_nonneg ht.1 (le_of_lt hM'), (div_le_one hM').mpr ht.2⟩
  exact (v_n_inv_continuousOn sph hn).comp (continuousOn_id.div_const _) hdiv

lemma g_code_antitoneOn (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) :
    AntitoneOn (g_code P n M) (Icc (0 : ℝ) (M : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  unfold g_code c_code
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : t₁ / (M : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₁.1 (le_of_lt hM'), (div_le_one hM').mpr ht₁.2⟩
  have h2 : t₂ / (M : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₂.1 (le_of_lt hM'), (div_le_one hM').mpr ht₂.2⟩
  have hc : v_n_inv n (t₂ / (M : ℝ)) ≤ v_n_inv n (t₁ / (M : ℝ)) :=
    (v_n_inv_strictAntiOn sph hn).antitoneOn h1 h2 (div_le_div_of_nonneg_right hle (le_of_lt hM'))
  exact (psi_n_strictMono hP (by omega)).monotone hc

/-- The continuous nondecreasing Stieltjes function extending `-g` outside `[0, M]` by constants. -/
def negG_stieltjes (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) : StieltjesFunction ℝ where
  toFun t := -g_code P n M (max 0 (min (M : ℝ) t))
  mono' := by
    intro t₁ t₂ hle
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have h1 : max (0 : ℝ) (min (M : ℝ) t₁) ∈ Icc 0 (M : ℝ) :=
      ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩
    have h2 : max (0 : ℝ) (min (M : ℝ) t₂) ∈ Icc 0 (M : ℝ) :=
      ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩
    have hcl : max (0 : ℝ) (min (M : ℝ) t₁) ≤ max (0 : ℝ) (min (M : ℝ) t₂) :=
      max_le_max_left 0 (min_le_min_left (M : ℝ) hle)
    exact neg_le_neg (g_code_antitoneOn sph hP hn hM h1 h2 hcl)
  right_continuous' := by
    intro t
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have hclamp_cont : Continuous (fun s : ℝ => max (0 : ℝ) (min (M : ℝ) s)) := by fun_prop
    have hmaps : MapsTo (fun s : ℝ => max (0 : ℝ) (min (M : ℝ) s)) Set.univ (Icc 0 (M : ℝ)) :=
      fun s _ => ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩
    have hcont : Continuous (fun s : ℝ => -g_code P n M (max (0 : ℝ) (min (M : ℝ) s))) := by
      rw [← continuousOn_univ]
      exact ((g_code_continuousOn sph hP hn hM).comp hclamp_cont.continuousOn hmaps).neg
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

lemma negG_measure_Ioc (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) (M : ℝ)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (M : ℝ)) (hle : t₁ ≤ t₂) :
    (negG_stieltjes sph hP hn hM).measure.real (Ioc t₁ t₂) =
      g_code P n M t₁ - g_code P n M t₂ := by
  rw [measureReal_def, StieltjesFunction.measure_Ioc]
  have h1 : max (0 : ℝ) (min (M : ℝ) t₁) = t₁ := by
    rw [min_eq_right ht₁.2, max_eq_right ht₁.1]
  have h2 : max (0 : ℝ) (min (M : ℝ) t₂) = t₂ := by
    rw [min_eq_right ht₂.2, max_eq_right ht₂.1]
  change (ENNReal.ofReal (-g_code P n M (max 0 (min (M : ℝ) t₂)) -
      (-g_code P n M (max 0 (min (M : ℝ) t₁))))).toReal = _
  rw [h1, h2]
  have hnn : 0 ≤ g_code P n M t₁ - g_code P n M t₂ :=
    sub_nonneg.mpr (g_code_antitoneOn sph hP hn hM ht₁ ht₂ hle)
  have heq : -g_code P n M t₂ - -g_code P n M t₁ = g_code P n M t₁ - g_code P n M t₂ := by ring
  rw [heq, ENNReal.toReal_ofReal hnn]

lemma negG_measure_singleton (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) (t : ℝ) :
    (negG_stieltjes sph hP hn hM).measure {t} = 0 := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hclamp_cont : Continuous (fun s : ℝ => max (0 : ℝ) (min (M : ℝ) s)) := by fun_prop
  have hmaps : MapsTo (fun s : ℝ => max (0 : ℝ) (min (M : ℝ) s)) Set.univ (Icc 0 (M : ℝ)) :=
    fun s _ => ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩
  have hcont : Continuous (negG_stieltjes sph hP hn hM) := by
    rw [← continuousOn_univ]
    exact ((g_code_continuousOn sph hP hn hM).comp hclamp_cont.continuousOn hmaps).neg
  have hlim : Function.leftLim (negG_stieltjes sph hP hn hM) t =
      negG_stieltjes sph hP hn hM t :=
    hcont.continuousAt.continuousWithinAt.leftLim_eq
  rw [StieltjesFunction.measure_singleton, hlim, sub_self, ENNReal.ofReal_zero]

lemma negG_measure_Icc (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) (M : ℝ)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (M : ℝ)) (hle : t₁ ≤ t₂) :
    (negG_stieltjes sph hP hn hM).measure.real (Icc t₁ t₂) =
      g_code P n M t₁ - g_code P n M t₂ := by
  have hsplit : Icc t₁ t₂ = {t₁} ∪ Ioc t₁ t₂ := by
    ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hle⟩
      · exact ⟨le_of_lt h1, h2⟩
  have hdisj : Disjoint ({t₁} : Set ℝ) (Ioc t₁ t₂) := by
    rw [Set.disjoint_singleton_left]; exact fun h => lt_irrefl t₁ h.1
  have hfin1 : (negG_stieltjes sph hP hn hM).measure {t₁} ≠ ⊤ := by
    rw [negG_measure_singleton]; exact ENNReal.zero_ne_top
  have hfin2 : (negG_stieltjes sph hP hn hM).measure (Ioc t₁ t₂) ≠ ⊤ := by
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  rw [hsplit, measureReal_union hdisj measurableSet_Ioc hfin1 hfin2,
    measureReal_def, negG_measure_singleton, ENNReal.toReal_zero, zero_add]
  exact negG_measure_Ioc sph hP hn hM ht₁ ht₂ hle

/-- Increments of `A_code`: on `[t₁, t₂] ⊆ [0, M]`, `0 ≤ A(t₂) - A(t₁) ≤ t₂ - t₁`. -/
lemma A_code_increments (sph : SphericalDisintegrationInput) {n M : ℕ}
    (hn : 4 ≤ n) (hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) (M : ℝ)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (M : ℝ))
    (hle : t₁ ≤ t₂) :
    0 ≤ A_code u t₂ - A_code u t₁ ∧ A_code u t₂ - A_code u t₁ ≤ t₂ - t₁ := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hc_le : c_code n M t₂ ≤ c_code n M t₁ :=
    (v_n_inv_strictAntiOn sph hn).antitoneOn
      ⟨div_nonneg ht₁.1 (le_of_lt hM'), (div_le_one hM').mpr ht₁.2⟩
      ⟨div_nonneg ht₂.1 (le_of_lt hM'), (div_le_one hM').mpr ht₂.2⟩
      (div_le_div_of_nonneg_right hle (le_of_lt hM'))
  set S₁ : Set (Fin n → ℝ) := {θ | ∃ i : Fin M, c_code n M t₁ ≤ innerProd (u i) θ}
  set S₂ : Set (Fin n → ℝ) := {θ | ∃ i : Fin M, c_code n M t₂ ≤ innerProd (u i) θ}
  have hsub : S₁ ⊆ S₂ := fun θ ⟨i, hi⟩ => ⟨i, hc_le.trans hi⟩
  have hS₁_meas : MeasurableSet S₁ := by
    have heq : S₁ = ⋃ i : Fin M, {θ | c_code n M t₁ ≤ innerProd (u i) θ} := by ext θ; simp [S₁]
    rw [heq]; refine MeasurableSet.iUnion fun i => ?_
    exact (isClosed_le continuous_const (by unfold innerProd; fun_prop)).measurableSet
  have hS₂_meas : MeasurableSet S₂ := by
    have heq : S₂ = ⋃ i : Fin M, {θ | c_code n M t₂ ≤ innerProd (u i) θ} := by ext θ; simp [S₂]
    rw [heq]; refine MeasurableSet.iUnion fun i => ?_
    exact (isClosed_le continuous_const (by unfold innerProd; fun_prop)).measurableSet
  constructor
  · exact sub_nonneg.mpr (measureReal_mono hsub (measure_ne_top _ _))
  · -- S₂ \ S₁ ⊆ ⋃_i ({c(t₂) ≤ ⟨u_i, θ⟩} \ {c(t₁) ≤ ⟨u_i, θ⟩})
    have hdiff_sub : S₂ \ S₁ ⊆ ⋃ i : Fin M,
        ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \ {θ | c_code n M t₁ ≤ innerProd (u i) θ}) := by
      intro θ ⟨⟨i, hi2⟩, hnot1⟩
      refine mem_iUnion.mpr ⟨i, hi2, fun hi1 => hnot1 ⟨i, hi1⟩⟩
    have h_diff_eq : (unifSphere n).real S₂ - (unifSphere n).real S₁ =
        (unifSphere n).real (S₂ \ S₁) :=
      (measureReal_sdiff (μ := unifSphere n) hsub hS₁_meas (measure_ne_top _ _)).symm
    have h_cap_diff : ∀ i : Fin M,
        (unifSphere n).real ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \
          {θ | c_code n M t₁ ≤ innerProd (u i) θ}) = (t₂ - t₁) / (M : ℝ) := by
      intro i
      have hsub_i : {θ | c_code n M t₁ ≤ innerProd (u i) θ} ⊆
          {θ | c_code n M t₂ ≤ innerProd (u i) θ} := fun θ h => hc_le.trans h
      have hm_i : MeasurableSet {θ : Fin n → ℝ | c_code n M t₁ ≤ innerProd (u i) θ} :=
        (isClosed_le continuous_const (by unfold innerProd; fun_prop)).measurableSet
      rw [measureReal_sdiff (μ := unifSphere n) hsub_i hm_i (measure_ne_top _ _),
        sph.cap_measure hn (u i) (hu i), sph.cap_measure hn (u i) (hu i)]
      have hv_eq : ∀ t ∈ Icc (0 : ℝ) (M : ℝ), v_n n (c_code n M t) = t / (M : ℝ) := by
        intro t ht
        unfold c_code
        by_cases h0 : t = 0
        · subst h0; simp [v_n_inv, v_n_eq_zero_of_one_le le_rfl]
        · by_cases hM_eq : t = (M : ℝ)
          · subst hM_eq; rw [div_self hM'.ne']
            simp [v_n_inv, show ¬ (1 : ℝ) ≤ 0 by norm_num, v_n_neg_one sph hn]
          · exact (v_n_v_n_inv sph hn ⟨div_pos (lt_of_le_of_ne ht.1 (Ne.symm h0)) hM',
              (div_lt_one hM').mpr (lt_of_le_of_ne ht.2 hM_eq)⟩).2
      rw [hv_eq t₂ ht₂, hv_eq t₁ ht₁, sub_div]
    have h_union : (unifSphere n) (S₂ \ S₁) ≤
        ∑ i : Fin M, (unifSphere n) ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \
          {θ | c_code n M t₁ ≤ innerProd (u i) θ}) :=
      (measure_mono hdiff_sub).trans (measure_iUnion_fintype_le _ _)
    have h_union_real : (unifSphere n).real (S₂ \ S₁) ≤
        ∑ i : Fin M, (unifSphere n).real ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \
          {θ | c_code n M t₁ ≤ innerProd (u i) θ}) := by
      rw [measureReal_def]
      have hfin : ∑ i : Fin M, (unifSphere n) ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \
          {θ | c_code n M t₁ ≤ innerProd (u i) θ}) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _).ne
      calc
        ((unifSphere n) (S₂ \ S₁)).toReal
          ≤ (∑ i : Fin M, (unifSphere n) ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \
              {θ | c_code n M t₁ ≤ innerProd (u i) θ})).toReal := ENNReal.toReal_mono hfin h_union
        _ = _ := by rw [ENNReal.toReal_sum (fun i _ => (measure_lt_top _ _).ne)]; rfl
    change (unifSphere n).real S₂ - (unifSphere n).real S₁ ≤ t₂ - t₁
    rw [h_diff_eq]
    calc
      (unifSphere n).real (S₂ \ S₁)
        ≤ ∑ i : Fin M, (unifSphere n).real ({θ | c_code n M t₂ ≤ innerProd (u i) θ} \
            {θ | c_code n M t₁ ≤ innerProd (u i) θ}) := h_union_real
      _ = ∑ _i : Fin M, (t₂ - t₁) / (M : ℝ) := Finset.sum_congr rfl fun i _ => h_cap_diff i
      _ = (M : ℝ) * ((t₂ - t₁) / (M : ℝ)) := by simp
      _ = t₂ - t₁ := mul_div_cancel₀ _ hM'.ne'

/-- `D_code` is `1`-Lipschitz on `[0, M]`: `|D(t₂) - D(t₁)| ≤ |t₂ - t₁|`. -/
lemma D_code_lipschitz (sph : SphericalDisintegrationInput) {n M : ℕ}
    (hn : 4 ≤ n) (hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) (M : ℝ)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (M : ℝ)) :
    |D_code u t₂ - D_code u t₁| ≤ |t₂ - t₁| := by
  have haux : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) (M : ℝ) → b ∈ Icc (0 : ℝ) (M : ℝ) → a ≤ b →
      |D_code u b - D_code u a| ≤ b - a := by
    intro a b ha hb hab
    have ⟨hA0, hA1⟩ := A_code_increments sph hn hM hu ha hb hab
    have hm0 : 0 ≤ min b 1 - min a 1 := sub_nonneg.mpr (min_le_min_right 1 hab)
    have hm1 : min b 1 - min a 1 ≤ b - a := by
      rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1 <;>
        simp only [min_eq_left, min_eq_right, ha1, hb1] <;> linarith
    unfold D_code
    rw [abs_le]
    constructor <;> linarith
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact haux t₁ t₂ ht₁ ht₂ hle
  · rw [abs_sub_comm (D_code u t₂), abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact haux t₂ t₁ ht₂ ht₁ hle

lemma D_code_continuousOn (sph : SphericalDisintegrationInput) {n M : ℕ}
    (hn : 4 ≤ n) (hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i)) :
    ContinuousOn (D_code u) (Icc (0 : ℝ) (M : ℝ)) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  exact ⟨ε, hε, fun s hs hdist => by
    rw [Real.dist_eq] at hdist ⊢
    exact (D_code_lipschitz sph hn hM hu ht hs).trans_lt hdist⟩

lemma D_code_zero (sph : SphericalDisintegrationInput) {n M : ℕ}
    (hn : 4 ≤ n) (_hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i)) :
    D_code u 0 = 0 := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  unfold D_code A_code coveredArea c_code
  simp only [zero_div, v_n_inv, le_refl, ↓reduceIte, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  have h_eq : {θ : Fin n → ℝ | ∃ i : Fin M, (1 : ℝ) ≤ innerProd (u i) θ} =
      ⋃ i : Fin M, {θ | (1 : ℝ) ≤ innerProd (u i) θ} := by ext θ; simp
  rw [h_eq]
  have hle : (unifSphere n) (⋃ i : Fin M, {θ | (1 : ℝ) ≤ innerProd (u i) θ}) ≤
      ∑ i : Fin M, (unifSphere n) {θ | (1 : ℝ) ≤ innerProd (u i) θ} :=
    measure_iUnion_fintype_le _ _
  have hzero : ∀ i : Fin M, (unifSphere n) {θ | (1 : ℝ) ≤ innerProd (u i) θ} = 0 := by
    intro i
    have h1 := sph.cap_measure hn (u i) (hu i) 1
    rw [v_n_eq_zero_of_one_le le_rfl, measureReal_def] at h1
    exact (ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (measure_ne_top _ _)
  have hsum0 : (unifSphere n) (⋃ i : Fin M, {θ | (1 : ℝ) ≤ innerProd (u i) θ}) = 0 :=
    le_antisymm (hle.trans_eq (by simp [hzero])) bot_le
  rw [measureReal_def, hsum0, ENNReal.toReal_zero, sub_zero]

lemma D_code_M (sph : SphericalDisintegrationInput) {n M : ℕ}
    (hn : 4 ≤ n) (hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i)) :
    D_code u (M : ℝ) = 0 := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold D_code A_code coveredArea c_code
  rw [div_self hM'.ne', min_eq_right hM1]
  have hc1 : v_n_inv n 1 = -1 := by unfold v_n_inv; norm_num
  rw [hc1]
  -- Since M ≥ 1, the union contains the cap for u 0 at -1, which has measure v_n(-1) = 1
  have hsub : {θ : Fin n → ℝ | (-1 : ℝ) ≤ innerProd (u ⟨0, hM⟩) θ} ⊆
      {θ : Fin n → ℝ | ∃ i : Fin M, (-1 : ℝ) ≤ innerProd (u i) θ} :=
    fun θ h => ⟨⟨0, hM⟩, h⟩
  have hge1 : 1 ≤ (unifSphere n).real {θ : Fin n → ℝ | ∃ i : Fin M, (-1 : ℝ) ≤ innerProd (u i) θ} := by
    calc
      (1 : ℝ) = v_n n (-1) := (v_n_neg_one sph hn).symm
      _ = (unifSphere n).real {θ | (-1 : ℝ) ≤ innerProd (u ⟨0, hM⟩) θ} :=
            (sph.cap_measure hn (u ⟨0, hM⟩) (hu ⟨0, hM⟩) (-1)).symm
      _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
  have hle1 : (unifSphere n).real {θ : Fin n → ℝ | ∃ i : Fin M, (-1 : ℝ) ≤ innerProd (u i) θ} ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  linarith

lemma D_code_bounds (sph : SphericalDisintegrationInput) {n M : ℕ}
    (hn : 4 ≤ n) (hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (M : ℝ)) :
    0 ≤ D_code u t ∧ D_code u t ≤ min t 1 := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  have hA_nn : 0 ≤ A_code u t := measureReal_nonneg
  have hA_le1 : A_code u t ≤ 1 := by
    unfold A_code coveredArea
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hA_le_t : A_code u t ≤ t := by
    have h0 : A_code u 0 = 0 := by
      have := D_code_zero sph hn hM hu
      unfold D_code at this
      simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
      linarith
    have hinc := (A_code_increments sph hn hM hu (left_mem_Icc.mpr (by positivity)) ht ht.1).2
    linarith
  unfold D_code
  exact ⟨by linarith [le_min hA_le_t hA_le1], by linarith⟩

/-! ### 2. Equation (11): `g(t) / M = F_n'(ln M - ln t) / t` -/

/-- **Lemma 2 (eq. (11))**: for `0 < t < M`,
`g(t) / M = deriv (F_n P n) (ln M - ln t) / t`. -/
theorem lemma2_g_div_M_eq_deriv (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) {t : ℝ} (ht0 : 0 < t) (htM : t < (M : ℝ)) :
    g_code P n M t / (M : ℝ) = deriv (F_n P n) (Real.log (M : ℝ) - Real.log t) / t := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hx : 0 < Real.log (M : ℝ) - Real.log t := sub_pos.mpr (Real.log_lt_log ht0 htM)
  rw [(hasDerivAt_F_n sph (P := P) hn hx).deriv]
  have hexp : Real.exp (-(Real.log (M : ℝ) - Real.log t)) = t / (M : ℝ) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log ht0, Real.exp_log hM']
  have hr_eq : r_n n (Real.log (M : ℝ) - Real.log t) = c_code n M t := by
    unfold r_n c_code; rw [hexp]
  have hs_mem : c_code n M t ∈ Ioo (-1 : ℝ) 1 := by
    rw [← hr_eq]; exact r_n_mem_Ioo sph hn hx
  have hfn_pos : 0 < f_n n (c_code n M t) := f_n_pos (n := n) (by omega) (abs_lt.mpr hs_mem)
  have hvn_eq : v_n n (c_code n M t) = t / (M : ℝ) := by
    rw [← hr_eq, v_n_r_n sph hn hx, hexp]
  rw [hr_eq, sph.polar_disintegration hP hn _ hs_mem, hvn_eq]
  unfold g_code
  field_simp [hfn_pos.ne', hM'.ne', ht0.ne']

/-! ### 3. Equation (10): Excess-Error Identity via Layer-Cake + Fubini -/

/-- For `P > 0`, `n ≥ 4`, `1 - F_n(ln M) = (1 / M) ∫ t in Ioc 0 1, g(t) dt` (for `M ≥ 1`). -/
lemma one_sub_F_n_log_M (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) :
    1 - F_n P n (Real.log (M : ℝ)) =
      (1 / (M : ℝ)) * ∫ t in Ioc (0 : ℝ) 1, g_code P n M t := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Handle M = 1 separately: F_n(0) = 0, and ∫_0^1 g(t) dt = ∫_{-1}^1 psi_n(s) f_n(s) ds = ∫_{-1}^1 f_S(s) ds = 1
  -- Actually for ALL M ≥ 1, both sides equal ∫_{c(1)}^1 f_S(s) ds!
  -- Change of variable t = M * v_n(s) from s ∈ (c(1), 1) to t ∈ (0, 1):
  -- d/ds (F_S(s)) = f_S(s) = psi_n(s) * f_n(s), and d/dt (-F_S(c(t))) = -f_S(c(t)) * (-1 / (M * f_n(c(t)))) = g(t) / M!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Let H(t) = -F_S P n (c_code n M t) for t ∈ (0, 1]!
  -- By the chain rule: H'(t) = -f_S(c(t)) * (-1 / (M * f_n(c(t)))) = psi_n(c(t)) / M = g(t) / M!!
  -- And as t ↓ 0, c(t) ↑ 1, so F_S(c(t)) → 1, hence H(0⁺) = -1!
  -- And at t = 1: H(1) = -F_S(c(1)) = -F_n(ln M) (for M ≥ 2, and = 0 = -F_n(0) for M = 1)!
  -- By FTC on (0, 1]: ∫_0^1 (g(t) / M) dt = H(1) - H(0⁺) = 1 - F_n(ln M)!!
  -- OH!! 10 LINES, ZERO CHANGE-OF-VARIABLES!!
  let H : ℝ → ℝ := fun t => -F_S P n (c_code n M t)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H (g_code P n M t / (M : ℝ)) t := by
    intro t ht
    have htm : t / (M : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact ⟨div_pos ht.1 hM', (div_lt_one hM').mpr (lt_of_lt_of_le ht.2 hM1)⟩
    have hc_mem : c_code n M t ∈ Ioo (-1 : ℝ) 1 := (v_n_v_n_inv sph hn htm).1
    have hc_deriv : HasDerivAt (c_code n M) (-(f_n n (c_code n M t) * (M : ℝ))⁻¹) t := by
      have hdiv : HasDerivAt (fun s : ℝ => s / (M : ℝ)) (M : ℝ)⁻¹ t := by
        simpa using (hasDerivAt_id' t).div_const (M : ℝ)
      have hcomp := (hasDerivAt_v_n_inv sph hn htm).comp t hdiv
      convert hcomp using 1
      · ext s; rfl
      · unfold c_code; rw [mul_inv]; ring
    have hFS := (hasDerivAt_F_S (P := P) (n := n) (by omega) hc_mem).comp t hc_deriv
    have hH := hFS.neg
    have hfn_pos : 0 < f_n n (c_code n M t) := f_n_pos (n := n) (by omega) (abs_lt.mpr hc_mem)
    have hval : -(f_S P n (c_code n M t) * -(f_n n (c_code n M t) * (M : ℝ))⁻¹) =
        g_code P n M t / (M : ℝ) := by
      rw [sph.polar_disintegration hP hn _ hc_mem]
      unfold g_code
      field_simp [hfn_pos.ne', hM'.ne']
    rw [hval] at hH
    exact hH
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 (-1)) := by
    have hc_lim : Tendsto (c_code n M) (𝓝[>] 0) (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hdiv : Tendsto (fun t : ℝ => t / (M : ℝ)) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h := (continuous_id.div_const (M : ℝ)).tendsto (0 : ℝ)
            simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (M : ℝ) from hM')] with t ht
            exact ⟨div_nonneg (le_of_lt ht.1) (le_of_lt hM'), (div_le_one hM').mpr (le_of_lt ht.2)⟩
        have h1 := ((v_n_inv_continuousOn sph hn 0 (left_mem_Icc.mpr (by norm_num))).tendsto).comp hdiv
        have hv0 : v_n_inv n 0 = 1 := by unfold v_n_inv; simp
        rw [hv0] at h1; exact h1
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (M : ℝ) from hM')] with t ht
        exact (v_n_v_n_inv sph hn ⟨div_pos ht.1 hM', (div_lt_one hM').mpr ht.2⟩).1.2
    have hFS_lim : Tendsto (fun t => F_S P n (c_code n M t)) (𝓝[>] 0) (𝓝 1) := by
      have h1 := (F_W_tendsto_one_atTop (P := P) (n := n) (by omega)).comp
        (varsigma_inv_tendsto_atTop.comp hc_lim)
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (M : ℝ) from hM')] with t ht
      have hcm : c_code n M t ∈ Ioo (-1 : ℝ) 1 :=
        (v_n_v_n_inv sph hn ⟨div_pos ht.1 hM', (div_lt_one hM').mpr ht.2⟩).1
      simp only [Function.comp_apply, F_S, not_le.mpr hcm.1, not_le.mpr hcm.2, ↓reduceIte]
    exact hFS_lim.neg
  have hH_one : Tendsto H (𝓝[<] 1) (𝓝 (-F_n P n (Real.log (M : ℝ)))) := by
    by_cases hM1 : M = 1
    · subst hM1
      simp only [Nat.cast_one, Real.log_one, F_n, le_refl, ↓reduceIte, neg_zero]
      have hc_lim : Tendsto (c_code n 1) (𝓝[<] 1) (𝓝[>] (-1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hdiv : Tendsto (fun t : ℝ => t / (1 : ℝ)) (𝓝[<] 1) (𝓝[Icc 0 1] 1) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have h := (continuous_id.div_const (1 : ℝ)).tendsto (1 : ℝ)
              simpa using h.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
            · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h1 := ((v_n_inv_continuousOn sph hn 1 (right_mem_Icc.mpr (by norm_num))).tendsto).comp hdiv
          have hv1 : v_n_inv n 1 = -1 := by unfold v_n_inv; norm_num
          rw [hv1] at h1; exact h1
        · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
          exact (v_n_v_n_inv sph hn ⟨by linarith [ht.1], by linarith [ht.2]⟩).1.1
      have hFS_lim : Tendsto (fun t => F_S P n (c_code n 1 t)) (𝓝[<] 1) (𝓝 0) := by
        have h1 := (F_W_tendsto_zero_atBot (P := P) (n := n) (by omega)).comp
          (varsigma_inv_tendsto_atBot.comp hc_lim)
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
        have hcm : c_code n 1 t ∈ Ioo (-1 : ℝ) 1 :=
          (v_n_v_n_inv sph hn (show t / (1 : ℝ) ∈ Ioo (0 : ℝ) 1 by
            rw [div_one]; exact ht)).1
        simp only [Function.comp_apply, F_S, not_le.mpr hcm.1, not_le.mpr hcm.2, ↓reduceIte]
      simpa using hFS_lim.neg
    · have hM2 : (1 : ℝ) < (M : ℝ) := by
        have : 2 ≤ M := by omega
        exact_mod_cast this
      have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM2
      have h1m : 1 / (M : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hM', (div_lt_one hM').mpr hM2⟩
      have hc1_mem : c_code n M 1 ∈ Ioo (-1 : ℝ) 1 := (v_n_v_n_inv sph hn h1m).1
      have hH_cont : ContinuousAt H 1 := by
        have hc_cont : ContinuousAt (c_code n M) 1 := by
          have h1 : ContinuousAt (v_n_inv n) ((fun s : ℝ => s / (M : ℝ)) 1) :=
            (v_n_inv_continuousOn sph hn).continuousAt (Icc_mem_nhds h1m.1 h1m.2)
          have h2 : ContinuousAt (fun s : ℝ => s / (M : ℝ)) 1 :=
            continuousAt_id.div_const (M : ℝ)
          exact ContinuousAt.comp (g := v_n_inv n) (f := fun s : ℝ => s / (M : ℝ)) h1 h2
        have hFS_cont : ContinuousAt (F_S P n) (c_code n M 1) :=
          (hasDerivAt_F_S (P := P) (n := n) (by omega) hc1_mem).continuousAt
        exact (hFS_cont.comp hc_cont).neg
      have hFn_eq : F_n P n (Real.log (M : ℝ)) = F_S P n (c_code n M 1) := by
        unfold F_n r_n c_code
        simp only [not_le.mpr hlog_pos, ↓reduceIte, Real.exp_neg, Real.exp_log hM', one_div]
      rw [hFn_eq]
      exact hH_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  -- FTC on (0, 1) using continuity of g_code on [0, 1] ⊆ [0, M]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hg_int : IntegrableOn (fun t : ℝ => g_code P n M t / (M : ℝ)) (Ioc 0 1) volume :=
    (((g_code_continuousOn sph hP hn hM).mono (Icc_subset_Icc_right hM1)).div_const _).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  -- For any 0 < ε < δ < 1, ∫ t in Ioc ε δ, g(t)/M = H(δ) - H(ε)
  have h_ftc : ∫ t in Ioc (0 : ℝ) 1, g_code P n M t / (M : ℝ) =
      (-F_n P n (Real.log (M : ℝ))) - (-1) := by
    have h_sub : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
        ∫ t in Ioc ε (1 - ε), g_code P n M t / (M : ℝ) = H (1 - ε) - H ε := by
      intro ε hε
      have hle : ε ≤ 1 - ε := by linarith [hε.2]
      rw [← intervalIntegral.integral_of_le hle]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
      · rw [uIcc_of_le hle] at ht
        exact hderiv t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        exact hg_int.mono_set (Ioc_subset_Ioc (le_of_lt hε.1) (by linarith [hε.1]))
    have h_rhs : Tendsto (fun ε : ℝ => H (1 - ε) - H ε) (𝓝[>] 0)
        (𝓝 ((-F_n P n (Real.log (M : ℝ))) - (-1))) := by
      have h1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h : Continuous (fun ε : ℝ => 1 - ε) := by fun_prop
          simpa using (h.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact sub_lt_self 1 hε.out
      exact (hH_one.comp h1).sub hH_zero
    have h_lhs : Tendsto (fun ε : ℝ => ∫ t in Ioc ε (1 - ε), g_code P n M t / (M : ℝ)) (𝓝[>] 0)
        (𝓝 (∫ t in Ioc (0 : ℝ) 1, g_code P n M t / (M : ℝ))) := by
      have h_ioo : ∫ t in Ioc (0 : ℝ) 1, g_code P n M t / (M : ℝ) =
          ∫ t in Ioo (0 : ℝ) 1, g_code P n M t / (M : ℝ) :=
        (MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc).symm
      rw [h_ioo]
      have h_ind : Tendsto (fun ε : ℝ => ∫ t in Ioo (0 : ℝ) 1,
          (Ioc ε (1 - ε)).indicator (fun s => g_code P n M s / (M : ℝ)) t)
          (𝓝[>] 0) (𝓝 (∫ t in Ioo (0 : ℝ) 1, g_code P n M t / (M : ℝ))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun t => ‖g_code P n M t / (M : ℝ)‖) ?_ ?_ (hg_int.mono_set Ioo_subset_Ioc_self).norm ?_
        · filter_upwards with ε
          exact (hg_int.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable.indicator measurableSet_Ioc
        · filter_upwards with ε
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          exact norm_indicator_le_norm_self _ t
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (lt_min ht.1 (sub_pos.mpr ht.2))] with ε hε
          have h1 : ε < t := lt_of_lt_of_le hε.2 (min_le_left _ _)
          have h2 : t ≤ 1 - ε := by
            have : ε < 1 - t := lt_of_lt_of_le hε.2 (min_le_right _ _)
            linarith
          rw [Set.indicator_of_mem (⟨h1, h2⟩ : t ∈ Ioc ε (1 - ε))]
      refine h_ind.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (show Ioc ε (1 - ε) ⊆ Ioo 0 1 from
          fun t ht => ⟨lt_trans hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩)]
    have h_eq : (fun ε : ℝ => ∫ t in Ioc ε (1 - ε), g_code P n M t / (M : ℝ)) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => H (1 - ε) - H ε) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact h_sub ε hε
    exact tendsto_nhds_unique (h_lhs.congr' h_eq) h_rhs
  rw [integral_div, div_eq_inv_mul] at h_ftc
  rw [one_div]
  linarith

/-- **Lemma 2 (eq. (10))**: Excess-error identity
`ε_ML - F_n(ln M) = (1 / M) ∫_{[0, M]} D(t) (-dg(t)) ≥ 0`. -/
theorem lemma2_excess_error_identity (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hM : 0 < M) {u : Fin M → Fin n → ℝ} (hu : ∀ i, OnUnitSphere (u i)) :
    epsML P n M hM u - F_n P n (Real.log (M : ℝ)) =
      (1 / (M : ℝ)) * ∫ t in Icc (0 : ℝ) (M : ℝ), D_code u t ∂(negG_stieltjes sph hP hn hM).measure ∧
    0 ≤ epsML P n M hM u - F_n P n (Real.log (M : ℝ)) := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set μg := (negG_stieltjes sph hP hn hM).measure
  set μg_Icc := μg.restrict (Icc (0 : ℝ) (M : ℝ))
  have hμg_fin : IsFiniteMeasure μg_Icc := by
    constructor
    rw [Measure.restrict_apply_univ]
    have hsplit : Icc (0 : ℝ) (M : ℝ) = {0} ∪ Ioc 0 (M : ℝ) := by
      ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, le_of_lt hM'⟩
        · exact ⟨le_of_lt h1, h2⟩
    rw [hsplit]
    calc
      μg ({0} ∪ Ioc 0 (M : ℝ)) ≤ μg {0} + μg (Ioc 0 (M : ℝ)) := measure_union_le _ _
      _ = 0 + ENNReal.ofReal _ := by rw [negG_measure_singleton, StieltjesFunction.measure_Ioc]
      _ < ⊤ := by simp
  -- Layer-cake identity for any x ∈ [0, M]: g(x) - g(M) = ∫ t in Icc 0 M, (if x < t then 1 else 0) dμg
  have h_layer : ∀ x ∈ Icc (0 : ℝ) (M : ℝ),
      g_code P n M x - g_code P n M (M : ℝ) =
        ∫ t in Icc (0 : ℝ) (M : ℝ), (if x < t then (1 : ℝ) else 0) ∂μg := by
    intro x hx
    rw [← negG_measure_Ioc sph hP hn hM hx (right_mem_Icc.mpr (le_of_lt hM')) hx.2]
    have h_eq_on : EqOn (fun t : ℝ => if x < t then (1 : ℝ) else 0)
        ((Ioc x (M : ℝ)).indicator (fun _ => (1 : ℝ))) (Icc 0 (M : ℝ)) := by
      intro t ht
      by_cases hxt : x < t
      · simp only [hxt, ↓reduceIte]
        rw [Set.indicator_of_mem (⟨hxt, ht.2⟩ : t ∈ Ioc x (M : ℝ))]
      · simp only [hxt, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun (h : t ∈ Ioc x (M : ℝ)) => hxt h.1)]
    rw [setIntegral_congr_fun measurableSet_Icc h_eq_on, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hx.1)),
      setIntegral_const, smul_eq_mul, mul_one]
  -- Step 1: ∫_0^1 (g(t) - g(M)) dt = ∫ s in Icc 0 M, min s 1 dμg
  have h_cone_int : ∫ t in Ioc (0 : ℝ) 1, g_code P n M t - g_code P n M (M : ℝ) =
      ∫ s in Icc (0 : ℝ) (M : ℝ), min s 1 ∂μg := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : ∀ t ∈ Ioc (0 : ℝ) 1,
        g_code P n M t - g_code P n M (M : ℝ) =
          ∫ s in Icc (0 : ℝ) (M : ℝ), (if t < s then (1 : ℝ) else 0) ∂μg :=
      fun t ht => h_layer t ⟨le_of_lt ht.1, ht.2.trans hM1⟩
    rw [setIntegral_congr_fun measurableSet_Ioc h1]
    have hint_prod : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then (1 : ℝ) else 0)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod μg_Icc) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          measurable_const measurable_const).aestronglyMeasurable
      · filter_upwards with p
        split_ifs <;> norm_num
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have h_eq_on : EqOn (fun t : ℝ => if t < s then (1 : ℝ) else 0)
        ((Ioo (0 : ℝ) (min s 1)).indicator (fun _ => (1 : ℝ))) (Ioo 0 1) := by
      intro t ht
      by_cases hts : t < s
      · simp only [hts, ↓reduceIte]
        rw [Set.indicator_of_mem (⟨ht.1, lt_min hts ht.2⟩ : t ∈ Ioo 0 (min s 1))]
      · simp only [hts, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun (h : t ∈ Ioo 0 (min s 1)) => hts (lt_of_lt_of_le h.2 (min_le_left _ _)))]
    rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo h_eq_on, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Ioo_subset_Ioo_right (min_le_right s 1)),
      setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (le_min hs.1 zero_le_one), sub_zero]
  -- Step 2: ∫ θ, psi_n(max_i ⟨u_i, θ⟩) dσ_n - g(M) = ∫ s in Icc 0 M, A_code u s dμg
  have h_ml_int : (∫ θ,
      (letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
       psi_n P n (Finset.sup' Finset.univ Finset.univ_nonempty (fun i => innerProd (u i) θ)))
      ∂(unifSphere n)) - g_code P n M (M : ℝ) =
      ∫ s in Icc (0 : ℝ) (M : ℝ), A_code u s ∂μg := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let Smax : (Fin n → ℝ) → ℝ := fun θ =>
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i => innerProd (u i) θ)
    let Tstar : (Fin n → ℝ) → ℝ := fun θ => (M : ℝ) * v_n n (Smax θ)
    -- For θ ∈ S^{n-1}, Smax θ ∈ [-1, 1] by Cauchy-Schwarz
    have hSmax_unit : ∀ θ, OnUnitSphere θ → Smax θ ∈ Icc (-1 : ℝ) 1 := by
      intro θ hθ
      have hcs : ∀ i : Fin M, |innerProd (u i) θ| ≤ 1 := by
        intro i
        have h1 : (innerProd (u i) θ) ^ 2 ≤ sqNorm (u i) * sqNorm θ := by
          unfold innerProd sqNorm
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u i) θ
        rw [hu i, hθ, mul_one] at h1
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      constructor
      · have h0 := abs_le.mp (hcs ⟨0, hM⟩)
        exact h0.1.trans (Finset.le_sup' (f := fun i => innerProd (u i) θ) (Finset.mem_univ ⟨0, hM⟩))
      · exact Finset.sup'_le _ _ fun i _ => (abs_le.mp (hcs i)).2
    have h_ae_layer : ∀ᵐ θ ∂(unifSphere n),
        psi_n P n (Smax θ) - g_code P n M (M : ℝ) =
          ∫ s in Icc (0 : ℝ) (M : ℝ), (if Tstar θ < s then (1 : ℝ) else 0) ∂μg := by
      filter_upwards [sph.unifSphere_ae_unit n (by omega)] with θ hθ
      have hs_mem := hSmax_unit θ hθ
      have hT_mem : Tstar θ ∈ Icc (0 : ℝ) (M : ℝ) := by
        dsimp only [Tstar]
        have hv0 : 0 ≤ v_n n (Smax θ) := by
          rw [← v_n_eq_zero_of_one_le (n := n) le_rfl]; exact v_n_antitone hn hs_mem.2
        have hv1 : v_n n (Smax θ) ≤ 1 := by
          rw [← v_n_neg_one sph hn]; exact v_n_antitone hn hs_mem.1
        exact ⟨mul_nonneg (le_of_lt hM') hv0, by nlinarith⟩
      have hpsi_eq : psi_n P n (Smax θ) = g_code P n M (Tstar θ) := by
        unfold g_code c_code
        dsimp only [Tstar]
        rw [mul_div_cancel_left₀ _ hM'.ne']
        congr 1
        by_cases hneg1 : Smax θ = -1
        · rw [hneg1, v_n_neg_one sph hn]; unfold v_n_inv; norm_num
        · by_cases hpos1 : Smax θ = 1
          · rw [hpos1, v_n_eq_zero_of_one_le le_rfl]; unfold v_n_inv; simp
          · exact (v_n_inv_v_n sph hn ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm hneg1),
              lt_of_le_of_ne hs_mem.2 hpos1⟩).symm
      rw [hpsi_eq]
      exact h_layer (Tstar θ) hT_mem
    have h_int_sub : (∫ θ, psi_n P n (Smax θ) ∂(unifSphere n)) - g_code P n M (M : ℝ) =
        ∫ θ, (psi_n P n (Smax θ) - g_code P n M (M : ℝ)) ∂(unifSphere n) := by
      have hSmax_cont : Continuous Smax := by
        dsimp only [Smax]
        -- Finset.sup' of continuous functions is continuous
        have h_cont_f : ∀ i : Fin M, Continuous (fun θ : Fin n → ℝ => innerProd (u i) θ) :=
          fun i => by unfold innerProd; fun_prop
        have h_ind : ∀ (s : Finset (Fin M)) (hs : s.Nonempty),
            Continuous (fun θ : Fin n → ℝ => s.sup' hs (fun i => innerProd (u i) θ)) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s' ha ih =>
              intro _
              by_cases hs' : s'.Nonempty
              · have heq : (fun θ : Fin n → ℝ => (insert a s').sup' (Finset.insert_nonempty a s')
                    (fun i => innerProd (u i) θ)) =
                    fun θ => max (innerProd (u a) θ) (s'.sup' hs' (fun i => innerProd (u i) θ)) := by
                  ext θ; exact Finset.sup'_insert hs' _
                rw [heq]; exact (h_cont_f a).sup (ih hs')
              · rw [Finset.not_nonempty_iff_eq_empty] at hs'
                subst hs'; simpa using h_cont_f a
        exact h_ind Finset.univ Finset.univ_nonempty
      have hpsi_int : Integrable (fun θ => psi_n P n (Smax θ)) (unifSphere n) := by
        refine Integrable.mono' (integrable_const (psi_n P n 1))
          ((psi_n_continuous hP (by omega)).comp hSmax_cont).aestronglyMeasurable ?_
        filter_upwards [sph.unifSphere_ae_unit n (by omega)] with θ hθ
        rw [Real.norm_of_nonneg (psi_n_pos (by omega) _)]
        exact (psi_n_strictMono hP (by omega)).monotone (hSmax_unit θ hθ).2
      rw [integral_sub hpsi_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [h_int_sub, integral_congr_ae h_ae_layer]
    have hTstar_meas : Measurable Tstar := by
      dsimp only [Tstar]
      have hSmax_cont : Continuous Smax := by
        dsimp only [Smax]
        have h_cont_f : ∀ i : Fin M, Continuous (fun θ : Fin n → ℝ => innerProd (u i) θ) :=
          fun i => by unfold innerProd; fun_prop
        have h_ind : ∀ (s : Finset (Fin M)) (hs : s.Nonempty),
            Continuous (fun θ : Fin n → ℝ => s.sup' hs (fun i => innerProd (u i) θ)) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s' ha ih =>
              intro _
              by_cases hs' : s'.Nonempty
              · have heq : (fun θ : Fin n → ℝ => (insert a s').sup' (Finset.insert_nonempty a s')
                    (fun i => innerProd (u i) θ)) =
                    fun θ => max (innerProd (u a) θ) (s'.sup' hs' (fun i => innerProd (u i) θ)) := by
                  ext θ; exact Finset.sup'_insert hs' _
                rw [heq]; exact (h_cont_f a).sup (ih hs')
              · rw [Finset.not_nonempty_iff_eq_empty] at hs'
                subst hs'; simpa using h_cont_f a
        exact h_ind Finset.univ Finset.univ_nonempty
      exact (continuous_const.mul ((v_n_continuous hn).comp hSmax_cont)).measurable
    have hint_prod : Integrable (fun p : (Fin n → ℝ) × ℝ => if Tstar p.1 < p.2 then (1 : ℝ) else 0)
        ((unifSphere n).prod μg_Icc) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Measurable.ite (measurableSet_lt (hTstar_meas.comp measurable_fst) measurable_snd)
          measurable_const measurable_const).aestronglyMeasurable
      · filter_upwards with p; split_ifs <;> norm_num
    rw [MeasureTheory.integral_integral_swap hint_prod]
    -- Show inner integral equals A_code u s for μg-a.e. s ∈ Icc 0 M (specifically every s ∈ Ioo 0 M)
    have h_ae_Ioo : ∀ᵐ s ∂μg_Icc, s ∈ Ioo (0 : ℝ) (M : ℝ) := by
      have hdiff : Icc (0 : ℝ) (M : ℝ) \ Ioo 0 (M : ℝ) ⊆ {0} ∪ {(M : ℝ)} := by
        intro s ⟨hs1, hs2⟩
        by_cases h0 : s = 0
        · exact Or.inl h0
        · have hs0 : 0 < s := lt_of_le_of_ne hs1.1 (Ne.symm h0)
          have hM_eq : s = (M : ℝ) := le_antisymm hs1.2 (not_lt.mp fun hlt => hs2 ⟨hs0, hlt⟩)
          exact Or.inr hM_eq
      have hnull : μg_Icc (Ioo (0 : ℝ) (M : ℝ))ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo.compl]
        have hsub : (Ioo (0 : ℝ) (M : ℝ))ᶜ ∩ Icc 0 (M : ℝ) ⊆ {0} ∪ {(M : ℝ)} := by
          intro s ⟨h1, h2⟩; exact hdiff ⟨h2, h1⟩
        refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
        rw [negG_measure_singleton, negG_measure_singleton, add_zero]
      exact mem_ae_iff.mpr hnull
    refine integral_congr_ae ?_
    filter_upwards [h_ae_Ioo] with s hs
    have h_ind_eq : (fun θ : Fin n → ℝ => if Tstar θ < s then (1 : ℝ) else 0) =
        ({θ : Fin n → ℝ | Tstar θ < s}).indicator (fun _ => (1 : ℝ)) := by
      ext θ; by_cases h : Tstar θ < s <;> simp [Set.indicator, h]
    have hset_meas : MeasurableSet {θ : Fin n → ℝ | Tstar θ < s} :=
      measurableSet_lt hTstar_meas measurable_const
    rw [h_ind_eq, integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one]
    -- Compare {θ | Tstar θ < s} with {θ | c_code n M s ≤ Smax θ}
    have hsm : s / (M : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs.1 hM', (div_lt_one hM').mpr hs.2⟩
    have hc_eq : v_n n (c_code n M s) = s / (M : ℝ) := (v_n_v_n_inv sph hn hsm).2
    have h_lt_iff : ∀ θ, OnUnitSphere θ → (Tstar θ < s ↔ c_code n M s < Smax θ) := by
      intro θ hθ
      have hSm := hSmax_unit θ hθ
      have hc_mem := Ioo_subset_Icc_self (v_n_v_n_inv sph hn hsm).1
      dsimp only [Tstar]
      constructor
      · intro hlt
        have hv_lt : v_n n (Smax θ) < v_n n (c_code n M s) := by
          rw [hc_eq, lt_div_iff₀ hM']; linarith
        by_contra hle; push Not at hle
        exact not_lt_of_ge (v_n_antitone hn hle) hv_lt
      · intro hlt
        have hv_lt : v_n n (Smax θ) < v_n n (c_code n M s) :=
          v_n_strictAntiOn hn hc_mem hSm hlt
        rw [hc_eq, lt_div_iff₀ hM'] at hv_lt
        linarith
    have h_ae_set : ({θ : Fin n → ℝ | Tstar θ < s} : Set (Fin n → ℝ)) =ᵐ[unifSphere n]
        {θ : Fin n → ℝ | ∃ i : Fin M, c_code n M s ≤ innerProd (u i) θ} := by
      -- Symmetric difference is contained in {¬ OnUnitSphere} ∪ ⋃_i {⟨u_i, θ⟩ = c_code n M s}
      have h_eq_null : ∀ i : Fin M, ∀ᵐ θ ∂(unifSphere n), innerProd (u i) θ ≠ c_code n M s := by
        intro i
        have h0 := sph.hyperplane_null hn (u i) (hu i) (c_code n M s)
        rw [measureReal_def] at h0
        have hm0 : (unifSphere n) {θ | innerProd (u i) θ = c_code n M s} = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
        exact mem_ae_iff.mpr (by simpa [Set.compl_def] using hm0)
      have h_all_ne : ∀ᵐ θ ∂(unifSphere n), ∀ i : Fin M, innerProd (u i) θ ≠ c_code n M s :=
        ae_all_iff.mpr h_eq_null
      filter_upwards [sph.unifSphere_ae_unit n (by omega), h_all_ne] with θ hθ hne
      simp only [h_lt_iff θ hθ]
      dsimp only [Smax]
      rw [Finset.lt_sup'_iff]
      constructor
      · rintro ⟨i, _, hi⟩; exact ⟨i, le_of_lt hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne hi (hne i).symm⟩
    unfold A_code coveredArea
    rw [measureReal_def, measureReal_def, measure_congr h_ae_set]
  -- Combine Step 1 and Step 2 with one_sub_F_n_log_M
  have h_sub_id : epsML P n M hM u - F_n P n (Real.log (M : ℝ)) =
      (1 / (M : ℝ)) * ∫ t in Icc (0 : ℝ) (M : ℝ), D_code u t ∂μg := by
    have hcone := one_sub_F_n_log_M sph hP hn hM
    have h_int_g : IntegrableOn (g_code P n M) (Ioc 0 1) volume :=
      ((g_code_continuousOn sph hP hn hM).mono (Icc_subset_Icc_right (by exact_mod_cast hM))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h_int_const : IntegrableOn (fun _ : ℝ => g_code P n M (M : ℝ)) (Ioc 0 1) volume :=
      integrableOn_const (by simp)
    rw [integral_sub h_int_g h_int_const, setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num),
      sub_zero, smul_eq_mul, one_mul] at h_cone_int
    have hD_int : IntegrableOn (D_code u) (Icc 0 (M : ℝ)) μg :=
      (D_code_continuousOn sph hn hM hu).integrableOn_compact isCompact_Icc
    have hmin_int : IntegrableOn (fun s : ℝ => min s 1) (Icc 0 (M : ℝ)) μg :=
      (continuous_id.inf continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    have hA_int : IntegrableOn (A_code u) (Icc 0 (M : ℝ)) μg := by
      have h_eq : A_code u = fun s => min s 1 - D_code u s := by ext s; unfold D_code; ring
      rw [h_eq]; exact hmin_int.sub hD_int
    have hD_split : ∫ t in Icc (0 : ℝ) (M : ℝ), D_code u t ∂μg =
        (∫ t in Icc (0 : ℝ) (M : ℝ), min t 1 ∂μg) - ∫ t in Icc (0 : ℝ) (M : ℝ), A_code u t ∂μg :=
      integral_sub hmin_int hA_int
    rw [hD_split, ← h_cone_int, ← h_ml_int]
    unfold epsML
    have h1 : (1 - F_n P n (Real.log (M : ℝ))) * (M : ℝ) = ∫ t in Ioc (0 : ℝ) 1, g_code P n M t := by
      rw [hcone]; field_simp [hM'.ne']
    field_simp [hM'.ne']
    linarith
  refine ⟨h_sub_id, ?_⟩
  rw [h_sub_id]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun t ht =>
    (D_code_bounds sph hn hM hu ht).1)

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
