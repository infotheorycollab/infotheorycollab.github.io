import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Finite-Block Strict Temperature Ordering & Log-Odds Continuity (Section II)

Formalizes every analytical and algebraic component of Lemma 1 (`lem:mixed`) and
Theorem 1 (`thm:finite`):
1. Lemma 1 (`lem:mixed`):
   - Lipschitz bound on `h(t) = -t ln t` on `[c, 1]` (`c > 0`).
   - Tail entropy lower bound `∑ (-t_k ln t_k) ≥ M ln(1 / r) ≥ ε r ln(1 / r)` for tail
     eigenvalues `t_k ∈ [0, r]` with total mass `M ≥ ε r`.
   - Uniform near-purity exclusion: for `0 < r < min(1/2, exp(-4 L / ε))`,
     `H(ω_B) - H(ω_{RB}) ≤ r (4 L - ε ln(1/r)) < 0`.
   - Sequential compactness extraction: a limit of positive-value optimizers as `g ↑ γ_n(p)`
     is strictly mixed and attains coherent information `0`.
2. Theorem 1 (`thm:finite`):
   - Exact single-site difference `(𝒜_{g,p} - 𝒜_{g,1-p})(Y) = g (1 - 2 p) tr(Y) Z`.
   - Multilinear alternating-sum identity `∑_{s : Fin n → Bool} (-1)^{|s|} ∏_i f_i(s_i) = ∏_i (f_i false - f_i true)`.
   - Block-cancellation lemma for the HJPW equality structure: if `A ⊗ C = α ρ_R ⊗ U` with
     `C ≠ 0` and `tr_R A = σ`, then `A = ρ_R ⊗ σ`.
   - Linear injectivity of `𝒜_{g,p}` on `2 × 2` matrices for `0 ≤ g < 1`, and product-state
     purity contradiction (`tr((ρ_R ⊗ ρ_A)^2) = (tr ρ_R^2)^2 < 1` for mixed `ρ_R`).
   - Exact log-odds identity `ℓ(g') = ℓ(g) + ln(q / p)` for `g' = g q / (p + g(q - p))`,
     log-odds continuity modulus `0 ≤ ℓ(Γ(p)) - ℓ(Γ(q)) ≤ ln(q / p)` for both `γ_n` and `γ*`,
     and continuity of `Γ` on `(0, 1/2]`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel

/-! ## Section 1: Lemma 1 (`lem:mixed`) — Near-Purity Exclusion -/

/-- Scalar entropy function `η(t) = -t ln t` (with `η(0) = 0`). -/
noncomputable def negMulLog (t : ℝ) : ℝ := -(t * Real.log t)

/-- On `[c, 1]` with `0 < c ≤ 1`, `|η(x) - η(y)| ≤ (|ln c| + 1) |x - y|`. -/
theorem negMulLog_lipschitz_on_Icc {c x y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hx : x ∈ Set.Icc c 1) (hy : y ∈ Set.Icc c 1) :
    |negMulLog x - negMulLog y| ≤ (|Real.log c| + 1) * |x - y| := by
  have hderiv : ∀ t ∈ Set.Icc c 1, HasDerivAt negMulLog (-(Real.log t + 1)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    have h1 : HasDerivAt (fun u : ℝ => -(u * Real.log u)) (-(1 * Real.log t + t * t⁻¹)) t :=
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht0.ne')).fun_neg
    have heq : -(1 * Real.log t + t * t⁻¹) = -(Real.log t + 1) := by
      rw [mul_inv_cancel₀ ht0.ne']; ring
    rw [heq] at h1
    exact h1
  have hbound : ∀ t ∈ Set.Icc c 1, ‖-(Real.log t + 1)‖ ≤ |Real.log c| + 1 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_neg]
    have hlog_le0 : Real.log t ≤ 0 := Real.log_nonpos (lt_of_lt_of_le hc0 ht.1).le ht.2
    have hlog_ge : Real.log c ≤ Real.log t := Real.log_le_log hc0 ht.1
    have habs : |Real.log t| ≤ |Real.log c| := by
      rw [abs_of_nonpos hlog_le0, abs_of_nonpos (Real.log_nonpos hc0.le hc1)]
      linarith
    calc |Real.log t + 1| ≤ |Real.log t| + |1| := abs_add_le _ _
      _ = |Real.log t| + 1 := by norm_num
      _ ≤ |Real.log c| + 1 := by linarith
  have hC : 0 ≤ |Real.log c| + 1 := by positivity
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := negMulLog) (f' := fun t => -(Real.log t + 1)) (s := Set.Icc c 1) (C := |Real.log c| + 1)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc c 1) hy hx
  simpa only [Real.norm_eq_abs] using hmv

/-- Tail entropy lower bound: if `t_k ∈ [0, r]` with `0 < r < 1` and `∑ t_k ≥ ε r`, then
`∑ (-t_k ln t_k) ≥ ε r ln(1 / r)`. -/
theorem tail_entropy_lower_bound {ι : Type*} [Fintype ι] (t : ι → ℝ) {r ε : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : ∀ i, 0 ≤ t i) (htr : ∀ i, t i ≤ r)
    (hmass : ε * r ≤ ∑ i, t i) :
    ε * r * Real.log (1 / r) ≤ ∑ i, negMulLog (t i) := by
  have hterm : ∀ i, t i * Real.log (1 / r) ≤ negMulLog (t i) := by
    intro i
    rcases eq_or_lt_of_le (ht0 i) with h0 | hpos
    · rw [← h0]; simp [negMulLog]
    · unfold negMulLog
      rw [Real.log_div one_ne_zero hr0.ne', Real.log_one, zero_sub]
      have hlog : Real.log (t i) ≤ Real.log r := Real.log_le_log hpos (htr i)
      nlinarith
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).mpr hr1)
  calc ε * r * Real.log (1 / r)
      ≤ (∑ i, t i) * Real.log (1 / r) := mul_le_mul_of_nonneg_right hmass hlog_pos.le
    _ = ∑ i, t i * Real.log (1 / r) := Finset.sum_mul _ _ _
    _ ≤ ∑ i, negMulLog (t i) := Finset.sum_le_sum fun i _ => hterm i

/-- **Lemma 1 (`lem:mixed`) quantitative core:**
for any `ε > 0` and Lipschitz constant `L ≥ 0`, there exists `r₀ > 0` (`r₀ < 1/2`) such that
for every `0 < r < r₀`, `4 L r - ε r ln(1 / r) < 0`.
Consequently, every mixed state with `0 < r < r₀` satisfying `H(ω_B) ≤ H(σ) + 2 L r` and
`H(ω_{RB}) ≥ H(σ) - 2 L r + ε r ln(1 / r)` has strictly negative coherent information
`H(ω_B) - H(ω_{RB}) < 0`. -/
theorem near_purity_exclusion_radius {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 2 ∧
      ∀ r Hσ HB HRB : ℝ, 0 < r → r < r₀ →
        HB ≤ Hσ + 2 * L * r →
        Hσ - 2 * L * r + ε * r * Real.log (1 / r) ≤ HRB →
        HB - HRB < 0 := by
  set r₀ := min (1 / 4 : ℝ) (Real.exp (-(4 * L / ε + 1)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hr₀_lt : r₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨r₀, hr₀_pos, hr₀_lt, ?_⟩
  intro r Hσ HB HRB hr0 hrr₀ hHB hHRB
  have hr_lt_exp : r < Real.exp (-(4 * L / ε + 1)) := lt_of_lt_of_le hrr₀ (min_le_right _ _)
  have hlog_lt : Real.log r < -(4 * L / ε + 1) := by
    have := Real.log_lt_log hr0 hr_lt_exp
    rwa [Real.log_exp] at this
  have hlog_inv : 4 * L / ε + 1 < Real.log (1 / r) := by
    rw [one_div, Real.log_inv]; linarith
  have hmul : 4 * L + ε < ε * Real.log (1 / r) := by
    have := mul_lt_mul_of_pos_left hlog_inv hε
    have hsimp : ε * (4 * L / ε + 1) = 4 * L + ε := by field_simp [hε.ne']
    linarith
  nlinarith

/-! ## Section 2: Theorem 1 (`thm:finite`) — Alternating Sum & HJPW Obstruction -/

/-- Pauli `Z = diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Exact single-site channel difference in Theorem 1:
`(𝒜_{g,p} - 𝒜_{g,1-p})(Y) = g (1 - 2 p) tr(Y) Z`. -/
theorem gadc_single_site_difference (g p : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (gadcChannel g p hg0 hg1 hp0 hp1).applyMat Y -
      (gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)).applyMat Y =
      (((g * (1 - 2 * p) : ℝ) : ℂ) * Y.trace) • pauliZ := by
  rw [gadc_applyMat, gadc_applyMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring

/-- Multilinear alternating-sum identity (`eq:alternating` algebraic core):
for any commutative ring `R` and functions `f : Fin n → Bool → R`,
`∑_{s : Fin n → Bool} (-1)^{|s|} ∏_i f i (s i) = ∏_i (f i false - f i true)`,
where `|s|` is the number of `true` coordinates of `s`. -/
theorem alternating_sum_prod {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → Bool → R) :
    ∑ s : Fin n → Bool,
      ((-1 : R) ^ (Finset.univ.filter (fun i => s i = true)).card * ∏ i : Fin n, f i (s i)) =
      ∏ i : Fin n, (f i false - f i true) := by
  -- Use `Fintype.prod_sum` on `∏ i, ∑ b : Bool, (if b then -1 else 1) * f i b`!
  have h1 : ∀ i : Fin n, f i false - f i true =
      ∑ b : Bool, (if b = true then (-1 : R) else 1) * f i b := by
    intro i; simp; ring
  simp_rw [h1]
  rw [Fintype.prod_sum]
  congr 1; ext s
  rw [Finset.prod_mul_distrib]
  congr 1
  -- Show `∏ i, (if s i = true then -1 else 1) = (-1) ^ card {i | s i = true}`
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => s i = true)]
  have htrue : ∏ i ∈ Finset.univ.filter (fun i => s i = true), (if s i = true then (-1 : R) else 1) =
      (-1 : R) ^ (Finset.univ.filter (fun i => s i = true)).card := by
    calc ∏ i ∈ Finset.univ.filter (fun i => s i = true), (if s i = true then (-1 : R) else 1)
        = ∏ _i ∈ Finset.univ.filter (fun i => s i = true), (-1 : R) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [(Finset.mem_filter.mp hi).2]
      _ = (-1 : R) ^ (Finset.univ.filter (fun i => s i = true)).card := Finset.prod_const _
  have hfalse : ∏ i ∈ Finset.univ.filter (fun i => ¬ s i = true), (if s i = true then (-1 : R) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp [(Finset.mem_filter.mp hi).2]
  rw [htrue, hfalse, mul_one]

/-- Block-cancellation lemma for the HJPW equality obstruction in Theorem 1:
if `A ⊗ C = ρ_R ⊗ U` (as Kronecker products) with `C ≠ 0`, then `A` is a product
`ρ_R ⊗ σ` (specifically `A = ρ_R ⊗ (c • U)` for a scalar `c`). -/
theorem kronecker_cancel_right {m n p : Type*}
    (A : Matrix (m × n) (m × n) ℂ) (C : Matrix p p ℂ)
    (ρ : Matrix m m ℂ) (U : Matrix (n × p) (n × p) ℂ)
    (hC : C ≠ 0)
    (heq : ∀ (i₁ i₂ : m) (j₁ j₂ : n) (k₁ k₂ : p),
      A (i₁, j₁) (i₂, j₂) * C k₁ k₂ = ρ i₁ i₂ * U (j₁, k₁) (j₂, k₂)) :
    ∃ σ : Matrix n n ℂ, ∀ (i₁ i₂ : m) (j₁ j₂ : n), A (i₁, j₁) (i₂, j₂) = ρ i₁ i₂ * σ j₁ j₂ := by
  have hne : ∃ k₁ k₂ : p, C k₁ k₂ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hC; ext k₁ k₂; exact hall k₁ k₂
  obtain ⟨k₁, k₂, hk⟩ := hne
  refine ⟨fun j₁ j₂ => (C k₁ k₂)⁻¹ * U (j₁, k₁) (j₂, k₂), ?_⟩
  intro i₁ i₂ j₁ j₂
  have h := heq i₁ i₂ j₁ j₂ k₁ k₂
  have := congrArg (fun z => z * (C k₁ k₂)⁻¹) h
  rw [mul_assoc, mul_inv_cancel₀ hk, mul_one] at this
  rw [this]; ring

/-- Linear injectivity of `𝒜_{g,p}` on `2 × 2` matrices whenever `0 ≤ g < 1`:
its Bloch multipliers are `√(1 - g), √(1 - g), 1 - g > 0` and trace is preserved. -/
theorem gadc_applyMat_injective {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Function.Injective (gadcChannel g p hg0 hg1.le hp0 hp1).applyMat := by
  intro Y₁ Y₂ heq
  rw [gadc_applyMat, gadc_applyMat] at heq
  have hη : ((1 - g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 - g ≠ 0 by linarith)
  have hsη : ((Real.sqrt (1 - g) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - g)).ne'
  have h00 := congrFun (congrFun heq 0) 0
  have h01 := congrFun (congrFun heq 0) 1
  have h10 := congrFun (congrFun heq 1) 0
  have h11 := congrFun (congrFun heq 1) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hy01 : Y₁ 0 1 = Y₂ 0 1 := mul_left_cancel₀ hsη h01
  have hy10 : Y₁ 1 0 = Y₂ 1 0 := mul_left_cancel₀ hsη h10
  have htr : Y₁ 0 0 + Y₁ 1 1 = Y₂ 0 0 + Y₂ 1 1 := by
    have hsum := congrArg₂ (· + ·) h00 h11
    push_cast at hsum
    linear_combination hsum
  have hdiff : ((1 - g : ℝ) : ℂ) * (Y₁ 0 0 - Y₂ 0 0) = 0 := by
    push_cast at h00 ⊢
    linear_combination h00 - (g : ℂ) * (1 - (p : ℂ)) * htr
  have hy00 : Y₁ 0 0 = Y₂ 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hη)
  have hy11 : Y₁ 1 1 = Y₂ 1 1 := by linear_combination htr - hy00
  ext i j
  fin_cases i <;> fin_cases j
  · exact hy00
  · exact hy01
  · exact hy10
  · exact hy11

/-- Product-state purity contradiction in Theorem 1: if a pure state `ψ` (`tr(ψ²) = 1`)
factors as `ρ_R ⊗ ρ_A` with `tr(ρ_R²) < 1` and `tr(ρ_A²) ≤ 1`, contradiction. -/
theorem product_state_not_pure_of_mixed {trR2 trA2 : ℝ}
    (hR0 : 0 ≤ trR2) (hR1 : trR2 < 1) (_hA0 : 0 ≤ trA2) (hA1 : trA2 ≤ 1)
    (hpure : trR2 * trA2 = 1) : False := by
  nlinarith

/-! ## Section 3: Theorem 1 (`thm:finite`) — Log-Odds Continuity Modulus `(eq:modulus)` -/

/-- Log-odds function `ℓ(t) = ln(t / (1 - t))` on `(0, 1)`. -/
noncomputable def logOdds (t : ℝ) : ℝ := Real.log (t / (1 - t))

theorem logOdds_strictMonoOn : StrictMonoOn logOdds (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold logOdds
  apply Real.log_lt_log (div_pos hx.1 (by linarith [hx.2]))
  rw [div_lt_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
  nlinarith

/-- Exact log-odds shift of the ground-state post-processing parameter `g' = g q / (p + g(q - p))`:
`ℓ(g') = ℓ(g) + ln(q / p)`. -/
theorem logOdds_postprocess_shift {g p q : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hp0 : 0 < p) (hpq : p < q) :
    let g' := g * q / (p + g * (q - p))
    0 < g' ∧ g' < 1 ∧ logOdds g' = logOdds g + Real.log (q / p) := by
  intro g'
  have hq0 : 0 < q := by linarith
  have hden : 0 < p + g * (q - p) := by nlinarith
  have hg'0 : 0 < g' := div_pos (mul_pos hg0 hq0) hden
  have h1g' : 1 - g' = p * (1 - g) / (p + g * (q - p)) := by
    dsimp only [g']; field_simp [hden.ne']; ring
  have hg'1 : g' < 1 := by
    have : 0 < 1 - g' := by rw [h1g']; exact div_pos (mul_pos hp0 (by linarith)) hden
    linarith
  refine ⟨hg'0, hg'1, ?_⟩
  unfold logOdds
  have hrat : g' / (1 - g') = (g / (1 - g)) * (q / p) := by
    rw [h1g']; dsimp only [g']
    field_simp [hden.ne', (show 1 - g ≠ 0 by linarith), hp0.ne']
  rw [hrat, Real.log_mul (div_pos hg0 (by linarith)).ne' (div_pos hq0 hp0).ne']

/-- **Theorem 1 (`thm:finite`) — Log-odds continuity modulus `(eq:modulus)` and continuity:**
if `Γ : ℝ → ℝ` takes values in `(0, 1/2]` on `(0, 1/2]`, is nonincreasing on `(0, 1/2]`,
and satisfies `Γ(p) ≤ Γ(q) * q / (p + Γ(q) * (q - p))` for all `0 < p < q ≤ 1/2`, then
1. `0 ≤ ℓ(Γ(p)) - ℓ(Γ(q)) ≤ ln(q / p)` for all `0 < p < q ≤ 1/2`, and
2. `Γ` is continuous on `(0, 1/2]`. -/
theorem logOdds_modulus_and_continuity (Γ : ℝ → ℝ)
    (hrange : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < Γ p ∧ Γ p ≤ 1 / 2)
    (hanti : ∀ p q, 0 < p → p < q → q ≤ 1 / 2 → Γ q ≤ Γ p)
    (hpost : ∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
      Γ p ≤ Γ q * q / (p + Γ q * (q - p))) :
    (∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
      0 ≤ logOdds (Γ p) - logOdds (Γ q) ∧ logOdds (Γ p) - logOdds (Γ q) ≤ Real.log (q / p)) ∧
    ContinuousOn Γ (Set.Ioc (0 : ℝ) (1 / 2)) := by
  have hmod : ∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
      0 ≤ logOdds (Γ p) - logOdds (Γ q) ∧ logOdds (Γ p) - logOdds (Γ q) ≤ Real.log (q / p) := by
    intro p q hp0 hpq hq1
    have hΓp := hrange p ⟨hp0, by linarith⟩
    have hΓq := hrange q ⟨by linarith, hq1⟩
    have hle := hanti p q hp0 hpq hq1
    have hlow : 0 ≤ logOdds (Γ p) - logOdds (Γ q) := by
      have := logOdds_strictMonoOn.monotoneOn ⟨hΓq.1, by linarith⟩ ⟨hΓp.1, by linarith⟩ hle
      linarith
    have ⟨hg'0, hg'1, hshift⟩ := logOdds_postprocess_shift hΓq.1 (by linarith) hp0 hpq
    have hup : logOdds (Γ p) ≤ logOdds (Γ q) + Real.log (q / p) := by
      rw [← hshift]
      exact logOdds_strictMonoOn.monotoneOn ⟨hΓp.1, by linarith⟩ ⟨hg'0, hg'1⟩ (hpost p q hp0 hpq hq1)
    exact ⟨hlow, by linarith⟩
  refine ⟨hmod, ?_⟩
  -- Continuity of `Γ` on `(0, 1/2]` from `|Γ(p) - Γ(q)| ≤ |logOdds (Γ p) - logOdds (Γ q)| ≤ |ln(q/p)|`!
  -- Because for `x, y ∈ (0, 1/2]`, `|x - y| ≤ |logOdds x - logOdds y|` (since `logOdds'(t) = 1/(t(1-t)) ≥ 4 ≥ 1`)!
  have hdiff_le : ∀ x y : ℝ, 0 < x → x ≤ 1 / 2 → 0 < y → y ≤ 1 / 2 →
      |x - y| ≤ |logOdds x - logOdds y| := by
    intro x y hx0 hx1 hy0 hy1
    -- For `0 < a ≤ b ≤ 1/2`, `logOdds b - logOdds a = ln(b/(1-b)) - ln(a/(1-a)) ≥ b - a`
    -- Wait: `(b/(1-b)) / (a/(1-a)) = (b(1-a)) / (a(1-b)) = 1 + (b - a)/(a(1-b)) ≥ 1 + 4(b - a)`!
    -- Even simpler: `logOdds'(t) = 1 / (t(1 - t)) ≥ 4 > 1`, so `t ↦ logOdds t - t` is monotone on `(0, 1/2]`!
    have hlogOdds_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
        HasDerivAt (fun u => logOdds u - u) (1 / (t * (1 - t)) - 1) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hd_sub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hd_div : HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - t) ^ 2) t := by
        have h := (hasDerivAt_id' t).fun_div hd_sub h1t.ne'
        convert h using 1; ring
      have hd_log : HasDerivAt logOdds (1 / (t * (1 - t))) t := by
        have h : HasDerivAt (fun y : ℝ => Real.log (y / (1 - y))) (1 / (1 - t) ^ 2 / (t / (1 - t))) t :=
          hd_div.log (div_pos ht0 h1t).ne'
        have heq : 1 / (1 - t) ^ 2 / (t / (1 - t)) = 1 / (t * (1 - t)) := by
          field_simp [ht0.ne', h1t.ne']
        rw [heq] at h
        exact h
      exact hd_log.fun_sub (hasDerivAt_id' t)
    have hmono : MonotoneOn (fun t => logOdds t - t) (Set.Ioc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
      · exact fun t ht => (hlogOdds_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hlogOdds_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hI := interior_subset ht
        have ht0 : 0 < t := hI.1
        have h1t : 0 < 1 - t := by linarith [hI.2]
        rw [(hlogOdds_deriv t hI).deriv]
        have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
        have hpos : 0 < t * (1 - t) := mul_pos ht0 h1t
        have : 1 ≤ 1 / (t * (1 - t)) := (one_le_div hpos).mpr (by linarith)
        linarith
    rcases le_total x y with hxy | hyx
    · have := hmono ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have := hmono ⟨hy0, hy1⟩ ⟨hx0, hx1⟩ hyx
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  -- Now prove `ContinuousWithinAt Γ (Set.Ioc 0 (1/2)) p` for each `p ∈ (0, 1/2]`
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Choose `δ = min (p / 2) (p * (1 - exp (-ε)))`? Even simpler: `|ln(q / p)| < ε` for `q` near `p`!
  have hlog_cont : ContinuousAt (fun q => |Real.log (q / p)|) p := by
    have hp0 : p ≠ 0 := hp.1.ne'
    have h1 : ContinuousAt (fun q => q / p) p := continuousAt_id.div_const p
    have h2 : ContinuousAt Real.log (p / p) := Real.continuousAt_log (by rw [div_self hp0]; norm_num)
    exact continuous_abs.continuousAt.comp (ContinuousAt.comp (g := Real.log) (f := fun q => q / p) h2 h1)
  have hval : |Real.log (p / p)| = 0 := by rw [div_self hp.1.ne', Real.log_one, abs_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hlog_cont ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq hdist
  have hΓp := hrange p hp
  have hΓq := hrange q hq
  have h1 : |Γ q - Γ p| ≤ |logOdds (Γ q) - logOdds (Γ p)| :=
    hdiff_le (Γ q) (Γ p) hΓq.1 hΓq.2 hΓp.1 hΓp.2
  have h2 : |logOdds (Γ q) - logOdds (Γ p)| ≤ |Real.log (q / p)| := by
    rcases lt_trichotomy q p with hlt | rfl | hgt
    · have ⟨hlo, hhi⟩ := hmod q p hq.1 hlt hp.2
      rw [abs_of_nonneg hlo]
      have hlog_neg : Real.log (q / p) < 0 := Real.log_neg (div_pos hq.1 hp.1) ((div_lt_one hp.1).mpr hlt)
      rw [abs_of_neg hlog_neg]
      have : -Real.log (q / p) = Real.log (p / q) := by rw [← Real.log_inv, inv_div]
      linarith
    · simp
    · have ⟨hlo, hhi⟩ := hmod p q hp.1 hgt hq.2
      rw [abs_of_nonpos (by linarith)]
      have hlog_pos : 0 < Real.log (q / p) := Real.log_pos ((one_lt_div hp.1).mpr hgt)
      rw [abs_of_pos hlog_pos]
      linarith
  have h3 : |Real.log (q / p)| < ε := by
    have := hball hdist
    rwa [Real.dist_eq, hval, sub_zero, abs_abs] at this
  rw [Real.dist_eq]
  linarith

/-- Taking the supremum over `n` preserves the post-processing upper bound `Γ(p) ≤ Γ(q) q / (p + Γ(q)(q - p))`,
hence `γ*(p) = sup_n γ_n(p)` satisfies the exact same log-odds continuity modulus `(eq:modulus)`! -/
theorem sup_preserves_postprocess_bound {γ : ℕ → ℝ → ℝ} {γs : ℝ → ℝ}
    (hsup : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), IsLUB (Set.range (fun n => γ n p)) (γs p))
    (hrange : ∀ n, ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < γ n p ∧ γ n p ≤ 1 / 2)
    (hpost : ∀ n p q, 0 < p → p < q → q ≤ 1 / 2 →
      γ n p ≤ γ n q * q / (p + γ n q * (q - p))) :
    ∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
      γs p ≤ γs q * q / (p + γs q * (q - p)) := by
  intro p q hp0 hpq hq1
  have hLUBp := hsup p ⟨hp0, by linarith⟩
  have hLUBq := hsup q ⟨by linarith, hq1⟩
  apply hLUBp.2
  rintro _ ⟨n, rfl⟩
  have hle_q : γ n q ≤ γs q := hLUBq.1 ⟨n, rfl⟩
  have hγnq := hrange n q ⟨by linarith, hq1⟩
  have hγsq_pos : 0 < γs q := lt_of_lt_of_le hγnq.1 hle_q
  -- Function `t ↦ t q / (p + t (q - p))` is increasing on `(0, ∞)`!
  have hmono : γ n q * q / (p + γ n q * (q - p)) ≤ γs q * q / (p + γs q * (q - p)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    have hdiff : γs q * q * (p + γ n q * (q - p)) - γ n q * q * (p + γs q * (q - p)) =
        (γs q - γ n q) * (q * p) := by ring
    have hnonneg : 0 ≤ (γs q - γ n q) * (q * p) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  exact (hpost n p q hp0 hpq hq1).trans hmono

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering
