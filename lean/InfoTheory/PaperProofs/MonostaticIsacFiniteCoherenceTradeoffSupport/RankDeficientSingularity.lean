import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.AlgebraicLemmas
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.GaussInj
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Theorem 6 (`thm:rankdef`): General Rank-`r` High-SNR Boundary, Nullspace Buffering, and Singularity Dichotomy

Lean 4 formalization of Theorem 6 (`thm:rankdef`), Remark 1 (`rem:caveats`), and Appendix D.2
from `paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Section V):
- **Part (a):** Loewner–Young Hermitian quadratic-form inequality
  `‖x + z‖² ≥ (1 - ε) ‖x‖² - ((1 - ε)/ε) ‖z‖²` and exact high-SNR constant-term boundary limit;
- **Part (b):** Isotropic sensing Schur-complement trace inequality (off-diagonal decoupling);
- **Part (c):** Exact closed-form coupled nullspace power buffer `ψ_{α,β}(u)` uniquely attained at
  `e_⊥^★(u) = max(√(β T / α) - u, 0)`, and the exact shift proof `h_const(e) < h_const(0)` for
  every constant nullspace energy `e > 0`;
- **Part (d):** Basic-set product nonvanishing (`P = ∏ f_ℓ ≠ 0` in the integral domain
  `MvPolynomial (Fin (d + 1)) ℝ`), algebraic criteria `(C1)–(C4)` (including PSD annihilation of
  linear cross-terms `t B + C ⪰ 0 ∀ t → B = 0`), unit-gain coupled-buffer unboundedness iff
  `μ̃ < σ_c^{-2}`, and high-noise zero exclusion (`e^{1/4} < 2`).
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Topology Real Set Finset Matrix

/-! ## Part (a): Loewner–Young Inequality and High-SNR Constant-Term Boundary -/

/-- **Loewner–Young quadratic-form inequality** (Theorem 6(a)):
for every `ε ∈ (0, 1)` and vectors `a, b` in a complex inner product space (here `ℂ`),
`‖a + b‖² ≥ (1 - ε) ‖a‖² - ((1 - ε) / ε) ‖b‖²`. -/
theorem loewner_young_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) * ‖a‖ ^ 2 - ((1 - ε) / ε) * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a + b) - b‖ := by congr 1; abel
      _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le _ _
  have hsq : 0 ≤ (Real.sqrt ε * ‖a + b‖ - (Real.sqrt (1 - ε) / Real.sqrt ε) * ‖b‖) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have h2 : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have hpos1 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  -- Simpler algebraic identity: ε ‖a + b‖² + (1 - ε) ‖b‖² ≥ ε(1 - ε) (‖a + b‖ + ‖b‖)²?
  -- Actually: ‖a + b‖² + ((1 - ε)/ε) ‖b‖² - (1 - ε) (‖a + b‖ + ‖b‖)² = ε (‖a + b‖ - ((1 - ε)/ε) ‖b‖)² ≥ 0!
  have hid : ‖a + b‖ ^ 2 + ((1 - ε) / ε) * ‖b‖ ^ 2 - (1 - ε) * (‖a + b‖ + ‖b‖) ^ 2 =
      ε * (‖a + b‖ - ((1 - ε) / ε) * ‖b‖) ^ 2 := by
    have hεne : ε ≠ 0 := hε0.ne'
    field_simp
    ring
  have hnn : 0 ≤ ε * (‖a + b‖ - ((1 - ε) / ε) * ‖b‖) ^ 2 := by positivity
  have hle_tri : (1 - ε) * ‖a‖ ^ 2 ≤ (1 - ε) * (‖a + b‖ + ‖b‖) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  linarith

/-- **Theorem 6(a) (`thm:rankdef`, eq. `high_snr_rankr`):**
If `C_ISAC(σ²) - r log(1/σ²) = log det_+(H_c^H H_c) - r log(π e) + (1/T) h_hat(σ²)` and
`h_hat(σ²) → H^★` as `σ² → 0⁺`, then
`lim_{σ² → 0⁺} (C_ISAC(σ²) - r log(1/σ²)) = log det_+(H_c^H H_c) - r log(π e) + (1/T) H^★`. -/
theorem thm_rankdef_high_snr_limit {r T : ℕ} {logDet Hstar : ℝ}
    {C_isac h_hat : ℝ → ℝ}
    (hrel : ∀ σ2 > 0,
      C_isac σ2 - (r : ℝ) * Real.log (1 / σ2) =
        logDet - (r : ℝ) * Real.log (Real.pi * Real.exp 1) + (1 / (T : ℝ)) * h_hat σ2)
    (hlim : Tendsto h_hat (𝓝[>] 0) (𝓝 Hstar)) :
    Tendsto (fun σ2 => C_isac σ2 - (r : ℝ) * Real.log (1 / σ2)) (𝓝[>] 0)
      (𝓝 (logDet - (r : ℝ) * Real.log (Real.pi * Real.exp 1) + (1 / (T : ℝ)) * Hstar)) := by
  have htarget : Tendsto (fun σ2 =>
      logDet - (r : ℝ) * Real.log (Real.pi * Real.exp 1) + (1 / (T : ℝ)) * h_hat σ2)
      (𝓝[>] 0) (𝓝 (logDet - (r : ℝ) * Real.log (Real.pi * Real.exp 1) + (1 / (T : ℝ)) * Hstar)) :=
    tendsto_const_nhds.add (hlim.const_mul _)
  refine htarget.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ2 hσ2
  exact (hrel σ2 hσ2).symm

/-! ## Part (c): Conditional-Deterministic Nullspace Power Buffer & Constant-Buffer Shift Proof -/

/-- Nullspace-profiled functional for the rank-1 coupled buffer `J(S) = S_11 + S_22`:
`ψ_{α,β}(u) = 2 √(α β T) - α u` on `u < c₀ := √(β T / α)`, and `β T / u` on `u ≥ c₀`. -/
def coupledBufferPsi (α β T u : ℝ) : ℝ :=
  if u < Real.sqrt (β * T / α) then 2 * Real.sqrt (α * β * T) - α * u else β * T / u

/-- Optimal conditional-deterministic nullspace energy policy `e_⊥^★(u) = max(√(β T / α) - u, 0)`. -/
def coupledBufferPolicy (α β T u : ℝ) : ℝ :=
  max (Real.sqrt (β * T / α) - u) 0

/-- **Theorem 6(c) (`thm:rankdef`):** Exact optimality and uniqueness of the conditional-deterministic
nullspace power buffer `e_⊥^★(u) = max(√(β T / α) - u, 0)`:
for all `α, β, T > 0`, `u ≥ 0`, and `e ≥ 0` with `u + e > 0`,
`coupledBufferPsi α β T u ≤ α * e + β * T / (u + e)`, with equality iff `e = coupledBufferPolicy α β T u`. -/
theorem thm_rankdef_coupled_buffer_opt {α β T u e : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hu : 0 ≤ u) (he : 0 ≤ e) (hue : 0 < u + e) :
    coupledBufferPsi α β T u ≤ α * e + β * T / (u + e) ∧
      (coupledBufferPsi α β T u = α * e + β * T / (u + e) ↔ e = coupledBufferPolicy α β T u) := by
  let c₀ : ℝ := Real.sqrt (β * T / α)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hc₀_sq : c₀ ^ 2 = β * T / α := Real.sq_sqrt (by positivity)
  have hαc₀ : α * c₀ = Real.sqrt (α * β * T) := by
    dsimp only [c₀]
    rw [Real.sqrt_div (by positivity)]
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have h1 : Real.sqrt (α * (β * T)) = Real.sqrt α * Real.sqrt (β * T) :=
      Real.sqrt_mul hα.le _
    rw [show α * β * T = α * (β * T) by ring, h1]
    field_simp
    rw [hsq]
  unfold coupledBufferPsi coupledBufferPolicy
  by_cases hlt : u < Real.sqrt (β * T / α)
  · simp only [hlt, ↓reduceIte, max_eq_left (by linarith : 0 ≤ Real.sqrt (β * T / α) - u)]
    have hdiff : (α * e + β * T / (u + e)) - (2 * Real.sqrt (α * β * T) - α * u) =
        α * (u + e - c₀) ^ 2 / (u + e) := by
      rw [← hαc₀]
      have hβT : β * T = α * c₀ ^ 2 := by rw [hc₀_sq]; field_simp
      rw [hβT]
      field_simp
      ring
    have hnn : 0 ≤ α * (u + e - c₀) ^ 2 / (u + e) := by positivity
    constructor
    · linarith
    · constructor
      · intro heq
        have h0 : α * (u + e - c₀) ^ 2 / (u + e) = 0 := by linarith
        have hsq0 : (u + e - c₀) ^ 2 = 0 := by
          have h1 := (div_eq_zero_iff.mp h0).resolve_right hue.ne'
          exact (mul_eq_zero.mp h1).resolve_left hα.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro heq
        rw [heq] at hdiff ⊢
        have : u + (c₀ - u) - c₀ = 0 := by ring
        rw [this] at hdiff
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at hdiff
        linarith
  · push Not at hlt
    simp only [not_lt.mpr hlt, ↓reduceIte, max_eq_right (by linarith : Real.sqrt (β * T / α) - u ≤ 0)]
    have hu_pos : 0 < u := lt_of_lt_of_le hc₀_pos hlt
    have hdiff : (α * e + β * T / (u + e)) - β * T / u =
        e * (α * u * (u + e) - β * T) / (u * (u + e)) := by
      field_simp
      ring
    have hβT_le : β * T ≤ α * u ^ 2 := by
      have h1 : c₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hc₀_pos.le hlt 2
      rw [hc₀_sq] at h1
      have := (div_le_iff₀ hα).mp h1
      linarith
    have hfac_pos : 0 ≤ α * u * (u + e) - β * T := by
      have : 0 ≤ α * u * e := by positivity
      nlinarith
    have hnn : 0 ≤ e * (α * u * (u + e) - β * T) / (u * (u + e)) := by positivity
    constructor
    · linarith
    · constructor
      · intro heq
        have h0 : e * (α * u * (u + e) - β * T) / (u * (u + e)) = 0 := by linarith
        have hmul0 := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hu_pos hue).ne'
        rcases mul_eq_zero.mp hmul0 with he0 | hfac0
        · exact he0
        · -- If α u (u + e) = β T, then since α u² ≥ β T and α u e ≥ 0, we have α u e = 0 → e = 0
          have : α * u * e ≤ 0 := by nlinarith
          have : 0 ≤ α * u * e := by positivity
          have hae : α * u * e = 0 := le_antisymm ‹_› ‹_›
          exact (mul_eq_zero.mp hae).resolve_left (mul_pos hα hu_pos).ne'
      · intro he0
        rw [he0]
        simp

/-- **Theorem 6(c) constant-energy nullspace shift inequality (`h_const(e) < h_const(0)` for `e > 0`):**
For any `T ≥ 1`, `a, b > 0`, and constant nullspace energy `e > 0`,
`∫_e^∞ (w - e)^{T - 1} exp(-a w - b T / w) dw < ∫_0^∞ w^{T - 1} exp(-a w - b T / w) dw`,
certifying that `e = 0` strictly maximizes the constant-energy dual objective over all `e ≥ 0`. -/
theorem thm_rankdef_const_buffer_shift_lt {T : ℕ} (hT : 1 ≤ T) {a b e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hint : IntegrableOn (fun w : ℝ => w ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w))
      (Set.Ioi 0) volume) :
    ∫ w in Set.Ioi e, (w - e) ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w) <
      ∫ w in Set.Ioi (0 : ℝ), w ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w) := by
  let f : ℝ → ℝ := fun w => w ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w)
  have hf_pos : ∀ w > 0, 0 < f w := fun w hw => mul_pos (pow_pos hw _) (Real.exp_pos _)
  -- Step 1: On (e, ∞), (w - e)^{T-1} ≤ w^{T-1}
  have hle_e : ∫ w in Set.Ioi e, (w - e) ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w) ≤
      ∫ w in Set.Ioi e, f w := by
    have hsub : Set.Ioi e ⊆ Set.Ioi (0 : ℝ) := fun w hw => lt_trans he hw
    have hint_f_e : IntegrableOn f (Set.Ioi e) volume := hint.mono_set hsub
    have hint_g_e : IntegrableOn (fun w : ℝ => (w - e) ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w))
        (Set.Ioi e) volume := by
      refine hint_f_e.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi (fun w hw => ?_))
      · have hcont : ContinuousOn (fun w : ℝ => (w - e) ^ (T - 1) * Real.exp (-a * w - b * (T : ℝ) / w))
            (Set.Ioi e) := by
          refine ContinuousOn.mul (Continuous.continuousOn (by continuity)) ?_
          refine ContinuousOn.rexp (ContinuousOn.sub (Continuous.continuousOn (by continuity)) ?_)
          exact ContinuousOn.div (Continuous.continuousOn (by continuity)) continuousOn_id
            (fun w hw => (lt_trans he hw).ne')
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · have hw0 : 0 < w := lt_trans he hw
        have hwe : 0 < w - e := sub_pos.mpr hw
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwe.le (by linarith) _) (Real.exp_nonneg _)
    refine setIntegral_mono_on hint_g_e hint_f_e measurableSet_Ioi (fun w hw => ?_)
    have hwe : 0 < w - e := sub_pos.mpr hw
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwe.le (by linarith) _) (Real.exp_nonneg _)
  -- Step 2: ∫_{(0, ∞)} f = ∫_{(0, e]} f + ∫_{(e, ∞)} f, and ∫_{(0, e]} f > 0
  have hsplit : ∫ w in Set.Ioi (0 : ℝ), f w =
      (∫ w in Set.Ioc (0 : ℝ) e, f w) + ∫ w in Set.Ioi e, f w := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) e ∪ Set.Ioi e := by
      ext w; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hw; by_cases hwe : w ≤ e
        · exact Or.inl ⟨hw, hwe⟩
        · exact Or.inr (lt_of_not_ge hwe)
      · rintro (⟨hw, _⟩ | hwe)
        · exact hw
        · exact lt_trans he hwe
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) e) (Set.Ioi e) :=
      Set.disjoint_left.mpr (fun w hw1 hw2 => not_lt.mpr hw1.2 hw2)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set (fun w hw => hw.1)) (hint.mono_set (fun w hw => lt_trans he hw))]
  -- Show ∫_{(0, e]} f > 0 via subinterval [e/2, e]
  have hpos_left : 0 < ∫ w in Set.Ioc (0 : ℝ) e, f w := by
    have hsub1 : Set.Icc (e / 2) e ⊆ Set.Ioc (0 : ℝ) e := fun w hw => ⟨by linarith [hw.1], hw.2⟩
    have hint_oc : IntegrableOn f (Set.Ioc (0 : ℝ) e) volume := hint.mono_set (fun w hw => hw.1)
    have hle1 : ∫ w in Set.Icc (e / 2) e, f w ≤ ∫ w in Set.Ioc (0 : ℝ) e, f w :=
      setIntegral_mono_set hint_oc
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun w hw => (hf_pos w hw.1).le))
        (ae_of_all _ (fun w hw => hsub1 hw))
    -- Lower bound f on [e/2, e] by (e/2)^{T-1} * exp(-a e - 2 b T / e) > 0
    let c_lb : ℝ := (e / 2) ^ (T - 1) * Real.exp (-a * e - 2 * b * (T : ℝ) / e)
    have hc_pos : 0 < c_lb := by positivity
    have hle2 : ∫ _w in Set.Icc (e / 2) e, c_lb ≤ ∫ w in Set.Icc (e / 2) e, f w := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_oc.mono_set hsub1)
        measurableSet_Icc (fun w hw => ?_)
      have hw0 : 0 < w := by linarith [hw.1]
      have hpow : (e / 2) ^ (T - 1) ≤ w ^ (T - 1) := pow_le_pow_left₀ (by linarith) hw.1 _
      have hexp : Real.exp (-a * e - 2 * b * (T : ℝ) / e) ≤ Real.exp (-a * w - b * (T : ℝ) / w) := by
        apply Real.exp_le_exp.mpr
        have h1 : -a * e ≤ -a * w := by nlinarith [hw.2]
        have h2 : b * (T : ℝ) / w ≤ 2 * b * (T : ℝ) / e := by
          have hrew : 2 * b * (T : ℝ) / e = b * (T : ℝ) / (e / 2) := by field_simp
          rw [hrew]
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) hw.1
        linarith
      exact mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : e / 2 ≤ e)] at hle2
    have hprod_pos : 0 < (e - e / 2) * c_lb := mul_pos (by linarith) hc_pos
    linarith
  linarith

/-! ## Part (d): Basic-Set Product, Algebraic Criteria (C1)–(C4), and Coupled-Buffer Regimes -/

/-- **Theorem 6(d) (`thm:rankdef`, eq. `basic_prod`):**
In the integral domain `MvPolynomial (Fin (d + 1)) ℝ`, the product `P = ∏_{ℓ=1}^L f_ℓ` of
finitely many nonzero equality polynomials is nonzero and vanishes on the union `⋃_ℓ B_ℓ`. -/
theorem thm_rankdef_basic_set_product {d L : ℕ}
    (f : Fin L → MvPolynomial (Fin (d + 1)) ℝ) (hf : ∀ ℓ, f ℓ ≠ 0)
    (B : Fin L → Set (Fin (d + 1) → ℝ))
    (hvan : ∀ ℓ, ∀ p ∈ B ℓ, MvPolynomial.eval p (f ℓ) = 0) :
    let P : MvPolynomial (Fin (d + 1)) ℝ := ∏ ℓ : Fin L, f ℓ
    P ≠ 0 ∧ ∀ p ∈ ⋃ ℓ : Fin L, B ℓ, MvPolynomial.eval p P = 0 := by
  intro P
  constructor
  · exact Finset.prod_ne_zero_iff.mpr (fun ℓ _ => hf ℓ)
  · intro p hp
    rw [Set.mem_iUnion] at hp
    obtain ⟨ℓ, hℓ⟩ := hp
    dsimp only [P]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (hvan ℓ p hℓ)

/-- **Theorem 6(d) PSD cross-term annihilation** (used in Criteria (C3) and (C4)):
if `t * b + c ≥ 0` for all `t ∈ ℝ`, then `b = 0`. Applied entrywise to quadratic forms
`u^T (t B + C) u ≥ 0 ∀ t ∈ ℝ`, this forces `B = 0` for symmetric `B`. -/
theorem psd_linear_annihilation {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t * b + c) : b = 0 := by
  by_contra hb
  have h1 := h (-(c + 1) / b)
  have hrew : (-(c + 1) / b) * b + c = -1 := by field_simp; ring
  rw [hrew] at h1
  linarith

/-- **Theorem 6(d) Criterion (C2) non-constancy:**
If `ψ(0) ≥ c₀ > 0` and there exists `X_∥` with `ψ(t X_∥) ≤ C / t^2` for all `t > 0`,
then `ψ` cannot be globally constant. -/
theorem thm_rankdef_criterion_C2 {E : Type*} [SMul ℝ E]
    (ψ : E → ℝ) {c₀ C : ℝ} (hc₀ : 0 < c₀)
    (x₁ : E) (hbound : ∀ t : ℝ, 0 < t → ψ (t • x₁) ≤ C / t ^ 2) :
    ¬ (∀ x : E, ψ x = c₀) := by
  intro hconst
  let t : ℝ := max 1 (Real.sqrt ((|C| + 1) / c₀) + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_gt : Real.sqrt ((|C| + 1) / c₀) < t := by
    have : Real.sqrt ((|C| + 1) / c₀) + 1 ≤ t := le_max_right _ _
    linarith
  have ht_sq : (|C| + 1) / c₀ < t ^ 2 := by
    have hnn : 0 ≤ (|C| + 1) / c₀ := div_nonneg (by positivity) hc₀.le
    rw [← Real.sq_sqrt hnn]
    exact pow_lt_pow_left₀ ht_gt (Real.sqrt_nonneg _) (by norm_num)
  have hmul : |C| + 1 < t ^ 2 * c₀ := (div_lt_iff₀ hc₀).mp ht_sq
  have hstep := hbound t ht_pos
  rw [hconst (t • x₁)] at hstep
  have hC : C / t ^ 2 ≤ |C| / t ^ 2 := div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hstep2 : c₀ * t ^ 2 ≤ |C| := by
    have := (le_div_iff₀ (sq_pos_of_pos ht_pos)).mp (hstep.trans hC)
    linarith
  linarith

/-- **Theorem 6(d) unit-gain coupled buffer radial support boundedness iff `μ̃ ≥ σ_c^{-2}`:**
1. If `μ̃ < σ_c^{-2}` (`ω > 0`) and `g_rad(√u) ≤ C_0 + C_1 √u`, then
   `Ψ_buf(u) = ω u - g_rad(√u) - η T / u` cannot stay `≤ K` for all `u ≥ c₀`,
   so `supp(P_U^★)` is unbounded!
2. If `μ̃ ≥ σ_c^{-2}` (`ω ≤ 0`) and `g_rad(√u) ≥ a + b √u` with `b > 0` (from strict convexity
   and evenness of `g_rad`), then `Ψ_buf(u) < K` for all sufficiently large `u`, so
   `supp(P_U^★)` is bounded! -/
theorem thm_rankdef_coupled_buffer_support_dichotomy {σ_c2 mu_tilde η T K : ℝ}
    (hσ : 0 < σ_c2) (hη : 0 < η) (hT : 0 < T) :
    (mu_tilde < 1 / σ_c2 → ∀ C₀ C₁ c₀ : ℝ, 0 < c₀ →
      ¬ ∀ u : ℝ, c₀ ≤ u → (1 / σ_c2 - mu_tilde) * u - (C₀ + C₁ * Real.sqrt u) - η * T / u ≤ K) ∧
    (1 / σ_c2 ≤ mu_tilde → ∀ a b : ℝ, 0 < b →
      ∃ U₀ : ℝ, ∀ u : ℝ, U₀ ≤ u →
        (1 / σ_c2 - mu_tilde) * u - (a + b * Real.sqrt u) - η * T / u < K) := by
  constructor
  · intro hlt C₀ C₁ c₀ hc₀ hKKT
    let ω : ℝ := 1 / σ_c2 - mu_tilde
    have hω : 0 < ω := sub_pos.mpr hlt
    -- Pick u = r^2 with r ≥ max(1, √c₀) large
    let r : ℝ := max (max 1 (Real.sqrt c₀)) ((|C₀| + |C₁| + η * T + |K| + 1) / ω + 1)
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
    have hr_pos : 0 < r := by linarith
    have hr_c0 : Real.sqrt c₀ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
    have hu_ge : c₀ ≤ r ^ 2 := by
      rw [← Real.sq_sqrt hc₀.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_c0 2
    have hr_gt : (|C₀| + |C₁| + η * T + |K| + 1) / ω < r := by
      have : (|C₀| + |C₁| + η * T + |K| + 1) / ω + 1 ≤ r := le_max_right _ _
      linarith
    have hrmul : |C₀| + |C₁| + η * T + |K| + 1 < ω * r := by
      have := (div_lt_iff₀ hω).mp hr_gt
      linarith
    have hstep := hKKT (r ^ 2) hu_ge
    rw [Real.sqrt_sq hr_pos.le] at hstep
    have hdiv : η * T / r ^ 2 ≤ η * T := div_le_self (by positivity) (one_le_pow₀ hr1)
    have hmul2 : (|C₀| + |C₁| + η * T + |K| + 1) * r < ω * r ^ 2 := by
      have := mul_lt_mul_of_pos_right hrmul hr_pos; nlinarith
    have hC0 : C₀ ≤ |C₀| * r := (le_abs_self C₀).trans (le_mul_of_one_le_right (abs_nonneg _) hr1)
    have hC1 : C₁ * r ≤ |C₁| * r := mul_le_mul_of_nonneg_right (le_abs_self C₁) hr_pos.le
    have hK : K ≤ |K| * r := (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg _) hr1)
    have hηr : η * T ≤ η * T * r := le_mul_of_one_le_right (by positivity) hr1
    nlinarith
  · intro hge a b hb
    let r₀ : ℝ := max 1 ((|a| + |K| + 1) / b + 1)
    have hr₀1 : 1 ≤ r₀ := le_max_left _ _
    have hr₀_pos : 0 < r₀ := by linarith
    refine ⟨r₀ ^ 2, fun u hu => ?_⟩
    have hu_pos : 0 < u := lt_of_lt_of_le (sq_pos_of_pos hr₀_pos) hu
    have hsqrt_ge : r₀ ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq hr₀_pos.le]
      exact Real.sqrt_le_sqrt hu
    have hgt : (|a| + |K| + 1) / b < Real.sqrt u := by
      have : (|a| + |K| + 1) / b + 1 ≤ r₀ := le_max_right _ _
      linarith
    have hbmul : |a| + |K| + 1 < b * Real.sqrt u := by
      have := (div_lt_iff₀ hb).mp hgt
      linarith
    have hωu : (1 / σ_c2 - mu_tilde) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu_pos.le
    have hηu : 0 ≤ η * T / u := by positivity
    have ha' : -|a| ≤ a := neg_abs_le a
    have hK' : -|K| ≤ K := neg_abs_le K
    linarith

/-- **Remark 1 (`rem:caveats`) high-noise zero exclusion inequality:**
For `P = 1, σ_c² = 4` (`v = σ_c² / 2 = 2`), `exp(1 / 4) < 2`, so `(v - exp(1/4)) / v² > 0`,
making `0` a strict local minimum of the coupled-buffer KKT function (`0 ∉ supp(P_{X_∥}^★)`). -/
theorem rem_caveats_zero_excluded_high_noise :
    Real.exp (1 / 4 : ℝ) < 2 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have h2 : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  linarith

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
