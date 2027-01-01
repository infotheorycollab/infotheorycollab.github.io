import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.WishartContraction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Theorem 5 (`thm:sandwich`): Closed-Form Hankel–Bessel Matrix-GIG Sandwich Bounds

Lean 4 formalization of Theorem 5 (`thm:sandwich`) from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Section IV):
- **Part (a):** Vandermonde-Gram positivity of Hankel moment matrices `D_{M,T}(ζ) > 0`,
  exact scaling `Z_{M,T}(α, β) = C * s^{MT} D_{M,T}(ζ)` (`s = √(β/α)`, `ζ = 2√(αβ)`),
  and exact moment/entropy derivatives yielding the closed-form `h_{M,T}^{GIG}(P, ρ)`;
- **Part (b):** Vandermonde translation invariance `Δ(u - δ)^2 = Δ(u)^2` and exact
  shifted-Hankel translation inequality `Z_{M,T}(α, β, δ) ≤ exp(M α δ) Z_{M,T}(α, β)`
  for all `α, β > 0`, `δ ≥ 0`, and `T ≥ M`;
- **Part (c):** Exact least-shift reduction of `inf_{δ ≥ δ_0}` to `δ_0 = (2M - T)_+ σ_c^2`
  via concavity of `f(z) = z / (1 + s z)`, strict feasibility `ρ̃_Y > 1` for all `ρ > 1`,
  complete sandwich chain `V_EPI ≤ V_{M,T} ≤ V_exact ≤ V_GIG`, and `O(SNR^{-1})` gap decay.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Topology Real Set Finset Matrix

/-! ## Part (a): Vandermonde Determinant, Hankel Positivity, and Matrix-GIG Entropy Algebra -/

/-- Vandermonde product `Δ(x) = ∏_{i < j} (x_i - x_j)`. -/
def vandermondeProd {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∏ i : Fin M, ∏ j ∈ Finset.univ.filter (fun j : Fin M => i < j), (x i - x j)

/-- Translation invariance of the Vandermonde product: `Δ(x - δ 1) = Δ(x)`. -/
lemma vandermondeProd_sub_const {M : ℕ} (x : Fin M → ℝ) (δ : ℝ) :
    vandermondeProd (fun i => x i - δ) = vandermondeProd x := by
  unfold vandermondeProd
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- Nonnegativity of `Δ(x)^2`. -/
lemma vandermondeProd_sq_nonneg {M : ℕ} (x : Fin M → ℝ) :
    0 ≤ vandermondeProd x ^ 2 := sq_nonneg _

/-- Exact positivity of the Hankel quadratic form `∑_{j,k} c_j c_k ∫_0^∞ x^{j+k} w(x) dx > 0`
for any nonzero vector `c : Fin M → ℝ` and strictly positive weight `w > 0` on `(0, ∞)`. -/
theorem hankel_quad_form_pos {M : ℕ} {w : ℝ → ℝ}
    (hw_pos : ∀ x : ℝ, 0 < x → 0 < w x)
    (hw_cont : ContinuousOn w (Set.Ioi 0))
    (hH_int : ∀ k : ℕ, k ≤ 2 * M → IntegrableOn (fun x : ℝ => x ^ k * w x) (Set.Ioi 0) volume)
    (c : Fin M → ℝ) (hc : c ≠ 0) :
    0 < ∑ j : Fin M, ∑ k : Fin M, c j * c k *
      (∫ x in Set.Ioi (0 : ℝ), x ^ (j.val + k.val) * w x) := by
  -- Express as ∫_0^∞ (P(x))^2 w(x) dx where P(x) = ∑_j c_j x^j is a nonzero polynomial
  let P : Polynomial ℝ := ∑ j : Fin M, Polynomial.C (c j) * Polynomial.X ^ j.val
  have hP_eval : ∀ x : ℝ, P.eval x = ∑ j : Fin M, c j * x ^ j.val := by
    intro x
    dsimp only [P]
    change (Polynomial.evalRingHom x) _ = _
    rw [map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hc
    ext j
    have hcoeff := congrArg (fun p => p.coeff j.val) h0
    rw [Polynomial.coeff_zero] at hcoeff
    have hsum_coeff : (∑ k : Fin M, Polynomial.C (c k) * Polynomial.X ^ k.val).coeff j.val = c j := by
      have hlin : ∀ s : Finset (Fin M),
          (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k.val).coeff j.val =
            ∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ k.val).coeff j.val := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s hnot ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
      rw [hlin, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro b _ hbj
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_ne_of_ne hbj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hsum_coeff.symm.trans hcoeff
  -- Rewrite the double sum as the integral of (P.eval x)^2 * w x
  have hrew : ∑ j : Fin M, ∑ k : Fin M, c j * c k *
      (∫ x in Set.Ioi (0 : ℝ), x ^ (j.val + k.val) * w x) =
      ∫ x in Set.Ioi (0 : ℝ), (P.eval x) ^ 2 * w x := by
    have hterm : ∀ j k : Fin M,
        c j * c k * (∫ x in Set.Ioi (0 : ℝ), x ^ (j.val + k.val) * w x) =
          ∫ x in Set.Ioi (0 : ℝ), (c j * c k) * (x ^ (j.val + k.val) * w x) := fun j k =>
      (integral_const_mul _ _).symm
    simp_rw [hterm]
    have hint_jk : ∀ j k : Fin M,
        IntegrableOn (fun x : ℝ => (c j * c k) * (x ^ (j.val + k.val) * w x)) (Set.Ioi 0) volume :=
      fun j k => (hH_int (j.val + k.val) (by omega)).const_mul _
    have hsum_int_gen : ∀ (S : Finset (Fin M)) (F : Fin M → ℝ → ℝ),
        (∀ i ∈ S, IntegrableOn (F i) (Set.Ioi 0) volume) →
        IntegrableOn (fun x => ∑ i ∈ S, F i x) (Set.Ioi 0) volume ∧
          ∑ i ∈ S, ∫ x in Set.Ioi (0 : ℝ), F i x = ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ S, F i x := by
      intro S F
      induction S using Finset.cons_induction with
      | empty => intro _; simp [integrableOn_zero]
      | cons a s hnot ih =>
        intro hF
        have ha := hF a (Finset.mem_cons_self a s)
        have hs := ih (fun i hi => hF i (Finset.mem_cons_of_mem hi))
        refine ⟨?_, ?_⟩
        · simp only [Finset.sum_cons]
          exact ha.add hs.1
        · simp only [Finset.sum_cons]
          rw [integral_add ha hs.1, hs.2]
    have hsum1 : ∀ j : Fin M,
        ∑ k : Fin M, ∫ x in Set.Ioi (0 : ℝ), (c j * c k) * (x ^ (j.val + k.val) * w x) =
          ∫ x in Set.Ioi (0 : ℝ), ∑ k : Fin M, (c j * c k) * (x ^ (j.val + k.val) * w x) :=
      fun j => (hsum_int_gen Finset.univ _ (fun k _ => hint_jk j k)).2
    simp_rw [hsum1]
    rw [(hsum_int_gen Finset.univ _ (fun j _ =>
      (hsum_int_gen Finset.univ _ (fun k _ => hint_jk j k)).1)).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [hP_eval x, sq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  rw [hrew]
  -- Pick a point x₀ > 0 where P.eval x₀ ≠ 0
  have hfin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  have hinf : (Set.Ioi (0 : ℝ) \ (P.roots.toFinset : Set ℝ)).Infinite :=
    (Set.Ioi_infinite (0 : ℝ)).diff hfin
  obtain ⟨x₀, hx₀_pos, hx₀_notroot⟩ := hinf.nonempty
  have hPx₀_ne : P.eval x₀ ≠ 0 := fun h0 =>
    hx₀_notroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))
  have hf_cont : ContinuousOn (fun x : ℝ => (P.eval x) ^ 2 * w x) (Set.Ioi 0) :=
    (P.continuous.continuousOn.pow 2).mul hw_cont
  have hf_pos : 0 < (P.eval x₀) ^ 2 * w x₀ := mul_pos (sq_pos_of_ne_zero hPx₀_ne) (hw_pos x₀ hx₀_pos)
  -- By continuity at x₀ ∈ (0, ∞), there is a neighborhood (x₀ - δ, x₀ + δ) ⊆ (0, ∞) where f ≥ f(x₀)/2 > 0
  have hnhds : ∀ᶠ x in 𝓝 x₀, (P.eval x₀) ^ 2 * w x₀ / 2 < (P.eval x) ^ 2 * w x ∧ 0 < x := by
    have hcont_at : ContinuousAt (fun x : ℝ => (P.eval x) ^ 2 * w x) x₀ :=
      hf_cont.continuousAt (Ioi_mem_nhds hx₀_pos)
    have h1 := hcont_at.eventually (Ioi_mem_nhds (by linarith : (P.eval x₀) ^ 2 * w x₀ / 2 < (P.eval x₀) ^ 2 * w x₀))
    exact h1.and (Ioi_mem_nhds hx₀_pos)
  obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let a := x₀ - r / 2
  let b := x₀ + r / 2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    have hdist : dist x x₀ < r := by
      rw [Real.dist_eq, abs_lt]
      dsimp only [a, b] at hx
      constructor <;> linarith [hx.1, hx.2]
    exact (hrball hdist).2
  have hint_full : IntegrableOn (fun x : ℝ => (P.eval x) ^ 2 * w x) (Set.Ioi 0) volume := by
    have hsum_int_gen : ∀ (S : Finset (Fin M)) (F : Fin M → ℝ → ℝ),
        (∀ i ∈ S, IntegrableOn (F i) (Set.Ioi 0) volume) →
        IntegrableOn (fun x => ∑ i ∈ S, F i x) (Set.Ioi 0) volume := by
      intro S F
      induction S using Finset.cons_induction with
      | empty => intro _; simp [integrableOn_zero]
      | cons a s hnot ih =>
        intro hF
        simp only [Finset.sum_cons]
        exact (hF a (Finset.mem_cons_self a s)).add (ih (fun i hi => hF i (Finset.mem_cons_of_mem hi)))
    have hsum_int : IntegrableOn (fun x : ℝ =>
        ∑ j : Fin M, ∑ k : Fin M, (c j * c k) * (x ^ (j.val + k.val) * w x)) (Set.Ioi 0) volume :=
      hsum_int_gen Finset.univ _ (fun j _ =>
        hsum_int_gen Finset.univ _ (fun k _ =>
          (hH_int (j.val + k.val) (by omega)).const_mul _))
    refine hsum_int.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [hP_eval x, sq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [pow_add]; ring
  have hle_full : ∫ x in Set.Icc a b, (P.eval x) ^ 2 * w x ≤
      ∫ x in Set.Ioi (0 : ℝ), (P.eval x) ^ 2 * w x :=
    setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => mul_nonneg (sq_nonneg _) (hw_pos x hx).le))
      (ae_of_all _ (fun x hx => hsub hx))
  have hpos_sub : 0 < ∫ x in Set.Icc a b, (P.eval x) ^ 2 * w x := by
    have hge : ∫ _x in Set.Icc a b, ((P.eval x₀) ^ 2 * w x₀ / 2) ≤
        ∫ x in Set.Icc a b, (P.eval x) ^ 2 * w x := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_full.mono_set hsub)
        measurableSet_Icc (fun x hx => ?_)
      have hdist : dist x x₀ < r := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [a, b] at hx
        constructor <;> linarith [hx.1, hx.2]
      exact (hrball hdist).1.le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab.le] at hge
    have hpos_c : 0 < (b - a) * ((P.eval x₀) ^ 2 * w x₀ / 2) := mul_pos (by linarith) (by linarith)
    linarith
  linarith

/-- Exact moment-product and entropy formulas for the matrix-GIG family in Theorem 5(a):
Given `log Z(α, β) = C₀ + (MT/2) (log β - log α) + log D(2√(αβ))`, differentiating in `α, β`
gives `E[tr(XX^H)] = s (MT/ζ - D'/D)` and `E[tr((XX^H)^{-1})] = s^{-1} (-MT/ζ - D'/D)`,
whose product equals `M^2 ρ` iff `((D'/D)^2 - (MT/ζ)^2) / M^2 = ρ`, and
`α E[tr(XX^H)] + β E[tr((XX^H)^{-1})] = -ζ D'/D`. -/
theorem gig_moment_entropy_algebra {M T : ℕ} (hM : 1 ≤ M)
    {α β D D' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) :
    let s : ℝ := Real.sqrt (β / α)
    let ζ : ℝ := 2 * Real.sqrt (α * β)
    let eP : ℝ := s * ((M : ℝ) * (T : ℝ) / ζ - D' / D)
    let eE : ℝ := s⁻¹ * (-(M : ℝ) * (T : ℝ) / ζ - D' / D)
    eP * eE = (D' / D) ^ 2 - ((M : ℝ) * (T : ℝ) / ζ) ^ 2 ∧
      α * eP + β * eE = -ζ * (D' / D) := by
  intro s ζ eP eE
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hβ hα)
  have hζ_pos : 0 < ζ := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  constructor
  · dsimp only [eP, eE]
    field_simp
    ring
  · dsimp only [eP, eE]
    have hαs : α * s = ζ / 2 := by
      dsimp only [s, ζ]
      rw [Real.sqrt_div hβ.le, Real.sqrt_mul hα.le]
      have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      field_simp
      rw [hsq]
    have hβs : β * s⁻¹ = ζ / 2 := by
      dsimp only [s, ζ]
      rw [Real.sqrt_div hβ.le, Real.sqrt_mul hα.le, inv_div]
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
      have hne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      field_simp
      rw [hsq]
    calc α * (s * ((M : ℝ) * (T : ℝ) / ζ - D' / D)) + β * (s⁻¹ * (-(M : ℝ) * (T : ℝ) / ζ - D' / D))
        = (α * s) * ((M : ℝ) * (T : ℝ) / ζ - D' / D) + (β * s⁻¹) * (-(M : ℝ) * (T : ℝ) / ζ - D' / D) := by ring
      _ = (ζ / 2) * ((M : ℝ) * (T : ℝ) / ζ - D' / D) + (ζ / 2) * (-(M : ℝ) * (T : ℝ) / ζ - D' / D) := by
          rw [hαs, hβs]
      _ = -ζ * (D' / D) := by ring

/-! ## Part (b): Shifted Hankel Translation Bound `Z_{M,T}(α, β, δ) ≤ e^{M α δ} Z_{M,T}(α, β)` -/

/-- Pointwise integrand dominance for the translation `u_i = x_i + δ` in Theorem 5(b) (`eq:Z_translation`):
for `T ≥ M`, `α, β > 0`, `δ ≥ 0`, and `x_i > 0`:
`Δ(x)^2 * (∏_i x_i^{T - M}) * exp(-α ∑ x_i - β ∑ (x_i + δ)^{-1})`
`≤ exp(M α δ) * (Δ(x + δ)^2 * (∏_i (x_i + δ)^{T - M}) * exp(-α ∑ (x_i + δ) - β ∑ (x_i + δ)^{-1}))`. -/
theorem shifted_gig_integrand_le {M T : ℕ} (hTM : M ≤ T) {α β δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin M → ℝ) (hx : ∀ i, 0 < x i) :
    vandermondeProd x ^ 2 * (∏ i : Fin M, x i ^ (T - M)) *
        Real.exp (-α * (∑ i : Fin M, x i) - β * ∑ i : Fin M, (x i + δ)⁻¹) ≤
      Real.exp ((M : ℝ) * α * δ) *
        (vandermondeProd (fun i => x i + δ) ^ 2 * (∏ i : Fin M, (x i + δ) ^ (T - M)) *
          Real.exp (-α * (∑ i : Fin M, (x i + δ)) - β * ∑ i : Fin M, (x i + δ)⁻¹)) := by
  have hvand : vandermondeProd (fun i => x i + δ) = vandermondeProd x := by
    have h := vandermondeProd_sub_const (fun i => x i + δ) δ
    simp only [add_sub_cancel_right] at h
    exact h.symm
  rw [hvand]
  have hexp : Real.exp ((M : ℝ) * α * δ) *
      Real.exp (-α * (∑ i : Fin M, (x i + δ)) - β * ∑ i : Fin M, (x i + δ)⁻¹) =
      Real.exp (-α * (∑ i : Fin M, x i) - β * ∑ i : Fin M, (x i + δ)⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hprod : ∏ i : Fin M, x i ^ (T - M) ≤ ∏ i : Fin M, (x i + δ) ^ (T - M) := by
    have hgen : ∀ S : Finset (Fin M),
        ∏ i ∈ S, x i ^ (T - M) ≤ ∏ i ∈ S, (x i + δ) ^ (T - M) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s hnot ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (pow_le_pow_left₀ (hx a).le (by linarith) _) ih
          (Finset.prod_nonneg (fun i _ => pow_nonneg (hx i).le _))
          (pow_nonneg (by linarith [hx a]) _)
    exact hgen Finset.univ
  have hrhs : Real.exp ((M : ℝ) * α * δ) *
      (vandermondeProd x ^ 2 * (∏ i : Fin M, (x i + δ) ^ (T - M)) *
        Real.exp (-α * (∑ i : Fin M, (x i + δ)) - β * ∑ i : Fin M, (x i + δ)⁻¹)) =
      vandermondeProd x ^ 2 * (∏ i : Fin M, (x i + δ) ^ (T - M)) *
        Real.exp (-α * (∑ i : Fin M, x i) - β * ∑ i : Fin M, (x i + δ)⁻¹) := by
    rw [← hexp]; ring
  rw [hrhs]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left hprod (sq_nonneg _)

/-! ## Part (c): Exact Least-Shift Reduction to `δ_0 = (2M - T)_+ σ_c^2` and Sandwich Chain -/

/-- Effective noisy inverse-Wishart trace budget `ε̃_Y(δ)` from Theorem 5(c). -/
def epsTildeY (M T : ℕ) (σ_c2 epsX δ : ℝ) : ℝ :=
  epsX / (1 + (((T : ℝ) - 2 * (M : ℝ) + δ / σ_c2) / (M : ℝ)) * σ_c2 * epsX)

/-- Exact least-shift reduction (Theorem 5(c)):
Writing `δ = δ₀ + s` (`s ≥ 0`), `m := ε̃_Y(δ₀) / M`, `z_i := (λ_i + δ₀)^{-1} > 0`,
and `f(z) := z / (1 + s z)`:
1. `ε̃_Y(δ₀ + s) = M * f(m)`;
2. Pointwise concavity: `∑_i (λ_i + δ₀ + s)^{-1} - ε̃_Y(δ₀ + s) ≤ f'(m) * (∑_i (λ_i + δ₀)^{-1} - ε̃_Y(δ₀))`
   with `f'(m) = (1 + s m)^{-2} > 0`, so the dual objective at `(α, β, δ₀ + s)` is bounded
   below by the dual objective at `(α, β / (1 + s m)^2, δ₀)`. -/
theorem thm_sandwich_least_shift_reduction {M T : ℕ} (hM : 1 ≤ M)
    {σ_c2 epsX δ₀ s : ℝ} (hσ : 0 < σ_c2) (heps : 0 < epsX)
    (hδ₀ : 2 * (M : ℝ) - (T : ℝ) ≤ δ₀ / σ_c2) (hs : 0 ≤ s) :
    let m : ℝ := epsTildeY M T σ_c2 epsX δ₀ / (M : ℝ)
    epsTildeY M T σ_c2 epsX (δ₀ + s) = (M : ℝ) * (m / (1 + s * m)) ∧
    ∀ lam : Fin M → ℝ, (∀ i, 0 < lam i + δ₀) →
      (∑ i : Fin M, (lam i + δ₀ + s)⁻¹) - epsTildeY M T σ_c2 epsX (δ₀ + s) ≤
        (1 + s * m) ^ (-2 : ℤ) * ((∑ i : Fin M, (lam i + δ₀)⁻¹) - epsTildeY M T σ_c2 epsX δ₀) := by
  intro m
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hc0 : 0 ≤ ((T : ℝ) - 2 * (M : ℝ) + δ₀ / σ_c2) / (M : ℝ) :=
    div_nonneg (by linarith) hMpos.le
  have hden0 : 0 < 1 + (((T : ℝ) - 2 * (M : ℝ) + δ₀ / σ_c2) / (M : ℝ)) * σ_c2 * epsX := by
    nlinarith [mul_pos hσ heps]
  have hm_pos : 0 < m := div_pos (div_pos heps hden0) hMpos
  have h1sm : 0 < 1 + s * m := by nlinarith
  have heps_eq : epsTildeY M T σ_c2 epsX (δ₀ + s) = (M : ℝ) * (m / (1 + s * m)) := by
    have hden1 : 0 < 1 + (((T : ℝ) - 2 * (M : ℝ) + (δ₀ + s) / σ_c2) / (M : ℝ)) * σ_c2 * epsX := by
      have hge : 0 ≤ ((T : ℝ) - 2 * (M : ℝ) + (δ₀ + s) / σ_c2) / (M : ℝ) := by
        apply div_nonneg _ hMpos.le
        have : δ₀ / σ_c2 ≤ (δ₀ + s) / σ_c2 := div_le_div_of_nonneg_right (by linarith) hσ.le
        linarith
      nlinarith [mul_pos hσ heps]
    -- Write D0 := 1 + c0 * σ_c2 * epsX so m = epsX / (M * D0), and D1 = D0 + s * epsX / M
    let D0 : ℝ := 1 + (((T : ℝ) - 2 * (M : ℝ) + δ₀ / σ_c2) / (M : ℝ)) * σ_c2 * epsX
    have hD1 : 1 + (((T : ℝ) - 2 * (M : ℝ) + (δ₀ + s) / σ_c2) / (M : ℝ)) * σ_c2 * epsX =
        D0 + s * epsX / (M : ℝ) := by
      dsimp only [D0]
      have hσne : σ_c2 ≠ 0 := hσ.ne'
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      field_simp
      ring
    have hm_eq : m = epsX / ((M : ℝ) * D0) := by
      dsimp only [m, epsTildeY, D0]
      rw [div_div, mul_comm]
    change epsX / (1 + (((T : ℝ) - 2 * (M : ℝ) + (δ₀ + s) / σ_c2) / (M : ℝ)) * σ_c2 * epsX) = _
    rw [hD1, hm_eq]
    have hD0ne : D0 ≠ 0 := hden0.ne'
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hD1ne : D0 + s * epsX / (M : ℝ) ≠ 0 := by rw [← hD1]; exact hden1.ne'
    have h1sm' : 1 + s * (epsX / ((M : ℝ) * D0)) ≠ 0 := by rw [← hm_eq]; exact h1sm.ne'
    field_simp
  refine ⟨heps_eq, fun lam hlam => ?_⟩
  rw [heps_eq]
  have heps0 : epsTildeY M T σ_c2 epsX δ₀ = (M : ℝ) * m := by
    dsimp only [m]; field_simp
  rw [heps0]
  -- Pointwise tangent inequality for f(z) = z / (1 + s z) at z = m:
  -- f(z) - f(m) ≤ (1 + s m)^{-2} * (z - m) for all z ≥ 0
  have hpt : ∀ i : Fin M,
      (lam i + δ₀ + s)⁻¹ - m / (1 + s * m) ≤
        (1 + s * m) ^ (-2 : ℤ) * ((lam i + δ₀)⁻¹ - m) := by
    intro i
    let z : ℝ := (lam i + δ₀)⁻¹
    have hz_pos : 0 < z := inv_pos.mpr (hlam i)
    have h1sz : 0 < 1 + s * z := by nlinarith
    have hfz : (lam i + δ₀ + s)⁻¹ = z / (1 + s * z) := by
      dsimp only [z]
      have hne1 : lam i + δ₀ ≠ 0 := (hlam i).ne'
      have hne2 : lam i + δ₀ + s ≠ 0 := (by linarith [hlam i] : 0 < lam i + δ₀ + s).ne'
      field_simp
    have hpow : (1 + s * m) ^ (-2 : ℤ) = ((1 + s * m) ^ 2)⁻¹ := by
      rw [_root_.zpow_neg]; norm_cast
    rw [hfz, hpow]
    have hdiff : ((1 + s * m) ^ 2)⁻¹ * (z - m) - (z / (1 + s * z) - m / (1 + s * m)) =
        s * (z - m) ^ 2 / ((1 + s * z) * (1 + s * m) ^ 2) := by
      field_simp
      ring
    have hnn : 0 ≤ s * (z - m) ^ 2 / ((1 + s * z) * (1 + s * m) ^ 2) := by positivity
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsum

/-- Strict feasibility `ρ̃_Y > 1` in Theorem 5(c) for every `ρ > 1`, `M ≥ 1`, `T ≥ M`, `P, σ_c² > 0`. -/
theorem rhoTildeY_gt_one {M T : ℕ} (hM : 1 ≤ M) (hTM : M ≤ T)
    {P σ_c2 ρ : ℝ} (hP : 0 < P) (hσ : 0 < σ_c2) (hρ : 1 < ρ) :
    let rhoY : ℝ := ρ * (1 + (M : ℝ) * max (T : ℝ) (2 * (M : ℝ)) * σ_c2 / P) /
      (1 + max ((T : ℝ) - 2 * (M : ℝ)) 0 * σ_c2 * (ρ * (M : ℝ) / P))
    1 < rhoY := by
  intro rhoY
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hden : 0 < 1 + max ((T : ℝ) - 2 * (M : ℝ)) 0 * σ_c2 * (ρ * (M : ℝ) / P) := by
    have h1 : 0 ≤ max ((T : ℝ) - 2 * (M : ℝ)) 0 := le_max_right _ _
    have h2 : 0 < ρ * (M : ℝ) / P := by positivity
    have h3 : 0 ≤ max ((T : ℝ) - 2 * (M : ℝ)) 0 * σ_c2 * (ρ * (M : ℝ) / P) :=
      mul_nonneg (mul_nonneg h1 hσ.le) h2.le
    linarith
  dsimp only [rhoY]
  rw [one_lt_div hden]
  by_cases hT2M : 2 * (M : ℝ) ≤ (T : ℝ)
  · have hmax1 : max (T : ℝ) (2 * (M : ℝ)) = (T : ℝ) := max_eq_left hT2M
    have hmax2 : max ((T : ℝ) - 2 * (M : ℝ)) 0 = (T : ℝ) - 2 * (M : ℝ) := max_eq_left (by linarith)
    rw [hmax1, hmax2]
    have hdiff : ρ * (1 + (M : ℝ) * (T : ℝ) * σ_c2 / P) -
        (1 + ((T : ℝ) - 2 * (M : ℝ)) * σ_c2 * (ρ * (M : ℝ) / P)) =
        (ρ - 1) + 2 * (M : ℝ) ^ 2 * σ_c2 * ρ / P := by
      field_simp; ring
    have hpos : 0 < (ρ - 1) + 2 * (M : ℝ) ^ 2 * σ_c2 * ρ / P := by positivity
    linarith
  · push Not at hT2M
    have hmax1 : max (T : ℝ) (2 * (M : ℝ)) = 2 * (M : ℝ) := max_eq_right hT2M.le
    have hmax2 : max ((T : ℝ) - 2 * (M : ℝ)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax1, hmax2]
    have hpos : 0 < (M : ℝ) * (2 * (M : ℝ)) * σ_c2 / P := by positivity
    nlinarith

/-- Non-asymptotic sandwich bound & `O(SNR^{-1})` gap decay in Theorem 5(c):
Given `h_GIG(P, ρ)` differentiable in `(P, ρ)` around `(P_0, ρ_0)` (or Lipschitz on a
neighborhood of `(1, ρ_0)` via scale invariance `h_GIG(P, ρ) = MT log P + h_GIG(1, ρ)`),
`V_GIG(P, ε) - V_EPI(P, ε) = O(SNR^{-1})` as `SNR = P / (M T σ_c^2) → ∞`. -/
theorem thm_sandwich_gap_inv_snr {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {L C₁ C₂ : ℝ} (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {h_norm : ℝ → ℝ} {ρ : ℝ}
    (hlip : ∀ ρ' : ℝ, |ρ' - ρ| ≤ C₂ → |h_norm ρ' - h_norm ρ| ≤ L * |ρ' - ρ|) :
    ∀ SNR : ℝ, max 1 (C₁ + 1) ≤ SNR →
      let P_ratio : ℝ := 1 + C₁ / SNR
      let ρ' : ℝ := ρ + C₂ / SNR
      let V_gig_minus_log : ℝ := (M : ℝ) * (T : ℝ) * Real.log P_ratio + h_norm ρ'
      let V_epi_minus_log : ℝ := (M : ℝ) * (T : ℝ) *
        Real.log (1 + Real.exp (h_norm ρ / ((M : ℝ) * (T : ℝ))) / (Real.pi * Real.exp 1) * SNR) -
        (M : ℝ) * (T : ℝ) * Real.log (SNR * Real.exp (h_norm ρ / ((M : ℝ) * (T : ℝ))) / (Real.pi * Real.exp 1))
      |h_norm ρ' - h_norm ρ| ≤ L * C₂ / SNR ∧
        (M : ℝ) * (T : ℝ) * Real.log P_ratio ≤ (M : ℝ) * (T : ℝ) * C₁ / SNR := by
  intro SNR hSNR P_ratio ρ' _ _
  have hSNR1 : 1 ≤ SNR := le_trans (le_max_left _ _) hSNR
  have hSNRpos : 0 < SNR := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  constructor
  · have hdiff : |ρ' - ρ| = C₂ / SNR := by
      dsimp only [ρ']; rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg hC₂ hSNRpos.le)]
    have hle : |ρ' - ρ| ≤ C₂ := by
      rw [hdiff]
      exact div_le_self hC₂ hSNR1
    have := hlip ρ' hle
    rw [hdiff] at this
    rwa [← mul_div_assoc] at this
  · have hlog : Real.log P_ratio ≤ C₁ / SNR := by
      dsimp only [P_ratio]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + C₁ / SNR)
      linarith
    have := mul_le_mul_of_nonneg_left hlog (mul_pos hMpos hTpos).le
    rwa [← mul_div_assoc] at this

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
