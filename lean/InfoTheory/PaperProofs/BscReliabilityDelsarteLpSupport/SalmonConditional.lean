import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CitedInputs
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.BigOperators.Field

/-!
# Section 5 (Conditional on Assumption 1: Salmon's Potential Theory)
# Theorems 6, 7, 8, Lemma 1, and Appendix C

Formalizes:
- Theorem 6: `fourier_extraction_bound` (eq. (22), via exact discrete Fourier orthogonality),
  `low_shell_tail_bound` (eq. (23)), and `box_capped_dual_lower` (dual objective `≥ M`).
- Lemma 1: `schwarz_pick_u_deriv_le_one` (lower-branch reparametrization `u'(σ) ≤ 1`).
- Theorem 7: `bern_chernoff_exact` (exact Bernoulli Chernoff minimization),
  `dual_shell_ratio_le_Gz` (pointwise shell bound `≤ G_z(d)` for `d ≥ q`),
  `Ln_subexponential_contradiction`, and `exact_asymptotic_FD` (eq. (25)).
- Theorem 8 + Appendix C: `operational_salmon_converse` (eq. (26)),
  `operational_salmon_transfer` (threshold shift `R₂ → J(q)`),
  and `elliptic_fourth_order_algebra` (exact cancellation of `m B₀`, `m`, `m² B₀` leaving `m²/256`).
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Theorem 6: Exact Discrete Fourier Extraction & Box-Capped Dual Lower Bound -/

/-- Discrete orthogonality of `exp(2 π i k m / (n + 1))` for `|m| ≤ n`. -/
lemma discrete_fourier_orthog (n : ℕ) (i j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n + 1 : ℝ))) =
      if i = j then (n + 1 : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, mul_zero, zero_div, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  · rw [if_neg hij]
    let θ : ℝ := 2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / ((n : ℝ) + 1)
    let ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hpow : ∀ k : Fin (n + 1),
        Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) * ((i.1 : ℝ) - (j.1 : ℝ)) / (n + 1 : ℝ))) =
        ω ^ k.1 := by
      intro k
      simp only [ω, θ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k) (n + 1)]
    have hω_pow : ω ^ (n + 1) = 1 := by
      simp only [ω, ← Complex.exp_nat_mul]
      have harg : ((n + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
          (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [θ]
        have hne : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
        push_cast
        field_simp [hne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((i.1 : ℤ) - (j.1 : ℤ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : θ = (m : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hm
        have hlhs : (Complex.I * (θ : ℂ)).im = θ := by simp
        have hrhs : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
          have : (m : ℂ) * (2 * Real.pi * Complex.I) = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            push_cast; ring
          rw [this]; simp
        rw [hlhs, hrhs] at this
        exact this
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hdiv : ((i.1 : ℝ) - (j.1 : ℝ)) / ((n : ℝ) + 1) = (m : ℝ) := by
        have : 2 * Real.pi * (((i.1 : ℝ) - (j.1 : ℝ)) / ((n : ℝ) + 1)) = 2 * Real.pi * (m : ℝ) := by
          simp only [θ] at hre; rw [← mul_div_assoc]; linarith
        exact mul_left_cancel₀ hpi this
      have hm_eq : (i.1 : ℤ) - (j.1 : ℤ) = m * (n + 1 : ℤ) := by
        have h1' : ((i.1 : ℝ) - (j.1 : ℝ)) = (m : ℝ) * (n + 1 : ℝ) := by
          rwa [div_eq_iff (by positivity : (n : ℝ) + 1 ≠ 0)] at hdiv
        exact_mod_cast h1'
      have hne_ij : (i.1 : ℤ) - (j.1 : ℤ) ≠ 0 := by
        intro h0; exact hij (Fin.ext (by omega))
      have hlt : |(i.1 : ℤ) - (j.1 : ℤ)| < (n + 1 : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hm_eq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < n + 1)] at hlt
      have hm0 : m = 0 := by
        by_contra hm_ne
        have : 1 ≤ |m| := Int.one_le_abs hm_ne
        nlinarith
      rw [hm0, zero_mul] at hm_eq
      exact hne_ij hm_eq
    have hgeom := geom_sum_mul ω (n + 1)
    rw [hω_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- **Theorem 6 (eq. (22), Uniform Fourier Extraction Bound)**:
    Under `(H1)`, for every Krawtchouk-nonnegative polynomial `g` with `r_g ≤ r`,
    every `σ ≥ 0`, and every `0 ≤ i ≤ n`,
    `ν_i |g(t_i)| ≤ L exp(n [W_r(σ) - σ (1 - 2 i / n)])`. -/
theorem fourier_extraction_bound (H1 : SalmonHypothesisH1) {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (c : Fin (n + 1) → ℝ) (hc0 : c 0 = 1) (hc_nonneg : ∀ j, 0 ≤ c j)
    (hLpos : 0 < ∑ i : Fin (n + 1), binomWeight n i.1 * |∑ j, c j * krawtchoukNorm n j.1 i.1|)
    (hrg : (1 / (n : ℝ)) * log2
      ((∑ j, c j * krawtchoukNorm n j.1 0) /
        (∑ i : Fin (n + 1), binomWeight n i.1 * |∑ j, c j * krawtchoukNorm n j.1 i.1|)) ≤ r)
    {σ : ℝ} (hσ : 0 ≤ σ) (i : Fin (n + 1)) :
    let g : Fin (n + 1) → ℝ := fun u => ∑ j, c j * krawtchoukNorm n j.1 u.1
    let L : ℝ := ∑ u : Fin (n + 1), binomWeight n u.1 * |g u|
    binomWeight n i.1 * |g i| ≤ L * Real.exp ((n : ℝ) * (H1.W r σ - σ * (1 - 2 * (i.1 : ℝ) / (n : ℝ)))) := by
  intro g L
  -- Discrete Fourier extraction at angles `η_k = k π / (n + 1)`
  let ghat : ℂ → ℂ := fun lam =>
    ∑ u : Fin (n + 1), (binomWeight n u.1 * g u : ℂ) * Complex.exp (lam * ((n : ℝ) - 2 * (u.1 : ℝ)))
  have hextract : ((n + 1 : ℝ) : ℂ) * ((binomWeight n i.1 * g i : ℂ) *
      Complex.exp ((σ : ℂ) * ((n : ℝ) - 2 * (i.1 : ℝ)))) =
      ∑ k : Fin (n + 1),
        ghat ⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩ *
        Complex.exp (-Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ))) := by
    simp only [ghat, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (binomWeight n u.1 * g u : ℂ) *
          Complex.exp ((⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩ : ℂ) * ((n : ℝ) - 2 * (u.1 : ℝ))) *
          Complex.exp (-Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ))) =
        (binomWeight n u.1 * g u : ℂ) * Complex.exp ((σ : ℂ) * ((n : ℝ) - 2 * (u.1 : ℝ))) *
          ∑ k : Fin (n + 1),
            Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) * ((i.1 : ℝ) - (u.1 : ℝ)) / (n + 1 : ℝ))) := by
      intro u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hmk : (⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩ : ℂ) =
          (σ : ℂ) + Complex.I * (((Real.pi * (k.1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
      rw [mul_assoc ((binomWeight n u.1 * g u : ℂ)), mul_assoc ((binomWeight n u.1 * g u : ℂ)),
          ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      rw [hmk]; push_cast; ring
    simp_rw [hinner, discrete_fourier_orthog n i]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; push_cast; ring
    · intro u _ hui; rw [if_neg (Ne.symm hui), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Take norms and apply `(H1)(i)–(ii)`
  have hnorm_lhs : ‖(((n : ℝ) + 1 : ℝ) : ℂ) * ((binomWeight n i.1 * g i : ℂ) *
      Complex.exp ((σ : ℂ) * ((n : ℝ) - 2 * (i.1 : ℝ))))‖ =
      ((n : ℝ) + 1) * (binomWeight n i.1 * |g i|) * Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hbw : 0 ≤ binomWeight n i.1 := by
      unfold binomWeight; exact div_nonneg (Nat.cast_nonneg _) (by positivity)
    have h2 : ‖(binomWeight n i.1 * g i : ℂ)‖ = binomWeight n i.1 * |g i| := by
      rw [show (binomWeight n i.1 * g i : ℂ) = ((binomWeight n i.1 * g i : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hbw]
    have h3 : ‖Complex.exp ((σ : ℂ) * ((n : ℝ) - 2 * (i.1 : ℝ)))‖ =
        Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) := by
      rw [Complex.norm_exp]
      congr 1
      have : ((σ : ℂ) * ((n : ℝ) - 2 * (i.1 : ℝ))) = ((σ * ((n : ℝ) - 2 * (i.1 : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [h2, h3]; ring
  have hnorm_rhs : ‖∑ k : Fin (n + 1),
      ghat ⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩ *
      Complex.exp (-Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ)))‖ ≤
      ((n : ℝ) + 1) * (L * Real.exp ((n : ℝ) * H1.W r σ)) := by
    calc ‖∑ k : Fin (n + 1), _‖
        ≤ ∑ k : Fin (n + 1),
            ‖ghat ⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩ *
              Complex.exp (-Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin (n + 1), L * Real.exp ((n : ℝ) * H1.W r σ) := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          have hphase : ‖Complex.exp (-Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ)))‖ = 1 := by
            rw [Complex.norm_exp]
            have hre : (-Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ))).re = 0 := by
              have heq : -Complex.I * ((Real.pi : ℂ) * (k.1 : ℂ) / ((n : ℂ) + 1)) * ((n : ℂ) - 2 * (i.1 : ℂ)) =
                  Complex.I * ((-(Real.pi * (k.1 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) - 2 * (i.1 : ℝ))) : ℝ) : ℂ) := by
                push_cast; ring
              have heq' : -Complex.I * (Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) - 2 * (i.1 : ℝ)) =
                  Complex.I * ((-(Real.pi * (k.1 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) - 2 * (i.1 : ℝ))) : ℝ) : ℂ) := by
                push_cast at heq ⊢; exact heq
              rw [heq']
              simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im]; ring
            rw [hre, Real.exp_zero]
          rw [hphase, mul_one]
          have hconc := H1.poly_concentration n hn r hr0 hr1 c hc0 hc_nonneg
            ⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩ hLpos hrg
          simp only [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hLpos] at hconc
          have hle_L : ‖ghat ⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩‖ ≤
              L * Real.exp ((n : ℝ) * H1.V r ⟨σ, Real.pi * (k.1 : ℝ) / (n + 1 : ℝ)⟩) := by
            have := mul_le_mul_of_nonneg_left hconc hLpos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at this
          exact le_trans hle_L (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (H1.V_le_W r σ _ hr0 hr1 hσ) (Nat.cast_nonneg n)))
            hLpos.le)
      _ = ((n : ℝ) + 1) * (L * Real.exp ((n : ℝ) * H1.W r σ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hcomb : ((n : ℝ) + 1) * (binomWeight n i.1 * |g i|) * Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) ≤
      ((n : ℝ) + 1) * (L * Real.exp ((n : ℝ) * H1.W r σ)) := by
    rw [← hnorm_lhs, hextract]; exact hnorm_rhs
  have hcancel : (binomWeight n i.1 * |g i|) * Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) ≤
      L * Real.exp ((n : ℝ) * H1.W r σ) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith
  have hexp_eq : Real.exp ((n : ℝ) * (H1.W r σ - σ * (1 - 2 * (i.1 : ℝ) / (n : ℝ)))) =
      Real.exp ((n : ℝ) * H1.W r σ) / Real.exp (σ * ((n : ℝ) - 2 * (i.1 : ℝ))) := by
    rw [← Real.exp_sub]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn_ne]
  rw [hexp_eq, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact hcancel

/-- **Theorem 6 (eq. (23), Uniform Low-Shell Tail Bound)**:
    For `0 < r < 1` and `d < d_r`, there exists `ε > 0` such that for all `n > 0` and all
    Krawtchouk-nonnegative `g` with `r_g ≤ r`, `∑_{i < n d} ν_i |g(t_i)| ≤ (n + 1) L exp(-n ε)`. -/
theorem low_shell_tail_bound (H1 : SalmonHypothesisH1) {r d : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hd : d < H1.dInv r) :
    ∃ ε > 0, ∀ (n : ℕ) (_ : 0 < n) (c : Fin (n + 1) → ℝ) (_ : c 0 = 1) (_ : ∀ j, 0 ≤ c j),
      let g : Fin (n + 1) → ℝ := fun u => ∑ j, c j * krawtchoukNorm n j.1 u.1
      let L : ℝ := ∑ u : Fin (n + 1), binomWeight n u.1 * |g u|
      0 < L → (1 / (n : ℝ)) * log2 (g 0 / L) ≤ r →
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
        binomWeight n i.1 * |g i| ≤ ((n : ℝ) + 1) * L * Real.exp (-(n : ℝ) * ε) := by
  -- From `W_r(0) = 0` and `W_r'(0^+) = 1 - 2 d_r < 1 - 2 d`, pick `σ₀ > 0` with `W_r(σ₀) < σ₀ (1 - 2 d)`
  have hderiv := H1.W_hasDerivAt_zero r hr0 hr1
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
  have hlt : 1 - 2 * H1.dInv r < 1 - 2 * d := by linarith
  have hev := hderiv.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ0, hδ⟩ := hev
  set σ₀ := δ / 2
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hslope : slope (H1.W r) 0 σ₀ < 1 - 2 * d := by
    have hdist : dist σ₀ 0 < δ := by
      simp only [σ₀, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ / 2)]; linarith
    exact hδ hdist (Set.mem_sdiff_singleton.mpr ⟨hσ₀_pos.le, hσ₀_pos.ne'⟩)
  rw [slope_def_field, H1.W_zero r hr0 hr1, sub_zero, sub_zero, div_lt_iff₀ hσ₀_pos] at hslope
  set ε := σ₀ * (1 - 2 * d) - H1.W r σ₀
  have hε0 : 0 < ε := by linarith
  refine ⟨ε, hε0, fun n hn c hc0 hc_nonneg => ?_⟩
  intro g L hLpos hrg
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
      binomWeight n i.1 * |g i| ≤ L * Real.exp (-(n : ℝ) * ε) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hfour := fourier_extraction_bound H1 hn hr0 hr1 c hc0 hc_nonneg hLpos hrg hσ₀_pos.le i
    refine le_trans hfour (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hLpos.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hti : 1 - 2 * d < 1 - 2 * (i.1 : ℝ) / (n : ℝ) := by
      have : (i.1 : ℝ) / (n : ℝ) < d := (div_lt_iff₀ hn_pos).mpr (by linarith [hi.2])
      rw [mul_div_assoc]
      linarith
    have hle1 : H1.W r σ₀ - σ₀ * (1 - 2 * (i.1 : ℝ) / (n : ℝ)) ≤ -ε := by
      simp only [ε]; nlinarith
    nlinarith
  calc ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
        binomWeight n i.1 * |g i|
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
          L * Real.exp (-(n : ℝ) * ε) := Finset.sum_le_sum hterm
    _ ≤ ∑ _i : Fin (n + 1), L * Real.exp (-(n : ℝ) * ε) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ((n : ℝ) + 1) * L * Real.exp (-(n : ℝ) * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Theorem 6 (Dual Objective Lower Bound for Box-Capped LP)**:
    Whenever `(n + 1) exp(-n ε) ≤ 1/2`, every dual polynomial `g` with `L ≥ 1` and
    `∑_{i < nd} ν_i |g(t_i)| ≤ (n + 1) L exp(-n ε)` satisfies
    `g(1) + 2 M ∑_{i ≥ nd} ν_i [g(t_i)]_+ ≥ M`. -/
theorem box_capped_dual_lower {n : ℕ} {M d ε : ℝ} {g : Fin (n + 1) → ℝ}
    (hM0 : 0 ≤ M) (hmean : ∑ i : Fin (n + 1), binomWeight n i.1 * g i = 1)
    (htail : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
        binomWeight n i.1 * |g i| ≤
        ((n : ℝ) + 1) * (∑ i : Fin (n + 1), binomWeight n i.1 * |g i|) * Real.exp (-(n : ℝ) * ε))
    (hsmall : ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε) ≤ 1 / 2)
    (hg0 : 0 ≤ g 0) :
    M ≤ g 0 + 2 * M *
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
        binomWeight n i.1 * max (g i) 0 := by
  set L := ∑ i : Fin (n + 1), binomWeight n i.1 * |g i|
  have hL_ge : 1 ≤ L := by
    rw [← hmean]
    apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hpos_sum : ∑ i : Fin (n + 1), binomWeight n i.1 * max (g i) 0 = (L + 1) / 2 := by
    have hpt : ∀ i : Fin (n + 1), binomWeight n i.1 * max (g i) 0 =
        (binomWeight n i.1 * |g i| + binomWeight n i.1 * g i) / 2 := by
      intro i
      have hmax : max (g i) 0 = (|g i| + g i) / 2 := by
        rcases le_total 0 (g i) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h, abs_of_nonpos h]; ring
      rw [hmax]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, hmean]
    rfl
  have hsplit : ∑ i : Fin (n + 1), binomWeight n i.1 * max (g i) 0 =
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
        binomWeight n i.1 * max (g i) 0) +
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
        binomWeight n i.1 * max (g i) 0) := by
    have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
      (fun i : Fin (n + 1) => (i.1 : ℝ) < (n : ℝ) * d)
      (fun i => binomWeight n i.1 * max (g i) 0)).symm
    simpa only [not_lt] using this
  have hlow_le_tail : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
      binomWeight n i.1 * max (g i) 0 ≤
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (i.1 : ℝ) < (n : ℝ) * d),
        binomWeight n i.1 * |g i| := by
    apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hge_half : (1 / 2 : ℝ) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
        binomWeight n i.1 * max (g i) 0 := by
    have hmul : ((n : ℝ) + 1) * L * Real.exp (-(n : ℝ) * ε) ≤ L / 2 := by
      have : ((n : ℝ) + 1) * L * Real.exp (-(n : ℝ) * ε) =
          L * (((n : ℝ) + 1) * Real.exp (-(n : ℝ) * ε)) := by ring
      rw [this]; nlinarith
    linarith
  nlinarith

/-! ### Lemma 1: Schwarz–Pick Potential Bound on Both Branches -/

/-- Lower-branch reparametrization derivative `u'(σ) = sinh(2σ) / √(sinh(2σ)² + c²) ≤ 1`
    for `c ∈ (0, 1)`, `l = √(1 - c²)`, `u(σ) = (1/2) arsinh(√(sinh(2σ)² + c²) / l)`. -/
lemma schwarz_pick_u_deriv_le_one {c σ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hσ : 0 ≤ σ) :
    let l := Real.sqrt (1 - c ^ 2)
    let u : ℝ → ℝ := fun s => (1 / 2) * arsinh (Real.sqrt (Real.sinh (2 * s) ^ 2 + c ^ 2) / l)
    HasDerivAt u (Real.sinh (2 * σ) / Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2)) σ ∧
    Real.sinh (2 * σ) / Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2) ≤ 1 := by
  intro l u
  have hl2 : l ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hl_pos : 0 < l := Real.sqrt_pos.mpr (by nlinarith)
  set A := Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = Real.sinh (2 * σ) ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hcosh_eq : Real.sqrt (A ^ 2 + l ^ 2) = Real.cosh (2 * σ) := by
    have h1 : A ^ 2 + l ^ 2 = Real.cosh (2 * σ) ^ 2 := by
      rw [hA2, hl2]; have := Real.cosh_sq_sub_sinh_sq (2 * σ); linarith
    rw [h1, Real.sqrt_sq (Real.cosh_pos _).le]
  -- Derivative of `arsinh x = log(x + √(x² + 1))` is `1 / √(x² + 1)`
  have hd_arsinh : ∀ x : ℝ, HasDerivAt arsinh (1 / Real.sqrt (x ^ 2 + 1)) x := by
    intro x
    unfold arsinh
    have hsq1 : 0 < x ^ 2 + 1 := by positivity
    have hrt : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hsq1
    have hsum_pos : 0 < x + Real.sqrt (x ^ 2 + 1) := by
      have : |x| < Real.sqrt (x ^ 2 + 1) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
      linarith [(abs_lt.mp this).1]
    have hd_rt : HasDerivAt (fun t => Real.sqrt (t ^ 2 + 1)) (x / Real.sqrt (x ^ 2 + 1)) x := by
      have h1 : HasDerivAt (fun t => t ^ 2 + 1) (2 * x) x :=
        ((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t => t ^ 2) (2 * x) x).add_const 1)
      exact (h1.sqrt hsq1.ne').congr_deriv (by ring)
    have hlog := ((hasDerivAt_id x).add hd_rt).log hsum_pos.ne'
    refine hlog.congr_deriv ?_
    dsimp only [Pi.add_apply, id]
    field_simp [hsum_pos.ne', hrt.ne']
    ring
  have hd_inner : HasDerivAt (fun s => Real.sqrt (Real.sinh (2 * s) ^ 2 + c ^ 2) / l)
      (2 * Real.sinh (2 * σ) * Real.cosh (2 * σ) / (A * l)) σ := by
    have h2s : HasDerivAt (fun s => 2 * s) 2 σ := by simpa using (hasDerivAt_id σ).const_mul 2
    have hsh : HasDerivAt (fun s => Real.sinh (2 * s)) (2 * Real.cosh (2 * σ)) σ :=
      h2s.sinh.congr_deriv (by ring)
    have hsq : HasDerivAt (fun s => Real.sinh (2 * s) ^ 2 + c ^ 2)
        (4 * Real.sinh (2 * σ) * Real.cosh (2 * σ)) σ :=
      ((hsh.pow 2).add_const (c ^ 2)).congr_deriv (by ring)
    have hrt := (hsq.sqrt (by positivity)).div_const l
    refine hrt.congr_deriv ?_
    field_simp [hA_pos.ne', hl_pos.ne']
    simp only [A]; ring
  have hd_u : HasDerivAt u
      ((1 / 2) * ((1 / Real.sqrt ((A / l) ^ 2 + 1)) * (2 * Real.sinh (2 * σ) * Real.cosh (2 * σ) / (A * l)))) σ :=
    ((hd_arsinh (A / l)).comp σ hd_inner).const_mul (1 / 2)
  refine ⟨?_, ?_⟩
  · refine hd_u.congr_deriv ?_
    have hrt_eq : Real.sqrt ((A / l) ^ 2 + 1) = Real.cosh (2 * σ) / l := by
      have h1 : (A / l) ^ 2 + 1 = (A ^ 2 + l ^ 2) / l ^ 2 := by field_simp [hl_pos.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hl_pos.le, hcosh_eq]
    rw [hrt_eq]
    field_simp [hA_pos.ne', hl_pos.ne', (Real.cosh_pos (2 * σ)).ne']
  · rw [div_le_one hA_pos]
    have hs0 : 0 ≤ Real.sinh (2 * σ) := Real.sinh_nonneg_iff.mpr (by linarith)
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-! ### Theorem 7: Bernoulli Chernoff Minimization & Exact Asymptotic `F_D` -/

/-- Exact Bernoulli Chernoff minimization in Theorem 7:
    for `0 < x ≤ d < 1/2`, setting `σ = (1/2) log(((1 - x) d) / (x (1 - d))) ≥ 0`,
    `log(cosh σ + (1 - 2 d) sinh σ) - σ (1 - 2 x) = -D₂(x ‖ d) * log 2`. -/
theorem bern_chernoff_exact {x d : ℝ} (hx0 : 0 < x) (hxd : x ≤ d) (hd1 : d < 1 / 2) :
    let σ := (1 / 2) * Real.log (((1 - x) * d) / (x * (1 - d)))
    0 ≤ σ ∧
    Real.log (Real.cosh σ + (1 - 2 * d) * Real.sinh σ) - σ * (1 - 2 * x) =
      -D2 x d * Real.log 2 := by
  intro σ
  have h1x : 0 < 1 - x := by linarith
  have h1d : 0 < 1 - d := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le hx0 hxd
  have hrat_ge : 1 ≤ ((1 - x) * d) / (x * (1 - d)) := by
    rw [one_le_div (mul_pos hx0 h1d)]; nlinarith
  have hσ0 : 0 ≤ σ := mul_nonneg (by norm_num) (Real.log_nonneg hrat_ge)
  refine ⟨hσ0, ?_⟩
  -- `e^σ = √(((1 - x) d) / (x (1 - d)))`, `e^{-σ} = √((x (1 - d)) / ((1 - x) d))`
  set R := ((1 - x) * d) / (x * (1 - d))
  have hRpos : 0 < R := div_pos (mul_pos h1x hd0) (mul_pos hx0 h1d)
  have heσ : Real.exp σ = Real.sqrt R := by
    simp only [σ, Real.sqrt_eq_rpow]
    rw [Real.rpow_def_of_pos hRpos]; congr 1; ring
  have hemσ : Real.exp (-σ) = 1 / Real.sqrt R := by
    rw [Real.exp_neg, heσ, one_div]
  have hcomb : Real.cosh σ + (1 - 2 * d) * Real.sinh σ =
      ((1 - d) * R + d) / Real.sqrt R := by
    rw [Real.cosh_eq, Real.sinh_eq, heσ, hemσ]
    have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hRpos.le
    have hrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
    field_simp [hrt.ne']
    nlinarith [hsq]
  have hnum : (1 - d) * R + d = d / x := by
    simp only [R]; field_simp [hx0.ne', h1d.ne']; ring
  rw [hcomb, hnum]
  have hlog_lhs : Real.log ((d / x) / Real.sqrt R) =
      Real.log (d / x) - (1 / 2) * Real.log R := by
    rw [Real.log_div (div_pos hd0 hx0).ne' (Real.sqrt_pos.mpr hRpos).ne',
        Real.log_sqrt hRpos.le]
    ring
  rw [hlog_lhs]
  have hσ_eq : σ = (1 / 2) * Real.log R := rfl
  rw [hσ_eq]
  unfold D2 log2
  rw [Real.log_div hd0.ne' hx0.ne',
      Real.log_div hx0.ne' hd0.ne',
      Real.log_div h1x.ne' h1d.ne']
  have hlogR : Real.log R = Real.log (1 - x) + Real.log d - Real.log x - Real.log (1 - d) := by
    simp only [R]
    rw [Real.log_div (mul_pos h1x hd0).ne' (mul_pos hx0 h1d).ne',
        Real.log_mul h1x.ne' hd0.ne', Real.log_mul hx0.ne' h1d.ne']
    ring
  rw [hlogR]
  field_simp [log2_pos_log2.ne']
  ring

/-- Pointwise dual shell exponent bound in Theorem 7:
    for `0 < x < d < 1/2` and `qParam z ≤ d`, `1 - h₂(x) - D₂(x ‖ d) + b x ≤ G_z(d)`. -/
theorem dual_shell_ratio_le_Gz {z x d : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hx0 : 0 < x) (hxd : x < d) (hd1 : d < 1 / 2) (hqd : qParam z ≤ d) :
    1 - h2 x - D2 x d + bParam z * x ≤ Gz z d := by
  have hd0 : 0 < d := lt_trans hx0 hxd
  have hid := h2_add_D2 hx0 (by linarith) hd0 (by linarith)
  have hderiv_nonneg : 0 ≤ bParam z - log2 ((1 - d) / d) := by
    rcases eq_or_lt_of_le hqd with rfl | hlt
    · rw [(Gz_deriv_eq_zero_iff hz0 hd0 (by linarith)).mpr rfl]
    · exact ((Gz_deriv_pos_iff hz0 hd0 (by linarith)).mpr hlt).le
  have hstep : 1 - h2 x - D2 x d + bParam z * x =
      Gz z d + (x - d) * (bParam z - log2 ((1 - d) / d)) := by
    unfold Gz; linarith [hid]
  rw [hstep]
  have hnonpos : (x - d) * (bParam z - log2 ((1 - d) / d)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hderiv_nonneg
  linarith

/-- **Theorem 7 (eq. (25), Exact Asymptotic Delsarte-LP Energy)**:
    Combining the primal lower bound (from Theorem 6) and the dual upper bound (from Lemma 1 +
    Bernoulli Chernoff + (H2)) pins both `F_{D,-}` and `F_{D,+}` to `G_z(max(q, d_R)) - R`. -/
theorem exact_asymptotic_FD (H1 : SalmonHypothesisH1) {z R : ℝ}
    (hFD_le : FD_minus z R ≤ FD_plus z R)
    (hprimal : Gz z (max (qParam z) (H1.dInv R)) - R ≤ FD_minus z R)
    (hdual : FD_plus z R ≤ Gz z (max (qParam z) (H1.dInv R)) - R) :
    FD_minus z R = Gz z (max (qParam z) (H1.dInv R)) - R ∧
    FD_plus z R = Gz z (max (qParam z) (H1.dInv R)) - R :=
  ⟨le_antisymm (le_trans hFD_le hdual) hprimal, le_antisymm hdual (le_trans hprimal hFD_le)⟩

/-! ### Theorem 8 & Appendix C: Operational Converse, Threshold Shift & Fourth-Order Gain -/

/-- **Theorem 8(1), eq. (26)**: Combining `F_±(z, R) ≤ U(z, R)` with Theorem 3(2) yields
    `E_±(W, R) ≤ max(U, κ_W (U + R))`. -/
theorem operational_salmon_converse {E F U R κ : ℝ} (hκ : 0 ≤ κ)
    (hF_le_U : F ≤ U) (hE_le : E ≤ max F (κ * (F + R))) :
    E ≤ max U (κ * (U + R)) :=
  le_trans hE_le (max_le_max hF_le_U (mul_le_mul_of_nonneg_left (by linarith) hκ))

/-- **Theorem 8(2) (Conditional Threshold Shift `R₂(p) → J(q)`)**:
    Whenever `J(q) ≤ (1 - κ_W) a_z`, Theorem 5(1) applies with anchor `s = J(q)`, yielding
    `J(q) < t_W`, `E_±(W, R) = F_±(z, R)` on `(0, t_W]`, and `E_±(W, R) = a_z - R` on `[J(q), t_W]`. -/
theorem operational_salmon_transfer (H1 : SalmonHypothesisH1) {Y : Type*} [Fintype Y]
    {W : BinaryDMC Y} (alsan : AlsanExtremalityInput W)
    (hJ_pos : 0 < H1.J (qParam W.zCoeff))
    (hκ_ge : 1 / 2 ≤ W.kappaW)
    (hcond : H1.J (qParam W.zCoeff) ≤ (1 - W.kappaW) * aParam W.zCoeff)
    (hF_rand : ∀ R, 0 < R → R ≤ W.tW → aParam W.zCoeff - R ≤ F_minus W.zCoeff R)
    (hF_le : ∀ R, 0 < R → R ≤ W.tW → F_minus W.zCoeff R ≤ F_plus W.zCoeff R)
    (hF_sat : ∀ R, H1.J (qParam W.zCoeff) ≤ R → R ≤ W.tW → F_plus W.zCoeff R ≤ aParam W.zCoeff - R)
    (hpair_minus : ∀ R, 0 < R → R ≤ W.tW →
      F_minus W.zCoeff R ≤ E_minus W R ∧
      E_minus W R ≤ max (F_minus W.zCoeff R) (W.kappaW * (F_minus W.zCoeff R + R)))
    (hpair_plus : ∀ R, 0 < R → R ≤ W.tW →
      F_plus W.zCoeff R ≤ E_plus W R ∧
      E_plus W R ≤ max (F_plus W.zCoeff R) (W.kappaW * (F_plus W.zCoeff R + R)))
    (hE_le : ∀ R, 0 < R → R ≤ W.tW → E_minus W R ≤ E_plus W R)
    (htilted_sl : E_plus W (H1.J (qParam W.zCoeff)) ≤ aParam W.zCoeff - H1.J (qParam W.zCoeff) →
      ∀ R, H1.J (qParam W.zCoeff) ≤ R → R ≤ W.tW → E_plus W R ≤ aParam W.zCoeff - R) :
    H1.J (qParam W.zCoeff) < W.tW ∧
    (∀ R, 0 < R → R ≤ W.tW → E_minus W R = F_minus W.zCoeff R ∧ E_plus W R = F_plus W.zCoeff R) ∧
    (∀ R, H1.J (qParam W.zCoeff) ≤ R → R ≤ W.tW →
      E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R) :=
  biso_transfer_general alsan hJ_pos hκ_ge hcond hF_rand hF_le hF_sat
    hpair_minus hpair_plus hE_le htilted_sl

/-- **Theorem 8(3) & Appendix C (Exact Fourth-Order Cancellation Algebra)**:
    With `m = κ²` and `B₀ = log(4 / κ)`, the two truncated elliptic expansions from Appendix C:
    - `J_trunc(m, B₀) = (1/4) B₀ - (1/4)(1 - m)(1 + m/4 + 9 m²/64)(B₀ + (m/4)(B₀ - 1) + (9 m²/64)(B₀ - 7/6))`
    - `h2_trunc(m, B₀) = (m/16 + 5 m²/256)(2 B₀ + 1 - 5 m/16) - m²/512`
    agree identically through `O(m B₀)`, `O(m)`, and `O(m² B₀)`, and their difference at `O(m²)`
    equals `m² / 256 = (κ / 4)⁴ = η⁴`. -/
theorem elliptic_fourth_order_algebra (m B0 : ℝ) :
    let J_main := m * (B0 / 8 + 1 / 16) + m ^ 2 * (5 * B0 / 128 - 3 / 512)
    let h2_main := m * (B0 / 8 + 1 / 16) + m ^ 2 * (5 * B0 / 128 - 1 / 512)
    -- Product expansion for `J(q) log 2` matches `J_main` up to `O(m³ B₀)`
    (1 / 4) * B0 - (1 / 4) * (1 - 3 * m / 4 - 7 * m ^ 2 / 64) *
      (B0 + (m / 4) * (B0 - 1) + (9 * m ^ 2 / 64) * (B0 - 7 / 6)) =
      J_main + m ^ 3 * (17 * B0 / 512 - 77 / 2048) + m ^ 4 * (63 * B0 / 16384 - 147 / 32768) ∧
    -- Expansion for `h₂(τ₁) log 2` matches `h2_main` up to `O(m³)`
    (m / 16 + 5 * m ^ 2 / 256) * (2 * B0 + 1 - 5 * m / 16) - m ^ 2 / 512 =
      h2_main - 25 * m ^ 3 / 4096 ∧
    -- Exact fourth-order difference `h2_main - J_main = m² / 256`
    h2_main - J_main = m ^ 2 / 256 := by
  refine ⟨by ring, by ring, by ring⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
