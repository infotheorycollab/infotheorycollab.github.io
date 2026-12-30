/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.UniversalIdentity
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SingleEditCompat

/-!
# Poisson–Skellam Entropy, Length-Entropy Convergence, and Crossover of `G(r)`

This module proves Steps 1 and 4 of Appendix A (Theorem 2):
- Definitions of `poisPMF`, `skellamPMF`, `skellamEntropy`, `F_skellam`, and `G_skellam`.
- Factorial tail bounds for both Skellam and finite-$n$ multinomial length differences.
- Uniform convergence on compact sets `K ⊆ ℝ_≥0²` of `lengthEntropy (α/n) (β/n) n → skellamEntropy α β`.
- Small-$r$ and large-$r$ asymptotics of the limiting Jensen gap `G(r)` (sign-reversal crossover).
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Problems.InsertionDeletionChannel
open scoped BigOperators

/-! ## Elementary inequalities for `negPLogP`, `Real.log`, and factorial tails -/

lemma log2_eq_logb' (x : ℝ) : log2 x = Real.logb 2 x := rfl

lemma negPLogP_nonneg_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ negPLogP p := by
  unfold negPLogP
  split_ifs with h
  · exact le_rfl
  · have hp_pos : 0 < p := not_le.mp h
    have hlog : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt hp_pos) hp1
    rw [log2_eq_logb']
    nlinarith

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h1
  linarith

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    rw [mul_inv_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma mul_neg_log_le_inv_exp {x : ℝ} (hx : 0 < x) : -(x * Real.log x) ≤ Real.exp (-1) := by
  have he : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1 : Real.log (Real.exp (-1) / x) ≤ Real.exp (-1) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos he hx)
  have h2 : Real.log (Real.exp (-1) / x) = -1 - Real.log x := by
    rw [Real.log_div (ne_of_gt he) (ne_of_gt hx), Real.log_exp]
  have h3 : -Real.log x ≤ Real.exp (-1) / x := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hx)
  rw [mul_div_cancel₀ _ (ne_of_gt hx)] at h4
  linarith

/-- Elementary bound `-p log₂ p ≤ 2 √p` for all `p ∈ [0, 1]`. -/
lemma negPLogP_le_two_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    negPLogP p ≤ 2 * Real.sqrt p := by
  unfold negPLogP
  split_ifs with h
  · positivity
  · have hp_pos : 0 < p := not_le.mp h
    have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hexp : Real.exp (-1) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hbound : -(Real.sqrt p * Real.log (Real.sqrt p)) ≤ Real.log 2 :=
      le_trans (mul_neg_log_le_inv_exp hsq_pos) (le_trans hexp hlog2)
    have hlog_eq : -(p * Real.log p) = 2 * Real.sqrt p * (-(Real.sqrt p * Real.log (Real.sqrt p))) := by
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp_pos)
      rw [Real.log_sqrt (le_of_lt hp_pos)]
      have : Real.sqrt p * (Real.sqrt p * Real.log p) = p * Real.log p := by rw [← mul_assoc, hsq]
      linarith
    rw [log2_eq_logb', Real.logb, neg_mul, mul_div_assoc', ← neg_div, div_le_iff₀ hlog2_pos]
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * Real.sqrt p)
    linarith

lemma negPLogP_continuous : Continuous negPLogP := by
  have hc' : Continuous (fun p : ℝ => -((max p 0) * Real.log (max p 0)) / Real.log 2) :=
    ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const (Real.log 2)
  convert hc' using 1
  ext p
  unfold negPLogP
  split_ifs with h
  · simp [max_eq_right h]
  · have hp_pos : 0 < p := not_le.mp h
    simp only [max_eq_left (le_of_lt hp_pos), log2]; ring

lemma negPLogP_uniformContinuousOn_Icc : UniformContinuousOn negPLogP (Set.Icc 0 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous negPLogP_continuous.continuousOn

lemma sqrt_pow_div_factorial_summable (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun r : ℕ => Real.sqrt (R ^ r / (r.factorial : ℝ))) := by
  -- Use ratio test or comparison with `(1/2)^r` for `r ≥ 4 * (R + 1)`.
  set M : ℕ := Nat.ceil (4 * (R + 1)) + 1
  have hM : 4 * (R + 1) ≤ (M : ℝ) := by
    have := Nat.le_ceil (4 * (R + 1))
    push_cast [M]; linarith
  have hgeom : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ r) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : ∀ r : ℕ, M ≤ r →
      Real.sqrt (R ^ r / (r.factorial : ℝ)) ≤
        Real.sqrt (R ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ (r - M) := by
    intro r hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hstep : R ^ (M + k) / ((M + k).factorial : ℝ) ≤
        (R ^ M / (M.factorial : ℝ)) * (1 / 4 : ℝ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hfac : ((M + (k + 1)).factorial : ℝ) = ((M + k + 1 : ℕ) : ℝ) * ((M + k).factorial : ℝ) := by
          have : M + (k + 1) = (M + k) + 1 := by omega
          rw [this, Nat.factorial_succ]; push_cast; ring
        rw [hfac, pow_add, pow_succ]
        have hpos : (0 : ℝ) < (M + k + 1 : ℕ) := by positivity
        have hR_le : R / ((M + k + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hpos (by norm_num)]
          have : (M : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + k + 1)
          linarith
        calc R ^ M * (R ^ k * R) / (((M + k + 1 : ℕ) : ℝ) * ((M + k).factorial : ℝ))
            = (R ^ (M + k) / ((M + k).factorial : ℝ)) * (R / ((M + k + 1 : ℕ) : ℝ)) := by
              rw [pow_add]; ring
          _ ≤ ((R ^ M / (M.factorial : ℝ)) * (1 / 4 : ℝ) ^ k) * (1 / 4 : ℝ) :=
              mul_le_mul (ih (Nat.le_add_right M k)) hR_le (div_nonneg hR (le_of_lt hpos)) (by positivity)
          _ = (R ^ M / (M.factorial : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hsq := Real.sqrt_le_sqrt hstep
    rw [Real.sqrt_mul (by positivity)] at hsq
    have hq : Real.sqrt ((1 / 4 : ℝ) ^ k) = (1 / 2 : ℝ) ^ k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
      congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hq] at hsq
    simpa [Nat.add_sub_cancel_left] using hsq
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun k => Real.sqrt_nonneg _) (fun k => ?_)
    (hgeom.mul_left (Real.sqrt (R ^ M / (M.factorial : ℝ))))
  have h1 := hdom (k + M) (Nat.le_add_left M k)
  simpa [Nat.add_sub_cancel] using h1

/-! ## Poisson and Skellam PMFs and entropies -/

/-- Poisson PMF `P(Pois(α) = k) = e^{-α} α^k / k!`. -/
noncomputable def poisPMF (α : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-α) * α ^ k / (k.factorial : ℝ)

lemma poisPMF_nonneg {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 0 ≤ poisPMF α k := by
  unfold poisPMF; positivity

lemma poisPMF_zero (k : ℕ) : poisPMF 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [poisPMF]

lemma poisPMF_le_div_factorial {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    poisPMF α k ≤ α ^ k / (k.factorial : ℝ) := by
  unfold poisPMF
  have hexp : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : Real.exp (-α) * α ^ k ≤ 1 * α ^ k := mul_le_mul_of_nonneg_right hexp (pow_nonneg hα k)
  rw [one_mul] at h1
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma poisPMF_hasSum (α : ℝ) : HasSum (poisPMF α) 1 := by
  have h1 : HasSum (fun k : ℕ => α ^ k / (k.factorial : ℝ)) (Real.exp α) := by
    have h := NormedSpace.expSeries_div_hasSum_exp α
    simpa [Real.exp_eq_exp_ℝ] using h
  have h2 := h1.mul_left (Real.exp (-α))
  have h3 : Real.exp (-α) * Real.exp α = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h3] at h2
  convert h2 using 1
  ext k; unfold poisPMF; ring

lemma poisPMF_summable (α : ℝ) : Summable (poisPMF α) := (poisPMF_hasSum α).summable

lemma poisPMF_tsum_one (α : ℝ) : ∑' k : ℕ, poisPMF α k = 1 := (poisPMF_hasSum α).tsum_eq

lemma poisPMF_le_one {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : poisPMF α k ≤ 1 := by
  rw [← poisPMF_tsum_one α]
  exact Summable.le_tsum (poisPMF_summable α) k (fun m _ => poisPMF_nonneg hα m)

/-- Skellam PMF `P(N_I - N_D = z)` for independent `N_D ~ Pois(α)`, `N_I ~ Pois(β)`. -/
noncomputable def skellamPMF (α β : ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z then
    ∑' k : ℕ, poisPMF α k * poisPMF β (k + z.toNat)
  else
    ∑' k : ℕ, poisPMF α (k + (-z).toNat) * poisPMF β k

lemma skellamTerm_summable_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (r : ℕ) :
    Summable (fun k : ℕ => poisPMF α k * poisPMF β (k + r)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (poisPMF_nonneg hα k) (poisPMF_nonneg hβ _))
    (fun k => mul_le_of_le_one_right (poisPMF_nonneg hα k) (poisPMF_le_one hβ _))
    (poisPMF_summable α)

lemma skellamTerm_summable_neg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (r : ℕ) :
    Summable (fun k : ℕ => poisPMF α (k + r) * poisPMF β k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (poisPMF_nonneg hα _) (poisPMF_nonneg hβ k))
    (fun k => mul_le_of_le_one_left (poisPMF_nonneg hβ k) (poisPMF_le_one hα _))
    (poisPMF_summable β)

lemma skellamPMF_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℤ) :
    0 ≤ skellamPMF α β z := by
  unfold skellamPMF
  split_ifs
  · exact tsum_nonneg (fun k => mul_nonneg (poisPMF_nonneg hα k) (poisPMF_nonneg hβ _))
  · exact tsum_nonneg (fun k => mul_nonneg (poisPMF_nonneg hα _) (poisPMF_nonneg hβ k))

lemma poisPMF_add_le {γ : ℝ} (hγ : 0 ≤ γ) (k r : ℕ) :
    poisPMF γ (k + r) ≤ poisPMF γ k * (γ ^ r / (r.factorial : ℝ)) := by
  unfold poisPMF
  have hchoose : 1 ≤ Nat.choose (k + r) r := Nat.choose_pos (Nat.le_add_left r k)
  have hfac : k.factorial * r.factorial ≤ (k + r).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r k)
    rw [Nat.add_sub_cancel] at hmul
    nlinarith
  have hfacR : (k.factorial : ℝ) * (r.factorial : ℝ) ≤ ((k + r).factorial : ℝ) := by
    exact_mod_cast hfac
  have hnum : Real.exp (-γ) * γ ^ (k + r) = (Real.exp (-γ) * γ ^ k) * γ ^ r := by
    rw [pow_add]; ring
  rw [hnum, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfacR

/-- Factorial tail bound for the Skellam PMF: `P(N_I - N_D = z) ≤ (α + β)^|z| / |z|!`. -/
lemma skellamPMF_le_div_factorial {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℤ) :
    skellamPMF α β z ≤ (α + β) ^ z.natAbs / (z.natAbs.factorial : ℝ) := by
  unfold skellamPMF
  split_ifs with hz
  · have hnat : z.toNat = z.natAbs := by omega
    rw [hnat]
    set r := z.natAbs
    have hle : ∀ k : ℕ, poisPMF α k * poisPMF β (k + r) ≤
        poisPMF α k * (β ^ r / (r.factorial : ℝ)) := by
      intro k
      calc poisPMF α k * poisPMF β (k + r)
          ≤ poisPMF α k * (poisPMF β k * (β ^ r / (r.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (poisPMF_add_le hβ k r) (poisPMF_nonneg hα k)
        _ ≤ poisPMF α k * (1 * (β ^ r / (r.factorial : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (poisPMF_nonneg hα k)
            exact mul_le_mul_of_nonneg_right (poisPMF_le_one hβ k) (by positivity)
        _ = poisPMF α k * (β ^ r / (r.factorial : ℝ)) := by ring
    calc ∑' k : ℕ, poisPMF α k * poisPMF β (k + r)
        ≤ ∑' k : ℕ, poisPMF α k * (β ^ r / (r.factorial : ℝ)) :=
          Summable.tsum_le_tsum hle (skellamTerm_summable_nonneg hα hβ r)
            ((poisPMF_summable α).mul_right _)
      _ = (∑' k : ℕ, poisPMF α k) * (β ^ r / (r.factorial : ℝ)) := tsum_mul_right
      _ = β ^ r / (r.factorial : ℝ) := by rw [poisPMF_tsum_one, one_mul]
      _ ≤ (α + β) ^ r / (r.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ (by linarith) r) (by positivity)
  · have hnat : (-z).toNat = z.natAbs := by omega
    rw [hnat]
    set r := z.natAbs
    have hle : ∀ k : ℕ, poisPMF α (k + r) * poisPMF β k ≤
        (α ^ r / (r.factorial : ℝ)) * poisPMF β k := by
      intro k
      calc poisPMF α (k + r) * poisPMF β k
          ≤ (poisPMF α k * (α ^ r / (r.factorial : ℝ))) * poisPMF β k :=
            mul_le_mul_of_nonneg_right (poisPMF_add_le hα k r) (poisPMF_nonneg hβ k)
        _ ≤ (1 * (α ^ r / (r.factorial : ℝ))) * poisPMF β k := by
            apply mul_le_mul_of_nonneg_right _ (poisPMF_nonneg hβ k)
            exact mul_le_mul_of_nonneg_right (poisPMF_le_one hα k) (by positivity)
        _ = (α ^ r / (r.factorial : ℝ)) * poisPMF β k := by ring
    calc ∑' k : ℕ, poisPMF α (k + r) * poisPMF β k
        ≤ ∑' k : ℕ, (α ^ r / (r.factorial : ℝ)) * poisPMF β k :=
          Summable.tsum_le_tsum hle (skellamTerm_summable_neg hα hβ r)
            ((poisPMF_summable β).mul_left _)
      _ = (α ^ r / (r.factorial : ℝ)) * (∑' k : ℕ, poisPMF β k) := tsum_mul_left
      _ = α ^ r / (r.factorial : ℝ) := by rw [poisPMF_tsum_one, mul_one]
      _ ≤ (α + β) ^ r / (r.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hα (by linarith) r) (by positivity)

lemma skellamPMF_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℤ) :
    skellamPMF α β z ≤ 1 := by
  unfold skellamPMF
  split_ifs
  · calc ∑' k : ℕ, poisPMF α k * poisPMF β (k + z.toNat)
        ≤ ∑' k : ℕ, poisPMF α k :=
          Summable.tsum_le_tsum (fun k => mul_le_of_le_one_right (poisPMF_nonneg hα k) (poisPMF_le_one hβ _))
            (skellamTerm_summable_nonneg hα hβ _) (poisPMF_summable α)
      _ = 1 := poisPMF_tsum_one α
  · calc ∑' k : ℕ, poisPMF α (k + (-z).toNat) * poisPMF β k
        ≤ ∑' k : ℕ, poisPMF β k :=
          Summable.tsum_le_tsum (fun k => mul_le_of_le_one_left (poisPMF_nonneg hβ k) (poisPMF_le_one hα _))
            (skellamTerm_summable_neg hα hβ _) (poisPMF_summable β)
      _ = 1 := poisPMF_tsum_one β

/-- Skellam entropy `H(N_I - N_D)` in bits. -/
noncomputable def skellamEntropy (α β : ℝ) : ℝ :=
  ∑' z : ℤ, negPLogP (skellamPMF α β z)

lemma skellamEntropy_summable {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Summable (fun z : ℤ => negPLogP (skellamPMF α β z)) := by
  have hnat : Summable (fun r : ℕ => 2 * Real.sqrt ((α + β) ^ r / (r.factorial : ℝ))) :=
    (sqrt_pow_div_factorial_summable (α + β) (by linarith)).mul_left 2
  have hint : Summable (fun z : ℤ => 2 * Real.sqrt ((α + β) ^ z.natAbs / (z.natAbs.factorial : ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · simpa using hnat
    · simpa using hnat
  refine Summable.of_nonneg_of_le
    (fun z => negPLogP_nonneg_of_mem_Icc (skellamPMF_nonneg hα hβ z) (skellamPMF_le_one hα hβ z))
    (fun z => le_trans (negPLogP_le_two_sqrt (skellamPMF_nonneg hα hβ z) (skellamPMF_le_one hα hβ z))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (skellamPMF_le_div_factorial hα hβ z)) (by norm_num)))
    hint

/-- Limiting finite-block constant `F(α, β)` in Theorem 2 (eq. (15)). -/
noncomputable def F_skellam (α β : ℝ) : ℝ :=
  skellamEntropy α β - negPLogP α - negPLogP β -
    (α + β) * (1 + Real.logb 2 (Real.exp 1) - c_const)

/-- Limiting finite-block Jensen gap `G(r)` in Theorem 2 (eq. (16)). -/
noncomputable def G_skellam (d i lam r : ℝ) : ℝ :=
  lam * F_skellam (r * d) (r * i) - F_skellam (lam * r * d) (lam * r * i)

/-! ## Step 1 of Appendix A: Uniform convergence `H(L) → H(N_I - N_D)` -/

/-- PMF of `L - n = K_I - K_D` on `ℤ` for blocklength `n`. -/
noncomputable def lenDiffPMF (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (z : ℤ) : ℝ :=
  if hz : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) then
    (lengthDist pd pi hpd hpi hp n).pmf ⟨(z + (n : ℤ)).toNat, by omega⟩
  else 0

lemma lenDiffPMF_nonneg (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (z : ℤ) : 0 ≤ lenDiffPMF pd pi hpd hpi hp n z := by
  unfold lenDiffPMF
  split_ifs
  · exact (lengthDist pd pi hpd hpi hp n).nonneg _
  · exact le_rfl

lemma lenDiffPMF_le_one (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (z : ℤ) : lenDiffPMF pd pi hpd hpi hp n z ≤ 1 := by
  unfold lenDiffPMF
  split_ifs with hz
  · have h := Finset.single_le_sum (f := fun k => (lengthDist pd pi hpd hpi hp n).pmf k)
      (fun k _ => (lengthDist pd pi hpd hpi hp n).nonneg k)
      (Finset.mem_univ (⟨(z + (n : ℤ)).toNat, by omega⟩ : Fin (2 * n + 1)))
    linarith [(lengthDist pd pi hpd hpi hp n).sum_one]
  · norm_num

lemma lengthEntropy_eq_sum_lenDiffPMF (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) :
    lengthEntropy pd pi hpd hpi hp n =
      ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), negPLogP (lenDiffPMF pd pi hpd hpi hp n z) := by
  unfold lengthEntropy shannonEntropy
  symm
  refine Finset.sum_bij (fun (z : ℤ) (hz : z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) =>
      (⟨(z + (n : ℤ)).toNat, by simp only [Finset.mem_Icc] at hz; omega⟩ : Fin (2 * n + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun z₁ hz₁ z₂ hz₂ h => by
      simp only [Finset.mem_Icc] at hz₁ hz₂
      have := congrArg Fin.val h; dsimp at this; omega)
    (fun k _ => ⟨(k.val : ℤ) - (n : ℤ), by simp only [Finset.mem_Icc]; omega,
      Fin.ext (by dsimp; omega)⟩)
    (fun z hz => by
      simp only [Finset.mem_Icc] at hz
      simp only [lenDiffPMF, dif_pos hz])

/-- Sum of `editDist` probabilities over edit vectors with at least `r` non-Keep edits is
at most `(n * (pd + pi))^r / r!`. -/
lemma editDist_card_ne_keep_ge_le (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n r : ℕ) :
    ∑ e : Fin n → Edit, (if r ≤ (Finset.univ.filter (fun j : Fin n => e j ≠ Edit.K)).card
        then (editDist pd pi hpd hpi hp n).pmf e else 0) ≤
      ((n : ℝ) * (pd + pi)) ^ r / (r.factorial : ℝ) := by
  -- Every `e` with `≥ r` non-Keep positions contains at least one `r`-subset `S` of non-Keep positions.
  have hpt : ∀ e : Fin n → Edit,
      (if r ≤ (Finset.univ.filter (fun j : Fin n => e j ≠ Edit.K)).card
        then (editDist pd pi hpd hpi hp n).pmf e else 0) ≤
      ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        if ∀ j ∈ S, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0 := by
    intro e
    split_ifs with hcard
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
      have hSmem : S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      have hSall : ∀ j ∈ S, e j ≠ Edit.K := fun j hj => (Finset.mem_filter.mp (hSsub hj)).2
      calc (editDist pd pi hpd hpi hp n).pmf e
          = (if ∀ j ∈ S, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0) := by
            rw [if_pos hSall]
        _ ≤ ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
              if ∀ j ∈ T, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0 :=
            Finset.single_le_sum (f := fun T => if ∀ j ∈ T, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0)
              (fun T _ => by split_ifs; exact (editDist pd pi hpd hpi hp n).nonneg e; exact le_rfl) hSmem
    · exact Finset.sum_nonneg (fun T _ => by split_ifs; exact (editDist pd pi hpd hpi hp n).nonneg e; exact le_rfl)
  -- For a fixed subset `S` of size `r`, the probability that `∀ j ∈ S, e j ≠ K` is `(pd + pi)^r`.
  have hS_prob : ∀ S : Finset (Fin n),
      ∑ e : Fin n → Edit, (if ∀ j ∈ S, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0) =
        (pd + pi) ^ S.card := by
    intro S
    have hfac : ∀ e : Fin n → Edit,
        (if ∀ j ∈ S, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0) =
        ∏ j : Fin n, (if j ∈ S then (if e j ≠ Edit.K then editProb1 pd pi (e j) else 0)
                      else editProb1 pd pi (e j)) := by
      intro e
      by_cases hall : ∀ j ∈ S, e j ≠ Edit.K
      · rw [if_pos hall]
        change ∏ j : Fin n, editProb1 pd pi (e j) = _
        refine Finset.prod_congr rfl (fun j _ => ?_)
        split_ifs with hj hne
        · rfl
        · exact absurd (hall j hj) hne
        · rfl
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨j₀, hj₀S, hj₀K⟩ := hall
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j₀)
        simp [hj₀S, hj₀K]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (j : Fin n) (x : Edit) =>
      if j ∈ S then (if x ≠ Edit.K then editProb1 pd pi x else 0) else editProb1 pd pi x)]
    have hinner' : ∀ j : Fin n,
        ∑ x : Edit, (if j ∈ S then (if x ≠ Edit.K then editProb1 pd pi x else 0) else editProb1 pd pi x) =
        if j ∈ S then pd + pi else 1 := by
      intro j
      split_ifs with hj
      · have h3 : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := by decide
        rw [h3]; simp [editProb1]
      · exact editProb1_sum_one pd pi
    simp_rw [hinner']
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : (Finset.univ.filter (fun j : Fin n => j ∈ S)) = S := by ext j; simp
    rw [hfilt]
  calc ∑ e : Fin n → Edit, (if r ≤ (Finset.univ.filter (fun j : Fin n => e j ≠ Edit.K)).card
          then (editDist pd pi hpd hpi hp n).pmf e else 0)
      ≤ ∑ e : Fin n → Edit, ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          if ∀ j ∈ S, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0 :=
        Finset.sum_le_sum (fun e _ => hpt e)
    _ = ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          ∑ e : Fin n → Edit, if ∀ j ∈ S, e j ≠ Edit.K then (editDist pd pi hpd hpi hp n).pmf e else 0 :=
        Finset.sum_comm
    _ = ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), (pd + pi) ^ r := by
        refine Finset.sum_congr rfl (fun S hS => ?_)
        rw [hS_prob S, (Finset.mem_powersetCard.mp hS).2]
    _ = (Nat.choose n r : ℝ) * (pd + pi) ^ r := by
        simp [Finset.card_powersetCard, Fintype.card_fin]
    _ ≤ ((n : ℝ) ^ r / (r.factorial : ℝ)) * (pd + pi) ^ r := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) r)
        rw [le_div_iff₀ (by positivity)]
        have hnat : Nat.choose n r * r.factorial ≤ n ^ r := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow n r
        exact_mod_cast hnat
    _ = ((n : ℝ) * (pd + pi)) ^ r / (r.factorial : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]

/-- Factorial tail bound for `lenDiffPMF`: `P(L - n = z) ≤ (n (p_d + p_i))^|z| / |z|!`. -/
lemma lenDiffPMF_le_div_factorial (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (z : ℤ) :
    lenDiffPMF pd pi hpd hpi hp n z ≤ ((n : ℝ) * (pd + pi)) ^ z.natAbs / (z.natAbs.factorial : ℝ) := by
  unfold lenDiffPMF
  split_ifs with hz
  · simp only [lengthDist, ProbDist.map]
    refine le_trans (Finset.sum_le_sum (fun e _ => ?_))
      (editDist_card_ne_keep_ge_le pd pi hpd hpi hp n z.natAbs)
    split_ifs with he hge
    · exact le_rfl
    · exfalso
      -- `∑ i, editLen (e i) = (z + n).toNat` implies `|z| ≤ #{i | e i ≠ K}`.
      have hlen : ∑ j : Fin n, editLen (e j) = (z + (n : ℤ)).toNat := congrArg Fin.val he
      have hdiff : ((∑ j : Fin n, editLen (e j) : ℕ) : ℤ) - (n : ℤ) = z := by omega
      have hsum_eq : ((∑ j : Fin n, editLen (e j) : ℕ) : ℤ) - (n : ℤ) =
          ∑ j : Fin n, ((editLen (e j) : ℤ) - 1) := by
        push_cast
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp
      have habs : (z.natAbs : ℤ) ≤ ∑ j : Fin n, |(editLen (e j) : ℤ) - 1| := by
        rw [← Int.abs_eq_natAbs, ← hdiff, hsum_eq]
        exact Finset.abs_sum_le_sum_abs _ _
      have hcnt : ∑ j : Fin n, |(editLen (e j) : ℤ) - 1| =
          ((Finset.univ.filter (fun j : Fin n => e j ≠ Edit.K)).card : ℤ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        cases e j <;> decide
      omega
    · exact (editDist pd pi hpd hpi hp n).nonneg e
    · exact le_rfl
  · positivity

/-- Multinomial PMF for `(k, l)` deletions and replacements in `n` trials. -/
noncomputable def multPMF (pd pi : ℝ) (n k l : ℕ) : ℝ :=
  if k + l ≤ n then
    ((n.factorial : ℝ) / ((k.factorial : ℝ) * (l.factorial : ℝ) * ((n - k - l).factorial : ℝ))) *
      pd ^ k * pi ^ l * (1 - pd - pi) ^ (n - k - l)
  else 0

lemma multPMF_nonneg {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n k l : ℕ) : 0 ≤ multPMF pd pi n k l := by
  unfold multPMF
  split_ifs
  · have : 0 ≤ 1 - pd - pi := by linarith
    positivity
  · exact le_rfl

lemma multPMF_le_div_factorial {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n k l : ℕ) :
    multPMF pd pi n k l ≤
      (((n : ℝ) * pd) ^ k / (k.factorial : ℝ)) * (((n : ℝ) * pi) ^ l / (l.factorial : ℝ)) := by
  unfold multPMF
  split_ifs with hkl
  · have h1m : (1 - pd - pi) ^ (n - k - l) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hdesc : (n.factorial : ℝ) / ((n - k - l).factorial : ℝ) ≤ (n : ℝ) ^ (k + l) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : n.factorial ≤ n ^ (k + l) * (n - (k + l)).factorial := by
        have h1 : n.descFactorial (k + l) * (n - (k + l)).factorial = n.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k + l).factorial]
          exact Nat.choose_mul_factorial_mul_factorial hkl
        have h2 := Nat.descFactorial_le_pow n (k + l)
        nlinarith
      have hsub : n - k - l = n - (k + l) := by omega
      rw [hsub]; exact_mod_cast hnat
    calc ((n.factorial : ℝ) / ((k.factorial : ℝ) * (l.factorial : ℝ) * ((n - k - l).factorial : ℝ))) *
            pd ^ k * pi ^ l * (1 - pd - pi) ^ (n - k - l)
        ≤ ((n.factorial : ℝ) / ((k.factorial : ℝ) * (l.factorial : ℝ) * ((n - k - l).factorial : ℝ))) *
            pd ^ k * pi ^ l * 1 := by
          apply mul_le_mul_of_nonneg_left h1m; positivity
      _ = ((n.factorial : ℝ) / ((n - k - l).factorial : ℝ)) *
            (pd ^ k / (k.factorial : ℝ)) * (pi ^ l / (l.factorial : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (k + l) * (pd ^ k / (k.factorial : ℝ)) * (pi ^ l / (l.factorial : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hdesc (by positivity)
      _ = (((n : ℝ) * pd) ^ k / (k.factorial : ℝ)) * (((n : ℝ) * pi) ^ l / (l.factorial : ℝ)) := by
          rw [pow_add, mul_pow, mul_pow]; ring
  · positivity

/-- Number of edit vectors `e : Fin n → Edit` with exactly `k` deletions and `l` replacements. -/
lemma card_edit_counts (n k l : ℕ) (hkl : k + l ≤ n) :
    ((Finset.univ : Finset (Fin n → Edit)).filter (fun e =>
      (Finset.univ.filter (fun j => e j = Edit.D)).card = k ∧
      (Finset.univ.filter (fun j => e j = Edit.I)).card = l)).card =
      Nat.choose n k * Nat.choose (n - k) l := by
  -- Bijection with pairs `(S, T)` where `S ⊆ univ` has size `k` and `T ⊆ univ \ S` has size `l`.
  set F := (Finset.univ : Finset (Fin n → Edit)).filter (fun e =>
      (Finset.univ.filter (fun j => e j = Edit.D)).card = k ∧
      (Finset.univ.filter (fun j => e j = Edit.I)).card = l)
  set G := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).sigma (fun S =>
      Finset.powersetCard l ((Finset.univ : Finset (Fin n)) \ S))
  have hcardG : G.card = Nat.choose n k * Nat.choose (n - k) l := by
    rw [Finset.card_sigma]
    calc ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            (Finset.powersetCard l ((Finset.univ : Finset (Fin n)) \ S)).card
        = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), Nat.choose (n - k) l := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
      _ = Nat.choose n k * Nat.choose (n - k) l := by
          simp [Finset.card_powersetCard, Fintype.card_fin]
  rw [← hcardG]
  refine Finset.card_bij
    (fun e _ => ⟨Finset.univ.filter (fun j => e j = Edit.D),
                 Finset.univ.filter (fun j => e j = Edit.I)⟩)
    (fun e he => by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [G, Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, he.1⟩, ⟨?_, he.2⟩⟩
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
      intro hD; rw [hj] at hD; exact absurd hD (by decide))
    (fun e₁ _ e₂ _ h => by
      have h1 : Finset.univ.filter (fun j => e₁ j = Edit.D) =
                Finset.univ.filter (fun j => e₂ j = Edit.D) := congrArg Sigma.fst h
      have h2 : Finset.univ.filter (fun j => e₁ j = Edit.I) =
                Finset.univ.filter (fun j => e₂ j = Edit.I) := by
        simpa using congrArg Sigma.snd h
      funext j
      have hD : e₁ j = Edit.D ↔ e₂ j = Edit.D := by
        have := Finset.ext_iff.mp h1 j; simpa using this
      have hI : e₁ j = Edit.I ↔ e₂ j = Edit.I := by
        have := Finset.ext_iff.mp h2 j; simpa using this
      cases he1 : e₁ j <;> cases he2 : e₂ j <;> simp_all)
    (fun ⟨S, T⟩ hST => by
      simp only [G, Finset.mem_sigma, Finset.mem_powersetCard] at hST
      refine ⟨fun j => if j ∈ S then Edit.D else if j ∈ T then Edit.I else Edit.K, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        have hSfilt : Finset.univ.filter (fun j => (if j ∈ S then Edit.D else if j ∈ T then Edit.I else Edit.K) = Edit.D) = S := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        have hTfilt : Finset.univ.filter (fun j => (if j ∈ S then Edit.D else if j ∈ T then Edit.I else Edit.K) = Edit.I) = T := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hjS : j ∈ S
          · rw [if_pos hjS]; simp only [reduceCtorEq, false_iff]
            intro hjT; have := hST.2.1 hjT; simp [hjS] at this
          · rw [if_neg hjS]; split_ifs <;> simp_all
        rw [hSfilt, hTfilt]; exact ⟨hST.1.2, hST.2.2⟩
      · apply Sigma.ext
        · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        · apply heq_of_eq
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hjS : j ∈ S
          · rw [if_pos hjS]; simp only [reduceCtorEq, false_iff]
            intro hjT; have := hST.2.1 hjT; simp [hjS] at this
          · rw [if_neg hjS]; split_ifs <;> simp_all)

/-- Exact decomposition of `lenDiffPMF` into multinomial probabilities. -/
lemma lenDiffPMF_eq_sum_multPMF (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (z : ℤ) :
    lenDiffPMF pd pi hpd hpi hp n z =
      if 0 ≤ z then
        ∑ k ∈ Finset.range (n + 1), multPMF pd pi n k (k + z.toNat)
      else
        ∑ k ∈ Finset.range (n + 1), multPMF pd pi n (k + (-z).toNat) k := by
  have hprob_e : ∀ (e : Fin n → Edit),
      (editDist pd pi hpd hpi hp n).pmf e =
      pd ^ (Finset.univ.filter (fun j => e j = Edit.D)).card *
      pi ^ (Finset.univ.filter (fun j => e j = Edit.I)).card *
      (1 - pd - pi) ^ (n - (Finset.univ.filter (fun j => e j = Edit.D)).card -
        (Finset.univ.filter (fun j => e j = Edit.I)).card) := by
    intro e
    set nD := (Finset.univ.filter (fun j => e j = Edit.D)).card
    set nI := (Finset.univ.filter (fun j => e j = Edit.I)).card
    set nK := (Finset.univ.filter (fun j => e j = Edit.K)).card
    have hsum_card : nD + nI + nK = n := by
      have h1 : Finset.univ = (Finset.univ.filter (fun j => e j = Edit.D)) ∪
          ((Finset.univ.filter (fun j => e j = Edit.I)) ∪
           (Finset.univ.filter (fun j => e j = Edit.K))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        cases e j <;> simp
      have hdisj1 : Disjoint (Finset.univ.filter (fun j => e j = Edit.D))
          ((Finset.univ.filter (fun j => e j = Edit.I)) ∪ (Finset.univ.filter (fun j => e j = Edit.K))) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj1 hj2
        rcases hj2 with h | h <;> rw [hj1] at h <;> exact absurd h (by decide)
      have hdisj2 : Disjoint (Finset.univ.filter (fun j => e j = Edit.I))
          (Finset.univ.filter (fun j => e j = Edit.K)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        rw [hj1] at hj2; exact absurd hj2 (by decide)
      have hc : (Finset.univ : Finset (Fin n)).card = nD + (nI + nK) := by
        conv_lhs => rw [h1]
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
      simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
    have hnK : nK = n - nD - nI := by omega
    change ∏ j : Fin n, editProb1 pd pi (e j) = _
    have hprod_split :
        ∏ j : Fin n, editProb1 pd pi (e j) =
        (∏ j ∈ Finset.univ.filter (fun j => e j = Edit.D), editProb1 pd pi (e j)) *
        (∏ j ∈ Finset.univ.filter (fun j => e j = Edit.I), editProb1 pd pi (e j)) *
        (∏ j ∈ Finset.univ.filter (fun j => e j = Edit.K), editProb1 pd pi (e j)) := by
      have h1 : Finset.univ = (Finset.univ.filter (fun j => e j = Edit.D)) ∪
          ((Finset.univ.filter (fun j => e j = Edit.I)) ∪
           (Finset.univ.filter (fun j => e j = Edit.K))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        cases e j <;> simp
      have hdisj1 : Disjoint (Finset.univ.filter (fun j => e j = Edit.D))
          ((Finset.univ.filter (fun j => e j = Edit.I)) ∪ (Finset.univ.filter (fun j => e j = Edit.K))) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj1 hj2
        rcases hj2 with h | h <;> rw [hj1] at h <;> exact absurd h (by decide)
      have hdisj2 : Disjoint (Finset.univ.filter (fun j => e j = Edit.I))
          (Finset.univ.filter (fun j => e j = Edit.K)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        rw [hj1] at hj2; exact absurd hj2 (by decide)
      conv_lhs => rw [h1]
      rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, mul_assoc]
    rw [hprod_split, ← hnK]
    have hD : ∏ j ∈ Finset.univ.filter (fun j => e j = Edit.D), editProb1 pd pi (e j) = pd ^ nD := by
      have hcongr : ∏ j ∈ Finset.univ.filter (fun j => e j = Edit.D), editProb1 pd pi (e j) =
          ∏ _j ∈ Finset.univ.filter (fun j => e j = Edit.D), pd :=
        Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl)
      rw [hcongr, Finset.prod_const]
    have hI : ∏ j ∈ Finset.univ.filter (fun j => e j = Edit.I), editProb1 pd pi (e j) = pi ^ nI := by
      have hcongr : ∏ j ∈ Finset.univ.filter (fun j => e j = Edit.I), editProb1 pd pi (e j) =
          ∏ _j ∈ Finset.univ.filter (fun j => e j = Edit.I), pi :=
        Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl)
      rw [hcongr, Finset.prod_const]
    have hK : ∏ j ∈ Finset.univ.filter (fun j => e j = Edit.K), editProb1 pd pi (e j) = (1 - pd - pi) ^ nK := by
      have hcongr : ∏ j ∈ Finset.univ.filter (fun j => e j = Edit.K), editProb1 pd pi (e j) =
          ∏ _j ∈ Finset.univ.filter (fun j => e j = Edit.K), (1 - pd - pi) :=
        Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl)
      rw [hcongr, Finset.prod_const]
    rw [hD, hI, hK]
  -- Helper: sum of `editDist.pmf e` over fixed `(k, l)` equals `multPMF pd pi n k l`.
  have hsum_kl : ∀ k l : ℕ,
      ∑ e : Fin n → Edit, (if (Finset.univ.filter (fun j => e j = Edit.D)).card = k ∧
          (Finset.univ.filter (fun j => e j = Edit.I)).card = l
        then (editDist pd pi hpd hpi hp n).pmf e else 0) = multPMF pd pi n k l := by
    intro k l
    by_cases hkl : k + l ≤ n
    · rw [← Finset.sum_filter]
      have hconst : ∀ e ∈ (Finset.univ : Finset (Fin n → Edit)).filter (fun e =>
          (Finset.univ.filter (fun j => e j = Edit.D)).card = k ∧
          (Finset.univ.filter (fun j => e j = Edit.I)).card = l),
          (editDist pd pi hpd hpi hp n).pmf e = pd ^ k * pi ^ l * (1 - pd - pi) ^ (n - k - l) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [hprob_e e, he.1, he.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_edit_counts n k l hkl]
      unfold multPMF; rw [if_pos hkl]
      have hchoose_eq : ((Nat.choose n k * Nat.choose (n - k) l : ℕ) : ℝ) =
          (n.factorial : ℝ) / ((k.factorial : ℝ) * (l.factorial : ℝ) * ((n - k - l).factorial : ℝ)) := by
        have h1 : Nat.choose n k * k.factorial * (n - k).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        have h2 : Nat.choose (n - k) l * l.factorial * (n - k - l).factorial = (n - k).factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        have h3 : Nat.choose n k * Nat.choose (n - k) l * (k.factorial * l.factorial * (n - k - l).factorial) =
            n.factorial := by
          calc Nat.choose n k * Nat.choose (n - k) l * (k.factorial * l.factorial * (n - k - l).factorial)
              = (Nat.choose n k * k.factorial) * (Nat.choose (n - k) l * l.factorial * (n - k - l).factorial) := by ring
            _ = (Nat.choose n k * k.factorial) * (n - k).factorial := by rw [h2]
            _ = n.factorial := h1
        have h3R : ((Nat.choose n k * Nat.choose (n - k) l : ℕ) : ℝ) *
            ((k.factorial : ℝ) * (l.factorial : ℝ) * ((n - k - l).factorial : ℝ)) = (n.factorial : ℝ) := by
          exact_mod_cast h3
        rw [eq_div_iff (by positivity)]; exact h3R
      rw [hchoose_eq]; ring
    · unfold multPMF; rw [if_neg hkl]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [if_neg]
      rintro ⟨hk, hl⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j => e j = Edit.D))
          (Finset.univ.filter (fun j => e j = Edit.I)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        rw [hj1] at hj2; exact absurd hj2 (by decide)
      have hle : k + l ≤ n := by
        rw [← hk, ← hl, ← Finset.card_union_of_disjoint hdisj]
        exact le_trans (Finset.card_le_univ _) (by simp)
      omega
  -- Helper: `∑ j, editLen (e j) = n + nI - nD`.
  have hlen_eq : ∀ e : Fin n → Edit,
      ((∑ j : Fin n, editLen (e j) : ℕ) : ℤ) =
        (n : ℤ) + ((Finset.univ.filter (fun j => e j = Edit.I)).card : ℤ) -
          ((Finset.univ.filter (fun j => e j = Edit.D)).card : ℤ) := by
    intro e
    have h1 : ∀ j : Fin n, (editLen (e j) : ℤ) =
        1 + (if e j = Edit.I then 1 else 0) - (if e j = Edit.D then 1 else 0) := by
      intro j; cases e j <;> decide
    push_cast
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_boole]
    simp
  -- Now compare both sides by partitioning by `k = nD` (if `0 ≤ z`) or `k = nI` (if `z < 0`).
  by_cases hz : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)
  · unfold lenDiffPMF; rw [dif_pos hz]
    simp only [lengthDist, ProbDist.map]
    split_ifs with hz0
    · simp_rw [← hsum_kl]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      set nD := (Finset.univ.filter (fun j => e j = Edit.D)).card
      set nI := (Finset.univ.filter (fun j => e j = Edit.I)).card
      have hnD_le : nD < n + 1 := by
        have : nD ≤ n := le_trans (Finset.card_le_univ _) (by simp)
        omega
      have heq_iff : (⟨∑ i : Fin n, editLen (e i), by
            have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
              (fun j _ => show editLen (e j) ≤ 2 by cases e j <;> decide)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; omega⟩ : Fin (2 * n + 1)) =
          ⟨(z + (n : ℤ)).toNat, by omega⟩ ↔ nI = nD + z.toNat := by
        rw [Fin.ext_iff]; dsimp
        have := hlen_eq e
        omega
      by_cases hcond : nI = nD + z.toNat
      · rw [if_pos (heq_iff.mpr hcond)]
        symm
        rw [Finset.sum_eq_single nD]
        · rw [if_pos ⟨rfl, hcond⟩]
        · intro k _ hk; rw [if_neg (fun h => hk h.1.symm)]
        · intro hmem; exact absurd (Finset.mem_range.mpr hnD_le) hmem
      · rw [if_neg (fun h => hcond (heq_iff.mp h))]
        symm
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rw [if_neg]; rintro ⟨rfl, h2⟩; exact hcond h2
    · simp_rw [← hsum_kl]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      set nD := (Finset.univ.filter (fun j => e j = Edit.D)).card
      set nI := (Finset.univ.filter (fun j => e j = Edit.I)).card
      have hnI_le : nI < n + 1 := by
        have : nI ≤ n := le_trans (Finset.card_le_univ _) (by simp)
        omega
      have heq_iff : (⟨∑ i : Fin n, editLen (e i), by
            have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
              (fun j _ => show editLen (e j) ≤ 2 by cases e j <;> decide)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; omega⟩ : Fin (2 * n + 1)) =
          ⟨(z + (n : ℤ)).toNat, by omega⟩ ↔ nD = nI + (-z).toNat := by
        rw [Fin.ext_iff]; dsimp
        have := hlen_eq e
        omega
      by_cases hcond : nD = nI + (-z).toNat
      · rw [if_pos (heq_iff.mpr hcond)]
        symm
        rw [Finset.sum_eq_single nI]
        · rw [if_pos ⟨hcond, rfl⟩]
        · intro k _ hk; rw [if_neg (fun h => hk h.2.symm)]
        · intro hmem; exact absurd (Finset.mem_range.mpr hnI_le) hmem
      · rw [if_neg (fun h => hcond (heq_iff.mp h))]
        symm
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rw [if_neg]; rintro ⟨h1, rfl⟩; exact hcond h1
  · unfold lenDiffPMF; rw [dif_neg hz]
    split_ifs with hz0
    · symm; refine Finset.sum_eq_zero (fun k _ => ?_)
      unfold multPMF; rw [if_neg]; omega
    · symm; refine Finset.sum_eq_zero (fun k _ => ?_)
      unfold multPMF; rw [if_neg]; omega

/-- Uniform convergence of `(1 - x/n)^(n - m) → exp(-x)` for `x ∈ [0, R]`. -/
lemma pow_one_sub_div_uniform (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ x : ℝ, 0 ≤ x → x ≤ R →
      |(1 - x / (n : ℝ)) ^ (n - m) - Real.exp (-x)| ≤ ε := by
  intro ε hε
  set C : ℝ := (m : ℝ) * R + 2 * R ^ 2 + 1
  set N0 : ℕ := max (max (Nat.ceil (2 * R) + 1) (m + 1)) (Nat.ceil (C / ε) + 1)
  refine ⟨N0, fun n hn x hx0 hxR => ?_⟩
  have hm_le : m ≤ n := le_trans (le_trans (by omega : m ≤ m + 1) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_trans (by omega : 1 ≤ m + 1) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
    exact_mod_cast this
  have h2R : 2 * R ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2 * R) + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have h2 := Nat.le_ceil (2 * R)
    have h3 : (Nat.ceil (2 * R) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * R) ≤ n)
    linarith
  have hCeps : C / ε ≤ (n : ℝ) := by
    have h1 : Nat.ceil (C / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 := Nat.le_ceil (C / ε)
    have h3 : (Nat.ceil (C / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (C / ε) ≤ n)
    linarith
  set u : ℝ := x / (n : ℝ)
  have hu0 : 0 ≤ u := div_nonneg hx0 (le_of_lt hn_pos)
  have hu_half : u ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_ub : Real.log (1 - u) ≤ -u := by
    have := Real.log_le_sub_one_of_pos h1mu_pos; linarith
  have hlog_lb : -(u + 2 * u ^ 2) ≤ Real.log (1 - u) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1mu_pos)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [ne_of_gt h1mu_pos]; ring
    rw [h2] at h1
    have h3 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [div_le_iff₀ h1mu_pos]
      nlinarith
    linarith
  have hnm_nn : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnm_eq : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
  have hexp_eq : (1 - u) ^ (n - m) = Real.exp (((n - m : ℕ) : ℝ) * Real.log (1 - u)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mu_pos, mul_comm]
  set A : ℝ := ((n - m : ℕ) : ℝ) * Real.log (1 - u)
  have hA_nonpos : A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnm_nn (by linarith)
  have hB_nonpos : -x ≤ 0 := by linarith
  -- Mean value bound: for `a, b ≤ 0`, `|exp a - exp b| ≤ |a - b|`.
  have hexp_lip : |Real.exp A - Real.exp (-x)| ≤ |A - (-x)| := by
    have hdiff_le : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
      intro a b hab hb0
      have h1 : Real.exp a ≥ Real.exp b * (1 + (a - b)) := by
        have h2 := Real.add_one_le_exp (a - b)
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos b))
        rw [← Real.exp_add] at h3
        have : b + (a - b) = a := by ring
        rw [this] at h3
        linarith
      have h4 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb0
      nlinarith
    rcases le_total A (-x) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)),
          abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hdiff_le A (-x) hle hB_nonpos]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
          abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hdiff_le (-x) A hle hA_nonpos]
  rw [hexp_eq]
  refine le_trans hexp_lip ?_
  have hA_ub : A - (-x) ≤ (m : ℝ) * u := by
    have h1 : A ≤ ((n - m : ℕ) : ℝ) * (-u) := mul_le_mul_of_nonneg_left hlog_ub hnm_nn
    have h2 : ((n - m : ℕ) : ℝ) * (-u) = -x + (m : ℝ) * u := by
      rw [hnm_eq]; simp only [u]; field_simp [ne_of_gt hn_pos]; ring
    linarith
  have hA_lb : -(2 * (n : ℝ) * u ^ 2) ≤ A - (-x) := by
    have h1 : ((n - m : ℕ) : ℝ) * (-(u + 2 * u ^ 2)) ≤ A := mul_le_mul_of_nonneg_left hlog_lb hnm_nn
    have h2 : ((n - m : ℕ) : ℝ) * (-(u + 2 * u ^ 2)) + x =
        (m : ℝ) * u + (m : ℝ) * (2 * u ^ 2) - 2 * (n : ℝ) * u ^ 2 := by
      rw [hnm_eq]; simp only [u]; field_simp [ne_of_gt hn_pos]; ring
    have h3 : 0 ≤ (m : ℝ) * u + (m : ℝ) * (2 * u ^ 2) := by positivity
    linarith
  have hbound : |A - (-x)| ≤ C / (n : ℝ) := by
    rw [abs_le]
    have hmu : (m : ℝ) * u ≤ C / (n : ℝ) := by
      simp only [u, C]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
      nlinarith
    have h2nu : 2 * (n : ℝ) * u ^ 2 ≤ C / (n : ℝ) := by
      have heq : 2 * (n : ℝ) * u ^ 2 = 2 * x ^ 2 / (n : ℝ) := by
        simp only [u]; field_simp [ne_of_gt hn_pos]
      rw [heq, div_le_div_iff_of_pos_right hn_pos]
      have hx2 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx0 hxR 2
      simp only [C]; nlinarith
    constructor <;> linarith
  calc |A - (-x)| ≤ C / (n : ℝ) := hbound
    _ ≤ ε := by
        rw [div_le_iff₀ hn_pos]
        have := (div_le_iff₀ hε).mp hCeps
        linarith

/-- Uniform convergence of `multPMF (α/n) (β/n) n k l → poisPMF α k * poisPMF β l` on `[0, R]²`. -/
lemma multPMF_tendsto_uniform (R : ℝ) (hR : 0 ≤ R) (k l : ℕ) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ α β : ℝ, 0 ≤ α → α ≤ R → 0 ≤ β → β ≤ R →
      |multPMF (α / (n : ℝ)) (β / (n : ℝ)) n k l - poisPMF α k * poisPMF β l| ≤ ε := by
  intro ε hε
  -- For `n ≥ k + l`, `multPMF (α/n) (β/n) n k l = (desc(n, k+l)/n^(k+l)) * (α^k/k!) * (β^l/l!) * (1 - (α+β)/n)^(n-k-l)`.
  set M : ℝ := (R ^ k / (k.factorial : ℝ)) * (R ^ l / (l.factorial : ℝ)) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := pow_one_sub_div_uniform (2 * R) (by linarith) (k + l) (ε / (2 * M)) (by positivity)
  -- Also `1 - desc(n, m) / n^m ≤ m^2 / n` for `n ≥ m` (since `∏_{j<m} (1 - j/n) ≥ 1 - ∑_{j<m} j/n ≥ 1 - m^2/n`).
  set m := k + l
  set N2 : ℕ := max (m + 1) (Nat.ceil (2 * M * ((m : ℝ) ^ 2 + 1) / ε) + 1)
  refine ⟨max N1 N2, fun n hn α β hα0 hαR hβ0 hβR => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hkl : k + l ≤ n := le_trans (by omega : k + l ≤ m + 1) (le_trans (le_max_left _ _) hn2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by omega : 1 ≤ m + 1) (le_trans (le_max_left _ _) hn2)
    exact_mod_cast this
  have hsub : n - k - l = n - m := by omega
  set P : ℝ := (α ^ k / (k.factorial : ℝ)) * (β ^ l / (l.factorial : ℝ))
  have hP_nn : 0 ≤ P := by positivity
  have hP_le : P ≤ M := by
    have h1 : α ^ k / (k.factorial : ℝ) ≤ R ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hα0 hαR k) (by positivity)
    have h2 : β ^ l / (l.factorial : ℝ) ≤ R ^ l / (l.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ0 hβR l) (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    simp only [M]; linarith
  set D : ℝ := ((Nat.descFactorial n m : ℕ) : ℝ) / (n : ℝ) ^ m
  have hD_le1 : D ≤ 1 := by
    rw [div_le_one (pow_pos hn_pos m)]
    exact_mod_cast Nat.descFactorial_le_pow n m
  have hD_ge : 1 - ((m : ℝ) ^ 2) / (n : ℝ) ≤ D := by
    -- Induction on `j ≤ m`: `desc(n, j) / n^j ≥ 1 - j^2 / n`.
    have hind : ∀ j : ℕ, j ≤ n → 1 - ((j : ℝ) ^ 2) / (n : ℝ) ≤ ((Nat.descFactorial n j : ℕ) : ℝ) / (n : ℝ) ^ j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hih := ih (by omega)
        have hstep : ((Nat.descFactorial n (j + 1) : ℕ) : ℝ) / (n : ℝ) ^ (j + 1) =
            (((Nat.descFactorial n j : ℕ) : ℝ) / (n : ℝ) ^ j) * (1 - (j : ℝ) / (n : ℝ)) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ n), pow_succ]
          field_simp [ne_of_gt hn_pos]
        rw [hstep]
        have h1mj : 0 ≤ 1 - (j : ℝ) / (n : ℝ) := by
          have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
          rw [sub_nonneg, div_le_one hn_pos]; exact this
        have hmul := mul_le_mul_of_nonneg_right hih h1mj
        have hpoly : 1 - (((j + 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) ≤
            (1 - (j : ℝ) ^ 2 / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)) := by
          push_cast
          have h1 : (1 - (j : ℝ) ^ 2 / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)) -
              (1 - ((j : ℝ) + 1) ^ 2 / (n : ℝ)) =
              ((j : ℝ) + 1) / (n : ℝ) + (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
            field_simp [ne_of_gt hn_pos]; ring
          have h2 : 0 ≤ ((j : ℝ) + 1) / (n : ℝ) + (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
          linarith
        exact le_trans hpoly hmul
    exact hind m hkl
  have hmult_eq : multPMF (α / (n : ℝ)) (β / (n : ℝ)) n k l =
      D * P * (1 - (α + β) / (n : ℝ)) ^ (n - m) := by
    unfold multPMF; rw [if_pos hkl, hsub]
    have hdesc_eq : (n.factorial : ℝ) / ((n - m).factorial : ℝ) = (Nat.descFactorial n m : ℝ) := by
      rw [div_eq_iff (by positivity)]
      have h1 : n.descFactorial m * (n - m).factorial = n.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m.factorial]
        exact Nat.choose_mul_factorial_mul_factorial hkl
      exact_mod_cast h1.symm
    have h1sub : 1 - α / (n : ℝ) - β / (n : ℝ) = 1 - (α + β) / (n : ℝ) := by ring
    rw [h1sub, div_pow, div_pow]
    simp only [D, P, m]
    rw [pow_add, ← hdesc_eq]
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]; simp only [m]; ring
  have hpois_eq : poisPMF α k * poisPMF β l = P * Real.exp (-(α + β)) := by
    unfold poisPMF; simp only [P]
    rw [neg_add, Real.exp_add]; ring
  rw [hmult_eq, hpois_eq]
  have hE := hN1 n hn1 (α + β) (by linarith) (by linarith)
  have hexp_le1 : Real.exp (-(α + β)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hD_nn : 0 ≤ D := by positivity
  have hsplit : D * P * (1 - (α + β) / (n : ℝ)) ^ (n - m) - P * Real.exp (-(α + β)) =
      D * P * ((1 - (α + β) / (n : ℝ)) ^ (n - m) - Real.exp (-(α + β))) +
      (D - 1) * P * Real.exp (-(α + β)) := by ring
  rw [hsplit]
  have hterm1 : |D * P * ((1 - (α + β) / (n : ℝ)) ^ (n - m) - Real.exp (-(α + β)))| ≤ ε / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hD_nn, abs_of_nonneg hP_nn]
    calc D * P * |(1 - (α + β) / (n : ℝ)) ^ (n - m) - Real.exp (-(α + β))|
        ≤ 1 * M * (ε / (2 * M)) := by
          apply mul_le_mul (mul_le_mul hD_le1 hP_le hP_nn (by norm_num)) hE (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [ne_of_gt hM_pos]
  have hterm2 : |(D - 1) * P * Real.exp (-(α + β))| ≤ ε / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hP_nn, abs_of_pos (Real.exp_pos _)]
    have hD_diff : |D - 1| ≤ ((m : ℝ) ^ 2) / (n : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hD_le1)]; linarith
    have hn_ge : 2 * M * ((m : ℝ) ^ 2 + 1) / ε ≤ (n : ℝ) := by
      have h1 : Nat.ceil (2 * M * ((m : ℝ) ^ 2 + 1) / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn2
      have h2 := Nat.le_ceil (2 * M * ((m : ℝ) ^ 2 + 1) / ε)
      have h3 : (Nat.ceil (2 * M * ((m : ℝ) ^ 2 + 1) / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_of_succ_le h1)
      linarith
    have hdm : ((m : ℝ) ^ 2) / (n : ℝ) * M ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have := (div_le_iff₀ hε).mp hn_ge
      nlinarith
    calc |D - 1| * P * Real.exp (-(α + β))
        ≤ (((m : ℝ) ^ 2) / (n : ℝ)) * M * 1 := by
          apply mul_le_mul (mul_le_mul hD_diff hP_le hP_nn (by positivity)) hexp_le1
            (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = ((m : ℝ) ^ 2) / (n : ℝ) * M := by ring
      _ ≤ ε / 2 := hdm
  exact le_trans (abs_add_le _ _) (by linarith)

set_option maxHeartbeats 600000 in
/-- Step 1 of Appendix A: Uniform convergence `H(L) → H(N_I - N_D)` on `[0, R]²`. -/
theorem lengthEntropy_tendsto_skellamEntropy_uniform (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ (n : ℕ) (hn : N0 ≤ n) (α β : ℝ)
      (hα0 : 0 ≤ α) (hαR : α ≤ R) (hβ0 : 0 ≤ β) (hβR : β ≤ R)
      (hp : α / (n : ℝ) + β / (n : ℝ) ≤ 1),
      |lengthEntropy (α / (n : ℝ)) (β / (n : ℝ)) (by positivity) (by positivity) hp n -
        skellamEntropy α β| ≤ ε := by
  intro ε hε
  -- Step A: choose `Z : ℕ` so that the uniform tail `∑_{|z| > Z} 2 √((2R)^|z| / |z|!) ≤ ε / 6`.
  have hsum_tail : Summable (fun r : ℕ => 2 * Real.sqrt ((2 * R) ^ r / (r.factorial : ℝ))) :=
    (sqrt_pow_div_factorial_summable (2 * R) (by linarith)).mul_left 2
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) ≤ ε / 12 := by
    have h0 : Filter.Tendsto (fun N : ℕ => ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + N) / ((r + N).factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 := hsum_tail.hasSum.tendsto_sum_nat
      have h2 : ∀ N : ℕ, (∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + N) / ((r + N).factorial : ℝ))) =
          (∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ r / (r.factorial : ℝ))) -
          ∑ r ∈ Finset.range N, 2 * Real.sqrt ((2 * R) ^ r / (r.factorial : ℝ)) := by
        intro N
        have := hsum_tail.sum_add_tsum_nat_add N
        linarith
      simp_rw [h2]
      have hsub := (tendsto_const_nhds (x := ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ r / (r.factorial : ℝ)))).sub h1
      simpa using hsub
    have hmem : Set.Iio (ε / 12) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually hmem)
    refine ⟨N, le_of_lt ?_⟩
    simpa [add_assoc] using hN (N + 1) (by omega)
  -- Step B: uniform continuity of `negPLogP` on `[0, 1]` gives `δ > 0` for `ε / (3 * (2*Z + 1))`.
  have huc := Metric.uniformContinuousOn_iff.mp negPLogP_uniformContinuousOn_Icc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (3 * (2 * (Z : ℝ) + 1))) (by positivity)
  -- Step C: choose `K : ℕ` so that `∑_{k ≥ K} (R^k / k!) ≤ δ / 4` (for truncating `k` in `skellamPMF` and `lenDiffPMF`).
  have hsum_R : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) := by
    have h := (poisPMF_summable R).mul_left (Real.exp R)
    convert h using 1
    ext k; unfold poisPMF
    rw [mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hsum_R_mul : Summable (fun k : ℕ => (R ^ k / (k.factorial : ℝ)) * Real.exp R) :=
    hsum_R.mul_right (Real.exp R)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∑' k : ℕ, (R ^ (k + K) / ((k + K).factorial : ℝ)) * Real.exp R ≤ δ / 4 := by
    have h0 : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, (R ^ (k + N) / ((k + N).factorial : ℝ)) * Real.exp R)
        Filter.atTop (nhds 0) := by
      have h1 := hsum_R_mul.hasSum.tendsto_sum_nat
      have h2 : ∀ N : ℕ, (∑' k : ℕ, (R ^ (k + N) / ((k + N).factorial : ℝ)) * Real.exp R) =
          (∑' k : ℕ, (R ^ k / (k.factorial : ℝ)) * Real.exp R) -
          ∑ k ∈ Finset.range N, (R ^ k / (k.factorial : ℝ)) * Real.exp R := by
        intro N; linarith [hsum_R_mul.sum_add_tsum_nat_add N]
      simp_rw [h2]
      simpa using ((tendsto_const_nhds (x := ∑' k : ℕ, (R ^ k / (k.factorial : ℝ)) * Real.exp R)).sub h1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))
    exact ⟨N, le_of_lt (hN N le_rfl)⟩
  -- Step D: for all `(k, l) ∈ [0, K + Z] × [0, K + Z]`, choose uniform `N_conv` so each `multPMF` is within `δ / (4 * (K + 1))`.
  have hN_pair : ∀ p : Fin (K + Z + 1) × Fin (K + Z + 1),
      ∃ Np : ℕ, ∀ n ≥ Np, ∀ α β : ℝ, 0 ≤ α → α ≤ R → 0 ≤ β → β ≤ R →
        |multPMF (α / (n : ℝ)) (β / (n : ℝ)) n p.1.val p.2.val - poisPMF α p.1.val * poisPMF β p.2.val| ≤
          δ / (4 * ((K : ℝ) + 1)) :=
    fun p => multPMF_tendsto_uniform R hR p.1.val p.2.val (δ / (4 * ((K : ℝ) + 1))) (by positivity)
  choose Np hNp using hN_pair
  set N0 : ℕ := max (max (Z + 1) (K + Z + 1)) (Finset.univ.sup Np)
  refine ⟨N0, fun n hn α β hα0 hαR hβ0 hβR hp => ?_⟩
  have hnZ : Z + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnKZ : K + Z + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set pd := α / (n : ℝ)
  set pi := β / (n : ℝ)
  have hpd : 0 ≤ pd := div_nonneg hα0 (le_of_lt hn_pos)
  have hpi : 0 ≤ pi := div_nonneg hβ0 (le_of_lt hn_pos)
  have hn_pd : (n : ℝ) * pd = α := mul_div_cancel₀ α (ne_of_gt hn_pos)
  have hn_pi : (n : ℝ) * pi = β := mul_div_cancel₀ β (ne_of_gt hn_pos)
  have hn_sum : (n : ℝ) * (pd + pi) = α + β := by rw [mul_add, hn_pd, hn_pi]
  -- 1. For every `z ∈ [-Z, Z]`, `|lenDiffPMF - skellamPMF| < δ`.
  have hpmf_close : ∀ z ∈ Finset.Icc (-(Z : ℤ)) (Z : ℤ),
      |lenDiffPMF pd pi hpd hpi hp n z - skellamPMF α β z| < δ := by
    intro z hz
    simp only [Finset.mem_Icc] at hz
    have hnat_le : z.natAbs ≤ Z := by omega
    rw [lenDiffPMF_eq_sum_multPMF pd pi hpd hpi hp n z]
    unfold skellamPMF
    split_ifs with hz0
    · have htoNat : z.toNat ≤ Z := by omega
      have hK_le : K ≤ n + 1 := by omega
      -- Split `∑_{k < n+1} multPMF` at `K` and `∑'_k poisPMF` at `K`.
      have h1 : ∑ k ∈ Finset.range (n + 1), multPMF pd pi n k (k + z.toNat) =
          (∑ k ∈ Finset.range K, multPMF pd pi n k (k + z.toNat)) +
          (∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n k (k + z.toNat)) := by
        rw [← Finset.sum_range_add_sum_Ico _ hK_le]
      have h2 : (∑' k : ℕ, poisPMF α k * poisPMF β (k + z.toNat)) =
          (∑ k ∈ Finset.range K, poisPMF α k * poisPMF β (k + z.toNat)) +
          (∑' k : ℕ, poisPMF α (k + K) * poisPMF β (k + K + z.toNat)) := by
        have := (skellamTerm_summable_nonneg hα0 hβ0 z.toNat).sum_add_tsum_nat_add K
        simpa [add_assoc] using this.symm
      rw [h1, h2]
      have hmain : |∑ k ∈ Finset.range K, multPMF pd pi n k (k + z.toNat) -
          ∑ k ∈ Finset.range K, poisPMF α k * poisPMF β (k + z.toNat)| ≤ δ / 4 := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.range K, (multPMF pd pi n k (k + z.toNat) - poisPMF α k * poisPMF β (k + z.toNat))|
            ≤ ∑ k ∈ Finset.range K, |multPMF pd pi n k (k + z.toNat) - poisPMF α k * poisPMF β (k + z.toNat)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range K, δ / (4 * ((K : ℝ) + 1)) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have hkK : k < K := Finset.mem_range.mp hk
              let p : Fin (K + Z + 1) × Fin (K + Z + 1) := (⟨k, by omega⟩, ⟨k + z.toNat, by omega⟩)
              have hnp : Np p ≤ n := le_trans (Finset.le_sup (f := Np) (Finset.mem_univ p))
                (le_trans (le_max_right _ _) hn)
              exact hNp p n hnp α β hα0 hαR hβ0 hβR
          _ = (K : ℝ) * (δ / (4 * ((K : ℝ) + 1))) := by simp
          _ ≤ δ / 4 := by
              have hK_le' : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
              calc (K : ℝ) * (δ / (4 * ((K : ℝ) + 1)))
                  ≤ ((K : ℝ) + 1) * (δ / (4 * ((K : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_right hK_le' (by positivity)
                _ = δ / 4 := by field_simp
      have htail_m : |∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n k (k + z.toNat)| ≤ δ / 4 := by
        rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => multPMF_nonneg hpd hpi hp n k _))]
        have hdom_k : ∀ k : ℕ, multPMF pd pi n k (k + z.toNat) ≤
            (R ^ k / (k.factorial : ℝ)) * Real.exp R := by
          intro k
          have hle1 := multPMF_le_div_factorial hpd hpi hp n k (k + z.toNat)
          rw [hn_pd, hn_pi] at hle1
          have hle2 : β ^ (k + z.toNat) / ((k + z.toNat).factorial : ℝ) ≤ Real.exp R := by
            have h1 : β ^ (k + z.toNat) / ((k + z.toNat).factorial : ℝ) ≤
                R ^ (k + z.toNat) / ((k + z.toNat).factorial : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ0 hβR _) (by positivity)
            have h2 : R ^ (k + z.toNat) / ((k + z.toNat).factorial : ℝ) ≤ Real.exp R := by
              have := poisPMF_le_one hR (k + z.toNat)
              unfold poisPMF at this
              have h3 := mul_le_mul_of_nonneg_left this (le_of_lt (Real.exp_pos R))
              rw [mul_one, mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
              exact h3
            exact le_trans h1 h2
          exact le_trans hle1 (mul_le_mul
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hα0 hαR k) (by positivity))
            hle2 (by positivity) (by positivity))
        calc ∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n k (k + z.toNat)
            ≤ ∑ k ∈ Finset.Ico K (n + 1), (R ^ k / (k.factorial : ℝ)) * Real.exp R :=
              Finset.sum_le_sum (fun k _ => hdom_k k)
          _ = ∑ j ∈ Finset.range (n + 1 - K), (R ^ (j + K) / ((j + K).factorial : ℝ)) * Real.exp R := by
              refine Finset.sum_bij (fun k _ => k - K)
                (fun k hk => by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
                (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
                (fun j hj => ⟨j + K, by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega, by omega⟩)
                (fun k hk => by
                  have hsubk : k - K + K = k := Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1
                  simp only [hsubk])
          _ ≤ ∑' j : ℕ, (R ^ (j + K) / ((j + K).factorial : ℝ)) * Real.exp R :=
              Summable.sum_le_tsum _ (fun j _ => by positivity) ((summable_nat_add_iff K).mpr hsum_R_mul)
          _ ≤ δ / 4 := hK
      have htail_p : |∑' k : ℕ, poisPMF α (k + K) * poisPMF β (k + K + z.toNat)| ≤ δ / 4 := by
        rw [abs_of_nonneg (tsum_nonneg (fun k => mul_nonneg (poisPMF_nonneg hα0 _) (poisPMF_nonneg hβ0 _)))]
        have hdom_k : ∀ k : ℕ, poisPMF α (k + K) * poisPMF β (k + K + z.toNat) ≤
            (R ^ (k + K) / ((k + K).factorial : ℝ)) * Real.exp R := by
          intro k
          have h1 := poisPMF_le_div_factorial hα0 (k + K)
          have h2 : α ^ (k + K) / ((k + K).factorial : ℝ) ≤ R ^ (k + K) / ((k + K).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hα0 hαR _) (by positivity)
          have h3 : poisPMF β (k + K + z.toNat) ≤ Real.exp R :=
            le_trans (poisPMF_le_one hβ0 _) (Real.one_le_exp hR)
          exact mul_le_mul (le_trans h1 h2) h3 (poisPMF_nonneg hβ0 _) (by positivity)
        calc ∑' k : ℕ, poisPMF α (k + K) * poisPMF β (k + K + z.toNat)
            ≤ ∑' k : ℕ, (R ^ (k + K) / ((k + K).factorial : ℝ)) * Real.exp R :=
              Summable.tsum_le_tsum hdom_k
                ((summable_nat_add_iff K).mpr (skellamTerm_summable_nonneg hα0 hβ0 z.toNat))
                ((summable_nat_add_iff K).mpr hsum_R_mul)
          _ ≤ δ / 4 := hK
      have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b| + |d| := by
        intro a b c d
        have : (a + b) - (c + d) = (a - c) + b + (-d) := by ring
        rw [this]
        calc |(a - c) + b + (-d)| ≤ |(a - c) + b| + |-d| := abs_add_le _ _
          _ ≤ |a - c| + |b| + |d| := by rw [abs_neg]; linarith [abs_add_le (a - c) b]
      have hfin := htri (∑ k ∈ Finset.range K, multPMF pd pi n k (k + z.toNat))
        (∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n k (k + z.toNat))
        (∑ k ∈ Finset.range K, poisPMF α k * poisPMF β (k + z.toNat))
        (∑' k : ℕ, poisPMF α (k + K) * poisPMF β (k + K + z.toNat))
      linarith
    · -- Symmetric negative case `z < 0`
      have htoNat : (-z).toNat ≤ Z := by omega
      have hK_le : K ≤ n + 1 := by omega
      have h1 : ∑ k ∈ Finset.range (n + 1), multPMF pd pi n (k + (-z).toNat) k =
          (∑ k ∈ Finset.range K, multPMF pd pi n (k + (-z).toNat) k) +
          (∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n (k + (-z).toNat) k) := by
        rw [← Finset.sum_range_add_sum_Ico _ hK_le]
      have h2 : (∑' k : ℕ, poisPMF α (k + (-z).toNat) * poisPMF β k) =
          (∑ k ∈ Finset.range K, poisPMF α (k + (-z).toNat) * poisPMF β k) +
          (∑' k : ℕ, poisPMF α (k + K + (-z).toNat) * poisPMF β (k + K)) := by
        have := (skellamTerm_summable_neg hα0 hβ0 (-z).toNat).sum_add_tsum_nat_add K
        simpa [add_assoc] using this.symm
      rw [h1, h2]
      have hmain : |∑ k ∈ Finset.range K, multPMF pd pi n (k + (-z).toNat) k -
          ∑ k ∈ Finset.range K, poisPMF α (k + (-z).toNat) * poisPMF β k| ≤ δ / 4 := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.range K, (multPMF pd pi n (k + (-z).toNat) k - poisPMF α (k + (-z).toNat) * poisPMF β k)|
            ≤ ∑ k ∈ Finset.range K, |multPMF pd pi n (k + (-z).toNat) k - poisPMF α (k + (-z).toNat) * poisPMF β k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range K, δ / (4 * ((K : ℝ) + 1)) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have hkK : k < K := Finset.mem_range.mp hk
              let p : Fin (K + Z + 1) × Fin (K + Z + 1) := (⟨k + (-z).toNat, by omega⟩, ⟨k, by omega⟩)
              have hnp : Np p ≤ n := le_trans (Finset.le_sup (f := Np) (Finset.mem_univ p))
                (le_trans (le_max_right _ _) hn)
              exact hNp p n hnp α β hα0 hαR hβ0 hβR
          _ = (K : ℝ) * (δ / (4 * ((K : ℝ) + 1))) := by simp
          _ ≤ δ / 4 := by
              have hK_le' : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
              calc (K : ℝ) * (δ / (4 * ((K : ℝ) + 1)))
                  ≤ ((K : ℝ) + 1) * (δ / (4 * ((K : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_right hK_le' (by positivity)
                _ = δ / 4 := by field_simp
      have htail_m : |∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n (k + (-z).toNat) k| ≤ δ / 4 := by
        rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => multPMF_nonneg hpd hpi hp n _ k))]
        have hdom_k : ∀ k : ℕ, multPMF pd pi n (k + (-z).toNat) k ≤
            (R ^ k / (k.factorial : ℝ)) * Real.exp R := by
          intro k
          have hle1 := multPMF_le_div_factorial hpd hpi hp n (k + (-z).toNat) k
          rw [hn_pd, hn_pi] at hle1
          have hle2 : α ^ (k + (-z).toNat) / ((k + (-z).toNat).factorial : ℝ) ≤ Real.exp R := by
            have h1 : α ^ (k + (-z).toNat) / ((k + (-z).toNat).factorial : ℝ) ≤
                R ^ (k + (-z).toNat) / ((k + (-z).toNat).factorial : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hα0 hαR _) (by positivity)
            have h2 : R ^ (k + (-z).toNat) / ((k + (-z).toNat).factorial : ℝ) ≤ Real.exp R := by
              have := poisPMF_le_one hR (k + (-z).toNat)
              unfold poisPMF at this
              have h3 := mul_le_mul_of_nonneg_left this (le_of_lt (Real.exp_pos R))
              rw [mul_one, mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
              exact h3
            exact le_trans h1 h2
          rw [mul_comm] at hle1
          exact le_trans hle1 (mul_le_mul
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ0 hβR k) (by positivity))
            hle2 (by positivity) (by positivity))
        calc ∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n (k + (-z).toNat) k
            ≤ ∑ k ∈ Finset.Ico K (n + 1), (R ^ k / (k.factorial : ℝ)) * Real.exp R :=
              Finset.sum_le_sum (fun k _ => hdom_k k)
          _ = ∑ j ∈ Finset.range (n + 1 - K), (R ^ (j + K) / ((j + K).factorial : ℝ)) * Real.exp R := by
              refine Finset.sum_bij (fun k _ => k - K)
                (fun k hk => by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
                (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
                (fun j hj => ⟨j + K, by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega, by omega⟩)
                (fun k hk => by
                  have hsubk : k - K + K = k := Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1
                  simp only [hsubk])
          _ ≤ ∑' j : ℕ, (R ^ (j + K) / ((j + K).factorial : ℝ)) * Real.exp R :=
              Summable.sum_le_tsum _ (fun j _ => by positivity) ((summable_nat_add_iff K).mpr hsum_R_mul)
          _ ≤ δ / 4 := hK
      have htail_p : |∑' k : ℕ, poisPMF α (k + K + (-z).toNat) * poisPMF β (k + K)| ≤ δ / 4 := by
        rw [abs_of_nonneg (tsum_nonneg (fun k => mul_nonneg (poisPMF_nonneg hα0 _) (poisPMF_nonneg hβ0 _)))]
        have hdom_k : ∀ k : ℕ, poisPMF α (k + K + (-z).toNat) * poisPMF β (k + K) ≤
            (R ^ (k + K) / ((k + K).factorial : ℝ)) * Real.exp R := by
          intro k
          have h1 := poisPMF_le_div_factorial hβ0 (k + K)
          have h2 : β ^ (k + K) / ((k + K).factorial : ℝ) ≤ R ^ (k + K) / ((k + K).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ0 hβR _) (by positivity)
          have h3 : poisPMF α (k + K + (-z).toNat) ≤ Real.exp R :=
            le_trans (poisPMF_le_one hα0 _) (Real.one_le_exp hR)
          rw [mul_comm]
          exact mul_le_mul (le_trans h1 h2) h3 (poisPMF_nonneg hα0 _) (by positivity)
        calc ∑' k : ℕ, poisPMF α (k + K + (-z).toNat) * poisPMF β (k + K)
            ≤ ∑' k : ℕ, (R ^ (k + K) / ((k + K).factorial : ℝ)) * Real.exp R :=
              Summable.tsum_le_tsum hdom_k
                ((summable_nat_add_iff K).mpr (skellamTerm_summable_neg hα0 hβ0 (-z).toNat))
                ((summable_nat_add_iff K).mpr hsum_R_mul)
          _ ≤ δ / 4 := hK
      have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b| + |d| := by
        intro a b c d
        have : (a + b) - (c + d) = (a - c) + b + (-d) := by ring
        rw [this]
        calc |(a - c) + b + (-d)| ≤ |(a - c) + b| + |-d| := abs_add_le _ _
          _ ≤ |a - c| + |b| + |d| := by rw [abs_neg]; linarith [abs_add_le (a - c) b]
      have hfin := htri (∑ k ∈ Finset.range K, multPMF pd pi n (k + (-z).toNat) k)
        (∑ k ∈ Finset.Ico K (n + 1), multPMF pd pi n (k + (-z).toNat) k)
        (∑ k ∈ Finset.range K, poisPMF α (k + (-z).toNat) * poisPMF β k)
        (∑' k : ℕ, poisPMF α (k + K + (-z).toNat) * poisPMF β (k + K))
      linarith
  -- 2. Split `lengthEntropy` and `skellamEntropy` into `|z| ≤ Z` and `|z| > Z`.
  rw [lengthEntropy_eq_sum_lenDiffPMF pd pi hpd hpi hp n]
  set S_Z : Finset ℤ := Finset.Icc (-(Z : ℤ)) (Z : ℤ)
  have hS_sub : S_Z ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro z hz; simp only [S_Z, Finset.mem_Icc] at hz ⊢; omega
  have hlen_split : ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), negPLogP (lenDiffPMF pd pi hpd hpi hp n z) =
      (∑ z ∈ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z)) +
      (∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z)) := by
    rw [add_comm, Finset.sum_sdiff hS_sub]
  have hskel_split : skellamEntropy α β =
      (∑ z ∈ S_Z, negPLogP (skellamPMF α β z)) +
      (∑' z : {z : ℤ // z ∉ S_Z}, negPLogP (skellamPMF α β z.val)) := by
    unfold skellamEntropy
    exact ((skellamEntropy_summable hα0 hβ0).sum_add_tsum_compl (s := S_Z)).symm
  -- Center difference `≤ ε / 3`.
  have hcenter : |∑ z ∈ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z) -
      ∑ z ∈ S_Z, negPLogP (skellamPMF α β z)| ≤ ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ z ∈ S_Z, (negPLogP (lenDiffPMF pd pi hpd hpi hp n z) - negPLogP (skellamPMF α β z))|
        ≤ ∑ z ∈ S_Z, |negPLogP (lenDiffPMF pd pi hpd hpi hp n z) - negPLogP (skellamPMF α β z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S_Z, ε / (3 * (2 * (Z : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun z hz => le_of_lt ?_)
          have h1 := hδ (lenDiffPMF pd pi hpd hpi hp n z)
            ⟨lenDiffPMF_nonneg pd pi hpd hpi hp n z, lenDiffPMF_le_one pd pi hpd hpi hp n z⟩
            (skellamPMF α β z)
            ⟨skellamPMF_nonneg hα0 hβ0 z, skellamPMF_le_one hα0 hβ0 z⟩
            (by simpa [Real.dist_eq] using hpmf_close z hz)
          simpa [Real.dist_eq] using h1
      _ = (S_Z.card : ℝ) * (ε / (3 * (2 * (Z : ℝ) + 1))) := by simp
      _ = ε / 3 := by
          have hcard : (S_Z.card : ℝ) = 2 * (Z : ℝ) + 1 := by
            have hc : S_Z.card = 2 * Z + 1 := by simp only [S_Z, Int.card_Icc]; omega
            rw [hc]; push_cast; ring
          rw [hcard]; field_simp
  -- Tail of finite-n sum `≤ ε / 6`.
  have htail_len : |∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z)| ≤ ε / 6 := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun z _ =>
      negPLogP_nonneg_of_mem_Icc (lenDiffPMF_nonneg pd pi hpd hpi hp n z) (lenDiffPMF_le_one pd pi hpd hpi hp n z)))]
    have hle_dom : ∀ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z,
        negPLogP (lenDiffPMF pd pi hpd hpi hp n z) ≤
          2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ)) := by
      intro z _
      refine le_trans (negPLogP_le_two_sqrt (lenDiffPMF_nonneg pd pi hpd hpi hp n z) (lenDiffPMF_le_one pd pi hpd hpi hp n z)) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      refine le_trans (lenDiffPMF_le_div_factorial pd pi hpd hpi hp n z) ?_
      rw [hn_sum]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    -- Split `Icc (-n) n \ S_Z` into positive `z ∈ [Z+1, n]` and negative `z ∈ [-n, -(Z+1)]`.
    have hsplit_set : Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z =
        Finset.Icc ((Z : ℤ) + 1) (n : ℤ) ∪ Finset.Icc (-(n : ℤ)) (-((Z : ℤ) + 1)) := by
      ext z; simp only [S_Z, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc ((Z : ℤ) + 1) (n : ℤ)) (Finset.Icc (-(n : ℤ)) (-((Z : ℤ) + 1))) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    calc ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z)
        ≤ ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z, 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ)) :=
          Finset.sum_le_sum hle_dom
      _ = (∑ z ∈ Finset.Icc ((Z : ℤ) + 1) (n : ℤ), 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ))) +
          (∑ z ∈ Finset.Icc (-(n : ℤ)) (-((Z : ℤ) + 1)), 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ))) := by
          rw [hsplit_set, Finset.sum_union hdisj]
      _ ≤ (∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ))) +
          (∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ))) := by
          have hpos_sum : ∑ z ∈ Finset.Icc ((Z : ℤ) + 1) (n : ℤ), 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ)) ≤
              ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) := by
            have heq : ∑ z ∈ Finset.Icc ((Z : ℤ) + 1) (n : ℤ), 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ)) =
                ∑ r ∈ Finset.range (n - Z), 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) := by
              refine Finset.sum_bij (fun z _ => (z - ((Z : ℤ) + 1)).toNat)
                (fun z hz => by simp only [Finset.mem_Icc] at hz; simp only [Finset.mem_range]; omega)
                (fun z₁ hz₁ z₂ hz₂ h => by simp only [Finset.mem_Icc] at hz₁ hz₂; omega)
                (fun r hr => ⟨(r : ℤ) + (Z : ℤ) + 1, by simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega, by omega⟩)
                (fun z hz => by
                  simp only [Finset.mem_Icc] at hz
                  have hnat : z.natAbs = (z - ((Z : ℤ) + 1)).toNat + Z + 1 := by omega
                  simp only [hnat])
            rw [heq]
            exact Summable.sum_le_tsum _ (fun r _ => by positivity) ((summable_nat_add_iff (Z + 1)).mpr hsum_tail)
          have hneg_sum : ∑ z ∈ Finset.Icc (-(n : ℤ)) (-((Z : ℤ) + 1)), 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ)) ≤
              ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) := by
            have heq : ∑ z ∈ Finset.Icc (-(n : ℤ)) (-((Z : ℤ) + 1)), 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ)) =
                ∑ r ∈ Finset.range (n - Z), 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) := by
              refine Finset.sum_bij (fun z _ => (-z - ((Z : ℤ) + 1)).toNat)
                (fun z hz => by simp only [Finset.mem_Icc] at hz; simp only [Finset.mem_range]; omega)
                (fun z₁ hz₁ z₂ hz₂ h => by simp only [Finset.mem_Icc] at hz₁ hz₂; omega)
                (fun r hr => ⟨-((r : ℤ) + (Z : ℤ) + 1), by simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega, by omega⟩)
                (fun z hz => by
                  simp only [Finset.mem_Icc] at hz
                  have hnat : z.natAbs = (-z - ((Z : ℤ) + 1)).toNat + Z + 1 := by omega
                  simp only [hnat])
            rw [heq]
            exact Summable.sum_le_tsum _ (fun r _ => by positivity) ((summable_nat_add_iff (Z + 1)).mpr hsum_tail)
          linarith
      _ ≤ ε / 6 := by linarith
  -- Tail of Skellam sum `≤ ε / 6`.
  have htail_skel : |∑' z : {z : ℤ // z ∉ S_Z}, negPLogP (skellamPMF α β z.val)| ≤ ε / 6 := by
    rw [abs_of_nonneg (tsum_nonneg (fun z : {z : ℤ // z ∉ S_Z} =>
      negPLogP_nonneg_of_mem_Icc (skellamPMF_nonneg hα0 hβ0 z.val) (skellamPMF_le_one hα0 hβ0 z.val)))]
    have hint_dom : Summable (fun z : ℤ => 2 * Real.sqrt ((2 * R) ^ z.natAbs / (z.natAbs.factorial : ℝ))) := by
      rw [summable_int_iff_summable_nat_and_neg]; exact ⟨by simpa using hsum_tail, by simpa using hsum_tail⟩
    have hdom_z : ∀ z : {z : ℤ // z ∉ S_Z},
        negPLogP (skellamPMF α β z.val) ≤ 2 * Real.sqrt ((2 * R) ^ z.val.natAbs / (z.val.natAbs.factorial : ℝ)) := by
      intro z
      refine le_trans (negPLogP_le_two_sqrt (skellamPMF_nonneg hα0 hβ0 z.val) (skellamPMF_le_one hα0 hβ0 z.val)) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      refine le_trans (skellamPMF_le_div_factorial hα0 hβ0 z.val) ?_
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    have hle1 : (∑' z : {z : ℤ // z ∉ S_Z}, negPLogP (skellamPMF α β z.val)) ≤
        ∑' z : {z : ℤ // z ∉ S_Z}, 2 * Real.sqrt ((2 * R) ^ z.val.natAbs / (z.val.natAbs.factorial : ℝ)) :=
      Summable.tsum_le_tsum hdom_z ((skellamEntropy_summable hα0 hβ0).subtype _) (hint_dom.subtype _)
    -- Evaluate `∑'_{z ∉ S_Z} f(|z|) = 2 * ∑'_{r ≥ 0} f(r + Z + 1)` by splitting on `0 ≤ z.val`.
    have heq_sum : (∑' z : {z : ℤ // z ∉ S_Z}, 2 * Real.sqrt ((2 * R) ^ z.val.natAbs / (z.val.natAbs.factorial : ℝ))) =
        2 * (∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ))) := by
      have hsplit_pos := ((hint_dom.subtype (· ∉ S_Z)).tsum_subtype_add_tsum_subtype_compl
        (s := {z : {z : ℤ // z ∉ S_Z} | 0 ≤ z.val}))
      dsimp only [Function.comp_def] at hsplit_pos
      rw [← hsplit_pos]
      let ePos : ℕ ≃ {z : {z : ℤ // z ∉ S_Z} // 0 ≤ z.val} :=
        { toFun := fun r => ⟨⟨(r : ℤ) + (Z : ℤ) + 1, by simp only [S_Z, Finset.mem_Icc]; omega⟩, by dsimp; omega⟩
          invFun := fun z => (z.val.val - ((Z : ℤ) + 1)).toNat
          left_inv := fun r => by dsimp; omega
          right_inv := fun z => by
            have hz := z.val.property; have h0 := z.property
            simp only [S_Z, Finset.mem_Icc] at hz
            apply Subtype.ext; apply Subtype.ext; dsimp; omega }
      let eNeg : ℕ ≃ {z : {z : ℤ // z ∉ S_Z} // ¬ (0 ≤ z.val)} :=
        { toFun := fun r => ⟨⟨-((r : ℤ) + (Z : ℤ) + 1), by simp only [S_Z, Finset.mem_Icc]; omega⟩, by dsimp; omega⟩
          invFun := fun z => (-z.val.val - ((Z : ℤ) + 1)).toNat
          left_inv := fun r => by dsimp; omega
          right_inv := fun z => by
            have hz := z.val.property; have h0 := z.property
            simp only [S_Z, Finset.mem_Icc] at hz
            apply Subtype.ext; apply Subtype.ext; dsimp; omega }
      have hL : (∑' z : {z : {z : ℤ // z ∉ S_Z} // 0 ≤ z.val},
          2 * Real.sqrt ((2 * R) ^ z.val.val.natAbs / (z.val.val.natAbs.factorial : ℝ))) =
          ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) := by
        rw [← ePos.tsum_eq]
        refine tsum_congr (fun r => ?_)
        have hnat : (ePos r).val.val.natAbs = r + Z + 1 := by dsimp [ePos]; omega
        simp only [hnat]
      have hR' : (∑' z : {z : {z : ℤ // z ∉ S_Z} // ¬ (0 ≤ z.val)},
          2 * Real.sqrt ((2 * R) ^ z.val.val.natAbs / (z.val.val.natAbs.factorial : ℝ))) =
          ∑' r : ℕ, 2 * Real.sqrt ((2 * R) ^ (r + Z + 1) / ((r + Z + 1).factorial : ℝ)) := by
        rw [← eNeg.tsum_eq]
        refine tsum_congr (fun r => ?_)
        have hnat : (eNeg r).val.val.natAbs = r + Z + 1 := by dsimp [eNeg]; omega
        simp only [hnat]
      change (∑' z : {z : {z : ℤ // z ∉ S_Z} // 0 ≤ z.val}, _) +
             (∑' z : {z : {z : ℤ // z ∉ S_Z} // ¬ (0 ≤ z.val)}, _) = _
      rw [hL, hR']; ring
    linarith
  rw [hlen_split, hskel_split]
  have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b| + |d| := by
    intro a b c d
    have : (a + b) - (c + d) = (a - c) + b + (-d) := by ring
    rw [this]
    calc |(a - c) + b + (-d)| ≤ |(a - c) + b| + |-d| := abs_add_le _ _
      _ ≤ |a - c| + |b| + |d| := by rw [abs_neg]; linarith [abs_add_le (a - c) b]
  have hfin := htri (∑ z ∈ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z))
    (∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) \ S_Z, negPLogP (lenDiffPMF pd pi hpd hpi hp n z))
    (∑ z ∈ S_Z, negPLogP (skellamPMF α β z))
    (∑' z : {z : ℤ // z ∉ S_Z}, negPLogP (skellamPMF α β z.val))
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
