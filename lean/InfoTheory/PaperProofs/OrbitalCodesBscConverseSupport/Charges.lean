import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Amortized charges of the reduction (Lemma 3), in potential form.

The reduction charges each coordinate a cost when its orbit is cut down. Lemma 3 of
the paper bounds the total charge per coordinate by summing a dyadic series along the
sequence of orbit sizes. For an inductive formal proof we use two potentials, functions
of the current orbit size `u` of a coordinate:

* `psiH S u` pays for the halving steps (H1) and (H2): a step at orbit size `u > S` that
  leaves an orbit of size `u' ≤ u/2` costs at most `chargeF u = log₂ u / u^{1/3}` and
  `psiH S u' + chargeF u ≤ psiH S u` (`psiH_step`); in total `psiH S u ≤ 7 log₂ S / S^{1/3}`.
* `psiT S u` pays for the simultaneous-top steps: a step at block degree `m > S` (with
  `m ≤ u`) that leaves an orbit of size `u'` with `u'^2 < m` costs at most `1/log₂ m` and
  `psiT S u' + 1/log₂ m ≤ psiT S u` (`psiT_step`); in total `psiT S u ≤ 2 / log₂ S`.

Both potentials are monotone in `u`, so they never increase when the group shrinks. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Real
open scoped BigOperators

/-- Per-coordinate charge of a halving step at orbit size `u`. -/
noncomputable def chargeF (u : ℝ) : ℝ := logb 2 u / u ^ ((1 : ℝ) / 3)

theorem chargeF_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ chargeF u :=
  div_nonneg (logb_nonneg (by norm_num) hu) (rpow_nonneg (by linarith) _)

private theorem chargeF_eq {u : ℝ} (hu : 0 < u) :
    chargeF u = 3 / log 2 * (log (u ^ ((1 : ℝ) / 3)) / u ^ ((1 : ℝ) / 3)) := by
  have hy : 0 < u ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hu _
  have hcube : (u ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = u := by
    rw [← rpow_mul hu.le, show (1 : ℝ) / 3 * 3 = 1 by norm_num, rpow_one]
  have hlog : log u = 3 * log (u ^ ((1 : ℝ) / 3)) := by
    conv_lhs => rw [← hcube]
    rw [log_rpow hy]
  unfold chargeF logb
  rw [hlog]
  field_simp

/-- `log₂ u / u^{1/3}` is antitone on `[1024, ∞)`. -/
theorem chargeF_antitone {a b : ℝ} (ha : 1024 ≤ a) (hab : a ≤ b) : chargeF b ≤ chargeF a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [chargeF_eq ha0, chargeF_eq hb0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hya : exp 1 ≤ a ^ ((1 : ℝ) / 3) := by
    have hy0 : 0 ≤ a ^ ((1 : ℝ) / 3) := rpow_nonneg ha0.le _
    have hc : (a ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = a := by
      rw [← rpow_natCast, ← rpow_mul ha0.le, show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num,
        rpow_one]
    have h3 : (3 : ℝ) ≤ a ^ ((1 : ℝ) / 3) := by
      by_contra h
      push_neg at h
      have := pow_lt_pow_left₀ h hy0 (by norm_num : (3 : ℕ) ≠ 0)
      rw [hc] at this
      norm_num at this
      linarith
    linarith [Real.exp_one_lt_three]
  have hyab : a ^ ((1 : ℝ) / 3) ≤ b ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow ha0.le hab (by norm_num)
  exact log_div_self_antitoneOn hya (hya.trans hyab) hyab

/-- Potential paying for halving steps. -/
noncomputable def psiH (S u : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (u + 1), if S * 2 ^ k ≤ u then chargeF ((S * 2 ^ k : ℕ) : ℝ) else 0

/-- Potential paying for simultaneous-top steps. -/
noncomputable def psiT (S u : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (u + 1), if S ^ 2 ^ k ≤ u then 1 / (2 ^ k * logb 2 S) else 0

private theorem psiH_eq (S u N : ℕ) (hS : 1 ≤ S) (hN : u + 1 ≤ N) :
    psiH S u =
      ∑ k ∈ Finset.range N, if S * 2 ^ k ≤ u then chargeF ((S * 2 ^ k : ℕ) : ℝ) else 0 := by
  unfold psiH
  refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk => ?_
  have hk' : u < k := by simpa using hk
  rw [if_neg]
  intro h
  have : k < 2 ^ k := Nat.lt_two_pow_self
  have : 2 ^ k ≤ S * 2 ^ k := Nat.le_mul_of_pos_left _ hS
  omega

private theorem psiT_eq (S u N : ℕ) (hS : 2 ≤ S) (hN : u + 1 ≤ N) :
    psiT S u =
      ∑ k ∈ Finset.range N, if S ^ 2 ^ k ≤ u then 1 / (2 ^ k * logb 2 S) else 0 := by
  unfold psiT
  refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk => ?_
  have hk' : u < k := by simpa using hk
  rw [if_neg]
  intro h
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k < S ^ 2 ^ k := Nat.lt_pow_self (by omega)
  omega

private theorem chargeF_term_nonneg (S k : ℕ) (hS : 1 ≤ S) :
    0 ≤ chargeF ((S * 2 ^ k : ℕ) : ℝ) := by
  apply chargeF_nonneg
  have : 1 ≤ S * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

private theorem logb_pos_of_two_le {S : ℕ} (hS : 2 ≤ S) : 0 < logb 2 (S : ℝ) :=
  logb_pos (by norm_num) (by exact_mod_cast (show 1 < S by omega))

theorem psiH_mono {S u u' : ℕ} (hS : 1 ≤ S) (h : u' ≤ u) : psiH S u' ≤ psiH S u := by
  rw [psiH_eq S u' (u + 1) hS (by omega)]
  unfold psiH
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact chargeF_term_nonneg S k hS
  · exact le_rfl

theorem psiT_mono {S u u' : ℕ} (hS : 2 ≤ S) (h : u' ≤ u) : psiT S u' ≤ psiT S u := by
  rw [psiT_eq S u' (u + 1) hS (by omega)]
  unfold psiT
  refine Finset.sum_le_sum fun k _ => ?_
  have hL := logb_pos_of_two_le hS
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · positivity
  · exact le_rfl

/-- One halving step: a coordinate whose orbit drops from `u > S` to `u' ≤ u/2`
releases at least `chargeF u` of potential. -/
theorem psiH_step {S u u' : ℕ} (hS : 1024 ≤ S) (hu : S < u) (h2 : 2 * u' ≤ u) :
    psiH S u' + chargeF u ≤ psiH S u := by
  set k₀ := Nat.log 2 (u / S)
  have hq : u / S ≠ 0 := (Nat.div_pos hu.le (by omega)).ne'
  have hlo : 2 ^ k₀ ≤ u / S := Nat.pow_log_le_self 2 hq
  have hhi : u / S < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hin : S * 2 ^ k₀ ≤ u := (Nat.mul_le_mul_left S hlo).trans (Nat.mul_div_le u S)
  have hout : u' < S * 2 ^ k₀ := by
    have : u < S * 2 ^ (k₀ + 1) := by
      have := Nat.lt_mul_div_succ u (show 0 < S by omega)
      calc u < S * (u / S + 1) := this
        _ ≤ S * 2 ^ (k₀ + 1) := Nat.mul_le_mul_left S hhi
    rw [pow_succ] at this
    nlinarith
  have hk₀ : k₀ ∈ Finset.range (u + 1) := by
    have : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
    have : 2 ^ k₀ ≤ S * 2 ^ k₀ := Nat.le_mul_of_pos_left _ (by omega)
    simp only [Finset.mem_range]; omega
  rw [psiH_eq S u' (u + 1) (by omega) (by omega)]
  unfold psiH
  rw [← Finset.add_sum_erase _ _ hk₀, ← Finset.add_sum_erase _ _ hk₀, if_neg (by omega),
    if_pos hin, zero_add]
  have hF : chargeF (u : ℝ) ≤ chargeF ((S * 2 ^ k₀ : ℕ) : ℝ) := by
    apply chargeF_antitone
    · have : 1024 ≤ S * 2 ^ k₀ := hS.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact_mod_cast this
    · exact_mod_cast hin
  have hrest : (∑ k ∈ (Finset.range (u + 1)).erase k₀,
      if S * 2 ^ k ≤ u' then chargeF ((S * 2 ^ k : ℕ) : ℝ) else 0) ≤
      ∑ k ∈ (Finset.range (u + 1)).erase k₀,
      if S * 2 ^ k ≤ u then chargeF ((S * 2 ^ k : ℕ) : ℝ) else 0 := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h1 h3
    · exact le_rfl
    · exact absurd (by omega) h3
    · exact chargeF_term_nonneg S k (by omega)
    · exact le_rfl
  linarith

private theorem two_pow_rpow_third_ge (k : ℕ) : (5 / 4 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 3) := by
  have hcube : ((5 / 4 : ℝ) ^ k) ^ (3 : ℕ) ≤ (2 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h0 : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ k := by positivity
  calc (5 / 4 : ℝ) ^ k = (((5 / 4 : ℝ) ^ k) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [← rpow_mul h0]; norm_num
    _ ≤ ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 3) := by
        apply rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast hcube

private theorem chargeF_term_le (S k : ℕ) (hS : 1 ≤ S) :
    chargeF ((S * 2 ^ k : ℕ) : ℝ) ≤
      (logb 2 S + k) * (4 / 5 : ℝ) ^ k / (S : ℝ) ^ ((1 : ℝ) / 3) := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  unfold chargeF
  push_cast
  rw [logb_mul hS0.ne' h2k.ne', logb_pow, logb_self_eq_one (by norm_num), mul_one,
    mul_rpow hS0.le h2k.le]
  have hS3 : 0 < (S : ℝ) ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hS0 _
  have hL : 0 ≤ logb 2 (S : ℝ) + k :=
    add_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast hS)) (Nat.cast_nonneg k)
  have h54 := two_pow_rpow_third_ge k
  have h45 : (logb 2 (S : ℝ) + k) * (4 / 5 : ℝ) ^ k / (S : ℝ) ^ ((1 : ℝ) / 3) =
      (logb 2 (S : ℝ) + k) / ((S : ℝ) ^ ((1 : ℝ) / 3) * (5 / 4 : ℝ) ^ k) := by
    rw [show (4 / 5 : ℝ) ^ k = 1 / (5 / 4 : ℝ) ^ k by rw [one_div, ← inv_pow]; norm_num]
    field_simp
  rw [h45]
  exact div_le_div_of_nonneg_left hL (by positivity) (mul_le_mul_of_nonneg_left h54 hS3.le)

/-- Total halving charge per coordinate: `psiH S u < 7 log₂ S / S^{1/3}` (Lemma 3). -/
theorem psiH_le {S : ℕ} (hS : 1024 ≤ S) (u : ℕ) :
    psiH S u ≤ 7 * logb 2 S / (S : ℝ) ^ ((1 : ℝ) / 3) := by
  have hS1 : 1 ≤ S := by omega
  have hS3 : 0 < (S : ℝ) ^ ((1 : ℝ) / 3) := rpow_pos_of_pos (by exact_mod_cast hS1) _
  set L := logb 2 (S : ℝ)
  have hL10 : 10 ≤ L := by
    have : logb 2 (1024 : ℝ) = 10 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
      norm_num
    rw [← this]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hS)
  have hr0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hr1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hgeom : HasSum (fun k : ℕ => (4 / 5 : ℝ) ^ k) 5 := by
    have := hasSum_geometric_of_lt_one hr0 hr1
    norm_num at this ⊢; exact this
  have hlin : HasSum (fun k : ℕ => (k : ℝ) * (4 / 5 : ℝ) ^ k) 20 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 4 / 5)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    norm_num at this ⊢; exact this
  have hsum : HasSum (fun k : ℕ => (L + k) * (4 / 5 : ℝ) ^ k) (L * 5 + 20) := by
    have := (hgeom.mul_left L).add hlin
    simpa [add_mul, mul_assoc] using this
  calc psiH S u ≤ ∑ k ∈ Finset.range (u + 1),
        (L + k) * (4 / 5 : ℝ) ^ k / (S : ℝ) ^ ((1 : ℝ) / 3) := by
        unfold psiH
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact chargeF_term_le S k hS1
        · have : 0 ≤ L := by linarith
          positivity
    _ = (∑ k ∈ Finset.range (u + 1), (L + k) * (4 / 5 : ℝ) ^ k) /
          (S : ℝ) ^ ((1 : ℝ) / 3) := by rw [Finset.sum_div]
    _ ≤ (L * 5 + 20) / (S : ℝ) ^ ((1 : ℝ) / 3) := by
        apply div_le_div_of_nonneg_right _ hS3.le
        exact (hsum.summable.sum_le_tsum _ (fun k _ => by
          have : 0 ≤ L := by linarith
          positivity)).trans_eq hsum.tsum_eq
    _ ≤ 7 * L / (S : ℝ) ^ ((1 : ℝ) / 3) := by
        apply div_le_div_of_nonneg_right _ hS3.le
        linarith

/-- One simultaneous-top step at degree `m` with `S ≤ m ≤ u`, leaving an orbit of size
`u'` with `u'^2 < m`, releases at least `1/log₂ m` of potential. -/
theorem psiT_step {S m u u' : ℕ} (hS : 2 ≤ S) (hSm : S ≤ m) (hmu : m ≤ u) (hu' : u' ^ 2 < m) :
    psiT S u' + 1 / logb 2 m ≤ psiT S u := by
  set j := Nat.log S m
  have hm0 : m ≠ 0 := by omega
  have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by omega) (by simpa using hSm)
  have hjlo : S ^ j ≤ m := Nat.pow_log_le_self S hm0
  have hjhi : m < S ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) m
  set k₀ := Nat.log 2 j
  have hklo : 2 ^ k₀ ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hkhi : j < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  have hin : S ^ 2 ^ k₀ ≤ m := (Nat.pow_le_pow_right (by omega) hklo).trans hjlo
  have hsq : m < (S ^ 2 ^ k₀) ^ 2 := by
    calc m < S ^ (j + 1) := hjhi
      _ ≤ S ^ 2 ^ (k₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (S ^ 2 ^ k₀) ^ 2 := by rw [← pow_mul, pow_succ]
  have hout : u' < S ^ 2 ^ k₀ := by
    by_contra h
    push_neg at h
    have := Nat.pow_le_pow_left h 2
    omega
  have hk₀ : k₀ ∈ Finset.range (u + 1) := by
    have h1 : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
    have h2 : 2 ^ k₀ < S ^ 2 ^ k₀ := Nat.lt_pow_self (by omega)
    simp only [Finset.mem_range]; omega
  have hL := logb_pos_of_two_le hS
  have hterm : 1 / logb 2 (m : ℝ) ≤ 1 / (2 ^ k₀ * logb 2 S) := by
    have hle : (2 : ℝ) ^ k₀ * logb 2 S ≤ logb 2 (m : ℝ) := by
      have : logb 2 ((S : ℝ) ^ 2 ^ k₀) ≤ logb 2 (m : ℝ) :=
        logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hin)
      rw [logb_pow] at this
      push_cast at this
      exact this
    exact one_div_le_one_div_of_le (by positivity) hle
  rw [psiT_eq S u' (u + 1) hS (by nlinarith)]
  unfold psiT
  rw [← Finset.add_sum_erase _ _ hk₀, ← Finset.add_sum_erase _ _ hk₀, if_neg (by omega),
    if_pos (hin.trans hmu), zero_add]
  have hrest : (∑ k ∈ (Finset.range (u + 1)).erase k₀,
      if S ^ 2 ^ k ≤ u' then 1 / (2 ^ k * logb 2 (S : ℝ)) else 0) ≤
      ∑ k ∈ (Finset.range (u + 1)).erase k₀,
      if S ^ 2 ^ k ≤ u then 1 / (2 ^ k * logb 2 (S : ℝ)) else 0 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hu'u : u' ≤ u := by nlinarith
    split_ifs with h1 h3
    · exact le_rfl
    · exact absurd (h1.trans hu'u) h3
    · positivity
    · exact le_rfl
  linarith

/-- Total simultaneous-top charge per coordinate: `psiT S u ≤ 2 / log₂ S` (Lemma 3). -/
theorem psiT_le {S : ℕ} (hS : 2 ≤ S) (u : ℕ) : psiT S u ≤ 2 / logb 2 S := by
  have hL := logb_pos_of_two_le hS
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
    have := hasSum_geometric_two
    simpa using this
  calc psiT S u ≤ ∑ k ∈ Finset.range (u + 1), (1 / 2 : ℝ) ^ k / logb 2 S := by
        unfold psiT
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · apply le_of_eq
          rw [one_div_pow, div_div]
        · positivity
    _ = (∑ k ∈ Finset.range (u + 1), (1 / 2 : ℝ) ^ k) / logb 2 S := by rw [Finset.sum_div]
    _ ≤ 2 / logb 2 S := by
        apply div_le_div_of_nonneg_right _ hL.le
        exact (hgeom.summable.sum_le_tsum _ (fun k _ => by positivity)).trans_eq hgeom.tsum_eq

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
