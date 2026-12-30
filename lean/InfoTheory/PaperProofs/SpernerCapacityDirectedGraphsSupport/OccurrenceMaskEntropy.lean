import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The entropy of a distribution on occurrence masks is at most the mask length times
its mean-coordinate binary entropy. The bound is used for both envelope and fixed-length
vertex-deletion arguments. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The Bernoulli product distribution of prescribed expected mask size maximizes
entropy. `p` is the average density across all mask coordinates. -/
theorem occurrenceMask_entropy_le {k : ℕ} (q : Finset (Fin k) → ℝ)
    (hqnonneg : ∀ S, 0 ≤ q S) (hq : ∑ S, q S = 1) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hmean : ∑ S, q S * (S.card : ℝ) = (k : ℝ) * p) :
    -(∑ S, q S * Real.log (q S)) ≤ (k : ℝ) * binaryEntropyNat p := by
  let b (S : Finset (Fin k)) := p ^ S.card * (1 - p) ^ (k - S.card)
  have hbpos (S) : 0 < b S := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  have hb : ∑ S, b S = 1 := by
    simpa only [b, Finset.prod_const, Finset.card_compl, Finset.card_univ, Fintype.card_fin,
      add_sub_cancel, one_pow] using
      (Fintype.prod_add (fun _ : Fin k => p) (fun _ : Fin k => 1 - p)).symm
  have hgibbs : ∑ S, (q S * Real.log (b S) - q S * Real.log (q S)) ≤ 0 := by
    calc
      _ ≤ ∑ S, (b S - q S) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases h : q S = 0
        · simpa only [h, zero_mul, sub_zero] using (hbpos S).le
        · have hpos : 0 < q S := lt_of_le_of_ne (hqnonneg S) (Ne.symm h)
          have hlog := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (hbpos S) hpos)) hpos.le
          simp only [Real.log_div (hbpos S).ne' h, mul_sub, mul_one,
            ← mul_div_assoc, mul_div_cancel_left₀ _ h] at hlog
          exact hlog
      _ = 0 := by rw [Finset.sum_sub_distrib, hb, hq, sub_self]
  have hremain : ∑ S, q S * ((k - S.card : ℕ) : ℝ) = (k : ℝ) * (1 - p) := by
    calc
      _ = ∑ S, (q S * (k : ℝ) - q S * (S.card : ℝ)) := by
        apply Finset.sum_congr rfl
        intro S _
        have hcard : S.card ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
        rw [Nat.cast_sub hcard, mul_sub]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq, hmean, one_mul]; ring
  have hcross : ∑ S, q S * Real.log (b S) = -((k : ℝ) * binaryEntropyNat p) := by
    calc
      _ = ∑ S, ((q S * (S.card : ℝ)) * Real.log p +
          (q S * ((k - S.card : ℕ) : ℝ)) * Real.log (1 - p)) := by
        apply Finset.sum_congr rfl
        intro S _
        dsimp only [b]
        rw [Real.log_mul (pow_pos hp _).ne' (pow_pos (sub_pos.mpr hp') _).ne',
          Real.log_pow, Real.log_pow]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hmean, hremain]
        unfold binaryEntropyNat
        ring
  rw [Finset.sum_sub_distrib, hcross] at hgibbs
  linarith

/-- The same entropy bound holds at the two endpoints of the parameter range. -/
theorem occurrenceMask_entropy_le_closed {k : ℕ} (q : Finset (Fin k) → ℝ)
    (hqnonneg : ∀ S, 0 ≤ q S) (hq : ∑ S, q S = 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hmean : ∑ S, q S * (S.card : ℝ) = (k : ℝ) * p) :
    -(∑ S, q S * Real.log (q S)) ≤ (k : ℝ) * binaryEntropyNat p := by
  have hpoint (A : Finset (Fin k)) (hzero : ∀ S ≠ A, q S = 0) :
      ∑ S, q S * Real.log (q S) = 0 := by
    have hqA : q A = 1 := by
      calc
        q A = ∑ S, q S := (Finset.sum_eq_single A (fun S _ h => hzero S h) (by simp)).symm
        _ = 1 := hq
    calc
      _ = q A * Real.log (q A) :=
        Finset.sum_eq_single A (fun S _ h => by simp [hzero S h]) (by simp)
      _ = 0 := by simp [hqA]
  by_cases h0 : p = 0
  · subst p
    have hmean0 : ∑ S, q S * (S.card : ℝ) = 0 := by simpa using hmean
    have hzero (S : Finset (Fin k)) (hS : S ≠ ∅) : q S = 0 := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun T (_ : T ∈ Finset.univ) => mul_nonneg (hqnonneg T) (Nat.cast_nonneg T.card))).mp
        hmean0 S (Finset.mem_univ S)
      have hSc : (0 : ℝ) < S.card := by exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hS).card_pos
      exact (mul_eq_zero.mp hterm).resolve_right hSc.ne'
    simp [hpoint ∅ hzero, binaryEntropyNat]
  · by_cases h1 : p = 1
    · subst p
      have hmean0 : ∑ S, q S * ((Finset.univ : Finset (Fin k)).card - (S.card : ℝ)) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul, hmean]
        simp
      have hzero (S : Finset (Fin k)) (hS : S ≠ Finset.univ) : q S = 0 := by
        have hcard (T : Finset (Fin k)) :
            (T.card : ℝ) ≤ ((Finset.univ : Finset (Fin k)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.subset_univ T)
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun T (_ : T ∈ Finset.univ) => mul_nonneg (hqnonneg T) (sub_nonneg.mpr (hcard T)))).mp
          hmean0 S (Finset.mem_univ S)
        have hSc : S.card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hS⟩)
        exact (mul_eq_zero.mp hterm).resolve_right (sub_pos.mpr (by exact_mod_cast hSc)).ne'
      simp [hpoint Finset.univ hzero, binaryEntropyNat]
    · exact occurrenceMask_entropy_le q hqnonneg hq (lt_of_le_of_ne hp (Ne.symm h0))
        (lt_of_le_of_ne hp' h1) hmean

/-- For a finite population partitioned by occurrence masks, its log size is at most the sum
of the mask entropy bound and the average conditional log size of its fibers. -/
theorem occurrenceMask_log_card_le {k N : ℕ} (hN : 0 < N) (c : Finset (Fin k) → ℕ)
    (hc : ∑ S, c S = N) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hmean : ∑ S, (c S : ℝ) * (S.card : ℝ) = (k : ℝ) * (N : ℝ) * p) :
    Real.log (N : ℝ) ≤ (k : ℝ) * binaryEntropyNat p +
      ∑ S, ((c S : ℝ) / (N : ℝ)) * Real.log (c S : ℝ) := by
  let q (S : Finset (Fin k)) := (c S : ℝ) / (N : ℝ)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : ∑ S, q S = 1 := by
    simp only [q, ← Finset.sum_div, ← Nat.cast_sum, hc, div_self hNR.ne']
  have hmeanq : ∑ S, q S * (S.card : ℝ) = (k : ℝ) * p := by
    calc
      _ = (∑ S, (c S : ℝ) * (S.card : ℝ)) / (N : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by rw [hmean]; field_simp [hNR.ne']
  have h := occurrenceMask_entropy_le_closed q (fun S => div_nonneg (Nat.cast_nonneg _) hNR.le)
    hq hp hp' hmeanq
  have hlog : ∑ S, q S * Real.log (q S) = ∑ S, q S * Real.log (c S : ℝ) - Real.log (N : ℝ) := by
    calc
      _ = ∑ S, (q S * Real.log (c S : ℝ) - q S * Real.log (N : ℝ)) := by
        apply Finset.sum_congr rfl
        intro S _
        by_cases hz : c S = 0
        · simp [q, hz]
        · have hzR : (c S : ℝ) ≠ 0 := by exact_mod_cast hz
          rw [show q S = (c S : ℝ) / (N : ℝ) by rfl, Real.log_div hzR hNR.ne', mul_sub]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]
  rw [hlog] at h
  exact (by linarith : Real.log (N : ℝ) ≤ (k : ℝ) * binaryEntropyNat p + ∑ S, q S * Real.log (c S : ℝ))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
