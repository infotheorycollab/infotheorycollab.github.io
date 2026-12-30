import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SmallLengthRateDrops
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateTailFromDrops

/-! The logarithmic envelope drop in Theorem 5(1) is governed by the same conditional
mask entropy used for finite envelopes in Theorem 4. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

/-- A maximizing codebook in a finite envelope gives the deletion entropy bound
with the envelope after deletion as the conditional replacement. -/
theorem logEnvelope_deletion_entropy {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) (v : V) [Nonempty {u : V // u ≠ v}] {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (C : Finset (Fin k → V)) (hC : IsSpernerCode D k C) (hCne : C.Nonempty)
    (hOpt : (C.card : ℝ) = (spernerEnvelope D m) ^ k) :
    let p := codebookVertexFrequency C v
    Real.log (spernerEnvelope D m) ≤
      binaryEntropyNat p + (1 - p) * Real.log (spernerEnvelope (deleteVertex D v) m) := by
  intro p
  let T := spernerEnvelope (deleteVertex D v) m
  let mask (x : Fin k → V) := Finset.univ.filter (fun i : Fin k => x i = v)
  let c (S : Finset (Fin k)) := (C.filter (fun x => mask x = S)).card
  let q (S : Finset (Fin k)) := (c S : ℝ) / (C.card : ℝ)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
  have hT : 0 < T := zero_lt_one.trans_le (one_le_spernerEnvelope (deleteVertex D v) m)
  have hc : ∑ S, c S = C.card :=
    (Finset.card_eq_sum_card_fiberwise (f := mask) (s := C) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hq (S) : 0 ≤ q S := div_nonneg (Nat.cast_nonneg _) hCR.le
  have hq1 : ∑ S, q S = 1 := by
    simp only [q, ← Finset.sum_div, ← Nat.cast_sum, hc, div_self hCR.ne']
  have hfreq : p = (∑ S, q S * (S.card : ℝ)) / (k : ℝ) := codebookVertexFrequency_eq_mask hk C hCne v
  have hqmean : ∑ S, q S * (S.card : ℝ) = (k : ℝ) * p := by
    rw [hfreq, mul_div_cancel₀ _ hkR.ne']
  have hmean : ∑ S, (c S : ℝ) * (S.card : ℝ) = (k : ℝ) * (C.card : ℝ) * p := by
    have hsum : ∑ S, q S * (S.card : ℝ) = (∑ S, (c S : ℝ) * (S.card : ℝ)) / (C.card : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by dsimp [q]; ring
    rw [hsum, div_eq_iff hCR.ne'] at hqmean
    calc
      _ = (k : ℝ) * p * (C.card : ℝ) := hqmean
      _ = _ := by ring
  have hcard (S : Finset (Fin k)) : S.card ≤ k := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hp0 : 0 ≤ p := by
    rw [hfreq]
    exact div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (hq S) (Nat.cast_nonneg _)) hkR.le
  have hp1 : p ≤ 1 := by
    rw [hfreq, div_le_one hkR]
    calc
      _ ≤ ∑ S, q S * (k : ℝ) := Finset.sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard S) (hq S)
      _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]
  have hcap (S : Finset (Fin k)) : (c S : ℝ) ≤ T ^ (k - S.card) := by
    have hW : (c S : ℝ) ≤ (spernerMaxCode (deleteVertex D v) (k - S.card) : ℝ) := by
      exact_mod_cast fiber_card_le_spernerMaxCode_deleteVertex D v k C hC S
    by_cases h0 : k - S.card = 0
    · rw [h0, pow_zero]
      simpa [h0, spernerMaxCode] using hW
    · have hkmin : 1 ≤ k - S.card := Nat.pos_of_ne_zero h0
      have hsup : (spernerMaxCode (deleteVertex D v) (k - S.card) : ℝ) ^
          ((1 : ℝ) / ((k - S.card : ℕ) : ℝ)) ≤ T := by
        change _ ≤ spernerEnvelope (deleteVertex D v) m
        unfold spernerEnvelope
        rw [dif_neg (by omega)]
        exact Finset.le_sup' (f := fun i => (spernerMaxCode (deleteVertex D v) i : ℝ) ^ ((1 : ℝ) / (i : ℝ)))
          (Finset.mem_Icc.mpr ⟨hkmin, (Nat.sub_le _ _).trans hkm⟩)
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsup (Nat.cast_nonneg (k - S.card))
      rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (by exact_mod_cast h0),
        Real.rpow_one, Real.rpow_natCast] at hrpow
      exact hW.trans hrpow
  have hremain : ∑ S, q S * ((k - S.card : ℕ) : ℝ) = (k : ℝ) * (1 - p) := by
    simp_rw [Nat.cast_sub (hcard _), mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, hqmean, one_mul]
    ring
  have hcond : ∑ S, q S * Real.log (c S : ℝ) ≤ (k : ℝ) * (1 - p) * Real.log T := by
    rw [← hremain, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S _
    rw [mul_assoc]
    by_cases hzero : c S = 0
    · simp [q, hzero]
    · refine mul_le_mul_of_nonneg_left ?_ (hq S)
      have hlog := Real.log_le_log (show 0 < (c S : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hzero) (hcap S)
      rwa [Real.log_pow] at hlog
  have hlog := (occurrenceMask_log_card_le hCne.card_pos c hc hp0 hp1 hmean).trans
    (add_le_add (le_refl _) hcond)
  rw [hOpt, Real.log_pow] at hlog
  dsimp [T] at hlog
  apply le_of_mul_le_mul_left _ hkR
  calc
    _ ≤ (k : ℝ) * binaryEntropyNat p +
        (k : ℝ) * (1 - p) * Real.log (spernerEnvelope (deleteVertex D v) m) := hlog
    _ = _ := by ring

/-- A positive frequency in an optimal codebook is at most `e/F_m` and its
logarithmic deletion drop is bounded by its binary entropy. -/
theorem logEnvelope_frequency_controls_drop {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) (v : V) [Nonempty {u : V // u ≠ v}] {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (C : Finset (Fin k → V)) (hC : IsSpernerCode D k C) (hCne : C.Nonempty)
    (hOpt : (C.card : ℝ) = (spernerEnvelope D m) ^ k) :
    let p := codebookVertexFrequency C v
    let E := spernerEnvelope D m
    let E' := spernerEnvelope (deleteVertex D v) m
    0 ≤ Real.log E - Real.log E' ∧ Real.log E - Real.log E' ≤ binaryEntropyNat p ∧ p ≤ Real.exp 1 / E := by
  intro p E E'
  have hE' : 1 ≤ E' := one_le_spernerEnvelope _ _
  have hE'pos : 0 < E' := zero_lt_one.trans_le hE'
  have hEpos : 0 < E := zero_lt_one.trans_le (one_le_spernerEnvelope _ _)
  have hlog : Real.log E' ≤ Real.log E := Real.log_le_log hE'pos (spernerEnvelope_deleteVertex_le D v m)
  have hl := logEnvelope_deletion_entropy D v hk hkm C hC hCne hOpt
  have hp_nonneg (u : V) : 0 ≤ codebookVertexFrequency C u :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have hp1 : p ≤ 1 := by
    rw [← sum_codebookVertexFrequency hk C hCne]
    exact Finset.single_le_sum (fun u _ => hp_nonneg u) (Finset.mem_univ v)
  have h2 : p * Real.log E ≤ binaryEntropyNat p := by
    have h := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hp1)
    change Real.log E ≤ binaryEntropyNat p + (1 - p) * Real.log E' at hl
    linarith
  refine ⟨sub_nonneg.mpr hlog, ?_, ?_⟩
  · change Real.log E ≤ binaryEntropyNat p + (1 - p) * Real.log E' at hl
    have h := mul_nonneg (hp_nonneg v) (Real.log_nonneg hE')
    linarith
  · by_cases hp0 : p = 0
    · rw [hp0]; positivity
    · have hp : 0 < p := lt_of_le_of_ne (hp_nonneg v) (Ne.symm hp0)
      have h := h2.trans (binaryEntropyNat_le_mul_one_sub_log hp1)
      have h' := le_of_mul_le_mul_left h hp
      rw [le_div_iff₀ hEpos, ← Real.log_le_log_iff (mul_pos hp hEpos) (Real.exp_pos 1),
        Real.log_mul hp.ne' hEpos.ne', Real.log_exp]
      linarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
