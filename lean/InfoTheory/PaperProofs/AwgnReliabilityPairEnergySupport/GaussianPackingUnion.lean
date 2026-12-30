import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianHalfspace
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GeomAndShortening

/-! The pairwise union bound for maximum-likelihood AWGN decoding. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel

/-- Under unit noise, a competitor can have at least the transmitted word's
likelihood with probability at most the exponential pairwise bound. -/
theorem awgn_pairwise_likelihood_event_le {n : ℕ} (x y : Fin n → ℝ) :
    (awgnNoise n 1).real
      {z | awgnBlockLLR 1 1 x (x + z) ≤ awgnBlockLLR 1 1 y (x + z)} ≤
        Real.exp (-sqDist x y / 8) := by
  have hDist : sqNorm (y - x) = sqDist x y := by
    unfold sqNorm sqDist
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have hEvent : {z | awgnBlockLLR 1 1 x (x + z) ≤ awgnBlockLLR 1 1 y (x + z)} =
      {z | sqDist x y / 2 ≤ innerProd (y - x) z} :=
    Set.ext (awgn_score_le_iff_innerProd_ge x y)
  rw [hEvent]
  by_cases hh : 0 < sqDist x y
  · change (awgnRefLaw n 1).real _ ≤ _
    have hv : 0 < sqNorm (y - x) := by rwa [hDist]
    rw [awgnRefLaw_real_innerProd_ge (y - x) hv _, hDist]
    have hS : 0 < Real.sqrt (sqDist x y) := Real.sqrt_pos.mpr hh
    have hDiv : sqDist x y / 2 / Real.sqrt (sqDist x y) = Real.sqrt (sqDist x y) / 2 := by
      field_simp
      nlinarith [Real.sq_sqrt hh.le]
    rw [hDiv]
    refine (lemma1_gaussian_tail (div_nonneg hS.le (by norm_num))).2.trans (le_of_eq ?_)
    congr 1
    nlinarith [Real.sq_sqrt hh.le]
  · have h0 : sqDist x y = 0 := le_antisymm (le_of_not_gt hh) (sqDist_nonneg x y)
    simp only [h0, neg_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one

/-- The per-message likelihood union bound, with any rule for decoder ties. -/
theorem awgn_maximizing_decoder_conditional_union_bound {n M : ℕ} (C : AwgnCode n M)
    (hmax : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z) (i : Fin M) :
    (awgnErrorProb C 1 i).toReal ≤
      ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (C.encoder i) (C.encoder j) / 8) := by
  let E (j : Fin M) := {z | awgnBlockLLR 1 1 (C.encoder i) (C.encoder i + z) ≤
    awgnBlockLLR 1 1 (C.encoder j) (C.encoder i + z)}
  have hSubset : {z | C.decoder (C.encoder i + z) ≠ i} ⊆
      ⋃ j ∈ Finset.univ.erase i, E j := by
    intro z hz
    exact mem_iUnion.mpr ⟨C.decoder (C.encoder i + z), mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩, hmax _ i⟩⟩
  calc
    (awgnErrorProb C 1 i).toReal ≤ (awgnNoise n 1).real (⋃ j ∈ Finset.univ.erase i, E j) :=
      measureReal_mono hSubset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.univ.erase i, (awgnNoise n 1).real (E j) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => awgn_pairwise_likelihood_event_le _ _

/-- A maximizing decoder's average error is at most the pair energy of its
constellation. -/
theorem awgn_maximizing_decoder_avg_union_bound {n M : ℕ} (C : AwgnCode n M)
    (hmax : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z) :
    (awgnAvgErrorProb C 1).toReal ≤ pairEnergy C.encoder := by
  rw [awgnAvgErrorProb_toReal]
  unfold pairEnergy
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => awgn_maximizing_decoder_conditional_union_bound C hmax i)
    (by positivity)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
