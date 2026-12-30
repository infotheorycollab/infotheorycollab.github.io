import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedPrefix
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixes
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPlus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite estimates used to bound the rate loss from discarding non-Rate-1 prefixes. -/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The all-plus descendant of a Rate-0 prefix bounds its Bhattacharyya deficit. -/
theorem deficit_le_of_allPlus_bad {z f : ℝ} {t : ℕ}
    (hbad : Real.exp (-f * Real.log 2) ≤ z ^ (2 ^ t : ℕ)) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    1 - z ≤ Real.log 2 * f / (2 : ℝ) ^ t := by
  have hpow : 0 < z ^ (2 ^ t : ℕ) := (Real.exp_pos _).trans_le hbad
  have hzpos : 0 < z := by
    by_contra! hzero
    have heq := le_antisymm hzero hz.1
    simp [heq] at hpow
  have hn : 0 < (2 : ℝ) ^ t := by positivity
  have hlog := Real.log_le_log (Real.exp_pos (-f * Real.log 2)) hbad
  rw [Real.log_exp, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog
  have hlin := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hzpos) hn.le
  apply (le_div_iff₀ hn).2
  nlinarith only [hlin, hlog]

/-- The mean prefix capacity is at most the retained fraction, plus the mixed
fraction and a uniform capacity bound on Rate-0 prefixes. -/
theorem truncatedRate_bound {s t : ℕ} (p : Word (s + t) → Prop)
    (prefixCapacity : Word s → ℝ) (root δ : ℝ) (hδ : 0 ≤ δ)
    (hmean : ∑ w, prefixCapacity w = (2 : ℝ) ^ s * root)
    (hone : ∀ w, prefixCapacity w ≤ 1)
    (hbad : ∀ w, (∀ u, ¬p (joinWords s t (w, u))) → prefixCapacity w ≤ δ) :
    letI := Classical.decPred (goodPrefix p)
    root ≤ ((Finset.univ.filter (goodPrefix p)).card : ℝ) / 2 ^ s +
      (mixedCount p s : ℝ) / 2 ^ s + δ := by
  classical
  let g : Word s → ℝ := fun w => if goodPrefix p w then 1 else 0
  let d : Word s → ℝ := fun w => if MixedPrefix p (Nat.le_add_right s t) w then 1 else 0
  have hpoint (w : Word s) : prefixCapacity w ≤ g w + d w + δ := by
    by_cases hg : goodPrefix p w
    · have hd : 0 ≤ d w := by simp [d, apply_ite]
      simp only [g, ite_eq_left hg]
      linarith [hone w]
    · by_cases hm : MixedPrefix p (Nat.le_add_right s t) w
      · simp only [g, d, ite_eq_right hg, ite_eq_left hm]
        linarith [hone w]
      · have hn : ∀ u, ¬p (joinWords s t (w, u)) := by
          intro u hu
          obtain ⟨v, hv⟩ := not_forall.mp hg
          exact hm ((mixedPrefix_suffix w p).2 ⟨⟨u, hu⟩, ⟨v, hv⟩⟩)
        simpa [g, d, hg, hm] using hbad w hn
  have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpoint w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmean] at hs
  have hg : ∑ w, g w = ((Finset.univ.filter (goodPrefix p)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp [g]
  have hd : ∑ w, d w = (mixedCount p s : ℝ) := by
    simp [mixedCount, d, Nat.le_add_right s t]
  rw [hg, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  have hpositive : 0 < (2 : ℝ) ^ s := by positivity
  rw [mul_comm ((2 : ℝ) ^ s) root] at hs
  apply (le_div_iff₀ hpositive).2 at hs
  convert hs using 1
  field_simp

/-- The number of retained leaves multiplies by the full suffix cardinality. -/
theorem truncatedInformation_rate {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (goodPrefix p)] [DecidablePred (truncatedInformation p)] :
    (Fintype.card {w // truncatedInformation p w} : ℝ) / 2 ^ (s + t) =
      (Fintype.card {w // goodPrefix p w} : ℝ) / 2 ^ s := by
  rw [← Fintype.card_congr (truncatedColumns p), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- An all-minus descendant below threshold certifies a Rate-1 node's own overlap. -/
theorem mixtureOverlap_lt_of_allMinus_lt (μ : ProbabilityMeasure OverlapLabel) (t : ℕ) (τ : ℝ)
    (h : mixtureOverlap (syntheticPrefix minusOverlapMixture plusOverlapMixture μ
      (List.replicate t false)) < τ) : mixtureOverlap μ < τ := by
  induction t generalizing μ with
  | zero => simpa [syntheticPrefix] using h
  | succ t ih =>
    exact (mixtureOverlap_le_minus μ).trans_lt
      (ih (minusOverlapMixture μ) (by simpa [List.replicate_succ, syntheticPrefix] using h))

theorem mixtureOverlap_allPlus (μ : ProbabilityMeasure OverlapLabel) (t : ℕ) :
    mixtureOverlap (syntheticPrefix minusOverlapMixture plusOverlapMixture μ (List.replicate t true)) =
      mixtureOverlap μ ^ (2 ^ t : ℕ) := by
  induction t generalizing μ with
  | zero => simp [syntheticPrefix]
  | succ t ih =>
    rw [List.replicate_succ, syntheticPrefix, ih, mixtureOverlap_plus_sq, ← pow_mul, ← pow_succ']

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
