import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgUnimodality
import Mathlib.Analysis.SpecificLimits.Normed
import Lean.Util.CollectAxioms

/-! Geometric batch weights in the rate-one contention-epoch embedding,
and the persistent-rate image used in Anantharam's theorem. -/

open Finset Set
open scoped BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Probability of (n) arrival marks before the next contention mark,
under competing clocks with total arrival intensity (L) and contention intensity one. -/
def alohaCTBatchCountWeight (L : ℝ) (n : ℕ) : ℝ := (L / (1 + L)) ^ n / (1 + L)

/-- The weight of one ordered list of arrivals followed by a contention mark. -/
def alohaCTBatchWordWeight {m n : ℕ} (rates : Fin m → ℝ≥0) (w : Fin n → Fin m) : ℝ :=
  let R := 1 + ∑ j, (rates j : ℝ)
  (∏ i, (rates (w i) : ℝ) / R) / R

/-- The total count has exactly the geometric mass, including the all-zero
arrival case. -/
theorem aloha_ct_embedded_count_weight {m : ℕ} (rates : Fin m → ℝ≥0) (n : ℕ) :
    (∑ w : Fin n → Fin m, alohaCTBatchWordWeight rates w) =
      alohaCTBatchCountWeight (∑ j, (rates j : ℝ)) n := by
  unfold alohaCTBatchWordWeight alohaCTBatchCountWeight
  dsimp only
  rw [← Finset.sum_div, ← Fintype.sum_pow (fun j : Fin m =>
    (rates j : ℝ) / (1 + ∑ k, (rates k : ℝ))) n, ← Finset.sum_div]

/-- Given a positive total arrival rate, the word mass factors into the
geometric count mass times the independent user-label probabilities. -/
theorem aloha_ct_embedded_labels {m n : ℕ} (rates : Fin m → ℝ≥0)
    (hL : 0 < ∑ j, (rates j : ℝ)) (w : Fin n → Fin m) :
    alohaCTBatchWordWeight rates w =
      alohaCTBatchCountWeight (∑ j, (rates j : ℝ)) n *
        ∏ i, (rates (w i) : ℝ) / (∑ j, (rates j : ℝ)) := by
  let L : ℝ := ∑ j, (rates j : ℝ)
  have h (j : Fin m) : (rates j : ℝ) / (1 + L) = ((rates j : ℝ) / L) * (L / (1 + L)) := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ (ne_of_gt (show 0 < L from hL))]
  change (∏ i, (rates (w i) : ℝ) / (1 + L)) / (1 + L) =
    ((L / (1 + L)) ^ n / (1 + L)) * ∏ i, (rates (w i) : ℝ) / L
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The geometric batch has mean (L), the sum of the physical arrival rates. -/
theorem aloha_ct_embedded_count_mean (L : ℝ) (hL : 0 ≤ L) :
    (∑' n : ℕ, (n : ℝ) * alohaCTBatchCountWeight L n) = L := by
  let r := L / (1 + L)
  have hR : 0 < 1 + L := add_pos_of_pos_of_nonneg zero_lt_one hL
  have hr0 : 0 ≤ r := div_nonneg hL hR.le
  have hr1 : r < 1 := (div_lt_one hR).mpr (by linarith)
  have hrnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs := tsum_descFactorial_mul_geometric_of_norm_lt_one 1 hrnorm
  simp only [Nat.descFactorial_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hs
  calc
    _ = (∑' n : ℕ, (n : ℝ) * r ^ n) / (1 + L) := by
      unfold alohaCTBatchCountWeight
      simp_rw [← mul_div_assoc]
      exact tsum_div_const
    _ = _ := by
      rw [hs]
      have h : 1 - r = 1 / (1 + L) := by
        dsimp only [r]
        field_simp [hR.ne']
        <;> ring
      rw [h, one_div_pow, div_div_eq_mul_div, div_one]
      dsimp only [r]
      field_simp [hR.ne'] <;> ring

/-- Anantharam's persistent-throughput image equals the downward-closed
Massey–Mathys region, including its coordinate-axis boundary. -/
theorem aloha_persistent_image_eq_regionM {m : ℕ} (hm : 0 < m) :
    (fun q : Fin m → ℝ => alohaThroughput q) '' {q | ∀ j, q j ∈ Icc (0 : ℝ) 1} = regionM m := by
  ext a
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun j => mul_nonneg (hq j).1 (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hq k).2),
      q, hq, fun _ => le_rfl⟩
  · intro ha
    by_cases ht : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j
    · obtain ⟨i, j, hij, hi, hj⟩ := ht
      obtain ⟨t, ⟨ht, hc⟩, _⟩ := aloha_load_critical_point ha.1 hij hi hj
      obtain ⟨r, _, _, _, _, hq, _, hrates⟩ :=
        (aloha_two_positive_region_and_idle ha.1 hij hi hj ht hc).2 ha
      exact ⟨fun j => a j / (r + a j), fun j => ⟨(hq j).1, (hq j).2.le⟩, funext hrates⟩
    · have hsingle (i j : Fin m) (hi : 0 < a i) (hj : 0 < a j) : i = j := by
        by_contra hne
        exact ht ⟨i, j, hne, hi, hj⟩
      obtain ⟨_, hregion, haxis⟩ := aloha_at_most_one_positive_region_and_idle hm ha.1 hsingle
      have hsum := hregion.mp ha
      have ha1 (j : Fin m) : a j ≤ 1 :=
        (Finset.single_le_sum (fun i _ => ha.1 i) (Finset.mem_univ j)).trans hsum
      exact ⟨a, fun j => ⟨ha.1 j, ha1 j⟩, funext (haxis hsum).2.2⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_embedded_count_weight, ``aloha_ct_embedded_labels, ``aloha_ct_embedded_count_mean,
      ``aloha_persistent_image_eq_regionM] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
