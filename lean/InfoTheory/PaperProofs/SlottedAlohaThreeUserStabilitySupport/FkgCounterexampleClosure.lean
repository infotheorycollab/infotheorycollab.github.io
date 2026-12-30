import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.NUserFKG
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.FkgUnimodality
import Lean.Util.CollectAxioms

/-! Exact region and service consequences of the four-user association counterexample. -/

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem counter_cube : (Finset.univ : Finset (Fin 3 → Bool)) =
    {![false, false, false], ![true, false, false], ![false, true, false], ![false, false, true],
     ![true, true, false], ![true, false, true], ![false, true, true], ![true, true, true]} := by
  decide

private theorem counter_expectation_expand (f : (Fin 3 → Bool) → ℚ) :
    (∑ b, piCounter b * f b) =
      7 / 20 * f ![false, false, false] + 3 / 20 * f ![true, false, false] +
      3 / 20 * f ![false, true, false] + 3 / 20 * f ![false, false, true] + 1 / 5 * f ![true, true, true] := by
  rw [counter_cube]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num [piCounter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] <;> ring

/-- The existing rational masses are a probability law. -/
theorem aloha_counterexample_is_probability :
    (∀ b, 0 ≤ piCounter b) ∧ (∑ b, piCounter b) = 1 := by
  refine ⟨?_, piCounter_sum⟩
  intro b
  unfold piCounter
  cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num

/-- The rational counterexample violates the real FKG lattice condition. -/
theorem aloha_counterexample_not_fkg : ¬ SatisfiesFKGLattice (fun b => (piCounter b : ℝ)) := by
  intro h
  let b : Fin 3 → Bool := ![true, false, false]
  let c : Fin 3 → Bool := ![false, true, false]
  have hj : boolJoin b c = ![true, true, false] := by decide
  have hm : boolMeet b c = ![false, false, false] := by decide
  have ht := h.2 b c
  rw [hj, hm] at ht
  have hv : (piCounter ![true, true, false] : ℝ) * (piCounter ![false, false, false] : ℝ) -
      (piCounter b : ℝ) * (piCounter c : ℝ) = -(9 / 400 : ℝ) := by
    have hrat : piCounter ![true, true, false] * piCounter ![false, false, false] -
        piCounter b * piCounter c = -(9 / 400 : ℚ) := piCounter_fkg_violation
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun r : ℚ => (r : ℝ)) hrat
  linarith only [ht, hv]

private def counterSilenceFactor (p : ℚ) (b : Fin 3 → Bool) (i : Fin 3) : ℚ :=
  if b i then 1 - p else 1

/-- The normalized dominant success rate of the finite busy-state law. -/
def alohaCounterexampleIdle (p : ℚ) : ℚ :=
  ∑ b, piCounter b * ∏ i, counterSilenceFactor p b i

/-- The normalized ordinary rate for a specified user under the same law. -/
def alohaCounterexampleRate (p : ℚ) (j : Fin 3) : ℚ :=
  ∑ b, piCounter b * ((1 - counterSilenceFactor p b j) *
    ∏ i ∈ Finset.univ.erase j, counterSilenceFactor p b i)

/-- Exact symbolic evaluation of the idle and singleton probabilities. -/
theorem aloha_counterexample_expected_rates (p : ℚ) :
    alohaCounterexampleIdle p = 7 / 20 + 9 / 20 * (1 - p) + 1 / 5 * (1 - p) ^ 3 ∧
    ∀ j, alohaCounterexampleRate p j = 3 / 20 * p + 1 / 5 * p * (1 - p) ^ 2 := by
  constructor
  · unfold alohaCounterexampleIdle
    rw [counter_expectation_expand]
    norm_num [counterSilenceFactor, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;> ring
  · intro j
    have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    unfold alohaCounterexampleRate
    rw [counter_expectation_expand]
    fin_cases j <;>
      norm_num [h0, h1, h2, Finset.prod_pair, counterSilenceFactor, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;> ring

noncomputable section

private def equalRate (a : ℝ) : Fin 3 → ℝ := fun _ => a

private theorem equal_rate_load (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    alohaLoadFunction (equalRate a) t = (t + a) ^ 3 / t ^ 2 := by
  simp only [alohaLoadFunction, equalRate, Fin.prod_univ_three]
  field_simp [ht] <;> ring

private theorem equal_rate_critical {a : ℝ} (ha : 0 < a) : alohaLoadSum (equalRate a) (2 * a) = 1 := by
  simp only [alohaLoadSum, equalRate, Fin.sum_univ_three]
  have h : 0 < 2 * a + a := by linarith only [ha]
  field_simp [h.ne'] <;> ring

/-- The symmetric section of the three-user persistent rate region is exactly
`0 ≤ a ≤ 4/27`. -/
theorem aloha_three_equal_rate_mem_iff {a : ℝ} (ha : 0 ≤ a) :
    equalRate a ∈ regionM 3 ↔ a ≤ 4 / 27 := by
  rcases eq_or_lt_of_le ha with he | hp
  · subst a
    have hz : equalRate 0 ∈ regionM 3 := by
      refine ⟨fun _ => le_rfl, fun _ => 0, fun _ => by norm_num, fun _ => ?_⟩
      simp [alohaThroughput, equalRate]
    exact ⟨fun _ => by norm_num, fun _ => hz⟩
  · have ht : 0 < 2 * a := mul_pos (by norm_num) hp
    have hregion := (aloha_two_positive_region_and_idle (a := equalRate a) (fun _ => hp.le)
      (i := 0) (j := 1) (by decide) hp hp ht (equal_rate_critical hp)).1
    rw [hregion, equal_rate_load a ht.ne']
    have h : (2 * a + a) ^ 3 / (2 * a) ^ 2 = 27 / 4 * a := by
      field_simp [hp.ne'] <;> ring
    rw [h]
    constructor <;> intro hb <;> linarith only [hb]

private theorem one_third_throughput (j : Fin 3) : alohaThroughput (equalRate (1 / 3)) j = 4 / 27 := by
  unfold alohaThroughput equalRate
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A strictly positive equal-rate point strictly below the symmetric maximum
is an interior point of the full three-dimensional region. -/
theorem aloha_three_equal_rate_mem_interior {a : ℝ} (ha : 0 < a) (hmax : a < 4 / 27) :
    equalRate a ∈ interior (regionM 3) := by
  let U : Set (Fin 3 → ℝ) := {v | ∀ j, v j ∈ Ioo 0 (4 / 27)}
  have hopen : IsOpen U := by
    have he : U = ⋂ j : Fin 3, (fun v : Fin 3 → ℝ => v j) ⁻¹' Ioo 0 (4 / 27) := by
      ext v
      simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hsub : U ⊆ regionM 3 := by
    intro v hv
    refine ⟨fun j => (hv j).1.le, equalRate (1 / 3), fun _ => by norm_num [equalRate], fun j => ?_⟩
    rw [one_third_throughput]
    exact (hv j).2.le
  exact mem_interior.2 ⟨U, hsub, hopen, fun _ => ⟨ha, hmax⟩⟩

private def counterRateVector (p : ℚ) : Fin 3 → ℝ := fun j => alohaCounterexampleRate p j

/-- At attempt probability one, the actual law produces a vector outside the
persistent-queue region. -/
theorem aloha_counterexample_at_one_nonmember : counterRateVector 1 ∉ regionM 3 := by
  have hr : counterRateVector 1 = equalRate (3 / 20) := by
    funext j
    unfold counterRateVector equalRate
    rw [(aloha_counterexample_expected_rates 1).2 j]
    norm_num
  rw [hr, aloha_three_equal_rate_mem_iff (by norm_num)]
  norm_num

/-- At attempt probability `49/50`, the actual rates are interior, but the
normalized dominant rate exceeds the greatest persistent-queue idle probability. -/
theorem aloha_counterexample_at_49_50_overshoot :
    let a := counterRateVector (49 / 50)
    let a₀ : ℝ := alohaCounterexampleIdle (49 / 50)
    a = equalRate (183848 / 1250000) ∧ a₀ = 448752 / 1250000 ∧
    a ∈ interior (regionM 3) ∧
    alohaLoadFunction a a₀ = (632600 : ℝ) ^ 3 / (448752 ^ 2 * 1250000) ∧
    (100569 / 100000 : ℝ) < alohaLoadFunction a a₀ ∧
    ∃ r, IsGreatest (alohaFeasibleIdle a) r ∧ IsGreatest {t | 0 < t ∧ alohaLoadFunction a t = 1} r ∧
      (3413263 / 10000000 : ℝ) < r ∧ r < 3413264 / 10000000 ∧ r < a₀ := by
  intro a a₀
  let c : ℝ := 183848 / 1250000
  have ha : a = equalRate c := by
    funext j
    dsimp only [a, counterRateVector, equalRate, c]
    rw [(aloha_counterexample_expected_rates (49 / 50)).2 j]
    norm_num
  have ha₀ : a₀ = 448752 / 1250000 := by
    dsimp only [a₀]
    rw [(aloha_counterexample_expected_rates (49 / 50)).1]
    norm_num
  have hc : 0 < c := by norm_num [c]
  have hcMax : c < 4 / 27 := by norm_num [c]
  have ht : 0 < 2 * c := mul_pos (by norm_num) hc
  have hinterior : equalRate c ∈ interior (regionM 3) := aloha_three_equal_rate_mem_interior hc hcMax
  have hmember := interior_subset hinterior
  have hregion := aloha_two_positive_region_and_idle (a := equalRate c) (fun _ => hc.le)
    (i := 0) (j := 1) (by decide) hc hc ht (equal_rate_critical hc)
  obtain ⟨r, hr, hroot, hgreatRoot, hgreatIdle, _⟩ := hregion.2 hmember
  have hmono := (aloha_load_strict_unimodal (a := equalRate c) (i := 0)
    (fun _ => hc.le) hc ht (equal_rate_critical hc)).2.monotoneOn
  have hL : 2 * c ≤ (3413263 / 10000000 : ℝ) := by norm_num [c]
  have hU : 2 * c ≤ (3413264 / 10000000 : ℝ) := by norm_num [c]
  have hFL : alohaLoadFunction (equalRate c) (3413263 / 10000000) < 1 := by
    rw [equal_rate_load c (t := 3413263 / 10000000) (by norm_num)]
    norm_num [c]
  have hFU : 1 < alohaLoadFunction (equalRate c) (3413264 / 10000000) := by
    rw [equal_rate_load c (t := 3413264 / 10000000) (by norm_num)]
    norm_num [c]
  have hrl : (3413263 / 10000000 : ℝ) < r := by
    by_contra! h
    have hh := hmono hr.1 hL h
    rw [hroot] at hh
    exact (not_lt_of_ge hh) hFL
  have hru : r < (3413264 / 10000000 : ℝ) := by
    by_contra! h
    have hh := hmono hU hr.1 h
    rw [hroot] at hh
    exact (not_lt_of_ge hh) hFU
  refine ⟨ha, ha₀, ?_, ?_, ?_, r, ?_, ?_, hrl, hru, ?_⟩
  · simpa only [ha] using hinterior
  · rw [ha, ha₀, equal_rate_load c (t := 448752 / 1250000) (by norm_num)]
    norm_num [c]
  · rw [ha, ha₀, equal_rate_load c (t := 448752 / 1250000) (by norm_num)]
    norm_num [c]
  · simpa only [ha] using hgreatIdle
  · simpa only [ha] using hgreatRoot
  · apply hru.trans
    rw [ha₀]
    norm_num

open Lean Elab Command in
run_cmd do
  for n in [``aloha_counterexample_is_probability, ``thm6_part4_strict_pa, ``aloha_counterexample_not_fkg,
      ``aloha_counterexample_expected_rates, ``aloha_three_equal_rate_mem_iff, ``aloha_three_equal_rate_mem_interior,
      ``aloha_counterexample_at_one_nonmember, ``aloha_counterexample_at_49_50_overshoot] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
