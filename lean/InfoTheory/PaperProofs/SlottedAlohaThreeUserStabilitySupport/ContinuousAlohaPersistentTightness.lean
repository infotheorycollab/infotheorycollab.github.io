import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPersistentDrift
import Lean.Util.CollectAxioms

/-! Uniform tail bounds for the physical empty-start queue. -/

open MeasureTheory Filter Finset ProbabilityTheory unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_mark_affine {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (hw : ∑ z, w z = 1) (a b : ℝ) (f : X → ℝ) (n : ℕ) :
    (harrisMarkStep w U)^[n] (fun x => a * f x + b) = fun x => a * (harrisMarkStep w U)^[n] f x + b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [Function.iterate_succ_apply']
    unfold harrisMarkStep at ⊢
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring

/-- Each coordinate has uniformly bounded exponential moment at the
uniformized ticks under strict persistent-throughput slack. -/
theorem aloha_ct_persistent_tick_exponential {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (i : Fin m) (hload : (rates i : ℝ) < alohaThroughput (fun j => (p j : ℝ)) i) :
    ∃ r B : ℝ, 1 < r ∧ 0 ≤ B ∧ ∀ n : ℕ,
      (harrisMarkStep (fun z => (alohaCTMarkLaw rates 0 p z).toReal) alohaCTUpdate)^[n]
        (fun q : AlohaCTState m => r ^ q i) 0 ≤ B := by
  let service := alohaThroughput (fun j => (p j : ℝ)) i
  have hService : 0 < service := (rates i).2.trans_lt hload
  obtain ⟨r, hr, hrr⟩ : ∃ r : ℝ, 1 < r ∧ (rates i : ℝ) < service / r := by
    by_cases h : (rates i : ℝ) = 0
    · exact ⟨2, by norm_num, by rw [h]; exact half_pos hService⟩
    · have ha : 0 < (rates i : ℝ) := lt_of_le_of_ne (rates i).2 (Ne.symm h)
      refine ⟨((rates i : ℝ) + service) / (2 * rates i), ?_, ?_⟩
      · exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [hload])
      · have hr₀ : 0 < ((rates i : ℝ) + service) / (2 * rates i) := by positivity
        apply (lt_div_iff₀ hr₀).mpr
        rw [show (rates i : ℝ) * (((rates i : ℝ) + service) / (2 * rates i)) =
          ((rates i : ℝ) + service) / 2 from by field_simp [ha.ne']]
        linarith only [hload]
  obtain ⟨c, C, hc₀, hc₁, _, hDrift⟩ := aloha_ct_exponential_coordinate_drift rates p i r hr hrr
  let w := fun z => (alohaCTMarkLaw rates 0 p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  let F := fun q : AlohaCTState m => r ^ q i
  let B := max 1 (C / (1 - c))
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB : 0 ≤ B := zero_le_one.trans hB₁
  have hCB : C ≤ (1 - c) * B := by
    have h := (div_le_iff₀ (sub_pos.mpr hc₁)).mp (le_max_right 1 (C / (1 - c)))
    simpa only [mul_comm] using h
  have hMono : Monotone K := fun _ _ h q =>
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h (alohaCTUpdate q z)) ENNReal.toReal_nonneg
  have hD : K F ≤ fun q => c * F q + C := hDrift
  refine ⟨r, B, hr, hB, fun n => ?_⟩
  change K^[n] F 0 ≤ B
  induction n with
  | zero => simpa [F] using hB₁
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h := hMono.iterate n hD (0 : AlohaCTState m)
    rw [ct_mark_affine w alohaCTUpdate (aloha_ct_mark_weights_sum rates 0 p)] at h
    refine h.trans ?_
    linarith only [mul_le_mul_of_nonneg_left ih hc₀, hCB]

/-- Uniform tail bound for the empty-start physical tick iterates. -/
theorem aloha_ct_persistent_tick_coordinate_tail {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (i : Fin m) (hload : (rates i : ℝ) < alohaThroughput (fun j => (p j : ℝ)) i) :
    ∃ r B : ℝ, 1 < r ∧ 0 ≤ B ∧ ∀ (k n : ℕ),
      (harrisMarkStep (fun z => (alohaCTMarkLaw rates 0 p z).toReal) alohaCTUpdate)^[n]
        ({q : AlohaCTState m | k < q i}.indicator (fun _ => (1 : ℝ))) 0 ≤ B / r ^ k := by
  obtain ⟨r, B, hr, hB, hMom⟩ := aloha_ct_persistent_tick_exponential rates p i hload
  let w := fun z => (alohaCTMarkLaw rates 0 p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  let F := fun q : AlohaCTState m => r ^ q i
  have hw : ∑ z, w z = 1 := aloha_ct_mark_weights_sum rates 0 p
  have hMono : Monotone K := fun _ _ h q =>
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h (alohaCTUpdate q z)) ENNReal.toReal_nonneg
  refine ⟨r, B, hr, hB, fun k n => ?_⟩
  let S : Set (AlohaCTState m) := {q | k < q i}
  let G := S.indicator (fun _ => (1 : ℝ))
  have hrPower : 0 < r ^ k := pow_pos (zero_lt_one.trans hr) _
  have hPoint : G ≤ fun x => (1 / r ^ k) * F x + 0 := by
    intro q
    by_cases hq : q ∈ S
    · have hpow := pow_le_pow_right₀ hr.le (show k < q i from hq).le
      simp only [G, Set.indicator_of_mem hq, add_zero, one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hrPower).mpr (by simpa [F] using hpow)
    · simp only [G, Set.indicator_of_notMem hq, add_zero]
      exact mul_nonneg (div_nonneg zero_le_one hrPower.le) (pow_nonneg (zero_lt_one.trans hr).le _)
  change K^[n] G 0 ≤ B / r ^ k
  have h := hMono.iterate n hPoint (0 : AlohaCTState m)
  rw [ct_mark_affine w alohaCTUpdate hw] at h
  change K^[n] G 0 ≤ (1 / r ^ k) * K^[n] F 0 + 0 at h
  rw [add_zero, one_div, inv_mul_eq_div] at h
  exact h.trans (div_le_div_of_nonneg_right (hMom n) hrPower.le)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_persistent_tick_exponential, ``aloha_ct_persistent_tick_coordinate_tail] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
