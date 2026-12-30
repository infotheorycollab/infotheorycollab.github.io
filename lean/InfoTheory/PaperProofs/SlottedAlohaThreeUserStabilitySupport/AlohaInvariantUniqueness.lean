import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge
import Lean.Util.CollectAxioms

/-! Uniqueness of the actual invariant law from the common accessible empty state. -/

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def pushWeights {S : Type*} (K : S → PMF S) (f : S → ℝ≥0∞) (y : S) : ℝ≥0∞ :=
  ∑' x, f x * K x y

private theorem pushWeights_add {S : Type*} (K : S → PMF S) (f g : S → ℝ≥0∞) (y : S) :
    pushWeights K (fun x => f x + g x) y = pushWeights K f y + pushWeights K g y := by
  simp only [pushWeights, add_mul, tsum_add]

private theorem tsum_pushWeights {S : Type*} (K : S → PMF S) (f : S → ℝ≥0∞) :
    ∑' y, pushWeights K f y = ∑' x, f x := by
  unfold pushWeights
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

private theorem weights_eq_of_le_of_same_mass {S : Type*} {f g : S → ℝ≥0∞}
    (hfg : f ≤ g) (hfin : ∑' x, g x ≠ ∞) (hmass : ∑' x, f x = ∑' x, g x) : f = g := by
  funext x
  by_contra hne
  have hf : ∑' x, f x ≠ ∞ := hmass ▸ hfin
  have hlt := ENNReal.tsum_lt_tsum hf hfg (lt_of_le_of_ne (hfg x) hne)
  exact (lt_irrefl _) (hmass ▸ hlt)

/-- When every invariant PMF charges one fixed state, there is at most one
invariant PMF. The overlap of two invariant laws remains invariant by mass
conservation. If they differ, their normalized residuals are invariant
laws with disjoint support, contradicting the common state. -/
theorem aloha_invariant_unique_of_common_state {S : Type*} (K : S → PMF S) (s : S)
    (hs : ∀ π : PMF S, π.bind K = π → s ∈ π.support)
    (p q : PMF S) (hp : p.bind K = p) (hq : q.bind K = q) : p = q := by
  let m (x : S) := min (p x) (q x)
  have hmp : ∀ x, m x ≤ p x := fun _ => min_le_left _ _
  have hmq : ∀ x, m x ≤ q x := fun _ => min_le_right _ _
  have hPm : pushWeights K m ≤ m := by
    intro y
    apply le_min
    · have h := tsum_le_tsum fun x => mul_le_mul_of_nonneg_right (hmp x) (zero_le : 0 ≤ K x y)
      exact h.trans_eq ((PMF.bind_apply p K y).symm.trans (congrArg (fun r : PMF S => r y) hp))
    · have h := tsum_le_tsum fun x => mul_le_mul_of_nonneg_right (hmq x) (zero_le : 0 ≤ K x y)
      exact h.trans_eq ((PMF.bind_apply q K y).symm.trans (congrArg (fun r : PMF S => r y) hq))
  have hmfin : ∑' x, m x ≠ ∞ :=
    ne_top_of_le_ne_top p.tsum_coe_ne_top (tsum_le_tsum hmp)
  have hminv := weights_eq_of_le_of_same_mass hPm hmfin (tsum_pushWeights K m)
  have hres (r : PMF S) (hr : r.bind K = r) (hmr : ∀ x, m x ≤ r x)
      (hne : m ≠ (r : S → ℝ≥0∞)) : m s < r s := by
    let d (x : S) := r x - m x
    have hsum0 : ∑' x, d x ≠ 0 := by
      intro hz
      have hd0 := (tsum_eq_zero_iff.mp hz)
      apply hne
      funext x
      calc
        m x = m x + d x := by rw [hd0 x, add_zero]
        _ = r x := add_tsub_cancel_of_le (hmr x)
    have hsumfin : ∑' x, d x ≠ ∞ :=
      ne_top_of_le_ne_top r.tsum_coe_ne_top (tsum_le_tsum fun x => tsub_le_self)
    let rd := PMF.normalize d hsum0 hsumfin
    have hdinv (y : S) : pushWeights K d y = d y := by
      apply (ENNReal.add_right_inj (ne_top_of_le_ne_top (r.apply_ne_top y) (hmr y))).mp
      calc
        m y + pushWeights K d y = pushWeights K (fun x => m x+d x) y := by
          rw [pushWeights_add, hminv]
        _ = pushWeights K r y := by simp only [d, add_tsub_cancel_of_le (hmr _)]
        _ = r y := (PMF.bind_apply r K y).symm.trans (congrArg (fun r' : PMF S => r' y) hr)
        _ = m y + d y := (add_tsub_cancel_of_le (hmr y)).symm
    have hrd : rd.bind K = rd := by
      ext y
      simp only [rd, PMF.bind_apply, PMF.normalize_apply]
      rw [← hdinv y, pushWeights, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun x => mul_right_comm _ _ _
    have hs' := hs rd hrd
    change s ∈ (PMF.normalize d hsum0 hsumfin).support at hs'
    rw [PMF.support_normalize] at hs'
    exact lt_of_not_ge fun h => hs' (tsub_eq_zero_of_le h)
  by_contra hne
  have hneP : m ≠ (p : S → ℝ≥0∞) := by
    intro h
    have hpq : (p : S → ℝ≥0∞) ≤ q := fun x => by simpa only [h] using hmq x
    exact hne (PMF.ext fun x => congrFun
      (weights_eq_of_le_of_same_mass hpq q.tsum_coe_ne_top (p.tsum_coe.trans q.tsum_coe.symm)) x)
  have hneQ : m ≠ (q : S → ℝ≥0∞) := by
    intro h
    have hqp : (q : S → ℝ≥0∞) ≤ p := fun x => by simpa only [h] using hmp x
    apply hne
    symm
    exact PMF.ext fun x => congrFun
      (weights_eq_of_le_of_same_mass hqp p.tsum_coe_ne_top (q.tsum_coe.trans p.tsum_coe.symm)) x
  exact (lt_irrefl (m s)) (lt_min (hres p hp hmp hneP) (hres q hq hmq hneQ))

/-- With positive zero-arrival probabilities, the actual two-queue
ALOHA slot law has at most one invariant probability distribution. -/
theorem aloha_actual_invariant_unique (P : Params3) (A2 A3 : PMF ℕ)
    (ha2 : 0 ∈ A2.support) (ha3 : 0 ∈ A3.support)
    (p q : PMF (ℕ × ℕ)) (hp : p.bind (alohaAccessBitSlotLaw P A2 A3) = p)
    (hq : q.bind (alohaAccessBitSlotLaw P A2 A3) = q) : p = q :=
  aloha_invariant_unique_of_common_state (alohaAccessBitSlotLaw P A2 A3) (0,0)
    (fun r hr => aloha_invariant_empty_mem_support P r A2 A3 hr ha2 ha3) p q hp hq

private theorem zero_arrival_support_of_cubic_moment (A : PMF ℕ)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)^3) A.toMeasure)
    (hmean : (∫ n : ℕ, (n : ℝ) ∂A.toMeasure) < 1) : 0 ∈ A.support := by
  have h1 : Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure := by
    apply h3.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) n
  by_contra h
  have hz : A 0 = 0 := by simpa only [PMF.mem_support_iff, not_not] using h
  have hge : ∀ᵐ n : ℕ ∂A.toMeasure, (1 : ℝ) ≤ (n : ℝ) := by
    have hnot : ∀ᵐ n ∂A.toMeasure, n ≠ 0 := by
      rw [ae_iff, show {n : ℕ | ¬n ≠ 0} = {(0 : ℕ)} by ext; simp,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz]
    exact hnot.mono fun n hn => by exact_mod_cast (show 1 ≤ n by omega)
  exact hmean.not_ge (by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) h1 hge)

/-- The finite-third-moment strict branches imply the zero-arrival
probabilities needed for uniqueness of the actual invariant law. -/
theorem aloha_branch_invariant_unique (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1 ∨ P.Branch2)
    (p q : PMF (ℕ × ℕ)) (hp : p.bind (alohaAccessBitSlotLaw P A2 A3) = p)
    (hq : q.bind (alohaAccessBitSlotLaw P A2 A3) = q) : p = q := by
  have hlt : P.lam2 + P.lam3 < 1 := by
    rcases hB with hB | hB
    · exact P.lam2_add_lam3_lt_one hB
    · have h := P.swap23.lam2_add_lam3_lt_one (P.branch1_swap23.2 hB)
      change P.lam3 + P.lam2 < 1 at h
      linarith only [h]
  exact aloha_actual_invariant_unique P A2 A3
    (zero_arrival_support_of_cubic_moment A2 hA2 (by rw [hmean2]; linarith only [hlt,P.hlam3_pos]))
    (zero_arrival_support_of_cubic_moment A3 hA3 (by rw [hmean3]; linarith only [hlt,P.hlam2_pos]))
    p q hp hq

open Lean Elab Command in
run_cmd do
  for n in [``aloha_invariant_unique_of_common_state,``aloha_actual_invariant_unique,
      ``aloha_branch_invariant_unique] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
