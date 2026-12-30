import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalInvariant
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaMarkCouplingLimit
import Lean.Util.CollectAxioms

/-! Bounded tests and stochastic order of the actual physical tick iterates. -/

open MeasureTheory Filter Finset Set unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The distributions at successive physical ticks from empty. -/
def alohaCTPhysicalTickIterate {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I) : ℕ → PMF (AlohaCTState m)
  | 0 => PMF.pure 0
  | n + 1 => (alohaCTPhysicalTickIterate rates p n).bind (alohaCTPhysicalTickLaw rates 0 p)

theorem aloha_ct_physical_tick_iterate_test {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (n : ℕ) (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ q, |f q| ≤ B) :
    (∫ q, f q ∂(alohaCTPhysicalTickIterate rates p n).toMeasure) =
      (harrisMarkStep (fun z => (alohaCTMarkLaw rates 0 p z).toReal) alohaCTUpdate)^[n] f 0 := by
  let D := alohaCTMarkLaw rates 0 p
  let U := alohaCTUpdate (m := m)
  let w := fun z => (D z).toReal
  let H := harrisMarkStep w U
  let K := alohaCTPhysicalTickLaw rates 0 p
  have hK (g : AlohaCTState m → ℝ) (q : AlohaCTState m) :
      (∫ x, g x ∂(K q).toMeasure) = H g q := aloha_ct_physical_tick_test rates 0 p q g
  have hH (g : AlohaCTState m → ℝ) {B : ℝ} (hg : ∀ q, |g q| ≤ B) : ∀ q, |H g q| ≤ B := by
    intro q
    simpa only [Function.iterate_one] using aloha_ct_mark_iterate_abs_bound w U
      (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates 0 p) g hg 1 q
  induction n generalizing f with
  | zero => rw [alohaCTPhysicalTickIterate, PMF.toMeasure_pure, integral_dirac]; rfl
  | succ n ih =>
    let P := alohaCTPhysicalTickIterate rates p n
    have hInt : Integrable f (P.bind K).toMeasure := Integrable.of_bound AEStronglyMeasurable.of_discrete B
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hf q)
    have hOther : Integrable (H f) P.toMeasure := Integrable.of_bound AEStronglyMeasurable.of_discrete B
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hH f hf q)
    change (∫ q, f q ∂(P.bind K).toMeasure) = H^[n + 1] f 0
    rw [aloha_ct_integral_pmf_bind P K f hInt]
    simp_rw [hK]
    have hIntEq := PMF.integral_eq_tsum P (H f) hOther
    simp only [smul_eq_mul] at hIntEq
    rw [← hIntEq, Function.iterate_succ_apply]
    exact ih (H f) (hH f hf)

theorem aloha_ct_physical_tick_order {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (S : Set (AlohaCTState m)) (hS : IsLowerSet S) :
    Antitone (fun n => (alohaCTPhysicalTickIterate rates p n).toMeasure.real S) := by
  let G := S.indicator (fun _ => (1 : ℝ))
  let w := fun z => (alohaCTMarkLaw rates 0 p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  have hG (q : AlohaCTState m) : |G q| ≤ 1 := by
    by_cases hq : q ∈ S <;> simp [G, Set.indicator, hq]
  have hAnti : Antitone G := by
    intro q r hqr
    by_cases hr : r ∈ S
    · have hq := hS hqr hr
      simp [G, Set.indicator, hr, hq]
    · by_cases hq : q ∈ S <;> simp [G, Set.indicator, hr, hq]
  have hPres (g : AlohaCTState m → ℝ) (hg : Antitone g) : Antitone (K g) := by
    intro q r hqr
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (hg (aloha_ct_update_mono z hqr)) ENNReal.toReal_nonneg
  apply antitone_nat_of_succ_le
  intro n
  have hEq (n : ℕ) : (alohaCTPhysicalTickIterate rates p n).toMeasure.real S = K^[n] G 0 := by
    rw [← integral_indicator_one (show MeasurableSet S from .of_discrete)]
    exact aloha_ct_physical_tick_iterate_test rates p n G hG
  rw [hEq, hEq]
  change K^[n + 1] G 0 ≤ K^[n] G 0
  have hn : Antitone (K^[n] G) := by
    induction n with
    | zero => exact hAnti
    | succ n ih => rw [Function.iterate_succ_apply']; exact hPres _ ih
  rw [Function.iterate_succ_apply']
  change (∑ z, w z * K^[n] G (alohaCTUpdate 0 z)) ≤ _
  calc
    _ ≤ ∑ z, w z * K^[n] G 0 := Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hn (fun i => Nat.zero_le (alohaCTUpdate 0 z i))) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, aloha_ct_mark_weights_sum rates 0 p, one_mul]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_physical_tick_iterate_test, ``aloha_ct_physical_tick_order] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
