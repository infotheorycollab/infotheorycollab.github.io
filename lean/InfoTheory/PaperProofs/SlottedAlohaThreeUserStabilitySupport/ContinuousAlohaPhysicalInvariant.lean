import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaContentionResolvent
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaEmbedding
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalGenerator
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTickExpectation
import Lean.Util.CollectAxioms

/-! Physical generator balance gives invariant contention-epoch expectations. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

local instance {m : ℕ} : MeasurableSpace (AlohaCTMark m) := ⊤

local instance {m : ℕ} : MeasurableSingletonClass (AlohaCTMark m) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- One actual physical arrival or contention tick. -/
def alohaCTPhysicalTickLaw {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (q : AlohaCTState m) : PMF (AlohaCTState m) :=
  (alohaCTMarkLaw rates p₁ p).map (alohaCTUpdate q)

/-- Bounded tests of a physical tick are the finite operational mark sum. -/
theorem aloha_ct_physical_tick_test {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (q : AlohaCTState m) (f : AlohaCTState m → ℝ) :
    (∫ x, f x ∂(alohaCTPhysicalTickLaw rates p₁ p q).toMeasure) =
      harrisMarkStep (fun z => (alohaCTMarkLaw rates p₁ p z).toReal) alohaCTUpdate f q := by
  let D := alohaCTMarkLaw rates p₁ p
  let U := alohaCTUpdate q
  have hU : Measurable U := Measurable.of_discrete
  have hMap : D.toMeasure.map U = (alohaCTPhysicalTickLaw rates p₁ p q).toMeasure := PMF.toMeasure_map U D hU
  rw [← hMap, integral_map_of_stronglyMeasurable hU Measurable.of_discrete.stronglyMeasurable,
    PMF.integral_eq_sum]
  rfl

/-- Full point masses of a physical uniformized tick. -/
theorem aloha_ct_physical_tick_mass {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (q r : AlohaCTState m) :
    (alohaCTPhysicalTickLaw rates p₁ p q r).toReal =
      alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) q r /
        (alohaCTClockRate rates : ℝ) +
        if q = r then
          1 - (∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i q)) / (alohaCTClockRate rates : ℝ)
        else 0 := by
  classical
  let K := alohaCTPhysicalTickLaw rates p₁ p q
  let D := alohaCTMarkLaw rates p₁ p
  let R := (alohaCTClockRate rates : ℝ)
  let A := ∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i q)
  let J := alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) q r
  let F := ({r} : Set (AlohaCTState m)).indicator (fun _ => (1 : ℝ))
  have hR : 0 < R := by unfold R alohaCTClockRate; positivity
  have hMass : (K r).toReal = harrisMarkStep (fun z => (D z).toReal) alohaCTUpdate F q := by
    calc
      _ = K.toMeasure.real {r} := by rw [measureReal_def, PMF.toMeasure_apply_singleton]; simp
      _ = ∫ x, F x ∂K.toMeasure := (integral_indicator_one (measurableSet_singleton r)).symm
      _ = _ := aloha_ct_physical_tick_test rates p₁ p q F
  have hGen := aloha_ct_physical_tick_generator rates p₁ p F q
  change R * (harrisMarkStep (fun z => (D z).toReal) alohaCTUpdate F q - F q) = _ at hGen
  rw [← hMass] at hGen
  have hS : (∑ i, ((rates i : ℝ) * (F (alohaCTBirthPoint i q) - F q) +
      alohaCTOrdinaryDeath p₁ p i q * (F (alohaCTDeathPoint i q) - F q))) = J - A * F q := by
    unfold A J alohaCTJumpRate
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    by_cases hb : alohaCTBirthPoint i q = r <;>
      by_cases hd : alohaCTDeathPoint i q = r <;>
      simp only [Set.indicator, Set.mem_singleton_iff, hb, hd, ite_true, ite_false] <;> ring
  rw [hS] at hGen
  change (K r).toReal = J / R + if q = r then 1 - A / R else 0
  by_cases hqr : q = r
  · have hF : F q = 1 := by simp [F, hqr]
    rw [hF] at hGen
    rw [ite_eq_left hqr]
    apply mul_left_cancel₀ hR.ne'
    field_simp [hR.ne']
    linarith only [hGen]
  · have hF : F q = 0 := by simp [F, hqr]
    rw [hF, sub_zero, mul_zero, sub_zero] at hGen
    rw [ite_eq_right hqr, add_zero, eq_div_iff hR.ne', mul_comm]
    exact hGen

private theorem ct_physical_tick_bind_mass {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m)) (y : AlohaCTState m) :
    let P := (π : Measure (AlohaCTState m)).toPMF
    let R := (alohaCTClockRate rates : ℝ)
    let A := ∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i y)
    ((P.bind (alohaCTPhysicalTickLaw rates p₁ p)) y).toReal =
      (∑' x, (P x).toReal * alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) x y) / R +
        (P y).toReal * (1 - A / R) := by
  classical
  intro P R Ay
  let K := alohaCTPhysicalTickLaw rates p₁ p
  let J := alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)
  let A := fun y => ∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i y)
  let w := fun q => (P q).toReal
  let e := fun x => if y = x then w y * (1 - A y / R) else 0
  have hE₀ (x : AlohaCTState m) (hx : x ≠ y) : e x = 0 := by simp [e, hx.symm]
  have hsE : Summable e := summable_of_ne_finset_zero (s := {y}) (fun x hx => hE₀ x (by simpa using hx))
  have hsumE : (∑' x, e x) = w y * (1 - A y / R) := (tsum_eq_single y hE₀).trans (by simp [e])
  have hsW : Summable (fun x => w x * (K x y).toReal) := by
    have hfin : (∑' x, (P x) * K x y) ≠ ∞ := by
      rw [← PMF.bind_apply]
      exact (P.bind K).apply_ne_top y
    simpa only [w, ENNReal.toReal_mul] using ENNReal.summable_toReal hfin
  have hPoint (x : AlohaCTState m) : w x * (K x y).toReal = w x * J x y / R + e x := by
    change w x * (alohaCTPhysicalTickLaw rates p₁ p x y).toReal = _
    rw [aloha_ct_physical_tick_mass]
    by_cases hxy : x = y
    · subst x
      simp only [ite_true, e]
      change w y * (J y y / R + (1 - A y / R)) = _
      ring
    · rw [ite_eq_right hxy, add_zero, hE₀ x hxy, add_zero]
      exact (mul_div_assoc _ _ _).symm
  have hsJ : Summable (fun x => w x * J x y / R) := by
    refine (hsW.sub hsE).congr fun x => ?_
    change w x * (K x y).toReal - e x = _
    rw [hPoint, add_sub_cancel_right]
  change ((P.bind K) y).toReal = (∑' x, w x * J x y) / R + w y * (1 - A y / R)
  calc
    _ = ∑' x, w x * (K x y).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (P.apply_ne_top x)
        ((K x).apply_ne_top y))]
      simp only [w, ENNReal.toReal_mul]
    _ = ∑' x, (w x * J x y / R + e x) := tsum_congr hPoint
    _ = _ := by rw [Summable.tsum_add hsJ hsE, tsum_div_const, hsumE]

/-- Physical tick invariance and stationary flux balance are equivalent. -/
theorem aloha_ct_physical_tick_invariant_iff {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m)) :
    let P := (π : Measure (AlohaCTState m)).toPMF
    P.bind (alohaCTPhysicalTickLaw rates p₁ p) = P ↔
      AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) := by
  intro P
  let K := alohaCTPhysicalTickLaw rates p₁ p
  let J := alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)
  let R := (alohaCTClockRate rates : ℝ)
  let A := fun y => ∑ i, ((rates i : ℝ) + alohaCTOrdinaryDeath p₁ p i y)
  let w := fun q => (P q).toReal
  have hR : 0 < R := by unfold R alohaCTClockRate; positivity
  have hMass (y : AlohaCTState m) : ((P.bind K) y).toReal =
      (∑' x, w x * J x y) / R + w y * (1 - A y / R) := ct_physical_tick_bind_mass rates p₁ p π y
  constructor
  · intro hP y
    have h := hMass y
    change P.bind K = P at hP
    rw [hP] at h
    change w y = _ at h
    change (∑' x, w x * J x y) = w y * A y
    field_simp [hR.ne'] at h
    linarith only [h]
  · intro hflux
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((P.bind K).apply_ne_top y) (P.apply_ne_top y)).mp
    change ((P.bind K) y).toReal = w y
    have hFluxSum : (∑' x, w x * J x y) = w y * A y := hflux y
    rw [hMass y, hFluxSum]
    ring

/-- Balanced physical generator flux makes the actual un-tilted tick invariant. -/
theorem aloha_ct_physical_tick_invariant {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    let P := (π : Measure (AlohaCTState m)).toPMF
    P.bind (alohaCTPhysicalTickLaw rates p₁ p) = P :=
  (aloha_ct_physical_tick_invariant_iff rates p₁ p π).mpr hflux

/-- The actual geometric epoch operator preserves every bounded test
integral under the physical stationary generator law. -/
theorem aloha_ct_physical_contention_invariant {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    let L := ∑ i, (rates i : ℝ)
    (∫ x, ∑' n, alohaCTBatchCountWeight L n *
      alohaCTContentionStep p₁ p ((alohaCTArrivalStep rates)^[n] f) x ∂(π : Measure (AlohaCTState m))) =
      ∫ x, f x ∂(π : Measure (AlohaCTState m)) := by
  intro L
  let a := L / (1 + L)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (rates i).2
  have hR : 0 < 1 + L := by positivity
  have ha₀ : 0 ≤ a := div_nonneg hL hR.le
  have ha₁ : a < 1 := (div_lt_one hR).mpr (by linarith)
  have haW (n : ℕ) : alohaCTBatchCountWeight L n = (1 - a) * a ^ n := by
    unfold alohaCTBatchCountWeight a
    field_simp [hR.ne'] <;> ring
  simp_rw [haW]
  apply aloha_ct_contention_epoch_invariant_of_ticks π a ha₀ ha₁ _ _ _ _ _ f hf
  · intro g M hG q
    unfold alohaCTArrivalStep
    change |if L = 0 then g q else ∑ i, ((rates i : ℝ) / L) * g (alohaCTBirthPoint i q)| ≤ M
    by_cases hz : L = 0
    · simpa only [ite_eq_left hz] using hG q
    · have hL₀ := lt_of_le_of_ne hL (Ne.symm hz)
      rw [ite_eq_right hz]
      calc
        _ ≤ ∑ i, |((rates i : ℝ) / L) * g (alohaCTBirthPoint i q)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ((rates i : ℝ) / L) * M := by
          apply Finset.sum_le_sum
          intro i _
          have hi : 0 ≤ (rates i : ℝ) / L := div_nonneg (rates i).2 hL
          calc
            _ = |(rates i : ℝ) / L| * |g (alohaCTBirthPoint i q)| := abs_mul _ _
            _ = ((rates i : ℝ) / L) * |g (alohaCTBirthPoint i q)| :=
              congrArg (· * |g (alohaCTBirthPoint i q)|) (abs_of_nonneg hi)
            _ ≤ _ := mul_le_mul_of_nonneg_left (hG _) hi
        _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, show (∑ i, (rates i : ℝ)) = L from rfl,
          div_self hL₀.ne', one_mul]
  · intro g M hG q
    let w := fun b => ((generalAlohaBitLaw p₁ p).toPMF b).toReal
    change |∑ b, w b * g (alohaCTUpdate q (none, b))| ≤ M
    calc
      _ ≤ ∑ b, |w b * g (alohaCTUpdate q (none, b))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, w b * M := by
        apply Finset.sum_le_sum
        intro b _
        have hb : 0 ≤ w b := ENNReal.toReal_nonneg
        rw [abs_mul, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left (hG _) hb
      _ = _ := by rw [← Finset.sum_mul, aloha_ct_contention_weights_sum p₁ p, one_mul]
  · intro g ⟨_, hG⟩
    have hStep (q : AlohaCTState m) :
        (1 - a) * alohaCTContentionStep p₁ p g q + a * alohaCTArrivalStep rates g q =
          harrisMarkStep (fun z => (alohaCTMarkLaw rates p₁ p z).toReal) alohaCTUpdate g q :=
      (aloha_ct_physical_tick_mixture rates p₁ p g q).symm
    simp_rw [hStep]
    exact aloha_ct_mark_integral_invariant π (alohaCTMarkLaw rates p₁ p) alohaCTUpdate
      (aloha_ct_physical_tick_invariant rates p₁ p π hflux) g hG

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_physical_tick_test, ``aloha_ct_physical_tick_mass, ``aloha_ct_physical_tick_invariant_iff,
      ``aloha_ct_physical_tick_invariant, ``aloha_ct_physical_contention_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
