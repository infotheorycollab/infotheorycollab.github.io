import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalCommunication
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaReachableBoundary
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInvariantUniqueness
import Lean.Util.CollectAxioms

/-! Uniqueness of the physical dominant law on the reachable class. -/

open MeasureTheory Filter Set unitInterval
open scoped Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Queue states reachable from empty along positive physical generator edges. -/
def alohaCTReachableFromEmpty {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (q : AlohaCTState m) : Prop := Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) 0 q

/-- A physical stationary law on the class reached from empty. -/
def alohaCTStationaryOnReachableClass {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) : Prop :=
  AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) ∧
    ∀ q, 0 < (π : Measure (AlohaCTState m)).real {q} → alohaCTReachableFromEmpty rates p₁ p q

private theorem ct_tick_support_of_physical_edge {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) {q r : AlohaCTState m} (hqr : q ≠ r) (hE : alohaCTPhysicalEdge rates p₁ p q r) :
    r ∈ (alohaCTPhysicalTickLaw rates p₁ p q).support := by
  have hPos : 0 < (alohaCTPhysicalTickLaw rates p₁ p q r).toReal := by
    rw [aloha_ct_physical_tick_mass, ite_eq_right hqr, add_zero]
    exact div_pos hE (by unfold alohaCTClockRate; positivity)
  exact (ENNReal.toReal_pos_iff.mp hPos).1.ne'

/-- Every invariant probability law supported on the reachable
irreducible class is the same physical queue law. -/
theorem aloha_ct_stationary_unique_on_reachable_class {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I)
    (hComm : ∀ q, alohaCTReachableFromEmpty rates p₁ p q →
      Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) q 0)
    (π ν : ProbabilityMeasure (AlohaCTState m))
    (hπ : alohaCTStationaryOnReachableClass rates p₁ p π)
    (hν : alohaCTStationaryOnReachableClass rates p₁ p ν) : π = ν := by
  classical
  let E := alohaCTPhysicalEdge rates p₁ p
  let Reach := alohaCTReachableFromEmpty rates p₁ p
  let K := alohaCTPhysicalTickLaw rates p₁ p
  let J := fun q : AlohaCTState m => if Reach q then K q else PMF.pure 0
  have hInv (ρ : ProbabilityMeasure (AlohaCTState m))
      (hρ : alohaCTStationaryOnReachableClass rates p₁ p ρ) :
      let P := (ρ : Measure (AlohaCTState m)).toPMF
      P.bind J = P := by
    intro P
    have hPK : P.bind K = P := aloha_ct_physical_tick_invariant rates p₁ p ρ hρ.1
    have hEq : P.bind J = P.bind K := by
      ext y
      rw [PMF.bind_apply, PMF.bind_apply]
      apply tsum_congr
      intro q
      by_cases hq : Reach q
      · simp [J, hq]
      · have hz : P q = 0 := by
          by_contra hn
          have hAtom : 0 < (ρ : Measure (AlohaCTState m)).real {q} := ENNReal.toReal_pos hn (P.apply_ne_top q)
          exact hq (hρ.2 q hAtom)
        simp [hz]
    exact hEq.trans hPK
  have hCommon (R : PMF (AlohaCTState m)) (hR : R.bind J = R) : (0 : AlohaCTState m) ∈ R.support := by
    obtain ⟨q, hq⟩ := R.support_nonempty
    by_cases hqR : Reach q
    · have hProp {r : AlohaCTState m} (hPath : Relation.ReflTransGen E q r) : r ∈ R.support := by
        induction hPath with
        | refl => exact hq
        | @tail y z hPath hEdge ih =>
          by_cases he : y = z
          · simpa only [he] using ih
          · have hy : Reach y := hqR.trans hPath
            have hz : z ∈ (J y).support := by
              simpa only [J, ite_eq_left hy] using ct_tick_support_of_physical_edge rates p₁ p he hEdge
            rw [← hR, PMF.mem_support_bind_iff]
            exact ⟨y, ih, hz⟩
      exact hProp (hComm q hqR)
    · have hZero : (0 : AlohaCTState m) ∈ (J q).support := by simp [J, hqR]
      rw [← hR, PMF.mem_support_bind_iff]
      exact ⟨q, hq, hZero⟩
  have hSame := aloha_invariant_unique_of_common_state J 0 hCommon _ _ (hInv π hπ) (hInv ν hν)
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [Measure.toPMF_toMeasure] using congrArg PMF.toMeasure hSame

/-- The canonical weak limit is associated and is the unique stationary
law on the reachable irreducible class of the physical dominant system. -/
theorem aloha_ct_dominant_stationary_association_unique {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hWeak : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π))
    (hπ : alohaCTStationaryOnReachableClass rates p₁ p π)
    (hComm : ∀ q, alohaCTReachableFromEmpty rates p₁ p q →
      Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) q 0) :
    alohaCTAssociated π ∧ ∀ ν, alohaCTStationaryOnReachableClass rates p₁ p ν → ν = π :=
  ⟨aloha_ct_stationary_association rates p₁ p hWeak,
    fun ν hν => aloha_ct_stationary_unique_on_reachable_class rates p₁ p hComm ν π hν hπ⟩

/-- For the ordinary physical system, weak convergence from empty
supplies the stationary support and communication premises. -/
theorem aloha_ct_ordinary_association_unique_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hWeak : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π)) :
    alohaCTAssociated π ∧ ∀ ν, alohaCTStationaryOnReachableClass rates 0 p ν → ν = π := by
  have hFlux := aloha_ct_physical_flux_of_weak_limit rates p π hWeak
  have hClass := aloha_ct_physical_reachable_class_of_weak_limit rates p π hWeak
  exact aloha_ct_dominant_stationary_association_unique rates 0 p π hWeak
    ⟨hFlux, fun q => (hClass.1 q).mp⟩ hClass.2

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_stationary_unique_on_reachable_class, ``aloha_ct_dominant_stationary_association_unique,
      ``aloha_ct_ordinary_association_unique_of_weak_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
