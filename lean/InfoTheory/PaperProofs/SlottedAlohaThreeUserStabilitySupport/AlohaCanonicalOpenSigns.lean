import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaCanonicalStationaryContinuity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge
import Lean.Util.CollectAxioms

/-! The strict stationary covariance and service signs persist on an open
set of the five physical ALOHA parameters. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem family_first_integrable (A : AlohaArrivalFamily) (lam : unitInterval) :
    Integrable (fun n : ℕ => (n : ℝ)) (A.law lam).toMeasure := by
  simpa only [pow_one] using (aloha_arrival_moments_of_envelope (A.law lam) (A.envelope lam) 1).1

/-- The occupancy quadrants of the canonical invariant law and their
actual slot rate-balance identities. -/
def alohaCanonicalStationaryQuadrants (P : Params3) (F2 F3 : AlohaArrivalFamily)
    (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3) : StationaryQuadrants P :=
  alohaStationaryQuadrantsOfInvariant P (alohaCanonicalStationaryLaw P F2 F3 hs2 hs3)
    (F2.law (alohaArrivalRate2 P hs2)) (F3.law (alohaArrivalRate3 P hs3))
    (aloha_canonical_stationary_invariant P F2 F3 hs2 hs3)
    (family_first_integrable F2 _) (family_first_integrable F3 _) (F2.mean _) (F3.mean _)
    (Or.inl (aloha_persistent_rectangle_branch_one P hs2 hs3))

private theorem weak_queue_event_tendsto {ι : Type*} {F : Filter ι}
    {π : ι → PMF (ℕ × ℕ)} {π₀ : PMF (ℕ × ℕ)}
    (h : Tendsto (fun i => alohaQueueProbability (π i)) F (𝓝 (alohaQueueProbability π₀)))
    (E : Set (ℕ × ℕ)) :
    Tendsto (fun i => (π i).toMeasure.real E) F (𝓝 (π₀.toMeasure.real E)) := by
  have hμ := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := E) (by simp)
  exact (ENNReal.continuousAt_toReal (measure_ne_top π₀.toMeasure E)).tendsto.comp hμ

theorem aloha_canonical_covariance_tendsto_of_weak {ι : Type*} {F : Filter ι}
    (F2 F3 : AlohaArrivalFamily) (P : ι → Params3) (P₀ : Params3)
    (hs2 : ∀ i, (P i).lam2 < (P i).s2) (hs3 : ∀ i, (P i).lam3 < (P i).s3)
    (hs2₀ : P₀.lam2 < P₀.s2) (hs3₀ : P₀.lam3 < P₀.s3)
    (hweak : Tendsto (fun i => alohaQueueProbability (alohaCanonicalStationaryLaw (P i) F2 F3
      (hs2 i) (hs3 i))) F (𝓝 (alohaQueueProbability (alohaCanonicalStationaryLaw P₀ F2 F3 hs2₀ hs3₀)))) :
    Tendsto (fun i => (alohaCanonicalStationaryQuadrants (P i) F2 F3 (hs2 i) (hs3 i)).covI2I3)
      F (𝓝 (alohaCanonicalStationaryQuadrants P₀ F2 F3 hs2₀ hs3₀).covI2I3) := by
  have h10 := weak_queue_event_tendsto hweak alohaQuadrant10
  have h01 := weak_queue_event_tendsto hweak alohaQuadrant01
  have h11 := weak_queue_event_tendsto hweak alohaQuadrant11
  exact h11.sub ((h10.add h11).mul (h01.add h11))

/-- Positive limiting covariance and a positive limiting attempt probability
give both strict comparisons throughout an eventual neighborhood. -/
theorem aloha_canonical_strict_comparison_eventually {ι : Type*} {F : Filter ι}
    (F2 F3 : AlohaArrivalFamily) (P : ι → Params3) (P₀ : Params3)
    (hs2 : ∀ i, (P i).lam2 < (P i).s2) (hs3 : ∀ i, (P i).lam3 < (P i).s3)
    (hs2₀ : P₀.lam2 < P₀.s2) (hs3₀ : P₀.lam3 < P₀.s3)
    (hp1 : Tendsto (fun i => (P i).p1) F (𝓝 P₀.p1)) (hp1₀ : 0 < P₀.p1)
    (hweak : Tendsto (fun i => alohaQueueProbability (alohaCanonicalStationaryLaw (P i) F2 F3
      (hs2 i) (hs3 i))) F (𝓝 (alohaQueueProbability (alohaCanonicalStationaryLaw P₀ F2 F3 hs2₀ hs3₀))))
    (hpos : 0 < (alohaCanonicalStationaryQuadrants P₀ F2 F3 hs2₀ hs3₀).covI2I3) :
    ∀ᶠ i in F,
      let Q := alohaCanonicalStationaryQuadrants (P i) F2 F3 (hs2 i) (hs3 i)
      0 < Q.covI2I3 ∧ Q.mu1 < (P i).mu1Ind := by
  have hcov := aloha_canonical_covariance_tendsto_of_weak F2 F3 P P₀ hs2 hs3 hs2₀ hs3₀ hweak
  filter_upwards [hp1.eventually_mem (Ioi_mem_nhds hp1₀), hcov.eventually_mem (Ioi_mem_nhds hpos)]
    with i hp hc
  let Q := alohaCanonicalStationaryQuadrants (P i) F2 F3 (hs2 i) (hs3 i)
  exact ⟨hc,(prop1_part3_cov_iff_mu1 hp
    (Or.inl (aloha_persistent_rectangle_branch_one (P i) (hs2 i) (hs3 i))) Q).1.mpr hc⟩

/-- The coordinates are the three attempt probabilities and two arrival
means, in that order. The last two inequalities are the strict
persistent-service rectangle. -/
def alohaPositiveStableRectangle : Set (Fin 5 → ℝ) :=
  {θ | (0 < θ 0 ∧ θ 0 < 1) ∧ (0 < θ 1 ∧ θ 1 < 1) ∧ (0 < θ 2 ∧ θ 2 < 1) ∧
    0 < θ 3 ∧ 0 < θ 4 ∧ θ 3 < (1-θ 0)*θ 1*(1-θ 2) ∧
      θ 4 < (1-θ 0)*θ 2*(1-θ 1)}

theorem aloha_positive_stable_rectangle_isOpen : IsOpen alohaPositiveStableRectangle := by
  have hplus (j : Fin 5) : IsOpen {θ : Fin 5 → ℝ | 0 < θ j} :=
    isOpen_lt continuous_const (continuous_apply j)
  have hbelow (j : Fin 5) : IsOpen {θ : Fin 5 → ℝ | θ j < 1} :=
    isOpen_lt (continuous_apply j) continuous_const
  have hq : Continuous (fun θ : Fin 5 → ℝ => 1-θ 0) := continuous_const.sub (continuous_apply 0)
  have hb2 : Continuous (fun θ : Fin 5 → ℝ => (1-θ 0)*θ 1*(1-θ 2)) :=
    (hq.mul (continuous_apply 1)).mul (continuous_const.sub (continuous_apply 2))
  have hb3 : Continuous (fun θ : Fin 5 → ℝ => (1-θ 0)*θ 2*(1-θ 1)) :=
    (hq.mul (continuous_apply 2)).mul (continuous_const.sub (continuous_apply 1))
  simpa only [alohaPositiveStableRectangle, ofPred_and] using
    ((hplus 0).inter (hbelow 0)).inter
      (((hplus 1).inter (hbelow 1)).inter (((hplus 2).inter (hbelow 2)).inter
        ((hplus 3).inter ((hplus 4).inter
          ((isOpen_lt (continuous_apply 3) hb2).inter (isOpen_lt (continuous_apply 4) hb3))))))

def alohaRectangleParams (θ : alohaPositiveStableRectangle) : Params3 where
  p1 := θ.1 0
  p2 := θ.1 1
  p3 := θ.1 2
  lam2 := θ.1 3
  lam3 := θ.1 4
  hp1_nonneg := θ.2.1.1.le
  hp1_lt := θ.2.1.2
  hp2_pos := θ.2.2.1.1
  hp2_lt := θ.2.2.1.2
  hp3_pos := θ.2.2.2.1.1
  hp3_lt := θ.2.2.2.1.2
  hlam2_pos := θ.2.2.2.2.1
  hlam3_pos := θ.2.2.2.2.2.1

private theorem rectangle_load2 (θ : alohaPositiveStableRectangle) :
    (alohaRectangleParams θ).lam2 < (alohaRectangleParams θ).s2 := θ.2.2.2.2.2.2.1

private theorem rectangle_load3 (θ : alohaPositiveStableRectangle) :
    (alohaRectangleParams θ).lam3 < (alohaRectangleParams θ).s3 := θ.2.2.2.2.2.2.2

def alohaRectangleQuadrants (F2 F3 : AlohaArrivalFamily) (θ : alohaPositiveStableRectangle) :
    StationaryQuadrants (alohaRectangleParams θ) :=
  alohaCanonicalStationaryQuadrants (alohaRectangleParams θ) F2 F3 (rectangle_load2 θ) (rectangle_load3 θ)

private theorem rectangle_covariance_tendsto (F2 F3 : AlohaArrivalFamily) (θ : alohaPositiveStableRectangle) :
    Tendsto (fun x => (alohaRectangleQuadrants F2 F3 x).covI2I3)
      (𝓝 θ) (𝓝 (alohaRectangleQuadrants F2 F3 θ).covI2I3) := by
  have ht (j : Fin 5) : Tendsto (fun x : alohaPositiveStableRectangle => x.1 j)
      (𝓝 θ) (𝓝 (θ.1 j)) := ((continuous_apply j).comp continuous_subtype_val).tendsto θ
  have h := (aloha_canonical_stationary_law_tendsto F2 F3 alohaRectangleParams
    (alohaRectangleParams θ) rectangle_load2 rectangle_load3 (rectangle_load2 θ) (rectangle_load3 θ)
    (ht 0) (ht 1) (ht 2) (ht 3) (ht 4)).1
  exact aloha_canonical_covariance_tendsto_of_weak F2 F3 alohaRectangleParams (alohaRectangleParams θ)
    rectangle_load2 rectangle_load3 (rectangle_load2 θ) (rectangle_load3 θ) h

/-- An open set in the five-dimensional ambient parameter space contains
every stable symmetric parameter with the positive covariance premise.
Both strict signs hold throughout that set for the actual invariant law. -/
theorem aloha_canonical_five_dimensional_sign_neighborhood (F2 F3 : AlohaArrivalFamily)
    (hsym : ∀ θ : alohaPositiveStableRectangle, θ.1 1 = θ.1 2 → θ.1 3 = θ.1 4 →
      0 < (alohaRectangleQuadrants F2 F3 θ).covI2I3) :
    ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧
      (∀ θ : alohaPositiveStableRectangle, θ.1 1 = θ.1 2 → θ.1 3 = θ.1 4 → θ.1 ∈ U) ∧
      ∀ v ∈ U, ∃ hv : v ∈ alohaPositiveStableRectangle,
        let Q := alohaRectangleQuadrants F2 F3 ⟨v,hv⟩
        0 < Q.covI2I3 ∧ Q.mu1 < (alohaRectangleParams ⟨v,hv⟩).mu1Ind := by
  let V : Set alohaPositiveStableRectangle := {θ | 0 < (alohaRectangleQuadrants F2 F3 θ).covI2I3}
  have hV : IsOpen V := by
    rw [isOpen_iff_eventually]
    intro θ hθ
    exact (rectangle_covariance_tendsto F2 F3 θ).eventually_mem (Ioi_mem_nhds hθ)
  refine ⟨Subtype.val '' V, aloha_positive_stable_rectangle_isOpen.isOpenMap_subtype_val _ hV, ?_, ?_⟩
  · exact fun θ hp hSameMean => ⟨θ,hsym θ hp hSameMean,rfl⟩
  · rintro _ ⟨θ,hθ,rfl⟩
    let Q := alohaRectangleQuadrants F2 F3 θ
    refine ⟨θ.2,hθ,(prop1_part3_cov_iff_mu1 θ.2.1.1 ?_ Q).1.mpr hθ⟩
    exact Or.inl (aloha_persistent_rectangle_branch_one (alohaRectangleParams θ)
      (rectangle_load2 θ) (rectangle_load3 θ))

open Lean Elab Command in
run_cmd do
  for n in [``alohaCanonicalStationaryQuadrants, ``aloha_canonical_covariance_tendsto_of_weak,
      ``aloha_canonical_strict_comparison_eventually, ``alohaPositiveStableRectangle,
      ``aloha_positive_stable_rectangle_isOpen, ``alohaRectangleParams, ``alohaRectangleQuadrants,
      ``aloha_canonical_five_dimensional_sign_neighborhood] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
