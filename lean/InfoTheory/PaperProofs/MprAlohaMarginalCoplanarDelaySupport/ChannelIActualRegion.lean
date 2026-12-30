import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIActualAchievability
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIRegionClosure
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalBernoulliFamily
import Lean.Util.CollectAxioms

/-! Identification of the actual closed persistent and union regions in Channel I. -/

open MeasureTheory Set Filter unitInterval
open scoped ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- Every actually stable declared rate has an exact Bernoulli arrival
law. The regular extension excludes rate one, while the literal family
may use its deterministic one-packet slot at that endpoint. -/
theorem mpr_stable_bernoulli_arrival_law {N : ℕ} (C : MprChannel N)
    (includeUnit : Bool) (l p : Fin N → ℝ) (h₀ : ∀ i, 0 ≤ l i)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hStable : mprStableAt C (mprBernoulliRateFamilyAt includeUnit l) p hp) :
    ∃ h₁ : ∀ i, l i ≤ 1,
      let L (i : Fin N) : I := ⟨l i, h₀ i, h₁ i⟩
      mprBernoulliRateFamilyAt includeUnit l =
        mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat) := by
  let A := mprBernoulliRateFamilyAt includeUnit l
  obtain ⟨π, hπ⟩ := hStable
  have hInv : π.bind (mprQueueKernel C A p hp) = π := mpr_queue_invariant_of_limit C A p hp π hπ
  have ⟨hInt, hMean⟩ := mpr_bernoulli_rate_family_at_moments includeUnit l h₀
  cases includeUnit
  · have hs (i : Fin N) : l i < 1 := by
      rw [← hMean i]
      exact mpr_stationary_arrival_lt_one_of_zero C A π p hp hInv hInt i
        ⟨0, mpr_bernoulli_rate_family_zero_support l, rfl⟩
    refine ⟨fun i => (hs i).le, ?_⟩
    exact mpr_bernoulli_rate_family_at_unit_lt false (fun i => ⟨l i, h₀ i, (hs i).le⟩) hs
  · have hs (i : Fin N) : l i ≤ 1 := by
      have hE := mpr_stationary_expected_reception C A π p hp hInv hInt i
      have hBound := (mpr_expectation_unit π (fun Q => mprExpectation (mprAttemptsPMF p hp)
        (fun B => C.marginal (mprTransmitSet Q B) i))
        (fun Q => mpr_expectation_unit _ _ (fun B =>
          ⟨C.marginal_nonneg (mprTransmitSet Q B) i, C.marginal_le_one (mprTransmitSet Q B) i⟩))).2
      exact (hMean i).symm.trans_le (hE.trans_le hBound)
    refine ⟨hs, ?_⟩
    exact mpr_literal_bernoulli_rate_family_unit (fun i => ⟨l i, h₀ i, hs i⟩)

private theorem mpr_channel_I_stable_outer (q ε : I) (hq : 0 < (q : ℝ))
    (includeUnit : Bool) (p : Fin 3 → ℝ) :
    mprStableRates (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2) (mprBernoulliRateFamilyAt includeUnit) p ⊆
      channelIStabSet q ε := by
  intro lam h
  obtain ⟨h₀, hp, π, hπ⟩ := h
  let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  let A := mprBernoulliRateFamilyAt includeUnit lam
  have hInv : π.bind (mprQueueKernel C A p hp) = π :=
    mpr_queue_invariant_of_limit _ _ _ _ _ hπ
  have ⟨hInt, hMean⟩ := mpr_bernoulli_rate_family_at_moments includeUnit lam h₀
  obtain ⟨h₁, hAL⟩ := mpr_stable_bernoulli_arrival_law C includeUnit lam p h₀ hp ⟨π, hπ⟩
  let L : Fin 3 → I := fun i => ⟨lam i, h₀ i, h₁ i⟩
  let P : Fin 3 → I := fun i => ⟨p i, hp i⟩
  let AL := mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat)
  change A = AL at hAL
  let D := mprIndependentPair (mprBernoulli (mprServiceProbability (P 1) q))
    (mprBernoulli (mprServiceProbability (P 2) q))
  let K := mprInterfererKernel (L 1) (L 2) D
  let ν := mprInterfererIterate (L 1) (L 2) D
  have hk (Q : Fin 3 → ℕ) :
      (mprQueueKernel C A p hp Q).map (mprQueuePair 1 2) = K (mprQueuePair 1 2 Q) := by
    rw [hAL]
    calc
      _ = mprIndependentPair
          (mprGeoGeoKernel (L 1) (mprServiceProbability (P 1) q) (Q 1))
          (mprGeoGeoKernel (L 2) (mprServiceProbability (P 2) q) (Q 2)) :=
        channelI_actual_interferer_kernel q ε P L Q
      _ = _ := (mpr_interferer_independent_kernel _ _ _ _ (mprQueuePair 1 2 Q)).symm
  have hlim (z : ℕ × ℕ) : Tendsto (fun n => (ν n z).toReal) atTop
      (𝓝 (((π.map (mprQueuePair 1 2)) z).toReal)) := by
    have hfun :
        (fun n => (((mprQueueIterate C A p hp n).map (mprQueuePair 1 2)) z).toReal) =
          (fun n => (ν n z).toReal) :=
      funext fun n => congrArg (fun P : PMF (ℕ × ℕ) => (P z).toReal)
        (mpr_queue_iterate_pair C A p hp 1 2 K ν hk rfl (fun _ => rfl) n)
    rw [← hfun]
    exact mpr_pmf_map_tendsto _ _ hπ (mprQueuePair 1 2) z
  have hprod := mpr_interferer_independent_limit (L 1) (L 2)
    (mprServiceProbability (P 1) q) (mprServiceProbability (P 2) q) _ hlim
  have hInvL : π.bind (mprQueueKernel C AL p hp) = π := by simpa only [hAL] using hInv
  have hIntL (i : Fin 3) : Integrable (fun a : Fin 3 → ℕ => (a i : ℝ)) AL.toMeasure := by
    simpa only [← hAL] using hInt i
  have hMeanL (i : Fin 3) : (∫ a, (a i : ℝ) ∂AL.toMeasure) = (L i : ℝ) := by
    simpa only [← hAL, L] using hMean i
  have ⟨h₂, h₃, hu⟩ := channelI_actual_invariant_converse q ε hq P L π hInvL hIntL hMeanL hprod
  refine ⟨h₀, h₂, h₃, hu.trans ?_⟩
  exact mul_le_of_le_one_left
    (add_nonneg ε.2.1 (mul_nonneg (mul_nonneg (sub_nonneg.mpr ε.2.2)
      (sub_nonneg.mpr ((div_le_one hq).mpr h₂))) (sub_nonneg.mpr ((div_le_one hq).mpr h₃))))
    (hp 0).2

/-- The actual persistent and union regions coincide with the published
exact independent-service region. -/
theorem channelI_actual_regions_at (includeUnit : Bool) (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput) :
    let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    mprFixedRegion C (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) = channelIStabSet q ε ∧
      mprUnionRegion C (mprBernoulliRateFamilyAt includeUnit) = channelIStabSet q ε := by
  intro C
  apply channel_i_region_from_bounds hq₀ ε.2.1 hε (mprFixedRegion C (mprBernoulliRateFamilyAt includeUnit))
    isClosed_closure
  · intro lam hlam
    refine (closure_minimal ?_ isClosed_closure) (channel_i_strict_closure_positive q ε hlam)
    rintro l ⟨hl, hl₂, hl₃⟩
    have hlo := channel_i_strict_coordinates_lt_one hq₀ q.2.2 ε.2.2 hl
    let L : Fin 3 → I := fun i => ⟨l i, hl.1 i, (hlo i).le⟩
    apply subset_closure
    refine ⟨hl.1, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [show mprBernoulliRateFamilyAt includeUnit l =
      mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat)
      from mpr_bernoulli_rate_family_at_unit_lt includeUnit L hlo]
    exact channelI_actual_persistent_stable q ε hq₀ hq₁ hLoynes L
      hl₂ hl.2.1 hl₃ hl.2.2.1 hl.2.2.2
  · intro p _
    exact closure_minimal (mpr_channel_I_stable_outer q ε hq₀ includeUnit p) (channel_i_region_closed q ε)

/-- Channel I with the regular zero-mass-positive arrival family used in
the persistent-optimality separation. -/
theorem channelI_actual_regions (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) :
    let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    mprFixedRegion C mprBernoulliRateFamily (fun _ => 1) = channelIStabSet q ε ∧
      mprUnionRegion C mprBernoulliRateFamily = channelIStabSet q ε :=
  channelI_actual_regions_at false q ε hq₀ hq₁ hε hLoynes

open Lean Elab Command in
run_cmd do
  for n in [``mpr_stable_bernoulli_arrival_law, ``channelI_actual_regions_at,
      ``channelI_actual_regions] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
