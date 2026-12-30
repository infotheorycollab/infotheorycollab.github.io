import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelABStationarySeparation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIActualRegion
import Lean.Util.CollectAxioms

/-! The strict operational fixed-control and union separation of Channels A and I. -/

open Set Filter unitInterval
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- First-user offered service under the given stationary interferer law. -/
def mprSaturatedFirstService (C : MprChannel 3) (p : Fin 3 → I)
    (π : PMF (ℕ × ℕ)) : ℝ :=
  mprExpectation π (fun z =>
    mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
      C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0))

/-- Stationary offered service in Channel I over controls that make both
autonomous interferer queues strictly subcritical. -/
def channelIOfferedRates (q ε lam₂ lam₃ : I) : Set ℝ :=
  {v | ∃ p : Fin 3 → I,
    let s₂ := mprServiceProbability (p 1) q
    let s₃ := mprServiceProbability (p 2) q
    let D := mprIndependentPair (mprBernoulli s₂) (mprBernoulli s₃)
    (lam₂ : ℝ) < s₂ ∧ (lam₃ : ℝ) < s₃ ∧ ∃ π : PMF (ℕ × ℕ),
      π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      (∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal)
        atTop (𝓝 (π z).toReal)) ∧
      v = mprSaturatedFirstService (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2) p π}

set_option maxHeartbeats 500000 in
private theorem channelI_offered_service_eq (q ε lam₂ lam₃ : I) (hq : 0 < (q : ℝ))
    (p : Fin 3 → I) (π : PMF (ℕ × ℕ)) :
    let s₂ := mprServiceProbability (p 1) q
    let s₃ := mprServiceProbability (p 2) q
    let D := mprIndependentPair (mprBernoulli s₂) (mprBernoulli s₃)
    π.bind (mprInterfererKernel lam₂ lam₃ D) = π →
    (∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal)
      atTop (𝓝 (π z).toReal)) →
    mprSaturatedFirstService (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2) p π =
      (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam₂ : ℝ) / q) * (1 - (lam₃ : ℝ) / q)) := by
  intro s₂ s₃ D hInv hlim
  let b₂ := mprExpectation π (fun z => mprBusyTest z.1)
  let b₃ := mprExpectation π (fun z => mprBusyTest z.2)
  have hD₂ : D.map Prod.fst = mprBernoulli s₂ := mpr_independent_pair_fst _ _
  have hD₃ : D.map Prod.snd = mprBernoulli s₃ := mpr_independent_pair_snd _ _
  have ⟨hRate₂, hRate₃, _, _⟩ := mpr_interferer_stationary_busy_rates q (p 1) (p 2) lam₂ lam₃
    hq D hD₂ hD₃ π hInv
  have hb (k : ℕ) : mprBusyTest k ∈ Icc (0 : ℝ) 1 := by
    unfold mprBusyTest
    split <;> norm_num
  let joint (P : PMF (ℕ × ℕ)) := mprExpectation P (fun z => mprBusyTest z.1 * mprBusyTest z.2)
  have hProd : π = mprIndependentPair (π.map Prod.fst) (π.map Prod.snd) :=
    mpr_interferer_independent_limit lam₂ lam₃ s₂ s₃ π hlim
  have hJoint : joint π = b₂ * b₃ := by
    calc
      _ = joint (mprIndependentPair (π.map Prod.fst) (π.map Prod.snd)) := congrArg joint hProd
      _ = mprExpectation (π.map Prod.fst) mprBusyTest * mprExpectation (π.map Prod.snd) mprBusyTest :=
        mpr_expectation_independent_product (π.map Prod.fst) (π.map Prod.snd) mprBusyTest mprBusyTest hb hb
      _ = _ := by
        rw [mpr_expectation_map π Prod.fst mprBusyTest hb, mpr_expectation_map π Prod.snd mprBusyTest hb]
  change mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) = b₂ * b₃ at hJoint
  let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  have hOffer := mpr_first_user_offered_pair C ε (channelI_marginal_first q ε) p π
  change mprSaturatedFirstService C p π = _ at hOffer
  change mprSaturatedFirstService C p π = _
  rw [hOffer]
  change (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
    (1 - (p 1 : ℝ) * b₂ - (p 2 : ℝ) * b₃ +
      (p 1 : ℝ) * (p 2 : ℝ) * mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2))) = _
  rw [hJoint]
  calc
    _ = (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (p 1 : ℝ) * b₂) * (1 - (p 2 : ℝ) * b₃)) := by ring
    _ = _ := by rw [show (p 1 : ℝ) * b₂ = (lam₂ : ℝ) / q from hRate₂,
      show (p 2 : ℝ) * b₃ = (lam₃ : ℝ) / q from hRate₃]

/-- Every admissible attempt vector supplies a proper stationary interferer
law and attains its independent-service value. -/
theorem channelI_offered_rate_mem (q ε lam₂ lam₃ : I) (hq : 0 < (q : ℝ)) (p : Fin 3 → I)
    (h₂ : (lam₂ : ℝ) < mprServiceProbability (p 1) q)
    (h₃ : (lam₃ : ℝ) < mprServiceProbability (p 2) q) :
    (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam₂ : ℝ) / q) * (1 - (lam₃ : ℝ) / q)) ∈
      channelIOfferedRates q ε lam₂ lam₃ := by
  let s₂ := mprServiceProbability (p 1) q
  let s₃ := mprServiceProbability (p 2) q
  let D := mprIndependentPair (mprBernoulli s₂) (mprBernoulli s₃)
  obtain ⟨π,hπ,hlim⟩ := mpr_interferer_subcritical_limit lam₂ lam₃ s₂ s₃ D
    (mpr_independent_pair_fst _ _) (mpr_independent_pair_snd _ _) h₂ h₃
  exact ⟨p,h₂,h₃,π,hπ,hlim,(channelI_offered_service_eq q ε lam₂ lam₃ hq p π hπ hlim).symm⟩

/-- Persistent access attains the greatest stationary offered service among
all admissible Channel I attempt probabilities. -/
theorem channelI_offered_rates_greatest (q ε lam₂ lam₃ : I) (hq : 0 < (q : ℝ))
    (h₂ : (lam₂ : ℝ) < q) (h₃ : (lam₃ : ℝ) < q) :
    IsGreatest (channelIOfferedRates q ε lam₂ lam₃)
      ((ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam₂ : ℝ) / q) * (1 - (lam₃ : ℝ) / q)) := by
  let base : ℝ := (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam₂ : ℝ) / q) * (1 - (lam₃ : ℝ) / q)
  constructor
  · have hs : mprServiceProbability (1 : I) q = q := Subtype.ext (one_mul _)
    simpa only [show ((1 : I) : ℝ) = 1 from rfl, one_mul] using
      channelI_offered_rate_mem q ε lam₂ lam₃ hq (fun _ => 1)
        (by simpa only [hs] using h₂) (by simpa only [hs] using h₃)
  · rintro v ⟨p, _, _, π, hInv, hlim, rfl⟩
    rw [channelI_offered_service_eq q ε lam₂ lam₃ hq p π hInv hlim]
    have hbase : 0 ≤ base := by
      exact add_nonneg ε.2.1 (mul_nonneg (mul_nonneg (sub_nonneg.mpr ε.2.2)
        (sub_nonneg.mpr ((div_le_one hq).mpr h₂.le))) (sub_nonneg.mpr ((div_le_one hq).mpr h₃.le)))
    exact mul_le_of_le_one_left hbase (p 0).2.2

/-- The printed Channel A offered-service gap against the supremum over
admissible Channel I controls. -/
theorem channelA_actual_persistent_offer_gap_sup (q ε lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (h₂₀ : 0 < (lam₂ : ℝ)) (h₂ : (lam₂ : ℝ) < q)
    (h₃₀ : 0 < (lam₃ : ℝ)) (h₃ : (lam₃ : ℝ) < q) :
    let D := mprPositiveServiceMarks (1 : I) (1 : I) q
    ∃ π : PMF (ℕ × ℕ), π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      (∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal)
        atTop (𝓝 (π z).toReal)) ∧
      0 < (1 - (ε : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3 * lam₂ * (q - (lam₂ : ℝ)) *
        lam₃ * (q - (lam₃ : ℝ))) ∧
      (1 - (ε : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3 * lam₂ * (q - (lam₂ : ℝ)) *
        lam₃ * (q - (lam₃ : ℝ))) ≤
        mprSaturatedFirstService (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2) (fun _ => 1) π -
          sSup (channelIOfferedRates q ε lam₂ lam₃) := by
  intro D
  obtain ⟨π,hπ,hlim,hgap⟩ := channelA_actual_persistent_offer_gap q ε lam₂ lam₃
    hq₀ hq₁ hε h₂₀ h₂ h₃₀ h₃
  refine ⟨π,hπ,hlim,?_,?_⟩
  · have hqdiff := sub_pos.mpr hq₁
    have hεdiff := sub_pos.mpr hε
    have h₂diff := sub_pos.mpr h₂
    have h₃diff := sub_pos.mpr h₃
    positivity
  · rw [(channelI_offered_rates_greatest q ε lam₂ lam₃ hq₀ h₂ h₃).csSup_eq]
    exact hgap

private theorem channelA_mem_persistent_of_offer (includeUnit : Bool) (q ε : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput) {lam : Fin 3 → ℝ}
    (h₀ : ∀ i, 0 ≤ lam i) (h₁ : ∀ i, lam i < 1)
    (h₂₀ : 0 < lam 1) (h₂ : lam 1 < q) (h₃₀ : 0 < lam 2) (h₃ : lam 2 < q)
    (hLoad : lam 0 < (ε : ℝ) + (1 - (ε : ℝ)) *
      ((1 - lam 1 / q) * (1 - lam 2 / q) +
        (1 - (q : ℝ)) / (q : ℝ)^3 * lam 1 * (q - lam 1) * lam 2 * (q - lam 2))) :
    lam ∈ mprFixedRegion (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) := by
  let L : Fin 3 → I := fun i => ⟨lam i, h₀ i, (h₁ i).le⟩
  apply subset_closure
  refine ⟨h₀, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [show mprBernoulliRateFamilyAt includeUnit lam =
    mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat) from mpr_bernoulli_rate_family_at_unit_lt includeUnit L h₁]
  exact channelA_actual_persistent_stable q ε hq₀ hq₁ hε hLoynes L h₂₀ h₂ h₃₀ h₃ hLoad

/-- Channel I's fixed and union regions coincide. They are strictly
contained in Channel A's fixed persistent region with the same arrivals. -/
theorem channelAI_actual_region_separation (q ε : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput) (includeUnit : Bool := true) :
    let A := channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    let J := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    mprUnionRegion J (mprBernoulliRateFamilyAt includeUnit) = mprFixedRegion J (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) ∧
      mprFixedRegion J (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) ⊂
        mprFixedRegion A (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) ∧
      mprFixedRegion A (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) ⊆ mprUnionRegion A (mprBernoulliRateFamilyAt includeUnit) := by
  intro A J
  obtain ⟨hJ, hUnionJ⟩ := channelI_actual_regions_at includeUnit q ε hq₀ hq₁ hε hLoynes
  refine ⟨hUnionJ.trans hJ.symm, ?_, mpr_fixedRegion_subset_union _ _ _ fun _ => ⟨zero_le_one, le_rfl⟩⟩
  rw [hJ, Set.ssubset_iff_subset_ne]
  constructor
  · rw [← channel_i_closure_strict hq₀ ε.2.1 hε]
    apply closure_minimal _ isClosed_closure
    intro lam hl
    refine (closure_minimal ?_ isClosed_closure) (channel_i_strict_closure_positive q ε hl)
    rintro l ⟨h, h₂₀, h₃₀⟩
    apply channelA_mem_persistent_of_offer includeUnit q ε hq₀ hq₁ hε hLoynes h.1
      (channel_i_strict_coordinates_lt_one hq₀ q.2.2 ε.2.2 h) h₂₀ h.2.1 h₃₀ h.2.2.1
    have hStrict := h.2.2.2
    rw [mul_assoc (1 - (ε : ℝ)) (1 - l 1 / q) (1 - l 2 / q)] at hStrict
    refine hStrict.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ε.2.2)))
    apply le_add_of_nonneg_right
    have hqdiff : 0 < 1 - (q : ℝ) := sub_pos.mpr hq₁
    have hq₂ : 0 < (q : ℝ) - l 1 := sub_pos.mpr h.2.1
    have hq₃ : 0 < (q : ℝ) - l 2 := sub_pos.mpr h.2.2.1
    positivity
  · let u : ℝ := ε + (1 - (ε : ℝ)) / 4
    let d : ℝ := (1 - (ε : ℝ)) * (1 - (q : ℝ)) * q / 16
    let l : Fin 3 → ℝ := ![u + d / 2, (q : ℝ) / 2, (q : ℝ) / 2]
    have hd : 0 < d := div_pos (mul_pos (mul_pos (sub_pos.mpr hε) (sub_pos.mpr hq₁)) hq₀) (by norm_num)
    have hdle : d ≤ (1 - (ε : ℝ)) / 16 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hε.le) (sub_nonneg.mpr hq₁.le))
        q.2.2).trans (mul_le_of_le_one_right (sub_nonneg.mpr hε.le) (sub_le_self _ hq₀.le))
    have hu : 0 ≤ u := add_nonneg ε.2.1 (div_nonneg (sub_nonneg.mpr hε.le) (by norm_num))
    have hl₀ (i : Fin 3) : 0 ≤ l i := by
      fin_cases i
      · change 0 ≤ u + d / 2
        positivity
      · change 0 ≤ (q : ℝ) / 2
        positivity
      · change 0 ≤ (q : ℝ) / 2
        positivity
    have hl₁ (i : Fin 3) : l i < 1 := by
      fin_cases i
      · change u + d / 2 < 1
        dsimp only [u]
        linarith
      · change (q : ℝ) / 2 < 1
        linarith
      · change (q : ℝ) / 2 < 1
        linarith
    have hqhalf : (q : ℝ) / 2 < q := by linarith
    have hqhalf₀ : 0 < (q : ℝ) / 2 := by positivity
    have hbase : (ε : ℝ) + (1 - (ε : ℝ)) * (1 - l 1 / q) * (1 - l 2 / q) = u := by
      change (ε : ℝ) + (1 - (ε : ℝ)) * (1 - ((q : ℝ) / 2) / q) * (1 - ((q : ℝ) / 2) / q) = _
      dsimp only [u]
      field_simp [ne_of_gt hq₀] <;> ring
    have hgap : (1 - (ε : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3 * l 1 * (q - l 1) * l 2 * (q - l 2)) = d := by
      change (1 - (ε : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3 * ((q : ℝ) / 2) *
        (q - (q : ℝ) / 2) * ((q : ℝ) / 2) * (q - (q : ℝ) / 2)) = _
      dsimp only [d]
      field_simp [ne_of_gt hq₀] <;> ring
    have hLoad : l 0 < (ε : ℝ) + (1 - (ε : ℝ)) *
        ((1 - l 1 / q) * (1 - l 2 / q) +
          (1 - (q : ℝ)) / (q : ℝ)^3 * l 1 * (q - l 1) * l 2 * (q - l 2)) := by
      rw [mul_add, ← mul_assoc (1 - (ε : ℝ)) (1 - l 1 / q) (1 - l 2 / q), ← add_assoc, hbase, hgap]
      change u + d / 2 < u + d
      linarith
    have hA : l ∈ mprFixedRegion A (mprBernoulliRateFamilyAt includeUnit) (fun _ => 1) :=
      channelA_mem_persistent_of_offer includeUnit q ε hq₀ hq₁ hε hLoynes hl₀ hl₁ hqhalf₀ hqhalf hqhalf₀ hqhalf hLoad
    intro he
    have hOut : l ∈ channelIStabSet q ε := by
      rw [he]
      exact hA
    have h := hOut.2.2.2
    rw [hbase] at h
    change u + d / 2 ≤ u at h
    linarith

open Lean Elab Command in
run_cmd do
  for n in [``mprSaturatedFirstService, ``channelIOfferedRates, ``channelI_offered_rate_mem,
      ``channelI_offered_rates_greatest,
      ``channelA_actual_persistent_offer_gap_sup, ``channelAI_actual_region_separation] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
