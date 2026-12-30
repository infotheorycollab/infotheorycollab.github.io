import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererStationaryBounds
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PairedServiceParameters
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBDuality
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MarkedChannelFeedForwardStability
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FirstUserPotentialService
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoStationaryRate
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIStationaryProjection
import Lean.Util.CollectAxioms

/-! Exact stationary busy covariance in the actual autonomous pair of Channels A and B. -/

open Set Filter unitInterval
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_busy_unit (q : ℕ) : mprBusyTest q ∈ Icc (0 : ℝ) 1 := by
  unfold mprBusyTest
  split <;> norm_num

private theorem mpr_one_unit (q : ℕ) : mprOneTest q ∈ Icc (0 : ℝ) 1 := by
  unfold mprOneTest
  split <;> norm_num

private theorem mpr_busy_mass (P : PMF ℕ) : mprExpectation P mprBusyTest = 1 - (P 0).toReal := by
  have h := (ENNReal.summable_toReal P.tsum_coe_ne_top).tsum_eq_zero_add
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one] at h
  have hs : Summable (fun q : ℕ => (P q).toReal * mprBusyTest q) :=
    (ENNReal.summable_toReal P.tsum_coe_ne_top).of_nonneg_of_le
      (fun q => mul_nonneg ENNReal.toReal_nonneg (mpr_busy_unit q).1)
      (fun q => mul_le_of_le_one_right ENNReal.toReal_nonneg (mpr_busy_unit q).2)
  unfold mprExpectation
  rw [hs.tsum_eq_zero_add]
  simp only [mprBusyTest, lt_irrefl, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, mul_one]
  linarith

private theorem mpr_one_mass (P : PMF ℕ) : mprExpectation P mprOneTest = (P 1).toReal := by
  rw [mprExpectation, tsum_eq_single 1]
  · simp [mprOneTest]
  · intro q hq
    simp [mprOneTest, hq]

private theorem mpr_interferer_scalar_marks (lam₂ lam₃ s₂ s₃ : I)
    (h₂ : (lam₂ : ℝ) < s₂) (h₃ : (lam₃ : ℝ) < s₃) (π : PMF (ℕ × ℕ))
    (hπ₂ : π.map Prod.fst = mprGeoGeoStationary lam₂ s₂ h₂)
    (hπ₃ : π.map Prod.snd = mprGeoGeoStationary lam₃ s₃ h₃) :
    mprExpectation π (fun q => mprBusyTest q.1) = (lam₂ : ℝ) / s₂ ∧
    mprExpectation π (fun q => mprBusyTest q.2) = (lam₃ : ℝ) / s₃ ∧
    mprExpectation π (fun q => mprOneTest q.1) = mprGeoGeoMass lam₂ s₂ 1 ∧
    mprExpectation π (fun q => mprOneTest q.2) = mprGeoGeoMass lam₃ s₃ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mpr_expectation_map π Prod.fst mprBusyTest mpr_busy_unit,
      hπ₂, mpr_busy_mass, mpr_geo_stationary_mass]
    simp [mprGeoGeoMass]
  · rw [← mpr_expectation_map π Prod.snd mprBusyTest mpr_busy_unit,
      hπ₃, mpr_busy_mass, mpr_geo_stationary_mass]
    simp [mprGeoGeoMass]
  · rw [← mpr_expectation_map π Prod.fst mprOneTest mpr_one_unit,
      hπ₂, mpr_one_mass, mpr_geo_stationary_mass]
  · rw [← mpr_expectation_map π Prod.snd mprOneTest mpr_one_unit,
      hπ₃, mpr_one_mass, mpr_geo_stationary_mass]

private theorem mpr_geo_balance_at_one (lam srv : I) (h : (lam : ℝ) < srv) :
    (lam : ℝ) * (1 - (lam : ℝ) / srv) =
      (srv : ℝ) * (1 - (lam : ℝ)) * mprGeoGeoMass lam srv 1 := by
  have hb := (mpr_geo_margin_zero_one lam srv h).2.symm
  rw [mpr_geo_stationary_mass lam srv h 1] at hb
  exact hb

/-- Invariant autonomous interferers satisfy exact physical busy-attempt
rate balance, including zero access or zero arrivals. -/
theorem mpr_interferer_stationary_busy_rates (q p₂ p₃ lam₂ lam₃ : I) (hq : 0 < (q : ℝ))
    (D : PMF (Bool × Bool))
    (hD₂ : D.map Prod.fst = mprBernoulli (mprServiceProbability p₂ q))
    (hD₃ : D.map Prod.snd = mprBernoulli (mprServiceProbability p₃ q))
    (π : PMF (ℕ × ℕ)) (hInv : π.bind (mprInterfererKernel lam₂ lam₃ D) = π) :
    (p₂ : ℝ) * mprExpectation π (fun z => mprBusyTest z.1) = (lam₂ : ℝ) / q ∧
      (p₃ : ℝ) * mprExpectation π (fun z => mprBusyTest z.2) = (lam₃ : ℝ) / q ∧
      (lam₂ : ℝ) ≤ q ∧ (lam₃ : ℝ) ≤ q := by
  have hCalc (p lam : I) (f : (ℕ × ℕ) → ℕ)
      (hK : ∀ z, (mprInterfererKernel lam₂ lam₃ D z).map f =
        mprGeoGeoKernel lam (mprServiceProbability p q) (f z)) :
      (p : ℝ) * mprExpectation π (fun z => mprBusyTest (f z)) = (lam : ℝ) / q ∧ (lam : ℝ) ≤ q := by
    have hπ : (π.map f).bind (mprGeoGeoKernel lam (mprServiceProbability p q)) = π.map f := by
      calc
        _ = (π.bind (mprInterfererKernel lam₂ lam₃ D)).map f := by
          rw [PMF.bind_map, PMF.map_bind]
          congr 1
          funext z
          exact (hK z).symm
        _ = _ := by rw [hInv]
    have hr := mpr_geo_stationary_rate lam (mprServiceProbability p q) (π.map f) hπ
    have hb : mprExpectation π (fun z => mprBusyTest (f z)) = 1 - ((π.map f) 0).toReal := by
      rw [← mpr_expectation_map π f mprBusyTest mpr_busy_unit, mpr_busy_mass]
    change (lam : ℝ) = ((p : ℝ) * q) * (1 - ((π.map f) 0).toReal) at hr
    rw [← hb] at hr
    have hRate : (p : ℝ) * mprExpectation π (fun z => mprBusyTest (f z)) = (lam : ℝ) / q := by
      apply (eq_div_iff hq.ne').mpr
      rw [hr]
      ring
    have hBusy : mprExpectation π (fun z => mprBusyTest (f z)) ∈ Icc (0 : ℝ) 1 :=
      mpr_expectation_unit _ _ (fun z => mpr_busy_unit (f z))
    have hAt := mul_le_one₀ p.2.2 hBusy.1 hBusy.2
    rw [hRate] at hAt
    exact ⟨hRate, (div_le_one hq).mp hAt⟩
  have h₂ := hCalc p₂ lam₂ Prod.fst (mpr_interferer_kernel_fst lam₂ lam₃ D _ hD₂)
  have h₃ := hCalc p₃ lam₃ Prod.snd (mpr_interferer_kernel_snd lam₂ lam₃ D _ hD₃)
  exact ⟨h₂.1, h₃.1, h₂.2, h₃.2⟩

/-- The printed Channel A covariance lower bound is positive throughout the
strictly subcritical interferer domain. -/
theorem channelA_covariance_lower_pos (q p₂ p₃ lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hp₂ : 0 < (p₂ : ℝ)) (hp₃ : 0 < (p₃ : ℝ))
    (hl₂ : 0 < (lam₂ : ℝ)) (hl₃ : 0 < (lam₃ : ℝ))
    (h₂ : (lam₂ : ℝ) < p₂ * q) (h₃ : (lam₃ : ℝ) < p₃ * q) :
    0 < (1 - (q : ℝ)) / (p₂ * p₃ * (q : ℝ)^3) * lam₂ *
      (p₂ * q - (lam₂ : ℝ)) * lam₃ * (p₃ * q - (lam₃ : ℝ)) :=
  mul_pos (mul_pos (mul_pos (mul_pos
    (div_pos (sub_pos.mpr hq₁) (mul_pos (mul_pos hp₂ hp₃) (pow_pos hq₀ _)))
    hl₂) (sub_pos.mpr h₂)) hl₃) (sub_pos.mpr h₃)

/-- The printed Channel B covariance upper bound is negative at positive
strictly subcritical interferer loads. -/
theorem channelB_covariance_upper_neg (q p₂ p₃ lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hp₂ : 0 < (p₂ : ℝ)) (hp₃ : 0 < (p₃ : ℝ))
    (hl₂ : 0 < (lam₂ : ℝ)) (hl₃ : 0 < (lam₃ : ℝ))
    (h₂ : (lam₂ : ℝ) < p₂ * q) (h₃ : (lam₃ : ℝ) < p₃ * q) :
    -((lam₂ : ℝ) * (p₂ * q - (lam₂ : ℝ)) * lam₃ * (p₃ * q - (lam₃ : ℝ)) /
      (p₂ * p₃ * (q : ℝ)^2)) < 0 :=
  neg_lt_zero.mpr (div_pos (mul_pos (mul_pos (mul_pos hl₂ (sub_pos.mpr h₂)) hl₃) (sub_pos.mpr h₃))
    (mul_pos (mul_pos hp₂ hp₃) (sq_pos_of_pos hq₀)))

/-- Channel A's actual stationary interferer law realizes the positive gap from Theorem 1. -/
theorem channelA_actual_stationary_gap (q ε p₂ p₃ lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (hp₂ : 0 < (p₂ : ℝ)) (hp₃ : 0 < (p₃ : ℝ))
    (hl₂ : 0 < (lam₂ : ℝ)) (hl₃ : 0 < (lam₃ : ℝ))
    (h₂ : (lam₂ : ℝ) < p₂ * q) (h₃ : (lam₃ : ℝ) < p₃ * q) :
    let D := mprPositiveServiceMarks p₂ p₃ q
    ∃ π : PMF (ℕ × ℕ),
      π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      (∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal) atTop (𝓝 (π z).toReal)) ∧
      mprExpectation π (fun z => mprBusyTest z.1) = (lam₂ : ℝ) / (p₂ * q) ∧
      mprExpectation π (fun z => mprBusyTest z.2) = (lam₃ : ℝ) / (p₃ * q) ∧
      (1 - (q : ℝ)) / (p₂ * p₃ * (q : ℝ)^3) * lam₂ *
        (p₂ * q - (lam₂ : ℝ)) * lam₃ * (p₃ * q - (lam₃ : ℝ)) ≤
        mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) -
          (lam₂ : ℝ) * lam₃ / (p₂ * p₃ * (q : ℝ)^2) := by
  intro D
  let s₂ := mprServiceProbability p₂ q
  let s₃ := mprServiceProbability p₃ q
  have hD₂ : D.map Prod.fst = mprBernoulli s₂ := mpr_positive_marks_fst p₂ p₃ q
  have hD₃ : D.map Prod.snd = mprBernoulli s₃ := mpr_positive_marks_snd p₂ p₃ q
  obtain ⟨π, hπ, hlim⟩ := mpr_interferer_subcritical_limit lam₂ lam₃ s₂ s₃ D hD₂ hD₃ h₂ h₃
  have hm := mpr_interferer_stationary_marginals lam₂ lam₃ s₂ s₃ D hD₂ hD₃ h₂ h₃ π hπ
  obtain ⟨hb₂, hb₃, hπ₂, hπ₃⟩ := mpr_interferer_scalar_marks lam₂ lam₃ s₂ s₃ h₂ h₃ π hm.1 hm.2
  have hdet : servicePairDet (fun b => (D b).toReal) = (q : ℝ) * (1 - (q : ℝ)) * p₂ * p₃ :=
    mpr_positive_marks_det p₂ p₃ q
  have hdet₀ : 0 ≤ (1 : ℝ) * servicePairDet (fun b => (D b).toReal) := by
    rw [hdet]
    exact mul_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (mul_nonneg q.2.1 (sub_nonneg.mpr q.2.2)) p₂.2.1) p₃.2.1)
  have hcov := mpr_interferer_stationary_last_mark lam₂ lam₃ D 1 hdet₀ π hlim
  rw [hdet, hb₂, hb₃, hπ₂, hπ₃] at hcov
  simp only [one_mul] at hcov
  have hc : (q : ℝ) * (1 - (q : ℝ)) * (p₂ * (1 - (lam₂ : ℝ)) * mprGeoGeoMass lam₂ s₂ 1) *
      (p₃ * (1 - (lam₃ : ℝ)) * mprGeoGeoMass lam₃ s₃ 1) ≤
      mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) -
        ((lam₂ : ℝ) / s₂) * ((lam₃ : ℝ) / s₃) := by convert hcov using 1 <;> ring
  have hbal₂ := mpr_geo_balance_at_one lam₂ s₂ h₂
  have hbal₃ := mpr_geo_balance_at_one lam₃ s₃ h₃
  exact ⟨π, hπ, hlim, hb₂, hb₃, (theorem1_part1_stationary_bounds hq₀ hq₁ ε.2.1 hε hp₂ hp₃
    hl₂ h₂ hl₃ h₃ _ _ hbal₂ hbal₃ hc).1⟩

/-- The actual persistent offered service in Channel A exceeds the
independent-service optimum by the printed quantitative amount. -/
theorem channelA_actual_persistent_offer_gap (q ε lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (h₂₀ : 0 < (lam₂ : ℝ)) (h₂ : (lam₂ : ℝ) < q)
    (h₃₀ : 0 < (lam₃ : ℝ)) (h₃ : (lam₃ : ℝ) < q) :
    let D := mprPositiveServiceMarks (1 : I) (1 : I) q
    let C := channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    ∃ π : PMF (ℕ × ℕ),
      π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      (∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal) atTop (𝓝 (π z).toReal)) ∧
      (1 - (ε : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3 * lam₂ * (q - (lam₂ : ℝ)) *
        lam₃ * (q - (lam₃ : ℝ))) ≤
        mprExpectation π (fun z =>
          mprExpectation (mprAttemptsPMF (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)) (fun B =>
            C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0)) -
          ((ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam₂ : ℝ) / q) * (1 - (lam₃ : ℝ) / q)) := by
  intro D C
  let p : Fin 3 → I := fun _ => 1
  obtain ⟨π, hπ, hlim, hb₂, hb₃, hgap⟩ := channelA_actual_stationary_gap q ε 1 1 lam₂ lam₃
    hq₀ hq₁ hε (by norm_num) (by norm_num) h₂₀ h₃₀ (by simpa using h₂) (by simpa using h₃)
  refine ⟨π, hπ, hlim, ?_⟩
  simp only [show ((1 : I) : ℝ) = 1 from rfl, one_mul] at hb₂ hb₃ hgap
  change _ ≤ mprExpectation π (fun z =>
    mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
      C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0)) - _
  rw [mpr_first_user_offered_pair C ε (channelA_marginal_first q ε) p π]
  simp only [p, show ((1 : I) : ℝ) = 1 from rfl, one_mul]
  change _ ≤ (ε : ℝ) + (1 - (ε : ℝ)) *
    (1 - mprExpectation π (fun z => mprBusyTest z.1) - mprExpectation π (fun z => mprBusyTest z.2) +
      mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2)) - _
  rw [hb₂, hb₃]
  have hmul : ((lam₂ : ℝ) / q) * ((lam₃ : ℝ) / q) = (lam₂ : ℝ) * lam₃ / (q : ℝ)^2 := by
    rw [div_mul_div_comm, pow_two]
  calc
    _ ≤ (1 - (ε : ℝ)) * (mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) -
          (lam₂ : ℝ) * lam₃ / (q : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ε.2.2)
    _ = _ := by rw [← hmul]; ring

/-- The persistent Channel A lower bound yields empty-start stability
under the stationary single-server theorem for its autonomous environment. -/
theorem channelA_actual_persistent_stable (q ε : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) (lam : Fin 3 → I)
    (h₂₀ : 0 < (lam 1 : ℝ)) (h₂ : (lam 1 : ℝ) < q)
    (h₃₀ : 0 < (lam 2 : ℝ)) (h₃ : (lam 2 : ℝ) < q)
    (hLoad : (lam 0 : ℝ) < (ε : ℝ) + (1 - (ε : ℝ)) *
      ((1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q) +
        (1 - (q : ℝ)) / (q : ℝ)^3 * lam 1 * (q - (lam 1 : ℝ)) * lam 2 * (q - (lam 2 : ℝ)))) :
    mprStableAt (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
  let p : Fin 3 → I := fun _ => 1
  let C := channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  let P := mprIndependentPair (mprBernoulli ε) (mprBernoulli q)
  let hsub : ∀ w S, channelADecode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  let D := mprPositiveServiceMarks (1 : I) (1 : I) q
  have hC : C = mprChannelOfMarks P channelADecode hsub := channelA_marked q ε
  have hsvc : mprServiceProbability (1 : I) q = q := Subtype.ext (one_mul _)
  have hD : mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2
      Prod.snd Prod.snd = D := channelA_service p q ε
  obtain ⟨π, hπ, _, hgap⟩ := channelA_actual_persistent_offer_gap q ε (lam 1) (lam 2) hq₀ hq₁ hε
    h₂₀ h₂ h₃₀ h₃
  change π.bind (mprInterfererKernel (lam 1) (lam 2) D) = π at hπ
  rw [show channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2 = mprChannelOfMarks P channelADecode hsub from hC]
  apply mpr_marked_channel_stable_of_strict_offer P channelADecode hsub Prod.snd Prod.snd
    (fun _ _ => by simp [channelADecode]) (fun _ _ => by simp [channelADecode])
    channelA_decode_mono hLoynes lam p q q
    h₂₀ (h₂.trans_le q.2.2) h₃₀ (h₃.trans_le q.2.2) hq₀ hq₁ hq₀ hq₁ π
  · rw [hD, mpr_positive_marks_fst, hsvc]
  · rw [hD, mpr_positive_marks_snd, hsvc]
  · rw [hD]
    exact hπ
  · rw [← hC]
    simpa only [p, show ((1 : I) : ℝ) = 1 from rfl] using
      hLoad.trans_le (by
        rw [mul_add, ← mul_assoc (1 - (ε : ℝ)) (1 - (lam 1 : ℝ) / q) (1 - (lam 2 : ℝ) / q), ← add_assoc]
        exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp hgap))

/-- The stationary Appendix A mixture scales the busy covariance lower
bound by its common-service probability. -/
theorem mpr_mixed_service_stationary_gap (γ q lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (h₂ : (lam₂ : ℝ) < q) (h₃ : (lam₃ : ℝ) < q) :
    let D := mprMixedServiceMarks γ q
    ∃ π : PMF (ℕ × ℕ),
      π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      mprExpectation π (fun z => mprBusyTest z.1) = (lam₂ : ℝ) / q ∧
      mprExpectation π (fun z => mprBusyTest z.2) = (lam₃ : ℝ) / q ∧
      (1 - (γ : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3) * lam₂ * (q - (lam₂ : ℝ)) *
        lam₃ * (q - (lam₃ : ℝ)) ≤
      mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) - (lam₂ : ℝ) * lam₃ / (q : ℝ)^2 := by
  intro D
  have hD₂ : D.map Prod.fst = mprBernoulli q := mpr_mixed_service_marks_fst γ q
  have hD₃ : D.map Prod.snd = mprBernoulli q := mpr_mixed_service_marks_snd γ q
  obtain ⟨π, hπ, hlim⟩ := mpr_interferer_subcritical_limit lam₂ lam₃ q q D hD₂ hD₃ h₂ h₃
  have hm := mpr_interferer_stationary_marginals lam₂ lam₃ q q D hD₂ hD₃ h₂ h₃ π hπ
  obtain ⟨hb₂, hb₃, hπ₂, hπ₃⟩ := mpr_interferer_scalar_marks lam₂ lam₃ q q h₂ h₃ π hm.1 hm.2
  have hdet : servicePairDet (fun b => (D b).toReal) = (1 - (γ : ℝ)) * q * (1 - (q : ℝ)) :=
    mpr_mixed_service_marks_det γ q
  have hdet₀ : 0 ≤ (1 : ℝ) * servicePairDet (fun b => (D b).toReal) := by
    rw [one_mul, hdet]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr γ.2.2) q.2.1) (sub_nonneg.mpr q.2.2)
  have hcov := mpr_interferer_stationary_last_mark lam₂ lam₃ D 1 hdet₀ π hlim
  rw [hdet, hb₂, hb₃, hπ₂, hπ₃] at hcov
  simp only [one_mul] at hcov
  have hCov' : (1 - (γ : ℝ)) * q * (1 - (q : ℝ)) *
      ((1 - (lam₂ : ℝ)) * mprGeoGeoMass lam₂ q 1) * ((1 - (lam₃ : ℝ)) * mprGeoGeoMass lam₃ q 1) ≤
      mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) -
        ((lam₂ : ℝ) / q) * ((lam₃ : ℝ) / q) := by convert hcov using 1 <;> ring
  have hcoef (a : I) (ha : (a : ℝ) < q) :
      (1 - (a : ℝ)) * mprGeoGeoMass a q 1 = (a : ℝ) * (q - (a : ℝ)) / (q : ℝ)^2 := by
    have hbal := mpr_geo_balance_at_one a q ha
    field_simp [ne_of_gt hq₀] at hbal ⊢
    linarith
  rw [hcoef lam₂ h₂, hcoef lam₃ h₃] at hCov'
  refine ⟨π, hπ, hb₂, hb₃, ?_⟩
  have hR : ((lam₂ : ℝ) / q) * ((lam₃ : ℝ) / q) = (lam₂ : ℝ) * lam₃ / (q : ℝ)^2 := by
    rw [div_mul_div_comm, pow_two]
  rw [hR] at hCov'
  convert hCov' using 1 <;> field_simp [ne_of_gt hq₀] <;> ring

/-- The actual Channel B pair has the exact negative covariance bound of
Theorem 2, at arbitrary positive subcritical interferer loads. -/
theorem channelB_actual_stationary_gap (q p₂ p₃ lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hq : (q : ℝ) ≤ 1/2)
    (hp₂ : 0 < (p₂ : ℝ)) (hp₃ : 0 < (p₃ : ℝ))
    (hl₂ : 0 < (lam₂ : ℝ)) (hl₃ : 0 < (lam₃ : ℝ))
    (h₂ : (lam₂ : ℝ) < p₂ * q) (h₃ : (lam₃ : ℝ) < p₃ * q) :
    let D := mprNegativeServiceMarks p₂ p₃ q hq
    ∃ π : PMF (ℕ × ℕ),
      π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      (∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal) atTop (𝓝 (π z).toReal)) ∧
      mprExpectation π (fun z => mprBusyTest z.1) = (lam₂ : ℝ) / (p₂ * q) ∧
      mprExpectation π (fun z => mprBusyTest z.2) = (lam₃ : ℝ) / (p₃ * q) ∧
      mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) -
          (lam₂ : ℝ) * lam₃ / (p₂ * p₃ * (q : ℝ)^2) ≤
        -((lam₂ : ℝ) * (p₂ * q - (lam₂ : ℝ)) * lam₃ * (p₃ * q - (lam₃ : ℝ)) /
          (p₂ * p₃ * (q : ℝ)^2)) := by
  intro D
  let s₂ := mprServiceProbability p₂ q
  let s₃ := mprServiceProbability p₃ q
  have hD₂ : D.map Prod.fst = mprBernoulli s₂ := mpr_negative_marks_fst p₂ p₃ q hq
  have hD₃ : D.map Prod.snd = mprBernoulli s₃ := mpr_negative_marks_snd p₂ p₃ q hq
  obtain ⟨π, hπ, hlim⟩ := mpr_interferer_subcritical_limit lam₂ lam₃ s₂ s₃ D hD₂ hD₃ h₂ h₃
  have hm := mpr_interferer_stationary_marginals lam₂ lam₃ s₂ s₃ D hD₂ hD₃ h₂ h₃ π hπ
  obtain ⟨hb₂, hb₃, hπ₂, hπ₃⟩ := mpr_interferer_scalar_marks lam₂ lam₃ s₂ s₃ h₂ h₃ π hm.1 hm.2
  have hdet : servicePairDet (fun b => (D b).toReal) = -((p₂ : ℝ) * p₃ * (q : ℝ)^2) :=
    mpr_negative_marks_det p₂ p₃ q hq
  have hdet₀ : 0 ≤ (-1 : ℝ) * servicePairDet (fun b => (D b).toReal) := by
    rw [hdet, neg_one_mul, neg_neg]
    exact mul_nonneg (mul_nonneg p₂.2.1 p₃.2.1) (sq_nonneg _)
  have hcov := mpr_interferer_stationary_last_mark lam₂ lam₃ D (-1) hdet₀ π hlim
  rw [hdet, hb₂, hb₃, hπ₂, hπ₃] at hcov
  have hc : mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) -
      ((lam₂ : ℝ) / s₂) * ((lam₃ : ℝ) / s₃) ≤
      -((p₂ : ℝ) * p₃ * (q : ℝ)^2) * ((1 - (lam₂ : ℝ)) * mprGeoGeoMass lam₂ s₂ 1) *
        ((1 - (lam₃ : ℝ)) * mprGeoGeoMass lam₃ s₃ 1) := by
    have hb := neg_le_neg hcov
    convert hb using 1 <;> ring
  have hbal₂ := mpr_geo_balance_at_one lam₂ s₂ h₂
  have hbal₃ := mpr_geo_balance_at_one lam₃ s₃ h₃
  obtain ⟨πA, _, _, _, _, hcA⟩ := channelA_actual_stationary_gap q (0 : I) p₂ p₃ lam₂ lam₃
    hq₀ (hq.trans_lt (by norm_num)) (by norm_num) hp₂ hp₃ hl₂ hl₃ h₂ h₃
  exact ⟨π, hπ, hlim, hb₂, hb₃, (theorem2_part2_stationary_ub hq₀ hq hp₂ hp₃ hl₂ h₂ hl₃ h₃
    _ _ hbal₂ hbal₃ hc hcA).1⟩

/-- The stationary busy-pair probabilities of the actual capture,
independent, and common-service kernels have the printed strict order. -/
theorem channelAIB_actual_stationary_busy_order (q p₂ p₃ lam₂ lam₃ : I)
    (hq₀ : 0 < (q : ℝ)) (hq : (q : ℝ) ≤ 1 / 2)
    (hp₂ : 0 < (p₂ : ℝ)) (hp₃ : 0 < (p₃ : ℝ))
    (hl₂ : 0 < (lam₂ : ℝ)) (hl₃ : 0 < (lam₃ : ℝ))
    (h₂ : (lam₂ : ℝ) < p₂ * q) (h₃ : (lam₃ : ℝ) < p₃ * q) :
    let DA := mprPositiveServiceMarks p₂ p₃ q
    let DI := mprIndependentPair (mprBernoulli (mprServiceProbability p₂ q))
      (mprBernoulli (mprServiceProbability p₃ q))
    let DB := mprNegativeServiceMarks p₂ p₃ q hq
    let StableLaw (D : PMF (Bool × Bool)) (π : PMF (ℕ × ℕ)) :=
      π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
        ∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n z).toReal) atTop (𝓝 (π z).toReal)
    let b (π : PMF (ℕ × ℕ)) := mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2)
    ∃ πA πI πB : PMF (ℕ × ℕ), StableLaw DA πA ∧ StableLaw DI πI ∧ StableLaw DB πB ∧
      b πI = (lam₂ : ℝ) * lam₃ / (p₂ * p₃ * (q : ℝ)^2) ∧
      b πB - b πI ≤ -((lam₂ : ℝ) * (p₂ * q - (lam₂ : ℝ)) * lam₃ * (p₃ * q - (lam₃ : ℝ)) /
        (p₂ * p₃ * (q : ℝ)^2)) ∧ b πB < b πI ∧ b πI < b πA := by
  intro DA DI DB StableLaw b
  have hq₁ : (q : ℝ) < 1 := hq.trans_lt (by norm_num)
  obtain ⟨πA, hπA, hLimA, _, _, hGapA⟩ := channelA_actual_stationary_gap q (0 : I) p₂ p₃ lam₂ lam₃
    hq₀ hq₁ (by norm_num) hp₂ hp₃ hl₂ hl₃ h₂ h₃
  obtain ⟨πB, hπB, hLimB, _, _, hGapB⟩ := channelB_actual_stationary_gap q p₂ p₃ lam₂ lam₃
    hq₀ hq hp₂ hp₃ hl₂ hl₃ h₂ h₃
  let s₂ := mprServiceProbability p₂ q
  let s₃ := mprServiceProbability p₃ q
  have hDI₂ : DI.map Prod.fst = mprBernoulli s₂ := mpr_independent_pair_fst _ _
  have hDI₃ : DI.map Prod.snd = mprBernoulli s₃ := mpr_independent_pair_snd _ _
  obtain ⟨πI, hπI, hLimI⟩ := mpr_interferer_subcritical_limit lam₂ lam₃ s₂ s₃ DI hDI₂ hDI₃ h₂ h₃
  have hProd : πI = mprIndependentPair (πI.map Prod.fst) (πI.map Prod.snd) :=
    mpr_interferer_independent_limit lam₂ lam₃ s₂ s₃ πI hLimI
  have hM := mpr_interferer_stationary_marginals lam₂ lam₃ s₂ s₃ DI hDI₂ hDI₃ h₂ h₃ πI hπI
  obtain ⟨hb₂, hb₃, _, _⟩ := mpr_interferer_scalar_marks lam₂ lam₃ s₂ s₃ h₂ h₃ πI hM.1 hM.2
  have hI : b πI = (lam₂ : ℝ) * lam₃ / (p₂ * p₃ * (q : ℝ)^2) := by
    calc
      _ = b (mprIndependentPair (πI.map Prod.fst) (πI.map Prod.snd)) := congrArg b hProd
      _ = mprExpectation (πI.map Prod.fst) mprBusyTest * mprExpectation (πI.map Prod.snd) mprBusyTest :=
        mpr_expectation_independent_product _ _ _ _ mpr_busy_unit mpr_busy_unit
      _ = ((lam₂ : ℝ) / s₂) * ((lam₃ : ℝ) / s₃) := by
        rw [mpr_expectation_map πI Prod.fst _ mpr_busy_unit, mpr_expectation_map πI Prod.snd _ mpr_busy_unit,
          hb₂, hb₃]
      _ = _ := by
        rw [div_mul_div_comm]
        change (lam₂ : ℝ) * lam₃ / ((p₂ : ℝ) * q * ((p₃ : ℝ) * q)) = _
        congr 1
        ring
  refine ⟨πA, πI, πB, ⟨hπA, hLimA⟩, ⟨hπI, hLimI⟩, ⟨hπB, hLimB⟩, hI, ?_, ?_, ?_⟩
  · rw [hI]
    exact hGapB
  · rw [hI]
    exact sub_neg.mp (hGapB.trans_lt (channelB_covariance_upper_neg q p₂ p₃ lam₂ lam₃
      hq₀ hp₂ hp₃ hl₂ hl₃ h₂ h₃))
  · rw [hI]
    exact sub_pos.mp ((channelA_covariance_lower_pos q p₂ p₃ lam₂ lam₃
      hq₀ hq₁ hp₂ hp₃ hl₂ hl₃ h₂ h₃).trans_le hGapA)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_interferer_stationary_busy_rates, ``channelA_actual_stationary_gap,
      ``channelA_covariance_lower_pos, ``channelB_covariance_upper_neg, ``channelA_actual_persistent_offer_gap,
      ``channelA_actual_persistent_stable, ``mpr_mixed_service_stationary_gap,
      ``channelB_actual_stationary_gap, ``channelAIB_actual_stationary_busy_order] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
