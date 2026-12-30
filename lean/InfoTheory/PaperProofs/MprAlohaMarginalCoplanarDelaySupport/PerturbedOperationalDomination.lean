import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PerturbedCoreService
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelABStationarySeparation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PerturbedChannelRealization
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSubnetworkProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIActualRegion
import Lean.Util.CollectAxioms

/-! Lifting the autonomous comparator to the perturbed N-user network. -/

open Set Finset Filter MeasureTheory unitInterval
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_scaled_core_decode_monotone :
    ∀ w : MprScaledCoreMark, ∀ ⦃S T : Finset (Fin 3)⦄, S ⊆ T →
      mprScaledCoreDecode w T ∩ S ⊆ mprScaledCoreDecode w S := by
  intro w S T hST i hi
  obtain ⟨hiT, hiS⟩ := Finset.mem_inter.mp hi
  have hT := (Finset.mem_filter.mp hiT).2
  apply Finset.mem_filter.mpr
  refine ⟨hiS, ?_⟩
  by_cases hi₀ : i = 0
  · have hCard := Finset.card_le_card hST
    have hPos := Finset.card_pos.mpr ⟨i, hiS⟩
    by_cases hTCard : T.card = 1
    · have hSCard : S.card = 1 := by omega
      simpa [hi₀, hSCard, hTCard] using hT
    · have hBoth : w.1 = true ∧ w.2.1 = true := by simpa [hi₀, hTCard] using hT
      by_cases hSCard : S.card = 1
      · simpa [hi₀, hSCard] using hBoth.1
      · simpa [hi₀, hSCard] using hBoth
  · simpa [hi₀] using hT

/-- The actual three-user comparator is stable at persistent access below
the mixed-covariance offered-service lower bound. -/
theorem mpr_scaled_core_actual_stable (γ τ ε q : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput) (lam : Fin 3 → I)
    (h₂₀ : 0 < (lam 1 : ℝ)) (h₂ : (lam 1 : ℝ) < q)
    (h₃₀ : 0 < (lam 2 : ℝ)) (h₃ : (lam 2 : ℝ) < q)
    (hLoad : (lam 0 : ℝ) < (τ : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
      ((1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q) +
        (1 - (γ : ℝ)) * ((1 - (q : ℝ)) / (q : ℝ)^3) * lam 1 * (q - (lam 1 : ℝ)) *
          lam 2 * (q - (lam 2 : ℝ))))) :
    mprStableAt (mprMixedThresholdChannel (mprScaledCoreThreshold τ ε q)
      (mpr_scaled_core_threshold_monotone τ ε q) 1 2 γ)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
  let P := mprScaledCoreMarks γ τ ε q
  let p : Fin 3 → I := fun _ => 1
  let e₂ (w : MprScaledCoreMark) := w.2.2.1
  let e₃ (w : MprScaledCoreMark) := w.2.2.2
  let decode := mprScaledCoreDecode
  let hSub : ∀ w S, decode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  let C := mprChannelOfMarks P decode hSub
  let C₀ := channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  have hC : mprMixedThresholdChannel (mprScaledCoreThreshold τ ε q)
      (mpr_scaled_core_threshold_monotone τ ε q) 1 2 γ = C := mpr_scaled_core_channel_marked γ τ ε q
  have hOne : mprBernoulli (1 : I) = PMF.pure true := by
    ext b
    cases b <;> norm_num [mpr_bernoulli_apply, PMF.pure_apply]
  have hD : mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃ =
      mprMixedServiceMarks γ q := by
    rw [mpr_mark_interferer_law _ _ _ _ _ (by decide), ← mpr_scaled_core_service_marks γ τ ε q]
    change P.bind (fun w => (mprIndependentPair (mprBernoulli 1) (mprBernoulli 1)).map
      (fun b => (b.1 && e₂ w, b.2 && e₃ w))) = _
    rw [hOne]
    have hPair : mprIndependentPair (PMF.pure true) (PMF.pure true) = PMF.pure (true,true) := by
      simp [mprIndependentPair, PMF.pure_map, PMF.pure_bind]
    simp only [hPair, PMF.pure_map, Bool.true_and]
    rfl
  have hC₀ : ∀ S, C₀.marginal S 0 = if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0 :=
    channelA_marginal_first q ε
  have hMarg (S : Finset (Fin 3)) : C.marginal S 0 = (τ : ℝ) * C₀.marginal S 0 := by
    rw [← hC, hC₀]
    by_cases h : (0 : Fin 3) ∈ S
    · have hEq := (mpr_mixed_threshold_same_marginals (mprScaledCoreThreshold τ ε q)
        (mpr_scaled_core_threshold_monotone τ ε q) 1 2 γ).2.2 S 0
      rw [← hEq, mpr_independent_threshold_marginal _ _ S 0 h]
      by_cases hCard : S.card = 1 <;> simp [mprScaledCoreThreshold, h, hCard, Set.Icc.coe_mul]
    · simp [h, MprChannel.marginal_eq_zero_of_not_mem]
  obtain ⟨π, hπ, hb₂, hb₃, hCov⟩ := mpr_mixed_service_stationary_gap γ q (lam 1) (lam 2) hq₀ h₂ h₃
  rw [hC]
  apply mpr_marked_channel_stable_of_strict_offer P decode hSub e₂ e₃
    (fun _ _ => by simp [Finset.mem_filter, decode, mprScaledCoreDecode, e₂])
    (fun _ _ => by simp [Finset.mem_filter, decode, mprScaledCoreDecode, e₃])
    mpr_scaled_core_decode_monotone hLoynes lam p q q
    h₂₀ (h₂.trans_le q.2.2) h₃₀ (h₃.trans_le q.2.2) hq₀ hq₁ hq₀ hq₁ π
  · rw [hD, mpr_mixed_service_marks_fst]
  · rw [hD, mpr_mixed_service_marks_snd]
  · rw [hD]
    exact hπ
  · change (lam 0 : ℝ) < mprExpectation π (fun z => mprExpectation
      (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
        C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0))
    simp_rw [hMarg, mpr_expectation_mul_left]
    rw [mpr_first_user_offered_pair C₀ ε hC₀ p π]
    simp only [p, show ((1 : I) : ℝ) = 1 from rfl, one_mul]
    change (lam 0 : ℝ) < (τ : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
      (1 - mprExpectation π (fun z => mprBusyTest z.1) - mprExpectation π (fun z => mprBusyTest z.2) +
        mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2)))
    rw [hb₂, hb₃]
    apply hLoad.trans_le
    apply mul_le_mul_of_nonneg_left _ τ.2.1
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ε.2.2)
    have hMul : ((lam 1 : ℝ) / q) * ((lam 2 : ℝ) / q) = (lam 1 : ℝ) * lam 2 / (q : ℝ)^2 := by
      rw [div_mul_div_comm, pow_two]
    have hExpand : (1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q) =
        1 - (lam 1 : ℝ) / q - (lam 2 : ℝ) / q + ((lam 1 : ℝ) / q) * ((lam 2 : ℝ) / q) := by ring
    rw [hExpand, hMul]
    linarith only [hCov]

def mprCoreEmbedding {N : ℕ} (hN : 3 ≤ N) : Fin 3 ↪ Fin N where
  toFun i := ⟨i.val, i.isLt.trans_le hN⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin N => k.val) h

/-- The core receives according to the restricted busy set. Each other
queue uses its constant service threshold. -/
def mprLiftCoreThreshold {N : ℕ} (hN : 3 ≤ N) (τ ε q s : I)
    (S : Finset (Fin N)) (i : Fin N) : I :=
  if hi : i.val < 3 then mprScaledCoreThreshold τ ε q (mprRestrictPacketSet (mprCoreEmbedding hN) S) ⟨i.val, hi⟩
  else s

theorem mpr_lift_core_threshold_restrict {N : ℕ} (hN : 3 ≤ N) (τ ε q s : I)
    (S : Finset (Fin N)) (i : Fin 3) :
    mprLiftCoreThreshold hN τ ε q s S (mprCoreEmbedding hN i) =
      mprScaledCoreThreshold τ ε q (mprRestrictPacketSet (mprCoreEmbedding hN) S) i := by
  have hi : (mprCoreEmbedding hN i).val < 3 := i.isLt
  simp only [mprLiftCoreThreshold, dite_eq_left hi] <;> rfl

theorem mpr_lift_core_threshold_monotone {N : ℕ} (hN : 3 ≤ N) (τ ε q s : I) :
    ∀ S T, S ⊆ T → ∀ i ∈ S, mprLiftCoreThreshold hN τ ε q s T i ≤ mprLiftCoreThreshold hN τ ε q s S i := by
  intro S T hST i hi
  by_cases hc : i.val < 3
  · have hMem : (⟨i.val, hc⟩ : Fin 3) ∈ mprRestrictPacketSet (mprCoreEmbedding hN) S := by
      rw [mpr_mem_restrict_packet_set]
      exact hi
    simp only [mprLiftCoreThreshold, dif_pos hc]
    exact mpr_scaled_core_threshold_monotone τ ε q _ _ (fun k hk =>
      (mpr_mem_restrict_packet_set _ _ _).mpr (hST ((mpr_mem_restrict_packet_set _ _ _).mp hk))) _ hMem
  · simp [mprLiftCoreThreshold, hc]

private theorem mpr_scale_lift_core_threshold {N : ℕ} (hN : 3 ≤ N) (β τ ε q s : I)
    (S : Finset (Fin N)) (i : Fin N) :
    mprScaleFirstThreshold β (mprLiftCoreThreshold hN τ ε q s) S i =
      mprLiftCoreThreshold hN (β * τ) ε q s S i := by
  by_cases h₀ : i.val = 0
  · have hLow : i.val < 3 := by omega
    have hCore : (⟨i.val, hLow⟩ : Fin 3) = 0 := Fin.ext h₀
    by_cases hCard : (mprRestrictPacketSet (mprCoreEmbedding hN) S).card = 1 <;>
      simp only [mprScaleFirstThreshold, ite_eq_left h₀, mprLiftCoreThreshold, dite_eq_left hLow,
        mprScaledCoreThreshold, hCore, ite_eq_left rfl, hCard, if_true, if_false, mul_assoc]
  · by_cases hLow : i.val < 3
    · have hCore : (⟨i.val, hLow⟩ : Fin 3) ≠ 0 := fun h => h₀ (congrArg Fin.val h)
      simp only [mprScaleFirstThreshold, if_neg h₀, mprLiftCoreThreshold, dif_pos hLow,
        mprScaledCoreThreshold, if_neg hCore]
    · simp only [mprScaleFirstThreshold, if_neg h₀, mprLiftCoreThreshold, dif_neg hLow]

private theorem mpr_scale_first_threshold_le {N : ℕ} (β : I)
    (p q : Finset (Fin N) → Fin N → I) (S : Finset (Fin N)) (i : Fin N) (h : p S i ≤ q S i) :
    mprScaleFirstThreshold β p S i ≤ mprScaleFirstThreshold β q S i := by
  by_cases h₀ : i.val = 0
  · simp only [mprScaleFirstThreshold, if_pos h₀]
    exact Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left h β.2.1)
  · simpa only [mprScaleFirstThreshold, if_neg h₀] using h

private theorem mpr_scaled_first_threshold_le_unscaled {N : ℕ} (β : I)
    (p : Finset (Fin N) → Fin N → I) (S : Finset (Fin N)) (i : Fin N) :
    mprScaleFirstThreshold β p S i ≤ p S i := by
  by_cases h₀ : i.val = 0
  · simpa only [mprScaleFirstThreshold, if_pos h₀] using (unitInterval.mul_le_right : β * p S i ≤ p S i)
  · simp only [mprScaleFirstThreshold, if_neg h₀, le_rfl]

private theorem mpr_perturbed_nonfirst_threshold_le {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : I) (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) (h₀ : i.val ≠ 0) :
    mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i ≤ (q : ℝ) := by
  by_cases hOrd : i.val = 1 ∨ i.val = 2
  · exact (mpr_perturbed_profile_ordinary_bounds hN q ε δ₁ δ₂ δ₃ δ₄
      q.2.1 δ₁.2 δ₂.2 δ₄.2 S i hi hOrd).2
  · have hfirst : i ≠ (⟨0, by omega⟩ : Fin N) := fun h => h₀ (congrArg Fin.val h)
    have hOther : ¬ (i = (⟨1, by omega⟩ : Fin N) ∨ i = (⟨2, by omega⟩ : Fin N)) :=
      fun h => hOrd (h.imp (congrArg Fin.val) (congrArg Fin.val))
    simp only [mprPerturbedProfile, hi, not_true_eq_false, if_false, if_neg hfirst, if_neg hOther]
    exact mul_le_of_le_one_right q.2.1
      (pow_le_one₀ (sub_nonneg.mpr δ₄.2.2) (sub_le_self _ δ₄.2.1))

private abbrev MprLiftCoreMark (N : ℕ) := MprScaledCoreMark × (Fin N → Bool)

private def mprLiftCoreObserve {N : ℕ} (hN : 3 ≤ N) (τ ε q s : I) (U : Fin N → I) : MprLiftCoreMark N :=
  (mprScaledCoreObserve τ ε q (U ∘ mprCoreEmbedding hN), fun i => mprThresholdSuccessBit s (U i))

private theorem mpr_lift_core_observe_measurable {N : ℕ} (hN : 3 ≤ N) (τ ε q s : I) :
    Measurable (mprLiftCoreObserve hN τ ε q s) :=
  ((mpr_scaled_core_observe_measurable τ ε q).comp
    (Measurable.of_eval (fun i => measurable_pi_apply (mprCoreEmbedding hN i)))).prodMk
      (Measurable.of_eval (fun i => (mpr_threshold_success_bit_measurable s).comp (measurable_pi_apply i)))

private def mprLiftCoreDecode {N : ℕ} (hN : 3 ≤ N) (w : MprLiftCoreMark N)
    (S : Finset (Fin N)) : Finset (Fin N) :=
  S.filter fun i => if hi : i.val < 3 then
    (⟨i.val, hi⟩ : Fin 3) ∈ mprScaledCoreDecode w.1 (mprRestrictPacketSet (mprCoreEmbedding hN) S)
    else w.2 i = true

private theorem mpr_lift_core_decode_observe {N : ℕ} (hN : 3 ≤ N) (τ ε q s : I)
    (U : Fin N → I) (S : Finset (Fin N)) :
    S.filter (fun i => U i ≤ mprLiftCoreThreshold hN τ ε q s S i) =
      mprLiftCoreDecode hN (mprLiftCoreObserve hN τ ε q s U) S := by
  ext i
  unfold mprLiftCoreDecode
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases hi : i.val < 3
  · have hIndex : mprCoreEmbedding hN (⟨i.val, hi⟩ : Fin 3) = i := Fin.ext rfl
    simp only [mprLiftCoreThreshold, dite_eq_left hi, mprLiftCoreObserve]
    rw [← mpr_scaled_core_decode_observe τ ε q (U ∘ mprCoreEmbedding hN)
      (mprRestrictPacketSet (mprCoreEmbedding hN) S)]
    simp only [Finset.mem_filter, mpr_mem_restrict_packet_set, Function.comp_apply, hIndex]
    tauto
  · simp only [mprLiftCoreThreshold, dite_eq_right hi, mprLiftCoreObserve, mprThresholdSuccessBit]
    exact and_congr_right fun _ => ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

private theorem mpr_lift_core_channel_marked {N : ℕ} (hN : 3 ≤ N) (γ τ ε q s : I) :
    mprMixedThresholdChannel (mprLiftCoreThreshold hN τ ε q s) (mpr_lift_core_threshold_monotone hN τ ε q s)
      (mprCoreEmbedding hN 1) (mprCoreEmbedding hN 2) γ =
      mprChannelOfMarks (mprMixedThresholdObserve (mprCoreEmbedding hN 1) (mprCoreEmbedding hN 2) γ
        (mprLiftCoreObserve hN τ ε q s) (mpr_lift_core_observe_measurable hN τ ε q s))
        (mprLiftCoreDecode hN) (fun _ _ => Finset.filter_subset _ _) :=
  mpr_mixed_threshold_channel_eq_observe _ _ _ _ _ _ _ _ _ (mpr_lift_core_decode_observe hN τ ε q s)

/-- The lifted comparator is stable when the autonomous core is stable and
each extra queue has subcritical exogenous service. -/
theorem mpr_lift_mixed_core_actual_stable {N : ℕ} (hN : 3 ≤ N) (γ τ ε q s : I) (lam : Fin N → I)
    (hCore : mprStableAt (mprMixedThresholdChannel (mprScaledCoreThreshold τ ε q)
      (mpr_scaled_core_threshold_monotone τ ε q) 1 2 γ)
      (mprProductArrivals (fun i => (mprBernoulli (lam (mprCoreEmbedding hN i))).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩))
    (hExtra : ∀ i, 3 ≤ i.val → (lam i : ℝ) < s) :
    mprStableAt (mprMixedThresholdChannel (mprLiftCoreThreshold hN τ ε q s)
      (mpr_lift_core_threshold_monotone hN τ ε q s) (mprCoreEmbedding hN 1) (mprCoreEmbedding hN 2) γ)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
  let f := mprCoreEmbedding hN
  let F := mprRestrictPacketSet f
  let L := mprLiftCoreThreshold hN τ ε q s
  let hL := mpr_lift_core_threshold_monotone hN τ ε q s
  let T := mprScaledCoreThreshold τ ε q
  let hT := mpr_scaled_core_threshold_monotone τ ε q
  let C := mprMixedThresholdChannel L hL (f 1) (f 2) γ
  let C₀ := mprMixedThresholdChannel T hT 1 2 γ
  let A (i : Fin N) := (mprBernoulli (lam i)).map Bool.toNat
  let p : Fin N → ℝ := fun _ => 1
  let hp (i : Fin N) : p i ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hSelf (S U : Finset (Fin N)) (hSU : S ⊆ U) : Nonempty (MonotoneOneStepCoupling C C U S) :=
    mpr_mixed_threshold_cross_coupling L L hL hL (f 1) (f 2) γ U S (hL S U hSU)
  apply mpr_network_stable_of_coordinate_tails C hSelf (mprProductArrivals A) p hp
  intro k δ hδ
  by_cases hk : k.val < 3
  · let i : Fin 3 := ⟨k.val, hk⟩
    have hik : f i = k := Fin.ext rfl
    have hRx (S : Finset (Fin N)) : (mprReceptionPMF C S).map F = mprReceptionPMF C₀ (F S) :=
      mpr_mixed_threshold_reception_restrict f F (mpr_mem_restrict_packet_set f) L T hL hT 1 2 γ S
        (fun i _ => mpr_lift_core_threshold_restrict hN τ ε q s S i)
    have hK := mpr_queue_kernel_restrict_product f C C₀ p hp A hRx
    have hIter := mpr_queue_iterate_restrict f C C₀ p hp (mprProductArrivals A) (mprProductArrivals (A ∘ f)) hK
    let W := mprQueueIterate C₀ (mprProductArrivals (A ∘ f)) (p ∘ f) (fun i => hp (f i))
    obtain ⟨π, hπ⟩ := hCore
    obtain ⟨b, hb⟩ := mpr_pmf_nat_tail_of_pointwise W π hπ (fun Q => Q i) δ hδ
    have hMeas : Measurable (fun Q : Fin N → ℕ => Q ∘ f) :=
      Measurable.of_eval (fun i => measurable_pi_apply (f i))
    refine ⟨b, ?_⟩
    filter_upwards [hb] with n hn
    change (mprQueueIterate C₀ (mprProductArrivals (A ∘ f)) (p ∘ f) (fun i => hp (f i)) n).toMeasure.real
      {Q | b < Q i} ≤ δ at hn
    rw [← hIter n, ← PMF.toMeasure_map _ _ hMeas, measureReal_def,
      Measure.map_apply hMeas MeasurableSet.of_discrete] at hn
    simpa only [Set.preimage_setOf_eq, Function.comp_apply, hik, measureReal_def] using hn
  · let M := mprLiftCoreObserve hN τ ε q s
    let hM := mpr_lift_core_observe_measurable hN τ ε q s
    let P := mprMixedThresholdObserve (f 1) (f 2) γ M hM
    let eₖ (w : MprLiftCoreMark N) := w.2 k
    let e₁ (w : MprLiftCoreMark N) := w.1.2.2.1
    have hSmall : (f 1).val < 3 := (1 : Fin 3).isLt
    have hij : k ≠ f 1 := fun h => hk (h.symm ▸ hSmall)
    have hE : P.map eₖ = mprBernoulli s := by
      change (mprMixedThresholdObserve (f 1) (f 2) γ M hM).map eₖ = _
      rw [mpr_mixed_threshold_observe_map _ _ _ _ _ _ Measurable.of_discrete]
      exact mpr_mixed_threshold_observe_bit (f 1) (f 2) k γ s
    have hₖ (w : MprLiftCoreMark N) (S : Finset (Fin N)) :
        k ∈ mprLiftCoreDecode hN w S ↔ k ∈ S ∧ eₖ w = true := by
      simp [Finset.mem_filter, mprLiftCoreDecode, hk, eₖ]
    have h₁ (w : MprLiftCoreMark N) (S : Finset (Fin N)) :
        f 1 ∈ mprLiftCoreDecode hN w S ↔ f 1 ∈ S ∧ e₁ w = true := by
      have hIndex : (⟨(f 1).val, hSmall⟩ : Fin 3) = 1 := Fin.ext rfl
      simp [Finset.mem_filter, mprLiftCoreDecode, hSmall, hIndex, mprScaledCoreDecode, e₁] <;> tauto
    have hC : C = mprChannelOfMarks P (mprLiftCoreDecode hN) (fun _ _ => Finset.filter_subset _ _) :=
      mpr_lift_core_channel_marked hN γ τ ε q s
    rw [hC]
    exact mpr_persistent_marked_coordinate_tail P (mprLiftCoreDecode hN) (fun _ _ => Finset.filter_subset _ _)
      k (f 1) hij eₖ e₁ hₖ h₁ lam s hE (hExtra k (by omega)) δ hδ

theorem mpr_restrict_core_card_singleton {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N))
    (h₀ : mprCoreEmbedding hN 0 ∈ S) :
    (mprRestrictPacketSet (mprCoreEmbedding hN) S).card = 1 ↔
      (S.filter (fun i => i.val = 1 ∨ i.val = 2)).card = 0 := by
  classical
  let f := mprCoreEmbedding hN
  let T := mprRestrictPacketSet f S
  have hT₀ : (0 : Fin 3) ∈ T := (mpr_mem_restrict_packet_set _ _ _).mpr h₀
  constructor
  · intro hCard
    change T.card = 1 at hCard
    have hSingle : T = {0} := by
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hCard
      have hMem : (0 : Fin 3) ∈ ({k} : Finset (Fin 3)) := hk ▸ hT₀
      have hEq := Finset.mem_singleton.mp hMem
      simpa only [← hEq] using hk
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hS, hOrd⟩ := Finset.mem_filter.mp hk
    have hIn (i : Fin 3) (hEq : f i = k) : i ∈ T :=
      (mpr_mem_restrict_packet_set _ _ _).mpr (hEq.symm ▸ hS)
    rcases hOrd with h1 | h2
    · have := hIn 1 (Fin.ext h1.symm)
      simpa [hSingle] using this
    · have := hIn 2 (Fin.ext h2.symm)
      simpa [hSingle] using this
  · intro hCard
    have hEmpty := Finset.card_eq_zero.mp hCard
    have hNo (i : Fin 3) (hi : i.val = 1 ∨ i.val = 2) : i ∉ T := by
      intro h
      have hmem : f i ∈ S.filter (fun k => k.val = 1 ∨ k.val = 2) :=
        Finset.mem_filter.mpr ⟨(mpr_mem_restrict_packet_set _ _ _).mp h, hi⟩
      simpa [hEmpty] using hmem
    have hSingle : T = {0} := by
      ext i
      fin_cases i
      · simp [hT₀]
      · simp [hNo 1 (by decide)]
      · simp [hNo 2 (by decide)]
    change T.card = 1
    simp [hSingle]

/-- The saturated lower thresholds and the unthinned upper thresholds
bracket the published perturbed profile on every active user. -/
theorem mpr_perturbed_operational_threshold_bounds {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : I) (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S i, (p S i : ℝ) = mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i) :
    let τ : I := (unitInterval.symm δ₄) ^ (N - 3)
    let qL : I := q * unitInterval.symm δ₁ * unitInterval.symm δ₂ * τ
    let εL : I := ε * unitInterval.symm δ₃
    let sL : I := q * (unitInterval.symm δ₄) ^ (N - 1)
    let lower := mprLiftCoreThreshold hN τ εL qL sL
    let upper := mprLiftCoreThreshold hN 1 ε q 1
    ∀ S i, i ∈ S → lower S i ≤ p S i ∧ p S i ≤ upper S i := by
  intro τ qL εL sL lower upper S i hi
  change (lower S i : ℝ) ≤ (p S i : ℝ) ∧ (p S i : ℝ) ≤ (upper S i : ℝ)
  by_cases hZero : i.val = 0
  · have hEq : i = mprCoreEmbedding hN 0 := Fin.ext hZero
    subst i
    have hCard := mpr_restrict_core_card_singleton hN S hi
    have hBound := mpr_perturbed_profile_first_bounds hN (q : ℝ) ε δ₁ δ₂ δ₃ δ₄ ε.2.1 δ₃.2 δ₄.2 S hi
    dsimp only at hBound
    rw [hp]
    simp only [lower, upper, mpr_lift_core_threshold_restrict, mprScaledCoreThreshold, hCard]
    rw [show mprCoreEmbedding hN 0 = (⟨0, by omega⟩ : Fin N) from Fin.ext rfl]
    by_cases hK : (S.filter (fun j => j.val = 1 ∨ j.val = 2)).card = 0
    · simpa [τ, hK, unitInterval.coe_symm_eq] using hBound
    · simpa [τ, εL, hK, unitInterval.coe_symm_eq, mul_comm, mul_assoc, mul_left_comm] using hBound
  · by_cases hSmall : i.val < 3
    · have hOrd : i.val = 1 ∨ i.val = 2 := by omega
      have hNot : (⟨i.val, hSmall⟩ : Fin 3) ≠ 0 := fun h => hZero (congrArg Fin.val h)
      rw [hp]
      simp only [lower, upper, mprLiftCoreThreshold, dif_pos hSmall, mprScaledCoreThreshold, ite_eq_right hNot]
      simpa [qL, τ, unitInterval.coe_symm_eq] using
        mpr_perturbed_profile_ordinary_bounds hN (q : ℝ) ε δ₁ δ₂ δ₃ δ₄ q.2.1 δ₁.2 δ₂.2 δ₄.2 S i hi hOrd
    · have hHigh : 3 ≤ i.val := by omega
      simp only [lower, upper, mprLiftCoreThreshold, dif_neg hSmall]
      refine ⟨?_, (p S i).2.2⟩
      rw [hp]
      simpa [sL, unitInterval.coe_symm_eq] using
        mpr_perturbed_profile_extra_lower hN (q : ℝ) ε δ₁ δ₂ δ₃ δ₄ q.2.1 δ₄.2 S i hi hHigh

/-- The pointwise threshold bounds transfer actual fixed-control and
closed-union stability on the common arrival model. -/
theorem mpr_perturbed_regular_region_comparisons {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ γ : I) (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (hProfile : ∀ S i, (p S i : ℝ) = mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i)
    (A : (Fin N → ℝ) → PMF (Fin N → ℕ)) :
    let τ : I := (unitInterval.symm δ₄) ^ (N - 3)
    let qL : I := q * unitInterval.symm δ₁ * unitInterval.symm δ₂ * τ
    let εL : I := ε * unitInterval.symm δ₃
    let sL : I := q * (unitInterval.symm δ₄) ^ (N - 1)
    let i := mprCoreEmbedding hN 1
    let j := mprCoreEmbedding hN 2
    let C := mprMixedThresholdChannel p hp i j γ
    let J := mprIndependentThresholdChannel p hp
    let L := mprMixedThresholdChannel (mprLiftCoreThreshold hN τ εL qL sL)
      (mpr_lift_core_threshold_monotone hN τ εL qL sL) i j γ
    let H := mprIndependentThresholdChannel (mprLiftCoreThreshold hN 1 ε q 1)
      (mpr_lift_core_threshold_monotone hN 1 ε q 1)
    (∀ c, mprFixedRegion L A c ⊆ mprFixedRegion C A c ∧
      mprFixedRegion J A c ⊆ mprFixedRegion H A c) ∧
    mprUnionRegion L A ⊆ mprUnionRegion C A ∧ mprUnionRegion J A ⊆ mprUnionRegion H A := by
  intro τ qL εL sL i j C J L H
  let lower := mprLiftCoreThreshold hN τ εL qL sL
  let upper := mprLiftCoreThreshold hN 1 ε q 1
  have hLow := mpr_lift_core_threshold_monotone hN τ εL qL sL
  have hUp := mpr_lift_core_threshold_monotone hN 1 ε q 1
  have hb (S : Finset (Fin N)) (k : Fin N) (hk : k ∈ S) : lower S k ≤ p S k ∧ p S k ≤ upper S k :=
    mpr_perturbed_operational_threshold_bounds hN q ε δ₁ δ₂ δ₃ δ₄ p hProfile S k hk
  have hCL (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling L C T S) :=
    mpr_mixed_threshold_cross_coupling lower p hLow hp i j γ T S
      (fun k hk => (hb T k (hST hk)).1.trans (hp S T hST k hk))
  have hCC (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling C C T S) :=
    mpr_mixed_threshold_cross_coupling p p hp hp i j γ T S (hp S T hST)
  have hJH (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling J H T S) :=
    mpr_independent_threshold_cross_coupling p upper hp hUp T S
      (fun k hk => (hb T k (hST hk)).2.trans (hUp S T hST k hk))
  have hHH (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling H H T S) :=
    mpr_independent_threshold_cross_coupling upper upper hUp hUp T S (hUp S T hST)
  have hL := mpr_network_regions_of_ordered_invariant L C hCL hCC A
  have hH := mpr_network_regions_of_ordered_invariant J H hJH hHH A
  exact ⟨fun c => ⟨hL.1 c, hH.1 c⟩, hL.2, hH.2⟩

/-- An operationally stable perturbed independent network has a core rate
vector in the exact original Channel I upper region. -/
theorem mpr_perturbed_independent_region_upper {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput) (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (hProfile : ∀ S i, (p S i : ℝ) = mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i) :
    Set.MapsTo (fun lam : Fin N → ℝ => lam ∘ mprCoreEmbedding hN)
      (mprUnionRegion (mprIndependentThresholdChannel p hp) mprLiteralBernoulliRateFamily) (channelIStabSet q ε) := by
  let f := mprCoreEmbedding hN
  let U := mprLiftCoreThreshold hN 1 ε q 1
  let T := mprScaledCoreThreshold 1 ε q
  let hU := mpr_lift_core_threshold_monotone hN 1 ε q 1
  let hT := mpr_scaled_core_threshold_monotone 1 ε q
  have hUpper := (mpr_perturbed_regular_region_comparisons hN q ε δ₁ δ₂ δ₃ δ₄ 1 p hp hProfile
    mprLiteralBernoulliRateFamily).2.2
  have hRx (S : Finset (Fin N)) :
      (mprReceptionPMF (mprIndependentThresholdChannel U hU) S).map (mprRestrictPacketSet f) =
        mprReceptionPMF (mprIndependentThresholdChannel T hT) (mprRestrictPacketSet f S) :=
    mpr_independent_threshold_reception_restrict f (mprRestrictPacketSet f)
      (mpr_mem_restrict_packet_set f) U T hU hT S
      (fun i _ => mpr_lift_core_threshold_restrict hN 1 ε q 1 S i)
  have hArr (lam : Fin N → ℝ) : (mprLiteralBernoulliRateFamily lam).map (fun x => x ∘ f) =
      mprLiteralBernoulliRateFamily (lam ∘ f) :=
    mpr_product_arrivals_restrict f (fun i => if lam i = 1 then PMF.pure 1 else mprBernoulliRateArrival (lam i))
  have hProj := mpr_union_region_restrict f (mprIndependentThresholdChannel U hU)
    (mprIndependentThresholdChannel T hT) mprLiteralBernoulliRateFamily mprLiteralBernoulliRateFamily hArr hRx
  intro lam hLam
  have h := hProj (hUpper hLam)
  change lam ∘ f ∈ mprUnionRegion (mprIndependentThresholdChannel T hT) mprLiteralBernoulliRateFamily at h
  have hRegion : mprUnionRegion (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      mprLiteralBernoulliRateFamily = channelIStabSet q ε :=
    (channelI_actual_regions_at true q ε hq₀ hq₁ hε hLoynes).2
  rwa [show mprIndependentThresholdChannel T hT = channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2 from
    mpr_unthinned_core_eq_channelI q ε, hRegion] at h

/-- The all-N Appendix A witness separates the actual fixed and union
stability regions at a strictly positive arrival vector. With
`fullyPositive`, uniform first-user thinning preserves the witness and
gives positive probability to every feasible reception outcome. -/
theorem mpr_perturbed_actual_region_separation {N : ℕ} (hN : 3 ≤ N)
    (hLoynes : MprLoynesInvariantInput) (fullyPositive : Bool := false) :
    ∃ C J : MprChannel N, ∃ lam : Fin N → ℝ,
      (∀ i, 0 < lam i) ∧ C.FullStochDom ∧ J.FullStochDom ∧
      (∀ S i, C.marginal S i = J.marginal S i) ∧
      C.StrictlyPositiveMarginals ∧ J.StrictlyPositiveMarginals ∧
      (∀ ⦃S T⦄, S ⊂ T → ∀ i ∈ S, C.marginal T i < C.marginal S i ∧ J.marginal T i < J.marginal S i) ∧
      (∀ S R, (2 ≤ S.card ∨ fullyPositive = true) → R ⊆ S → 0 < C.q S R ∧ 0 < J.q S R) ∧
      lam ∈ mprFixedRegion C mprLiteralBernoulliRateFamily (fun _ => 1) ∧
      lam ∈ mprUnionRegion C mprLiteralBernoulliRateFamily ∧
      lam ∉ mprFixedRegion J mprLiteralBernoulliRateFamily (fun _ => 1) ∧
      lam ∉ mprUnionRegion J mprLiteralBernoulliRateFamily := by
  obtain ⟨d, hd₀, hd₁, hOrdLoad, hService⟩ := theorem1_part2_appendixA_separation.2.2.2 N hN
  let q : I := ⟨1 / 2, by norm_num⟩
  let ε : I := ⟨1 / 4, by norm_num⟩
  let δ : I := ⟨1 / 1000, by norm_num⟩
  let η₄ : I := ⟨d, hd₀.le, hd₁.le⟩
  let γ : I := ⟨1 / 100, by norm_num⟩
  let τ : I := (unitInterval.symm η₄) ^ (N - 3)
  let qL : I := q * unitInterval.symm δ * unitInterval.symm δ * τ
  let εL : I := ε * unitInterval.symm δ
  let sL : I := q * (unitInterval.symm η₄) ^ (N - 1)
  let f := mprCoreEmbedding hN
  have hsL : 0 < (sL : ℝ) := by
    simp only [sL, q, Set.Icc.coe_mul, Set.Icc.coe_pow, unitInterval.coe_symm_eq, η₄]
    exact mul_pos (by norm_num) (pow_pos (sub_pos.mpr hd₁) _)
  have hsLhalf : (sL : ℝ) / 2 < 1 := by linarith [sL.2.2]
  let L (i : Fin N) : I := if i.val = 0 then ⟨442 / 1000, by norm_num⟩
    else if i.val = 1 ∨ i.val = 2 then ⟨1 / 4, by norm_num⟩
    else ⟨(sL : ℝ) / 2, (div_pos hsL (by norm_num)).le, hsLhalf.le⟩
  let U : Fin 3 → I := L ∘ f
  let lam (i : Fin N) := (L i : ℝ)
  have hRates (i : Fin N) : 0 < lam i ∧ lam i < 1 := by
    by_cases h₀ : i.val = 0
    · norm_num [lam, L, h₀]
    · by_cases hOrd : i.val = 1 ∨ i.val = 2
      · norm_num [lam, L, h₀, hOrd]
      · simpa only [lam, L, ite_eq_right h₀, ite_eq_right hOrd] using ⟨div_pos hsL (by norm_num), hsLhalf⟩
  have hF₀ : (f (0 : Fin 3)).val = 0 := rfl
  have hF₁ : (f (1 : Fin 3)).val = 1 := rfl
  have hF₂ : (f (2 : Fin 3)).val = 2 := rfl
  have hU₀ : (U 0 : ℝ) = 442 / 1000 := by
    change (L (f 0) : ℝ) = _
    simp [L, hF₀]
  have hU₁ : (U 1 : ℝ) = 1 / 4 := by
    change (L (f 1) : ℝ) = _
    simp [L, hF₁]
  have hU₂ : (U 2 : ℝ) = 1 / 4 := by
    change (L (f 2) : ℝ) = _
    simp [L, hF₂]
  have hqL : (1 / 4 : ℝ) < qL := by
    simpa only [qL, q, δ, τ, η₄, Set.Icc.coe_mul, Set.Icc.coe_pow, unitInterval.coe_symm_eq] using hOrdLoad
  have hqL₁ : (qL : ℝ) < 1 := by
    have hle : qL ≤ q := unitInterval.mul_le_left.trans (unitInterval.mul_le_left.trans unitInterval.mul_le_left)
    change (qL : ℝ) ≤ (q : ℝ) at hle
    exact hle.trans_lt (by norm_num [q])
  have hOffer : (442 / 1000 : ℝ) < (τ : ℝ) * appendixA_mu1_lb qL εL γ := by
    simpa only [qL, q, δ, τ, η₄, εL, ε, γ, Set.Icc.coe_mul, Set.Icc.coe_pow, unitInterval.coe_symm_eq] using hService
  let M : ℝ := (τ : ℝ) * appendixA_mu1_lb qL εL γ
  have hM : 0 < M := lt_trans (by norm_num) hOffer
  let b : ℝ := (M + 442 / 1000) / (2 * M)
  have hb₀ : 0 < b := by
    exact div_pos (add_pos hM (by norm_num)) (mul_pos (by norm_num) hM)
  have hb₁ : b < 1 := (div_lt_one (mul_pos (by norm_num) hM)).mpr (by
    change M + 442 / 1000 < 2 * M
    linarith only [show (442 / 1000 : ℝ) < M from hOffer])
  let β : I := if fullyPositive then ⟨b, hb₀.le, hb₁.le⟩ else 1
  have hβ₀ : 0 < (β : ℝ) := by
    by_cases h : fullyPositive = true
    · simpa only [β, if_pos h] using hb₀
    · simp [β, h]
  have hOfferβ : (442 / 1000 : ℝ) < ((β * τ : I) : ℝ) * appendixA_mu1_lb qL εL γ := by
    by_cases h : fullyPositive = true
    · change (442 / 1000 : ℝ) < ((β : ℝ) * (τ : ℝ)) * appendixA_mu1_lb qL εL γ
      rw [mul_assoc]
      change (442 / 1000 : ℝ) < (β : ℝ) * M
      simp only [β, if_pos h]
      have hbM : b * M = (M + 442 / 1000) / 2 := by
        dsimp only [b]
        field_simp [hM.ne'] <;> ring
      rw [hbM]
      linarith only [show (442 / 1000 : ℝ) < M from hOffer]
    · simpa only [β, if_neg h, one_mul] using hOffer
  have hCore : mprStableAt (mprMixedThresholdChannel (mprScaledCoreThreshold (β * τ) εL qL)
      (mpr_scaled_core_threshold_monotone (β * τ) εL qL) 1 2 γ)
      (mprProductArrivals (fun i => (mprBernoulli (U i)).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
    apply mpr_scaled_core_actual_stable γ (β * τ) εL qL (by linarith) hqL₁ hLoynes U
      (by rw [hU₁]; norm_num) (by rwa [hU₁]) (by rw [hU₂]; norm_num) (by rwa [hU₂])
    rw [hU₀, hU₁, hU₂]
    refine hOfferβ.trans_eq ?_
    unfold appendixA_mu1_lb
    ring
  have hExtra (i : Fin N) (hi : 3 ≤ i.val) : (L i : ℝ) < sL := by
    have hn₀ : i.val ≠ 0 := by omega
    have hn₁ : ¬ (i.val = 1 ∨ i.val = 2) := by omega
    have hh : (sL : ℝ) / 2 < sL := by linarith
    simpa only [L, ite_eq_right hn₀, ite_eq_right hn₁] using hh
  obtain ⟨p, hp, hProfile, _, _, _, hPos, hStrict, hJoint⟩ :=
    mpr_perturbed_channels_realize_profile hN (q : ℝ) ε δ δ δ η₄
      (by norm_num [q]) (by norm_num [q]) (by norm_num [ε]) (by norm_num [ε])
      (by norm_num [δ]) (by norm_num [δ]) (by norm_num [δ]) ⟨hd₀, hd₁⟩ γ (by norm_num [γ])
  let pβ := mprScaleFirstThreshold β p
  let hpβ := mpr_scale_first_threshold_monotone β p hp
  let C := mprMixedThresholdChannel pβ hpβ (f 1) (f 2) γ
  let J := mprIndependentThresholdChannel pβ hpβ
  let J₀ := mprIndependentThresholdChannel p hp
  let low := mprLiftCoreThreshold hN (β * τ) εL qL sL
  let hLow := mpr_lift_core_threshold_monotone hN (β * τ) εL qL sL
  let CLower := mprMixedThresholdChannel low hLow (f 1) (f 2) γ
  have hLowβ (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) : low S i ≤ pβ S i := by
    dsimp only [low, pβ]
    rw [← mpr_scale_lift_core_threshold]
    exact mpr_scale_first_threshold_le β _ _ S i
      (mpr_perturbed_operational_threshold_bounds hN q ε δ δ δ η₄ p hProfile S i hi).1
  have hCL (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling CLower C T S) :=
    mpr_mixed_threshold_cross_coupling low pβ hLow hpβ (f 1) (f 2) γ T S
      (fun i hi => (hLowβ T i (hST hi)).trans (hpβ S T hST i hi))
  have hCC (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling C C T S) :=
    mpr_mixed_threshold_cross_coupling pβ pβ hpβ hpβ (f 1) (f 2) γ T S (hpβ S T hST)
  have hJJ₀ (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling J J₀ T S) :=
    mpr_independent_threshold_cross_coupling pβ p hpβ hp T S
      (fun i hi => (mpr_scaled_first_threshold_le_unscaled β p T i).trans (hp S T hST i hi))
  have hJ₀J₀ (S T : Finset (Fin N)) (hST : S ⊆ T) : Nonempty (MonotoneOneStepCoupling J₀ J₀ T S) :=
    mpr_independent_threshold_cross_coupling p p hp hp T S (hp S T hST)
  have hLower : lam ∈ mprFixedRegion CLower mprLiteralBernoulliRateFamily (fun _ => 1) := by
    apply subset_closure
    refine ⟨fun k => (hRates k).1.le, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [show mprLiteralBernoulliRateFamily lam = mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat) from
      mpr_literal_bernoulli_rate_family_unit L]
    exact mpr_lift_mixed_core_actual_stable hN γ (β * τ) εL qL sL L hCore hExtra
  have hFix : lam ∈ mprFixedRegion C mprLiteralBernoulliRateFamily (fun _ => 1) :=
    (mpr_network_regions_of_ordered_invariant CLower C hCL hCC mprLiteralBernoulliRateFamily).1 _ hLower
  have hJ : lam ∉ mprUnionRegion J mprLiteralBernoulliRateFamily := by
    intro h
    have hJ₀ := (mpr_network_regions_of_ordered_invariant J J₀ hJJ₀ hJ₀J₀ mprLiteralBernoulliRateFamily).2 h
    have hc := mpr_perturbed_independent_region_upper hN q ε δ δ δ η₄ (by norm_num [q]) (by norm_num [q])
      (by norm_num [ε]) hLoynes p hp hProfile hJ₀
    have hBound := hc.2.2.2
    change (U 0 : ℝ) ≤ (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (U 1 : ℝ) / q) * (1 - (U 2 : ℝ) / q) at hBound
    rw [hU₀, hU₁, hU₂] at hBound
    norm_num [q, ε] at hBound
  have hSame := mpr_mixed_threshold_same_marginals pβ hpβ (f 1) (f 2) γ
  have hMarg (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) :
      C.marginal S i = pβ S i ∧ J.marginal S i = pβ S i := by
    have h := mpr_independent_threshold_marginal pβ hpβ S i hi
    exact ⟨(hSame.2.2 S i).symm.trans h, h⟩
  have hPPos (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) : 0 < (p S i : ℝ) := by
    rw [hProfile]
    exact (hPos S i hi).1
  have hpβPos (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) : 0 < (pβ S i : ℝ) := by
    by_cases h₀ : i.val = 0
    · simpa only [pβ, mprScaleFirstThreshold, if_pos h₀, Set.Icc.coe_mul] using mul_pos hβ₀ (hPPos S i hi)
    · simpa only [pβ, mprScaleFirstThreshold, if_neg h₀] using hPPos S i hi
  refine ⟨C, J, lam, fun i => (hRates i).1, hSame.2.1, hSame.1,
    fun S i => (hSame.2.2 S i).symm, ?_, ?_, ?_, ?_, hFix,
    mpr_fixedRegion_subset_union _ _ _ (fun _ => ⟨zero_le_one, le_rfl⟩) hFix, ?_, hJ⟩
  · intro S i hi
    rw [(hMarg S i hi).1]
    exact hpβPos S i hi
  · intro S i hi
    rw [(hMarg S i hi).2]
    exact hpβPos S i hi
  · intro S T hST i hi
    have hj := hST.1 hi
    rw [(hMarg S i hi).1, (hMarg T i hj).1, (hMarg S i hi).2, (hMarg T i hj).2]
    have h : (p T i : ℝ) < p S i := by
      rw [hProfile, hProfile]
      exact hStrict hST i hi
    have hβ : (pβ T i : ℝ) < pβ S i := by
      by_cases h₀ : i.val = 0
      · simpa only [pβ, mprScaleFirstThreshold, if_pos h₀, Set.Icc.coe_mul] using
          mul_lt_mul_of_pos_left h hβ₀
      · simpa only [pβ, mprScaleFirstThreshold, if_neg h₀] using h
    exact ⟨hβ, hβ⟩
  · intro S R hS hRS
    by_cases hFull : fullyPositive = true
    · have hβ₁ : (β : ℝ) < 1 := by simpa only [β, if_pos hFull] using hb₁
      have hOrd (T : Finset (Fin N)) (i : Fin N) (hi : i ∈ T) (h₀ : i.val ≠ 0) :
          (p T i : ℝ) < 1 := by
        rw [hProfile]
        exact (mpr_perturbed_nonfirst_threshold_le hN q ε δ δ δ η₄ T i hi h₀).trans_lt (by norm_num [q])
      exact mpr_scaled_first_threshold_joint_positive β γ hβ₀ hβ₁ (by norm_num [γ])
        p hp hPPos hOrd (f 1) (f 2) S R hRS
    · have hCard : 2 ≤ S.card := hS.resolve_right hFull
      have hβone : β = 1 := if_neg hFull
      have hpeq : pβ = p := by
        funext T i
        simp [pβ, mprScaleFirstThreshold, hβone]
      have hPositive (r : Finset (Fin N) → Fin N → I)
          (hr : ∀ S T, S ⊆ T → ∀ i ∈ S, r T i ≤ r S i) (he : r = p) :
          0 < (mprMixedThresholdChannel r hr (f 1) (f 2) γ).q S R ∧
            0 < (mprIndependentThresholdChannel r hr).q S R := by
        subst r
        rw [show f 1 = (⟨1, by omega⟩ : Fin N) from Fin.ext hF₁,
          show f 2 = (⟨2, by omega⟩ : Fin N) from Fin.ext hF₂]
        exact hJoint S R hCard hRS
      exact hPositive pβ hpβ hpeq
  · exact fun h => hJ (mpr_fixedRegion_subset_union _ _ _ (fun _ => ⟨zero_le_one, le_rfl⟩) h)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_scaled_core_actual_stable, ``mpr_lift_core_threshold_restrict, ``mpr_lift_core_threshold_monotone,
      ``mpr_lift_mixed_core_actual_stable,
      ``mpr_restrict_core_card_singleton, ``mpr_perturbed_operational_threshold_bounds,
      ``mpr_perturbed_regular_region_comparisons, ``mpr_perturbed_independent_region_upper,
      ``mpr_perturbed_actual_region_separation] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
