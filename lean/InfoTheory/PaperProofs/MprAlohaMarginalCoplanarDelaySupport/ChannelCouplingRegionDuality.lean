import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelABStationarySeparation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelAActualRegion
import Lean.Util.CollectAxioms

/-! Actual offered-service converses for the unfavorable correlation signs. -/

open Set Filter MeasureTheory unitInterval
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_one_test_unit (n : ℕ) : mprOneTest n ∈ Icc (0 : ℝ) 1 := by
  unfold mprOneTest
  split <;> norm_num

private theorem mpr_busy_frechet (π : PMF (ℕ × ℕ)) :
    mprExpectation π (fun z => mprBusyTest z.1) + mprExpectation π (fun z => mprBusyTest z.2) - 1 ≤
      mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) ∧
    mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) ≤ 1 := by
  have hb (n : ℕ) : mprBusyTest n ∈ Icc (0 : ℝ) 1 := by
    unfold mprBusyTest
    split <;> norm_num
  have hJoint (z : ℕ × ℕ) : mprBusyTest z.1 * mprBusyTest z.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hb _).1 (hb _).1, mul_le_one₀ (hb _).2 (hb _).1 (hb _).2⟩
  have hIdle (z : ℕ × ℕ) : (1 - mprBusyTest z.1) * (1 - mprBusyTest z.2) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr (hb _).2) (sub_nonneg.mpr (hb _).2),
      mul_le_one₀ (sub_le_self _ (hb _).1) (sub_nonneg.mpr (hb _).2) (sub_le_self _ (hb _).1)⟩
  have h := (mpr_expectation_unit π _ hIdle).1
  have hE := mpr_expectation_no_attempts π _ _ (fun z : ℕ × ℕ => hb z.1) (fun z => hb z.2) 1 1
  simp only [one_mul] at hE
  rw [hE] at h
  exact ⟨by linarith, (mpr_expectation_unit π _ hJoint).2⟩

private theorem mpr_frechet_near_saturation (r₂ r₃ t b₂ b₃ B : ℝ)
    (hr₂ : r₂ ∈ Icc (0 : ℝ) 1) (hr₃ : r₃ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb₂ : (r₂ + t) * b₂ = r₂) (hb₃ : (r₃ + t) * b₃ = r₃) (hB : b₂ + b₃ - 1 ≤ B ∧ B ≤ 1) :
    r₂ * r₃ - t ^ 2 ≤ (r₂ + t) * (r₃ + t) * B ∧ (r₂ + t) * (r₃ + t) * B ≤ r₂ * r₃ + 3 * t := by
  have hp : 0 ≤ (r₂ + t) * (r₃ + t) := mul_nonneg (add_nonneg hr₂.1 ht.1) (add_nonneg hr₃.1 ht.1)
  constructor
  · calc
      _ = (r₃ + t) * r₂ + (r₂ + t) * r₃ - (r₂ + t) * (r₃ + t) := by ring
      _ = (r₃ + t) * ((r₂ + t) * b₂) + (r₂ + t) * ((r₃ + t) * b₃) - (r₂ + t) * (r₃ + t) := by rw [hb₂, hb₃]
      _ = (r₂ + t) * (r₃ + t) * (b₂ + b₃ - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB.1 hp
  · calc
      _ ≤ (r₂ + t) * (r₃ + t) := mul_le_of_le_one_right hp hB.2
      _ ≤ _ := by
        have h₂ := mul_le_of_le_one_right ht.1 hr₂.2
        have h₃ := mul_le_of_le_one_right ht.1 hr₃.2
        have h₄ := mul_le_of_le_one_right ht.1 ht.2
        nlinarith only [h₂, h₃, h₄]

def mprIndependentInteractionOffer (super : Bool) (q ε : ℝ) (lam : Fin 3 → ℝ) : ℝ :=
  if super then ε + (1 - ε) * (1 - lam 1 / q) * (1 - lam 2 / q)
  else 1 - (1 - ε) * (lam 1 / q) * (lam 2 / q)

def mprIndependentInteractionRegion (super : Bool) (q ε : ℝ) : Set (Fin 3 → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ lam 1 ≤ q ∧ lam 2 ≤ q ∧ lam 0 ≤ mprIndependentInteractionOffer super q ε lam}

private theorem mpr_interaction_envelope_dense (q : ℝ) (hq : 0 < q) (g : (Fin 3 → ℝ) → ℝ)
    (hg : Continuous g)
    (hAnti : ∀ x y : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → x ≤ y → y 1 ≤ q → y 2 ≤ q → g y ≤ g x)
    (hPos : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → x 1 < q → x 2 < q → 0 < g x) :
    closure {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ 0 < x 1 ∧ x 1 < q ∧ 0 < x 2 ∧ x 2 < q ∧ x 0 < g x} =
      {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ x 1 ≤ q ∧ x 2 ≤ q ∧ x 0 ≤ g x} := by
  let S := {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ 0 < x 1 ∧ x 1 < q ∧ 0 < x 2 ∧ x 2 < q ∧ x 0 < g x}
  have hnn : IsClosed {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin 3, {x : Fin 3 → ℝ | 0 ≤ x i} by ext x; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  apply Subset.antisymm
  · refine closure_minimal (fun x h => ⟨h.1, h.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩) ?_
    exact hnn.inter ((isClosed_le (continuous_apply 1) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter (isClosed_le (continuous_apply 0) hg)))
  · have hDense (x : Fin 3 → ℝ) (h₀ : ∀ i, 0 ≤ x i) (h₁ : x 1 < q) (h₂ : x 2 < q)
        (h₃ : x 0 < g x) : x ∈ closure S := by
      let a (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
      let y (n : ℕ) (i : Fin 3) := x i + if i = 0 then 0 else a n
      have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hy : Tendsto y atTop (𝓝 x) := by
        apply tendsto_pi_nhds.mpr
        intro i
        by_cases hi : i = 0
        · simpa [y, hi] using tendsto_const_nhds (x := x i)
        · simpa [y, hi] using (tendsto_const_nhds (x := x i)).add ha
      have hy₁ := (continuous_apply 1).continuousAt.tendsto.comp hy
      have hy₂ := (continuous_apply 2).continuousAt.tendsto.comp hy
      have hy₃ := (hg.sub (continuous_apply 0)).continuousAt.tendsto.comp hy
      refine isClosed_closure.mem_of_tendsto hy ?_
      filter_upwards [hy₁.eventually (Iio_mem_nhds h₁), hy₂.eventually (Iio_mem_nhds h₂),
        hy₃.eventually (Ioi_mem_nhds (sub_pos.mpr h₃))] with n hn₁ hn₂ hn₃
      have hAn : 0 < a n := by dsimp [a]; positivity
      apply subset_closure
      refine ⟨fun i => add_nonneg (h₀ i) (by split <;> positivity), ?_, hn₁, ?_, hn₂, sub_pos.mp hn₃⟩
      · simpa [y] using add_pos_of_nonneg_of_pos (h₀ 1) hAn
      · simpa [y] using add_pos_of_nonneg_of_pos (h₀ 2) hAn
    intro x hx
    let c (n : ℕ) := 1 - (1 : ℝ) / ((n : ℝ) + 2)
    let y (n : ℕ) (i : Fin 3) := c n * x i
    have hc (n : ℕ) : 0 ≤ c n ∧ c n < 1 := by
      have h : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_nonneg.mpr ((div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr h).le,
        sub_lt_self 1 (by positivity)⟩
    have hct : Tendsto c atTop (𝓝 1) := by
      have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have htwo : (1 : ℝ) + 1 = 2 := by norm_num
      simpa [c, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, htwo] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    have hy : Tendsto y atTop (𝓝 x) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simpa only [y, one_mul] using hct.mul (tendsto_const_nhds (x := x i))
    refine isClosed_closure.mem_of_tendsto hy (Eventually.of_forall fun n => ?_)
    have h₀ (i : Fin 3) : 0 ≤ y n i := mul_nonneg (hc n).1 (hx.1 i)
    have hle : y n ≤ x := fun i => mul_le_of_le_one_left (hx.1 i) (hc n).2.le
    have hC : c n * q < q := by simpa using mul_lt_mul_of_pos_right (hc n).2 hq
    have h₁ : y n 1 < q := (mul_le_mul_of_nonneg_left hx.2.1 (hc n).1).trans_lt hC
    have h₂ : y n 2 < q := (mul_le_mul_of_nonneg_left hx.2.2.1 (hc n).1).trans_lt hC
    apply hDense _ h₀ h₁ h₂
    by_cases hzero : x 0 = 0
    · simpa only [y, hzero, mul_zero] using hPos (y n) h₀ h₁ h₂
    · have hPos₀ := lt_of_le_of_ne (hx.1 0) (Ne.symm hzero)
      have hstrict : y n 0 < x 0 := by simpa [y] using mul_lt_mul_of_pos_right (hc n).2 hPos₀
      exact hstrict.trans_le (hx.2.2.2.trans (hAnti (y n) x h₀ hle hx.2.1 hx.2.2.1))

theorem mpr_independent_interaction_region_closure (super : Bool) (q ε : ℝ) (hq : 0 < q)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    closure {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ 0 < x 1 ∧ x 1 < q ∧ 0 < x 2 ∧ x 2 < q ∧
      x 0 < mprIndependentInteractionOffer super q ε x} = mprIndependentInteractionRegion super q ε := by
  unfold mprIndependentInteractionRegion
  apply mpr_interaction_envelope_dense q hq (mprIndependentInteractionOffer super q ε)
  · cases super
    · change Continuous (fun x : Fin 3 → ℝ => 1 - (1 - ε) * (x 1 / q) * (x 2 / q))
      fun_prop
    · change Continuous (fun x : Fin 3 → ℝ => ε + (1 - ε) * (1 - x 1 / q) * (1 - x 2 / q))
      fun_prop
  · intro x y hx hxy hy₁ hy₂
    have h₁ := div_le_div_of_nonneg_right (hxy 1) hq.le
    have h₂ := div_le_div_of_nonneg_right (hxy 2) hq.le
    cases super
    · simp only [mprIndependentInteractionOffer, Bool.false_eq_true, if_false]
      apply sub_le_sub_left
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (div_nonneg (hx 2) hq.le)
        (div_nonneg ((hx 1).trans (hxy 1)) hq.le)) (sub_nonneg.mpr hε₁.le)
    · change ε + (1 - ε) * (1 - y 1 / q) * (1 - y 2 / q) ≤ ε + (1 - ε) * (1 - x 1 / q) * (1 - x 2 / q)
      apply add_le_add le_rfl
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (sub_le_sub_left h₁ 1) (sub_le_sub_left h₂ 1)
        (sub_nonneg.mpr ((div_le_one hq).mpr hy₂)) (sub_nonneg.mpr ((div_le_one hq).mpr ((hxy 1).trans hy₁))))
          (sub_nonneg.mpr hε₁.le)
  · intro x h₀ h₁ h₂
    have hx₁ := (div_lt_one hq).mpr h₁
    have hx₂ := (div_lt_one hq).mpr h₂
    cases super
    · simp only [mprIndependentInteractionOffer, Bool.false_eq_true, if_false]
      have hn₁ : 0 ≤ x 1 / q := div_nonneg (h₀ 1) hq.le
      have hn₂ : 0 ≤ x 2 / q := div_nonneg (h₀ 2) hq.le
      have hprod := (mul_le_of_le_one_right hn₁ hx₂.le).trans_lt hx₁
      rw [mul_assoc]
      exact sub_pos.mpr ((mul_le_of_le_one_left (mul_nonneg hn₁ hn₂) (sub_le_self _ hε₀)).trans_lt hprod)
    · change 0 < ε + (1 - ε) * (1 - x 1 / q) * (1 - x 2 / q)
      exact add_pos_of_nonneg_of_pos hε₀ (mul_pos (mul_pos (sub_pos.mpr hε₁) (sub_pos.mpr hx₁)) (sub_pos.mpr hx₂))

/-- The unfavorable sign of the service correlation gives the independent
throughput envelope for any actual stable slot law. -/
theorem mpr_unfavorable_actual_stable_outer (C : MprChannel 3) (q ε : I) (hq : 0 < (q : ℝ))
    (super : Bool)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then
      (if super then (if S.card = 1 then 1 else (ε : ℝ)) else (if S.card = 3 then (ε : ℝ) else 1)) else 0)
    (p lam : Fin 3 → I) (D : PMF (Bool × Bool))
    (hD₂ : D.map Prod.fst = mprBernoulli (mprServiceProbability (p 1) q))
    (hD₃ : D.map Prod.snd = mprBernoulli (mprServiceProbability (p 2) q))
    (hSign : if super then servicePairDet (fun b => (D b).toReal) ≤ 0 else
      0 ≤ servicePairDet (fun b => (D b).toReal))
    (hK : ∀ Q, (mprQueueKernel C (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
        mprInterfererKernel (lam 1) (lam 2) D (mprQueuePair 1 2 Q))
    (hStable : mprStableAt C (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2)) :
    (lam 1 : ℝ) ≤ q ∧ (lam 2 : ℝ) ≤ q ∧ (lam 0 : ℝ) ≤
      if super then (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q)
      else 1 - (1 - (ε : ℝ)) * ((lam 1 : ℝ) * lam 2 / (q : ℝ)^2) := by
  let A := mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat)
  let ν := mprInterfererIterate (lam 1) (lam 2) D
  let K := mprInterfererKernel (lam 1) (lam 2) D
  obtain ⟨π, hπ⟩ := hStable
  have hInv : π.bind (mprQueueKernel C A (fun i => (p i : ℝ)) (fun i => (p i).2)) = π :=
    mpr_queue_invariant_of_limit C A _ _ π hπ
  let ρ := π.map (mprQueuePair 1 2)
  have hρ : ρ.bind K = ρ := mpr_queue_invariant_pair C A _ _ 1 2 K hK π hInv
  have hLimit (z : ℕ × ℕ) : Tendsto (fun n => (ν n z).toReal) atTop (𝓝 (ρ z).toReal) := by
    have hfun :
        (fun n => (((mprQueueIterate C A (fun i => (p i : ℝ)) (fun i => (p i).2) n).map
          (mprQueuePair 1 2)) z).toReal) = (fun n => (ν n z).toReal) :=
      funext fun n => congrArg (fun P : PMF (ℕ × ℕ) => (P z).toReal)
        (mpr_queue_iterate_pair C A _ _ 1 2 K ν hK rfl (fun _ => rfl) n)
    rw [← hfun]
    exact mpr_pmf_map_tendsto _ _ hπ (mprQueuePair 1 2) z
  obtain ⟨hBusy₂, hBusy₃, h₂, h₃⟩ := mpr_interferer_stationary_busy_rates q (p 1) (p 2)
    (lam 1) (lam 2) hq D hD₂ hD₃ ρ hρ
  have hA : mprLiteralBernoulliRateFamily (fun i => (lam i : ℝ)) = A :=
    mpr_literal_bernoulli_rate_family_unit lam
  have ⟨hInt, hMean⟩ := mpr_bernoulli_rate_family_at_moments true
    (fun i => (lam i : ℝ)) (fun i => (lam i).2.1)
  change (∀ i, Integrable (fun a : Fin 3 → ℕ => (a i : ℝ))
    (mprLiteralBernoulliRateFamily (fun i => (lam i : ℝ))).toMeasure) at hInt
  change (∀ i, (∫ a, (a i : ℝ) ∂(mprLiteralBernoulliRateFamily (fun i => (lam i : ℝ))).toMeasure) =
    (lam i : ℝ)) at hMean
  rw [hA] at hInt hMean
  have hOff := mpr_first_user_stationary_offer_pair_upper C A π p hInv hInt
  rw [hMean 0] at hOff
  change (lam 0 : ℝ) ≤ mprExpectation ρ _ at hOff
  let B := mprExpectation ρ (fun z => mprBusyTest z.1 * mprBusyTest z.2)
  let b₂ := mprExpectation ρ (fun z => mprBusyTest z.1)
  let b₃ := mprExpectation ρ (fun z => mprBusyTest z.2)
  let d := servicePairDet (fun b => (D b).toReal)
  have hc₂ := (mpr_expectation_unit ρ (fun z => mprOneTest z.1) (fun z => mpr_one_test_unit z.1)).1
  have hc₃ := (mpr_expectation_unit ρ (fun z => mprOneTest z.2) (fun z => mpr_one_test_unit z.2)).1
  have hP₀ : 0 ≤ (p 1 : ℝ) * (p 2 : ℝ) := mul_nonneg (p 1).2.1 (p 2).2.1
  have hMul : (p 1 : ℝ) * (p 2 : ℝ) * (b₂ * b₃) = (lam 1 : ℝ) * lam 2 / (q : ℝ)^2 := by
    rw [mul_mul_mul_comm, show (p 1 : ℝ) * b₂ = (lam 1 : ℝ) / q from hBusy₂,
      show (p 2 : ℝ) * b₃ = (lam 2 : ℝ) / q from hBusy₃, div_mul_div_comm, pow_two]
  refine ⟨h₂, h₃, ?_⟩
  cases super
  · simp only [Bool.false_eq_true, if_false] at hC hSign ⊢
    have hd : 0 ≤ d := hSign
    have hCov := mpr_interferer_stationary_last_mark (lam 1) (lam 2) D 1 (by simpa using hd) ρ hLimit
    simp only [one_mul] at hCov
    have hPos : 0 ≤ d * (1 - (lam 1 : ℝ)) * mprExpectation ρ (fun z => mprOneTest z.1) *
        (1 - (lam 2 : ℝ)) * mprExpectation ρ (fun z => mprOneTest z.2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd (sub_nonneg.mpr (lam 1).2.2)) hc₂)
        (sub_nonneg.mpr (lam 2).2.2)) hc₃
    have hB : b₂ * b₃ ≤ B := sub_nonneg.mp (hPos.trans hCov)
    have hWeighted := mul_le_mul_of_nonneg_left hB hP₀
    rw [hMul] at hWeighted
    rw [mpr_first_user_submod_offered_pair C ε hC p ρ] at hOff
    change _ ≤ (p 0 : ℝ) * (1 - (1 - (ε : ℝ)) * (p 1 : ℝ) * (p 2 : ℝ) * B) at hOff
    have hScale := mul_le_mul_of_nonneg_left hWeighted (sub_nonneg.mpr ε.2.2)
    have hRateProd : (lam 1 : ℝ) * lam 2 / (q : ℝ)^2 ≤ 1 := by
      rw [pow_two, ← div_mul_div_comm]
      exact mul_le_one₀ ((div_le_one hq).mpr h₂) (div_nonneg (lam 2).2.1 hq.le) ((div_le_one hq).mpr h₃)
    have hEnvelope : 0 ≤ 1 - (1 - (ε : ℝ)) * ((lam 1 : ℝ) * lam 2 / (q : ℝ)^2) := by
      exact sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ ε.2.1)
        (div_nonneg (mul_nonneg (lam 1).2.1 (lam 2).2.1) (sq_nonneg _)) hRateProd)
    exact hOff.trans ((mul_le_mul_of_nonneg_left (by linarith only [hScale]) (p 0).2.1).trans
      (mul_le_of_le_one_left hEnvelope (p 0).2.2))
  · simp at hC hSign ⊢
    have hd : d ≤ 0 := hSign
    have hCov := mpr_interferer_stationary_last_mark (lam 1) (lam 2) D (-1)
      (by simpa only [neg_one_mul] using neg_nonneg.mpr hd) ρ hLimit
    simp only [neg_one_mul] at hCov
    have hPos : 0 ≤ -d * (1 - (lam 1 : ℝ)) * mprExpectation ρ (fun z => mprOneTest z.1) *
        (1 - (lam 2 : ℝ)) * mprExpectation ρ (fun z => mprOneTest z.2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hd) (sub_nonneg.mpr (lam 1).2.2)) hc₂)
        (sub_nonneg.mpr (lam 2).2.2)) hc₃
    have hB : B ≤ b₂ * b₃ := sub_nonpos.mp (neg_nonneg.mp (hPos.trans hCov))
    have hWeighted := mul_le_mul_of_nonneg_left hB hP₀
    rw [hMul] at hWeighted
    rw [mpr_first_user_offered_pair C ε hC p ρ] at hOff
    change _ ≤ (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
      (1 - (p 1 : ℝ) * b₂ - (p 2 : ℝ) * b₃ + (p 1 : ℝ) * (p 2 : ℝ) * B)) at hOff
    rw [show (p 1 : ℝ) * b₂ = (lam 1 : ℝ) / q from hBusy₂,
      show (p 2 : ℝ) * b₃ = (lam 2 : ℝ) / q from hBusy₃] at hOff
    have hProd : ((lam 1 : ℝ) / q) * ((lam 2 : ℝ) / q) = (lam 1 : ℝ) * lam 2 / (q : ℝ)^2 := by
      rw [div_mul_div_comm, pow_two]
    have hEnvelope : 0 ≤ (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q) :=
      add_nonneg ε.2.1 (mul_nonneg (mul_nonneg (sub_nonneg.mpr ε.2.2)
        (sub_nonneg.mpr ((div_le_one hq).mpr h₂))) (sub_nonneg.mpr ((div_le_one hq).mpr h₃)))
    refine hOff.trans ((mul_le_mul_of_nonneg_left ?_ (p 0).2.1).trans
      (mul_le_of_le_one_left hEnvelope (p 0).2.2))
    rw [mul_assoc (1 - (ε : ℝ))]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ε.2.2)
    nlinarith only [hWeighted, hProd]

/-- Moving the interferers' controls toward saturation achieves every strict
interior rate of the independent-service envelope. -/
theorem mpr_marked_stable_near_independent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3)) (hSub : ∀ w S, decode w S ⊆ S)
    (e₂ e₃ : Ω → Bool) (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (hMono : ∀ w, ∀ ⦃S T⦄, S ⊆ T → decode w T ∩ S ⊆ decode w S)
    (q ε : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (super : Bool)
    (hC : ∀ S, (mprChannelOfMarks P decode hSub).marginal S 0 = if 0 ∈ S then
      (if super then (if S.card = 1 then 1 else (ε : ℝ)) else (if S.card = 3 then (ε : ℝ) else 1)) else 0)
    (hMark₂ : ∀ p : Fin 3 → I,
      (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃).map Prod.fst =
        mprBernoulli (mprServiceProbability (p 1) q))
    (hMark₃ : ∀ p : Fin 3 → I,
      (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃).map Prod.snd =
        mprBernoulli (mprServiceProbability (p 2) q))
    (hLoynes : MprLoynesInvariantInput) (lam : Fin 3 → I)
    (h₂₀ : 0 < (lam 1 : ℝ)) (h₂q : (lam 1 : ℝ) < q)
    (h₃₀ : 0 < (lam 2 : ℝ)) (h₃q : (lam 2 : ℝ) < q)
    (hLoad : (lam 0 : ℝ) < if super then
      (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q)
      else 1 - (1 - (ε : ℝ)) * ((lam 1 : ℝ) / q) * ((lam 2 : ℝ) / q)) :
    ∃ p : Fin 3 → I, mprStableAt (mprChannelOfMarks P decode hSub)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) := by
  let r₂ := (lam 1 : ℝ) / q
  let r₃ := (lam 2 : ℝ) / q
  let M : ℝ := if super then (ε : ℝ) + (1 - (ε : ℝ)) * (1 - r₂) * (1 - r₃)
    else 1 - (1 - (ε : ℝ)) * r₂ * r₃
  change (lam 0 : ℝ) < M at hLoad
  have hr₂₀ : 0 < r₂ := div_pos h₂₀ hq₀
  have hr₃₀ : 0 < r₃ := div_pos h₃₀ hq₀
  have hr₂₁ : r₂ < 1 := (div_lt_one hq₀).mpr h₂q
  have hr₃₁ : r₃ < 1 := (div_lt_one hq₀).mpr h₃q
  let t := min ((1 - r₂) / 2) (min ((1 - r₃) / 2) ((M - (lam 0 : ℝ)) / 4))
  have ht₀ : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have ht₂ : t ≤ (1 - r₂) / 2 := min_le_left _ _
  have ht₃ : t ≤ (1 - r₃) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htM : t ≤ (M - (lam 0 : ℝ)) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have ht₁ : t ≤ 1 := by linarith
  have hGap : (lam 0 : ℝ) < M - 3 * t := by linarith
  let p : Fin 3 → I := ![1, ⟨r₂ + t, by constructor <;> linarith⟩, ⟨r₃ + t, by constructor <;> linarith⟩]
  let s₂ := mprServiceProbability (p 1) q
  let s₃ := mprServiceProbability (p 2) q
  have hP₀ : (p 0 : ℝ) = 1 := rfl
  have hP₂ : (p 1 : ℝ) = r₂ + t := rfl
  have hP₃ : (p 2 : ℝ) = r₃ + t := rfl
  have hS₂ : (lam 1 : ℝ) < s₂ := by
    change (lam 1 : ℝ) < (r₂ + t) * q
    rw [add_mul, show r₂ * (q : ℝ) = lam 1 from div_mul_cancel₀ _ hq₀.ne']
    exact lt_add_of_pos_right _ (mul_pos ht₀ hq₀)
  have hS₃ : (lam 2 : ℝ) < s₃ := by
    change (lam 2 : ℝ) < (r₃ + t) * q
    rw [add_mul, show r₃ * (q : ℝ) = lam 2 from div_mul_cancel₀ _ hq₀.ne']
    exact lt_add_of_pos_right _ (mul_pos ht₀ hq₀)
  have hTwo (k : Fin 3) : (mprServiceProbability (p k) q : ℝ) < 1 :=
    (mul_le_of_le_one_left q.2.1 (p k).2.2).trans_lt hq₁
  let D := mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃
  obtain ⟨π, hπ, _⟩ := mpr_interferer_subcritical_limit (lam 1) (lam 2) s₂ s₃ D
    (hMark₂ p) (hMark₃ p) hS₂ hS₃
  obtain ⟨hb₂, hb₃, _, _⟩ := mpr_interferer_stationary_busy_rates q (p 1) (p 2)
    (lam 1) (lam 2) hq₀ D (hMark₂ p) (hMark₃ p) π hπ
  let b₂ := mprExpectation π (fun z => mprBusyTest z.1)
  let b₃ := mprExpectation π (fun z => mprBusyTest z.2)
  let B := mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2)
  let w := (p 1 : ℝ) * (p 2 : ℝ) * B
  have hBand : r₂ * r₃ - t ^ 2 ≤ w ∧ w ≤ r₂ * r₃ + 3 * t := by
    simp only [w, hP₂, hP₃]
    exact mpr_frechet_near_saturation r₂ r₃ t b₂ b₃ B ⟨hr₂₀.le, hr₂₁.le⟩ ⟨hr₃₀.le, hr₃₁.le⟩ ⟨ht₀.le, ht₁⟩
      (by rw [← hP₂]; exact hb₂) (by rw [← hP₃]; exact hb₃) (mpr_busy_frechet π)
  refine ⟨p, ?_⟩
  apply mpr_marked_channel_stable_of_strict_offer P decode hSub e₂ e₃ h₂ h₃ hMono hLoynes lam p s₂ s₃
    h₂₀ (h₂q.trans hq₁) h₃₀ (h₃q.trans hq₁) (h₂₀.trans hS₂) (hTwo 1) (h₃₀.trans hS₃) (hTwo 2) π
    (hMark₂ p) (hMark₃ p) hπ
  cases super
  · simp only [Bool.false_eq_true, if_false] at hC
    rw [mpr_first_user_submod_offered_pair _ ε hC p π, hP₀, one_mul]
    change (lam 0 : ℝ) < 1 - (1 - (ε : ℝ)) * (p 1 : ℝ) * (p 2 : ℝ) * B
    change (lam 0 : ℝ) < (1 - (1 - (ε : ℝ)) * r₂ * r₃) - 3 * t at hGap
    have hW := mul_le_mul_of_nonneg_left hBand.2 (sub_nonneg.mpr ε.2.2)
    have hErr := mul_le_of_le_one_left (show 0 ≤ 3 * t by positivity) (sub_le_self 1 ε.2.1)
    dsimp only [w] at hW
    linarith only [hGap, hW, hErr]
  · simp at hC
    rw [mpr_first_user_offered_pair _ ε hC p π, hP₀, one_mul]
    change (lam 0 : ℝ) < (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (p 1 : ℝ) * b₂ - (p 2 : ℝ) * b₃ + w)
    rw [show (p 1 : ℝ) * b₂ = r₂ from hb₂, show (p 2 : ℝ) * b₃ = r₃ from hb₃]
    change (lam 0 : ℝ) < ((ε : ℝ) + (1 - (ε : ℝ)) * (1 - r₂) * (1 - r₃)) - 3 * t at hGap
    have hW := mul_le_mul_of_nonneg_left hBand.1 (sub_nonneg.mpr ε.2.2)
    have htSq : t ^ 2 ≤ t := by rw [pow_two]; exact mul_le_of_le_one_right ht₀.le ht₁
    have hErr := (mul_le_of_le_one_left (sq_nonneg t) (sub_le_self 1 ε.2.1)).trans htSq
    linarith only [hGap, hW, hErr, ht₀]

/-- The favorable capture channel gains the exact negative-covariance
amount at persistent access under the submodular reception rule. -/
theorem channelB_submodular_actual_persistent_stable (q ε : I)
    (hq₀ : 0 < (q : ℝ)) (hq : (q : ℝ) ≤ 1 / 2) (hLoynes : MprLoynesInvariantInput)
    (lam : Fin 3 → I) (h₂₀ : 0 < (lam 1 : ℝ)) (h₂ : (lam 1 : ℝ) < q)
    (h₃₀ : 0 < (lam 2 : ℝ)) (h₃ : (lam 2 : ℝ) < q)
    (hLoad : (lam 0 : ℝ) < 1 - (1 - (ε : ℝ)) * ((lam 1 : ℝ) * lam 2 / (q : ℝ)^2) +
      (1 - (ε : ℝ)) * ((lam 1 : ℝ) * (q - (lam 1 : ℝ)) * lam 2 * (q - (lam 2 : ℝ)) / (q : ℝ)^2)) :
    mprStableAt (channelBSubmodular q ε hq) (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
  let p : Fin 3 → I := fun _ => 1
  let P := mprIndependentPair (mprBernoulli ε) (mprTriMark q hq)
  let decode := mprSubmodularDecode channelBDecode Prod.fst
  let e₂ (w : Bool × Fin 3) := decide (w.2 = 0)
  let e₃ (w : Bool × Fin 3) := decide (w.2 = 2)
  let hSub : ∀ w S, decode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  let C := mprChannelOfMarks P decode hSub
  have hq₁ : (q : ℝ) < 1 := hq.trans_lt (by norm_num)
  have hsvc : mprServiceProbability (1 : I) q = q := Subtype.ext (one_mul _)
  have hD : mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃ =
      mprNegativeServiceMarks (1 : I) (1 : I) q hq := channelB_service p q ε hq
  have hMono : ∀ w, ∀ ⦃S T⦄, S ⊆ T → decode w T ∩ S ⊆ decode w S :=
    mpr_submodular_decode_monotone channelBDecode (fun _ _ => Finset.filter_subset _ _) channelB_decode_mono Prod.fst
  obtain ⟨π, hπ, _, _, _, hCov⟩ := channelB_actual_stationary_gap q 1 1 (lam 1) (lam 2) hq₀ hq
    (by norm_num) (by norm_num) h₂₀ h₃₀ (by simpa using h₂) (by simpa using h₃)
  simp only [show ((1 : I) : ℝ) = 1 from rfl, one_mul] at hCov
  change mprStableAt C _ _ _
  apply mpr_marked_channel_stable_of_strict_offer P decode hSub e₂ e₃
    (fun w S => (mpr_submodular_decode_ordinary channelBDecode (fun _ _ => Finset.filter_subset _ _)
      Prod.fst w S 1 (by decide)).trans (by simp [channelBDecode, e₂]))
    (fun w S => (mpr_submodular_decode_ordinary channelBDecode (fun _ _ => Finset.filter_subset _ _)
      Prod.fst w S 2 (by decide)).trans (by simp [channelBDecode, e₃]))
    hMono hLoynes lam p q q h₂₀ (h₂.trans hq₁) h₃₀ (h₃.trans hq₁) hq₀ hq₁ hq₀ hq₁ π
  · rw [hD, mpr_negative_marks_fst, hsvc]
  · rw [hD, mpr_negative_marks_snd, hsvc]
  · rw [hD]
    exact hπ
  · rw [mpr_first_user_submod_offered_pair C ε (channelBSubmodular_first q ε hq) p π]
    simp only [p, show ((1 : I) : ℝ) = 1 from rfl, one_mul, mul_one]
    change (lam 0 : ℝ) < 1 - (1 - (ε : ℝ)) * mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2)
    have hBusy : mprExpectation π (fun z => mprBusyTest z.1 * mprBusyTest z.2) ≤
        (lam 1 : ℝ) * lam 2 / (q : ℝ)^2 -
          (lam 1 : ℝ) * (q - (lam 1 : ℝ)) * lam 2 * (q - (lam 2 : ℝ)) / (q : ℝ)^2 := by linarith only [hCov]
    have hLower := mul_le_mul_of_nonneg_left hBusy (sub_nonneg.mpr ε.2.2)
    linarith only [hLower, hLoad]

/-- The independent-service envelope is attainable in the closed union
for either capture rule and any autonomous service correlation. -/
theorem mpr_interaction_envelope_subset_actual_union {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3)) (hSub : ∀ w S, decode w S ⊆ S)
    (e₂ e₃ : Ω → Bool) (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (hMono : ∀ w, ∀ ⦃S T⦄, S ⊆ T → decode w T ∩ S ⊆ decode w S)
    (q ε : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1) (super : Bool)
    (hC : ∀ S, (mprChannelOfMarks P decode hSub).marginal S 0 = if 0 ∈ S then
      (if super then (if S.card = 1 then 1 else (ε : ℝ)) else (if S.card = 3 then (ε : ℝ) else 1)) else 0)
    (hMark₂ : ∀ p : Fin 3 → I,
      (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃).map Prod.fst =
        mprBernoulli (mprServiceProbability (p 1) q))
    (hMark₃ : ∀ p : Fin 3 → I,
      (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃).map Prod.snd =
        mprBernoulli (mprServiceProbability (p 2) q))
    (hLoynes : MprLoynesInvariantInput) :
    mprIndependentInteractionRegion super q ε ⊆ mprUnionRegion (mprChannelOfMarks P decode hSub) mprLiteralBernoulliRateFamily := by
  rw [← mpr_independent_interaction_region_closure super q ε hq₀ ε.2.1 hε, mpr_unionRegion_eq_stableRates]
  apply closure_mono
  rintro l ⟨h₀, h₂₀, h₂q, h₃₀, h₃q, hLoad⟩
  have hlo (i : Fin 3) : l i < 1 := by
    have hBound : mprIndependentInteractionOffer super q ε l ≤ 1 := by
      have h₁ : l 1 / q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (h₀ 1) hq₀.le, (div_le_one hq₀).mpr h₂q.le⟩
      have h₂' : l 2 / q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (h₀ 2) hq₀.le, (div_le_one hq₀).mpr h₃q.le⟩
      cases super
      · change 1 - (1 - (ε : ℝ)) * (l 1 / q) * (l 2 / q) ≤ 1
        exact sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr ε.2.2) h₁.1) h₂'.1)
      · change (ε : ℝ) + (1 - (ε : ℝ)) * (1 - l 1 / q) * (1 - l 2 / q) ≤ 1
        have hMul := (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ε.2.2) (sub_nonneg.mpr h₁.2))
          (sub_le_self _ h₂'.1)).trans (mul_le_of_le_one_right (sub_nonneg.mpr ε.2.2) (sub_le_self _ h₁.1))
        linarith
    fin_cases i
    · exact hLoad.trans_le hBound
    · exact h₂q.trans hq₁
    · exact h₃q.trans hq₁
  let lam : Fin 3 → I := fun i => ⟨l i, h₀ i, (hlo i).le⟩
  obtain ⟨p, hStable⟩ := mpr_marked_stable_near_independent P decode hSub e₂ e₃ h₂ h₃ hMono q ε hq₀ hq₁
    super hC hMark₂ hMark₃ hLoynes lam h₂₀ h₂q h₃₀ h₃q hLoad
  apply Set.mem_iUnion.mpr
  refine ⟨fun i => (p i : ℝ), h₀, fun i => (p i).2, ?_⟩
  rw [show mprLiteralBernoulliRateFamily l = mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat) from
    mpr_literal_bernoulli_rate_family_unit lam]
  exact hStable


/-- The unfavorable correlation bound extends to the actual closed union,
including points reached only as boundary limits. -/
theorem mpr_actual_union_subset_interaction_envelope (C : MprChannel 3)
    (q ε : I) (hq : 0 < (q : ℝ)) (hε : (ε : ℝ) < 1) (super : Bool)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then
      (if super then (if S.card = 1 then 1 else (ε : ℝ)) else (if S.card = 3 then (ε : ℝ) else 1)) else 0)
    (D : (Fin 3 → I) → PMF (Bool × Bool))
    (hD₂ : ∀ p, (D p).map Prod.fst = mprBernoulli (mprServiceProbability (p 1) q))
    (hD₃ : ∀ p, (D p).map Prod.snd = mprBernoulli (mprServiceProbability (p 2) q))
    (hSign : ∀ p, if super then servicePairDet (fun b => (D p b).toReal) ≤ 0 else
      0 ≤ servicePairDet (fun b => (D p b).toReal))
    (hK : ∀ p lam : Fin 3 → I, ∀ Q,
      (mprQueueKernel C (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
        (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
          mprInterfererKernel (lam 1) (lam 2) (D p) (mprQueuePair 1 2 Q)) :
    mprUnionRegion C mprLiteralBernoulliRateFamily ⊆ mprIndependentInteractionRegion super q ε := by
  rw [mpr_unionRegion_eq_stableRates]
  apply closure_minimal
  · intro l hl
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hl
    obtain ⟨h₀, hp, π, hπ⟩ := hp
    obtain ⟨h₁, hA⟩ := mpr_stable_bernoulli_arrival_law C true l p h₀ hp ⟨π, hπ⟩
    let L : Fin 3 → I := fun i => ⟨l i, h₀ i, h₁ i⟩
    let P : Fin 3 → I := fun i => ⟨p i, hp i⟩
    change mprLiteralBernoulliRateFamily l =
      mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat) at hA
    have hStable : mprStableAt C
        (mprProductArrivals (fun i => (mprBernoulli (L i)).map Bool.toNat))
        (fun i => (P i : ℝ)) (fun i => (P i).2) := by
      rw [← hA]
      exact ⟨π, hπ⟩
    have ⟨h₂, h₃, hOffer⟩ := mpr_unfavorable_actual_stable_outer C q ε hq super hC
      P L (D P) (hD₂ P) (hD₃ P) (hSign P) (hK P L) hStable
    refine ⟨h₀, h₂, h₃, ?_⟩
    cases super
    · change l 0 ≤ 1 - (1 - (ε : ℝ)) * (l 1 / q) * (l 2 / q)
      change l 0 ≤ 1 - (1 - (ε : ℝ)) * (l 1 * l 2 / (q : ℝ)^2) at hOffer
      have hprod : l 1 * l 2 / (q : ℝ)^2 = (l 1 / q) * (l 2 / q) := by
        rw [pow_two, div_mul_div_comm]
      rw [hprod] at hOffer
      linarith only [hOffer]
    · exact hOffer
  · rw [← mpr_independent_interaction_region_closure super q ε hq ε.2.1 hε]
    exact isClosed_closure

/-- When the correlation sign is unfavorable, the marked channel achieves
exactly the independent-service envelope in the closed union. -/
theorem mpr_unfavorable_marked_union_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3)) (hSub : ∀ w S, decode w S ⊆ S)
    (e₂ e₃ : Ω → Bool) (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (hMono : ∀ w, ∀ ⦃S T⦄, S ⊆ T → decode w T ∩ S ⊆ decode w S)
    (q ε : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1) (super : Bool)
    (hC : ∀ S, (mprChannelOfMarks P decode hSub).marginal S 0 = if 0 ∈ S then
      (if super then (if S.card = 1 then 1 else (ε : ℝ)) else (if S.card = 3 then (ε : ℝ) else 1)) else 0)
    (hMark₂ : ∀ p : Fin 3 → I,
      (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃).map Prod.fst =
        mprBernoulli (mprServiceProbability (p 1) q))
    (hMark₃ : ∀ p : Fin 3 → I,
      (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃).map Prod.snd =
        mprBernoulli (mprServiceProbability (p 2) q))
    (hSign : ∀ p : Fin 3 → I,
      let D := mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃
      if super then servicePairDet (fun b => (D b).toReal) ≤ 0 else
        0 ≤ servicePairDet (fun b => (D b).toReal))
    (hLoynes : MprLoynesInvariantInput) :
    mprUnionRegion (mprChannelOfMarks P decode hSub) mprLiteralBernoulliRateFamily =
      mprIndependentInteractionRegion super q ε := by
  apply Set.Subset.antisymm
  · exact mpr_actual_union_subset_interaction_envelope _ q ε hq₀ hε super hC
      (fun p => mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃)
      hMark₂ hMark₃ hSign (fun p lam Q => mpr_marked_queue_kernel_pair P decode hSub 1 2 e₂ e₃
        h₂ h₃ _ _ _ (mpr_bernoulli_product_arrivals_pair lam 1 2 (by decide)) _ _ Q)
  · exact mpr_interaction_envelope_subset_actual_union P decode hSub e₂ e₃ h₂ h₃ hMono
      q ε hq₀ hq₁ hε super hC hMark₂ hMark₃ hLoynes

/-- Negative ordinary correlation under supermodular interference leaves
the exact independent-service union unchanged. -/
theorem channelB_supermodular_actual_union_eq (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq : (q : ℝ) ≤ 1 / 2) (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) :
    mprUnionRegion (channelB q ε q.2.1 hq ε.2.1 ε.2.2) mprLiteralBernoulliRateFamily =
      mprIndependentInteractionRegion true q ε := by
  rw [channelB_marked q ε hq]
  apply mpr_unfavorable_marked_union_eq
    (mprIndependentPair (mprBernoulli ε) (mprTriMark q hq))
    channelBDecode (fun _ _ => Finset.filter_subset _ _)
    (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2))
    (fun _ _ => by simp [channelBDecode]) (fun _ _ => by simp [channelBDecode])
    channelB_decode_mono q ε hq₀ (hq.trans_lt (by norm_num)) hε true
  · intro S
    rw [← channelB_marked]
    simpa using (channels_AIB_identical_marginals q.2.1 q.2.2 hq ε.2.1 ε.2.2 S 0).2.2
  · intro p
    rw [channelB_service, mpr_negative_marks_fst]
  · intro p
    rw [channelB_service, mpr_negative_marks_snd]
  · intro p
    dsimp only
    have h : servicePairDet (fun b => (mprNegativeServiceMarks (p 1) (p 2) q hq b).toReal) ≤ 0 := by
      rw [mpr_negative_marks_det]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (p 1).2.1 (p 2).2.1) (sq_nonneg _))
    simpa only [ite_true, channelB_service] using h
  · exact hLoynes

/-- Positive ordinary correlation has the unfavorable sign when user one
can tolerate either interferer on its own. -/
theorem channelA_submodular_actual_union_eq (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) :
    mprUnionRegion (channelASubmodular q ε) mprLiteralBernoulliRateFamily =
      mprIndependentInteractionRegion false q ε := by
  let g := mprSubmodularDecode channelADecode Prod.fst
  let hs : ∀ w S, channelADecode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  change mprUnionRegion (mprChannelOfMarks _ g _) _ = _
  apply mpr_unfavorable_marked_union_eq
    (mprIndependentPair (mprBernoulli ε) (mprBernoulli q))
    g (fun _ _ => Finset.filter_subset _ _) Prod.snd Prod.snd
    (fun w S => (mpr_submodular_decode_ordinary channelADecode hs Prod.fst w S 1 (by decide)).trans
      (by simp [channelADecode]))
    (fun w S => (mpr_submodular_decode_ordinary channelADecode hs Prod.fst w S 2 (by decide)).trans
      (by simp [channelADecode]))
    (mpr_submodular_decode_monotone channelADecode hs channelA_decode_mono Prod.fst)
    q ε hq₀ hq₁ hε false
  · exact channelASubmodular_first q ε
  · intro p
    rw [channelA_service, mpr_positive_marks_fst]
  · intro p
    rw [channelA_service, mpr_positive_marks_snd]
  · intro p
    dsimp only
    have h : 0 ≤ servicePairDet (fun b => (mprPositiveServiceMarks (p 1) (p 2) q b).toReal) := by
      rw [mpr_positive_marks_det]
      exact mul_nonneg (mul_nonneg (mul_nonneg q.2.1 (sub_nonneg.mpr q.2.2)) (p 1).2.1) (p 2).2.1
    simpa only [if_neg Bool.false_ne_true, channelA_service] using h
  · exact hLoynes

/-- Independent ordinary reception gives the submodular reference envelope. -/
theorem channelI_submodular_actual_union_eq (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq₁ : (q : ℝ) < 1) (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) :
    mprUnionRegion (channelISubmodular q ε) mprLiteralBernoulliRateFamily =
      mprIndependentInteractionRegion false q ε := by
  let g := mprSubmodularDecode channelIDecode Prod.fst
  let hs : ∀ w S, channelIDecode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  change mprUnionRegion (mprChannelOfMarks _ g _) _ = _
  apply mpr_unfavorable_marked_union_eq
    (mprIndependentPair (mprBernoulli ε) (mprIndependentPair (mprBernoulli q) (mprBernoulli q)))
    g (fun _ _ => Finset.filter_subset _ _) (fun w => w.2.1) (fun w => w.2.2)
    (fun w S => (mpr_submodular_decode_ordinary channelIDecode hs Prod.fst w S 1 (by decide)).trans
      (by simp [channelIDecode]))
    (fun w S => (mpr_submodular_decode_ordinary channelIDecode hs Prod.fst w S 2 (by decide)).trans
      (by simp [channelIDecode]))
    (mpr_submodular_decode_monotone channelIDecode hs channelI_decode_mono Prod.fst)
    q ε hq₀ hq₁ hε false
  · exact channelISubmodular_first q ε
  · intro p
    rw [channelI_service, mpr_independent_pair_fst]
  · intro p
    rw [channelI_service, mpr_independent_pair_snd]
  · intro p
    dsimp only
    have h : ∀ U V : PMF Bool, 0 ≤ servicePairDet (fun b => (mprIndependentPair U V b).toReal) := by
      intro U V
      rw [mpr_paired_service_det, mpr_independent_pair_fst, mpr_independent_pair_snd,
        mpr_independent_pair_apply, ENNReal.toReal_mul, sub_self]
    simpa only [if_neg Bool.false_ne_true, channelI_service] using
      h (mprBernoulli (mprServiceProbability (p 1) q)) (mprBernoulli (mprServiceProbability (p 2) q))
  · exact hLoynes

/-- The submodular capture region contains the exact independent envelope
and a strict witness above it. -/
theorem channelB_submodular_actual_strict (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq : (q : ℝ) ≤ 1 / 2) (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) :
    mprIndependentInteractionRegion false q ε ⊂
      mprUnionRegion (channelBSubmodular q ε hq) mprLiteralBernoulliRateFamily := by
  let P := mprIndependentPair (mprBernoulli ε) (mprTriMark q hq)
  let g := mprSubmodularDecode channelBDecode Prod.fst
  let hs : ∀ w S, channelBDecode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  have hq₁ : (q : ℝ) < 1 := hq.trans_lt (by norm_num)
  have hIncl : mprIndependentInteractionRegion false q ε ⊆
      mprUnionRegion (channelBSubmodular q ε hq) mprLiteralBernoulliRateFamily := by
    change _ ⊆ mprUnionRegion (mprChannelOfMarks P g _) mprLiteralBernoulliRateFamily
    apply mpr_interaction_envelope_subset_actual_union P g
      (fun _ _ => Finset.filter_subset _ _) (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2))
      (fun w S => (mpr_submodular_decode_ordinary channelBDecode hs Prod.fst w S 1 (by decide)).trans
        (by simp [channelBDecode]))
      (fun w S => (mpr_submodular_decode_ordinary channelBDecode hs Prod.fst w S 2 (by decide)).trans
        (by simp [channelBDecode]))
      (mpr_submodular_decode_monotone channelBDecode hs channelB_decode_mono Prod.fst)
      q ε hq₀ hq₁ hε false
    · exact channelBSubmodular_first q ε hq
    · intro p
      change ((mprMarkInterfererLaw _ _ _ 1 2 _ _).map Prod.fst) = _
      rw [show mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2
        (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2)) =
        mprNegativeServiceMarks (p 1) (p 2) q hq from channelB_service p q ε hq, mpr_negative_marks_fst]
    · intro p
      change ((mprMarkInterfererLaw _ _ _ 1 2 _ _).map Prod.snd) = _
      rw [show mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2
        (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2)) =
        mprNegativeServiceMarks (p 1) (p 2) q hq from channelB_service p q ε hq, mpr_negative_marks_snd]
    · exact hLoynes
  let δ : ℝ := (1 - (ε : ℝ)) * (q : ℝ)^2 / 32
  have hδ : 0 < δ := by
    exact div_pos (mul_pos (sub_pos.mpr hε) (sq_pos_of_pos hq₀)) (by norm_num)
  let l := (![1 - (1 - (ε : ℝ)) / 4 + δ, (q : ℝ) / 2, (q : ℝ) / 2] : Fin 3 → ℝ)
  have hLo (i : Fin 3) : 0 ≤ l i := by
    fin_cases i
    · change 0 ≤ 1 - (1 - (ε : ℝ)) / 4 + δ
      linarith only [ε.2.1, hδ]
    · exact div_nonneg q.2.1 (by norm_num)
    · exact div_nonneg q.2.1 (by norm_num)
  have hHi (i : Fin 3) : l i < 1 := by
    fin_cases i
    · change 1 - (1 - (ε : ℝ)) / 4 + δ < 1
      have hSq : (q : ℝ)^2 ≤ 1 := by
        rw [pow_two]
        exact mul_le_one₀ q.2.2 q.2.1 q.2.2
      have h := mul_le_mul_of_nonneg_left hSq (sub_nonneg.mpr ε.2.2)
      dsimp only [δ]
      linarith only [h, hε]
    · change (q : ℝ) / 2 < 1
      linarith only [hq]
    · change (q : ℝ) / 2 < 1
      linarith only [hq]
  let L : Fin 3 → I := fun i => ⟨l i, hLo i, (hHi i).le⟩
  have hLoad : (L 0 : ℝ) <
      1 - (1 - (ε : ℝ)) * ((L 1 : ℝ) * L 2 / (q : ℝ)^2) +
        (1 - (ε : ℝ)) * ((L 1 : ℝ) * (q - (L 1 : ℝ)) * L 2 * (q - (L 2 : ℝ)) / (q : ℝ)^2) := by
    change 1 - (1 - (ε : ℝ)) / 4 + δ <
      1 - (1 - (ε : ℝ)) * (((q : ℝ) / 2) * ((q : ℝ) / 2) / (q : ℝ)^2) +
        (1 - (ε : ℝ)) * (((q : ℝ) / 2) * ((q : ℝ) - (q : ℝ) / 2) *
          ((q : ℝ) / 2) * ((q : ℝ) - (q : ℝ) / 2) / (q : ℝ)^2)
    have hProd : ((q : ℝ) / 2) * ((q : ℝ) / 2) / (q : ℝ)^2 = 1 / 4 := by
      field_simp [hq₀.ne']
      <;> ring
    have hGap : ((q : ℝ) / 2) * ((q : ℝ) - (q : ℝ) / 2) *
        ((q : ℝ) / 2) * ((q : ℝ) - (q : ℝ) / 2) / (q : ℝ)^2 = (q : ℝ)^2 / 16 := by
      field_simp [hq₀.ne']
      <;> ring
    rw [hProd, hGap]
    nlinarith only [hδ, show δ = (1 - (ε : ℝ)) * (q : ℝ)^2 / 32 from rfl]
  have hStable := channelB_submodular_actual_persistent_stable q ε hq₀ hq hLoynes L
    (by change 0 < (q : ℝ) / 2; linarith) (by change (q : ℝ) / 2 < q; linarith)
    (by change 0 < (q : ℝ) / 2; linarith) (by change (q : ℝ) / 2 < q; linarith) hLoad
  refine Set.ssubset_iff_subset_ne.mpr ⟨hIncl, ?_⟩
  intro he
  have hMem : l ∈ mprUnionRegion (channelBSubmodular q ε hq) mprLiteralBernoulliRateFamily := by
    rw [mpr_unionRegion_eq_stableRates]
    apply subset_closure
    apply Set.mem_iUnion.mpr
    refine ⟨fun _ => 1, hLo, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [show mprLiteralBernoulliRateFamily l = _ from mpr_literal_bernoulli_rate_family_unit L]
    exact hStable
  rw [← he] at hMem
  have hContr := hMem.2.2.2
  change 1 - (1 - (ε : ℝ)) / 4 + δ ≤
    1 - (1 - (ε : ℝ)) * (((q : ℝ) / 2) / q) * (((q : ℝ) / 2) / q) at hContr
  have hHalf : ((q : ℝ) / 2) / q = 1 / 2 := by field_simp [hq₀.ne']
  rw [hHalf] at hContr
  linarith only [hδ, hContr]

/-- The actual ALOHA union regions reverse the favorable correlation sign
between the supermodular and submodular first-user reception rules. -/
theorem channelAIB_actual_union_duality (q ε : I) (hq₀ : 0 < (q : ℝ))
    (hq : (q : ℝ) ≤ 1 / 2) (hε : (ε : ℝ) < 1) (hLoynes : MprLoynesInvariantInput) :
    let A := channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    let J := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    let B := channelB q ε q.2.1 hq ε.2.1 ε.2.2
    (mprUnionRegion B mprLiteralBernoulliRateFamily = mprUnionRegion J mprLiteralBernoulliRateFamily ∧
      mprUnionRegion J mprLiteralBernoulliRateFamily ⊂ mprUnionRegion A mprLiteralBernoulliRateFamily) ∧
      (mprUnionRegion (channelASubmodular q ε) mprLiteralBernoulliRateFamily =
        mprUnionRegion (channelISubmodular q ε) mprLiteralBernoulliRateFamily ∧
        mprUnionRegion (channelISubmodular q ε) mprLiteralBernoulliRateFamily ⊂
          mprUnionRegion (channelBSubmodular q ε hq) mprLiteralBernoulliRateFamily) := by
  intro A J B
  have hq₁ : (q : ℝ) < 1 := hq.trans_lt (by norm_num)
  have hB := channelB_supermodular_actual_union_eq q ε hq₀ hq hε hLoynes
  have hJ := (channelI_actual_regions_at true q ε hq₀ hq₁ hε hLoynes).2
  have hSame : mprIndependentInteractionRegion true q ε = channelIStabSet q ε := rfl
  have ⟨hFixed, hStrict, hSubset⟩ := channelAI_actual_region_separation q ε hq₀ hq₁ hε hLoynes true
  have hAs := channelA_submodular_actual_union_eq q ε hq₀ hq₁ hε hLoynes
  have hJs := channelI_submodular_actual_union_eq q ε hq₀ hq₁ hε hLoynes
  refine ⟨⟨hB.trans (hSame.trans hJ.symm), ?_⟩, ⟨hAs.trans hJs.symm, ?_⟩⟩
  · change mprUnionRegion J mprLiteralBernoulliRateFamily =
      mprFixedRegion J mprLiteralBernoulliRateFamily (fun _ => 1) at hFixed
    rw [hFixed]
    exact hStrict.trans_subset hSubset
  · rw [hJs]
    exact channelB_submodular_actual_strict q ε hq₀ hq hε hLoynes

open Lean Elab Command in
run_cmd do
  for n in [``mpr_independent_interaction_region_closure, ``mpr_unfavorable_actual_stable_outer,
      ``mpr_marked_stable_near_independent,
      ``channelB_submodular_actual_persistent_stable, ``mpr_interaction_envelope_subset_actual_union,
      ``mpr_actual_union_subset_interaction_envelope, ``mpr_unfavorable_marked_union_eq,
      ``channelB_supermodular_actual_union_eq, ``channelA_submodular_actual_union_eq,
      ``channelI_submodular_actual_union_eq, ``channelB_submodular_actual_strict,
      ``channelAIB_actual_union_duality] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
