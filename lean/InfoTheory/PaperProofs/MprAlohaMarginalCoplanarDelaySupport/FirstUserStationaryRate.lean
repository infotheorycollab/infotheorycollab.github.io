import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FirstUserPotentialService
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import Lean.Util.CollectAxioms

/-! Actual stationary throughput bounded by offered service. -/

open MeasureTheory Set unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- A stationary arrival mean equals the expected marginal reception evaluated
on the actual independent access marks and current busy queues. -/
theorem mpr_stationary_expected_reception {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C arrivals p hp) = π)
    (hArr : ∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) arrivals.toMeasure)
    (i : Fin N) :
    (∫ a, (a i : ℝ) ∂arrivals.toMeasure) =
      mprExpectation π (fun Q => mprExpectation (mprAttemptsPMF p hp)
        (fun B => C.marginal (mprTransmitSet Q B) i)) := by
  let P := mprSlotLaw C arrivals π p hp
  let T (z : (Fin N → ℕ) × (Fin N → Bool)) := mprTransmitSet z.1 z.2
  let m (S : Finset (Fin N)) := C.marginal S i
  have hm (S : Finset (Fin N)) : m S ∈ Icc (0 : ℝ) 1 :=
    ⟨C.marginal_nonneg S i, C.marginal_le_one S i⟩
  have hTx : P.map mprSlotTransmit = (mprTaggedBind π (fun _ => mprAttemptsPMF p hp)).map T := by
    rw [← mprSlotLaw_map_queue_bits C arrivals π p hp, PMF.map_comp] <;> rfl
  have hw (S : Finset (Fin N)) :
      ((P.map mprSlotTransmit) S).toReal = P.toMeasure.real {z | mprSlotTransmit z = S} := by
    rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton S), measureReal_def,
      PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (MeasurableSet.singleton S)] <;> rfl
  calc
    _ = mprExpectation (P.map mprSlotTransmit) m := by
      rw [mpr_invariant_flow_balance_weights C arrivals π p hp hInv hArr i]
      simp only [mprExpectation, tsum_fintype, hw, P, m, C.vertex_eq_marginal]
    _ = _ := by
      rw [hTx, mpr_expectation_map _ _ _ hm]
      rw [mprTaggedBind, mpr_expectation_bind _ _ _ (fun z => hm (T z))]
      apply congrArg (mprExpectation π)
      funext Q
      rw [mpr_expectation_map _ _ _ (fun z => hm (T z))] <;> rfl

/-- Positive probability of a zero arrival rules out stationary arrival
mean one. At equality, a minimum queue length in the invariant support
would admit a supported departure with no arrival. -/
theorem mpr_stationary_arrival_lt_one_of_zero {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C arrivals p hp) = π)
    (hArr : ∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) arrivals.toMeasure)
    (i : Fin N) (ha₀ : ∃ a ∈ arrivals.support, a i = 0) :
    (∫ a, (a i : ℝ) ∂arrivals.toMeasure) < 1 := by
  classical
  let P := mprAttemptsPMF p hp
  let f (Q : Fin N → ℕ) (B : Fin N → Bool) := C.marginal (mprTransmitSet Q B) i
  have hf (Q : Fin N → ℕ) (B : Fin N → Bool) : f Q B ∈ Icc (0 : ℝ) 1 :=
    ⟨C.marginal_nonneg _ _, C.marginal_le_one _ _⟩
  have hG (Q : Fin N → ℕ) : mprExpectation P (f Q) ∈ Icc (0 : ℝ) 1 :=
    mpr_expectation_unit _ _ (hf Q)
  rw [mpr_stationary_expected_reception C arrivals π p hp hInv hArr i]
  change mprExpectation π (fun Q => mprExpectation P (f Q)) < 1
  apply lt_of_le_of_ne (mpr_expectation_unit _ _ hG).2
  intro hE
  have hmin : ∃ n : ℕ, ∃ Q ∈ π.support, Q i = n := by
    obtain ⟨Q, hQ⟩ := π.support_nonempty
    exact ⟨Q i, Q, hQ, rfl⟩
  obtain ⟨Q, hQ, hQi⟩ := Nat.find_spec hmin
  obtain ⟨B, hB⟩ := P.support_nonempty
  have hQone := mpr_expectation_one_on_support π _ hG hE Q hQ
  have hm : C.marginal (mprTransmitSet Q B) i = 1 :=
    mpr_expectation_one_on_support P _ (hf Q) hQone B hB
  have hnon : C.marginal (mprTransmitSet Q B) i ≠ 0 := by rw [hm]; norm_num
  unfold MprChannel.marginal at hnon
  obtain ⟨R, hR, hmass⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnon
  have hR' : R ∈ (mprReceptionPMF C (mprTransmitSet Q B)).support := by
    rw [PMF.mem_support_iff, mprReceptionPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (C.nonneg _ _) hmass.symm)).ne'
  obtain ⟨hsub, hi⟩ := Finset.mem_filter.mp hR
  have hpos : 0 < Q i := ((mem_mprTransmitSet Q B i).mp (Finset.mem_powerset.mp hsub hi)).1
  obtain ⟨a, ha, hzero⟩ := ha₀
  have hnext : queueStep Q R a ∈ π.support := by
    rw [← hInv]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨Q, hQ,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨B, hB,
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨R, hR',
          (PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩⟩⟩⟩
  have hmin' : Nat.find hmin ≤ (queueStep Q R a) i :=
    Nat.find_min' hmin ⟨queueStep Q R a, hnext, rfl⟩
  have hstep : Q i ≤ (queueStep Q R a) i := hQi.le.trans hmin'
  simp [queueStep, hi, hzero] at hstep
  omega

/-- Stationary first-user throughput is bounded by the actual service offered
with its queue held nonempty. -/
theorem mpr_first_user_stationary_offer_upper (C : MprChannel 3)
    (arrivals π : PMF (Fin 3 → ℕ)) (p : Fin 3 → I)
    (hInv : π.bind (mprQueueKernel C arrivals (fun k => (p k : ℝ)) (fun k => (p k).2)) = π)
    (hArr : ∀ i, Integrable (fun a : Fin 3 → ℕ => (a i : ℝ)) arrivals.toMeasure) :
    (∫ a, (a 0 : ℝ) ∂arrivals.toMeasure) ≤ mprExpectation π (fun Q => mprExpectation
      (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
      C.marginal (mprTransmitSet (Function.update Q 0 1) B) 0)) := by
  let P := mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)
  let F (Q : Fin 3 → ℕ) (B : Fin 3 → Bool) := C.marginal (mprTransmitSet Q B) 0
  let G (Q : Fin 3 → ℕ) (B : Fin 3 → Bool) :=
    C.marginal (mprTransmitSet (Function.update Q 0 1) B) 0
  have hF (Q : Fin 3 → ℕ) (B : Fin 3 → Bool) : F Q B ∈ Icc (0 : ℝ) 1 :=
    ⟨C.marginal_nonneg _ _, C.marginal_le_one _ _⟩
  have hG (Q : Fin 3 → ℕ) (B : Fin 3 → Bool) : G Q B ∈ Icc (0 : ℝ) 1 :=
    ⟨C.marginal_nonneg _ _, C.marginal_le_one _ _⟩
  have hle (Q : Fin 3 → ℕ) (B : Fin 3 → Bool) : F Q B ≤ G Q B := by
    by_cases hQ : Q 0 = 0
    · have hmem : (0 : Fin 3) ∉ mprTransmitSet Q B := by simp [hQ]
      change C.marginal (mprTransmitSet Q B) 0 ≤ G Q B
      rw [C.marginal_eq_zero_of_not_mem hmem]
      exact (hG Q B).1
    · have hT : mprTransmitSet Q B = mprTransmitSet (Function.update Q 0 1) B := by
        ext k
        by_cases h : k = 0
        · subst k
          simp [Nat.pos_of_ne_zero hQ]
        · simp [Function.update_of_ne h]
      exact le_of_eq (congrArg (fun S => C.marginal S 0) hT)
  rw [mpr_stationary_expected_reception C arrivals π _ _ hInv hArr]
  change mprExpectation π (fun Q => mprExpectation P (F Q)) ≤ _
  exact mpr_expectation_mono π (fun Q => mprExpectation P (F Q))
    (fun Q => mprExpectation P (G Q))
    (fun Q => (mpr_expectation_unit _ _ (hF Q)).1)
    (fun Q => mpr_expectation_unit _ _ (hG Q))
    (fun Q => mpr_expectation_mono _ _ _ (fun B => (hF Q B).1) (hG Q) (hle Q))

theorem mpr_first_user_stationary_offer_pair_upper (C : MprChannel 3)
    (arrivals π : PMF (Fin 3 → ℕ)) (p : Fin 3 → I)
    (hInv : π.bind (mprQueueKernel C arrivals (fun k => (p k : ℝ)) (fun k => (p k).2)) = π)
    (hArr : ∀ i, Integrable (fun a : Fin 3 → ℕ => (a i : ℝ)) arrivals.toMeasure) :
    (∫ a, (a 0 : ℝ) ∂arrivals.toMeasure) ≤ mprExpectation (π.map (fun Q => (Q 1, Q 2)))
      (fun z => mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
        (fun B => C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0)) := by
  have hTest (z : ℕ × ℕ) : mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0) ∈ Icc (0 : ℝ) 1 :=
    mpr_expectation_unit _ _ (fun _ => ⟨C.marginal_nonneg _ _, C.marginal_le_one _ _⟩)
  rw [mpr_expectation_map _ _ _ hTest]
  have hU (Q : Fin 3 → ℕ) : (![1,Q 1,Q 2] : Fin 3 → ℕ) = Function.update Q 0 1 := by
    funext i
    fin_cases i <;> simp
  simpa only [hU] using mpr_first_user_stationary_offer_upper C arrivals π p hInv hArr

/-- The offered-service upper bound in the single-interferer capture case. -/
theorem mpr_first_user_stationary_rate_upper (C : MprChannel 3) (ε : I)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0)
    (arrivals π : PMF (Fin 3 → ℕ)) (p : Fin 3 → I)
    (hInv : π.bind (mprQueueKernel C arrivals (fun k => (p k : ℝ)) (fun k => (p k).2)) = π)
    (hArr : ∀ i, Integrable (fun a : Fin 3 → ℕ => (a i : ℝ)) arrivals.toMeasure) :
    (∫ a, (a 0 : ℝ) ∂arrivals.toMeasure) ≤ mprExpectation π (fun Q =>
      (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (p 1 : ℝ) * (if 0 < Q 1 then 1 else 0)) *
        (1 - (p 2 : ℝ) * (if 0 < Q 2 then 1 else 0)))) := by
  simpa only [mpr_first_user_potential_service C ε hC p] using
    mpr_first_user_stationary_offer_upper C arrivals π p hInv hArr

open Lean Elab Command in
run_cmd do
  for n in [``mpr_stationary_expected_reception, ``mpr_stationary_arrival_lt_one_of_zero,
      ``mpr_first_user_stationary_offer_upper, ``mpr_first_user_stationary_offer_pair_upper,
      ``mpr_first_user_stationary_rate_upper] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
