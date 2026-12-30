import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy

/-! The subcritical output asymptotic yields a sufficiently sharp lower
survival envelope for the retained mass argument. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem DistN.surv_ge_of_geometric_lower (P : DistN) {c A : ℝ} (hc : 0 < c)
    (N : ℕ) (h : ∀ t, N < t → A * Real.exp (-c * (t : ℝ)) ≤ P.p t) :
    A / (1 - Real.exp (-c)) * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) ≤ P.surv N := by
  let K := Real.exp (-c * ((N + 1 : ℕ) : ℝ))
  let β := Real.exp (-c)
  have hGeo : HasSum (fun k : ℕ => β ^ k) (1 - β)⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hLe (k : ℕ) : (A * K) * β ^ k ≤ P.p (k + (N + 1)) := by
    refine (show (A * K) * β ^ k = A * Real.exp (-c * ((k + (N + 1) : ℕ) : ℝ)) from ?_).le.trans
      (h _ (by omega))
    rw [Nat.cast_add, mul_add, Real.exp_add, show -c * (k : ℝ) = (k : ℝ) * -c by ring,
      Real.exp_nat_mul]
    unfold K β
    ring
  have hLower := (hGeo.mul_left (A * K)).summable.tsum_le_tsum hLe (P.surv_hasSum N).summable
  rw [(P.surv_hasSum N).tsum_eq, (hGeo.mul_left (A * K)).tsum_eq] at hLower
  exact (show A / (1 - β) * K = A * K * (1 - β)⁻¹ from by ring).le.trans hLower

/-- For any ratio larger than `(1-β)/β`, the subcritical pointwise tail
bounds provide output and survival envelopes with strict ratio headroom. -/
theorem exists_subcritical_tail_envelope {a c k : ℝ} (hc : 0 < c) (hca : c < a)
    (hk : (1 - Real.exp (-c)) / Real.exp (-c) < k) (P : DistN) {A C : ℝ} (hA : 0 < A)
    (T : ℕ) (hTail : ∀ t : ℕ, T ≤ t → A * Real.exp (-c * (t : ℝ)) *
      (1 - C * (t : ℝ) * Real.exp (-(a - c) * (t : ℝ))) ≤ P.p t ∧
        P.p t ≤ A * Real.exp (-c * (t : ℝ))) :
    ∃ D : ℝ, 0 < D ∧ A < k * D ∧ ∃ N₀ : ℕ, ∀ j : ℕ, N₀ ≤ j →
      P.p j ≤ A * (Real.exp (-c)) ^ j ∧ D * (Real.exp (-c)) ^ j ≤ P.surv j := by
  let β := Real.exp (-c)
  let B := A * β / (1 - β)
  have hβ : 0 < β := Real.exp_pos _
  have hβ1 : β < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hk0 : 0 < k := (div_pos h1β hβ).trans hk
  have hB : 0 < B := div_pos (mul_pos hA hβ) h1β
  have hAB : A < k * B := by
    have h := (div_lt_iff₀ hβ).mp hk
    change A < k * (A * β / (1 - β))
    rw [← mul_div_assoc, lt_div_iff₀ h1β]
    nlinarith only [mul_lt_mul_of_pos_left h hA]
  let D := (A / k + B) / 2
  have hDB : A / k < B := (div_lt_iff₀ hk0).mpr (by simpa only [mul_comm B] using hAB)
  have hD : 0 < D := half_pos (add_pos (div_pos hA hk0) hB)
  have hAD : A < k * D := by
    rw [mul_comm k]
    exact (div_lt_iff₀ hk0).mp (by unfold D; linarith only [hDB])
  let η := D / B
  have hη : 0 < η := div_pos hD hB
  have hη1 : η < 1 := (div_lt_one hB).mpr (by unfold D; linarith only [hDB])
  have hErr : Tendsto (fun t : ℕ => C * (t : ℝ) * Real.exp (-(a - c) * (t : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a - c) (sub_pos.mpr hca)
    simpa only [Function.comp_def, Real.rpow_one, mul_zero, mul_assoc] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hErr.eventually (gt_mem_nhds (sub_pos.mpr hη1)))
  have hPow (j : ℕ) : Real.exp (-c * (j : ℝ)) = β ^ j := by
    rw [mul_comm (-c), Real.exp_nat_mul]
  refine ⟨D, hD, hAD, max T J, fun j hj => ⟨?_, ?_⟩⟩
  · rw [← hPow]
    exact (hTail j ((le_max_left _ _).trans hj)).2
  · have hLow (t : ℕ) (ht : j < t) : (η * A) * Real.exp (-c * (t : ℝ)) ≤ P.p t := by
      have he := hJ t ((le_max_right _ _).trans (hj.trans ht.le))
      calc
        _ = (A * Real.exp (-c * (t : ℝ))) * η := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [he])
          (mul_nonneg hA.le (Real.exp_pos _).le)).trans (hTail t ((le_max_left _ _).trans (hj.trans ht.le))).1
    have h := P.surv_ge_of_geometric_lower hc j hLow
    have hId : (η * A / (1 - β)) * β = D := by
      have he : η * B = D := div_mul_cancel₀ _ hB.ne'
      rw [← he]
      unfold B
      ring
    have hFactor : η * A / (1 - β) * Real.exp (-c * ((j + 1 : ℕ) : ℝ)) = D * β ^ j := by
      rw [hPow, pow_succ]
      calc
        _ = (η * A / (1 - β) * β) * β ^ j := by ring
        _ = _ := by rw [hId]
    rw [hFactor] at h
    exact h

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_subcritical_tail_envelope
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_subcritical_tail_envelope depends on disallowed axioms: {extra}"
