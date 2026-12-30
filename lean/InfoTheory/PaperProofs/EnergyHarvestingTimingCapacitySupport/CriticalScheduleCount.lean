import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ApproximateScheduleDeletion
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCostRemoval
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SchedulePrefixVisitBound

/-! A schedule whose Bellman slacks are uniformly small cannot cover a large
fraction of a suitably chosen finite prefix in the critical regime. -/

noncomputable section

open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The deletion penalty for first gaps at most `4m`. -/
def criticalShortPenalty (q : ℝ) (m : ℕ) : ℝ := -Real.log (1 - q * xGrid q (4 * m))

theorem criticalShortPenalty_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    0 < criticalShortPenalty q m := by
  have hx : 0 < xGrid q (4 * m) := xGrid_pos hq1 _
  have hx1 : xGrid q (4 * m) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq1.le) (by linarith only [hq0])
  exact neg_pos.mpr (Real.log_neg (sub_pos.mpr ((mul_le_of_le_one_right hq0.le hx1).trans_lt hq1))
    (sub_lt_self _ (mul_pos hq0 hx)))

/-- For sufficiently cheap edges, each short step still has nearly its
full deletion penalty. A fixed cost threshold suffices on a finite prefix. -/
theorem Continuation.critical_prefix_card_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (V z : ℕ → ℝ) (hSlack : ∀ i j, i < j → 0 ≤ edgeSlack q V z i j) (S : Continuation 0)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {span : ℝ}
    (hSpan : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → z i - z j ≤ span)
    (hSize : span / criticalShortPenalty q m + (N : ℝ) / (4 * (m : ℝ)) + 2 < (N : ℝ) / (m : ℝ))
    (hGood : S ∉ overCost (edgeSlack q V z)
      (criticalShortPenalty q m * (q * xGrid q N) / (2 * ((N : ℝ) + 1)))) :
    (((Finset.Icc 1 N).filter (fun t => ∃ k, S.s k = t)).card : ℝ) < (N : ℝ) / (m : ℝ) := by
  let δ := criticalShortPenalty q m
  let d := 4 * m
  let η := δ / ((N : ℝ) + 1)
  let τ := δ * (q * xGrid q N) / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := criticalShortPenalty_pos hq0 hq1 m
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have hη : 0 ≤ η := div_nonneg hδ.le hN1.le
  have hAssign (k : ℕ) : edgeSlack q V z (S.s k) (S.s (k + 1)) ≤ τ :=
    le_of_not_gt (fun hk => hGood ⟨k, hk⟩)
  obtain ⟨K, hLast, hNext, _⟩ := S.exists_edge_firstAttempt (g := N + 1) (by omega)
  have hLastN : S.s K ≤ N := by omega
  have hCard : (((Finset.Icc 1 N).filter (fun t => ∃ k, S.s k = t)).card : ℝ) ≤ (K : ℝ) :=
    Nat.cast_le.mpr (S.prefix_visit_card_le (by omega : N < S.s (K + 1)))
  by_cases hK : K = 0
  · rw [hK, Nat.cast_zero] at hCard
    exact hCard.trans_lt (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hK₁ : 1 ≤ K := by omega
  have hS₁ : 1 ≤ S.s 1 := by
    have h := S.strictMono Nat.zero_lt_one
    rw [S.start_eq] at h
    exact h
  have hSpan' := hSpan (S.s 1) (S.s K) hS₁
    ((S.strictMono.monotone hK₁).trans hLastN) (hS₁.trans (S.strictMono.monotone hK₁)) hLastN
  have hSteps (k : ℕ) (hk : k < K - 1) :
      -η ≤ z (S.s (k + 1)) - z (S.s (k + 2)) ∧
        (S.s (k + 1) - S.s k ≤ d → δ - η ≤ z (S.s (k + 1)) - z (S.s (k + 2))) := by
    let i := S.s k
    let t := S.s (k + 1)
    let j := S.s (k + 2)
    have hit : i < t := S.strictMono (Nat.lt_succ_self _)
    have htj : t < j := S.strictMono (Nat.lt_succ_self _)
    have hiN : i ≤ N := (S.strictMono.monotone (by omega : k ≤ K)).trans hLastN
    have hW : q * xGrid q N ≤ edgeWeight q i t :=
      (mul_le_mul_of_nonneg_left ((xGrid_strictAnti hq0 hq1).antitone hiN) hq0.le).trans
        (edgeWeight_ge_first_slot hq0 hq1 hit)
    have hErr : (edgeSlack q V z i t + edgeSlack q V z t j) / edgeWeight q i t ≤ η := by
      apply (div_le_iff₀ (edgeWeight_pos hq0 hq1 hit)).mpr
      have hComp := mul_le_mul_of_nonneg_left hW hη
      have hEq : τ + τ = η * (q * xGrid q N) := by
        unfold τ η
        field_simp [hN1.ne'] <;> ring
      have h₁ : edgeSlack q V z i t ≤ τ := hAssign k
      have h₂ : edgeSlack q V z t j ≤ τ := hAssign (k + 1)
      linarith only [h₁, h₂, hComp, hEq]
    have hD := local_deletion_bound_with_slack hq0 hq1 V z hit htj (hSlack i j (hit.trans htj))
    change -η ≤ z t - z j ∧ (t - i ≤ d → δ - η ≤ z t - z j)
    exact ⟨by linarith only [hD.1, hD.2.1, hErr], fun hd => by
      have hPenalty := hD.2.2 d hd
      change δ ≤ _ at hPenalty
      linarith only [hPenalty, hD.2.1, hErr]⟩
  have hCount := S.prefix_visit_bound_of_deletion z hK₁ hLastN (show 0 < d from by unfold d; omega)
    hδ hη hSpan' hSteps
  have hηN : (N : ℝ) * η ≤ δ := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ hN1]
    linarith only [hδ]
  have hCount' : (K : ℝ) ≤ span / δ + (N : ℝ) / (4 * (m : ℝ)) + 2 := by
    have hScale := div_le_div_of_nonneg_right hηN hδ.le
    rw [div_self hδ.ne'] at hScale
    rw [add_div] at hCount
    simp only [d, Nat.cast_mul, Nat.cast_ofNat] at hCount
    linarith only [hCount, hScale]
  exact (hCard.trans hCount').trans_lt hSize

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``criticalShortPenalty_pos, ``Continuation.critical_prefix_card_lt] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
