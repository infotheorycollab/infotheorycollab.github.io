import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalSlotWindow

/-! Output-tail and physical continuation budgets at the subcritical exponent. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Summing a geometric output envelope gives the survival mass at the
same exponential rate. -/
theorem DistN.surv_le_of_geometric_upper (P : DistN) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (N : ℕ) (h : ∀ t, N < t → P.p t ≤ A * Real.exp (-c * (t : ℝ))) :
    P.surv N ≤ A / (1 - Real.exp (-c)) * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) := by
  let K := Real.exp (-c * ((N + 1 : ℕ) : ℝ))
  let β := Real.exp (-c)
  have hGeo : HasSum (fun k : ℕ => β ^ k) (1 - β)⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hLe (k : ℕ) : P.p (k + (N + 1)) ≤ (A * K) * β ^ k := by
    refine (h _ (by omega)).trans_eq ?_
    rw [Nat.cast_add, mul_add, Real.exp_add, show -c * (k : ℝ) = (k : ℝ) * -c by ring,
      Real.exp_nat_mul]
    unfold K β
    ring
  have hUpper := (P.surv_hasSum N).summable.tsum_le_tsum hLe (hGeo.mul_left (A * K)).summable
  rw [(P.surv_hasSum N).tsum_eq, (hGeo.mul_left (A * K)).tsum_eq] at hUpper
  exact hUpper.trans_eq (by change A * K * (1 - β)⁻¹ = A / (1 - β) * K; ring)

/-- The verified clipping and residual estimate is bounded by a constant
multiple of the subcritical output scale `exp(-c * m)`. -/
theorem exists_subcritical_clipping_budget {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hca : c < aParam q) : ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ,
      let ε := xGrid q m
      ε * (1 - Real.log ε + Real.log (1 / q)) + c * (ε / q) ≤ K * Real.exp (-c * (m : ℝ)) := by
  let a := aParam q
  let d := a - c
  let A := 1 + Real.log (1 / q) + c / q
  have ha : 0 < a := aParam_pos hq0 hq1
  have hd : 0 < d := sub_pos.mpr hca
  have hLog : 0 ≤ Real.log (1 / q) := Real.log_nonneg ((one_le_div hq0).mpr hq1.le)
  have hA : 0 < A := by unfold A; positivity
  let K := A + a / d
  refine ⟨K, add_pos hA (div_pos ha hd), fun m => ?_⟩
  dsimp only
  rw [xGrid_eq_exp_aParam hq1, Real.log_exp]
  have hExp : Real.exp (-a * (m : ℝ)) = Real.exp (-c * (m : ℝ)) * Real.exp (-d * (m : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [d]
    ring
  have hE1 : Real.exp (-d * (m : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Nat.cast_nonneg _))
  have hD : (m : ℝ) * Real.exp (-d * (m : ℝ)) ≤ 1 / d := by
    rw [show -d * (m : ℝ) = -(d * (m : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) hd]
    nlinarith only [Real.add_one_le_exp (d * (m : ℝ))]
  calc
    _ = (Real.exp (-d * (m : ℝ)) * A + a * ((m : ℝ) * Real.exp (-d * (m : ℝ)))) *
        Real.exp (-c * (m : ℝ)) := by
      change Real.exp (-a * (m : ℝ)) * (1 - -a * (m : ℝ) + Real.log (1 / q)) +
        c * (Real.exp (-a * (m : ℝ)) / q) = _
      rw [hExp]
      unfold A
      ring
    _ ≤ K * Real.exp (-c * (m : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact add_le_add (mul_le_of_le_one_left hA.le hE1)
        (by simpa only [K, mul_one_div] using mul_le_mul_of_nonneg_left hD ha.le)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DistN.surv_le_of_geometric_upper, ``exists_subcritical_clipping_budget] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
