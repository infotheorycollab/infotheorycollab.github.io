import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedEntropyColumn
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonAttainment

/-! Entropies of countable auxiliaries, allowing an infinite Shannon entropy. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DiscreteStrategy

variable {q : ℝ}

/-- Shannon entropy in nats, including the value `∞` for a divergent series. -/
def shannonEntropy (D : DiscreteStrategy q) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (negMulLog (D.prob u))

private theorem prob_le_one (D : DiscreteStrategy q) (u : ℕ) : D.prob u ≤ 1 := by
  rw [← D.prob_hasSum.tsum_eq]
  exact D.prob_hasSum.summable.le_tsum u (fun v _ => D.prob_nonneg v)

private theorem prob_bddAbove (D : DiscreteStrategy q) : BddAbove (Set.range D.prob) :=
  ⟨1, fun _ ⟨u, hu⟩ => hu ▸ D.prob_le_one u⟩

/-- A countable probability law has some positive atom and no atom above one. -/
theorem maxAtom_bounds (D : DiscreteStrategy q) : 0 < D.maxAtom ∧ D.maxAtom ≤ 1 := by
  refine ⟨?_, ciSup_le D.prob_le_one⟩
  by_contra! h
  exact no_countable_zero_maxAtom D.prob_nonneg D.prob_hasSum (fun d hd u =>
    (le_ciSup D.prob_bddAbove u).trans ((show D.maxAtom ≤ 0 from h).trans hd.le))

/-- The polynomial bound in log accuracy translates directly to a
min-entropy lower bound for any countable auxiliary. -/
theorem minEnt_ge_of_atom_bound (D : DiscreteStrategy q) {C s ε : ℝ}
    (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hAtom : D.maxAtom ≤ C * (Real.log (1 / ε)) ^ (-s)) :
    s * Real.log (Real.log (1 / ε)) - Real.log C ≤ D.minEnt := by
  have hLog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have h := Real.log_le_log D.maxAtom_bounds.1 hAtom
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hLog _).ne', Real.log_rpow hLog] at h
  unfold DiscreteStrategy.minEnt
  linarith only [h]

/-- Shannon entropy dominates min-entropy for every countable law. -/
theorem minEnt_le_shannonEntropy (D : DiscreteStrategy q) : ENNReal.ofReal D.minEnt ≤ D.shannonEntropy := by
  have hMin0 : 0 ≤ D.minEnt := neg_nonneg.mpr (Real.log_nonpos D.maxAtom_bounds.1.le D.maxAtom_bounds.2)
  have hTerm (u : ℕ) : D.minEnt * D.prob u ≤ negMulLog (D.prob u) := by
    rcases (D.prob_nonneg u).eq_or_lt with h0 | hp
    · rw [← h0, mul_zero, negMulLog_zero]
    have hLog : Real.log (D.prob u) ≤ Real.log D.maxAtom :=
      Real.log_le_log hp (le_ciSup D.prob_bddAbove u)
    unfold minEnt negMulLog
    nlinarith only [mul_le_mul_of_nonneg_right hLog hp.le]
  have hNorm : (∑' u, ENNReal.ofReal (D.prob u)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg D.prob_nonneg D.prob_hasSum.summable,
      D.prob_hasSum.tsum_eq, ENNReal.ofReal_one]
  unfold shannonEntropy
  calc
    ENNReal.ofReal D.minEnt = ENNReal.ofReal D.minEnt * ∑' u, ENNReal.ofReal (D.prob u) := by
      rw [hNorm, mul_one]
    _ = ∑' u, ENNReal.ofReal (D.minEnt * D.prob u) := by
      simp only [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hMin0]
    _ ≤ _ := tsum_le_tsum (fun u => ENNReal.ofReal_le_ofReal (hTerm u))

/-- A law supported on at most `m` letters has Shannon entropy at most `ln m`. -/
theorem shannonEntropy_le_log_card (D : DiscreteStrategy q) {m : ℕ} (hD : D.SupportLe m) :
    D.shannonEntropy ≤ ENNReal.ofReal (Real.log (m : ℝ)) := by
  obtain ⟨S, hS, hOff⟩ := hD
  have hMass := D.prob_hasSum.tsum_eq
  rw [tsum_eq_sum hOff] at hMass
  have hNonempty : S.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.sum_empty] at hMass
    norm_num at hMass
  have hPos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hNonempty)
  have h0 (u : ℕ) : 0 ≤ negMulLog (D.prob u) := negMulLog_nonneg (D.prob_nonneg u) (D.prob_le_one u)
  have hE := finite_columnEntropy_le S hNonempty D.prob (fun u _ => D.prob_nonneg u)
  rw [hMass, one_mul] at hE
  have hE' : (∑ u ∈ S, negMulLog (D.prob u)) ≤ Real.log (S.card : ℝ) := by
    simpa only [negMulLog, Real.log_one, mul_zero, neg_zero, zero_add] using hE
  rw [shannonEntropy, tsum_eq_sum (fun u hu => by rw [hOff u hu, negMulLog_zero, ENNReal.ofReal_zero]),
    ← ENNReal.ofReal_sum_of_nonneg (fun u _ => h0 u)]
  exact ENNReal.ofReal_le_ofReal (hE'.trans (Real.log_le_log hPos (Nat.cast_le.mpr hS)))

end DiscreteStrategy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DiscreteStrategy.maxAtom_bounds, ``DiscreteStrategy.minEnt_ge_of_atom_bound,
      ``DiscreteStrategy.minEnt_le_shannonEntropy,
      ``DiscreteStrategy.shannonEntropy_le_log_card] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
