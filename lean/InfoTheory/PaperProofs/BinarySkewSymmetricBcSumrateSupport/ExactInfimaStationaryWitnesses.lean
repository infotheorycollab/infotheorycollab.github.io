import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaFjRootEvaluation
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaFgkRootEvaluation

/-! # Exact stationary chord witnesses with the reported channel intervals -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

private theorem box_coordinate_close {n : ℕ} {z center : Fin n → ℝ}
    (hz : z ∈ optimizerBox center) (i : Fin n) :
    |z i - center i| ≤ optimizerBoxRadius + 1 / optimizerBoxScale := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (z - center) i).trans (optimizerBox_norm_le hz)

/-- The exact one-auxiliary root supplies an admissible chord while retaining
its dyadic box membership. -/
theorem fj_stationary_chord_in_box :
    ∃ a ∈ Set.Icc (189954107110431 / 10 ^ 15 : ℝ) (189954107110432 / 10 ^ 15),
      ∃ cw : ChordWitness, cw.lam = 0 ∧ cw.xL ≤ 6 / 25 ∧
        ![a, cw.rL, cw.xL, cw.xR] ∈ optimizerBox fjOptimizerCenter ∧
        FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0 := by
  obtain ⟨z, hz, hRoot⟩ := fjOptimizerBox_exact_root.exists
  obtain ⟨hOpen, hL, hR, hRX⟩ := fjOptimizerBox_open_and_ordered hz
  let cw : ChordWitness :=
    { xL := z 2
      rL := z 1
      xR := z 3
      bR := 3 / 4
      lam := 0
      hxL0 := (hOpen 2).1
      hxL_lt := hL
      hrL_gt := hR
      hrL_lt := hRX
      hxR_lt := (hOpen 3).2
      hbR_gt := by norm_num
      hbR_lt := by norm_num
      hlam0 := by norm_num
      hlam1 := by norm_num }
  have hLeft := (abs_le.mp (box_coordinate_close hz 2)).2
  norm_num [fjOptimizerCenter, optimizerBoxScale, optimizerBoxRadius] at hLeft
  refine ⟨z 0, fjOptimizerBox_alpha_mem hz, cw, rfl, ?_, ?_⟩
  · change z 2 ≤ 6 / 25
    linarith only [hLeft]
  have hCoordinates : ![z 0, cw.rL, cw.xL, cw.xR] = z := by
    funext i
    fin_cases i <;> rfl
  rw [hCoordinates]
  exact ⟨hz, hRoot⟩

/-- The exact one-auxiliary root supplies an admissible chord at a crossover
in the stated enclosure. -/
theorem fj_stationary_chord_in_reported_interval :
    ∃ a ∈ Set.Icc (189954107110431 / 10 ^ 15 : ℝ) (189954107110432 / 10 ^ 15),
      ∃ cw : ChordWitness, cw.lam = 0 ∧ cw.xL ≤ 6 / 25 ∧
        FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0 := by
  obtain ⟨a, ha, cw, hLam, hLeft, _, hRoot⟩ := fj_stationary_chord_in_box
  exact ⟨a, ha, cw, hLam, hLeft, hRoot⟩

private theorem fgk_stationary_chord_of_box (weighted : Bool) (z : Fin 6 → ℝ)
    (hz : z ∈ optimizerBox (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter))
    (hRoot : FGKStationarity (if weighted then certifiedBsscLam else 0) z = 0) :
    ∃ cw : ChordWitness, cw.lam = (if weighted then certifiedBsscLam else 0) ∧
      cw.xL ≤ 6 / 25 ∧ 3 / 4 ≤ cw.bR ∧
      ![z 0, z 1, cw.rL, cw.xL, cw.xR, cw.bR] ∈
        optimizerBox (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter) ∧
      FGKStationarity cw.lam ![z 0, z 1, cw.rL, cw.xL, cw.xR, cw.bR] = 0 := by
  obtain ⟨hOpen, _, hL, hR, hRX, hB⟩ := fgkOptimizerBox_open_and_ordered weighted hz
  let cw : ChordWitness :=
    { xL := z 3
      rL := z 2
      xR := z 4
      bR := z 5
      lam := if weighted then certifiedBsscLam else 0
      hxL0 := (hOpen 3).1
      hxL_lt := hL
      hrL_gt := hR
      hrL_lt := hRX
      hxR_lt := (hOpen 4).2
      hbR_gt := hB
      hbR_lt := (hOpen 5).2
      hlam0 := by cases weighted <;> norm_num [certifiedBsscLam]
      hlam1 := by cases weighted <;> norm_num [certifiedBsscLam] }
  have hLeft := (abs_le.mp (box_coordinate_close hz 3)).2
  have hMid := (abs_le.mp (box_coordinate_close hz 5)).1
  refine ⟨cw, rfl, ?_, ?_, ?_⟩
  · change z 3 ≤ 6 / 25
    cases weighted <;> norm_num [fgkOptimizerCenter, fgkWeightedOptimizerCenter, optimizerBoxScale,
      optimizerBoxRadius] at hLeft <;> linarith only [hLeft]
  · change 3 / 4 ≤ z 5
    cases weighted <;> norm_num [fgkOptimizerCenter, fgkWeightedOptimizerCenter, optimizerBoxScale,
      optimizerBoxRadius] at hMid <;> linarith only [hMid]
  have hCoordinates : ![z 0, z 1, cw.rL, cw.xL, cw.xR, cw.bR] = z := by
    funext i
    fin_cases i <;> rfl
  rw [hCoordinates]
  exact ⟨hz, hRoot⟩

/-- The zero-weight root supplies an admissible stationary chord and retains
the actual root-box coordinates. -/
theorem fgk_stationary_chord_in_box :
    ∃ g₀ ∈ Set.Icc (173136453673063 / 10 ^ 15 : ℝ) (173136453673064 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793131580830799 / 10 ^ 15 : ℝ) (793131580830800 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = 0 ∧ cw.xL ≤ 6 / 25 ∧ 3 / 4 ≤ cw.bR ∧
          ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox fgkOptimizerCenter ∧
          FGKStationarity 0 ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 := by
  obtain ⟨z, hz, hRoot⟩ := fgkOptimizerBox_exact_root.exists
  obtain ⟨h₀, h₁⟩ := fgkOptimizerBox_rows_mem hz
  obtain ⟨cw, hLam, hLeft, hMid, hBox, hStationary⟩ := fgk_stationary_chord_of_box false z hz hRoot
  refine ⟨z 0, h₀, z 1, h₁, cw, hLam, hLeft, hMid, ?_, ?_⟩
  · simpa using hBox
  simpa [hLam] using hStationary

/-- The zero-weight root supplies an admissible stationary chord with the two
row probabilities in the unweighted intervals. -/
theorem fgk_stationary_chord_in_reported_intervals :
    ∃ g₀ ∈ Set.Icc (173136453673063 / 10 ^ 15 : ℝ) (173136453673064 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793131580830799 / 10 ^ 15 : ℝ) (793131580830800 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = 0 ∧ cw.xL ≤ 6 / 25 ∧ 3 / 4 ≤ cw.bR ∧
          FGKStationarity 0 ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hLeft, hMid, _, hRoot⟩ := fgk_stationary_chord_in_box
  exact ⟨g₀, h₀, g₁, h₁, cw, hLam, hLeft, hMid, hRoot⟩

/-- The positive-weight root supplies an admissible stationary chord at the
printed rational tilt while retaining its dyadic box membership. -/
theorem fgkWeighted_stationary_chord_in_box :
    ∃ g₀ ∈ Set.Icc (173046733679276 / 10 ^ 15 : ℝ) (173046733679277 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793038357576405 / 10 ^ 15 : ℝ) (793038357576406 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = certifiedBsscLam ∧ cw.xL ≤ 6 / 25 ∧ 3 / 4 ≤ cw.bR ∧
          ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox fgkWeightedOptimizerCenter ∧
          FGKStationarity certifiedBsscLam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 := by
  obtain ⟨z, hz, hRoot⟩ := fgkWeightedOptimizerBox_exact_root.exists
  obtain ⟨h₀, h₁⟩ := fgkWeightedOptimizerBox_rows_mem hz
  obtain ⟨cw, hLam, hLeft, hMid, hBox, hStationary⟩ := fgk_stationary_chord_of_box true z hz hRoot
  refine ⟨z 0, h₀, z 1, h₁, cw, hLam, hLeft, hMid, ?_, ?_⟩
  · simpa using hBox
  simpa [hLam] using hStationary

/-- The positive-weight root supplies an admissible stationary chord at the
printed rational tilt and within both reported row-probability intervals. -/
theorem fgkWeighted_stationary_chord_in_reported_intervals :
    ∃ g₀ ∈ Set.Icc (173046733679276 / 10 ^ 15 : ℝ) (173046733679277 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793038357576405 / 10 ^ 15 : ℝ) (793038357576406 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = certifiedBsscLam ∧ cw.xL ≤ 6 / 25 ∧ 3 / 4 ≤ cw.bR ∧
          FGKStationarity certifiedBsscLam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hLeft, hMid, _, hRoot⟩ := fgkWeighted_stationary_chord_in_box
  exact ⟨g₀, h₀, g₁, h₁, cw, hLam, hLeft, hMid, hRoot⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fj_stationary_chord_in_box,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_stationary_chord_in_box,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeighted_stationary_chord_in_box,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fj_stationary_chord_in_reported_interval,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_stationary_chord_in_reported_intervals,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeighted_stationary_chord_in_reported_intervals] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
