import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyDyadicError
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleDyadicLocals
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleDyadicInteraction
import Mathlib.Algebra.BigOperators.Fin

/-! Matrix action of the exact near field plus the accumulated local expansions. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def dyadicCircleBoxCenter (j : ℕ) (a : Fin (dyadicLevelBoxes j)) : ℂ :=
  circlePoint (cyclicBoxAngle a)

theorem dyadicCircleBoxCenter_ne (j : ℕ) (a b : Fin (dyadicLevelBoxes j))
    (h : dyadicLevelInteraction j a b) : dyadicCircleBoxCenter j a ≠ dyadicCircleBoxCenter j b := by
  obtain ⟨φ,hTurn,hSep,hAngle⟩ := cyclicBox_separated_angle a b (dyadicLevelInteraction_separated j h)
  have hBound := circlePoint_well_separated hSep hAngle
  have hCenter : circlePoint φ = dyadicCircleBoxCenter j b := by
    simpa only [add_zero, dyadicCircleBoxCenter] using hTurn 0
  rw [hCenter] at hBound
  have hPos : 0 < 12 / Real.pi * (Real.pi / (dyadicLevelBoxes j : ℝ)) := by
    unfold dyadicLevelBoxes
    positivity
  exact sub_ne_zero.mp (norm_pos_iff.mp (hPos.trans_le hBound))

/-- An input contributes its Reed–Solomon charge to each local expansion. -/
noncomputable def reedSolomonDyadicLocal {B D : ℕ} (p : ℕ) (hB : 0 < B)
    (v : Fin (dyadicLevelBoxes D * B) → ℂ) (j : ℕ) (a : Fin (dyadicLevelBoxes j)) (r : ℕ) : ℂ :=
  if h : j ≤ D then dyadicLevelLocal p hB h reedSolomonGridSource
    (fun b => reedSolomonGridCharge b * v b) (dyadicCircleBoxCenter j) a r else 0

/-- The exact near-field contribution to the designated output. -/
noncomputable def reedSolomonDyadicNear {B D : ℕ} (hB : 0 < B) (v : Fin (dyadicLevelBoxes D * B) → ℂ)
    (a : Fin (dyadicLevelBoxes D * B)) : ℂ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (fun b => dyadicPairLevel hB a b = none),
    weightedCauchyMap reedSolomonGridTarget reedSolomonGridSource reedSolomonGridCharge a b * v b

/-- Evaluating the final downward coefficients and the direct near field
    gives the action of the same approximation matrix in the error bound. -/
theorem reedSolomonDyadicApproximation_apply {B D : ℕ} (p : ℕ) (hB : 0 < B)
    (v : Fin (dyadicLevelBoxes D * B) → ℂ) (a : Fin (dyadicLevelBoxes D * B)) :
    (∑ r ∈ Finset.range p,
      (reedSolomonGridTarget a - dyadicLevelCenter hB (Fin.last D) a) ^ r *
        dyadicAccumulatedLocal p dyadicCircleBoxCenter (reedSolomonDyadicLocal p hB v)
          D (dyadicLevelBoxOf hB le_rfl a) r) +
      reedSolomonDyadicNear hB v a =
        (reedSolomonDyadicApproximation p hB *ᵥ v) a := by
  classical
  let C := dyadicCircleBoxCenter
  let L := reedSolomonDyadicLocal p hB v
  let target := reedSolomonGridTarget a
  let K := dyadicLevelBoxes D * B
  let levelTerm (j : ℕ) :=
    if hj : j ≤ D then ∑ r ∈ Finset.range p, (target - C j (dyadicLevelBoxOf hB hj a)) ^ r *
      L j (dyadicLevelBoxOf hB hj a) r else 0
  let approxEntry (j : Fin (D + 1)) (b : Fin K) :=
    reedSolomonGridCharge b * squareMultipoleKernel p
      (dyadicLevelCenter hB j a - dyadicLevelCenter hB j b)
      (target - dyadicLevelCenter hB j a) (reedSolomonGridSource b - dyadicLevelCenter hB j b)
  let exactEntry (b : Fin K) :=
    weightedCauchyMap reedSolomonGridTarget reedSolomonGridSource reedSolomonGridCharge a b
  have hDown := dyadicAccumulatedLocal_leaf_eval p hB C L a target
  change _ = ∑ j ∈ Finset.range (D + 1), levelTerm j at hDown
  have hLevel (j : Fin (D + 1)) : levelTerm j.val =
      ∑ b ∈ Finset.univ.filter (fun b => dyadicPairLevel hB a b = some j), approxEntry j b * v b := by
    have hj := Nat.le_of_lt_succ j.isLt
    have h := dyadicLevelLocal_eval p hB j reedSolomonGridSource
      (fun b => reedSolomonGridCharge b * v b) (C j.val) (dyadicCircleBoxCenter_ne j.val) a target
    simp only [levelTerm, dite_eq_left hj, L, reedSolomonDyadicLocal]
    rw [h]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [approxEntry, C, dyadicLevelCenter, dyadicCircleBoxCenter]
    ring
  change (∑ r ∈ Finset.range p, (target - C D (dyadicLevelBoxOf hB le_rfl a)) ^ r *
      dyadicAccumulatedLocal p C L D (dyadicLevelBoxOf hB le_rfl a) r) +
    reedSolomonDyadicNear hB v a = _
  rw [hDown, ← Fin.sum_univ_eq_sum_range levelTerm (D + 1), reedSolomonDyadicNear, Matrix.mulVec, dotProduct]
  simp only [hLevel, Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : dyadicPairLevel hB a b with
  | none =>
    simp [hb, reedSolomonDyadicApproximation, squareCauchyApproximation]
  | some j =>
    simp only [hb, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      reduceCtorEq, ite_false, add_zero, reedSolomonDyadicApproximation, squareCauchyApproximation,
      approxEntry, target]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
