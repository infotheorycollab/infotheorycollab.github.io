import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaIntervals
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktCalculus
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEntropyEnclosures
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Interval bounds on the actual scalar Blackwell kernel -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open scoped BigOperators
open InfoTheory RootInterval
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
  (log2Lower log2Upper log2Enclosure_bounds entropyTermLower entropyTermUpper entropyTermEnclosure_bounds)

private theorem negMulLog_monotoneOn_quarter : MonotoneOn Real.negMulLog (Set.Icc 0 (1 / 4)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (Real.hasDerivAt_negMulLog hx.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hLog := Real.log_le_log hx.1 hx.2.le
    have hFour : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    rw [hFour] at hLog
    rw [(Real.hasDerivAt_negMulLog hx.1.ne').deriv]
    linarith only [hLog, Real.log_two_gt_d9]

private theorem negPLogP_eq_negMulLog_div {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x = Real.negMulLog x / Real.log 2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp [negPLogP, Real.negMulLog]
  · rw [negPLogP, ite_eq_right h.not_ge, Real.negMulLog, log2]
    ring

private theorem negPLogP_monotoneOn_quarter : MonotoneOn negPLogP (Set.Icc 0 (1 / 4)) := by
  intro x hx y hy hxy
  rw [negPLogP_eq_negMulLog_div hx.1, negPLogP_eq_negMulLog_div hy.1]
  exact div_le_div_of_nonneg_right (negMulLog_monotoneOn_quarter hx hy hxy) (Real.log_nonneg one_le_two)

/-- A logarithm interval with precision chosen for the scalar certificate. -/
def RootInterval.logWithPrecision (bits : ℕ) (I : RootInterval) : RootInterval :=
  ⟨log2Lower bits I.lower, log2Upper bits I.upper⟩

theorem RootInterval.logWithPrecision_contains (bits : ℕ) {I : RootInterval} {x : ℝ}
    (hx : I.Contains x) (hp : 0 < I.lower) : (I.logWithPrecision bits).Contains (log2 x) := by
  have hL : 0 < (I.lower : ℝ) := Rat.cast_pos.mpr hp
  have hP := hL.trans_le hx.1
  have hU : 0 < I.upper := Rat.cast_pos.mp (hP.trans_le hx.2)
  unfold logWithPrecision RootInterval.Contains log2
  exact ⟨(log2Enclosure_bounds bits hp).1.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hL hx.1) (Real.log_nonneg one_le_two)),
    (div_le_div_of_nonneg_right (Real.log_le_log hP hx.2) (Real.log_nonneg one_le_two)).trans
      (log2Enclosure_bounds bits hU).2⟩

/-- The small-probability branch includes zero without evaluating a logarithm
there. The other branch multiplies the two ordinary interval enclosures. -/
def RootInterval.entropySummand (bits : ℕ) (I : RootInterval) : Option RootInterval :=
  if 0 ≤ I.lower ∧ I.upper ≤ 1 / 4 then
    some ⟨entropyTermLower bits I.lower, entropyTermUpper bits I.upper⟩
  else if 0 < I.lower then some (I.mul (I.logWithPrecision bits)).neg
  else none

theorem RootInterval.entropySummand_contains (bits : ℕ) {I J : RootInterval} {x : ℝ}
    (hx : I.Contains x) (h : I.entropySummand bits = some J) : J.Contains (negPLogP x) := by
  unfold entropySummand at h
  split at h
  · rename_i hp
    have hL : 0 ≤ (I.lower : ℝ) := by exact_mod_cast hp.1
    have hU := (Rat.cast_le (K := ℝ)).mpr hp.2
    push_cast at hU
    have hl : (I.lower : ℝ) ∈ Set.Icc 0 (1 / 4) := ⟨hL, hx.1.trans (hx.2.trans hU)⟩
    have hu : (I.upper : ℝ) ∈ Set.Icc 0 (1 / 4) := ⟨hL.trans (hx.1.trans hx.2), hU⟩
    have hm : x ∈ Set.Icc 0 (1 / 4) := ⟨hL.trans hx.1, hx.2.trans hU⟩
    cases h
    exact ⟨(entropyTermEnclosure_bounds bits I.lower).1.trans (negPLogP_monotoneOn_quarter hl hm hx.1),
      (negPLogP_monotoneOn_quarter hm hu hx.2).trans (entropyTermEnclosure_bounds bits I.upper).2⟩
  · split at h
    · rename_i hp
      cases h
      have hx' : 0 < x := (Rat.cast_pos.mpr hp).trans_le hx.1
      rw [negPLogP, ite_eq_right hx'.not_ge, neg_mul]
      exact neg_contains (mul_contains hx (logWithPrecision_contains bits hx hp))
    · contradiction

private def likelihoodIntervals (p : ℚ) (X : RootInterval) : RootInterval × RootInterval :=
  let Y := (point 1).sub X
  let Q := ((point (1 - p)).mul X).add ((point p).mul Y)
  (Y, Q)

private theorem likelihoodIntervals_contains (p : ℚ) {X : RootInterval} {x : ℝ} (hx : X.Contains x) :
    (likelihoodIntervals p X).1.Contains (1 - x) ∧
      (likelihoodIntervals p X).2.Contains ((1 - (p : ℝ)) * x + (p : ℝ) * (1 - x)) := by
  have hY := sub_contains (point_contains 1) hx
  simp only [Rat.cast_one] at hY
  have hP := point_contains (1 - p)
  push_cast at hP
  exact ⟨hY, add_contains (mul_contains hP hx) (mul_contains (point_contains p) hY)⟩

/-- Enclose the paper's likelihood-coordinate kernel on a real scalar box. -/
def phiOneInterval (bits : ℕ) (p : ℚ) (X : RootInterval) : Option RootInterval := do
  let V := likelihoodIntervals p X
  let A ← X.entropySummand bits
  let B ← V.1.entropySummand bits
  let C ← V.2.entropySummand bits
  return C.sub (((point (1 - p)).mul A).add ((point p).mul B))

theorem phiOneInterval_contains (bits : ℕ) (p : ℚ) {X I : RootInterval} {x : ℝ}
    (hx : X.Contains x) (hI : phiOneInterval bits p X = some I) :
    I.Contains (phi_1 x (1 - x) (p : ℝ)) := by
  obtain ⟨hY, hQ⟩ := likelihoodIntervals_contains p hx
  cases hA : X.entropySummand bits with
  | none => simp [phiOneInterval, hA] at hI
  | some A =>
    cases hB : (likelihoodIntervals p X).1.entropySummand bits with
    | none => simp [phiOneInterval, hA, hB] at hI
    | some B =>
      cases hC : (likelihoodIntervals p X).2.entropySummand bits with
      | none => simp [phiOneInterval, hA, hB, hC] at hI
      | some C =>
        simp [phiOneInterval, hA, hB, hC] at hI
        subst I
        have hP := point_contains (1 - p)
        push_cast at hP
        exact sub_contains (RootInterval.entropySummand_contains bits hQ hC) (add_contains
          (mul_contains hP (RootInterval.entropySummand_contains bits hx hA))
          (mul_contains (point_contains p) (RootInterval.entropySummand_contains bits hY hB)))

/-- Enclose the first derivative in the interior part of the scalar certificate. -/
def phiOneSlopeInterval (bits : ℕ) (p : ℚ) (X : RootInterval) : Option RootInterval :=
  let V := likelihoodIntervals p X
  let A := X.div V.2
  let B := V.1.div V.2
  if 0 < V.2.lower ∧ 0 < A.lower ∧ 0 < B.lower then
    some (((point (1 - p)).mul (A.logWithPrecision bits)).sub
      ((point p).mul (B.logWithPrecision bits)))
  else none

theorem phiOneSlopeInterval_contains (bits : ℕ) (p : ℚ) {X I : RootInterval} {x : ℝ}
    (hp : (p : ℝ) ∈ Set.Icc 0 1) (hOpen : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx : X.Contains x) (hI : phiOneSlopeInterval bits p X = some I) :
    I.Contains (deriv (fun t => phi_1 t (1 - t) (p : ℝ)) x) := by
  obtain ⟨hY, hQ⟩ := likelihoodIntervals_contains p hx
  dsimp only [phiOneSlopeInterval] at hI
  split at hI
  · rename_i hPos
    cases hI
    have hA := logWithPrecision_contains bits (div_contains hx hQ hPos.1) hPos.2.1
    have hB := logWithPrecision_contains bits (div_contains hY hQ hPos.1) hPos.2.2
    have hP := point_contains (1 - p)
    push_cast at hP
    rw [(phi_one_hasDerivAt_likelihood (p : ℝ) x hp hOpen).deriv]
    exact sub_contains (mul_contains hP hA) (mul_contains (point_contains p) hB)
  · contradiction

/-- Enclose the second derivative used to certify curvature at the optimizer
contacts. The entropy-curvature expression provides the same logarithm factor. -/
def phiOneCurvatureInterval (p : ℚ) (X : RootInterval) : Option RootInterval :=
  let Q := (likelihoodIntervals p X).2
  if 0 < X.curvatureDenominator.lower ∧ 0 < Q.lower then
    some (((point (p * (1 - p))).mul X.entropyCurvature.neg).div Q)
  else none

theorem phiOneCurvatureInterval_contains (p : ℚ) {X I : RootInterval} {x : ℝ}
    (hp : (p : ℝ) ∈ Set.Icc 0 1) (hOpen : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx : X.Contains x) (hI : phiOneCurvatureInterval p X = some I) :
    I.Contains (deriv (deriv (fun t => phi_1 t (1 - t) (p : ℝ))) x) := by
  have hQ := (likelihoodIntervals_contains p hx).2
  dsimp only [phiOneCurvatureInterval] at hI
  split at hI
  · rename_i hPos
    cases hI
    have hq₀ := (Rat.cast_pos.mpr hPos.2).trans_le hQ.1
    have hScale := point_contains (p * (1 - p))
    push_cast at hScale
    have h := div_contains (mul_contains hScale (neg_contains (entropyCurvature_contains hx hPos.1)))
      hQ hPos.2
    rw [(phi_one_deriv_hasDerivAt_likelihood (p : ℝ) x hp hOpen).deriv]
    convert h using 1 <;> first
      | rfl
      | field_simp [hOpen.1.ne', (sub_pos.mpr hOpen.2).ne', hq₀.ne', (Real.log_pos one_lt_two).ne'] <;> ring
  · contradiction

private def sumIntervals : (n : ℕ) → (Fin n → Option RootInterval) → Option RootInterval
  | 0, _ => some (point 0)
  | n + 1, f => do
    let A ← f 0
    let B ← sumIntervals n (fun j => f j.succ)
    return A.add B

private theorem sumIntervals_contains (n : ℕ) (f : Fin n → Option RootInterval) (g : Fin n → ℝ)
    (hf : ∀ j I, f j = some I → I.Contains (g j)) {I : RootInterval}
    (hI : sumIntervals n f = some I) : I.Contains (∑ j, g j) := by
  induction n generalizing I with
  | zero =>
    simp only [sumIntervals, Option.some.injEq] at hI
    subst I
    simp [point, RootInterval.Contains]
  | succ n ih =>
    cases hA : f 0 with
    | none => simp [sumIntervals, hA] at hI
    | some A =>
      cases hB : sumIntervals n (fun j => f j.succ) with
      | none => simp [sumIntervals, hA, hB] at hI
      | some B =>
        simp [sumIntervals, hA, hB] at hI
        subst I
        rw [Fin.sum_univ_succ]
        exact add_contains (hf 0 A hA) (ih (fun j => f j.succ) (fun j => g j.succ)
          (fun j J => hf j.succ J) hB)

/-- An exact signed linear combination of the scalar likelihood kernels. -/
noncomputable def kktLinearKernel {n : ℕ} (priors weights : Fin n → ℚ) (x : ℝ) : ℝ :=
  ∑ j, (weights j : ℝ) * phi_1 x (1 - x) (priors j : ℝ)

private def weightedIntervals {n : ℕ} (weights : Fin n → ℚ) (F : Fin n → Option RootInterval) :
    Option RootInterval :=
  sumIntervals n (fun j => (F j).map (fun I => (point (weights j)).mul I))

private theorem weightedIntervals_contains {n : ℕ} (weights : Fin n → ℚ)
    (F : Fin n → Option RootInterval) (f : Fin n → ℝ) {I : RootInterval}
    (hF : ∀ j J, F j = some J → J.Contains (f j))
    (hI : weightedIntervals weights F = some I) :
    I.Contains (∑ j, (weights j : ℝ) * f j) := by
  apply sumIntervals_contains _ _ _ _ hI
  intro j J hJ
  cases h : F j with
  | none => simp [h] at hJ
  | some A =>
    simp [h] at hJ
    subst J
    exact mul_contains (point_contains (weights j)) (hF j A h)

/-- Interval evaluation of the exact signed linear combination. -/
def kktLinearKernelInterval {n : ℕ} (bits : ℕ) (priors weights : Fin n → ℚ) (X : RootInterval) :
    Option RootInterval :=
  weightedIntervals weights (fun j => phiOneInterval bits (priors j) X)

theorem kktLinearKernelInterval_contains {n : ℕ} (bits : ℕ) (priors weights : Fin n → ℚ)
    {X I : RootInterval} {x : ℝ} (hx : X.Contains x)
    (hI : kktLinearKernelInterval bits priors weights X = some I) :
    I.Contains (kktLinearKernel priors weights x) := by
  exact weightedIntervals_contains weights _ _ (fun j _ => phiOneInterval_contains bits (priors j) hx) hI

theorem kktLinearKernel_hasDerivAt {n : ℕ} (priors weights : Fin n → ℚ) {x : ℝ}
    (hp : ∀ j, (priors j : ℝ) ∈ Set.Icc 0 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (kktLinearKernel priors weights)
      (∑ j, (weights j : ℝ) * deriv (fun t => phi_1 t (1 - t) (priors j : ℝ)) x) x := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((phi_one_hasDerivAt_likelihood (priors j : ℝ) x (hp j) hx).differentiableAt.hasDerivAt).const_mul
      (weights j : ℝ))

def kktLinearKernelSlopeInterval {n : ℕ} (bits : ℕ) (priors weights : Fin n → ℚ) (X : RootInterval) :
    Option RootInterval :=
  weightedIntervals weights (fun j => phiOneSlopeInterval bits (priors j) X)

theorem kktLinearKernelSlopeInterval_contains {n : ℕ} (bits : ℕ) (priors weights : Fin n → ℚ)
    {X I : RootInterval} {x : ℝ} (hp : ∀ j, (priors j : ℝ) ∈ Set.Icc 0 1)
    (hOpen : x ∈ Set.Ioo (0 : ℝ) 1) (hx : X.Contains x)
    (hI : kktLinearKernelSlopeInterval bits priors weights X = some I) :
    I.Contains (deriv (kktLinearKernel priors weights) x) := by
  rw [(kktLinearKernel_hasDerivAt priors weights hp hOpen).deriv]
  exact weightedIntervals_contains weights _ _ (fun j _ => phiOneSlopeInterval_contains bits (priors j)
    (hp j) hOpen hx) hI

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.entropySummand_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.phiOneInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.phiOneSlopeInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.phiOneCurvatureInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktLinearKernelInterval_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktLinearKernelSlopeInterval_contains] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
