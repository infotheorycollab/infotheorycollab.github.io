import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTGradedAtoms
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTShiftedPathSums
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.WeightedExponentialSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The actual path atoms give the second derivatives of the solutions
of the affine digital search tree Poisson equations. -/

noncomputable section

open Filter
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A terminal state and its entire graded path. Distinct paths with the
same probability remain separate atoms. -/
abbrev DSTPathAtom (s : ℕ) := Fin s × DSTFiniteWordLevels s

/-- The coefficient of a path in a column with terminal values `V`. -/
def dstPathAtomWeight {s : ℕ} (M : PosMarkov s) (V : Fin s → ℝ) (i : Fin s)
    (p : DSTPathAtom s) : ℝ := dstPathWeight M 0 i p.1 p.2 * V p.1

/-- The probability used by the exponential associated to each atom. -/
def dstPathAtomRate {s : ℕ} (M : PosMarkov s) (i : Fin s) (p : DSTPathAtom s) : ℝ :=
  dstPathRate M i p.2

/-- The signed weights have a finite absolute tilted budget at every
shift above `-1`. -/
theorem summable_dstPathAtomWeight_shift {s : ℕ} (M : PosMarkov s) (V : Fin s → ℝ)
    (i : Fin s) {a : ℝ} (ha : -1 < a) :
    Summable fun p : DSTPathAtom s => |dstPathAtomWeight M V i p| * dstPathAtomRate M i p ^ a := by
  have h (p : DSTPathAtom s) : |dstPathAtomWeight M V i p| * dstPathAtomRate M i p ^ a =
      dstPathWeight M a i p.1 p.2 * |V p.1| := by
    rw [dstPathAtomWeight, abs_mul, abs_of_nonneg (dstPathWeight_nonneg M 0 i p.1 p.2),
      dstPathWeight_shift M a i p.1 p.2, dstPathAtomRate]
    ring
  let bound : DSTPathAtom s → ℝ := fun p => dstPathWeight M a i p.1 p.2 * |V p.1|
  have hNonneg : 0 ≤ bound := fun p => mul_nonneg
    (dstPathWeight_nonneg M a i p.1 p.2) (abs_nonneg (V p.1))
  have hRows (j : Fin s) : Summable (fun w => bound (j, w)) :=
    (dstPathWeight_summable M ha i j).mul_right |V j|
  have hBound : Summable bound := (summable_prod_of_nonneg hNonneg).2 ⟨hRows, Summable.of_finite⟩
  exact hBound.congr fun p => (h p).symm

/-- All nonnegative integer moments agree with the shifted matrix
products behind the Taylor coefficients. -/
theorem tsum_dstPathAtomWeight_pow {s : ℕ} (M : PosMarkov s) (V : Fin s → ℝ)
    (i : Fin s) (k : ℕ) :
    (∑' p : DSTPathAtom s, dstPathAtomWeight M V i p * dstPathAtomRate M i p ^ k) =
      ∑ j, (M.prodUInvPartial k * M.prodU) i j * V j := by
  have hk : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  have hs := summable_dstPathAtomWeight_shift M V i hk
  simp only [Real.rpow_natCast] at hs
  have habs : Summable (fun p : DSTPathAtom s => ‖dstPathAtomWeight M V i p * dstPathAtomRate M i p ^ k‖) := by
    refine hs.congr fun p => ?_
    have hPos : 0 ≤ dstPathAtomRate M i p ^ k := pow_nonneg (dstPathRate_pos_le_one M i p.2).1.le k
    rw [norm_mul, Real.norm_eq_abs (dstPathAtomWeight M V i p), Real.norm_of_nonneg hPos]
  rw [habs.of_norm.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (∑' p, dstPathAtomWeight M V i (j, p) * dstPathAtomRate M i (j, p) ^ k) =
        ∑' p, dstPathWeight M (k : ℝ) i j p * V j := by
      refine tsum_congr fun p => ?_
      rw [dstPathWeight_shift, Real.rpow_natCast, dstPathAtomWeight, dstPathAtomRate]
      ring
    _ = _ := ((dstPathWeight_hasSum_natShift M k i j).mul_right (V j)).tsum_eq

/-- For analytic affine DST data, the second derivative is precisely the
exponential mixture with the paper's ordered-product terminal column. -/
theorem dstAffine_second_deriv_eq_path_exp {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) (z : ℝ) :
    let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
    iteratedDeriv 2 (F i) z =
      ∑' p : DSTPathAtom s, dstPathAtomWeight M V i p * Real.exp (-(dstPathAtomRate M i p * z)) := by
  let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
  change iteratedDeriv 2 (F i) z = ∑' p : DSTPathAtom s,
    dstPathAtomWeight M V i p * Real.exp (-(dstPathAtomRate M i p * z))
  have hs : Summable fun p : DSTPathAtom s => |dstPathAtomWeight M V i p| := by
    simpa only [Real.rpow_zero, mul_one] using summable_dstPathAtomWeight_shift M V i (a := 0) (by norm_num)
  have hRate (p : DSTPathAtom s) : dstPathAtomRate M i p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(dstPathRate_pos_le_one M i p.2).1.le, (dstPathRate_pos_le_one M i p.2).2⟩
  have hAna : AnalyticOnNhd ℝ (iteratedDeriv 2 (F i)) Set.univ := by
    rw [iteratedDeriv_eq_iterate]
    exact (hF i).iterated_deriv 2
  refine analytic_eq_tsum_weight_exp hs hRate hAna.analyticOn (fun k => ?_) z
  have hiter : iteratedDeriv k (iteratedDeriv 2 (F i)) = iteratedDeriv (k + 2) (F i) := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [hiter, tsum_dstPathAtomWeight_pow]
  have h₁ := dstAffine_tendsto_shifted_product M F a b (fun j => (hF j).contDiff) hrec k i
  have h₂ : Tendsto (fun n => ∑ j, shiftedProdUPartial M k n i j * V j) atTop
      (𝓝 (∑ j, (M.prodUInvPartial k * M.prodU) i j * V j)) :=
    tendsto_finsetSum Finset.univ fun j _ => (tendsto_shiftedProdUPartial M k i j).mul_const (V j)
  exact tendsto_nhds_unique h₁ h₂

end InfoTheory.PaperProofs.MarkovLz78Oscillations
