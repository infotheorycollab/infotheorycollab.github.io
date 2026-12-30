import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTTaylor

/-! Ordered tail products for the Poissonized DST Taylor coefficients. -/

noncomputable section

open Filter
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Finite product of the inverse factors starting at index `k + 2`. -/
def shiftedProdUPartial {s : ℕ} (M : PosMarkov s) (k : ℕ) :
    ℕ → Matrix (Fin s) (Fin s) ℝ
  | 0 => 1
  | n + 1 => shiftedProdUPartial M k n * PosMarkov.neumannInv (M.entryPowMat (k + n + 2))

private theorem shiftedProdUPartial_eq {s : ℕ} (M : PosMarkov s) (k n : ℕ) :
    shiftedProdUPartial M k n = M.prodUInvPartial k * M.prodUPartial (k + n) := by
  induction n with
  | zero => simpa [shiftedProdUPartial] using (M.prodUInvPartial_mul k).symm
  | succ n ih =>
    change shiftedProdUPartial M k n * PosMarkov.neumannInv (M.entryPowMat (k + n + 2)) =
      M.prodUInvPartial k * (M.prodUPartial (k + n) *
        PosMarkov.neumannInv (M.entryPowMat (k + n + 2)))
    rw [ih, Matrix.mul_assoc]

/-- The shifted tail of the inverse product converges entrywise to
`Uₖ⁻¹ U`. -/
theorem tendsto_shiftedProdUPartial {s : ℕ} (M : PosMarkov s) (k : ℕ) (i j : Fin s) :
    Tendsto (fun n => shiftedProdUPartial M k n i j) atTop
      (𝓝 ((M.prodUInvPartial k * M.prodU) i j)) := by
  simp only [shiftedProdUPartial_eq, Matrix.mul_apply]
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  have h := (M.tendsto_prodUPartial l j).comp (tendsto_add_atTop_nat k)
  simpa only [Function.comp_apply, Nat.add_comm k] using h.const_mul (M.prodUInvPartial k i l)

/-- Applying the shifted product to `U⁻¹ v₀` recovers the Taylor coefficient
from the recurrence, as in Appendix B. -/
theorem taylorRecurrence_tendsto_shifted_product {s : ℕ} (M : PosMarkov s)
    (v : ℕ → Fin s → ℝ)
    (hrec : ∀ k i, v (k + 1) i = v k i - ∑ j, M.P i j ^ (k + 2) * v k j)
    (k : ℕ) (i : Fin s) :
    Tendsto (fun n => ∑ j, shiftedProdUPartial M k n i j * (M.prodUInv *ᵥ v 0) j) atTop
      (𝓝 (v k i)) := by
  have hlim : v k = (M.prodUInvPartial k * M.prodU) *ᵥ (M.prodUInv *ᵥ v 0) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (v 0) M.prodU M.prodUInv,
      M.prodU_mul_prodUInv, Matrix.one_mulVec]
    exact funext (taylorRecurrence_eq_prodUInvPartial M v hrec k)
  rw [hlim]
  exact tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_shiftedProdUPartial M k i j).mul_const ((M.prodUInv *ᵥ v 0) j)

/-- The second derivatives of smooth affine Poisson solutions have the
shifted-product coefficient representation in Appendix B. -/
theorem dstAffine_tendsto_shifted_product {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ) (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (k : ℕ) (i : Fin s) :
    Tendsto (fun n => ∑ j, shiftedProdUPartial M k n i j *
      (M.prodUInv *ᵥ fun r => iteratedDeriv 2 (F r) 0) j) atTop
      (𝓝 ((-1 : ℝ) ^ k * iteratedDeriv (k + 2) (F i) 0)) := by
  let v : ℕ → Fin s → ℝ := fun n r => (-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F r) 0
  have h := taylorRecurrence_tendsto_shifted_product M v
    (dstAffine_signedTaylor_recurrence M F a b hF hrec) k i
  simpa only [v, zero_add, pow_zero, one_mul] using h

end InfoTheory.PaperProofs.MarkovLz78Oscillations
