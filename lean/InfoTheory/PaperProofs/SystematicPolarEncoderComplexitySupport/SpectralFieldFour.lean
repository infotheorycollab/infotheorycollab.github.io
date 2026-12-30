import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralIdentity
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-! The concrete field of four elements in the Reed--Muller spectral identity. -/

open Matrix Polynomial

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable def spectralQuadratic : Polynomial (ZMod 2) := X ^ 2 + X + 1

private theorem spectralQuadratic_degree : spectralQuadratic.natDegree = 2 := by
  unfold spectralQuadratic
  compute_degree!

theorem spectralQuadratic_irreducible : Irreducible spectralQuadratic := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [spectralQuadratic_degree]
  · intro a
    simp only [spectralQuadratic, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_X_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    fin_cases a <;> decide

local instance : Fact (Irreducible spectralQuadratic) := ⟨spectralQuadratic_irreducible⟩

/-- The quotient of the binary polynomial ring by the printed quadratic. -/
abbrev SpectralFieldFour := AdjoinRoot spectralQuadratic

noncomputable abbrev spectralRoot : SpectralFieldFour := AdjoinRoot.root spectralQuadratic

theorem spectralRoot_quadratic : spectralRoot ^ 2 + spectralRoot + 1 = 0 := by
  calc
    _ = Polynomial.eval₂ (AdjoinRoot.of spectralQuadratic) spectralRoot (X ^ 2 + X + 1) := by
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one]
    _ = 0 := AdjoinRoot.eval₂_root spectralQuadratic

theorem spectralFieldFour_card : Nat.card SpectralFieldFour = 4 := by
  let basis := AdjoinRoot.powerBasis spectralQuadratic_irreducible.ne_zero
  let _ : Module.Finite (ZMod 2) SpectralFieldFour := basis.finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, basis.finrank]
  rw [show basis.dim = 2 from spectralQuadratic_degree]
  norm_num

/-- The exact spectral conjugation with the root of the defining quadratic in
the quotient field of four elements. -/
theorem spectral_identity_fieldFour (m : ℕ) :
    (zetaOver m : Matrix (Word m) (Word m) SpectralFieldFour) *
      diagonal (fun v => spectralRoot ^ wordWeight v) * zetaOver m =
    diagonal (fun v => spectralRoot ^ (2 * wordWeight v)) * zetaOver m *
      diagonal (fun v => spectralRoot ^ (2 * wordWeight v)) := by
  let _ : CharP SpectralFieldFour 2 :=
    charP_of_injective_ringHom (AdjoinRoot.of spectralQuadratic).injective 2
  exact zetaOver_spectral_identity_charTwo spectralRoot spectralRoot_quadratic m

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
