import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core

/-! Preservation of support inclusion by finite Kraus maps. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Positive input support inclusion is preserved by a Kraus action. -/
theorem suppIncluded_krausLinear (K : C → Matrix B A ℂ) {ρ σ : Matrix A A ℂ}
    (hσ : σ.PosSemidef) (hSupport : suppIncluded ρ σ) :
    suppIncluded (krausLinear K ρ) (krausLinear K σ) := by
  intro v hv
  let w (i : C) := (K i)ᴴ.mulVec v
  have hQuad (i : C) :
      star v ⬝ᵥ (K i * σ * (K i)ᴴ).mulVec v = star (w i) ⬝ᵥ σ.mulVec (w i) := by
    have hW : star (w i) = star v ᵥ* K i := by
      simpa [w, Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec (K i)ᴴ v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hW]
  have hSum : star v ⬝ᵥ (krausLinear K σ).mulVec v =
      ∑ i, star (w i) ⬝ᵥ σ.mulVec (w i) := by
    simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_mulVec, dotProduct_sum, hQuad]
  rw [hv, dotProduct_zero] at hSum
  have hRe := congrArg Complex.re hSum.symm
  simp only [Complex.re_sum, Complex.zero_re] at hRe
  have hKill (i : C) : σ.mulVec (w i) = 0 := by
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hσ.re_dotProduct_nonneg (w j))).1
      hRe i (Finset.mem_univ i)
    have hi := hσ.isHermitian.im_star_dotProduct_mulVec_self (w i)
    exact hσ.dotProduct_mulVec_zero_iff.1 (Complex.ext hr hi)
  have hApply (i : C) : (K i * ρ * (K i)ᴴ).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (K i).mulVec (ρ.mulVec (w i)) = 0
    rw [hSupport _ (hKill i), Matrix.mulVec_zero]
  simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_mulVec, hApply, Finset.sum_const_zero]

/-- Input support inclusion is preserved by every complementary Kraus output. -/
theorem suppIncluded_krausComplement [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (K : C → Matrix B A ℂ) {ρ σ : Matrix A A ℂ}
    (hσ : σ.PosSemidef) (hSupport : suppIncluded ρ σ) :
    suppIncluded (krausComplement K ρ) (krausComplement K σ) := by
  rw [krausComplement_eq_krausLinear, krausComplement_eq_krausLinear]
  exact suppIncluded_krausLinear _ hσ hSupport

run_cmd do
  for result in #[``suppIncluded_krausLinear, ``suppIncluded_krausComplement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
