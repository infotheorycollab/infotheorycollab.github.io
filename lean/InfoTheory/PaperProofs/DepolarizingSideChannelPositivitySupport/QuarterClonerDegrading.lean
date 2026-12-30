import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockRecovery
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolChoiShift
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorComposition
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core

/-! An explicit degrading map for the cloner dilation at the quarter-noise boundary. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder Kronecker

private abbrev Qubit := Fin 2
private abbrev ClonerEnv := Qubit × Qubit

/-- The environment records the second clone and the Kraus index of the cloner. -/
noncomputable def quarterClonerKraus (e : ClonerEnv) : Matrix Qubit Qubit ℂ :=
  Matrix.of fun b a => (Real.sqrt (2 / 3 : ℝ) : ℂ) * P_sym (b, e.1) (a, e.2)

private theorem cloner_projector_hermitian : P_sym.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [P_sym, swapMat, Matrix.conjTranspose_apply, Matrix.one_apply]

private theorem quarterCloner_joint_entry (X : Matrix Qubit Qubit ℂ) (i j : Qubit × Qubit) :
    (∑ z : Qubit, ∑ a : Qubit, ∑ b : Qubit,
      quarterClonerKraus (i.2, z) i.1 a * X a b *
        star (quarterClonerKraus (j.2, z) j.1 b)) = clonerApply X i j := by
  have hStar (u v : Qubit × Qubit) : star (P_sym u v) = P_sym v u := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun cloner_projector_hermitian.eq v) u
  have hSqrt : (Real.sqrt (2 / 3 : ℝ) : ℂ) * (Real.sqrt (2 / 3 : ℝ) : ℂ) =
      ((2 / 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  have hTerm (z a b : Qubit) :
      quarterClonerKraus (i.2, z) i.1 a * X a b * star (quarterClonerKraus (j.2, z) j.1 b) =
        ((2 / 3 : ℝ) : ℂ) * (P_sym i (a, z) * X a b * P_sym (b, z) j) := by
    simp only [quarterClonerKraus, Matrix.of_apply, star_mul',
      show star (Real.sqrt (2 / 3 : ℝ) : ℂ) = (Real.sqrt (2 / 3 : ℝ) : ℂ) by simp, hStar]
    calc
      _ = ((Real.sqrt (2 / 3 : ℝ) : ℂ) * (Real.sqrt (2 / 3 : ℝ) : ℂ)) *
          (P_sym i (a, z) * X a b * P_sym (b, z) j) := by ring
      _ = _ := by rw [hSqrt]
  simp_rw [hTerm, ← Finset.mul_sum]
  simp only [clonerApply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, pauliI] <;> ring

/-- The receiver of the cloner dilation is exactly the left clone. -/
theorem quarterCloner_receiver : krausLinear quarterClonerKraus = depolLinear (1 / 4) := by
  apply LinearMap.ext
  intro X
  ext r s
  change (krausLinear quarterClonerKraus X) r s = depolApply (1 / 4) X r s
  rw [← clonerApply_marginal_left X]
  simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [← quarterCloner_joint_entry X (r, t) (s, t)]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private def forgetClonerKraus (z : ClonerEnv × Qubit) : Matrix Qubit ClonerEnv ℂ :=
  Matrix.of fun b a => if z.1.1 = 0 ∧ z.2 = 0 ∧ b = a.1 ∧ z.1.2 = a.2 then 1 else 0

/-- Discarding the extra Kraus index leaves the right clone. -/
def forgetCloner : Matrix ClonerEnv ClonerEnv ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ :=
  krausLinear forgetClonerKraus

theorem forgetCloner_hasKrausForm : HasKrausForm forgetCloner := ⟨forgetClonerKraus, rfl⟩

theorem forgetCloner_partialTrace (X : Matrix ClonerEnv ClonerEnv ℂ) :
    forgetCloner X = partialTraceRight X := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [forgetCloner, forgetClonerKraus, krausLinear, Matrix.sum_apply, Matrix.mul_apply,
      partialTraceRight, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem forgetCloner_trace (X : Matrix ClonerEnv ClonerEnv ℂ) : (forgetCloner X).trace = X.trace := by
  rw [forgetCloner_partialTrace]
  simp only [partialTraceRight, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]

/-- The environment degrading map gives the right marginal of the symmetric cloner. -/
theorem quarterCloner_degraded_environment (X : Matrix Qubit Qubit ℂ) :
    forgetCloner (krausComplement quarterClonerKraus X) = depolLinear (1 / 4) X := by
  change forgetCloner (krausComplement quarterClonerKraus X) = depolApply (1 / 4) X
  rw [forgetCloner_partialTrace, ← clonerApply_marginal_right X]
  ext r s
  simp only [partialTraceRight, Matrix.of_apply, krausComplement, Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← quarterCloner_joint_entry X (t, r) (t, s)]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The same degrading channel acts on every entangled input to n uses. -/
theorem quarterCloner_product_degraded_environment (n : ℕ)
    (X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) :
    tensorLinear (fun _ => forgetCloner) (krausComplement (tensorKraus (fun _ => quarterClonerKraus)) X) =
      krausLinear (tensorKraus (fun _ => quarterClonerKraus)) X := by
  let E := krausLinear (fun b : Qubit => Matrix.of fun i a => quarterClonerKraus i b a)
  have hEnv : krausComplement (tensorKraus (fun _ => quarterClonerKraus)) X =
      tensorLinear (fun _ => E) X := by
    rw [krausComplement_eq_krausLinear, tensorLinear_eq_tensorKraus] <;> rfl
  have hMap : forgetCloner.comp E = krausLinear quarterClonerKraus := by
    apply LinearMap.ext
    intro Y
    change forgetCloner (E Y) = _
    rw [quarterCloner_receiver, ← quarterCloner_degraded_environment Y, krausComplement_eq_krausLinear]
  rw [hEnv, ← LinearMap.comp_apply, tensorLinear_comp]
  simp only [hMap, tensorLinear_eq_tensorKraus]

run_cmd do
  for result in #[``quarterCloner_receiver, ``forgetCloner_hasKrausForm,
      ``forgetCloner_partialTrace, ``forgetCloner_trace, ``quarterCloner_degraded_environment,
      ``quarterCloner_product_degraded_environment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
