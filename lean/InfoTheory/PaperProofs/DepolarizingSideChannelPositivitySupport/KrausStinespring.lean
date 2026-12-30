import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymPositivityFull
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorKraus

/-! The Stinespring pair of the finite Kraus families used in Theorem 5. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators

variable {A B I : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

/-- Stack the Kraus operators with the same receiver-environment order used by
the manuscript's Stinespring output definitions. -/
def krausStinespring (K : I → Matrix B A ℂ) : Matrix (B × I) A ℂ :=
  Matrix.of fun bi a => K bi.2 bi.1 a

/-- The Kraus operators are the environment-coordinate blocks of a Stinespring matrix. -/
def stinespringKraus (V : Matrix (B × I) A ℂ) (i : I) : Matrix B A ℂ :=
  Matrix.of fun b a => V (b, i) a

theorem krausStinespring_stinespringKraus (V : Matrix (B × I) A ℂ) :
    krausStinespring (stinespringKraus V) = V := by
  ext ⟨b, i⟩ a
  rfl

theorem stinespringOut_krausStinespring (K : I → Matrix B A ℂ) (X : Matrix A A ℂ) :
    stinespringOut (krausStinespring K) X = krausLinear K X := by
  ext i j
  simp only [stinespringOut, partialTraceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, krausStinespring, krausLinear, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply]

theorem stinespringEnv_krausStinespring (K : I → Matrix B A ℂ) (X : Matrix A A ℂ) :
    stinespringEnv (krausStinespring K) X = krausComplement K X := by
  ext i j
  simp only [stinespringEnv, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    krausStinespring, krausComplement, Matrix.trace, Matrix.diag]

/-- The complement of the product Kraus dilation is the product of the
single-coordinate complements, including on entangled inputs. -/
theorem tensorKraus_complement_eq_tensorLinear {n : ℕ}
    (K : Fin n → I → Matrix B A ℂ) (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    krausComplement (tensorKraus K) X =
      tensorLinear (fun j => krausLinear (fun b : B => Matrix.of fun i a => K j i b a)) X := by
  rw [krausComplement_eq_krausLinear, tensorLinear_eq_tensorKraus] <;> rfl

/-- Each marginal has the trace of the joint Stinespring output. -/
theorem stinespring_trace_joint (V : Matrix (B × I) A ℂ) (X : Matrix A A ℂ) :
    (stinespringOut V X).trace = (V * X * Vᴴ).trace ∧
      (stinespringEnv V X).trace = (V * X * Vᴴ).trace := by
  constructor
  · simp only [stinespringOut, partialTraceRight, Matrix.trace, Matrix.diag, Matrix.of_apply,
      Fintype.sum_prod_type]
  · simp only [stinespringEnv, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm

/-- Both Stinespring marginals preserve trace for an isometry. -/
theorem stinespring_trace_iso {V : Matrix (B × I) A ℂ} (hV : Vᴴ * V = 1) (X : Matrix A A ℂ) :
    (stinespringOut V X).trace = X.trace ∧ (stinespringEnv V X).trace = X.trace := by
  have h := stinespring_trace_joint V X
  rwa [Matrix.trace_mul_cycle V, hV, Matrix.one_mul] at h

/-- Trace preservation of the receiver is exactly the isometry condition for
the stacked Kraus operators. -/
theorem krausStinespring_isometry (K : I → Matrix B A ℂ)
    (hTrace : ∀ X, (krausLinear K X).trace = X.trace) :
    (krausStinespring K)ᴴ * krausStinespring K = 1 := by
  let V := krausStinespring K
  apply Matrix.ext_iff_trace_mul_left.2
  intro X
  change (X * (Vᴴ * V)).trace = (X * 1).trace
  calc
    _ = (V * X * Vᴴ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (X * Vᴴ) V, ← Matrix.mul_assoc]
    _ = (stinespringOut V X).trace := (stinespring_trace_joint V X).1.symm
    _ = _ := by rw [stinespringOut_krausStinespring, hTrace, Matrix.mul_one]

run_cmd do
  for result in #[``stinespringOut_krausStinespring, ``stinespringEnv_krausStinespring,
      ``krausStinespring_stinespringKraus, ``tensorKraus_complement_eq_tensorLinear,
      ``stinespring_trace_iso, ``krausStinespring_isometry] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
