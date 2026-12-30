import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

def σ : Fin 4 → Op (Fin 2) := ![pauliI, pauliX, pauliY, pauliZ]

def Weights (p : Fin 4 → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma sigma_star (i : Fin 4) : (σ i)ᴴ = σ i := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp [σ,pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply]

lemma sigma_sq (i : Fin 4) : σ i * σ i = 1 := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp [σ,pauliI,pauliX,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

lemma sigma_orth (i : Fin 4) (x y : Fin 2) :
    (∑ b, conj (σ i b x) * σ i b y) = if x = y then 1 else 0 := by
  have he : (σ i)ᴴ * σ i = 1 := by rw [sigma_star,sigma_sq]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,Matrix.one_apply,
    Complex.star_def] using congrArg (fun M => M x y) he

def Pauli (p : Fin 4 → ℝ) (hp : Weights p) : Chan (Fin 2) (Fin 2) (Fin 4) where
  V := Matrix.of fun i x => (Real.sqrt (p i.2) : ℂ) * σ i.2 i.1 x
  iso := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,map_mul,
      Complex.conj_ofReal]
    have h (e : Fin 4) (b : Fin 2) :
        (Real.sqrt (p e):ℂ) * conj (σ e b x) * ((Real.sqrt (p e):ℂ) * σ e b y) =
          (p e:ℂ) * (conj (σ e b x) * σ e b y) := by
      rw [mul_mul_mul_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (hp.1 e)]
    simp_rw [h,← Finset.mul_sum,sigma_orth]
    rw [← Finset.sum_mul,← Complex.ofReal_sum,hp.2,Complex.ofReal_one,one_mul]


open Lean in
run_cmd do
  for n in #[``Weights, ``sigma_star, ``sigma_sq, ``sigma_orth, ``Pauli] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
