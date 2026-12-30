import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.GramPower
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Model
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

def UnitColumns (V : Matrix D U ℂ) := ∀ i, (Vᴴ * V) i i = 1

def col (V : Matrix D U ℂ) (i : U) := fun j => V j i

def project (V : Matrix D U ℂ) (i : U) : Op D := vecMulVec (col V i) (star (col V i))

lemma proj_trace {V : Matrix D U ℂ} (h : UnitColumns V) (i : U) :
    (project V i).trace = 1 := by
  simpa [project,vecMulVec_apply,col,Matrix.trace,Matrix.diag,Matrix.mul_apply,mul_comm] using h i

def ensemble (V : Matrix D U ℂ) (h : UnitColumns V) : Ensemble U D :=
  ⟨project V,fun i => posSemidef_vecMulVec_self_star _,proj_trace h⟩

lemma state_eq (V : Matrix D U ℂ) (h : UnitColumns V) (p : U → ℝ) :
    (ensemble V h).state p = weighted V p := by
  ext i j
  rw [weighted,Matrix.mul_apply]
  simp only [Ensemble.state,ensemble,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_diagonal,Matrix.conjTranspose_apply,project,
    vecMulVec_apply,col,Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma half_star (p : U → ℝ) : (powers p (1/2))ᴴ = powers p (1/2) := by
  simp [powers]

lemma gram_psd (V : Matrix D U ℂ) (p : U → ℝ) : (gram V p).PosSemidef := by
  simpa only [half_star,gram] using
    (posSemidef_conjTranspose_mul_self V).conjTranspose_mul_mul_same (powers p (1/2))

lemma gram_diag {V : Matrix D U ℂ} (h : UnitColumns V) {p : U → ℝ} (hp : ∀ i, 0 ≤ p i)
    (i : U) : gram V p i i = (p i : ℂ) := by
  rw [gram,powers,Matrix.mul_diagonal,Matrix.diagonal_mul,h i,mul_one]
  have he := congrArg (fun A : Op U => A i i) (positive_half hp)
  simpa [powers,Matrix.diagonal_mul,Matrix.mul_diagonal] using he

lemma gram_trace {V : Matrix D U ℂ} (h : UnitColumns V) {p : U → ℝ}
    (hp : p ∈ stdSimplex ℝ U) : (gram V p).trace = 1 := by
  simp [Matrix.trace,Matrix.diag,gram_diag h hp.1,← Complex.ofReal_sum,hp.2]

def Supported (M : Op U) (p : U → ℝ) := ∀ i, p i = 0 → ∀ j, M i j = 0

lemma gram_supported (V : Matrix D U ℂ) (p : U → ℝ) : Supported (gram V p) p := by
  intro i hi j
  simp [gram,powers,Matrix.mul_diagonal,Matrix.diagonal_mul,hi,zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)]

def relative (M : Op U) (p : U → ℝ) :=
  (negS M - ∑ i, (M i i).re * Real.log (p i)) / Real.log 2

lemma rel_eq {V : Matrix D U ℂ} (h : UnitColumns V) {p : U → ℝ} (hp : ∀ i, 0 ≤ p i) :
    relative (gram V p) p = (negS (weighted V p) - energy p) / Real.log 2 := by
  simp only [relative,gram_diag h hp,Complex.ofReal_re,negS,
    gram_cycle V hp entropyTerm (by simp [entropyTerm])]
  rfl

def div (M : Op U) (p : U → ℝ) (a : ℝ) :=
  log (trPower a (powers p ((1-a)/(2*a)) * M * powers p ((1-a)/(2*a)))) /
    (a-1) / log 2

/-- Müller-Lennert, Dupuis, Szehr, Fehr and Tomamichel, Theorems 5 and 7,
restricted to a diagonal comparison state. Vanishing rows express support
containment for a Hermitian first argument. -/
def Cited (U : Type) [Fintype U] [DecidableEq U] :=
  ∀ M : Op U, M.PosSemidef → M.trace = 1 → ∀ p ∈ stdSimplex ℝ U, Supported M p →
    MonotoneOn (div M p) (Ioi 1) ∧ Tendsto (div M p) (𝓝[>] 1) (𝓝 (relative M p))

def score (V : Matrix D U ℂ) (p : U → ℝ) (a : ℝ) :=
  if a = 1 then (negS (weighted V p) - energy p) / log 2 else div (gram V p) p a

def gamma (V : G → Matrix D U ℂ) (a : ℝ) :=
  sSup {x | ∃ g p, p ∈ stdSimplex ℝ U ∧ score (V g) p a = x}

theorem one (V : G → Matrix D U ℂ) :
    gamma V 1 = sSup {x | ∃ g p, p ∈ stdSimplex ℝ U ∧
      (negS (weighted (V g) p) - energy p) / Real.log 2 = x} := by simp [gamma,score]

open Lean in
run_cmd do
  for n in #[``UnitColumns, ``col, ``project, ``proj_trace, ``ensemble, ``state_eq, ``half_star, ``gram_psd, ``gram_diag, ``gram_trace, ``Supported, ``gram_supported, ``relative, ``rel_eq, ``div, ``Cited, ``score, ``gamma, ``one] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end
