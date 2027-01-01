import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.LCU

/-! The cutoff is performed on a known matrix before any preparation call. -/
noncomputable section
open Matrix Real Finset InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Batch
variable {d : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {j : Fin d × E} {L : ℝ}

def clipped (L : ℝ) (X : Mat d) : Mat d := if ‖X‖ ≤ L then L⁻¹ • X else 0

lemma clipped_norm (hL : 0 < L) (X : Mat d) : ‖clipped L X‖ ≤ 1 := by
  unfold clipped
  split
  · rename_i h
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hL,mul_one]
    exact h
  simp

lemma clipped_order (hL : 0 < L) {X : Mat d} (hx : X.IsHermitian) :
    clipped L X ∈ Set.Icc (-1:Mat d) 1 := by
  have hh : IsSelfAdjoint (clipped L X) := by
    unfold IsSelfAdjoint clipped
    split <;> simp [star_eq_conjTranspose,hx.eq]
  have hu := hh.le_algebraMap_norm_self
  have hl := hh.neg_algebraMap_norm_le_self
  have ht : algebraMap ℝ (Mat d) ‖clipped L X‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_of_le_one_left (by exact zero_le_one) (clipped_norm hL X)
  exact ⟨(neg_le_neg ht).trans hl,hu.trans ht⟩

def sensor (hL : 0 < L) (X : Mat d) (hx : X.IsHermitian) : Effect d :=
  ⟨(1/2:ℝ) • (1+clipped L X),by
    have hh := clipped_order hL hx
    constructor
    · rw [add_comm]
      exact (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (neg_le_iff_add_nonneg.mp hh.1)).posSemidef
    rw [show (1:Mat d)-(1/2:ℝ) • (1+clipped L X) = (1/2:ℝ) • (1-clipped L X) by module]
    exact (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sub_nonneg.mpr hh.2)).posSemidef⟩

def coord (ρ : DensityMatrix d) (hL : 0 < L) (X : Mat d) (hx : X.IsHermitian) :=
  2*prob ρ (sensor hL X hx)-1

lemma coord_range (ρ : DensityMatrix d) (hL : 0 < L) (X : Mat d) (hx : X.IsHermitian) :
    |coord ρ hL X hx| ≤ 1 := by
  obtain ⟨hl,hu⟩ := prob_range ρ (sensor hL X hx)
  unfold coord
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma coord_eval (ρ : DensityMatrix d) (hL : 0 < L) (X : Mat d) (hx : X.IsHermitian) :
    coord ρ hL X hx = if ‖X‖ ≤ L then (X*ρ.mat).trace.re/L else 0 := by
  unfold coord prob sensor
  simp only [clipped,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,trace_smul,trace_add,ρ.trace_one]
  split <;> simp [div_eq_inv_mul] <;> field_simp <;> ring

def point (j : Fin d × E) : I ↪ flag d E I :=
  ⟨fun i => (j,false,i),fun _ _ h => congrArg (fun z => z.2.2) h⟩

lemma signed_compression (u : Oracle d E j) (hL : 0 < L) (X : I → Mat d)
    (hx : ∀ i, (X i).IsHermitian) (i k : I) :
    conjugate (reflect fun a => sensor hL (X a) (hx a)) u.gate (point j i) (point j k) =
      if i=k then (coord u.state hL (X i) (hx i) : ℂ) else 0 := by
  rw [show point j i=(j,false,i) from rfl,show point j k=(j,false,k) from rfl,phase_input]
  by_cases h : i=k
  · subst k
    have hh := posSemidef_mul_trace_nonneg (sensor hL (X i) (hx i)).property.1 u.state.posSemidef
    simp [coord,prob,Complex.ext_iff,hh.2]
  simp [h]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
