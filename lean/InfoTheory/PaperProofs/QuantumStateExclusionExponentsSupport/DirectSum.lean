module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Seeds

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {J X I : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype I]
variable {K : I → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
variable {V : ∀ i, Matrix J (K i) ℂ} {ρ : X → Op J} {σ : ∀ i, X → Op (K i)} {c : ℝ}

def pack (V : ∀ i, Matrix J (K i) ℂ) (M : ∀ i, X → Op (K i)) (x : X) :=
  ∑ i, V i * M i x * (V i)ᴴ

def compress (V : ∀ i, Matrix J (K i) ℂ) (N : X → Op J) (i : I) (x : X) :=
  (V i)ᴴ * N x * V i

omit [Fintype J] in
theorem pack_measurement (hv : ∑ i, V i * (V i)ᴴ = 1) {M : ∀ i, X → Op (K i)}
    (hm : ∀ i, M i ∈ fullPOVM X (K i)) : pack V M ∈ fullPOVM X J := by
  refine ⟨fun x => (sum_nonneg fun i _ => (((hm i).1 x).mul_mul_conjTranspose_same (V i)).nonneg).posSemidef,?_⟩
  unfold pack
  rw [sum_comm]
  simp_rw [← Matrix.sum_mul,← Matrix.mul_sum,fun i => (hm i).2,Matrix.mul_one]
  exact hv

omit [Fintype I] [∀ i, Fintype (K i)] in
theorem compress_measurement (hu : ∀ i, (V i)ᴴ * V i = 1) {N : X → Op J}
    (hn : N ∈ fullPOVM X J) (i : I) : compress V N i ∈ fullPOVM X (K i) := by
  refine ⟨fun x => (hn.1 x).conjTranspose_mul_mul_same _,?_⟩
  rw [show ∑ x, compress V N i x = (V i)ᴴ * (∑ x, N x) * V i by
    simp only [compress,Matrix.mul_sum,Matrix.sum_mul],hn.2,Matrix.mul_one,hu]

omit [DecidableEq J] in
theorem pack_cost (hu : ∀ i, (V i)ᴴ * V i = 1)
    (hρ : ∀ i x, ρ x * V i = (c:ℂ) • (V i * σ i x))
    (p : X → ℝ) (M : ∀ i, X → Op (K i)) :
    exclusionCost ρ p (pack V M) = c * ∑ i, exclusionCost (σ i) p (M i) := by
  simp only [exclusionCost,pack,trace_sum,Complex.re_sum,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  have he : (ρ x * (V i * M i x * (V i)ᴴ)).trace =
      (c:ℂ) * (σ i x * M i x).trace := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hρ,Matrix.smul_mul,Matrix.smul_mul,trace_smul,
      smul_eq_mul,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul]
  rw [he,Complex.re_ofReal_mul,mul_left_comm]

omit [∀ i, DecidableEq (K i)] in
theorem compress_cost (hv : ∑ i, V i * (V i)ᴴ = 1)
    (hρ : ∀ i x, ρ x * V i = (c:ℂ) • (V i * σ i x))
    (p : X → ℝ) (N : X → Op J) :
    exclusionCost ρ p N = c * ∑ i, exclusionCost (σ i) p (compress V N i) := by
  have he (x : X) : ρ x = ∑ i, (c:ℂ) • (V i * σ i x * (V i)ᴴ) := by
    conv_lhs => rw [← mul_one (ρ x),← hv]
    simp only [Matrix.mul_sum,← Matrix.mul_assoc,hρ,Matrix.smul_mul]
  simp only [exclusionCost,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [he x,Matrix.sum_mul,trace_sum,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht : (V i * σ i x * (V i)ᴴ * N x).trace = (σ i x * compress V N i x).trace := by
    simp only [compress,Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,ht,Complex.re_ofReal_mul,mul_left_comm]

/-- The multiplicity spaces need not be averaged: compression and
reassembly preserve exactly the cost on the supplied invariant blocks. -/
theorem direct_sum_minimum (hu : ∀ i, (V i)ᴴ * V i = 1) (hv : ∑ i, V i * (V i)ᴴ = 1)
    (hρ : ∀ i x, ρ x * V i = (c:ℂ) • (V i * σ i x)) (hc : 0 ≤ c)
    (p : X → ℝ) (v : I → ℝ)
    (hatt : ∀ i, ∃ M ∈ fullPOVM X (K i), exclusionCost (σ i) p M = v i)
    (hmin : ∀ i, ∀ M ∈ fullPOVM X (K i), v i ≤ exclusionCost (σ i) p M) :
    sInf (exclusionCost ρ p '' fullPOVM X J) = c * ∑ i, v i := by
  apply IsLeast.csInf_eq
  constructor
  · choose M hM he using hatt
    refine ⟨_,pack_measurement hv hM,?_⟩
    rw [pack_cost hu hρ]
    simp_rw [he]
  · rintro _ ⟨N,hN,rfl⟩
    rw [compress_cost hv hρ]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => hmin i _ (compress_measurement hu hN i)) hc

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
