module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Ordered

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}

variable [Fintype X] {M : X → Op (Fin 2)} {s : Option Bool → ℝ}

theorem single_comparison {C : ℝ} (hC : 0 < C)
    (hu : ∀ (Y : Type) [Fintype Y] (F : Y → Op (Fin 2)) (t : Option Bool → ℝ),
      law t → F ∈ fullPOVM Y (Fin 2) → C ≤ ∑ x, overlapCoeff t (fun k => obs (equator p k) (F x)))
    {R : ℝ} (h : R ∈ blockRates (equator p) 1) : R ≤ -log C := by
  obtain ⟨Y,i,N,hN,t,ht,hb⟩ := h
  let := i
  let e := (Equiv.funUnique (Fin 1) (Fin 2)).symm
  let F y := (N y).submatrix e e
  have hf : F ∈ fullPOVM Y (Fin 2) := by
    refine ⟨fun y => (hN.1 y).submatrix e,?_⟩
    have he : ∑ y, F y = (∑ y, N y).submatrix e e := by
      ext; simp only [F,submatrix_apply,Matrix.sum_apply]
    rw [he,hN.2,submatrix_one_equiv]
  have he (y : Y) (B : Op (Fin 2)) : obs B (F y) = obs (tensor 1 B) (N y) := by
    have hh : (tensor 1 B).submatrix e e = B := by
      ext; simp [tensor,e,Equiv.funUnique]
    rw [obs,obs,← trace_relabel (N y * tensor 1 B) e,← submatrix_mul_equiv (N y) (tensor 1 B) e e e,hh]
  have hh := hu Y F t ht hf
  simp_rw [he] at hh
  have hk := log_le_log hC (hh.trans hb)
  rw [log_exp,Nat.cast_one] at hk
  linarith

theorem single_copy (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) {R : ℝ} (h : R ∈ blockRates (equator p) 1) :
    R ≤ -log (starQ p / 2 * exp (binaryEntropy (thetaQ p))) := by
  have hq := hp.1.trans (starQ_bounds hp).1
  exact single_comparison (by positivity) (fun _ _ _ _ ht hf => single_overlap hp ht hf) h

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
