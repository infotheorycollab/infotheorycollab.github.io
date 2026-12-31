module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Pivots

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {P E : Op J}

namespace Spectral

theorem column_eval (D : Spectral A) (f : J → ℝ) (j : J) :
    D.functional f *ᵥ D.column j = (f j : ℂ) • D.column j := by
  have he : D.functional f * D.U = D.U * diagR f := by
    rw [functional,rotate,Matrix.mul_assoc,D.left,mul_one]
  funext i
  change (D.functional f * D.U) i j = _
  rw [he,diagR,mul_diagonal,Pi.smul_apply,smul_eq_mul,column,mul_comm]

def component [DecidableEq X] (D : Spectral A) (b : J → X) (x : X) :=
  D.functional (fun j => if b j = x then 1 else 0)

theorem sectors [DecidableEq X] (D : Spectral A) (b : J → X) :
    D.component b ∈ fullPOVM X J := by
  refine ⟨fun x => ?_,?_⟩
  · exact (diag_positive (fun j => show 0 ≤ (if b j = x then (1:ℝ) else 0) by
      split <;> norm_num)).mul_mul_conjTranspose_same D.U
  simp only [component,expand]
  rw [sum_comm]
  have he : D.functional (fun _ => 1) = 1 := by rw [functional_const,Complex.ofReal_one,one_smul]
  conv_rhs => rw [← he,expand]
  simp [ite_smul]

theorem component_povm [DecidableEq X] (D : Spectral A) (b : J → X) (x : X) :
    (D.component b x).PosSemidef ∧ D.component b x ≤ 1 := by
  have hh := D.sectors b
  exact ⟨hh.1 x,(single_le_sum (f := D.component b) (fun i _ => (hh.1 i).nonneg)
    (mem_univ x)).trans_eq hh.2⟩

omit [Fintype X] in
theorem component_cost [DecidableEq X] (D : Spectral A) (b : J → X) (x : X)
    (hE : E.PosSemidef) (hle : E ≤ D.component b x) (f : J → ℝ) (c : ℝ)
    (h : ∀ j, b j = x → f j = c) :
    obs (D.functional f) E = c * E.trace.re := by
  rw [D.trace_expand,D.trace_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : b j = x
  · rw [h j he]
  have hh : D.component b x *ᵥ D.column j = 0 := by
    rw [component,D.column_eval,ite_eq_right he,Complex.ofReal_zero,zero_smul]
  simp [Q,quad,kernel_sub hE hle hh]

theorem refined [DecidableEq X] (D : Spectral A) (b : J → X) (G : Spectral Z) :
    ∃ M ∈ fullPOVM (X × J) J, ∀ x j, M (x,j) ≤ D.component b x ∧
      (M (x,j)).trace.re ≤ 1 ∧ obs Z (M (x,j)) ≤ G.s j := by
  have hh x := spectral_pivots G (D.component_povm b x).1 (D.component_povm b x).2
    univ (fun i hi => (hi (mem_univ i)).elim)
  choose F hF hf using hh
  refine ⟨fun y => F y.1 y.2,⟨fun y => (hf y.1 y.2).1,?_⟩,fun x j =>
    ⟨(hf x j).2.1,(hf x j).2.2.1,(hf x j).2.2.2.1⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [hF,(D.sectors b).2]

end Spectral

theorem equal_counts {n : ℕ} (l : J → ℝ) {i j : Fin n → J} (h : bins i = bins j) :
    mass l i = mass l j := by
  classical
  have he (w : Fin n → J) : mass l w = ∏ a, l a ^ (bins w a).val := by
    unfold mass
    rw [← prod_fiberwise_of_maps_to (g := w) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun a _ => ?_
    simp only [bins,← prod_const]
    exact prod_congr rfl fun k hk => congrArg l (mem_filter.mp hk).2
  rw [he,he,h]

theorem equal_qubit {n : ℕ} (l : Fin 2 → ℝ) {i j : Fin n → Fin 2} (h : bins i 0 = bins j 0) :
    mass l i = mass l j := by
  have he (w : Fin n → Fin 2) : (bins w 0).val + (bins w 1).val = n := by
    have hh := card_filter_add_card_filter_not (s := univ) (p := fun k => w k = 0)
    have ht : (fun k => ¬ w k = 0) = (fun k => w k = 1) := by
      funext k
      generalize w k = i
      fin_cases i <;> simp
    simp only [ht,card_univ,Fintype.card_fin] at hh
    exact hh
  apply equal_counts
  funext k
  fin_cases k
  · exact h
  · apply Fin.ext
    have hh := he i
    rw [h] at hh
    exact Nat.add_left_cancel (hh.trans (he j).symm)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
