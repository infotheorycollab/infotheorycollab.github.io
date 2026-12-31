module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Excess

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

theorem strict_props (n : ℕ) : (strictCut n).PosSemidef ∧ strictCut n ≤ 1 := by
  constructor
  · exact (diag_positive (l := fun i : Bits n => if 2*pop i < n then 1 else 0)
      (by intro i; split <;> norm_num)).mul_mul_conjTranspose_same _
  · simpa only [strictCut,Spectral.functional_const,Complex.ofReal_one,one_smul] using
      (xData.lift n).functional_mono (f := fun i => if 2*pop i < n then 1 else 0)
        (g := fun _ => 1) (by intro i; split <;> norm_num)

theorem vacuum_weights (i : Bits n) :
    weights ((xData.lift n).Uᴴ *ᵥ mode n 0) i = (2:ℝ)⁻¹ ^ n := by
  rw [weights,mode_transform,amp_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← pow_mul,mul_comm n,pow_mul,div_pow,sq_sqrt (by norm_num)]
  norm_num

theorem vacuum_bounds (n : ℕ) :
    1 - centralMass n ≤ 2*Q (strictCut n) (mode n 0) ∧
    2*Q (strictCut n) (mode n 0) ≤ 1 := by
  let f := fun i : Bits n => if 2*pop i < n then (1:ℝ) else 0
  let c := (2:ℝ)⁻¹ ^ n
  have h : ∑ i : Bits n, c = 1 := by
    have hh := (xData.lift n).scale_eval (mode n 0) 1
    simp only [average,vacuum_weights,mode_size (Nat.zero_le n),mul_one] at hh
    exact hh.symm
  have hm : centralMass n = ∑ i : Bits n, if pop i = n/2 then c else 0 := by
    rw [← sum_filter,sum_const,pop_size,nsmul_eq_mul,centralMass,div_eq_mul_inv,show c = (2:ℝ)⁻¹ ^ n from rfl,inv_pow]
  have hk : 2*Q (strictCut n) (mode n 0) = ∑ i : Bits n, (c*f i + c*f (inverseBits n i)) := by
    rw [strictCut,Spectral.functional_eval,average]
    simp_rw [vacuum_weights]
    rw [sum_add_distrib,two_mul,← Equiv.sum_comp (inverseBits n) (fun i => c*f i)]
  have hc : 0 ≤ c := by unfold c; positivity
  rw [hk,← h,hm,← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun i _ => ?_
    unfold f
    rw [inverse_pop]
    have hl := pop_le i
    split_ifs <;> first | omega | linarith
  · refine sum_le_sum fun i _ => ?_
    unfold f
    rw [inverse_pop]
    split_ifs <;> first | omega | linarith

theorem vacuum_limit : Tendsto (fun n => Q (strictCut n) (mode n 0)) atTop (𝓝 (1/2)) := by
  have h := (central_vanish.const_sub 1).div_const 2
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => by linarith [(vacuum_bounds n).1]) (fun n => by linarith [(vacuum_bounds n).2])

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
