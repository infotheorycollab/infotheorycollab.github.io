module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Central

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

def coupling (n k : ℕ) := pairing (mode n 0) (strictCut n *ᵥ mode n k)
def targetWeight (h : ℕ) := (√(π/2))⁻¹ ^ 2 * limitingRatio h / (4*(2*h+1:ℝ))

theorem amp_zero (i : Bits n) : amp n 0 i = (√2/2)^n := by
  have he : (kraw n (pop i)).coeff 0 = 1 := by
    have hx : constantCoeff (X:ℝ[X]) = 0 := by rw [constantCoeff_apply,coeff_X_zero]
    simp [kraw,← constantCoeff_apply,hx]
  simp [amp,he]

theorem coupling_raw (n k : ℕ) :
    coupling n k = (2:ℝ)⁻¹ ^ n / √(n.choose k:ℝ) *
    ∑ i : Bits n, if 2*pop i < n then (kraw n (pop i)).coeff k else 0 := by
  let D := xData.lift n
  have he (v : Bits n → ℂ) : star (D.Uᴴ *ᵥ v) = star v ᵥ* D.U := by
    rw [star_mulVec,conjTranspose_conjTranspose]
  unfold coupling pairing strictCut Spectral.functional rotate
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← he,diagR,
    dotProduct,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,mulVec_diagonal]
  unfold D
  rw [mode_transform,amp_zero,mode_transform,amp]
  split
  · have h : ((√2/2)^n:ℝ)*((√2/2)^n:ℝ) = (2:ℝ)⁻¹ ^ n := by
      rw [← mul_pow,← sq,div_pow,sq_sqrt (by norm_num)]
      norm_num
    rw [← h]
    simp only [Complex.ofReal_one,one_mul,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  · simp

theorem kraw_half_sum (n k : ℕ) :
    (∑ i : Bits (n+1), if 2*pop i < n+1 then (kraw (n+1) (pop i)).coeff (k+1) else 0) =
    ((n+1).choose (k+1):ℝ) * (kraw n k).coeff (n/2) := by
  by_cases hk : k ≤ n
  · have hu := kraw_partial (k := k+1) (n := n+1) (by omega) (by omega) (n/2)
    simp only [Nat.add_sub_cancel] at hu
    rw [← hu,mul_sum]
    simp_rw [kraw_dual (n+1) (k+1)]
    have he r : ((n+1).choose r:ℝ)*(kraw (n+1) r).coeff (k+1) =
        ∑ i : Bits (n+1), if pop i = r then (kraw (n+1) (pop i)).coeff (k+1) else 0 := by
      rw [← sum_filter,← pop_size,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_ite_eq,mem_range]
    simp only [show 2*pop i < n+1 ↔ pop i < n/2+1 by omega]
  · have he (i : Bits (n+1)) : (kraw (n+1) (pop i)).coeff (k+1) = 0 := by
      rw [kraw_coeff]
      exact sum_eq_zero fun j hj => False.elim (by have := (mem_filter.mp hj).2; have := pop_le j; omega)
    simp [he,Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega)]

theorem coupling_sq (h : ℕ) (hn : 2*h ≤ n) :
    coupling (n+1) (2*h+1) ^ 2 = halfScale n ^ 2 * centralRatio n h / (4*(2*h+1:ℝ)) := by
  have hp : (0:ℝ) < n.choose (2*h) := by exact_mod_cast Nat.choose_pos hn
  have hq : (0:ℝ) < (n+1).choose (2*h+1) := by exact_mod_cast Nat.choose_pos (by omega : 2*h+1 ≤ n+1)
  have hd := kraw_dual n (2*h) (n/2)
  rw [kraw_center n h] at hd
  have hk := (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hd)
  have he : (n+1:ℝ)*(n.choose (2*h):ℝ) = ((n+1).choose (2*h+1):ℝ)*(2*h+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n (2*h)
  rw [coupling_raw,kraw_half_sum,hk,halfScale,centralMass,centralRatio]
  simp only [mul_pow,div_pow,inv_pow,sq_sqrt hq.le,sq_sqrt (by positivity : (0:ℝ) ≤ n+1),
    ← pow_mul (-1:ℝ),mul_comm h 2,pow_mul (-1:ℝ),neg_sq,one_pow,pow_succ (2:ℝ) n]
  field_simp
  linear_combination -4*(n.choose (n/2):ℝ)^2*((n/2).choose h:ℝ)^2 * he

theorem coupling_limit (h : ℕ) :
    Tendsto (fun n => coupling n (2*h+1)^2) atTop (𝓝 (targetWeight h)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (((half_scale_limit.pow 2).mul (ratio_limit h)).div_const (4*(2*h+1:ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (2*h)] with n hn
  exact (coupling_sq h hn).symm

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
