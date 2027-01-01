import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryKSet
import Mathlib.Analysis.Complex.ExponentialBounds

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.KChoice
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

def count (N : ℕ) := 2 * ⌈Real.log (N:ℝ) / (2*N) * (ksetM N:ℝ)⌉₊ + 1

lemma large {N : ℕ} (h : 7 ≤ N) : N^2 ≤ ksetM N := by
  unfold ksetM
  induction N,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have : (n+1)^2 ≤ n^2*2 := by nlinarith
    omega

theorem bounds {N : ℕ} (h : 16 ≤ N) :
    count N % 2 = 1 ∧ 3 ≤ count N ∧ count N + 2 ≤ ksetM N ∧
    N ≤ count N ∧ 2 * count N ≤ ksetM N ∧
    Real.log (N:ℝ) / (N:ℝ) * (ksetM N:ℝ) ≤ (count N:ℝ) ∧
    (count N:ℝ) ≤ 2 * Real.log (N:ℝ) / (N:ℝ) * ((2^N:ℕ):ℝ) := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast h
  have hp : (0:ℝ) < N := by linarith
  have hlog : 1 ≤ Real.log (N:ℝ) := by
    have ht := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (N:ℝ) by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at ht
  have hu : Real.log (N:ℝ) ≤ (N:ℝ)/4 := by
    have he := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)/2^3 by positivity)
    rw [Real.log_div hp.ne' (by norm_num),Real.log_pow] at he
    norm_num at he
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let a := Real.log (N:ℝ)/(2*N) * (ksetM N:ℝ)
  have he : 2*a = Real.log (N:ℝ) / (N:ℝ) * (ksetM N:ℝ) := by unfold a;ring
  have hm : (N:ℝ)^2 ≤ ksetM N := by exact_mod_cast large (show 7 ≤ N by omega)
  have hw : (N:ℝ) ≤ 2*a := by
    rw [he,div_mul_eq_mul_div,le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) (ksetM N))]
  have hq : 2*a ≤ (ksetM N:ℝ)/4 := by
    rw [he,div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (ksetM N))]
  have hl : 2*a ≤ (count N:ℝ) ∧ (count N:ℝ) ≤ 2*a + 3 := by
    unfold count;push_cast
    change 2*a ≤ 2 * (⌈a⌉₊:ℝ) + 1 ∧ 2 * (⌈a⌉₊:ℝ) + 1 ≤ _
    constructor <;> linarith [Nat.le_ceil a,Nat.ceil_lt_add_one (show 0 ≤ a by linarith)]
  have hk : N ≤ count N := by exact_mod_cast hw.trans hl.1
  have hk' : 2 * count N ≤ ksetM N := by
    have : 2*(count N:ℝ) ≤ (ksetM N:ℝ) := by linarith
    exact_mod_cast this
  refine ⟨by unfold count;omega,by omega,by omega,hk,hk',he ▸ hl.1,?_⟩
  have hv : (ksetM N:ℝ) ≤ ((2^N:ℕ):ℝ) := by exact_mod_cast Nat.sub_le (2^N) 1
  have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ Real.log (N:ℝ)/(N:ℝ) from
    div_nonneg (by linarith) hp.le)
  rw [← he] at ht
  rw [mul_div_assoc,mul_assoc]
  linarith

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.KChoice
