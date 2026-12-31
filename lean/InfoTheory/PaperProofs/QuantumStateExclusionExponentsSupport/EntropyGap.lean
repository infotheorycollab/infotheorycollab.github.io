module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.ProductFloor

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}


theorem entropy_lower {a b t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    exp (binaryEntropy t + t*log a + (1-t)*log b) ≤ a+b := by
  let c := binaryEntropy t + t*log a + (1-t)*log b
  have h₁ := ht.1
  have h₂ := sub_pos.mpr ht.2
  have hh (r x : ℝ) (hr : 0 < r) (hx : 0 < x) :
      exp c * (r*(log x - log r - c + 1)) ≤ x := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (mul_pos (exp_pos _) hr).le).trans_eq
    rw [mul_right_comm,← exp_add,show c+(log x-log r-c) = log x-log r by ring,
      exp_sub,exp_log hx,exp_log hr,div_mul_cancel₀ _ hr.ne']
  change exp c ≤ _
  refine le_trans (le_of_eq ?_) (add_le_add (hh _ _ h₁ ha) (hh _ _ h₂ hb))
  unfold c binaryEntropy
  ring

theorem starQ_tangent (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (t : ℝ) :
    starQ p / 2 * exp (binaryEntropy (thetaQ p)) ≤
    starQ p ^ (1-t) * ((p^t + (1-p)^t)/2) := by
  have hp' := hp.1
  have hq : 0 < 1-p := by linarith [hp.2]
  have hk := hp'.trans (starQ_bounds hp).1
  have hl := log_pos ((one_lt_div hp').mpr (show p < 1-p by linarith [hp.2]))
  have he : thetaQ p * log p + (1-thetaQ p)*log (1-p) = log (starQ p) := by
    have hh : thetaQ p * log ((1-p)/p) = log ((1-p)/starQ p) := div_mul_cancel₀ _ hl.ne'
    rw [log_div hq.ne' hp'.ne',log_div hq.ne' hk.ne'] at hh
    linarith
  have ht := entropy_lower (thetaQ_bounds hp) (rpow_pos_of_pos hp' t) (rpow_pos_of_pos hq t)
  rw [log_rpow hp',log_rpow hq,show binaryEntropy (thetaQ p) +
    thetaQ p*(t*log p) + (1-thetaQ p)*(t*log (1-p)) =
    binaryEntropy (thetaQ p) + t * log (starQ p) by rw [← he]; ring] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ht (show 0 ≤ (2:ℝ) by norm_num)) (rpow_pos_of_pos hk (1-t)).le)
  rw [rpow_def_of_pos hk,exp_add]
  have hh : exp (log (starQ p)*(1-t))*exp (t*log (starQ p)) = starQ p := by
    rw [← exp_add,show log (starQ p)*(1-t)+t*log (starQ p) = log (starQ p) by ring,exp_log hk]
  exact le_of_eq (by linear_combination -exp (binaryEntropy (thetaQ p))/2*hh)

theorem overlap_split {l u v a b c q : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (_huv : u ≤ v)
    (hs : l+u+v = 1) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : q^2*a^2 ≤ b*c) :
    q^(1-(v-u)) * (a * ratio a c ^ (v-u)) ≤ exp (l*log a + u*log b + v*log c) := by
  have hh := log_le_log (by have := hq.1; positivity) he
  rw [log_mul (pow_pos hq.1 _).ne' (pow_pos ha _).ne',log_mul hb.ne' hc.ne',
    log_pow,log_pow] at hh
  push_cast at hh
  rw [ratio,ite_eq_left ha,rpow_def_of_pos hq.1,rpow_def_of_pos (div_pos hc ha),
    log_div hc.ne' ha.ne']
  conv_lhs => rhs; lhs; rw [← exp_log ha]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh hu,congrArg (fun x => x*log a) hs,
    congrArg (fun x => x*log q) hs,mul_nonpos_of_nonneg_of_nonpos hl
      (log_nonpos hq.1.le hq.2)]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
