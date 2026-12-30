import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevLine

/-! Matching ordinary random-coding bound on the low-rate line.
Keep only the union bound in the nearest-neighbour estimate. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology
variable {n k : ℕ} {p R : ℝ}

theorem random_row (hp : 0 < p ∧ p < 1/2) (x y : Word n) (k : ℕ) :
    rowProduct (1-p) p (mismatch y x) *
      (∑ X : Fin k → Word n, listMass n k*nearestHit x y X) ≤
      k*exp (-(n:ℝ)*randomIntercept p)*rowProduct (1-criticalBias p) (criticalBias p) (mismatch y x) := by
  obtain ⟨hd,hs⟩ := critical_bias_slope hp
  have h := (nearest_mass hd x y k).trans (min_le_right _ _)
  apply le_trans (mul_le_mul_of_nonneg_left h (row_pos (by linarith [hp.2]) hp.1 _).le)
  apply le_of_eq
  have ht := high_change hp hd (mismatch y x)
  rw [hs,show 2*gvSlope (criticalBias p)-gvSlope (criticalBias p) = gvSlope (criticalBias p) by ring,
    critical_intercept hp] at ht
  have he : exp (-(n:ℝ)*gvRate (criticalBias p)) *
      exp (-(n:ℝ)*(randomIntercept p-criticalRate p)) = exp (-(n:ℝ)*randomIntercept p) := by
    rw [← exp_add,show gvRate (criticalBias p) = criticalRate p from rfl]
    congr 1
    ring
  rw [exp_add,← he]
  linear_combination (k:ℝ)*exp (-(n:ℝ)*gvRate (criticalBias p))*ht

theorem random_conditional (hp : 0 < p ∧ p < 1/2)
    (x : Word n) (i : Fin (k+1)) :
    ∑ X : Fin k → Word n, listMass n k*nearestRisk p (Fin.insertNth i x X) i ≤
      k*exp (-(n:ℝ)*randomIntercept p) := by
  have he (X : Fin k → Word n) : Fin.insertNth i x X ∘ i.succAbove = X := by
    funext j
    simp
  simp only [nearestRisk,Fin.insertNth_apply_same,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y, k*exp (-(n:ℝ)*randomIntercept p)*wordKernel (criticalBias p) x y := by
      refine Finset.sum_le_sum fun y _ => ?_
      simp_rw [mul_left_comm (listMass n k) (wordKernel p x y),← Finset.mul_sum]
      simpa only [row_mismatch,← Finset.mul_sum] using random_row hp x y k
    _ = _ := by rw [← Finset.mul_sum,word_mass,mul_one]

theorem random_code (hp : 0 < p ∧ p < 1/2) (q : ℝ) :
    noisyMinError p q n (k+1) ≤ k*exp (-(n:ℝ)*randomIntercept p) := by
  let B := k*exp (-(n:ℝ)*randomIntercept p)
  have he (i : Fin (k+1)) : iidMean (fun Y : Fin (k+1) → Word n => nearestRisk p Y i) ≤ B := by
    unfold iidMean
    rw [condition_one i]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (random_conditional hp x i)
        (show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity))).trans_eq ?_
    rw [← Finset.sum_mul,uniform_word_mass,one_mul]
  have h := iid_mono (fun Y : Fin (k+1) → Word n => nearest_decoder hp q Y)
  rw [iid_const,iid_mul,iid_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => he i)) (by positivity)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 1/((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)*B) = B
  field_simp

theorem fair_lower (hp : 0 < p ∧ p < 1/2) (hR : 0 < R) :
    randomIntercept p-R ≤ lowerRate p (1/2) R := by
  have hq : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1/2 := by norm_num
  have hb := (closed_bounded hp hq (eventually_rate_two hR)).2
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [eventually_rate_two hR,eventually_gt_atTop 0] with n hm hn
  have he : noisyMinError p (1/2) n (rateMessages R n) ≤
      exp (n*R) * exp (-(n:ℝ)*randomIntercept p) := by
    cases h : rateMessages R n with
    | zero => omega
    | succ k =>
      refine (random_code hp _).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      have hh : (rateMessages R n:ℝ) < exp (n*R) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
      rw [h,Nat.cast_succ] at hh
      linarith only [hh]
  have h₀ := hp.1
  have hh := log_le_log (lt_of_lt_of_le (by positivity) (closed_path hp hq hm)) he
  rw [log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp] at hh
  change randomIntercept p-R ≤ blockExponent p (1/2) n (rateMessages R n)
  rw [blockExponent,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [hh]

end
open Lean Elab Command in
run_cmd do
  for result in #[``random_row,``random_conditional,``random_code,``fair_lower] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
