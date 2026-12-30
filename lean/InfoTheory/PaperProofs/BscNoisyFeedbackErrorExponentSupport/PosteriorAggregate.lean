import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorTensor
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorWinner

/-! The decoder error event as a test in the simultaneous posterior bound. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real Spectrum Set
variable {p t T : ℝ} {n M : ℕ}

def test (dec : Word n → Fin M) (i : Fin M) (T : ℝ) (y : Word n) :=
  if dec y = i then 0 else T

theorem test_cost (hp : 0 < p ∧ p < 1) (x : Word n) (dec : Word n → Fin M) (i : Fin M)
    (h : (∑ y, if dec y ≠ i then wordKernel p x y else 0) ≤ exp (-T)) :
    cost p x (test dec i T) ≤ 1 := by
  have h₀ (y : Word n) : wordKernel p x y*exp (test dec i T y) ≤
      wordKernel p x y + exp T*(if dec y ≠ i then wordKernel p x y else 0) := by
    by_cases h : dec y = i
    · simp [test,h]
    simp only [test,h,↓reduceIte,ne_eq,not_false_eq_true]
    linarith only [kernel_pos hp x y]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun y _ => h₀ y
  rw [Finset.sum_add_distrib,word_mass,← Finset.mul_sum] at hh
  have h₁ := mul_le_mul_of_nonneg_left h (exp_pos T).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h₁
  unfold cost
  apply (log_le_sub_one_of_pos (Finset.sum_pos
    (fun y _ => mul_pos (kernel_pos hp x y) (exp_pos _)) Finset.univ_nonempty)).trans
  linarith only [hh,h₁]

def scoreSum (C : Fin M → Word n) (F : Fin M → Word n → Fin n → ℝ)
    (i j : Fin M) (y : Word n) := ∑ k, score (C i k) (C j k) (F i y k)

theorem total_score (hp : 0 < p ∧ p < 1) (C : Fin M → Word n) (dec : Word n → Fin M)
    (F : Fin M → Word n → Fin n → ℝ) (hf : ∀ i y k, F i y k ∈ Icc (0:ℝ) 1) :
    (∑ i, ∑ j, ∑ y, joint p C y i j * scoreSum C F i j y) ≤
      n*((∑ y, errorAt p C y (dec y))+(∑ y, winner p C y (dec y))) := by
  have h (y : Word n) :
      (∑ i, ∑ j, joint p C y i j * scoreSum C F i j y) ≤
        n*(errorAt p C y (dec y)+winner p C y (dec y)) := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      charge_bit hp C y (dec y) k (fun i => F i y k) (fun i => hf i y k)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    refine le_trans (le_of_eq ?_) hh
    simp only [scoreSum,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=Fin M))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun y _ => h y
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm] at hh
  refine le_trans (le_of_eq ?_) hh
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem pair_bound (hp : 0 < p ∧ p < 1/2) (C : Fin M → Word n) (dec : Word n → Fin M)
    (F : Fin M → Word n → Fin n → ℝ) (i j : Fin M)
    (hc : cost p (C i) (test dec i T) ≤ 1)
    (hf : pay p (C i) (C j) (test dec i T) (F i) ≤
      cost p (C i) (test dec i T) + n*bernCost (criticalBias p) p) :
    (if i=j then 0 else affinity p (C i) (C j))*(T-1-n*bernCost (criticalBias p) p) ≤
      T*(∑ y, if dec y=i then joint p C y i j else 0) +
      slope (criticalBias p)*(∑ y, joint p C y i j * scoreSum C F i j y) := by
  by_cases hij : i=j
  · simp [hij,joint]
  let A := affinity p (C i) (C j)
  let m := midpointKernel p (C i) (C j)
  let c := slope (criticalBias p)
  have he (y) : joint p C y i j = A * m y := by
    rw [joint,ite_eq_right hij,word_overlap ⟨hp.1,by linarith [hp.2]⟩]
    rfl
  have hh (y) :
      m y*(test dec i T y-c*scoreSum C F i j y) =
        m y*T - T*(if dec y=i then m y else 0) - c*(m y*scoreSum C F i j y) := by
    by_cases h : dec y=i <;> simp [test,h] <;> ring
  change (∑ y, m y*(test dec i T y-c*scoreSum C F i j y)) ≤ _ at hf
  have hm : ∑ y, m y = 1 := midpoint_mass _ _ _
  simp only [hh,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hm] at hf
  have hu (y) : (if dec y=i then joint p C y i j else 0) =
      A*(if dec y=i then m y else 0) := by rw [he,mul_ite,mul_zero]
  rw [ite_eq_right hij]
  simp_rw [hu,he,mul_assoc,← Finset.mul_sum]
  change A*_ ≤ T*(A*_) + c*(A*_)
  have ha : 0 ≤ A := (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hf ha,mul_le_mul_of_nonneg_left hc ha]

theorem aggregate (hp : 0 < p ∧ p < 1/2) (C : Fin M → Word n) (dec : Word n → Fin M)
    (h : ∀ i, (∑ y, if dec y ≠ i then wordKernel p (C i) y else 0) ≤ exp (-T)) :
    energy p C*(T-1-n*bernCost (criticalBias p) p) ≤
      T*(∑ y, winner p C y (dec y)) +
      slope (criticalBias p)*(n*((∑ y, errorAt p C y (dec y))+(∑ y, winner p C y (dec y)))) := by
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  choose F hf hF using fun i => tensor hp (C i) (test dec i T)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      pair_bound hp C dec F i j (test_cost hp' (C i) dec i (h i)) (hF i (C j))
  have he : (∑ i, ∑ j, ∑ y, if dec y=i then joint p C y i j else 0) =
      ∑ y, winner p C y (dec y) := by
    unfold winner
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,he] at hh
  have hs : 0 ≤ slope (criticalBias p) := by
    obtain ⟨ha,hb⟩ := (critical_bias_slope hp).1
    have hv := ratio_lower ⟨ha,hb⟩
    have hc : 0 < 1-2*criticalBias p := by linarith
    have hd : 0 < 1-criticalBias p := by linarith
    have hu : 0 < gvSlope (criticalBias p) := by linarith
    unfold slope
    positivity
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (total_score hp' C dec F hf) hs))

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``test_cost,``total_score,``pair_bound,``aggregate] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
