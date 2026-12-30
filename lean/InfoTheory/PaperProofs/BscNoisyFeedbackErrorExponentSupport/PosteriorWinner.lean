import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorTail
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PosteriorSquare
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereErrors

/-! Total weighted pair mass assigned to a correct first-word decision. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real Spectrum
variable {p t : ℝ} {n M : ℕ}

def energy (p : ℝ) (C : Fin M → Word n) :=
  ∑ i, ∑ j, if i=j then 0 else affinity p (C i) (C j)

def joint (p : ℝ) (C : Fin M → Word n) (y : Word n) (i j : Fin M) :=
  if i=j then 0 else sqrt (wordKernel p (C i) y * wordKernel p (C j) y)

def winner (p : ℝ) (C : Fin M → Word n) (y : Word n) (u : Fin M) :=
  ∑ i, ∑ j, if u=i then joint p C y i j else 0

theorem winner_bound (hp : 0 < p ∧ p < 1) (ht : 0 < t) (a : ℝ) (C : Fin M → Word n)
    (dec : Word n → Fin M) :
    ∑ y, winner p C y (dec y) ≤ exp (n*a)*(∑ y, errorAt p C y (dec y)) +
      energy p C * exp (n*tailCost p t a) := by
  let D := fun (y : Word n) (i j : Fin M) => if i=j then 0 else excess p t a (C i) (C j) y
  have he (y : Word n) : winner p C y (dec y) ≤
      exp (n*a)*errorAt p C y (dec y) + ∑ i, ∑ j, D y i j := by
    let u := dec y
    have h (i j : Fin M) : (if u=i then joint p C y i j else 0) ≤
        (if u=i then (if u≠j then exp (n*a)*wordKernel p (C j) y else 0) else 0) +
          D y i j := by
      by_cases hj : i=j
      · subst j
        by_cases hu : u=i <;> simp [joint,D,hu]
      by_cases hu : u=i
      · subst i
        simpa [joint,D,hj] using pointwise_tail hp ht a (C u) (C j) y
      simpa [hu,D,hj] using excess_nonneg hp t a (C i) (C j) y
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i j
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at hh
    rw [winner,Finset.sum_comm,Finset.sum_comm (f:=D y)]
    simpa only [errorAt,Finset.mul_sum,mul_ite,mul_zero,u,Finset.sum_ite_eq,
      Finset.mem_univ,↓reduceIte] using hh
  apply (Finset.sum_le_sum (s:=Finset.univ) fun y _ => he y).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add le_rfl
  rw [Finset.sum_comm,energy,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i=j
  · simp [h,D]
  simpa only [D,ite_eq_right h] using total_excess hp t a (C i) (C j)

theorem charge_bit (hp : 0 < p ∧ p < 1) (C : Fin M → Word n) (y : Word n) (u : Fin M)
    (k : Fin n) (f : Fin M → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (∑ i, ∑ j, joint p C y i j * score (C i k) (C j k) (f i)) ≤
      errorAt p C y u + winner p C y u := by
  let w := fun i => sqrt (wordKernel p (C i) y)
  have hw : ∀ i, 0 ≤ w i := fun i => sqrt_nonneg _
  have he (i j) : w i*w j = sqrt (wordKernel p (C i) y*wordKernel p (C j) y) :=
    (sqrt_mul (kernel_pos hp _ _).le _).symm
  have hs (i) : w i ^ 2 = wordKernel p (C i) y := sq_sqrt (kernel_pos hp _ _).le
  have h := charge_winner (fun i => C i k) w f hw hf u
  simp only [he,hs] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · simp only [joint,ite_mul,zero_mul]
  · unfold winner errorAt
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases h : i=j <;> by_cases g : u=i <;> simp [joint,g,h]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``winner_bound,``charge_bit] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
