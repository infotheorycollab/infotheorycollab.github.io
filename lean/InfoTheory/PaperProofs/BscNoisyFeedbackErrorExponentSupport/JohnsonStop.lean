import Mathlib.Tactic

/-! Algebraic form of stopping twice. The evolution is discrete and finite.
This is motivated by §6 of https://itsdavis.com/solved-conjectures/results/bsc-reliability/proof/
but only requires a nearest-neighbour recurrence, not a cube character formula. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
variable {k : ℕ} {x : ℝ} {P : ℕ → ℕ → ℝ} {K : ℕ → ℝ}

def killed (P : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℕ → ℝ
  | 0,j => if j=0 then 1 else 0
  | t+1,j => ∑ i ∈ range k, killed P k t i*P i j

def exitMass (P : ℕ → ℕ → ℝ) (k t : ℕ) := killed P k (t+1) k

def stay (P : ℕ → ℕ → ℝ) (k t : ℕ) (K : ℕ → ℝ) :=
  ∑ i ∈ range k, killed P k t i*K i

def minorant (P : ℕ → ℕ → ℝ) (k t : ℕ) (K : ℕ → ℝ) :=
  stay P k t K + K k * ∑ s ∈ range t, exitMass P k s * stay P k (t-1-s) K

theorem killed_nonneg (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j) (t : ℕ) {j : ℕ} (hj : j ≤ k) :
    0 ≤ killed P k t j := by
  induction t generalizing j with
  | zero => simp [killed]; split <;> norm_num
  | succ t ih =>
    rw [killed]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (ih (mem_range.mp hi).le)
      (hp i (mem_range.mp hi) j hj)

theorem stay_succ (h : ∀ i < k, x*K i = ∑ j ∈ range (k+1), P i j*K j) (t : ℕ) :
    x*stay P k t K = stay P k (t+1) K + exitMass P k t*K k := by
  have he (i) (hi : i ∈ range k) : x*(killed P k t i*K i) =
      ∑ j ∈ range (k+1), killed P k t i*P i j*K j := by
    rw [mul_left_comm,h i (mem_range.mp hi),Finset.mul_sum]
    simp only [mul_assoc]
  rw [stay,Finset.mul_sum,sum_congr rfl he,Finset.sum_comm,Finset.sum_range_succ]
  simp only [stay,exitMass,killed,Finset.sum_mul]

theorem stop_once (hk : 0 < k) (hz : K 0 = 1)
    (h : ∀ i < k, x*K i = ∑ j ∈ range (k+1), P i j*K j) (t : ℕ) :
    x^t = stay P k t K + K k * ∑ s ∈ range t, exitMass P k s*x^(t-1-s) := by
  induction t with
  | zero => simp [stay,killed,ite_mul,hk,hz]
  | succ t ih =>
    have he (s) (hs : s ∈ range t) :
        exitMass P k s * x^(t+1-1-s) = x * (exitMass P k s*x^(t-1-s)) := by
      have := mem_range.mp hs
      rw [show t+1-1-s=(t-1-s)+1 by omega,pow_succ]
      ring
    rw [pow_succ',ih,mul_add,stay_succ h t,Finset.sum_range_succ,
      Finset.sum_congr rfl he,← Finset.mul_sum,show t+1-1-t=0 by omega,pow_zero]
    ring

theorem stop_twice (hk : 0 < k) (hz : K 0 = 1) (hx : 0 ≤ x)
    (hp : ∀ i < k, ∀ j ≤ k, 0 ≤ P i j)
    (h : ∀ i < k, x*K i = ∑ j ∈ range (k+1), P i j*K j) (t : ℕ) :
    minorant P k t K ≤ x^t := by
  let U := fun u => ∑ r ∈ range u, exitMass P k r*x^(u-1-r)
  have hu (u : ℕ) : 0 ≤ U u := Finset.sum_nonneg fun r _ =>
    mul_nonneg (killed_nonneg hp (r+1) le_rfl) (pow_nonneg hx _)
  have he (s) (_ : s ∈ range t) :
      exitMass P k s*x^(t-1-s) =
      exitMass P k s*stay P k (t-1-s) K + K k*(exitMass P k s*U (t-1-s)) := by
    rw [stop_once hk hz h (t-1-s)]
    unfold U
    ring
  rw [stop_once hk hz h t,Finset.sum_congr rfl he,Finset.sum_add_distrib,
    ← Finset.mul_sum,mul_add,← add_assoc,minorant,← mul_assoc,← sq]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun s _ => mul_nonneg (killed_nonneg hp (s+1) le_rfl) (hu _)))

end
open Lean Elab Command in
run_cmd do
  for result in #[``killed_nonneg,``stay_succ,``stop_once,``stop_twice] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
