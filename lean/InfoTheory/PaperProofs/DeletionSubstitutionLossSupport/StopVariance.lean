import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.StoppedRanks
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

theorem stop_step (hq : q ∈ Interior) (j : ℕ) (u : Word n) :
    (1-q) * stop q j (Fin.append u (bit false)) ^ 2 +
      q * stop q j (Fin.append u (bit true)) ^ 2 ≤
    stop q j u ^ 2 + q*(1-q) := by
  by_cases h : j < count u
  · rw [stop_early _ _ h,stop_early _ _ h]
    linarith [mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le)]
  rw [stop_late _ false (le_of_not_gt h),stop_late _ true (le_of_not_gt h)]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  exact le_of_eq (by ring)

theorem stop_variance (hq : q ∈ Interior) (j n : ℕ) :
    ∑ u, (masks hq n).pmf u * stop q j u ^ 2 ≤ (n:ℝ)*q*(1-q) := by
  induction n with
  | zero =>
    have hz (u : Word 0) : count u = 0 := by rw [Bridge.count_sum]; simp
    simp [stop,hz]
  | succ n ih =>
    rw [mask_expectation hq (fun u => stop q j u^2)]
    refine (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      mul_le_mul_of_nonneg_left (stop_step hq j u) ((masks hq n).nonneg u)).trans ?_
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,Nat.cast_succ]
    linarith

end

run_cmd do
  for result in #[``stop_step, ``stop_variance] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
