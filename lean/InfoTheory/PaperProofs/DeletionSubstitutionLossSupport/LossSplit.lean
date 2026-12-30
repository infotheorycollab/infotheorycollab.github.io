import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Aligned

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem variable_average (P : ProbDist (Word n)) (g : ∀ k, Word k → ℝ) :
    (∑ x, P.pmf x * ∑ u, (masks hq n).pmf u *
      ∑ y, (row hr (extract u x)).pmf y * g (count u) y) =
    ∑ k ∈ Finset.range (n+1), sliceMass hq n k *
      ∑ y, (marginal hr hq P k).pmf y * g k y := by
  symm
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ x, P.pmf x *
        ∑ u, (if count u = k then (masks hq n).pmf u else 0) *
          ∑ y, (row hr (extract u x)).pmf y * g (count u) y :=
      Finset.sum_congr rfl fun k hk => (fixed_average hr hq P g
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [← Finset.sum_mul]
      simp [Finset.mem_range,Nat.lt_succ_iff,count_le]

theorem uniform_pos (y : Word k) : 0 < ProbDist.uniform.pmf y := by
  simp only [ProbDist.uniform]
  positivity

theorem row_uniform (x : Word k) : cost (row hr x) ProbDist.uniform = k*revealed ρ := by
  have hu (y : Word k) : log (ProbDist.uniform.pmf y) = -(k*log 2) := by
    simp [ProbDist.uniform,Word,Fintype.card_fun,log_pow]
  simp only [cost,fun y => log_div (row_pos hr x y).ne' (uniform_pos y).ne',hu,mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul,ProbDist.sum_one,row_log]
  ring

theorem radial (x : Word k) (s : ProbDist (Word k)) (hs : ∀ y, 0 < s.pmf y) :
    cost (row hr x) s = k*revealed ρ -
      ∑ y, (row hr x).pmf y * log (s.pmf y / ProbDist.uniform.pmf y) := by
  rw [← row_uniform hr x,cost,cost,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [log_div (row_pos hr x y).ne' (hs y).ne',log_div (row_pos hr x y).ne' (uniform_pos y).ne',
    log_div (hs y).ne' (uniform_pos y).ne']
  ring

noncomputable def outputCost (P : ProbDist (Word n)) :=
  ∑ k ∈ Finset.range (n+1), sliceMass hq n k * cost (marginal hr hq P k) ProbDist.uniform

noncomputable def blockLoss (P : ProbDist (Word n)) :=
  n*q*revealed ρ - (channel hr hq n).mutualInfo P * log 2

theorem outputCost_nonneg (P : ProbDist (Word n)) : 0 ≤ outputCost hr hq P := by
  unfold outputCost
  apply Finset.sum_nonneg
  intro k hk
  apply mul_nonneg (slice_positive hq (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).le
  exact le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_cost _ _ (marginal_pos hr hq P k) uniform_pos)

/-- The manuscript's exact loss decomposition for arbitrary finite input priors. -/
theorem loss_split (P : ProbDist (Word n)) :
    blockLoss hr hq P = outputCost hr hq P + ∑ x, P.pmf x * alignment hr hq x := by
  let g (k : ℕ) (y : Word k) :=
    log ((marginal hr hq P k).pmf y / ProbDist.uniform.pmf y)
  have he := variable_average hr hq P g
  have hm : ∑ u, (masks hq n).pmf u * ((count u:ℝ)*revealed ρ) = n*q*revealed ρ := by
    simp_rw [← mul_assoc,← Finset.sum_mul,count_mean]
  rw [blockLoss,aligned_info]
  simp only [fun k x => radial hr x (marginal hr hq P k) (marginal_pos hr hq P k),
    mul_sub,Finset.sum_sub_distrib,hm]
  rw [← Finset.sum_mul,P.sum_one]
  unfold outputCost
  unfold cost
  unfold g at he
  rw [he]
  ring

theorem blockLoss_nonneg (P : ProbDist (Word n)) : 0 ≤ blockLoss hr hq P := by
  rw [loss_split]
  exact add_nonneg (outputCost_nonneg hr hq P)
    (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (alignment_nonneg hr hq x))

run_cmd do
  for result in #[``variable_average, ``uniform_pos, ``row_uniform, ``radial, ``outputCost_nonneg, ``loss_split, ``blockLoss_nonneg] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
