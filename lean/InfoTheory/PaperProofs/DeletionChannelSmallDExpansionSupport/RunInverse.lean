import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunResidual

/-! Recover a probability law from the decreasing residual-run masses by differencing. The reciprocal of twice the initial mass is the recovered mean. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

theorem changed_decreasing (Y : StationaryLaw) (a : Bool) (k : ℕ) :
    changed Y a [] (k+1) ≤ changed Y a [] k := by
  have hh := (Y.consistent.2 (runPrefix a k ++ [!a])).1
  have ha := Y.nonneg ((!a)::(runPrefix a k ++ [!a]))
  unfold changed
  rw [runPrefix_step,List.cons_append]
  cases a <;> simp only [Bool.not_true,Bool.not_false] at * <;> linarith

theorem inverse_tail {r : ℕ → ℝ} (hr : UnitSeq r) (hm : ∀ k, r (k+1) ≤ r k)
    (hs : HasSum r (1/2:ℝ)) :
    0 < r 0 ∧ ∃ q : RunLaw, (∀ n, q.tail n * r 0 = r n) ∧
      HasSum q.moment (1/(2*r 0)) := by
  have h₀ : 0 < r 0 := by
    by_contra! hh
    have he (n) : r n = 0 := le_antisymm
      (((antitone_nat_of_succ_le hm) (Nat.zero_le n)).trans hh) (hr n).1
    have hz := hs.tsum_eq
    simp [he] at hz
  let f := fun n => (r n - r (n+1)) / r 0
  have hf (n) : 0 ≤ f n := div_nonneg (sub_nonneg.mpr (hm n)) h₀.le
  have ht (n) : (∑ k ∈ range n, f k) = (r 0 - r n)/r 0 := by
    unfold f
    rw [← sum_div,sum_sub_distrib]
    have hh := sum_range_sub r n
    rw [sum_sub_distrib] at hh
    congr 1
    linarith
  have he : HasSum f 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf]
    have hx := (hs.summable.tendsto_atTop_zero.const_sub (r 0)).div_const (r 0)
    simpa only [ht,sub_zero,div_self h₀.ne'] using hx
  let q : RunLaw := ⟨f,hf,he⟩
  have hq (n) : q.tail n = r n/r 0 := by
    change 1 - (∑ k ∈ range n, f k) = _
    rw [ht]
    field_simp
    ring
  refine ⟨h₀,q,fun n => by rw [hq,div_mul_cancel₀ _ h₀.ne'],q.mean_of_tail ?_⟩
  rw [show q.tail = (fun k => r k/r 0) from funext hq,← div_div]
  exact hs.div_const _

open Lean in
run_cmd do
  for nm in #[``changed_decreasing,``inverse_tail] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
