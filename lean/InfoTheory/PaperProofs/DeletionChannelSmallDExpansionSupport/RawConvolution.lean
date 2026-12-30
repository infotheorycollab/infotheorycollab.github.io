import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunUnique

/-! Coefficient recovery for the thinned run PGF. A single recurrence expresses the contribution from merged shortened runs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p q : RunLaw} {μ ν d s : ℝ}

def convolution (p q : RunLaw) (d : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), raw p d k * q.mass (n-k)

theorem raw_unit (p : RunLaw) (hd : 0 ≤ d) (hu : d < 1) : UnitSeq (raw p d) := by
  have hh := raw_total p hd hu
  have hn (k : ℕ) : 0 ≤ raw p d k := tsum_nonneg (fun n => raw_nonneg p hd hu n k)
  exact fun k => ⟨hn _,(hh.summable.le_tsum k (fun i _ => hn i)).trans_eq hh.tsum_eq⟩

theorem raw_zero (p : RunLaw) (hd : 0 ≤ d) (hu : d < 1) : raw p d 0 = p.pgf d := by
  have hh := (raw_unit p hd hu).restart (s := 0) le_rfl zero_lt_one
  have ht := raw_transform p hd hu (s := 0) le_rfl zero_le_one
  simp only [zero_mul,add_zero,mul_zero] at ht hh
  exact hh.symm.trans ht

theorem convolution_unit (p q : RunLaw) (hd : 0 ≤ d) (hu : d < 1) :
    UnitSeq (convolution p q d) := by
  intro n
  have hn := raw_unit p hd hu
  have hh := raw_total p hd hu
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (hn k).1 (q.nonneg _)),?_⟩
  refine (sum_le_sum (fun k _ => mul_le_of_le_one_right (hn k).1 (q.mass_unit (n-k)).2)).trans ?_
  exact (hh.summable.sum_le_tsum _ (fun k _ => (hn k).1)).trans_eq hh.tsum_eq

theorem convolution_transform (p q : RunLaw) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) :
    transform s (convolution p q d) = transform s (raw p d) * transform s q.mass := by
  have hp := (raw_unit p hd hu).series hs hv
  have hq := q.mass_unit.series hs hv
  rw [← hp.tsum_eq,← hq.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    hp.summable.norm hq.summable.norm]
  apply tsum_congr
  intro n
  rw [convolution,mul_sum]
  apply sum_congr rfl
  intro k hk
  have ht : s^k*s^(n-k) = s^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [← ht]
  ring

open Lean in
run_cmd do
  for nm in #[``raw_unit,``raw_zero,``convolution_unit,``convolution_transform] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
