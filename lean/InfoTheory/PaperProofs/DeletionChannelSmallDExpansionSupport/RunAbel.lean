import Mathlib.Analysis.Normed.Group.Tannery
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunResidual

/-! Pass to the endpoint of a transform with summable nonnegative coefficients. Summability of the initial-run cylinders holds by disjointness.  -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

theorem at_one_limit {ι : Type*} {l : Filter ι} {f : ℕ → ℝ} {s : ι → ℝ} {μ : ℝ}
    (hf : UnitSeq f) (hm : HasSum f μ) (ht : Tendsto s l (𝓝 1))
    (hs : ∀ᶠ i in l, 0 ≤ s i ∧ s i ≤ 1) :
    Tendsto (fun i => transform (s i) f) l (𝓝 μ) := by
  rw [← hm.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (f := fun i n => s i ^ n * f n)
    hm.summable (fun k => ?_) ?_
  · simpa using (ht.pow k).mul_const (f k)
  filter_upwards [hs] with i hi
  intro k
  rw [norm_of_nonneg (mul_nonneg (pow_nonneg hi.1 k) (hf k).1)]
  exact mul_le_of_le_one_left (hf k).1 (pow_le_one₀ hi.1 hi.2)

theorem changed_summable (Y : StationaryLaw) (a : Bool) :
    Summable (changed Y a []) := by
  let f := fun k => Y.prob (runPrefix a k)
  have he (k) : changed Y a [] k = f k - f (k+1) := by
    have ht := (Y.consistent.2 (runPrefix a k)).2
    unfold f changed
    rw [← extend]
    cases a <;> simp only [Bool.not_false,Bool.not_true] <;> linarith
  apply summable_of_sum_range_le (fun n => (changed_unit Y a [] n).1) (c := f 0)
  intro n
  simp_rw [he]
  have hh := sum_range_sub f n
  rw [sum_sub_distrib]
  rw [sum_sub_distrib] at hh
  linarith [show 0 ≤ f n from Y.nonneg _]

theorem affine_limit {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) :
    Tendsto (fun s => d+(1-d)*s) (𝓝[<] (1:ℝ)) (𝓝 1) ∧
    ∀ᶠ s in 𝓝[<] (1:ℝ), 0 ≤ d+(1-d)*s ∧ d+(1-d)*s ≤ 1 := by
  constructor
  · have ht : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hg := (ht.const_mul (1-d)).const_add d
    rw [mul_one,show d+(1-d)=1 by ring] at hg
    exact hg
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with s hs hs'
    change s < 1 at hs
    change 0 < s at hs'
    constructor <;> nlinarith

open Lean in
run_cmd do
  for nm in #[``at_one_limit,``changed_summable,``affine_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
