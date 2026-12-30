import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AverageLimit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Slide

/-! A single limiting stationary input whose every finite block has
information at least its length times the operational infimum. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

variable {d : ℝ}

theorem capacity_witness (hd : 0 ≤ d) (hu : d < 1) :
    ∃ X : StationaryLaw, ∀ m : ℕ, m * (binaryDeletionCapacity d * log 2) ≤ info X.prob d m := by
  choose p hp hmax htop using fun i : ℕ => max_block hd hu (i+1)
  let q (i : ℕ) := empirical (p i) (i+1)
  have hq (i : ℕ) : Process (q i) := empirical_process (hp i) (Nat.succ_pos _)
  obtain ⟨r,hr,φ,hφ,hlim⟩ := compact_process.tendsto_subseq (x := q) (fun i => hq i)
  change Process r at hr
  have ht : Tendsto (fun i => φ i + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  have hc : Consistent r := ⟨hr.start,fun w =>
    ⟨empirical_stationary (p := p ∘ φ) (fun i => hp (φ i)) ht hlim w, hr.right w⟩⟩
  refine ⟨⟨r,hc,hr.nn⟩,fun m => ?_⟩
  change _ ≤ info r d m
  rw [← continuousInfo_eq hd hu (hr.good m)]
  have htop' : Tendsto (fun i => (↑(φ i + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hs := (tendsto_const_nhds (x := m * (binaryDeletionCapacity d * log 2))).sub
    (htop'.inv_tendsto_atTop.const_mul (2 * m * boundary m))
  rw [mul_zero,sub_zero] at hs
  apply le_of_tendsto_of_tendsto hs (((continuous_info d m).tendsto r).comp hlim)
  filter_upwards [ht.eventually (eventually_ge_atTop m)] with i hi
  simp only [Function.comp_apply]
  rw [continuousInfo_eq hd hu ((hq (φ i)).good m)]
  exact sliding_max hd hu (hp (φ i)) hi (Nat.succ_pos _) (hmax (φ i))

open Lean in
run_cmd do
  for ax in ← collectAxioms ``capacity_witness do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
