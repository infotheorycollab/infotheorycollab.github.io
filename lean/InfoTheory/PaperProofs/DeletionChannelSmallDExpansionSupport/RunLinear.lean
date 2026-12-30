import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMean

/-! A one-sided linear bound at the endpoint forces the first moment to be finite. Finite geometric sums suffice, with no exchange of derivatives and infinite sums. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

theorem geom_drop (s : ℝ) (k : ℕ) :
    (∑ j ∈ range k, s^j)*(1-s) = 1-s^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_mul,ih,pow_succ]
    ring

theorem moment_of_linear {f : ℕ → ℝ} {C μ : ℝ} (hf : UnitSeq f) (hm : HasSum f μ)
    (h : ∀ s : ℝ, 0 ≤ s → s < 1 → μ - transform s f ≤ C*(1-s)) :
    Summable (fun k : ℕ => k*f k) := by
  apply summable_of_sum_range_le (fun k => mul_nonneg (Nat.cast_nonneg _) (hf k).1) (c := C)
  intro n
  let A := fun s : ℝ => ∑ k ∈ range n, (∑ j ∈ range k, s^j)*f k
  have ha (s : ℝ) (hs : 0 ≤ s) (hu : s < 1) : A s ≤ C := by
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hu)).mp
    have he := hm.sub (hf.series hs hu)
    have ht := he.summable.sum_le_tsum (range n) (fun k _ =>
      sub_nonneg.mpr (mul_le_of_le_one_left (hf k).1 (pow_le_one₀ hs hu.le)))
    rw [he.tsum_eq] at ht
    refine le_trans ?_ (ht.trans (h s hs hu))
    unfold A
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [mul_right_comm,geom_drop]
    exact le_of_eq (by ring)
  have hc : Continuous A := by unfold A; fun_prop
  have he : A 1 = ∑ k ∈ range n, (k:ℝ)*f k := by simp [A]
  rw [← he]
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Iio 1))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with s hs hs'
  exact ha s (le_of_lt hs') hs

open Lean in
run_cmd do
  for nm in #[``geom_drop,``moment_of_linear] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
