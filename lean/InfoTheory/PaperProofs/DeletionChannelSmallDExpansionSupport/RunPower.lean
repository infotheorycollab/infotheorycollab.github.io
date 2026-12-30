import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunCylinders

/-! A generating transform for bounded cylinder probabilities, including its inverse on a real interval. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def transform (s : ℝ) (f : ℕ → ℝ) := ∑' k, s^k * f k

def UnitSeq (f : ℕ → ℝ) : Prop := ∀ k, 0 ≤ f k ∧ f k ≤ 1

variable {s : ℝ} {f g : ℕ → ℝ}

theorem UnitSeq.shift (h : UnitSeq f) : UnitSeq (fun k => f (k+1)) := fun k => h (k+1)

theorem UnitSeq.series (h : UnitSeq f) (hs : 0 ≤ s) (hu : s < 1) :
    HasSum (fun k => s^k * f k) (transform s f) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hs k) (h k).1)
    (fun k => mul_le_of_le_one_right (pow_nonneg hs k) (h k).2)
    (summable_geometric_of_lt_one hs hu)

theorem UnitSeq.interval (h : UnitSeq f) (hs : 0 ≤ s) (hu : s < 1) :
    0 ≤ transform s f ∧ transform s f ≤ (1-s)⁻¹ :=
  ⟨tsum_nonneg fun k => mul_nonneg (pow_nonneg hs k) (h k).1,
    hasSum_le (fun k => mul_le_of_le_one_right (pow_nonneg hs k) (h k).2)
      (h.series hs hu) (hasSum_geometric_of_lt_one hs hu)⟩

theorem UnitSeq.restart (h : UnitSeq f) (hs : 0 ≤ s) (hu : s < 1) :
    transform s f = f 0 + s * transform s (fun k => f (k+1)) := by
  unfold transform
  rw [(h.series hs hu).summable.tsum_eq_zero_add,pow_zero,one_mul,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [pow_succ']
  ring

theorem UnitSeq.linear {v : ℕ → ℝ} {a b : ℝ}
    (hf : UnitSeq f) (hg : UnitSeq g) (he : ∀ k, v k = a * f k + b * g k)
    (hs : 0 ≤ s) (hu : s < 1) :
    transform s v = a * transform s f + b * transform s g := by
  have hh := ((hf.series hs hu).mul_left a).add ((hg.series hs hu).mul_left b)
  refine Eq.trans ?_ hh.tsum_eq
  apply tsum_congr
  intro k
  simp only [he]
  ring

open Lean in
run_cmd do
  for nm in #[``UnitSeq.shift,``UnitSeq.series,``UnitSeq.interval,``UnitSeq.restart,``UnitSeq.linear] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
