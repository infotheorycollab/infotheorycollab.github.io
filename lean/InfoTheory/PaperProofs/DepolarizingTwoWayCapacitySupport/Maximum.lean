import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.PeakFlat
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology
variable {q : ℝ} {n : ℕ} {c : ℕ → ℝ}

theorem stationary {f : ℝ → ℝ} {b d : ℝ} (hq : 0 < q) (hu : q < 1)
    (hf : Expansion f q 1 b d)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 1) : b = 0 ∧ d ≤ 0 := by
  obtain ⟨g,hg,he,hf⟩ := hf
  let l (x : ℝ) := b+(x-q)*g x
  have ht : ContinuousAt l q := by unfold l;fun_prop
  have hl : l q = b := by simp [l]
  have hh : ∀ᶠ x in 𝓝 q, (x-q)*l x ≤ 0 := by
    filter_upwards [Ioo_mem_nhds hq hu] with x hx
    unfold l
    linarith only [hf x,hm x ⟨hx.1.le,hx.2.le⟩]
  have hb : b = 0 := by
    rw [← hl]
    apply le_antisymm
    · refine le_of_tendsto (ht.continuousWithinAt (s := Set.Ioi q)).tendsto ?_
      filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with x hx hy
      exact nonpos_of_mul_nonpos_right hy (sub_pos.mpr (show q < x from hx))
    refine ge_of_tendsto (ht.continuousWithinAt (s := Set.Iio q)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with x hx hy
    by_contra! h
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr (show x < q from hx)) h).not_ge hy
  refine ⟨hb,?_⟩
  rw [← he]
  refine le_of_tendsto (hg.continuousWithinAt (s := Set.Ioi q)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with x hx hy
  have hz := sub_pos.mpr (show q < x from hx)
  simp only [l,hb,zero_add] at hy
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hy hz) hz

theorem peak_form (hq : 0 < q) (hu : q < 1) (he : expect n c q = 1)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, expect n c x ≤ 1) :
    ∃ s : ℝ, 0 ≤ s ∧ Expansion (expect n c) q 1 0 (-s) := by
  have h := expect_expansion hq hu n c
  rw [he] at h
  obtain ⟨hb,hd⟩ := stationary hq hu h hm
  rw [hb] at h
  exact ⟨_,neg_nonneg.mpr hd,by rw [neg_neg]; exact h⟩

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.stationary, ``PPT.peak_form] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
