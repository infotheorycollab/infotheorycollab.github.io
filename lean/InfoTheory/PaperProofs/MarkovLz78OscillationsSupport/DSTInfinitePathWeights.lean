import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLevelProductBound
import Mathlib.Analysis.Normed.Group.Tannery

/-! Passage from finite cutoff path sums to an absolutely convergent
sum over all finitely supported graded paths. -/

noncomputable section

open Finset Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem summable_of_nonnegative_cutoffs {α : Type*} (W : α → ℝ) (size : α → ℕ)
    (hPos : ∀ w, 0 ≤ W w) {b : ℕ → ℝ} {B : ℝ}
    (hCutoff : ∀ n, HasSum (fun p : {w : α // size w ≤ n} => W p.val) (b n))
    (hBound : ∀ n, b n ≤ B) : Summable W := by
  classical
  apply summable_of_sum_le hPos
  intro S
  let n := S.sup size
  let e : {w // w ∈ S} ↪ {w // size w ≤ n} :=
    ⟨fun w => ⟨w.val, Finset.le_sup (f := size) w.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun w : {w : α // size w ≤ n} => w.val) h)⟩
  calc
    _ = ∑ w ∈ S.attach, W w.val := (Finset.sum_attach S W).symm
    _ = ∑ w ∈ S.attach.map e, W w.val := by rw [Finset.sum_map]; rfl
    _ ≤ ∑' w : {p : α // size p ≤ n}, W w.val :=
      (hCutoff n).summable.sum_le_tsum _ (fun w _ => hPos w.val)
    _ = b n := (hCutoff n).tsum_eq
    _ ≤ B := hBound n

private theorem hasSum_of_nonnegative_cutoffs {α : Type*} (W : α → ℝ) (size : α → ℕ)
    (hPos : ∀ w, 0 ≤ W w) {b : ℕ → ℝ} {A B : ℝ}
    (hCutoff : ∀ n, HasSum (fun p : {w : α // size w ≤ n} => W p.val) (b n))
    (hBound : ∀ n, b n ≤ B) (hLimit : Tendsto b atTop (𝓝 A)) : HasSum W A := by
  classical
  have hW := summable_of_nonnegative_cutoffs W size hPos hCutoff hBound
  let F (n : ℕ) (w : α) := if size w ≤ n then W w else 0
  have hPoint (w : α) : Tendsto (fun n => F n w) atTop (𝓝 (W w)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (size w)).mono fun n hn => ?_)
    simp only [F, ite_eq_left hn]
  have hDom : ∀ᶠ n in atTop, ∀ w, ‖F n w‖ ≤ W w := Eventually.of_forall fun n w => by
    by_cases hn : size w ≤ n
    · simp only [F, ite_eq_left hn, Real.norm_eq_abs, abs_of_nonneg (hPos w), le_rfl]
    · simp only [F, ite_eq_right hn, norm_zero, hPos w]
  have hT : Tendsto (fun n => ∑' w, F n w) atTop (𝓝 (∑' w, W w)) :=
    tendsto_tsum_of_dominated_convergence hW hPoint hDom
  have hEq (n : ℕ) : (∑' w, F n w) = b n := by
    let S : Set α := {w | size w ≤ n}
    have hSupport : (F n).support ⊆ S := by
      intro w hw
      by_contra h
      exact hw (ite_eq_right h)
    calc
      _ = ∑' w : S, F n w.val := (tsum_subtype_eq_of_support_subset hSupport).symm
      _ = ∑' w : S, W w.val := tsum_congr fun w => ite_eq_left w.property
      _ = b n := (hCutoff n).tsum_eq
  have hT' : Tendsto b atTop (𝓝 (∑' w, W w)) := by simpa only [hEq] using hT
  have hTotal : (∑' w, W w) = A := tendsto_nhds_unique hT' hLimit
  exact hTotal ▸ hW.hasSum

private theorem dstPathWeight_hasSum_size_cutoff {s : ℕ} (M : PosMarkov s) {shift : ℝ}
    (hShift : -1 < shift) (i j : Fin s) (n : ℕ) :
    HasSum (fun w : {p : DSTFiniteWordLevels s // dstWordLevelCutoff p ≤ n} =>
      dstPathWeight M shift i j w.val) (dstLevelInverseProduct M (dstConsecutiveLevels shift 0 n) i j) := by
  let e := Equiv.subtypeEquivRight (fun w : DSTFiniteWordLevels s => dstWordLevelCutoff_le_iff w n)
  apply e.symm.hasSum_iff.mp
  exact dstPathWeight_hasSum_cutoff M hShift i j n

/-- The path weights are summable, including at the shift `-1/2`
needed for the exponentially decaying renewal reward. -/
theorem dstPathWeight_summable {s : ℕ} (M : PosMarkov s) {shift : ℝ}
    (hShift : -1 < shift) (i j : Fin s) : Summable (dstPathWeight M shift i j) :=
  summable_of_nonnegative_cutoffs (dstPathWeight M shift i j) dstWordLevelCutoff
    (dstPathWeight_nonneg M shift i j) (dstPathWeight_hasSum_size_cutoff M hShift i j)
    (dstLevelInverseProduct_entry_le M hShift i j)

/-- A common bound on the cutoff products passes to the full path sum.
If the finite products converge, their limit equals that sum entrywise. -/
theorem dstPathWeight_hasSum_of_cutoff_limit {s : ℕ} (M : PosMarkov s) {shift : ℝ}
    (hShift : -1 < shift) (i j : Fin s) {A B : ℝ}
    (hBound : ∀ n, dstLevelInverseProduct M (dstConsecutiveLevels shift 0 n) i j ≤ B)
    (hLimit : Tendsto (fun n => dstLevelInverseProduct M (dstConsecutiveLevels shift 0 n) i j)
      atTop (𝓝 A)) : HasSum (dstPathWeight M shift i j) A := by
  exact hasSum_of_nonnegative_cutoffs (dstPathWeight M shift i j) dstWordLevelCutoff
    (dstPathWeight_nonneg M shift i j) (dstPathWeight_hasSum_size_cutoff M hShift i j) hBound hLimit

end InfoTheory.PaperProofs.MarkovLz78Oscillations
