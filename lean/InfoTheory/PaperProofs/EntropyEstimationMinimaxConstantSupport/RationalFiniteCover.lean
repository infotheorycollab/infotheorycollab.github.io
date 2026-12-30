import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! Draft: compact positive intervals have finite rational covers at any radius. -/
open Set Metric
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_finite_interval_cover {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ) :
    ∃ nodes : Finset ℚ, (∀ q ∈ nodes, (q : ℝ) ∈ Icc 0 Y) ∧
      ∀ y ∈ Icc 0 Y, ∃ q ∈ nodes, |y-(q : ℝ)| < δ := by
  let Q := {q : ℚ // (q : ℝ) ∈ Icc 0 Y}
  let U : Q → Set ℝ := fun q => Metric.ball (q.val : ℝ) δ
  have hcover : Icc (0 : ℝ) Y ⊆ ⋃ q : Q, U q := by
    intro y hy
    have hleft : max (0 : ℝ) (y-δ/2) < min Y (y+δ/2) := by
      apply max_lt
      · exact lt_min hY (by linarith [hy.1])
      · exact lt_min (by linarith [hy.2]) (by linarith)
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hleft
    have hq0 : (0 : ℝ) ≤ q := le_of_lt ((le_max_left _ _).trans_lt hq1)
    have hqY : (q : ℝ) ≤ Y := le_of_lt (hq2.trans_le (min_le_left _ _))
    let q' : Q := ⟨q,⟨hq0,hqY⟩⟩
    apply mem_iUnion.mpr
    refine ⟨q', ?_⟩
    change dist y (q : ℝ) < δ
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := hq2.trans_le (min_le_right Y (y+δ/2))
      linarith
    · have := (le_max_right (0 : ℝ) (y-δ/2)).trans_lt hq1
      linarith
  obtain ⟨t,ht⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) Y)).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  let nodes : Finset ℚ := t.image Subtype.val
  refine ⟨nodes, ?_, ?_⟩
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    exact z.property
  · intro y hy
    have hy' := ht hy
    obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy'
    refine ⟨q.val, Finset.mem_image.mpr ⟨q,hq,rfl⟩, ?_⟩
    exact hyq

run_cmd do
  for declaration in #[``rational_finite_interval_cover] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
