import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeCertified
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Bounds

/-! Thinning and uniform computability specialized to the generalized Dueck noise law.
Use the operational region identity to transfer the final certificate. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset
open scoped Classical

variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp)) [Nonempty I]

private theorem auxBounds (a : ℝ × (I → ℝ)) (ha : a ∈ auxSet μ) (i : I) :
    0 ≤ a.2 i ∧ a.2 i ≤ a.1 := by
  obtain ⟨U,inst,K,hK,rfl⟩ := ha
  exact gains_bounds μ proj K hK i

/-- Every kernel's thinned tuple is attainable using the same cardinality bound. -/
theorem thinned_auxiliary (c : ℝ) (hc : 0 ≤ c) (a : ℝ × (I → ℝ)) (ha : a ∈ auxSet μ) :
    (thin c a).1 ≤ c ∧
    ∃ K : Z → (∀ i, Zp i) → Fin (bound (∀ i, Zp i) I) → ℝ,
      Valid K ∧ gains μ proj K = thin c a := by
  have h := thin_image hc (convex_tuples μ proj) (tuples_zero μ proj) (auxBounds μ)
  have hv := (Set.ext_iff.mp h _).mp ⟨a,ha,rfl⟩
  exact ⟨hv.2,(mem_tuples_iff μ proj _).mp hv.1⟩

theorem thinned_region :
    region (baseline μ) (common μ) (auxSet μ) =
    {R | ∃ a ∈ auxSet μ, R ∈ poly (baseline μ + (thin (common μ) a).2)
      (common μ - (thin (common μ) a).1)} :=
  thinning_region _ (common_nonneg μ) (convex_tuples μ proj) (tuples_zero μ proj) (auxBounds μ)

theorem thinned_sum :
    ∃ m, IsGreatest ((fun v ↦ (∑ i, (thin (common μ) v).2 i) -
      (thin (common μ) v).1) '' auxSet μ) m ∧
      sumCap (region (baseline μ) (common μ) (auxSet μ)) =
        (∑ i, baseline μ i) + common μ + m :=
  thinned_max (baseline_nonneg μ) (common_nonneg μ) (isCompact_tuples μ proj)
    (convex_tuples μ proj) (tuples_zero μ proj) (auxBounds μ)

private lemma priv_eq : priv μ proj = baseline μ := by
  ext i
  rw [baseline_eq]
  simp only [priv,truePrivate,trueBase,base,Prod.snd_sum,entVec,Finset.sum_apply]

/-- Rational input only. The output is a rational sum and a finite rational
table of polymatroids for the single-letter region. -/
theorem approximate_region [Nonempty Z] [∀ i, Nonempty (Zp i)]
    [DecidableEq Z] [∀ i, DecidableEq (Zp i)] [DecidableEq (∀ i, Zp i)]
    (p : Bundle Z Zp → ℚ) (hp : ∀ a, (p a:ℝ) = μ.pmf a) (ε : ℚ) (hε : 0 < ε) :
    let out := solve p proj ε
    let A := region (baseline μ) (common μ) (auxSet μ)
    (∀ j, ValidCell (out.2 j)) ∧ |(out.1 : ℝ) - sumCap A| ≤ ε ∧
      Metric.hausdorffDist (cellUnion out.2) A ≤ ε := by
  have hb : ∀ i, 0 ≤ priv μ proj i := by rw [priv_eq]; exact baseline_nonneg μ
  have h := solve_correct μ proj hp hε hb (common_nonneg μ)
  rw [priv_eq] at h
  exact h

run_cmd do
  for result in #[``thinned_auxiliary, ``thinned_region, ``thinned_sum, ``thinning_lipschitz, ``approximate_region] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

