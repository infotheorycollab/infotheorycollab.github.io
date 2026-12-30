import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Compact deficit lemma for the Gaussian sum-face argument. The physical
Gaussian determinant formula and the strict gain-order input are not assumed
proved here. -/
open Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- A continuous nonnegative deficit that vanishes only where the cloud rate
vanishes is bounded away from zero on every compact positive-cloud slice. -/
theorem compact_positive_cloud_deficit {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {b D : α → ℝ}
    (hb : Continuous b) (hD : Continuous D)
    (hstrict : ∀ x ∈ K, 0 < b x → 0 < D x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ε ≤ b x → δ ≤ D x := by
  let A := K ∩ {x | ε ≤ b x}
  have hc : IsCompact A := hK.inter_right (isClosed_le continuous_const hb)
  by_cases hn : A.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hn hD.continuousOn
    refine ⟨D x, hstrict x hx.1 (lt_of_lt_of_le hε hx.2), ?_⟩
    intro y hy hyb
    exact hmin ⟨hy, hyb⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx hxb
    exact False.elim (hn ⟨x, hx, hxb⟩)

/-- A pointwise deficit modulus survives arbitrary finite time-sharing. -/
theorem finite_timeSharing_deficit {ι : Type*} (S : Finset ι) (w b D : ι → ℝ)
    (ε A : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hbound : ∀ i ∈ S, b i ≤ ε + A * D i) :
    (∑ i ∈ S, w i * b i) ≤ ε + A * (∑ i ∈ S, w i * D i) := by
  have h := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hbound i hi) (hw i hi))
  calc
    _ ≤ ∑ i ∈ S, w i * (ε + A * D i) := h
    _ = ε + A * (∑ i ∈ S, w i * D i) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

open Lean in
run_cmd do
  for decl in #[``compact_positive_cloud_deficit, ``finite_timeSharing_deficit] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
