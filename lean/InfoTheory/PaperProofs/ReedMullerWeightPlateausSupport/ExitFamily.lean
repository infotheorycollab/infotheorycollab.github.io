import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitAsymptotic
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitMonotonicity

/-! Applying the analytic EXIT argument to the actual erasure patterns. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology BigOperators
open CssStabilizerGvBarriers

noncomputable def meanExtrinsicExit {n : ℕ} (C : BitSubspace n) (p : ℝ) : ℝ :=
  (∑ i : Fin n, extrinsicExit C i p) / n

theorem bitMapErasure_eq_mul_mean {n : ℕ} (C : BitSubspace n) (p : ℝ) :
    bitMapErasure C p = p * meanExtrinsicExit C p := by
  simp only [bitMapErasure, meanExtrinsicExit, mul_div_assoc]

theorem meanExtrinsicExit_differentiable {n : ℕ} (C : BitSubspace n) :
    Differentiable ℝ (meanExtrinsicExit C) := by
  have h := Differentiable.sum (u := Finset.univ)
    (fun i _ => extrinsicExit_differentiable C i)
  have h' : Differentiable ℝ (fun p => (∑ i : Fin n, extrinsicExit C i p) / (n : ℝ)) := by
    simpa only [Finset.sum_apply] using h.div_const (n : ℝ)
  exact h'

theorem meanExtrinsicExit_monotone {n : ℕ} (C : BitSubspace n) :
    MonotoneOn (meanExtrinsicExit C) (Icc 0 1) := by
  intro p hp q hq hpq
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => extrinsicExit_monotone C i hp hq hpq) (Nat.cast_nonneg _)

theorem meanExtrinsicExit_range {n : ℕ} (C : BitSubspace n)
    {p : ℝ} (hp : p ∈ Icc 0 1) : meanExtrinsicExit C p ∈ Icc 0 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (extrinsicExit_range C i hp).1)
      (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · simp [meanExtrinsicExit,hn]
    apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => (extrinsicExit_range C i hp).2
      _ = n := by simp

/-- The exact symmetric Boolean influence estimate needed for the direct
Talagrand--Russo derivation. Its specialization to erasure patterns uses
the stabilizers of the missing coordinates. -/
def SymmetricErasureInfluence : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : BitSubspace n), 2 ≤ n → DoublyTransitive C →
    ∀ p ∈ Ioo (0:ℝ) 1, meanExtrinsicExit C p ∈ Ioo 0 1 →
      0 < deriv (meanExtrinsicExit C) p ∧
      deriv (meanExtrinsicExit C) p ≤ (n:ℝ)-1 ∧
      meanExtrinsicExit C p * (1 - meanExtrinsicExit C p) *
        (1 + Real.log (((n:ℝ)-1) / deriv (meanExtrinsicExit C) p) / 2) ≤
        2*K*deriv (meanExtrinsicExit C) p

theorem erasure_decay_of_symmetric_influence
    (hArea : ExitAreaTheorem) (hInf : SymmetricErasureInfluence) : PublishedErasureDecay := by
  intro N C R hR hN hRate hDT p hp
  let G (m : ℕ) : ℝ → ℝ := if 2 ≤ N m then meanExtrinsicExit (C m) else 0
  have hN' := hN.eventually_ge_atTop 2
  have hA : Tendsto (fun m => ∫ x in (0:ℝ)..1, G m x) atTop (𝓝 R) := by
    apply hRate.congr'
    filter_upwards [hN'] with m hm
    simpa only [G,hm,ite_true] using (show codeRate (C m) = ∫ x in (0:ℝ)..1, meanExtrinsicExit (C m) x from
      (hArea (N m) (C m) (by omega)).symm)
  have hd (m : ℕ) : Differentiable ℝ (G m) := by
    by_cases hm : 2 ≤ N m
    · simpa only [G,hm,ite_true] using meanExtrinsicExit_differentiable (C m)
    · simp [G,hm]
  have hmono (m : ℕ) : MonotoneOn (G m) (Icc 0 1) := by
    by_cases hm : 2 ≤ N m
    · simpa only [G,hm,ite_true] using meanExtrinsicExit_monotone (C m)
    · simp [G,hm,MonotoneOn]
  have hrange (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : G m t ∈ Icc 0 1 := by
    by_cases hm : 2 ≤ N m
    · simpa only [G,hm,ite_true] using meanExtrinsicExit_range (C m) ht
    · simp [G,hm]
  obtain ⟨K,hK,h⟩ := hInf
  obtain ⟨δ,hδ,hg⟩ := polynomial_exit_decay hR hN hA hd hmono hrange hK (by
    intro m t ht hgt
    by_cases hm : 2 ≤ N m
    · simp only [G,hm,ite_true] at hgt ⊢
      exact h (N m) (C m) hm (hDT m) t ht hgt
    · exfalso
      simpa [G,hm] using hgt.1) hp
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hg,hN'] with m hm hn
  simpa only [G,hn,ite_true,bitMapErasure_eq_mul_mean] using hm

open Lean in
run_cmd do
  for name in #[``bitMapErasure_eq_mul_mean, ``meanExtrinsicExit_differentiable,
      ``meanExtrinsicExit_monotone, ``meanExtrinsicExit_range, ``erasure_decay_of_symmetric_influence] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
