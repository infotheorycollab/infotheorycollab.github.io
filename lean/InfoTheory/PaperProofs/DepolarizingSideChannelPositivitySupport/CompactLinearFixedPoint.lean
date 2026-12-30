import Mathlib.Analysis.Convex.Combination
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.Topology.Sequences

/-! A compact convex invariant set supplies a fixed point of the Perron adjoint by taking
a limit of orbit averages. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Filter Function Set
open scoped BigOperators Topology

/-- Orbit averages give an exact fixed point without assuming a fixed-point principle. -/
theorem fixedPoint_of_compact_convex_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {K : Set E} (hK : IsCompact K) (hConvex : Convex ℝ K)
    (hInvariant : MapsTo L K K) {x : E} (hx : x ∈ K) :
    ∃ y ∈ K, L y = y := by
  let f : E → E := L
  let avg : ℕ → E := fun n => birkhoffAverage ℝ f id (n + 1) x
  have horbit (n : ℕ) : f^[n] x ∈ K := hInvariant.iterate n hx
  have havg (n : ℕ) : avg n ∈ K := by
    simp only [avg, birkhoffAverage, birkhoffSum, id_eq, Finset.smul_sum]
    refine hConvex.sum_mem (fun i _ => ?_) ?_ (fun i _ => horbit i)
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  obtain ⟨y, hy, φ, hφ, hφlim⟩ := hK.tendsto_subseq havg
  have hbounded : Bornology.IsBounded (range (fun n : ℕ => id (f^[n] x))) := by
    exact hK.isBounded.subset (range_subset_iff.2 horbit)
  have havg_map (n : ℕ) :
      L (birkhoffAverage ℝ f id n x) = birkhoffAverage ℝ f id n (f x) := by
    simp only [birkhoffAverage, birkhoffSum, id_eq, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change f (f^[i] x) = f^[i] (f x)
    exact (iterate_succ_apply' f i x).symm.trans (iterate_succ_apply f i x)
  have herror : Tendsto (fun n => L (avg n) - avg n) atTop (𝓝 0) := by
    have h := (tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ hbounded).comp
      (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ =>
      birkhoffAverage ℝ f id (n + 1) (f x) - birkhoffAverage ℝ f id (n + 1) x)
      atTop (𝓝 0) at h
    simpa only [avg, havg_map] using h
  have hy_error : Tendsto (fun n => L (avg (φ n)) - avg (φ n)) atTop (𝓝 (L y - y)) :=
    (L.continuous.continuousAt.tendsto.comp hφlim).sub hφlim
  exact ⟨y, hy, sub_eq_zero.mp (tendsto_nhds_unique hy_error (herror.comp hφ.tendsto_atTop))⟩

run_cmd do
  let axioms ← Lean.collectAxioms ``fixedPoint_of_compact_convex_linear
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "fixedPoint_of_compact_convex_linear depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
