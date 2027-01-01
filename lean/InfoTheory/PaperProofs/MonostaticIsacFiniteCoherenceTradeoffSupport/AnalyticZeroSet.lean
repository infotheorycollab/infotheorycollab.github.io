module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Topology

/-!
# Lebesgue-null zero sets of nonzero real analytic functions

The one-variable identity theorem gives isolated zeros. Finite-dimensional product
disintegration then gives the null-set statement used in the singularity dichotomy.
-/

public section

noncomputable section

namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Set

private theorem ae_ne_zero_analytic_real (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ x, f x ≠ 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), f x ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact (hx (h (mem_univ x))).elim
  · have h' := (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ))
      MeasurableSet.univ) h
    simpa only [Filter.Eventually, Measure.restrict_univ] using h'

private theorem analyticAt_fin_cons_tail {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    AnalyticAt ℝ (fun z : Fin n → ℝ ↦ (Fin.cons t z : Fin (n+1) → ℝ)) y := by
  apply AnalyticAt.pi
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.cons_zero] using (analyticAt_const (𝕜 := ℝ) (v := t) (x := y))
  · refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt y).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [ContinuousLinearMap.proj_apply]
    change x j = Fin.cons (α := fun _ : Fin (n+1) ↦ ℝ) t x j.succ
    exact (Fin.cons_succ (α := fun _ : Fin (n+1) ↦ ℝ) t x j).symm

private theorem analyticAt_fin_cons_head {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    AnalyticAt ℝ (fun z : ℝ ↦ (Fin.cons z y : Fin (n+1) → ℝ)) t := by
  apply AnalyticAt.pi
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · refine (analyticAt_id (𝕜 := ℝ) (z := t)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change x = Fin.cons (α := fun _ : Fin (n+1) ↦ ℝ) x y 0
    exact (Fin.cons_zero (α := fun _ : Fin (n+1) ↦ ℝ) x y).symm
  · simpa only [Fin.cons_succ] using (analyticAt_const (𝕜 := ℝ) (v := y j) (x := t))

/-- A nonzero real-analytic function on a finite-dimensional real coordinate space
vanishes on a Lebesgue-null set. -/
theorem ae_ne_zero_analytic_pi : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
    AnalyticOnNhd ℝ f univ → (∃ x, f x ≠ 0) → ∀ᵐ x ∂volume, f x ≠ 0
  | 0, f, _, ⟨x, hx⟩ => Filter.Eventually.of_forall fun y ↦ by
      rw [Subsingleton.elim y x]
      exact hx
  | n+1, f, hf, ⟨x, hx⟩ => by
    let t₀ := x 0
    let y₀ : Fin n → ℝ := fun i ↦ x i.succ
    let g : (Fin n → ℝ) → ℝ := fun y ↦ f (Fin.cons t₀ y)
    have hg : AnalyticOnNhd ℝ g univ := fun y _ ↦
      (hf (Fin.cons t₀ y) (mem_univ _)).comp (analyticAt_fin_cons_tail t₀ y)
    have hg_ne : g y₀ ≠ 0 := by
      change f (Fin.cons (x 0) (Fin.tail x)) ≠ 0
      rwa [Fin.cons_self_tail]
    have hgood := ae_ne_zero_analytic_pi n g hg ⟨y₀,hg_ne⟩
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm
    have he : MeasurePreserving e
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (volume : Measure (Fin (n+1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm _
    have hes (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hs : MeasurableSet {x | f x = 0} :=
      (isClosed_eq (continuousOn_univ.mp hf.continuousOn) continuous_const).measurableSet
    rw [Filter.Eventually, mem_ae_iff]
    simp only [Set.compl_ofPred, not_ne_iff]
    rw [← he.map_eq, Measure.map_apply he.measurable hs,
      Measure.prod_apply_symm (he.measurable hs)]
    have hsections : (fun y : Fin n → ℝ ↦ volume ((fun t : ℝ ↦ (t, y)) ⁻¹'
          (e ⁻¹' {x | f x = 0}))) =ᵐ[volume] 0 := by
      filter_upwards [hgood] with y hy
      have hslice : AnalyticOnNhd ℝ (fun t ↦ f (Fin.cons t y)) univ := fun t _ ↦
        (hf _ (mem_univ _)).comp (analyticAt_fin_cons_head y t)
      have hz := ae_ne_zero_analytic_real _ hslice ⟨t₀, hy⟩
      rw [Filter.Eventually, mem_ae_iff] at hz
      simp only [Set.compl_ofPred, not_ne_iff] at hz
      simpa [hes, preimage_preimage] using hz
    rw [lintegral_congr_ae hsections]
    simp only [Pi.zero_apply, lintegral_zero]

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
