import Mathlib.MeasureTheory.Integral.Prod
import Lean.Util.CollectAxioms

/-! A truncated drift bound controls an invariant moment without assuming
integrability of the Lyapunov function under the invariant law. -/

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem integrable_cutoff {S T : Type*} [MeasurableSpace T] [DiscreteMeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] (V : S → ℕ) (f : T → S) (n : ℕ) :
    Integrable (fun t => min (V (f t) : ℝ) (n : ℝ)) μ := by
  apply (integrable_const (n : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _

/-- If the conditional drift of an integer-valued Lyapunov function is at most
`C - δ * W` and `W ≤ V`, the invariant law integrates `W`. The cutoff
`min V n` bounds the drift by zero outside the sublevel set, so stationarity
can be applied without integrating `V` itself. -/
theorem stationary_integrable_of_drift {S U : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [DiscreteMeasurableSpace (S × U)]
    (π : Measure S) (ν : Measure U) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (step : S × U → S) (V W : S → ℕ) (hWV : ∀ q, W q ≤ V q)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hstat : (π.prod ν).map step = π)
    (hint : ∀ q, Integrable (fun u => (V (step (q, u)) : ℝ)) ν)
    (hdrift : ∀ q, (∫ u, (V (step (q, u)) : ℝ) ∂ν) - (V q : ℝ) ≤ C - δ * (W q : ℝ)) :
    Integrable (fun q => (W q : ℝ)) π := by
  let F := fun (n : ℕ) q => min (V q : ℝ) (n : ℝ)
  let G := fun (n : ℕ) q => if V q ≤ n then (W q : ℝ) else 0
  have hFnonneg (n : ℕ) (q : S) : 0 ≤ F n q := by dsimp [F]; positivity
  have hFle (n : ℕ) (q : S) : F n q ≤ (n : ℝ) := min_le_right _ _
  have hG₀ (n : ℕ) (q : S) : 0 ≤ G n q := by dsimp [G]; split_ifs <;> positivity
  have hGint (n : ℕ) : Integrable (G n) π := by
    apply (integrable_const (n : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro q
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ n q)]
    dsimp only [G]
    split_ifs with hq
    · exact_mod_cast (hWV q).trans hq
    · exact Nat.cast_nonneg _
  have hcond (n : ℕ) (q : S) :
      (∫ u, F n (step (q, u)) - F n q ∂ν) ≤ C - δ * G n q := by
    have hconst : Integrable (fun _ : U => F n q) ν := integrable_const _
    rw [integral_sub (integrable_cutoff ν V (fun u : U => step (q, u)) n) hconst]
    simp only [integral_const, probReal_univ, one_smul]
    by_cases hq : V q ≤ n
    · have hq' : (V q : ℝ) ≤ n := by exact_mod_cast hq
      have hl := integral_mono (integrable_cutoff ν V (fun u => step (q, u)) n) (hint q)
        (fun u => min_le_left (V (step (q, u)) : ℝ) n)
      simpa only [F, G, if_pos hq, min_eq_left hq'] using (sub_le_sub_right hl (V q : ℝ)).trans (hdrift q)
    · have hq' : (n : ℝ) ≤ V q := by exact_mod_cast (le_of_not_ge hq)
      have hb := integral_mono (integrable_cutoff ν V (fun u => step (q, u)) n) (integrable_const (n : ℝ))
        (fun u => hFle n (step (q, u)))
      simp only [integral_const, probReal_univ, one_smul] at hb
      simp only [F, G, if_neg hq, min_eq_right hq', mul_zero, sub_zero]
      linarith only [hC, hb]
  have hb (n : ℕ) : (∫ q, G n q ∂π) ≤ C / δ := by
    let D := fun z : S × U => F n (step z) - F n z.1
    have hDin : Integrable D (π.prod ν) :=
      (integrable_cutoff (π.prod ν) V step n).sub (integrable_cutoff (π.prod ν) V Prod.fst n)
    have hzero : (∫ z, D z ∂π.prod ν) = 0 := by
      dsimp only [D]
      rw [integral_sub (integrable_cutoff (π.prod ν) V step n) (integrable_cutoff (π.prod ν) V Prod.fst n),
        ← integral_map (Measurable.of_discrete (f := step)).aemeasurable
          (Measurable.of_discrete (f := F n)).aestronglyMeasurable, hstat, integral_fun_fst (F n)]
      simp [probReal_univ]
    have hle := integral_mono hDin.integral_prod_left
      ((integrable_const C).sub ((hGint n).const_mul δ)) (hcond n)
    change (∫ q, ∫ u, D (q, u) ∂ν ∂π) ≤ ∫ q, C - δ * G n q ∂π at hle
    rw [← integral_prod D hDin, hzero, integral_sub (integrable_const C) ((hGint n).const_mul δ),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hle
    exact (le_div_iff₀ hδ).2 (by linarith only [hle])
  have hWt : (fun q => ENNReal.ofReal (W q : ℝ)) =
      fun q => ⨆ n, ENNReal.ofReal (G n q) := by
    funext q
    apply le_antisymm
    · exact le_iSup_of_le (V q) (by simp [G])
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      by_cases hq : V q ≤ n <;> simp [G, hq]
  have hmono : Monotone (fun n q => ENNReal.ofReal (G n q)) := by
    intro i j hij q
    apply ENNReal.ofReal_le_ofReal
    by_cases hq : V q ≤ i
    · simp [G, hq, hq.trans hij]
    · simpa only [G, if_neg hq] using hG₀ j q
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => Nat.cast_nonneg (W q)), hWt,
    lintegral_iSup (fun _ => Measurable.of_discrete) hmono]
  have hb' (n : ℕ) : (∫⁻ q, ENNReal.ofReal (G n q) ∂π) ≤ ENNReal.ofReal (C/δ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hGint n) (ae_of_all _ (hG₀ n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  exact (iSup_le hb').trans_lt ENNReal.ofReal_lt_top

open Lean Elab Command in
run_cmd do
  let n := ``stationary_integrable_of_drift
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
