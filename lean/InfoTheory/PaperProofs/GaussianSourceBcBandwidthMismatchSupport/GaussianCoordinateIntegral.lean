import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-! Whole-space integration by parts in a single observation coordinate. -/

noncomputable section

open MeasureTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- An integrable function with an integrable coordinate derivative has zero
integral of that derivative. Fubini reduces this to the real-line result. -/
theorem integral_coordinateDerivative_eq_zero {d : ℕ}
    {f f' : (Fin d → ℝ) → ℝ} (i : Fin d)
    (hf : Integrable f volume) (hf' : Integrable f' volume)
    (hDeriv : ∀ y, HasDerivAt (fun r => f (Function.update y i r)) (f' y) (y i)) :
    ∫ y, f' y = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let e : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have hE : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm
    have hF : Integrable (f ∘ e) ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      hE.integrable_comp_of_integrable hf
    have hF' : Integrable (f' ∘ e) ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      hE.integrable_comp_of_integrable hf'
    have hSlice : ∀ᵐ z ∂(volume : Measure (Fin d → ℝ)), ∫ r : ℝ, f' (e (r, z)) = 0 := by
      filter_upwards [hF.prod_left_ae, hF'.prod_left_ae] with z hz hz'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (fun r => ?_) hz' hz
      have hVal : e (r, z) i = r := by
        change (@Fin.insertNth d (fun _ => ℝ) i r z) i = r
        simp
      have hUpdate (q : ℝ) : Function.update (e (r, z)) i q = e (q, z) := by
        change Function.update (@Fin.insertNth d (fun _ => ℝ) i r z) i q =
          @Fin.insertNth d (fun _ => ℝ) i q z
        rw [Fin.update_insertNth]
      simpa only [hVal, hUpdate, Function.comp_def] using hDeriv (e (r, z))
    calc
      ∫ y, f' y = ∫ p, f' (e p) ∂(volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)) :=
        (hE.integral_comp' f').symm
      _ = ∫ z : Fin d → ℝ, ∫ r : ℝ, f' (e (r, z)) := integral_prod_symm (f' ∘ e) hF'
      _ = 0 := by simpa using integral_congr_ae hSlice

/-- An observation-coordinate flux with integrable value and derivative
may be removed from the derivative of an observation integral. -/
theorem hasDerivAt_integral_eq_of_coordinateFlux {d : ℕ} (i : Fin d) {t a : ℝ}
    (ha : a ≠ 0) {F : ℝ → (Fin d → ℝ) → ℝ}
    {direct target flux : (Fin d → ℝ) → ℝ}
    (hDirect : Integrable direct volume) (hTarget : Integrable target volume)
    (hFlux : Integrable flux volume)
    (hRaw : HasDerivAt (fun r => ∫ y, F r y) (∫ y, direct y) t)
    (hDeriv : ∀ y, HasDerivAt (fun r => flux (Function.update y i r))
      (a * (target y - direct y)) (y i)) :
    HasDerivAt (fun r => ∫ y, F r y) (∫ y, target y) t := by
  have hFlux' : Integrable (fun y => a * (target y - direct y)) volume :=
    (hTarget.sub hDirect).const_mul a
  have hZero := integral_coordinateDerivative_eq_zero i hFlux hFlux' hDeriv
  rw [integral_const_mul, integral_sub hTarget hDirect] at hZero
  have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left ha)
  rw [hEq]
  exact hRaw

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
