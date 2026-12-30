import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Weighted
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Moment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric

variable {a v w A B : ℝ} {f : ℂ → ℝ} {g : ℝ → ℝ}

/-- A nonnegative combination of two Poisson densities, allowing negative
coefficients as long as the difference stays nonnegative on the circle. -/
structure Combination (f : ℂ → ℝ) (A B v w : ℝ) : Prop where
  first : 0 < v
  second : 0 < w
  meas : Measurable f
  pos : ∀ᵐ z ∂circleLaw, 0 ≤ f z
  coeff : ∀ᵐ z ∂circleLaw, f z = A*density v z - B*density w z

namespace Combination

theorem formula (h : Combination f A B v w)
    (hg : Measurable g) (hi : Integrable (fun z => g (coord a z)) circleLaw) :
    Integrable g (law a f) ∧
    ∫ x, g x ∂law a f = A*avg (pole v) (fun z => g (coord a z)) -
      B*avg (pole w) (fun z => g (coord a z)) := by
  have h₁ := (P_integrable (pole_lt h.first) hi).const_mul A
  have h₂ := (P_integrable (pole_lt h.second) hi).const_mul B
  have he : (fun z => f z * g (coord a z)) =ᵐ[circleLaw]
      (fun z => A*(P (pole v) z*g (coord a z))-B*(P (pole w) z*g (coord a z))) := by
    filter_upwards [h.coeff] with z hz
    rw [hz,density,density]
    ring
  refine ⟨law_integrable h.meas h.pos hg ((h₁.sub h₂).congr he.symm),?_⟩
  rw [law_int h.meas h.pos hg,integral_congr_ae he,integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul]
  rfl

theorem finite (h : Combination f A B v w) (a : ℝ) : IsFiniteMeasure (law a f) :=
  (integrable_const_iff.mp (h.formula (a := a) (g := fun _ => (1:ℝ))
    measurable_const (integrable_const _)).1).resolve_left one_ne_zero

theorem mass (h : Combination f A B v w) (a : ℝ) (r : ℝ) :
    ∫ _ : ℝ, r ∂law a f = (A-B)*r := by
  rw [(h.formula (a := a) (g := fun _ => r) measurable_const (integrable_const _)).2,
    avg_const (pole_lt h.first),avg_const (pole_lt h.second),sub_mul]

theorem log_integral (h : Combination f A B v w) (ha : 1 < a) (x : ℝ) :
    Integrable (fun c => log |x-c|) (law a f) ∧
    ∫ c, log |x-c| ∂law a f = A*moment a v x-B*moment a w x :=
  h.formula (by fun_prop) (pot_integrable ha x)

end Combination

theorem primal_combo {b : ℝ} (h : Params a b) (hβ : beta a b < b) :
    Combination (primal a b) (a/b) 1 a b := by
  refine ⟨zero_lt_one.trans h.al,h.bl,?_,?_,?_⟩
  · exact (measurable_const.mul (P_meas _)).sub (P_meas _)
  · exact circle_mem.mono fun z hz => (densities_nonneg h hβ (by simpa [mem_sphere] using hz)).1
  exact Filter.Eventually.of_forall fun z => by simp [primal]

theorem dual_combo {b : ℝ} (h : Params a b) (hβ : beta a b < b) :
    Combination (dual a b) 1 (beta a b) b 1 := by
  refine ⟨h.bl,zero_lt_one,?_,?_,?_⟩
  · exact (P_meas _).sub measurable_const
  · exact circle_mem.mono fun z hz => (densities_nonneg h hβ (by simpa [mem_sphere] using hz)).2.le
  filter_upwards [circle_mem] with z hz
  have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have he : density 1 z = 1 := by simp [density,P,poissonKernel,pole,hn]
  rw [dual,he,one_mul,mul_one]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.Combination.formula, ``Carleman.Combination.finite, ``Carleman.Combination.mass, ``Carleman.Combination.log_integral, ``Carleman.primal_combo, ``Carleman.dual_combo] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
