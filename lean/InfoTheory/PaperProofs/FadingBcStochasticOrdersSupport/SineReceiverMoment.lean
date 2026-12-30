import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SinePosterior
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineMoment

/-! Exact second moment of the posterior bias, including a zero gain. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

private theorem standardized_receiver (a : ℝ) :
    (((γ).prod γ).map (fun z => a*z.1+z.2)).map (fun y => y / Real.sqrt (1+a^2)) = γ := by
  haveI : IsProbabilityMeasure (((γ).prod γ).map (fun z => -a*z.1+z.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := congrArg Measure.snd (tail_spike_innovation (-a))
  rw [Measure.snd_map_prodMk (by fun_prop) (by fun_prop), Measure.snd_prod] at h
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← Measure.prod_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  refine Eq.trans (congrArg (Measure.map · ((γ).prod γ)) ?_) h
  funext z
  simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,neg_sq,neg_mul,sub_neg_eq_add,
    inv_mul_eq_div,add_comm z.1]

private theorem moment_raw (ε t a : ℝ) :
    (∫ y, sineBias ε t a y ^ 2 ∂((γ).prod γ).map (fun z => a*z.1+z.2)) =
      ε^2/2 * (Real.exp (-(t^2/(1+a^2))) *
        (1-Real.exp (-(2*(t^2-t^2/(1+a^2)))))) := by
  let d := Real.sqrt (1+a^2)
  let k := t*a/d
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 1+a^2 := Real.sq_sqrt (by positivity)
  have hk : k^2 = t^2 - t^2/(1+a^2) := by
    unfold k
    rw [div_pow, hd2]
    field_simp
    <;> ring
  have he (y : ℝ) : t*a/(1+a^2)*y = k*(y/d) := by
    unfold k
    rw [div_mul_div_comm, ← sq, hd2]
    ring
  have htrig := fading_gaussian_sine_square k
  rw [← standardized_receiver a, integral_map (by fun_prop) (by fun_prop)] at htrig
  simp only [sineBias,he,mul_pow]
  rw [integral_const_mul, htrig, hk, sq (Real.exp _), ← Real.exp_add, div_pow,
    Real.sq_sqrt (by positivity), show -(t^2/(1+a^2))/2 + -(t^2/(1+a^2))/2 =
      -(t^2/(1+a^2)) by ring]
  ring

theorem sineReceiver_moment {u K s t a : ℝ} (ε : ℝ) (ht : t^2 = u*K) (ha : a^2 = s*K) :
    (∫ y, sineBias ε t a y ^ 2 ∂((γ).prod γ).map (fun z => a*z.1+z.2)) =
      ε^2/2 * sineMoment u K s := by
  rw [moment_raw, ht, ha]
  rfl

open Lean in
run_cmd do
  let decl := ``sineReceiver_moment
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
