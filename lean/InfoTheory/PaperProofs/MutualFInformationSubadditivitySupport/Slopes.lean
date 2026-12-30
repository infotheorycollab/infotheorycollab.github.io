import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Pers

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def ratio (a v m u : ℝ) := a*(1+u*v)/(1+u*m)

theorem ratio_sub {a v m t : ℝ} (hr : 0 < 1+t*m) :
    ratio a v m t - a = a*(v-m)*t/(1+t*m) := by
  unfold ratio
  field_simp
  ring

theorem ratio_tendsto (a v m : ℝ) : Tendsto (ratio a v m) (𝓝[>] 0) (𝓝 a) := by
  unfold ratio; simpa using (scaled_deriv a v m).continuousAt.continuousWithinAt
    (s := Ioi (0:ℝ)) |>.tendsto

theorem pos_linear (m : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < 1+t*m := by
  exact ((show ContinuousAt (fun t => 1+t*m) 0 by fun_prop).eventually
    (lt_mem_nhds (show 0 < 1+0*m by simp))).filter_mono nhdsWithin_le_nhds

theorem right_slope {s : Set ℝ} {a : ℝ} (hc : ConvexOn ℝ s f) (ha : s ∈ 𝓝 a) :
    Tendsto (slope f a) (𝓝[>] a) (𝓝 (derivWithin f (Ioi a) a)) :=
  (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
    (hc.hasDerivWithinAt_rightDeriv_of_mem_interior (mem_interior_iff_mem_nhds.mpr ha))

theorem left_slope {s : Set ℝ} {a : ℝ} (hc : ConvexOn ℝ s f) (ha : s ∈ 𝓝 a) :
    Tendsto (slope f a) (𝓝[<] a) (𝓝 (derivWithin f (Iio a) a)) :=
  (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
    (hc.hasDerivWithinAt_leftDeriv_of_mem_interior (mem_interior_iff_mem_nhds.mpr ha))

theorem perspective_slope (f : ℝ → ℝ) {a v m t : ℝ} (ht : 0 < t) (hm : 0 < 1+t*m) :
    (perspective f a v m t - f a)/t =
      m*f a + a*(v-m)*slope f a (ratio a v m t) := by
  have he : (ratio a v m t - a) * slope f a (ratio a v m t) =
      f (ratio a v m t) - f a := by
    by_cases h : ratio a v m t = a
    · simp [h]
    · rw [slope_def_field,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
  rw [ratio_sub hm] at he
  have h := congrArg (fun x => (1+t*m)*x) he
  simp only [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at h
  rw [div_eq_iff ht.ne']
  change (1+t*m)*f (ratio a v m t) - f a = _
  linear_combination -h

open Lean in
run_cmd do
  for n in #[``ratio, ``ratio_sub, ``ratio_tendsto, ``pos_linear, ``right_slope, ``left_slope, ``perspective_slope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
