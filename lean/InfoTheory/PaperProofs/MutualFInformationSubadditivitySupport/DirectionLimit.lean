import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Scalar

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def directional (f : ℝ → ℝ) (a c : ℝ) :=
  c * (if 0 < c then derivWithin f (Ioi a) a else derivWithin f (Iio a) a)

theorem directional_pair (f : ℝ → ℝ) (a c : ℝ) :
    directional f a c + directional f a (-c) = |c| * jump f a := by
  rcases lt_trichotomy 0 c with h|h|h
  · simp [directional,h,not_lt.mpr (neg_nonpos.mpr h.le),abs_of_pos h,jump]
    ring
  · simp [directional,← h]
  · simp [directional,h.not_gt,h,abs_of_neg h,jump]
    ring

theorem perspective_right (hg : Generator f) {a : ℝ} (ha : 0 < a) (v m : ℝ) :
    Tendsto (fun t => (perspective f a v m t - f a)/t) (𝓝[>] 0)
      (𝓝 (m*f a + directional f a (a*(v-m)))) := by
  have he : (fun t => (perspective f a v m t - f a)/t) =ᶠ[𝓝[>] 0]
      (fun t => m*f a + a*(v-m)*slope f a (ratio a v m t)) := by
    filter_upwards [self_mem_nhdsWithin,pos_linear m] with t ht hm
    exact perspective_slope f ht hm
  rw [tendsto_congr' he,directional]
  apply Tendsto.const_add
  rcases lt_trichotomy 0 (a*(v-m)) with h|h|h
  · rw [if_pos h]
    exact ((right_slope hg.1 (Ioi_mem_nhds ha)).comp (ratio_right h)).const_mul _
  · simp [← h]
  · rw [if_neg h.not_gt]
    exact ((left_slope hg.1 (Ioi_mem_nhds ha)).comp (ratio_left h)).const_mul _

theorem perspective_jump (hg : Generator f) {a : ℝ} (ha : 0 < a) (v m : ℝ) :
    Tendsto (excess (perspective f a v m)) (𝓝[>] 0) (𝓝 (|a*(v-m)| * jump f a)) := by
  have hp := (perspective_right hg ha v m).add (perspective_right hg ha (-v) (-m))
  rw [show a*(-v - -m) = -(a*(v-m)) by ring] at hp
  have e : m*f a + directional f a (a*(v-m)) +
      (-m*f a + directional f a (-(a*(v-m)))) = |a*(v-m)| * jump f a := by
    rw [← directional_pair]
    ring
  rw [e] at hp
  apply hp.congr
  intro t
  simp [excess,perspective]
  ring

open Lean in
run_cmd do
  for n in #[``directional, ``directional_pair, ``perspective_right, ``perspective_jump] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
