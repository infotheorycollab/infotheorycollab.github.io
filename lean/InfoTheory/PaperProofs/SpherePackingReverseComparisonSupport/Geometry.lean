import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.CapLimit
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Fubini

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric

variable {m : ℕ} [NeZero m] {t a : ℝ}

def capSet (m : ℕ) (t : ℝ) : Set (ℝ × E m) :=
  {p | t < p.1 ∧ p.1^2 + ‖p.2‖^2 < 1}

def luneSet (m : ℕ) (a R : ℝ) : Set (ℝ × E m) :=
  {p | p.1^2 + ‖p.2‖^2 < 1 ∧ R^2 < (1+2*a*p.1)^2 + (2*a)^2*‖p.2‖^2}

theorem cap_volume (ht' : t < 1) :
    volume.real (capSet m t) / v (m+1) = cap (m+1) t := by
  have hs : MeasurableSet (capSet m t) := by unfold capSet; measurability
  have hb : ∀ p ∈ capSet m t, p.1 ∈ Set.Ioc t 1 ∧ ‖p.2‖ ≤ 1 := by
    rintro p ⟨h₁,h₂⟩
    exact ⟨⟨h₁, by nlinarith [sq_nonneg ‖p.2‖]⟩, by nlinarith [sq_nonneg p.1]⟩
  have hf : ∀ x ∈ Set.Ioc t 1, volume.real (Prod.mk x ⁻¹' capSet m t) = slice m x * v m := by
    intro x hx
    have he : Prod.mk x ⁻¹' capSet m t = {z : E m | ‖z‖^2 < 1-x^2} := by
      ext z
      simp only [capSet, Set.mem_preimage, Set.mem_ofPred_eq, hx.1, true_and]
      constructor <;> intro h <;> linarith
    rw [he, sublevel, slice]
  rw [fubini_slice ht'.le hs hb hf, intervalIntegral.integral_mul_const, cap, Nat.add_sub_cancel]
  ring

theorem lune_slice (ht : 0 ≤ t) (ha : 0 < a) (x : ℝ) (hx : t < x) :
    volume.real (Prod.mk x ⁻¹' luneSet m a (radius a t)) =
    (slice m x - innerSlice m t (1/(2*a)) x) * v m := by
  let A := {z : E m | ‖z‖^2 < 1-x^2}
  let C := {z : E m | ‖z‖^2 ≤ 1-x^2-2*(1/(2*a))*(x-t)}
  have hc : C ⊆ A := by
    intro z hz
    change ‖z‖^2 ≤ 1-x^2-2*(1/(2*a))*(x-t) at hz
    change ‖z‖^2 < 1-x^2
    exact lt_of_le_of_lt hz (sub_lt_self _ (by have := sub_pos.mpr hx; positivity))
  have hf : volume A ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono ?_) (show volume (closedBall (0 : E m) 1) < ⊤ from measure_closedBall_lt_top)
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    change ‖z‖^2 < 1-x^2 at hz
    nlinarith [sq_nonneg x]
  have he : Prod.mk x ⁻¹' luneSet m a (radius a t) = A \ C := by
    ext z
    simp only [luneSet, Set.mem_preimage, Set.mem_ofPred_eq, radius, sq_sqrt (by positivity :
      0 ≤ 1+4*a^2+4*a*t), A, C, Set.mem_sdiff, not_le]
    apply and_congr
    · constructor <;> intro h <;> linarith
    · field_simp
      constructor <;> intro h <;> nlinarith
  rw [he, measureReal_sdiff hc (by unfold C; measurability) hf, sub_mul]
  unfold A C slice innerSlice
  rw [sublevel, sublevel_closed]

theorem lune_volume (ht : 0 ≤ t) (ht' : t < 1) (ha : 0 < a) :
    volume.real (luneSet m a (radius a t)) / v (m+1) = slicedLune m t a := by
  have hs : MeasurableSet (luneSet m a (radius a t)) := by unfold luneSet; measurability
  have hb : ∀ p ∈ luneSet m a (radius a t), p.1 ∈ Set.Ioc t 1 ∧ ‖p.2‖ ≤ 1 := by
    rintro p ⟨h₁,h₂⟩
    rw [radius, sq_sqrt (by positivity)] at h₂
    refine ⟨⟨?_, by nlinarith [sq_nonneg ‖p.2‖]⟩, by nlinarith [sq_nonneg p.1]⟩
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn ha.le, mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos ha)]
  have hc : Continuous (innerSlice m t (1/(2*a))) := by unfold innerSlice; fun_prop
  rw [fubini_slice ht'.le hs hb (f:=fun x => (slice m x-innerSlice m t (1/(2*a)) x)*v m)
    (fun x hx => lune_slice ht ha x hx.1), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub ((slice_cont m).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    slicedLune, body, missing]
  ring

open Lean in
run_cmd do
  for result in [``cap_volume, ``lune_slice, ``lune_volume] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
