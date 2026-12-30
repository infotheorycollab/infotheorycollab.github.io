import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The deterministic summation step of Theorem 1 for both channels. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Finset
noncomputable section

/-- The comparison starts at lag zero, retaining the endpoint cost F(1).
No smoothness of F is needed. -/
theorem profile_sum {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (F : ℝ → ℝ)
    (h0 : F 0 = 0) (hm : MonotoneOn F (Set.Icc 0 1)) :
    (∫ x in (0:ℝ)..2*s, F (max (1-2*d*x) 0)) - F 1 ≤
      ∑ j ∈ range ⌊2*s⌋₊, F (max (1-2*d*(j+1:ℝ)) 0) := by
  let K := ⌊2*s⌋₊
  let b := fun x : ℝ => max (1-2*d*x) 0
  let g := fun x => F (b x)
  have hb (x : ℝ) (hx : 0 ≤ x) : b x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) zero_le_one⟩
  have hg : AntitoneOn g (Set.Icc 0 (0 + ↑(K+1:ℕ))) := by
    intro x hx y hy hxy
    exact hm (hb _ hy.1) (hb _ hx.1)
      (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (by positivity)) _) le_rfl)
  have he : 2*s ≤ (0:ℝ) + ↑(K+1:ℕ) := by
    rw [zero_add, Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hi : IntervalIntegrable g volume 0 (0 + ↑(K+1:ℕ)) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by positivity)]
    exact hg
  have hl : (∫ x in (0:ℝ)..2*s, g x) ≤ ∫ x in (0:ℝ)..0 + ↑(K+1:ℕ), g x := by
    apply intervalIntegral.integral_mono_interval le_rfl (by positivity) he _ hi
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ fun x hx => h0.symm.trans_le (hm ⟨le_rfl, zero_le_one⟩
      (hb _ hx.1.le) (hb _ hx.1.le).1)
  have h := hl.trans hg.integral_le_sum
  rw [sum_range_succ'] at h
  have hz : g 0 = F 1 := by simp [g,b]
  simp only [zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_zero, hz] at h
  exact sub_le_iff_le_add.mpr h

/-- Clipping the affine profile at zero converts the integral to a tail
integral of F. The zero-defect branch retains the entire constant profile. -/
theorem profile_integral {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (F : ℝ → ℝ)
    (h0 : F 0 = 0) (hm : MonotoneOn F (Set.Icc 0 1)) :
    (∫ x in (0:ℝ)..2*s, F (max (1-2*d*x) 0)) =
      if d = 0 then 2*s*F 1 else
        (2*d)⁻¹ * ∫ u in max (1-4*(s*d)) 0..1, F u := by
  by_cases hz : d = 0
  · simp [hz, intervalIntegral.integral_const, smul_eq_mul]
  rw [ite_eq_right hz]
  let G := fun u : ℝ => F (max u 0)
  have hG : MonotoneOn G (Set.Iic 1) := by
    intro x hx y hy hxy
    exact hm ⟨le_max_right _ _, max_le hx zero_le_one⟩
      ⟨le_max_right _ _, max_le hy zero_le_one⟩ (max_le_max hxy le_rfl)
  have hi {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : IntervalIntegrable G volume a b := by
    apply MonotoneOn.intervalIntegrable
    exact hG.mono fun _ hx => hx.2.trans (max_le ha hb)
  change (∫ x in (0:ℝ)..2*s, G (1-2*d*x)) = _
  rw [intervalIntegral.integral_comp_sub_mul G (mul_ne_zero two_ne_zero hz) 1,
    mul_zero, sub_zero, smul_eq_mul, show 1-2*d*(2*s) = 1-4*(s*d) by ring]
  congr 1
  let a := 1-4*(s*d)
  have ha : a ≤ 1 := sub_le_self _ (by positivity)
  have hb : max a 0 ≤ 1 := max_le ha zero_le_one
  have hl : (∫ x in a..max a 0, G x) = 0 := by
    rcases le_total 0 a with hp|hn
    · rw [max_eq_left hp, intervalIntegral.integral_same]
    rw [max_eq_right hn]
    calc
      _ = ∫ _x in a..(0:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hn]
        intro x hx
        exact (congrArg F (max_eq_right hx.2)).trans h0
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi ha hb) (hi hb le_rfl), hl, zero_add]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hb]
  intro x hx
  exact congrArg F (max_eq_left ((le_max_right a 0).trans hx.1))

theorem profile_sum_correlations {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (F : ℝ → ℝ)
    (h0 : F 0 = 0) (h1 : F 1 ≤ 1) (hm : MonotoneOn F (Set.Icc 0 1))
    (r : ℕ → ℝ) (hr : ∀ k, 1-2*d*k ≤ r k) (hu : ∀ k, r k ≤ 1) (hn : ∀ k, 0 ≤ F (r k)) :
    (if d = 0 then 2*s*F 1 else (2*d)⁻¹ * ∫ u in max (1-4*(s*d)) 0..1, F u) - 1 ≤
      ∑ j ∈ range ⌊2*s⌋₊, F (r (j+1)) := by
  rw [← profile_integral hs hd F h0 hm]
  refine (sub_le_sub_left h1 _).trans ((profile_sum hs hd F h0 hm).trans ?_)
  refine sum_le_sum fun j _ => ?_
  have h := hr (j+1)
  rw [Nat.cast_succ] at h
  by_cases hp : 0 ≤ 1-2*d*(j+1:ℝ)
  · rw [max_eq_left hp]
    exact hm ⟨hp, h.trans (hu _)⟩ ⟨hp.trans h, hu _⟩ h
  · rw [max_eq_right (le_of_not_ge hp), h0]
    exact hn _

end
run_cmd do
  for result in #[``profile_sum, ``profile_integral, ``profile_sum_correlations] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
