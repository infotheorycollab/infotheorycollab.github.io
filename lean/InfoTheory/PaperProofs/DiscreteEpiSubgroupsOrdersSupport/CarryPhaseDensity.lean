import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TreeCarry
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Endpoint control of the carry phase densities

A uniform polynomial lower bound on the Irwin–Hall density supplies an
integrable logarithmic envelope for the likelihood ratios of carry phases.
-/

open MeasureTheory Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

theorem irwinHallPDF_lower_interior (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) (k + 1 : ℝ) →
      c * (min x ((k + 1 : ℝ) - x)) ^ k ≤ irwinHallPDF (k + 1) x := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    simp only [Nat.cast_zero, zero_add] at hx
    simp [irwinHallPDF, hx.1.le, hx.2]
  | succ k ih =>
    obtain ⟨c, hc, hlow⟩ := ih
    let N : ℝ := (k : ℝ) + 2
    have hN : 2 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hN₁ : 1 ≤ N := by linarith
    have hN₀ : 0 < N := by linarith
    refine ⟨c / (4 ^ k * N), div_pos hc (mul_pos (by positivity) hN₀), ?_⟩
    intro x hx
    have hN_eq : (↑(k + 1) : ℝ) + 1 = N := by
      push_cast
      dsimp only [N]
      ring
    have hx' : x ∈ Set.Ioo (0 : ℝ) N := hN_eq ▸ hx
    let d := min x (N - x)
    have hd : 0 < d := lt_min hx'.1 (sub_pos.mpr hx'.2)
    have hdx : d ≤ x := min_le_left _ _
    have hdy : d ≤ N - x := min_le_right _ _
    let a := (x - d / 2) / N
    let b := (x + d / 2) / N
    have ha : 0 ≤ a := div_nonneg (by linarith) hN₀.le
    have hb : b ≤ 1 := (div_le_one hN₀).mpr (by linarith)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hN₀.le
    have hi (u : ℝ) (hu : u ∈ Set.Ioc a b) :
        d / 4 ≤ x - u ∧ d / 4 ≤ N - 1 - (x - u) := by
      have hl : x - d / 2 ≤ u * N := (div_le_iff₀ hN₀).mp hu.1.le
      have hr : u * N ≤ x + d / 2 := (le_div_iff₀ hN₀).mp hu.2
      constructor
      · apply (le_of_mul_le_mul_right _ hN₀)
        nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hdx) (sub_nonneg.mpr hN₁),
          mul_nonneg (sub_nonneg.mpr hN) hd.le]
      · apply (le_of_mul_le_mul_right _ hN₀)
        nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hdy) (sub_nonneg.mpr hN₁),
          mul_nonneg (sub_nonneg.mpr hN) hd.le]
    have hpow (u : ℝ) (hu : u ∈ Set.Ioc a b) :
        c * (d / 4) ^ k ≤ irwinHallPDF (k + 1) (x - u) := by
      obtain ⟨h₁, h₂⟩ := hi u hu
      have he : (k + 1 : ℝ) = N - 1 := by dsimp only [N]; ring
      have hux : x - u ∈ Set.Ioo (0 : ℝ) (k + 1 : ℝ) :=
        ⟨by linarith, by rw [he]; linarith⟩
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hc.le)
        (hlow _ hux)
      exact le_min h₁ (he.symm ▸ h₂)
    have hwidth : b - a = d / N := by
      dsimp only [a, b]
      rw [← sub_div]
      congr 1
      ring
    have hint : Integrable (fun u : ℝ => irwinHallPDF (k + 1) (x - u)) volume :=
      (irwinHallPDF_integrable (k + 1)).comp_sub_left x
    have hconst : IntegrableOn (fun _ : ℝ => c * (d / 4) ^ k) (Set.Ioc a b) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hm : (∫ _ in Set.Ioc a b, c * (d / 4) ^ k) ≤
        ∫ u in Set.Ioc (0 : ℝ) 1, irwinHallPDF (k + 1) (x - u) :=
      (setIntegral_mono_on hconst hint.integrableOn measurableSet_Ioc hpow).trans
        (setIntegral_mono_set hint.integrableOn
          (Eventually.of_forall fun u => irwinHallPDF_nonneg _ _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc ha hb)))
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, hwidth, smul_eq_mul,
      ← intervalIntegral.integral_of_le zero_le_one] at hm
    have hbalance : (d / N) * (c * (d / 4) ^ k) = (c / (4 ^ k * N)) * d ^ (k + 1) := by
      rw [div_pow, pow_succ]
      field_simp
    rw [hbalance] at hm
    rw [hN_eq]
    exact hm

/-- On the interior of the phase interval, one polynomial lower bound works for
every possible carry value. -/
theorem carryPhase_weight_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ g ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin (k + 1),
      c * (g * (1 - g)) ^ k ≤ irwinHallPDF (k + 1) ((j : ℝ) + g) := by
  obtain ⟨c, hc, hlow⟩ := irwinHallPDF_lower_interior k
  refine ⟨min c 1, lt_min hc zero_lt_one, min_le_right _ _, ?_⟩
  intro g hg j
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg j.1
  have hj₁ : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
  have hprod : 0 ≤ g * (1 - g) := mul_nonneg hg.1.le (sub_nonneg.mpr hg.2.le)
  have hg₁ : g * (1 - g) ≤ g := by nlinarith only [sq_nonneg g]
  have hg₂ : g * (1 - g) ≤ 1 - g := by nlinarith only [sq_nonneg (1 - g)]
  have hdom : g * (1 - g) ≤ min ((j : ℝ) + g) ((k + 1 : ℝ) - ((j : ℝ) + g)) :=
    le_min (by linarith) (by linarith)
  have hx : (j : ℝ) + g ∈ Set.Ioo (0 : ℝ) (k + 1 : ℝ) := ⟨by linarith [hg.1], by linarith [hg.2]⟩
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hprod _)) ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod hdom k) hc.le).trans (hlow _ hx)

run_cmd do
  for result in #[``irwinHallPDF_lower_interior, ``carryPhase_weight_lower] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
