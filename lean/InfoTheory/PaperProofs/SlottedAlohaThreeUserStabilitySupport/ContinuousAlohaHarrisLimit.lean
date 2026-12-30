import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarrisStep
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPoissonLimit
import Mathlib.Algebra.Module.LinearMap.End
import Lean.Util.CollectAxioms

/-! Harris association for the actual Poisson mixture of iterated finite
marks, obtained by letting the Euler approximation mesh tend to zero. -/

open Filter Finset
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def markedExpectationLinear {X Z : Type*} [Fintype Z] (w : Z → ℝ) (u : X → Z → X) :
    Module.End ℝ (X → ℝ) where
  toFun := harrisMarkStep w u
  map_add' f g := by
    funext x
    simp [harrisMarkStep, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [harrisMarkStep, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring

/-- The n Euler ticks give the binomial mixture of k actual marks. -/
theorem harris_euler_iterate_binomial {X Z : Type*} [Fintype Z]
    (w : Z → ℝ) (u : X → Z → X) (r : ℝ) (n : ℕ) (f : X → ℝ) (x : X) :
    (harrisEulerStep w u (r / n))^[n] f x =
      ∑' k, harrisEulerWeight r n k * (harrisMarkStep w u)^[k] f x := by
  let E := X → ℝ
  let K := markedExpectationLinear w u
  let h := r / (n : ℝ)
  let S : Module.End ℝ E := (1 - h) • (1 : Module.End ℝ E)
  let T : Module.End ℝ E := h • K
  have hcomm : Commute T S := by
    show T * S = S * T
    simp [S]
  have hEuler : ⇑(T + S) = harrisEulerStep w u (r / n) := by
    funext f x
    change h * harrisMarkStep w u f x + (1 - h) * f x =
      (1 - h) * f x + h * harrisMarkStep w u f x
    exact add_comm _ _
  rw [← hEuler, ← pow_apply_eq_iterate, hcomm.add_pow]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  rw [tsum_eq_sum (s := range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [T, S, smul_pow, one_pow, mul_apply_eq_comp, natCast_apply_eq_smul,
      ← Nat.cast_smul_eq_nsmul ℝ, one_apply_eq_self, LinearMap.smul_apply, map_smul,
      pow_apply_eq_iterate]
    change (n.choose k : ℝ) * ((1 - h) ^ (n - k) * (h ^ k * (harrisMarkStep w u)^[k] f x)) =
      harrisEulerWeight r n k * (harrisMarkStep w u)^[k] f x
    dsimp only [harrisEulerWeight, h]
    ring
  · intro k hk
    have hnk : n < k := by
      have := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
      omega
    simp [harrisEulerWeight, Nat.choose_eq_zero_of_lt hnk]

private theorem marked_iterate_bounds {X Z : Type*} [Fintype Z]
    (w : Z → ℝ) (u : X → Z → X) (hw : ∀ z, 0 ≤ w z) (hw₁ : ∑ z, w z = 1)
    (f : X → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) (k : ℕ) (x : X) :
    |(harrisMarkStep w u)^[k] f x| ≤ C := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold harrisMarkStep
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z, w z * C := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_of_nonneg (hw z)]
        exact mul_le_mul_of_nonneg_left (ih _) (hw z)
      _ = _ := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- The Poisson mixture of iterated comparable, order-preserving finite
marks has nonnegative covariance for bounded increasing tests. -/
theorem harris_poisson_mark_covariance {X Z : Type*} [Preorder X] [Fintype Z]
    (w : Z → ℝ) (u : X → Z → X) (hw : ∀ z, 0 ≤ w z) (hw₁ : ∑ z, w z = 1)
    (hmono : ∀ z, Monotone fun x => u x z) (hcomp : ∀ x z, x ≤ u x z ∨ u x z ≤ x)
    (r : ℝ) (hr : 0 ≤ r) (f g : X → ℝ) (hf : Monotone f) (hg : Monotone g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfB : ∀ x, |f x| ≤ C) (hgB : ∀ x, |g x| ≤ D) (x : X) :
    let M (F : X → ℝ) := ∑' k, harrisPoissonWeight r k * (harrisMarkStep w u)^[k] F x
    M f * M g ≤ M (fun y => f y * g y) := by
  intro M
  let E (F : X → ℝ) (n : ℕ) := (harrisEulerStep w u (r / n))^[n] F x
  have hlim (F : X → ℝ) (B : ℝ) (hB : 0 ≤ B) (hFB : ∀ y, |F y| ≤ B) :
      Tendsto (E F) atTop (𝓝 (M F)) := by
    simp_rw [E, harris_euler_iterate_binomial]
    exact harris_euler_weighted_expectation_limit r hr _ hB
      (fun k => marked_iterate_bounds w u hw hw₁ F hFB k x)
  have hfgB (y : X) : |f y * g y| ≤ C * D := by
    rw [abs_mul]
    exact mul_le_mul (hfB y) (hgB y) (abs_nonneg _) hC
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => (n : ℝ) * (4 * C * D * (r / n) ^ 2)) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := 4 * C * D * r ^ 2)).div_atTop hnat).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp [hn₀]
  have hl := ((hlim f C hC hfB).mul (hlim g D hD hgB)).sub herr
  rw [sub_zero] at hl
  refine le_of_tendsto_of_tendsto hl (hlim _ _ (mul_nonneg hC hD) hfgB) ?_
  filter_upwards [eventually_ge_atTop 1, hnat.eventually (eventually_ge_atTop r)] with n hn hnr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  exact harris_euler_iterate_covariance w u hw hw₁ hmono hcomp _ (div_nonneg hr hnpos.le)
    ((div_le_one hnpos).mpr hnr) n f g hf hg (fun y => abs_le.mp (hfB y)) (fun y => abs_le.mp (hgB y)) x

open Lean Elab Command in
run_cmd do
  for n in [``harris_euler_iterate_binomial, ``harris_poisson_mark_covariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
