import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBranchSqrt
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveUnitRoot

/-! A unit fixed point of a holomorphic quadratic family is holomorphic
where the coefficient norm bound is strict. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set Topology

private lemma quadratic_unit_fixed_point_simple {a b c y : ℂ}
    (hbound : ‖a‖ + ‖b‖ + ‖c‖ < 1) (hy : ‖y‖ < 1)
    (hroot : a * y ^ 2 + b * y + c = y) :
    2 * a * y + b - 1 ≠ 0 := by
  have hmajor : ‖y‖ ≤ ‖a‖ * ‖y‖ ^ 2 + ‖b‖ * ‖y‖ + ‖c‖ := by
    calc
      ‖y‖ = ‖a * y ^ 2 + b * y + c‖ := congrArg norm hroot.symm
      _ ≤ ‖a * y ^ 2 + b * y‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖a * y ^ 2‖ + ‖b * y‖ + ‖c‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_mul, norm_pow, norm_mul]
  have hslope : ‖a‖ * (1 + ‖y‖) + ‖b‖ < 1 := by
    by_contra! hs
    have hp := mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hs)
    nlinarith
  have hsmall : ‖2 * a * y + b‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hy.le)]
  intro hz
  rw [sub_eq_zero.mp hz, norm_one] at hsmall
  exact (lt_irrefl _) hsmall

/-- A locally selected unit-disk fixed point is holomorphic at the
parameter whenever the coefficients are and their norm sum is strict. -/
theorem differentiableAt_quadratic_unit_fixed_point {a b c f : ℂ → ℂ} {x : ℂ}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hc : DifferentiableAt ℂ c x)
    (hbound : ∀ᶠ z in 𝓝 x, ‖a z‖ + ‖b z‖ + ‖c z‖ < 1)
    (hroot : ∀ᶠ z in 𝓝 x, ‖f z‖ < 1 ∧ a z * (f z) ^ 2 + b z * f z + c z = f z) :
    DifferentiableAt ℂ f x := by
  let y := f x
  let B : ℂ → ℂ := fun z => 2 * a z * y + b z - 1
  let C : ℂ → ℂ := fun z => a z * y ^ 2 + b z * y + c z - y
  let D : ℂ → ℂ := fun z => B z ^ 2 - 4 * a z * C z
  let arg : ℂ → ℂ := fun z => 1 - D z / (B x) ^ 2
  let V : ℂ → ℂ := fun z => B x * outerBranchSqrt 1 (arg z)
  let T : ℂ → ℂ := fun z => (-2 * C z) / (B z + V z)
  let Y : ℂ → ℂ := fun z => y + T z
  have hy := hroot.self_of_nhds
  have hBx : B x ≠ 0 := quadratic_unit_fixed_point_simple hbound.self_of_nhds hy.1 hy.2
  have hCx : C x = 0 := sub_eq_zero.mpr hy.2
  have hargx : arg x = 0 := by dsimp only [arg, D]; simp [hCx, pow_ne_zero _ hBx]
  have hVx : V x = B x := by simp [V, hargx, outerBranchSqrt]
  have hdenx : B x + V x ≠ 0 := by
    rw [hVx, ← two_mul]
    exact mul_ne_zero (by norm_num) hBx
  have hYx : Y x = y := by simp [Y, T, hCx]
  have hB : DifferentiableAt ℂ B x := by dsimp only [B]; fun_prop
  have hC : DifferentiableAt ℂ C x := by dsimp only [C]; fun_prop
  have hD : DifferentiableAt ℂ D x := by dsimp only [D]; fun_prop
  have harg : DifferentiableAt ℂ arg x := by dsimp only [arg]; fun_prop
  have hV : DifferentiableAt ℂ V x := by
    have hh := outerBranchSqrt_holomorphic (show 0 < (1 : ℝ) by norm_num)
      (arg x) (by simp [hargx])
    have hopen : IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)} := isOpen_lt continuous_norm continuous_const
    have hd := hh.differentiableAt (hopen.mem_nhds (by simp [hargx]))
    exact (hd.comp x harg).const_mul _
  have hden := hB.add hV
  have hT : DifferentiableAt ℂ T x := (hC.const_mul _).div hden hdenx
  have hY : DifferentiableAt ℂ Y x := hT.const_add _
  have hYunit : ∀ᶠ z in 𝓝 x, ‖Y z‖ < 1 :=
    hY.continuousAt.norm.eventually_lt continuousAt_const (by rw [hYx]; exact hy.1)
  refine hY.congr_of_eventuallyEq ?_
  filter_upwards [hbound, hroot, hden.continuousAt.eventually_ne hdenx, hYunit]
    with z hnorm hzf hdenz hzu
  change B z + V z ≠ 0 at hdenz
  have hVs : V z ^ 2 = D z := by
    dsimp only [V]
    rw [mul_pow, outerBranchSqrt_sq]
    dsimp only [arg]
    push_cast
    field_simp [hBx] <;> ring
  have hTprod : (B z + V z) * T z = -2 * C z := by
    dsimp only [T]
    rw [mul_comm, div_mul_cancel₀ _ hdenz]
  have hTroot : a z * (T z) ^ 2 + B z * T z + C z = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hdenz)
    calc
      (B z + V z) ^ 2 * (a z * (T z) ^ 2 + B z * T z + C z) =
          a z * ((B z + V z) * T z) ^ 2 +
            B z * (B z + V z) * ((B z + V z) * T z) + C z * (B z + V z) ^ 2 := by ring
      _ = C z * (V z ^ 2 - D z) := by rw [hTprod]; dsimp only [D]; ring
      _ = 0 := by rw [hVs, sub_self, mul_zero]
  have hYroot : a z * (Y z) ^ 2 + b z * Y z + c z = Y z := by
    dsimp only [Y]
    dsimp only [B, C] at hTroot
    linear_combination hTroot
  obtain ⟨w, _, huniq⟩ := quadratic_unique_unit_fixed_point (a z) (b z) (c z) hnorm
  exact (huniq _ hzf).trans (huniq _ ⟨hzu, hYroot⟩).symm

open Lean Elab Command in
run_cmd do
  let n := ``differentiableAt_quadratic_unit_fixed_point
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
