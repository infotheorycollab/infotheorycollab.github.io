import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDualSqrt
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveClearedY
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The holomorphic sheets of the cleared dual kernel away from its cut
and its exceptional leading-coefficient zeros. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Set Filter Topology

variable {P : Params3}

def dualKernelSheetDomain (P : Params3) (law : ArrivalLaw) (a b : ℝ) : Set ℂ :=
  ({z : ℂ | ‖z‖ < P.xEq law} \ realBranchCut a b) ∩ {z : ℂ | P.kernelYA law z ≠ 0}

private lemma quadratic_root_of_square_discriminant {A B C v : ℂ} (hA : A ≠ 0)
    (hv : v ^ 2 = B ^ 2 - 4 * A * C) :
    let t := (-B + v) / (2 * A)
    A * t ^ 2 + B * t + C = 0 := by
  let t := (-B + v) / (2 * A)
  change A * t ^ 2 + B * t + C = 0
  have hden : 2 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  have ht : 2 * A * t = -B + v := by
    dsimp only [t]
    rw [mul_comm, div_mul_cancel₀ _ hden]
  have hmul : 4 * A * (A * t ^ 2 + B * t + C) = 0 := by
    linear_combination (2 * A * t + B + v) * ht + hv
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hA)

/-- The two quadratic formulas give single-valued holomorphic solutions of
the cleared kernel away from the inner cut and leading-coefficient zeros. -/
theorem lemma1_dual_holomorphic_sheets (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
      (∀ x ∈ Ioc 0 (1 : ℝ), P.swap23.discX law x = 0 ↔ x = a ∨ x = b) ∧
      ∃ yplus yminus : ℂ → ℂ,
        DifferentiableOn ℂ yplus (P.dualKernelSheetDomain law a b) ∧
        DifferentiableOn ℂ yminus (P.dualKernelSheetDomain law a b) ∧
        ∀ x ∈ P.dualKernelSheetDomain law a b,
          P.kernelYA law x * (yplus x) ^ 2 + P.kernelYB law x * yplus x + P.kernelYC law x = 0 ∧
          P.kernelYA law x * (yminus x) ^ 2 + P.kernelYB law x * yminus x + P.kernelYC law x = 0 := by
  obtain ⟨a, b, ha, hab, hb, hzeros, F, hdiffF, hFs⟩ :=
    lemma1_dual_discriminant_holomorphic_sqrt hB1 law
  let D := P.dualKernelSheetDomain law a b
  let A := P.kernelYA law
  let B := P.kernelYB law
  let yp : ℂ → ℂ := fun x => (-B x + F x) / (2 * A x)
  let ym : ℂ → ℂ := fun x => (-B x + (-F x)) / (2 * A x)
  have hA : DifferentiableOn ℂ A D := (Polynomial.differentiable _).differentiableOn
  have hB : DifferentiableOn ℂ B D := (Polynomial.differentiable _).differentiableOn
  have hF : DifferentiableOn ℂ F D := hdiffF.mono fun _ hx => hx.1
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (2 : ℂ)) D := differentiableOn_const _
  have hden : DifferentiableOn ℂ (fun x => 2 * A x) D := hc.mul hA
  have hne (x : ℂ) (hx : x ∈ D) : 2 * A x ≠ 0 := mul_ne_zero (by norm_num) hx.2
  refine ⟨a, b, ha, hab, hb, hzeros, yp, ym,
    (hB.neg.add hF).div hden hne, (hB.neg.add hF.neg).div hden hne, ?_⟩
  intro x hx
  have hs := (hFs x hx.1).trans (kernelY_poly_discriminant_eval hB1 law x)
  exact ⟨quadratic_root_of_square_discriminant hx.2 hs,
    quadratic_root_of_square_discriminant hx.2 (by simpa only [neg_sq] using hs)⟩

private lemma rationalized_quadratic_root {A B C v : ℂ} (hBV : B + v ≠ 0)
    (hv : v ^ 2 = B ^ 2 - 4 * A * C) :
    let t := (-2 * C) / (B + v)
    A * t ^ 2 + B * t + C = 0 := by
  let d := B + v
  let t := (-2 * C) / d
  change A * t ^ 2 + B * t + C = 0
  have ht : d * t = -2 * C := by
    dsimp only [t]
    rw [mul_comm, div_mul_cancel₀ _ hBV]
  have hmul : d ^ 2 * (A * t ^ 2 + B * t + C) = 0 := by
    calc
      _ = A * (d * t) ^ 2 + B * d * (d * t) + C * d ^ 2 := by ring
      _ = C * (v ^ 2 - B ^ 2 + 4 * A * C) := by
        rw [ht]
        dsimp only [d]
        ring
      _ = 0 := by rw [hv]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hBV)

/-- At a leading-coefficient zero outside the paired cut, a nonzero
linear coefficient gives a holomorphic sheet through the finite linear root. -/
theorem lemma1_dual_holomorphic_at_linear_point (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
      (∀ x ∈ Ioc 0 (1 : ℝ), P.swap23.discX law x = 0 ↔ x = a ∨ x = b) ∧
      ∀ x₀ ∈ ({z : ℂ | ‖z‖ < P.xEq law} \ realBranchCut a b),
        P.kernelYA law x₀ = 0 → P.kernelYB law x₀ ≠ 0 →
        ∃ S ∈ 𝓝 x₀, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f S ∧
          f x₀ = -P.kernelYC law x₀ / P.kernelYB law x₀ ∧
          ∀ x ∈ S, P.kernelYA law x * f x ^ 2 + P.kernelYB law x * f x + P.kernelYC law x = 0 := by
  obtain ⟨a, b, ha, hab, hb, hzeros, F, hF, hFs⟩ :=
    lemma1_dual_discriminant_holomorphic_sqrt hB1 law
  refine ⟨a, b, ha, hab, hb, hzeros, ?_⟩
  intro x₀ hx₀ hAl hBl
  let D : Set ℂ := {z : ℂ | ‖z‖ < P.xEq law} \ realBranchCut a b
  let A := P.kernelYA law
  let B := P.kernelYB law
  let C := P.kernelYC law
  have hclosed : IsClosed (realBranchCut a b) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hopen : IsOpen D := (isOpen_lt continuous_norm continuous_const).sdiff hclosed
  let v : ℂ → ℂ := if B x₀ + F x₀ ≠ 0 then F else fun x => -F x
  have hv : DifferentiableOn ℂ v D := by
    by_cases h : B x₀ + F x₀ ≠ 0
    · dsimp only [v]
      rw [ite_eq_left h]
      exact hF
    · dsimp only [v]
      rw [ite_eq_right h]
      exact hF.neg
  have hv_sq (x : ℂ) (hx : x ∈ D) : v x ^ 2 = B x ^ 2 - 4 * A x * C x := by
    have hs := (hFs x hx).trans (kernelY_poly_discriminant_eval hB1 law x)
    by_cases h : B x₀ + F x₀ ≠ 0
    · dsimp only [v]
      rw [ite_eq_left h]
      exact hs
    · dsimp only [v]
      rw [ite_eq_right h]
      simpa only [neg_sq] using hs
  have hne : B x₀ + v x₀ ≠ 0 := by
    by_cases h : B x₀ + F x₀ ≠ 0
    · dsimp only [v]
      rwa [ite_eq_left h]
    · have he : B x₀ + F x₀ = 0 := not_ne_iff.mp h
      have he' : F x₀ = -B x₀ := by linear_combination he
      dsimp only [v]
      rw [ite_eq_right h, he']
      intro ht
      apply hBl
      have h2 : 2 * B x₀ = 0 := by linear_combination ht
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hB : DifferentiableOn ℂ B D := (Polynomial.differentiable _).differentiableOn
  have hC : DifferentiableOn ℂ C D := (Polynomial.differentiable _).differentiableOn
  let S : Set ℂ := D ∩ {x | B x + v x ≠ 0}
  have hDnhds : D ∈ 𝓝 x₀ := hopen.mem_nhds hx₀
  have hcont := ((hB.add hv).differentiableAt hDnhds).continuousAt
  have hS : S ∈ 𝓝 x₀ := inter_mem hDnhds (hcont.eventually_ne hne)
  let f : ℂ → ℂ := fun x => (-2 * C x) / (B x + v x)
  have hconst : DifferentiableOn ℂ (fun _ : ℂ => (-2 : ℂ)) D := differentiableOn_const _
  have hdiff : DifferentiableOn ℂ f S :=
    ((hconst.mul hC).mono inter_subset_left).div ((hB.add hv).mono inter_subset_left)
      (fun _ hx => hx.2)
  have hker (x : ℂ) (hx : x ∈ S) :
      A x * f x ^ 2 + B x * f x + C x = 0 :=
    rationalized_quadratic_root hx.2 (hv_sq x hx.1)
  refine ⟨S, hS, f, hdiff, ?_, hker⟩
  have hb0 := hker x₀ ⟨hx₀, hne⟩
  change A x₀ = 0 at hAl
  rw [hAl, zero_mul, zero_add] at hb0
  apply (eq_div_iff hBl).mpr
  linear_combination hb0

end

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_dual_holomorphic_sheets, ``lemma1_dual_holomorphic_at_linear_point] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
