import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierQuadratic
import Lean.Util.CollectAxioms

/-! Polynomial inequalities for the symmetric Poisson comparison. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable def poissonBarrierNumerator (lam s gamma u : ℝ) : ℝ :=
  lam*(1+s*u)*(1+u)-(2*gamma*(1+u)-gamma^2)*(lam-s*(1-lam)*u)

noncomputable def poissonBarrierDenominator (p lam s gamma u : ℝ) : ℝ :=
  (1+u)*((s-lam)+s*(1-lam)*u)+(2*p-1)*(1+u-gamma)*(lam-s*(1-lam)*u)

theorem poisson_barrier_denominator_pos {p lam s gamma u : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hl : 0 < lam) (hls : lam < s) (hsp : s ≤ p)
    (hl₁ : lam < 1) (hg₀ : 0 ≤ gamma) (hg₁ : gamma < 1) (hu : 0 ≤ u)
    (he : s*(1-lam)*(1-gamma)^2 =
      (s-lam)+(2*p-1)*(1-gamma)*lam) :
    0 < poissonBarrierDenominator p lam s gamma u := by
  let a := s*(1-lam)
  let c := 2*p-1
  have ha : 0 < a := mul_pos (hl.trans hls) (sub_pos.mpr hl₁)
  have h₀ : 0 < a*(1-gamma)^2 := mul_pos ha (sq_pos_of_pos (sub_pos.mpr hg₁))
  have h₂ : 0 < (1-c)*a := mul_pos (by dsimp [c]; linarith only [hp₁]) ha
  have h₁ : 0 < (s-lam)+a+c*(lam-(1-gamma)*a) := by
    by_cases hc : 0 ≤ c
    · have hz := mul_nonneg (mul_nonneg hc hg₀) ha.le
      have hbase := add_pos (sub_pos.mpr hls) h₂
      have hcl := mul_nonneg hc hl.le
      nlinarith only [hz,hbase,hcl]
    · have hz := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hc))
        (mul_nonneg (sub_pos.mpr hg₁).le ha.le)
      have hL : lam*(1-lam) < a := mul_lt_mul_of_pos_right hls (sub_pos.mpr hl₁)
      have hP := mul_pos hl (show 0 < 2*p-lam by
        linarith only [hp,hls.trans_le hsp])
      dsimp only [c] at hz ⊢
      nlinarith only [hls,hL,hz,hP]
  have hpoly : poissonBarrierDenominator p lam s gamma u =
      a*(1-gamma)^2 + ((s-lam)+a+c*(lam-(1-gamma)*a))*u + ((1-c)*a)*u^2 := by
    dsimp only [poissonBarrierDenominator,a,c]
    linear_combination -he
  rw [hpoly]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h₀ (mul_nonneg h₁.le hu))
    (mul_nonneg h₂.le (sq_nonneg _))

theorem poisson_barrier_polynomial_difference {p lam s gamma u K₀ : ℝ}
    (hl : lam ≠ 0) (hK : K₀*s*(1-lam) = lam)
    (he : s*(1-lam)*(1-gamma)^2 =
      (s-lam)+(2*p-1)*(1-gamma)*lam) :
    K₀*poissonBarrierDenominator p lam s gamma u-poissonBarrierNumerator lam s gamma u =
      (lam*s+2*gamma*s*(1-lam)-K₀*2*(1-p)*s*(1-lam))*u*(K₀-u) := by
  let a := s*(1-lam)
  let c := 2*p-1
  have hA : K₀*a = lam := by dsimp [a]; linear_combination hK
  have hconstant : K₀*((s-lam)+c*(1-gamma)*lam) = lam*(1-gamma)^2 := by
    rw [← show a*(1-gamma)^2 = (s-lam)+c*(1-gamma)*lam from he, ← mul_assoc, hA]
  have hbracket : K₀*(c*(1-gamma)-(1-s))+2*gamma-gamma^2 = 0 := by
    have h : lam*(K₀*(c*(1-gamma)-(1-s))+2*gamma-gamma^2) = 0 := by
      dsimp only [c] at hconstant ⊢
      linear_combination hconstant - hK
    exact (mul_eq_zero.mp h).resolve_left hl
  calc
    _ = (lam-a*u)*(K₀*(c*(1+u-gamma)-(1-s)*(1+u))+2*gamma*(1+u)-gamma^2) := by
      dsimp [poissonBarrierDenominator,poissonBarrierNumerator,a,c]
      linear_combination (1+u)*(1+s*u)*hK
    _ = (lam-a*u)*((K₀*(c-1+s)+2*gamma)*u) := by
      linear_combination (lam-a*u)*hbracket
    _ = _ := by
      dsimp [a,c]
      linear_combination (s*u*(K₀-u) - (K₀*(s+2*p-2)+2*gamma)*u)*hK

open Lean Elab Command in
run_cmd do
  for n in [``poisson_barrier_denominator_pos, ``poisson_barrier_polynomial_difference] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
