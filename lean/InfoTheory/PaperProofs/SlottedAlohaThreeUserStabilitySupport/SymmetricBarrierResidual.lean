import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! The real contour-ratio inequality gives the oblique inequality
for the actual one-pole analytic barrier. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex

def symmetricBarrierPsi (R gamma : ℝ) (x : ℂ) : ℂ :=
  ((R * (1 - gamma) : ℝ) : ℂ) * x / (1 - (gamma : ℂ) * x)

theorem symmetric_barrier_residual_of_ratio {p u gamma R : ℝ} {x : ℂ}
    (hi : 0 < x.im) (hgamma : gamma < 1) (hqX : x.re = (1 + u) * Complex.normSq x)
    (hden : 0 < (1 - (1 + u)^2 * Complex.normSq x) +
      (2 * p - 1) * u * Complex.normSq x * (1 + u - gamma))
    (hdenC : 0 < 1 - 2 * gamma * x.re + gamma^2 * Complex.normSq x)
    (hRatio : (1 - p) / (1 - gamma) *
      (u * (1 - 2 * gamma * x.re + gamma^2 * Complex.normSq x)) /
      ((1 - (1 + u)^2 * Complex.normSq x) +
        (2 * p - 1) * u * Complex.normSq x * (1 + u - gamma)) ≤ R) :
    let κ := u * Complex.normSq x / x.im
    (1 - p) * κ ≤ (symmetricBarrierPsi R gamma x).im +
      (2 * p - 1) * κ * (symmetricBarrierPsi R gamma x).re := by
  let q := Complex.normSq x
  let κ := u * q / x.im
  let D := 1 - 2 * gamma * x.re + gamma^2 * q
  let B := (1 - (1 + u)^2 * q) + (2*p-1)*u*q*(1+u-gamma)
  let T := R * (1 - gamma)
  have hD : 0 < D := hdenC
  have hB : 0 < B := hden
  have hg : 0 < 1 - gamma := sub_pos.mpr hgamma
  have hq : 0 ≤ q := Complex.normSq_nonneg x
  have hNorm : Complex.normSq (1 - (gamma : ℂ) * x) = D := by
    dsimp only [D,q]
    simp only [Complex.normSq_sub, Complex.normSq_one, map_mul, Complex.normSq_ofReal,
      Complex.conj_ofReal, one_mul, Complex.mul_re, Complex.conj_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hIm : (symmetricBarrierPsi R gamma x).im = T * x.im / D := by
    rw [symmetricBarrierPsi, Complex.div_im, hNorm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
    dsimp only [T]
    ring
  have hRe : (symmetricBarrierPsi R gamma x).re = T * (x.re - gamma * q) / D := by
    rw [symmetricBarrierPsi, Complex.div_re, hNorm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
    dsimp only [T, q, Complex.normSq_apply]
    ring
  have hGap : (1-p)*u*D ≤ T*B := by
    change (1-p)/(1-gamma)*(u*D)/B ≤ R at hRatio
    have h₀ := (div_le_iff₀ hB).mp hRatio
    rw [div_mul_eq_mul_div] at h₀
    have h₁ := (div_le_iff₀ hg).mp h₀
    dsimp only [T]
    nlinarith only [h₁]
  have hxIm : x.im^2 = q - ((1+u)*q)^2 := by
    rw [← hqX]
    dsimp only [q, Complex.normSq_apply]
    ring
  have hEq : x.im^2 + (2*p-1)*u*q*(x.re-gamma*q) = q*B := by
    rw [hxIm, hqX]
    dsimp only [B]
    ring
  have hResidual :
      (symmetricBarrierPsi R gamma x).im + (2*p-1)*κ*(symmetricBarrierPsi R gamma x).re =
        T*q*B/(D*x.im) := by
    rw [hIm, hRe]
    dsimp only [κ]
    calc
      _ = T * (x.im^2 + (2*p-1)*u*q*(x.re-gamma*q)) / (D*x.im) := by
        field_simp [hD.ne', hi.ne'] <;> ring
      _ = _ := by rw [hEq]; ring
  change (1 - p) * κ ≤ _
  rw [hResidual, le_div_iff₀ (mul_pos hD hi)]
  dsimp only [κ]
  rw [show (1-p)*(u*q/x.im)*(D*x.im) = ((1-p)*u*D)*q by
    field_simp [hi.ne'] <;> ring]
  exact (mul_le_mul_of_nonneg_right hGap hq).trans_eq (by ring)

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_barrier_residual_of_ratio
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
