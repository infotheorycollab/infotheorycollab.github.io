import Mathlib.Analysis.Complex.Schwarz

/-! Nonvanishing boundary derivative from a tangent disk, using the
Schwarz lemma with a disk automorphism. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

private theorem disk_mobius_denom_ne {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj u * z ≠ 0 := by
  have hn : ‖conj u * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg u) hz).trans_lt hu
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hn
  exact lt_irrefl _ hn

private theorem disk_mobius_normSq (u z : ℂ) :
    Complex.normSq (1 - conj u * z) - Complex.normSq (z - u) =
      (1 - Complex.normSq u) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem disk_mobius_maps {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖(z - u) / (1 - conj u * z)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (disk_mobius_denom_ne hu hz))]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  have hu' : 0 ≤ 1 - Complex.normSq u := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg u]
  have hz' : 0 ≤ 1 - Complex.normSq z := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  linarith [disk_mobius_normSq u z, mul_nonneg hu' hz']

private theorem disk_mobius_boundary {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z - u) / (1 - conj u * z)‖ = 1 := by
  rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.mpr (disk_mobius_denom_ne hu hz.le)).ne']
  apply le_antisymm
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    have hs : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
    have he := disk_mobius_normSq u z
    rw [hs, sub_self, mul_zero] at he
    linarith

/-- At a unit-circle boundary value, a holomorphic map on a tangent
disk has nonzero derivative whenever it is differentiable at the point
of tangency. -/
theorem aloha_tangent_disk_deriv_ne_zero {F : ℂ → ℂ} {p n : ℂ} {r : ℝ}
    (hr : 0 < r) (hn : ‖n‖ = 1) (hp : ‖F p‖ = 1) (hD : DifferentiableAt ℂ F p)
    (hf : DifferentiableOn ℂ F (ball (p + (r : ℂ) * n) r))
    (hm : MapsTo F (ball (p + (r : ℂ) * n) r) (ball 0 1)) :
    deriv F p ≠ 0 := by
  let c : ℂ := p + (r : ℂ) * n
  let u := F c
  let Q := fun z : ℂ => (F z - u) / (1 - conj u * F z)
  have hu : ‖u‖ < 1 := mem_ball_zero_iff.mp (hm (mem_ball_self hr))
  have hQ0 : Q c = 0 := by simp [Q, u]
  have hQp : ‖Q p‖ = 1 := disk_mobius_boundary hu hp
  have hQd : DifferentiableOn ℂ Q (ball c r) :=
    (hf.sub_const u).div ((differentiableOn_const (1 : ℂ)).sub (hf.const_mul _))
      (fun z hz => disk_mobius_denom_ne hu (mem_ball_zero_iff.mp (hm hz)).le)
  have hQm : MapsTo Q (ball c r) (closedBall (Q c) 1) := by
    intro z hz
    rw [hQ0, mem_closedBall_zero_iff]
    exact disk_mobius_maps hu (mem_ball_zero_iff.mp (hm hz)).le
  intro hzero
  have hdz : HasDerivAt F 0 p := hzero ▸ hD.hasDerivAt
  have hQdz : HasDerivAt Q 0 p := by
    have hd := (hdz.sub_const u).fun_div ((hdz.const_mul (conj u)).const_sub 1)
      (disk_mobius_denom_ne hu hp.le)
    simpa [Q] using hd
  have hsmall : ∀ᶠ z in 𝓝 p, ‖Q z - Q p‖ ≤ (1 / (2 * r)) * ‖z - p‖ := by
    have h := hQdz.isLittleO.def (show 0 < 1 / (2 * r) by positivity)
    simpa using h
  let Z := fun t : ℝ => p + (t : ℂ) * n
  have hZ : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hz : Continuous Z := by dsimp [Z]; fun_prop
    simpa [Z] using hz.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hnZ (t : ℝ) : dist (Z t) c = |t - r| := by
    rw [dist_eq_norm, show Z t - c = ((t - r : ℝ) : ℂ) * n by dsimp [Z, c]; push_cast; ring,
      norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnZp (t : ℝ) : ‖Z t - p‖ = |t| := by
    rw [show Z t - p = (t : ℂ) * n by dsimp [Z]; ring,
      norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hfals : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr), hZ.eventually hsmall]
      with t ht htR hsmall'
    have ht₀ : 0 < t := ht
    have htr : t < r := htR
    have hdist : dist (Z t) c = r - t := by rw [hnZ, abs_of_neg (sub_neg.mpr htr)]; ring
    have hz : Z t ∈ ball c r := by rw [mem_ball, hdist]; linarith
    have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hQd hQm hz
    rw [hQ0, dist_zero_right, hdist] at hS
    rw [hnZp, abs_of_pos ht₀] at hsmall'
    have hT : 1 ≤ ‖Q (Z t) - Q p‖ + ‖Q (Z t)‖ := by
      calc
        1 = ‖-(Q (Z t) - Q p) + Q (Z t)‖ := by
          rw [show -(Q (Z t) - Q p) + Q (Z t) = Q p by abel, hQp]
        _ ≤ ‖-(Q (Z t) - Q p)‖ + ‖Q (Z t)‖ := norm_add_le _ _
        _ = ‖Q (Z t) - Q p‖ + ‖Q (Z t)‖ := by rw [norm_neg]
    have hineq : 1 ≤ (1 / (2 * r)) * t + (1 / r) * (r - t) :=
      hT.trans (add_le_add hsmall' hS)
    have he : (1 / (2 * r)) * t + (1 / r) * (r - t) = 1 - t / (2 * r) := by
      field_simp [hr.ne']
      ring
    rw [he] at hineq
    linarith [div_pos ht₀ (show 0 < 2 * r by positivity)]
  exact hfals.exists.choose_spec

open Lean Elab Command in
run_cmd do
  let n := ``aloha_tangent_disk_deriv_ne_zero
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
