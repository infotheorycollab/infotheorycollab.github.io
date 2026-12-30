import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Lean.Util.CollectAxioms

/-! # Schwarz–Pick on a real radius of the unit disk -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Metric Set Real

private theorem disk_mobius_denominator_ne_zero {s : ℝ} (hs : |s| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (s : ℂ) * z ≠ 0 := by
  intro h
  have hEq : (s : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
  have hNorm : ‖(s : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg s) hz).trans_lt hs
  simp [hEq] at hNorm

private theorem disk_mobius_norm_le_one {s : ℝ} (hs : |s| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(z - (s : ℂ)) / (1 - (s : ℂ) * z)‖ ≤ 1 := by
  have hden := disk_mobius_denominator_ne_zero hs hz
  have hIdentity : Complex.normSq (1 - (s : ℂ) * z) - Complex.normSq (z - (s : ℂ)) =
      (1 - s ^ 2) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsSq : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hzSq : Complex.normSq z ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  have hSq : Complex.normSq (z - (s : ℂ)) ≤ Complex.normSq (1 - (s : ℂ) * z) := by
    apply sub_nonneg.mp
    rw [hIdentity]
    exact mul_nonneg (sub_nonneg.mpr hsSq) (sub_nonneg.mpr hzSq)
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hSq
  have hCmp := le_of_sq_le_sq hSq (norm_nonneg _)
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr hden)).mpr hCmp

private theorem artanh_mobius_sub {s w : ℝ} (hs : |s| < 1) (hw : |w| < 1) :
    let v := (w - s) / (1 - s * w)
    v ∈ Set.Ioo (-1 : ℝ) 1 ∧ Real.artanh v = Real.artanh w - Real.artanh s := by
  intro v
  have hsI := abs_lt.mp hs
  have hwI := abs_lt.mp hw
  have hMul : s * w < 1 := by
    have h := (mul_le_of_le_one_right (abs_nonneg s) hw.le).trans_lt hs
    rw [← abs_mul] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hDen : 0 < 1 - s * w := sub_pos.mpr hMul
  have hV : v * (1 - s * w) = w - s := div_mul_cancel₀ _ hDen.ne'
  have hp : 1 + v = ((1 + w) * (1 - s)) / (1 - s * w) :=
    (eq_div_iff hDen.ne').mpr (by nlinarith only [hV])
  have hm : 1 - v = ((1 - w) * (1 + s)) / (1 - s * w) :=
    (eq_div_iff hDen.ne').mpr (by nlinarith only [hV])
  have hp₀ : 0 < 1 + v := by rw [hp]; exact div_pos (mul_pos (by linarith [hwI.1]) (by linarith [hsI.2])) hDen
  have hm₀ : 0 < 1 - v := by rw [hm]; exact div_pos (mul_pos (by linarith [hwI.2]) (by linarith [hsI.1])) hDen
  have hv : v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨hv, ?_⟩
  have hRatio : (1 + v) / (1 - v) = ((1 + w) / (1 - w)) / ((1 + s) / (1 - s)) := by
    rw [hp, hm, div_div_div_cancel_right₀ hDen.ne']
    field_simp [(show 1 - w ≠ 0 by linarith [hwI.2]), (show 1 + s ≠ 0 by linarith [hsI.1]),
      (show 1 - s ≠ 0 by linarith [hsI.2]), hDen.ne']
  rw [Real.artanh_eq_half_log ⟨hv.1.le, hv.2.le⟩, Real.artanh_eq_half_log ⟨hwI.1.le, hwI.2.le⟩,
    Real.artanh_eq_half_log ⟨hsI.1.le, hsI.2.le⟩, hRatio,
    Real.log_div (div_pos (by linarith [hwI.1]) (by linarith [hwI.2])).ne'
      (div_pos (by linarith [hsI.1]) (by linarith [hsI.2])).ne']
  ring

/-- Schwarz–Pick from the origin to a nonnegative real radius, when both
image values are real. -/
theorem disk_schwarz_pick_real_radius {f : ℂ → ℂ} {s w t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfBound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hf₀ : f 0 = (s : ℂ)) (hft : f (t : ℂ) = (w : ℂ))
    (hs : |s| < 1) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    |w| < 1 ∧ Real.artanh w - Real.artanh s ≤ Real.artanh t := by
  let g (z : ℂ) := (f z - (s : ℂ)) / (1 - (s : ℂ) * f z)
  have hgDiff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hOne : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) :=
      differentiableOn_const _
    have hS : DifferentiableOn ℂ (fun _ : ℂ => (s : ℂ)) (Metric.ball 0 1) :=
      differentiableOn_const _
    apply (hf.sub_const _).div (hOne.sub (hS.mul hf))
    exact fun z hz => disk_mobius_denominator_ne_zero hs (hfBound z hz)
  have hgMaps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall 0 1) := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using disk_mobius_norm_le_one hs (hfBound z hz)
  have hg₀ : g 0 = 0 := by simp [g, hf₀]
  have htAbs : ‖(t : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀] using ht₁
  have hG := Complex.norm_le_norm_of_mapsTo_ball hgDiff hgMaps hg₀ htAbs
  have hGt : g (t : ℂ) = (((w - s) / (1 - s * w) : ℝ) : ℂ) := by
    dsimp [g]
    rw [hft]
    push_cast <;> rfl
  simp only [hGt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀] at hG
  have hwClosed := hfBound (t : ℂ) (mem_ball_zero_iff.mpr htAbs)
  rw [hft, Complex.norm_real, Real.norm_eq_abs] at hwClosed
  have hw : |w| < 1 := by
    by_contra! h
    have hEqual := le_antisymm hwClosed h
    rcases le_total 0 w with hPositive | hNegative
    · have hOne : w = 1 := by simpa only [abs_of_nonneg hPositive] using hEqual
      have hDen : 1 - s ≠ 0 := by linarith [(abs_lt.mp hs).2]
      rw [hOne, mul_one, div_self hDen, abs_one] at hG
      linarith
    · have hNeg : w = -1 := by
        rw [abs_of_nonpos hNegative] at hEqual
        linarith
      have hDen : 1 + s ≠ 0 := by linarith [(abs_lt.mp hs).1]
      have hValue : (-(1 : ℝ) - s) / (1 - s * -1) = -1 := by
        rw [mul_neg_one, sub_neg_eq_add, div_eq_iff hDen]
        ring
      rw [hNeg, hValue, abs_neg, abs_one] at hG
      linarith
  obtain ⟨hv, hArtanh⟩ := artanh_mobius_sub hs hw
  refine ⟨hw, ?_⟩
  rw [← hArtanh]
  exact (Real.artanh_le_artanh_iff hv ⟨by linarith, ht₁⟩).mpr ((le_abs_self _).trans hG)

private abbrev halfPiStrip : Set ℂ := {z | |z.im| < Real.pi / 4}

private def translated_strip_map (u₀ : ℝ) (z : ℂ) : ℂ :=
  (u₀ : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.log ((1 + z) / (1 - z))

private theorem disk_cayley_re_pos {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (((1 + z) / (1 - z)) : ℂ).re := by
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hDen : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hSq : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hDen)
  have hRe : ((1 + z : ℂ).re * (1 - z : ℂ).re + (1 + z : ℂ).im * (1 - z : ℂ).im) =
      1 - Complex.normSq z := by
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  rw [hRe]
  exact sub_pos.mpr hSq

private theorem translated_strip_map_mem (u₀ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    translated_strip_map u₀ z ∈ halfPiStrip := by
  have hArg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (disk_cayley_re_pos hz))
  change |(translated_strip_map u₀ z).im| < Real.pi / 4
  simp only [translated_strip_map, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, add_zero, zero_add, Complex.log_im]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private theorem translated_strip_map_real (u₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    translated_strip_map u₀ (t : ℂ) = ((u₀ + Real.artanh t : ℝ) : ℂ) := by
  have hPos : 0 ≤ (1 + t) / (1 - t) := div_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  rw [Real.artanh_eq_half_log ⟨ht.1.le, ht.2.le⟩]
  simp [translated_strip_map, Complex.ofReal_log hPos]

private theorem translated_strip_map_differentiableAt (u₀ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (translated_strip_map u₀) z := by
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hDen : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hOne : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) z := differentiableAt_const _
  have hCayley : DifferentiableAt ℂ (fun z : ℂ => (1 + z) / (1 - z)) z :=
    (hOne.add differentiableAt_id).div (hOne.sub differentiableAt_id) hDen
  have hLog := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (disk_cayley_re_pos hz)))
  have hLogCayley : DifferentiableAt ℂ (fun w : ℂ => Complex.log ((1 + w) / (1 - w))) z :=
    DifferentiableAt.comp z (g := Complex.log) (f := fun w : ℂ => (1 + w) / (1 - w)) hLog hCayley
  exact (differentiableAt_const (u₀ : ℂ)).add
    ((differentiableAt_const ((1 / 2 : ℝ) : ℂ)).mul hLogCayley)

/-- The real-axis Schwarz–Pick inequality on the strip of width `π/2`. -/
theorem strip_schwarz_pick_real {f : ℂ → ℂ} {u₀ u s w : ℝ}
    (hf : DifferentiableOn ℂ f halfPiStrip) (hfBound : ∀ z ∈ halfPiStrip, ‖f z‖ ≤ 1)
    (hf₀ : f (u₀ : ℂ) = (s : ℂ)) (hfu : f (u : ℂ) = (w : ℂ))
    (hs : |s| < 1) (hu : u₀ ≤ u) :
    |w| < 1 ∧ Real.artanh w - Real.artanh s ≤ u - u₀ := by
  let g := f ∘ translated_strip_map u₀
  have hgDiff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    exact hf.comp (fun z hz => (translated_strip_map_differentiableAt u₀ (mem_ball_zero_iff.mp hz)).differentiableWithinAt)
      (fun z hz => translated_strip_map_mem u₀ (mem_ball_zero_iff.mp hz))
  have hgBound (z : ℂ) (hz : z ∈ Metric.ball 0 1) : ‖g z‖ ≤ 1 :=
    hfBound _ (translated_strip_map_mem u₀ (mem_ball_zero_iff.mp hz))
  have hg₀ : g 0 = (s : ℂ) := by
    have h := translated_strip_map_real u₀ (t := 0) ⟨by norm_num, by norm_num⟩
    simp only [Complex.ofReal_zero, Real.artanh_zero, add_zero] at h
    simpa only [g, Function.comp_apply, h] using hf₀
  let t := Real.tanh (u - u₀)
  have ht₀ : 0 ≤ t := by
    unfold t
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hu)) (Real.cosh_pos _).le
  have ht₁ : t < 1 := Real.tanh_lt_one _
  have hgT : g (t : ℂ) = (w : ℂ) := by
    have h := translated_strip_map_real u₀ (t := t) ⟨by linarith, ht₁⟩
    rw [show Real.artanh t = u - u₀ from Real.artanh_tanh _, show u₀ + (u - u₀) = u by ring] at h
    simpa only [g, Function.comp_apply, h] using hfu
  obtain ⟨hw, hPick⟩ := disk_schwarz_pick_real_radius hgDiff hgBound hg₀ hgT hs ht₀ ht₁
  exact ⟨hw, hPick.trans_eq (Real.artanh_tanh _)⟩

/-- Integrating the Schwarz–Pick bound gives the real potential inequality. -/
theorem potential_bound_of_schwarz_pick {W : ℝ → ℝ} {s σ : ℝ}
    (hs : |s| < 1) (hσ : 0 ≤ σ) (hZero : W 0 = 0)
    (hCont : ContinuousOn W (Ici 0)) (hDiff : DifferentiableOn ℝ W (Ioi 0))
    (hPick : ∀ t : ℝ, 0 < t → |deriv W t| < 1 ∧
      Real.artanh (deriv W t) - Real.artanh s ≤ t) :
    W σ ≤ Real.log (Real.cosh σ + s * Real.sinh σ) := by
  have hsI : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hs
  let a := Real.artanh s
  let F (t : ℝ) := Real.log (Real.cosh (a + t)) - W t
  have hLog (t : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (a + x)))
      (Real.tanh (a + t)) t := by
    have h := ((Real.hasDerivAt_cosh (a + t)).comp t
      ((hasDerivAt_id t).const_add a)).log (Real.cosh_pos _).ne'
    simpa only [id_eq, Function.comp_apply, mul_one, Real.tanh_eq_sinh_div_cosh] using h
  have hMono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hLog x).continuousAt.continuousWithinAt.sub (hCont x hx)
    · intro x hx
      rw [interior_Ici] at hx ⊢
      exact (hLog x).differentiableAt.differentiableWithinAt.sub (hDiff x hx)
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hx
      have hDeriv := (hDiff x hx).differentiableAt (Ioi_mem_nhds hx0)
      have hFD : HasDerivAt F (Real.tanh (a + x) - deriv W x) x :=
        (hLog x).sub hDeriv.hasDerivAt
      rw [hFD.deriv, sub_nonneg]
      obtain ⟨hAbs, hLe⟩ := hPick x hx0
      apply (Real.artanh_le_artanh_iff (abs_lt.mp hAbs)
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp
      rw [Real.artanh_tanh]
      dsimp [a]
      linarith
  have hIn := hMono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hσ hσ
  change Real.log (Real.cosh (a + 0)) - W 0 ≤
    Real.log (Real.cosh (a + σ)) - W σ at hIn
  rw [add_zero, hZero, sub_zero] at hIn
  have hRatio : Real.cosh (a + σ) / Real.cosh a = Real.cosh σ + s * Real.sinh σ := by
    have hTan : Real.sinh a / Real.cosh a = s := by
      rw [← Real.tanh_eq_sinh_div_cosh]
      exact Real.tanh_artanh hsI
    rw [Real.cosh_add, add_div, mul_div_cancel_left₀ (Real.cosh σ) (Real.cosh_pos a).ne']
    rw [mul_comm (Real.sinh a), mul_div_assoc, hTan, mul_comm]
  rw [← hRatio, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
  linarith

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``disk_schwarz_pick_real_radius, ``strip_schwarz_pick_real, ``potential_bound_of_schwarz_pick] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
