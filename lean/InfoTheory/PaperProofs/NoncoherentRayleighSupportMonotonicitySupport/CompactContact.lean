import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.Base
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The change of variables `t = s⁻¹ - 1` makes the logarithmic tail correction an integral on
`[0, 1]`. Its exponential factors extend smoothly through `s = 0` because all rate gaps are
positive on the chart with a fixed unique slowest rate. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-- Full parameter tuple `(a, r, λ, z)` for the contact Laplace transform. -/
abbrev ContactLaplaceParams (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ

/-- Positive weights and transform variable, and a unique slow rate at `j`. -/
def contactChart {m : ℕ} (j : Fin m) : Set (ContactLaplaceParams m) :=
  {p | (∀ i, 0 < p.1 i) ∧ 0 < p.2.2.2 ∧ ∀ i, i ≠ j → p.2.1 j < p.2.1 i}

lemma isOpen_contactChart {m : ℕ} (j : Fin m) : IsOpen (contactChart j) := by
  have heq : contactChart j =
      (⋂ i : Fin m, {p : ContactLaplaceParams m | 0 < p.1 i}) ∩
      ({p : ContactLaplaceParams m | 0 < p.2.2.2} ∩
        ⋂ i : {i : Fin m // i ≠ j}, {p : ContactLaplaceParams m | p.2.1 j < p.2.1 i}) := by
    ext p
    simp [contactChart]
  rw [heq]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter ?_
  refine (isOpen_lt continuous_const (by fun_prop)).inter ?_
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)

private noncomputable def compactExp (z s : ℝ) : ℝ :=
  Real.exp z * expNegInvGlue (s / z)

private noncomputable def compactWeight (z s : ℝ) : ℝ :=
  Real.exp z * ((s / z)⁻¹ ^ 2 * expNegInvGlue (s / z)) / z ^ 2

private lemma compactExp_eq {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    compactExp z s = Real.exp (-z * (s⁻¹ - 1)) := by
  rw [compactExp, expNegInvGlue, ite_eq_right (div_pos hs hz).not_ge, ← Real.exp_add]
  congr 1
  rw [inv_div]
  ring

private lemma compactWeight_eq {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    compactWeight z s = s⁻¹ ^ 2 * Real.exp (-z * (s⁻¹ - 1)) := by
  rw [← compactExp_eq hz hs]
  unfold compactWeight compactExp
  rw [inv_div]
  field_simp

private noncomputable def compactRatio {m : ℕ} (j : Fin m) (p : ContactLaplaceParams m) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, (p.1 i / p.1 j) * compactExp (p.2.1 i - p.2.1 j) s

private lemma compactRatio_eq {m : ℕ} {j : Fin m} {p : ContactLaplaceParams m}
    (hp : p ∈ contactChart j) {s : ℝ} (hs : 0 < s) :
    compactRatio j p s = mixtureRatio p.1 p.2.1 j (s⁻¹ - 1) := by
  unfold compactRatio mixtureRatio
  apply Finset.sum_congr rfl
  intro i hi
  rw [compactExp_eq (sub_pos.mpr (hp.2.2 i (Finset.mem_erase.mp hi).1)) hs]

private noncomputable def compactCorrection {m : ℕ} (j : Fin m) (p : ContactLaplaceParams m)
    (s : ℝ) : ℝ :=
  compactWeight p.2.2.2 s * Real.log (1 + compactRatio j p s)

private lemma contDiffOn_compactCorrection {m : ℕ} (j : Fin m) :
    ContDiffOn ℝ ∞ (Function.uncurry (compactCorrection j))
      (contactChart j ×ˢ Icc (0 : ℝ) 1) := by
  let domain : Set (ContactLaplaceParams m × ℝ) := contactChart j ×ˢ Icc (0 : ℝ) 1
  have hz : ∀ q ∈ domain, q.1.2.2.2 ≠ 0 := fun q hq => hq.1.2.1.ne'
  have hweight : ContDiffOn ℝ ∞ (fun q : ContactLaplaceParams m × ℝ =>
      compactWeight q.1.2.2.2 q.2) domain := by
    unfold compactWeight
    have hflat : ContDiff ℝ ∞ (fun x : ℝ => x⁻¹ ^ 2 * expNegInvGlue x) := by
      have hfun : (fun x : ℝ => ((Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)).eval x⁻¹ *
          expNegInvGlue x) = fun x : ℝ => x⁻¹ ^ 2 * expNegInvGlue x := by
        funext x
        rw [Polynomial.eval_X_pow]
      rw [← hfun]
      exact expNegInvGlue.contDiff_polynomial_eval_inv_mul _
    have hquot : ContDiffOn ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.2 / q.1.2.2.2)
        domain := (by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.2)).contDiffOn.div
          (by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.1.2.2.2)).contDiffOn hz
    exact (((by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ =>
      Real.exp q.1.2.2.2)).contDiffOn).mul (hflat.comp_contDiffOn hquot)).div
      (by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.1.2.2.2 ^ 2)).contDiffOn
      (fun q hq => pow_ne_zero 2 (hz q hq))
  have hratio : ContDiffOn ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => compactRatio j q.1 q.2)
      domain := by
    unfold compactRatio
    apply ContDiffOn.sum
    intro i hi
    have hi' := (Finset.mem_erase.mp hi).1
    have hcoeff : ContDiffOn ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.1.1 i / q.1.1 j) domain :=
      (by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.1.1 i)).contDiffOn.div
        (by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.1.1 j)).contDiffOn
        (fun q hq => (hq.1.1 j).ne')
    have hgap : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.1.2.1 i - q.1.2.1 j) := by
      fun_prop
    have hquot : ContDiffOn ℝ ∞ (fun q : ContactLaplaceParams m × ℝ =>
        q.2 / (q.1.2.1 i - q.1.2.1 j)) domain :=
      (by fun_prop : ContDiff ℝ ∞ (fun q : ContactLaplaceParams m × ℝ => q.2)).contDiffOn.div hgap.contDiffOn
        (fun q hq => (sub_pos.mpr (hq.1.2.2 i hi')).ne')
    exact hcoeff.mul (hgap.exp.contDiffOn.mul (expNegInvGlue.contDiff.comp_contDiffOn hquot))
  have hratio_nonneg (q : ContactLaplaceParams m × ℝ) (hq : q ∈ domain) :
      0 ≤ compactRatio j q.1 q.2 := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hq.1.1 i).le (hq.1.1 j).le)
      (mul_nonneg (Real.exp_nonneg _) (expNegInvGlue.nonneg _))
  exact hweight.mul ((contDiffOn_const.add hratio).log
    (fun q hq => ne_of_gt (by linarith [hratio_nonneg q hq])))

private lemma image_inv_sub_one : (fun s : ℝ => s⁻¹ - 1) '' Ioo 0 1 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact sub_pos.mpr ((one_lt_inv₀ hs.1).mpr hs.2)
  · intro ht
    have ht' : 0 < t := ht
    have h : 0 < t + 1 := by positivity
    refine ⟨(t + 1)⁻¹, ⟨inv_pos.mpr h, (inv_lt_one₀ h).mpr (by linarith)⟩, ?_⟩
    change ((t + 1)⁻¹)⁻¹ - 1 = t
    rw [inv_inv]
    ring

private lemma integral_compactCorrection {m : ℕ} {j : Fin m} {p : ContactLaplaceParams m}
    (hp : p ∈ contactChart j) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-p.2.2.2 * t) * Real.log (1 + mixtureRatio p.1 p.2.1 j t)) =
      ∫ s in Ioo (0 : ℝ) 1, compactCorrection j p s := by
  rw [← image_inv_sub_one]
  trans ∫ s in Ioo (0 : ℝ) 1,
    (-(-(s ^ 2)⁻¹)) • (Real.exp (-p.2.2.2 * (s⁻¹ - 1)) *
      Real.log (1 + mixtureRatio p.1 p.2.1 j (s⁻¹ - 1)))
  · apply integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo
    · intro s hs
      exact ((hasDerivAt_inv hs.1.ne').sub_const 1).hasDerivWithinAt
    · intro x hx y hy hxy
      exact sub_le_sub_right (inv_anti₀ hx.1 hxy) 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    rw [compactCorrection, compactWeight_eq hp.2.1 hs.1, compactRatio_eq hp hs.1]
    simp [inv_pow, mul_assoc]

/-- The contact Laplace transform is smooth on one open chart for every derivative order. -/
theorem contDiffOn_contactLaplace {m : ℕ} (j : Fin m) :
    ContDiffOn ℝ ∞ (fun p : ContactLaplaceParams m => contactLaplace p.1 p.2.1 p.2.2.1 p.2.2.2)
      (contactChart j) := by
  have hcorr : ContDiffOn ℝ ∞ (fun p => ∫ s in Ioo (0 : ℝ) 1, compactCorrection j p s)
      (contactChart j) := by
    exact ContDiffOn.parametric_integral (n := ⊤) (μ := volume) (isOpen_contactChart j) isCompact_Icc Ioo_subset_Icc_self
      (contDiffOn_compactCorrection j) measure_Ioo_lt_top.ne
  have hz : ∀ p ∈ contactChart j, p.2.2.2 ≠ 0 := fun p hp => hp.2.1.ne'
  have hz_diff : ContDiff ℝ ∞ (fun p : ContactLaplaceParams m => p.2.2.2) := by fun_prop
  have hlogz := hz_diff.contDiffOn.log hz
  have hloga : ContDiffOn ℝ ∞ (fun p : ContactLaplaceParams m => Real.log (p.1 j))
      (contactChart j) :=
    (by fun_prop : ContDiff ℝ ∞ (fun p : ContactLaplaceParams m => p.1 j)).contDiffOn.log
      (fun p hp => (hp.1 j).ne')
  have hshift : ContDiff ℝ ∞ (fun p : ContactLaplaceParams m => p.2.2.1 - p.2.1 j) := by fun_prop
  have hmain := ((((hshift.contDiffOn.div hz_diff.contDiffOn hz).sub hlogz).add hloga).sub
      (contDiffOn_const (c := eulerLogConstant))).div hz_diff.contDiffOn hz
  apply (hmain.add hcorr).congr
  intro p hp
  have hmin (i : Fin m) : p.2.1 j ≤ p.2.1 i := by
    by_cases hi : i = j
    · simp [hi]
    · exact (hp.2.2 i hi).le
  have hsplit := contact_laplace_split j hp.1 hmin p.2.2.1 hp.2.1
  rw [integral_compactCorrection hp] at hsplit
  dsimp
  calc
    contactLaplace p.1 p.2.1 p.2.2.1 p.2.2.2 =
        (p.2.2.2 * contactLaplace p.1 p.2.1 p.2.2.1 p.2.2.2) / p.2.2.2 := by
      field_simp [hz p hp]
    _ = _ := by
      rw [hsplit, add_div]
      congr 1
      field_simp [hz p hp]

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
