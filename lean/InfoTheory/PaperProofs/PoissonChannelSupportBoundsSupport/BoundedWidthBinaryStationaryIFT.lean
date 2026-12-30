import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationaritySmooth
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryRootDerivatives
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The implicit function of the binary stationarity equations -/

open Filter Set
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma invertible_lower_triangular
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hx : (L (1, 0)).1 ≠ 0)
    (hy : (L (0, 1)).1 = 0) (hz : (L (0, 1)).2 ≠ 0) : L.IsInvertible := by
  let c := (L (1, 0)).1
  let d := (L (1, 0)).2
  let e := (L (0, 1)).2
  have hL (q s : ℝ) : L (q, s) = (c * q, d * q + e * s) := by
    rw [show (q, s) = q • ((1 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hy, mul_zero, add_zero]
      exact mul_comm _ _
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      unfold d e
      ring
  have hi : Function.Injective L := by
    rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ he
    rw [hL, hL] at he
    have hq : q₁ = q₂ := mul_left_cancel₀ hx (congrArg Prod.fst he)
    have hs : s₁ = s₂ := mul_left_cancel₀ hz (add_left_cancel (by simpa only [hq] using congrArg Prod.snd he))
    exact Prod.ext hq hs
  have hs : Function.Surjective L := by
    rintro ⟨q, s⟩
    refine ⟨(q / c, (s - d * (q / c)) / e), ?_⟩
    rw [hL]
    ext
    · exact mul_div_cancel₀ _ hx
    · rw [mul_div_cancel₀ _ hz]
      ring
  let E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  exact ⟨E, ContinuousLinearEquiv.coe_ofBijective L _ _⟩

set_option maxHeartbeats 1500000 in
/-- At a central stationary point with strictly negative testing curvature, the
binary stationarity equations determine a locally smooth weight and position. -/
theorem centeredBinaryStationarity_implicit_local {a b p t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (htₗ : -a < t) (htᵣ : t < a)
    (hcurv : deriv (deriv (centeredBinaryTestingDiv b a p)) t ≠ 0)
    (k : ℕ) (hk : k ≠ 0) :
    ∃ β : ℝ → ℝ × ℝ, β a = (p, t) ∧ ContDiffAt ℝ k β a ∧
      ∀ᶠ s in 𝓝 a, centeredBinaryStationarity b (s, β s) =
        centeredBinaryStationarity b (a, p, t) := by
  let F := centeredBinaryStationarity b
  let x : ℝ × ℝ × ℝ := (a, p, t)
  let L := fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have hb₂ : 0 < b ^ 2 := sq_pos_of_pos hb
  have hP : 0 < 2 * b * a + a ^ 2 := by positivity
  have hF : ContDiffAt ℝ k F x := centeredBinaryStationarity_contDiffAt hb ha hp₀ hp₁ htₗ htᵣ k
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hFd := (hF.differentiableAt hk').hasFDerivAt
  have hline (u v : ℝ) : HasDerivAt (fun e : ℝ => F (a, p + e * u, t + e * v)) (L (u, v)) 0 := by
    have hu := ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add p
    have hv := ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add t
    have h : HasDerivAt (fun e : ℝ => (a, p + e * u, t + e * v)) (0, u, v) 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_const (0 : ℝ) a).prodMk (hu.prodMk hv)
    exact hFd.comp_hasDerivAt_of_eq 0 h (by simp [x])
  have hlineFst (u v : ℝ) : HasDerivAt (fun e : ℝ => (F (a, p + e * u, t + e * v)).1)
      (L (u, v)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hline u v)
  have hlineSnd (u v : ℝ) : HasDerivAt (fun e : ℝ => (F (a, p + e * u, t + e * v)).2)
      (L (u, v)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hline u v)
  have hweight : (L (1, 0)).1 ≠ 0 := by
    have he := hlineFst 1 0
    have hpDeriv := hasDerivAt_poisson_binary_endpoint_difference hb₂ hP
      (show p ∈ Ioo (1 / 8 : ℝ) (7 / 8) from ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    have hpEq (w : ℝ) :
        poissonKL (b ^ 2 + (2 * b * a + a ^ 2)) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) w) -
          poissonKL (b ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) w) =
        centeredPoissonBinaryEndpointDifference b a w := by
      unfold centeredPoissonBinaryEndpointDifference
      rw [show b ^ 2 + (2 * b * a + a ^ 2) = (b + a) ^ 2 by ring]
    simp_rw [hpEq] at hpDeriv
    have hpc := hpDeriv.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add p) (by simp)
    have hE := (centered_poisson_binary_gram_ge ha hb hp.1 hp.2).2
    have hS : 0 < 2 * (1 - Real.exp (-(a ^ 2) / 2)) :=
      mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ha])))
    have hGramPos := hS.trans_le hE
    have hder := he.deriv
    change deriv (fun e : ℝ => centeredPoissonBinaryEndpointDifference b a (p + e * 1)) 0 =
      (L (1, 0)).1 at hder
    simp only [mul_one] at hder hpc
    have hpc' := hpc.deriv
    change deriv (fun e : ℝ => centeredPoissonBinaryEndpointDifference b a (p + e)) 0 = _ at hpc'
    rw [hpc'] at hder
    simp only [twoPointQ, show b ^ 2 + (2 * b * a + a ^ 2) = (b + a) ^ 2 by ring] at hder
    rw [← hder]
    exact neg_ne_zero.mpr hGramPos.ne'
  have htest₁ : (L (0, 1)).1 = 0 := by
    have hd := (hlineFst 0 1).deriv
    change deriv (fun e : ℝ => centeredPoissonBinaryEndpointDifference b a (p + e * 0)) 0 =
      (L (0, 1)).1 at hd
    simpa only [mul_zero, add_zero, deriv_const] using hd.symm
  have htest₂ : (L (0, 1)).2 ≠ 0 := by
    have hr : 0 < b + a / 2 + t / 2 := by linarith
    have htDeriv := (centered_poisson_binary_root_derivatives ha hb hp₀ hp₁ hr).2
    have ht' := htDeriv.deriv
    have h := htDeriv.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add t) (by simp)
    have he := (hlineSnd 0 1).deriv
    change deriv (fun e : ℝ => deriv (centeredBinaryTestingDiv b a (p + e * 0)) (t + e * 1)) 0 =
      (L (0, 1)).2 at he
    simp only [mul_zero, add_zero, mul_one] at he h
    have hh := h.deriv
    change deriv (fun e : ℝ => deriv (centeredBinaryTestingDiv b a p) (t + e)) 0 = _ at hh
    rw [hh, ← ht'] at he
    rw [← he]
    exact hcurv
  have hiL := invertible_lower_triangular L hweight htest₁ htest₂
  exact ⟨hF.implicitFunction hk' hiL, hF.implicitFunction_apply_self hk' hiL,
    hF.contDiffAt_implicitFunction hk' hiL, hF.eventually_apply_implicitFunction hk' hiL⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryStationarity_implicit_local
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
