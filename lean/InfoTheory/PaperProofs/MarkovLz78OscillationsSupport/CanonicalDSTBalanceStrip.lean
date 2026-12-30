import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTStrip
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceFixedPoint

/-! The actual renewal balance fixed point agrees on the real axis with
its analytic extension and retains the unit-mass and period identities. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The centered complex mark rows preserve the zero-mass identity. -/
theorem canonicalMarkStrip_sum_zero {s : ℕ} (M : PosMarkov s) {e : ℝ}
    (he : 0 < e) (heM : e ≤ M.eps) {d : ℝ} (hω : 1 ≤ 2 * Real.pi / d) (i : Fin s)
    {z : ℂ} (hz : z ∈ kernelClosedStrip (2 * Real.pi / d)) :
    (∑ j, canonicalMarkStrip M d i j z) = 0 := by
  let A := (s : ℝ) * (Real.exp (1 / e ^ 2) * (2 * Real.exp (1 / e)) / e)
  apply kernelStripSeries_sum_zero hω (canonicalMarkAmplitude M d i) (A := A) (by dsimp only [A]; positivity)
    (fun j k => (canonicalDSTAmplitude_bounds M he heM).2 d i j k) _ hz
  intro k
  simp only [canonicalMarkAmplitude]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Complex.ofReal_sum, M.sum_betaWeight_row, Complex.ofReal_zero,
    mul_zero, Finset.sum_const_zero]

/-- Under the uniform large-frequency bounds, the canonical complex
balance solution is periodic, has unit mass, and agrees with the exact
balance fixed point of the real renewal profiles. -/
theorem exists_canonicalDSTBalanceStrip {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {e : ℝ} (he : 0 < e) (heM : e ≤ M.eps) {d : ℝ} (hd : M.IsLattice d) (hω₂ : 2 ≤ 2 * Real.pi / d) :
    let ω := 2 * Real.pi / d
    let C := dstStripSeriesBound s e
    let B := C / (ω * Real.sqrt ω)
    let L := C / Real.sqrt ω
    let r := (s : ℝ) * 2 * B
    let t := canonicalMarkMean M
    let tC : Fin s → ℂ := fun i => (t i : ℂ)
    let R : Fin s → ℂ → Fin s → ℂ := fun i z j => canonicalMarkStrip M d i j z
    let hT := (renewal_profiles_from_janson M (canonicalPoissonDSTData M) (markovRenewalInput_of_scalar hJ)).2.1
    r ≤ 1 → r ≤ e / 2 → (e / 2)⁻¹ * r < 1 / ω → (s : ℝ) * (B + 2 * L * (e / 2)⁻¹) < 1 →
    ∃ q : ℂ → Fin s → ℂ,
      (∀ z ∈ balanceClosedStrip ω, ‖q z - tC‖ ≤ r) ∧
      (∀ z ∈ balanceClosedStrip ω, complexBalanceStep tC R z (q z) = q z) ∧
      (∀ z ∈ balanceClosedStrip ω, q (z + (d : ℂ)) = q z) ∧
      (∀ z ∈ balanceClosedStrip ω, ∑ i, q z i = 1) ∧
      (∀ x : ℝ, q (x : ℂ) = fun i => (M.balanceFixedPoint hT x i : ℂ)) ∧
      ContinuousOn q (balanceClosedStrip ω) ∧ DifferentiableOn ℂ q (balanceOpenStrip ω) := by
  intro ω C B L r t tC R hT hr₁ hrε hrShift hContract
  have hω : 1 ≤ ω := (by norm_num : (1 : ℝ) ≤ 2).trans hω₂
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hC : 0 ≤ C := dstStripSeriesBound_nonneg s he
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have he₂ : 0 < e / 2 := by positivity
  obtain ⟨htProb, htFloor⟩ := canonicalMarkMean_isProbVec_and_ge_eps M hJ hd
  have ht (i : Fin s) : t i ∈ Icc e 1 := ⟨heM.trans (htFloor i),
    (Finset.single_le_sum (fun j _ => htProb.1 j) (Finset.mem_univ i)).trans_eq htProb.2⟩
  have htC : (∑ i, tC i) = 1 := by
    change (∑ i, (t i : ℂ)) = 1
    rw [← Complex.ofReal_sum, htProb.2, Complex.ofReal_one]
  have hProps : ∀ i j, DSTStripProfileBounds ω B L (canonicalMarkStrip M d i j) :=
    (canonicalDSTStrip_bounds M he heM d hω).2
  have hRcont (i : Fin s) : ContinuousOn (R i) (kernelClosedStrip ω) :=
    continuousOn_pi.2 fun j => (hProps i j).cont
  have hRdiff (i : Fin s) : DifferentiableOn ℂ (R i) (kernelOpenStrip ω) :=
    differentiableOn_pi.2 fun j => (hProps i j).diff
  have hRnorm (i : Fin s) (z : ℂ) (hz : z ∈ kernelClosedStrip ω) : ‖R i z‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).2 fun j => (hProps i j).norm_le z hz
  have hRlip (i : Fin s) (x y : ℂ) (hx : x ∈ kernelOpenStrip ω) (hy : y ∈ kernelOpenStrip ω) :
      ‖R i x - R i y‖ ≤ L * ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).2 fun j => (hProps i j).lip x y hx hy
  obtain ⟨q, hNorm, hFix, hUniq, hCont, hDiff⟩ :=
    exists_complexBalanceStrip_fixedPoint hω' he hr hr₁ hrε hrShift hB hL le_rfl hContract t ht R
      hRcont hRdiff hRnorm hRlip
  have hArg (z : ℂ) (hz : z ∈ balanceClosedStrip ω) (i : Fin s) :
      z + Complex.log (q z i) ∈ kernelClosedStrip ω := by
    have hQ (j : Fin s) : ‖q z j - tC j‖ ≤ r := (norm_le_pi_norm (q z - tC) j).trans (hNorm z hz)
    have hRe := (Complex.abs_re_le_norm (q z i - tC i)).trans (hQ i)
    simp only [tC, Complex.sub_re, Complex.ofReal_re] at hRe
    have hql : e / 2 ≤ (q z i).re := by linarith [neg_le_abs ((q z i).re - t i), (ht i).1]
    have ha := complexBalanceArgument_mem_kernelOpenStrip he₂ hrShift hz (by linarith [(ht i).1]) hql (hQ i)
    exact (show |(z + Complex.log (q z i)).im| < Real.pi / 2 - 1 / ω from ha).le
  have hRperiod (i : Fin s) (z : ℂ) : R i (z + (d : ℂ)) = R i z := by
    funext j
    exact kernelStripSeries_periodic hd.1 (canonicalMarkAmplitude M d i j) z
  refine ⟨q, hNorm, hFix, fun z hz => ?_, fun z hz => ?_, fun x => ?_, hCont, hDiff⟩
  · have hzShift : z + (d : ℂ) ∈ balanceClosedStrip ω := by simpa only [balanceClosedStrip, mem_setOf_eq,
      Complex.add_im, Complex.ofReal_im, add_zero] using hz
    have hStep : complexBalanceStep tC R (z + (d : ℂ)) (q z) = q z := by
      have hEq (i : Fin s) : R i (z + (d : ℂ) + Complex.log (q z i)) = R i (z + Complex.log (q z i)) := by
        rw [show z + (d : ℂ) + Complex.log (q z i) = z + Complex.log (q z i) + (d : ℂ) by ring, hRperiod]
      simp only [complexBalanceStep, hEq]
      exact hFix z hz
    exact (hUniq (z + (d : ℂ)) hzShift (q z) (hNorm z hz) hStep).symm
  · rw [← hFix z hz, complexBalanceStep_sum tC R z (q z) (fun i =>
      canonicalMarkStrip_sum_zero M he heM hω i (hArg z hz i)), htC]
  · let qR := M.balanceFixedPoint hT x
    let v : Fin s → ℂ := fun i => (qR i : ℂ)
    have hx : (x : ℂ) ∈ balanceClosedStrip ω := by
      have hw : 2 / ω ≤ 1 := (div_le_one hω').mpr hω₂
      simp only [balanceClosedStrip, mem_setOf_eq, Complex.ofReal_im, abs_zero]
      linarith [Real.pi_gt_three]
    have hqProb := M.balanceFixedPoint_isProbVec hT x
    have hqp (i : Fin s) : 0 < qR i := M.balanceFixedPoint_pos hT x i
    have hqv (i : Fin s) : ‖v i‖ ≤ 1 := by
      have h : qR i ≤ 1 := (Finset.single_le_sum (fun j _ => hqProb.1 j) (Finset.mem_univ i)).trans_eq hqProb.2
      simpa only [v, Complex.norm_real, Real.norm_of_nonneg (hqp i).le] using h
    have hRval (i j : Fin s) : R i ((x : ℂ) + Complex.log (v i)) j =
        ((renewalProfileT M (canonicalPoissonDSTData M) i (x + Real.log (qR i)) j - t j : ℝ) : ℂ) := by
      change canonicalMarkStrip M d i j ((x : ℂ) + Complex.log (qR i : ℂ)) = _
      rw [← Complex.ofReal_log (hqp i).le, ← Complex.ofReal_add, canonicalMarkStrip_eq_real M hJ hd hω]
    have hTStep : complexBalanceStep tC R (x : ℂ) v = v := by
      funext j
      simp only [complexBalanceStep, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRval]
      simp only [v, tC, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      apply congrArg Complex.ofReal
      have hqj := congrFun (M.balanceFixedPoint_eq hT x) j
      change (∑ i, PosMarkov.scaledMark (renewalProfileT M (canonicalPoissonDSTData M)) i x (qR i) j) = qR j at hqj
      simp only [PosMarkov.scaledMark, ite_eq_left (hqp _)] at hqj
      have hqSum : (∑ i, qR i) = 1 := hqProb.2
      rw [show (∑ i, qR i * (renewalProfileT M (canonicalPoissonDSTData M) i (x + Real.log (qR i)) j - t j)) =
        qR j - t j by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqSum, one_mul, hqj]]
      ring
    have hNormReal : ‖v - tC‖ ≤ r := by
      have hRNorm (i : Fin s) : ‖R i ((x : ℂ) + Complex.log (v i))‖ ≤ B := by
        apply (pi_norm_le_iff_of_nonneg hB).mpr
        intro j
        have hz : (x : ℂ) + Complex.log (v i) ∈ kernelClosedStrip ω := by
          change |((x : ℂ) + Complex.log (qR i : ℂ)).im| ≤ _
          rw [← Complex.ofReal_log (hqp i).le, ← Complex.ofReal_add, Complex.ofReal_im, abs_zero]
          have hw : 1 / ω ≤ 1 := (div_le_one hω').mpr (one_le_two.trans hω₂)
          linarith [Real.pi_gt_three]
        exact (hProps i j).norm_le _ hz
      have h := complexBalanceStep_displacement tC R (x : ℂ) v (by norm_num : (0 : ℝ) ≤ 1) hqv hRNorm
      rw [hTStep] at h
      exact h.trans (by dsimp only [r]; nlinarith [mul_nonneg (Nat.cast_nonneg s) hB])
    exact (hUniq (x : ℂ) hx v hNormReal hTStep).symm

end InfoTheory.PaperProofs.MarkovLz78Oscillations
