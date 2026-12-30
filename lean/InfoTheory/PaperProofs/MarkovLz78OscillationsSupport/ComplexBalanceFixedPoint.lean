import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceStep
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelStripSeries
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.StripBalance

/-! Admissible logarithmic shifts and uniform contraction construct the
complex balance fixed point on a slightly smaller strip. -/

noncomputable section

open Complex Set
open scoped NNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The closed strip in which the nonlinear fixed point is evaluated. -/
def balanceClosedStrip (ω : ℝ) : Set ℂ := {z | |z.im| ≤ Real.pi / 2 - 2 / ω}

/-- The interior of the nonlinear balance strip. -/
def balanceOpenStrip (ω : ℝ) : Set ℂ := {z | |z.im| < Real.pi / 2 - 2 / ω}

/-- The logarithm of a proportion in the small ball shifts the narrower
balance strip into the open strip for the profile series. -/
theorem complexBalanceArgument_mem_kernelOpenStrip {ω ε r t : ℝ} {z q : ℂ}
    (hε : 0 < ε) (hrShift : ε⁻¹ * r < 1 / ω) (hz : z ∈ balanceClosedStrip ω)
    (ht : ε ≤ t) (hqRe : ε ≤ q.re) (hq : ‖q - (t : ℂ)‖ ≤ r) :
    z + Complex.log q ∈ kernelOpenStrip ω := by
  change |z.im| ≤ Real.pi / 2 - 2 / ω at hz
  change |(z + Complex.log q).im| < Real.pi / 2 - 1 / ω
  have hLog := (abs_im_complexLog_le hε ht hqRe).trans
    (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hε.le))
  rw [Complex.add_im]
  refine (abs_add_le _ _).trans_lt ?_
  calc
    _ ≤ (Real.pi / 2 - 2 / ω) + ε⁻¹ * r := add_le_add hz hLog
    _ < Real.pi / 2 - 1 / ω := by rw [show 2 / ω = 1 / ω + 1 / ω by ring]; linarith

/-- Under the quantitative small-radius conditions, the complex balance
map has a unique fixed point in the ball about the positive mean row. Its
extension is continuous on the narrower closed strip and holomorphic on
its interior. -/
theorem exists_complexBalanceStrip_fixedPoint {s : ℕ} {ω ε r B L : ℝ}
    (hω : 0 < ω) (hε : 0 < ε) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrε : r ≤ ε / 2)
    (hrShift : (ε / 2)⁻¹ * r < 1 / ω)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hrImage : (s : ℝ) * 2 * B ≤ r)
    (hContraction : (s : ℝ) * (B + 2 * L * (ε / 2)⁻¹) < 1)
    (t : Fin s → ℝ) (ht : ∀ i, t i ∈ Icc ε 1) (R : Fin s → ℂ → Fin s → ℂ)
    (hContR : ∀ i, ContinuousOn (R i) (kernelClosedStrip ω))
    (hDiffR : ∀ i, DifferentiableOn ℂ (R i) (kernelOpenStrip ω))
    (hNormR : ∀ i z, z ∈ kernelClosedStrip ω → ‖R i z‖ ≤ B)
    (hLipR : ∀ i x y, x ∈ kernelOpenStrip ω → y ∈ kernelOpenStrip ω →
      ‖R i x - R i y‖ ≤ L * ‖x - y‖) :
    let tC : Fin s → ℂ := fun i => (t i : ℂ)
    ∃ q : ℂ → Fin s → ℂ,
      (∀ z ∈ balanceClosedStrip ω, ‖q z - tC‖ ≤ r) ∧
      (∀ z ∈ balanceClosedStrip ω, complexBalanceStep tC R z (q z) = q z) ∧
      (∀ z ∈ balanceClosedStrip ω, ∀ v, ‖v - tC‖ ≤ r → complexBalanceStep tC R z v = v → v = q z) ∧
      ContinuousOn q (balanceClosedStrip ω) ∧ DifferentiableOn ℂ q (balanceOpenStrip ω) := by
  classical
  intro tC
  let S := balanceClosedStrip ω
  let U := balanceOpenStrip ω
  let X := Metric.closedBall tC r
  let x₀ : X := ⟨tC, Metric.mem_closedBall_self hr⟩
  have hε' : 0 < ε / 2 := by positivity
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have hUS : U ⊆ S := fun z h => (show |z.im| < Real.pi / 2 - 2 / ω from h).le
  have hErr (v : X) (i : Fin s) : ‖v.val i - tC i‖ ≤ r :=
    (norm_le_pi_norm (v.val - tC) i).trans (by simpa only [X, Metric.mem_closedBall, dist_eq_norm] using v.property)
  have hQRe (v : X) (i : Fin s) : ε / 2 ≤ (v.val i).re := by
    have h := (Complex.abs_re_le_norm (v.val i - tC i)).trans (hErr v i)
    simp only [tC, Complex.sub_re, Complex.ofReal_re] at h
    linarith only [neg_le_abs ((v.val i).re - t i), h, hrε, (ht i).1]
  have hQNorm (v : X) (i : Fin s) : ‖v.val i‖ ≤ 2 := by
    have h := norm_add_le (v.val i - tC i) (tC i)
    rw [sub_add_cancel] at h
    have hT : ‖tC i‖ ≤ 1 := by
      simpa only [tC, Complex.norm_real, Real.norm_of_nonneg (hε.le.trans (ht i).1)] using (ht i).2
    linarith only [h, hErr v i, hT, hr₁]
  let arg (z : ℂ) (v : X) (i : Fin s) := z + Complex.log (v.val i)
  have hArg (z : ℂ) (hz : z ∈ S) (v : X) (i : Fin s) : arg z v i ∈ kernelOpenStrip ω := by
    exact complexBalanceArgument_mem_kernelOpenStrip hε' hrShift hz
      (by linarith [(ht i).1]) (hQRe v i) (hErr v i)
  have hArgClosed (z : ℂ) (hz : z ∈ S) (v : X) (i : Fin s) : arg z v i ∈ kernelClosedStrip ω :=
    (show |(arg z v i).im| < Real.pi / 2 - 1 / ω from hArg z hz v i).le
  have hStep (z : ℂ) (hz : z ∈ S) (v : X) : complexBalanceStep tC R z v.val ∈ X := by
    change dist (complexBalanceStep tC R z v.val) tC ≤ r
    rw [dist_eq_norm]
    exact (complexBalanceStep_displacement tC R z v.val (by norm_num) (hQNorm v)
      (fun i => hNormR i _ (hArgClosed z hz v i))).trans hrImage
  let Φ : ℂ → X → X := fun z v => if hz : z ∈ S then ⟨complexBalanceStep tC R z v.val, hStep z hz v⟩ else x₀
  have hApply (z : ℂ) (hz : z ∈ S) (v : X) : (Φ z v).val = complexBalanceStep tC R z v.val :=
    congrArg Subtype.val (dite_eq_left hz)
  let K : ℝ≥0 := ⟨(s : ℝ) * (B + 2 * L * (ε / 2)⁻¹), by positivity⟩
  have hΦ (z : ℂ) : ContractingWith K (Φ z) := by
    refine ⟨by exact_mod_cast hContraction, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
    by_cases hz : z ∈ S
    · change dist (Φ z v).val (Φ z v').val ≤ (K : ℝ) * dist v.val v'.val
      simp only [Φ, dif_pos hz, dist_eq_norm]
      refine complexBalanceStep_lipschitz_bound tC R z v.val v'.val hε' (by norm_num) hL
        (hQRe v) (hQRe v') (hQNorm v') (fun i => hNormR i _ (hArgClosed z hz v i)) (fun i => ?_)
      simpa only [arg, add_sub_add_left_eq_sub] using hLipR i _ _ (hArg z hz v i) (hArg z hz v' i)
    · simp only [Φ, dif_neg hz, dist_self]
      positivity
  have hFirst (z : ℂ) (hz : z ∈ S) : dist x₀ (Φ z x₀) ≤ r := by
    rw [dist_comm]
    exact (Φ z x₀).property
  have hCont : ∀ n : ℕ, ContinuousOn (fun z => ((Φ z)^[n] x₀).val) S := by
    intro n
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      let qₙ z := (Φ z)^[n] x₀
      have hcoord (i : Fin s) : ContinuousOn (fun z => (qₙ z).val i) S := continuousOn_pi.mp ih i
      have hArgC (i : Fin s) : ContinuousOn (fun z => arg z (qₙ z) i) S :=
        continuous_id.continuousOn.add ((hcoord i).clog fun z _ => Or.inl (hε'.trans_le (hQRe (qₙ z) i)))
      have hSumC : ContinuousOn (fun z => complexBalanceStep tC R z (qₙ z).val) S := by
        apply continuousOn_const.add
        exact continuousOn_finsetSum _ fun i _ => (hcoord i).smul
          ((hContR i).comp (hArgC i) fun z hz => hArgClosed z hz (qₙ z) i)
      refine hSumC.congr fun z hz => ?_
      simp only [Function.iterate_succ_apply', Φ, dif_pos hz, qₙ]
  have hDiff : ∀ n : ℕ, DifferentiableOn ℂ (fun z => ((Φ z)^[n] x₀).val) U := by
    intro n
    induction n with
    | zero => exact differentiableOn_const tC
    | succ n ih =>
      let qₙ z := (Φ z)^[n] x₀
      have hcoord (i : Fin s) : DifferentiableOn ℂ (fun z => (qₙ z).val i) U := differentiableOn_pi.mp ih i
      have hArgD (i : Fin s) : DifferentiableOn ℂ (fun z => arg z (qₙ z) i) U :=
        differentiableOn_id.add ((hcoord i).clog fun z _ => Or.inl (hε'.trans_le (hQRe (qₙ z) i)))
      have hSumD : DifferentiableOn ℂ (fun z => complexBalanceStep tC R z (qₙ z).val) U := by
        apply (differentiableOn_const tC).add
        exact DifferentiableOn.fun_sum fun i _ => (hcoord i).smul
          ((hDiffR i).comp (hArgD i) fun z hz => hArg z (hUS hz) (qₙ z) i)
      refine hSumD.congr fun z hz => ?_
      simp only [Function.iterate_succ_apply', Φ, dif_pos (hUS hz), qₙ]
  obtain ⟨q, hFix, hContQ, hDiffQ⟩ := exists_holomorphic_fixedPoint_of_iterates
    (X := X) Metric.isClosed_closedBall x₀ hUS hU Φ K hΦ r hFirst hCont hDiff
  refine ⟨fun z => (q z).val, fun z _ => by simpa only [X, Metric.mem_closedBall, dist_eq_norm] using (q z).property,
    fun z hz => ?_, fun z hz v hv hvFix => ?_, hContQ, hDiffQ⟩
  · have hValue := congrArg Subtype.val (hFix z)
    change (Φ z (q z)).val = (q z).val at hValue
    rwa [hApply z hz] at hValue
  · let v' : X := ⟨v, by simpa only [X, Metric.mem_closedBall, dist_eq_norm] using hv⟩
    have hV : Function.IsFixedPt (Φ z) v' := by
      apply Subtype.ext
      change (Φ z v').val = v
      rw [hApply z hz]
      exact hvFix
    exact congrArg Subtype.val ((hΦ z).fixedPoint_unique' hV (hFix z))

end InfoTheory.PaperProofs.MarkovLz78Oscillations
