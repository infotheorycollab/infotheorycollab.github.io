import InfoTheory.Bridge.MrsGerber

/-!
The private log-odds calculations below adapt the proof in
InfoTheory.Bridge.MrsGerber, retaining strict monotonicity and deriving
the sharp upper bound on the derivative directly by convexity of log-odds.
-/
noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Set Filter

private lemma log_two_pos_mgl : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma binaryEntropy_zero_val : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

private lemma invBinaryEntropy_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    invBinaryEntropy u ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hmem := invBinaryEntropy_mem_Icc hu0.le hu1.le
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne hmem.1 ?_
    intro h0
    have := binaryEntropy_invBinaryEntropy hu0.le hu1.le
    rw [← h0, binaryEntropy_zero_val] at this
    linarith
  · refine lt_of_le_of_ne hmem.2 ?_
    intro hhalf
    have := binaryEntropy_invBinaryEntropy hu0.le hu1.le
    rw [hhalf, InfoTheory.Known.binaryEntropy_half] at this
    linarith

/-- Auxiliary log-odds function `A(w) = log(1 + w) - log(1 - w) = log((1 + w) / (1 - w))` on `(-1, 1)`. -/
private noncomputable def mglLogOdds (w : ℝ) : ℝ :=
  Real.log (1 + w) - Real.log (1 - w)

private lemma mglLogOdds_zero : mglLogOdds 0 = 0 := by
  simp [mglLogOdds]

private lemma mglLogOdds_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) : 0 < mglLogOdds w := by
  unfold mglLogOdds
  have hlt : 1 - w < 1 + w := by linarith
  exact sub_pos.mpr (Real.log_lt_log (by linarith) hlt)

private lemma hasDerivAt_mglLogOdds {w : ℝ} (hw1 : -1 < w) (hw2 : w < 1) :
    HasDerivAt mglLogOdds (2 / (1 - w ^ 2)) w := by
  have h1 : 1 + w ≠ 0 := by linarith
  have h2 : 1 - w ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + w)) w := by
    simpa using ((hasDerivAt_id w).const_add (1 : ℝ)).log h1
  have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - w)) w := by
    simpa using ((hasDerivAt_id w).const_sub (1 : ℝ)).log h2
  have heq : 1 / (1 + w) - (-1) / (1 - w) = 2 / (1 - w ^ 2) := by
    have hfac : 1 - w ^ 2 = (1 + w) * (1 - w) := by ring
    rw [hfac]; field_simp [h1, h2]; ring
  rw [← heq]
  exact hd1.sub hd2

private lemma mglLogOdds_eq_sub_log {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (1 - x) - Real.log x = mglLogOdds (1 - 2 * x) := by
  unfold mglLogOdds
  have h1 : 1 + (1 - 2 * x) = 2 * (1 - x) := by ring
  have h2 : 1 - (1 - 2 * x) = 2 * x := by ring
  rw [h1, h2, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  ring

/-- `χ(w) = 2w - (1 + w²) A(w) < 0` on `(0, 1)`. -/
private noncomputable def mglChi (w : ℝ) : ℝ :=
  2 * w - (1 + w ^ 2) * mglLogOdds w

private lemma hasDerivAt_mglChi {w : ℝ} (hw1 : -1 < w) (hw2 : w < 1) :
    HasDerivAt mglChi (-2 * w * mglLogOdds w - 4 * w ^ 2 / (1 - w ^ 2)) w := by
  have hA := hasDerivAt_mglLogOdds hw1 hw2
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 w := by
    simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
  have hquad : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * w) w := by
    have hp := (hasDerivAt_pow 2 w).const_add (1 : ℝ)
    simpa using hp
  have hsub := hlin.sub (hquad.mul hA)
  have heq : 2 - (2 * w * mglLogOdds w + (1 + w ^ 2) * (2 / (1 - w ^ 2))) =
      -2 * w * mglLogOdds w - 4 * w ^ 2 / (1 - w ^ 2) := by
    have hne : 1 - w ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]; ring
  rw [← heq]
  exact hsub

private lemma mglChi_neg {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) : mglChi w < 0 := by
  have hcont : ContinuousOn mglChi (Ico 0 1) := fun t ht =>
    (hasDerivAt_mglChi (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn mglChi (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) hcont fun t ht => ?_
    rw [interior_Ico] at ht
    rw [(hasDerivAt_mglChi (by linarith [ht.1]) ht.2).deriv]
    have ht0 : 0 < t := ht.1
    have hA : 0 < mglLogOdds t := mglLogOdds_pos ht.1 ht.2
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hterm1 : 0 < 2 * t * mglLogOdds t := by positivity
    have hterm2 : 0 < 4 * t ^ 2 / (1 - t ^ 2) := by positivity
    linarith
  have hlt := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hw0.le, hw1⟩ hw0
  simpa [mglChi, mglLogOdds_zero] using hlt

/-- `ψ(w) = (1 - w²) A(w) / w` is strictly decreasing on `(0, 1)`. -/
private noncomputable def mglPsi (w : ℝ) : ℝ :=
  (1 - w ^ 2) * mglLogOdds w / w

private lemma hasDerivAt_mglPsi {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt mglPsi (mglChi w / w ^ 2) w := by
  have hA := hasDerivAt_mglLogOdds (by linarith) hw1
  have hquad : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * w)) w := by
    have hp := (hasDerivAt_pow 2 w).const_sub (1 : ℝ)
    simpa using hp
  have hdiv := (hquad.mul hA).div (hasDerivAt_id w) hw0.ne'
  have heq : ((-(2 * w) * mglLogOdds w + (1 - w ^ 2) * (2 / (1 - w ^ 2))) * w -
      (1 - w ^ 2) * mglLogOdds w * 1) / w ^ 2 = mglChi w / w ^ 2 := by
    unfold mglChi
    have hne : 1 - w ^ 2 ≠ 0 := by nlinarith
    field_simp [hw0.ne', hne]
    ring
  rw [← heq]
  exact hdiv

private lemma mglPsi_strictAntiOn : StrictAntiOn mglPsi (Ioo 0 1) := by
  have hcont : ContinuousOn mglPsi (Ioo 0 1) := fun t ht =>
    (hasDerivAt_mglPsi ht.1 ht.2).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hasDerivAt_mglPsi ht.1 ht.2).deriv]
  exact div_neg_of_neg_of_pos (mglChi_neg ht.1 ht.2) (sq_pos_of_pos ht.1)

/-- For `λ ∈ (0, 1)`, the ratio `w ↦ A(λw) / A(w)` is strictly decreasing on `(0, 1)`. -/
private lemma mglRatio_strictAntiOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictAntiOn (fun w => mglLogOdds (lam * w) / mglLogOdds w) (Ioo 0 1) := by
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => mglLogOdds (lam * t) / mglLogOdds t)
        ((lam * (2 / (1 - (lam * w) ^ 2)) * mglLogOdds w -
          mglLogOdds (lam * w) * (2 / (1 - w ^ 2))) / (mglLogOdds w) ^ 2) w := by
    intro w hw
    have hlw0 : 0 < lam * w := mul_pos hlam0 hw.1
    have hlw1 : lam * w < 1 := by nlinarith [hw.2]
    have hcomp : HasDerivAt (fun t => mglLogOdds (lam * t))
        (2 / (1 - (lam * w) ^ 2) * lam) w :=
      (hasDerivAt_mglLogOdds (by linarith) hlw1).comp w (by simpa using (hasDerivAt_id w).const_mul lam)
    have hA := hasDerivAt_mglLogOdds (by linarith [hw.1]) hw.2
    have hAw_ne : mglLogOdds w ≠ 0 := (mglLogOdds_pos hw.1 hw.2).ne'
    convert hcomp.div hA hAw_ne using 1
    ring
  have hcont : ContinuousOn (fun w => mglLogOdds (lam * w) / mglLogOdds w) (Ioo 0 1) :=
    fun w hw => (hderiv w hw).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun w hw => ?_
  rw [interior_Ioo] at hw
  rw [(hderiv w hw).deriv]
  have hlw0 : 0 < lam * w := mul_pos hlam0 hw.1
  have hlw_lt : lam * w < w := by nlinarith [hw.1]
  have hlw1 : lam * w < 1 := lt_trans hlw_lt hw.2
  have hpsi := mglPsi_strictAntiOn ⟨hlw0, hlw1⟩ hw hlw_lt
  unfold mglPsi at hpsi
  have hden1 : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hden2 : 0 < 1 - (lam * w) ^ 2 := by nlinarith [hlw0, hlw1]
  have hAw : 0 < mglLogOdds w := mglLogOdds_pos hw.1 hw.2
  have hnum_neg : lam * (2 / (1 - (lam * w) ^ 2)) * mglLogOdds w -
      mglLogOdds (lam * w) * (2 / (1 - w ^ 2)) < 0 := by
    -- From `(1 - w²) A(w) / w < (1 - (λw)²) A(λw) / (λw)`, clear positive denominators.
    have hmul : (1 - w ^ 2) * mglLogOdds w * (lam * w) <
        (1 - (lam * w) ^ 2) * mglLogOdds (lam * w) * w := by
      have h1 := (div_lt_div_iff₀ hw.1 hlw0).mp hpsi
      exact h1
    have hmul' : lam * (1 - w ^ 2) * mglLogOdds w <
        (1 - (lam * w) ^ 2) * mglLogOdds (lam * w) := by
      nlinarith [hw.1]
    have hdiv : lam * mglLogOdds w / (1 - (lam * w) ^ 2) <
        mglLogOdds (lam * w) / (1 - w ^ 2) := by
      rw [div_lt_div_iff₀ hden2 hden1]
      linarith
    have h2 : lam * (2 / (1 - (lam * w) ^ 2)) * mglLogOdds w =
        2 * (lam * mglLogOdds w / (1 - (lam * w) ^ 2)) := by ring
    have h3 : mglLogOdds (lam * w) * (2 / (1 - w ^ 2)) =
        2 * (mglLogOdds (lam * w) / (1 - w ^ 2)) := by ring
    linarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hAw)

private lemma hasDerivAt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (mglLogOdds (1 - 2 * x) / Real.log 2) x := by
  have hbin : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x := by
    have hd := (Real.differentiableAt_binEntropy hx0.ne' hx1.ne).hasDerivAt
    rwa [Real.deriv_binEntropy] at hd
  have hdiv := hbin.div_const (Real.log 2)
  rw [mglLogOdds_eq_sub_log hx0 hx1] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
  filter_upwards [hmem] with t ht
  exact InfoTheory.Known.binaryEntropy_eq_binEntropy ht.1.le ht.2.le

private lemma hasDerivAt_invBinaryEntropy {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt invBinaryEntropy (Real.log 2 / mglLogOdds (1 - 2 * invBinaryEntropy u)) u := by
  set x := invBinaryEntropy u
  have hx : x ∈ Ioo (0 : ℝ) (1 / 2) := invBinaryEntropy_mem_Ioo hu0 hu1
  have hcont : ContinuousAt invBinaryEntropy u :=
    invBinaryEntropy_continuousOn.continuousAt (Icc_mem_nhds hu0 hu1)
  have hf := hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])
  have hz0 : 0 < 1 - 2 * x := by linarith [hx.2]
  have hz1 : 1 - 2 * x < 1 := by linarith [hx.1]
  have hf'_ne : mglLogOdds (1 - 2 * x) / Real.log 2 ≠ 0 :=
    div_ne_zero (mglLogOdds_pos hz0 hz1).ne' log_two_pos_mgl.ne'
  have hfg : ∀ᶠ v in 𝓝 u, binaryEntropy (invBinaryEntropy v) = v := by
    filter_upwards [Icc_mem_nhds hu0 hu1] with v hv
    exact binaryEntropy_invBinaryEntropy hv.1 hv.2
  have hinv := hf.of_local_left_inverse hcont hf'_ne hfg
  simpa [inv_div] using hinv

private lemma hasDerivAt_mglFun {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (mglFun p)
      ((1 - 2 * p) * mglLogOdds ((1 - 2 * p) * (1 - 2 * invBinaryEntropy u)) /
        mglLogOdds (1 - 2 * invBinaryEntropy u)) u := by
  set x := invBinaryEntropy u
  set lam := 1 - 2 * p
  have hx : x ∈ Ioo (0 : ℝ) (1 / 2) := invBinaryEntropy_mem_Ioo hu0 hu1
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by linarith
  have hinv := hasDerivAt_invBinaryEntropy hu0 hu1
  have hconv_eq : (fun t => binaryConv t p) = (fun t => p + lam * t) := by
    funext t; unfold binaryConv; dsimp only [lam]; ring
  have hconv_deriv : HasDerivAt (fun t => binaryConv t p) lam x := by
    rw [hconv_eq]
    simpa using ((hasDerivAt_id x).const_mul lam).const_add p
  have hy0 : 0 < binaryConv x p := by unfold binaryConv; nlinarith [hx.1, hx.2]
  have hy1 : binaryConv x p < 1 / 2 := by
    have : 1 - 2 * binaryConv x p = lam * (1 - 2 * x) := by unfold binaryConv; dsimp only [lam]; ring
    have : 0 < lam * (1 - 2 * x) := mul_pos hlam0 (by linarith [hx.2])
    linarith
  have hbe := hasDerivAt_binaryEntropy hy0 (by linarith)
  have h1 : HasDerivAt (fun v => binaryConv (invBinaryEntropy v) p)
      (lam * (Real.log 2 / mglLogOdds (1 - 2 * x))) u := by
    have h := hconv_deriv.comp u hinv
    have hfun : ((fun t => binaryConv t p) ∘ invBinaryEntropy) =
        (fun v => binaryConv (invBinaryEntropy v) p) := rfl
    rwa [hfun] at h
  have hcomp : HasDerivAt (mglFun p)
      ((mglLogOdds (1 - 2 * binaryConv x p) / Real.log 2) *
        (lam * (Real.log 2 / mglLogOdds (1 - 2 * x)))) u := by
    have h := hbe.comp u h1
    have hfun : (binaryEntropy ∘ fun v => binaryConv (invBinaryEntropy v) p) = mglFun p := rfl
    rwa [hfun] at h
  have hval : (mglLogOdds (1 - 2 * binaryConv x p) / Real.log 2) *
      (lam * (Real.log 2 / mglLogOdds (1 - 2 * x))) =
      lam * mglLogOdds (lam * (1 - 2 * x)) / mglLogOdds (1 - 2 * x) := by
    have hz_eq : 1 - 2 * binaryConv x p = lam * (1 - 2 * x) := by
      unfold binaryConv; dsimp only [lam]; ring
    rw [hz_eq]
    have hlog2 : Real.log 2 ≠ 0 := log_two_pos_mgl.ne'
    have hA_ne : mglLogOdds (1 - 2 * x) ≠ 0 :=
      (mglLogOdds_pos (by linarith [hx.2]) (by linarith [hx.1])).ne'
    generalize mglLogOdds (lam * (1 - 2 * x)) = A1
    generalize mglLogOdds (1 - 2 * x) = A2 at hA_ne
    generalize Real.log 2 = L at hlog2
    field_simp [hlog2, hA_ne]
  rw [hval] at hcomp
  exact hcomp


theorem continuous_curve {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ContinuousOn (mglFun p) (Icc 0 1) := by
  have hcont_conv : Continuous (fun t => binaryConv t p) := by
    unfold binaryConv; fun_prop
  have hmaps : MapsTo (fun u => binaryConv (invBinaryEntropy u) p) (Icc 0 1) (Icc 0 1) := by
    intro u hu
    have hxu := invBinaryEntropy_mem_Icc hu.1 hu.2
    have hc := binaryConv_mem_Icc_half hxu.1 hxu.2 hp0 hp1
    exact ⟨hc.1, by linarith [hc.2]⟩
  have hcont : ContinuousOn (mglFun p) (Icc 0 1) :=
    binaryEntropy_continuousOn.comp
      (hcont_conv.continuousOn.comp invBinaryEntropy_continuousOn (fun _ _ => mem_univ _))
      hmaps
  exact hcont

theorem strict_curve {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1 / 2) :
    StrictConvexOn ℝ (Icc 0 1) (mglFun p) := by
  set lam := 1 - 2 * p
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by linarith
  have hmono : StrictMonoOn (deriv (mglFun p)) (interior (Icc 0 1)) := by
    rw [interior_Icc]
    intro u hu v hv huv
    rw [(hasDerivAt_mglFun hp0' hp1' hu.1 hu.2).deriv,
        (hasDerivAt_mglFun hp0' hp1' hv.1 hv.2).deriv]
    have hxu := invBinaryEntropy_mem_Ioo hu.1 hu.2
    have hxv := invBinaryEntropy_mem_Ioo hv.1 hv.2
    have hzu : 1 - 2 * invBinaryEntropy u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hxu.2], by linarith [hxu.1]⟩
    have hzv : 1 - 2 * invBinaryEntropy v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hxv.2], by linarith [hxv.1]⟩
    have hzle : 1 - 2 * invBinaryEntropy v < 1 - 2 * invBinaryEntropy u := by
      have := invBinaryEntropy_strictMonoOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv
      linarith
    have hratio := (mglRatio_strictAntiOn hlam0 hlam1) hzv hzu hzle
    have h1 : lam * mglLogOdds (lam * (1 - 2 * invBinaryEntropy u)) /
        mglLogOdds (1 - 2 * invBinaryEntropy u) =
        lam * (mglLogOdds (lam * (1 - 2 * invBinaryEntropy u)) /
          mglLogOdds (1 - 2 * invBinaryEntropy u)) := by ring
    have h2 : lam * mglLogOdds (lam * (1 - 2 * invBinaryEntropy v)) /
        mglLogOdds (1 - 2 * invBinaryEntropy v) =
        lam * (mglLogOdds (lam * (1 - 2 * invBinaryEntropy v)) /
          mglLogOdds (1 - 2 * invBinaryEntropy v)) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hratio hlam0
  exact hmono.strictConvexOn_of_deriv (convex_Icc 0 1) (continuous_curve hp0'.le hp1'.le)

private lemma log_convex {z : ℝ} (hz : z < 1) :
    ConvexOn ℝ (Icc 0 z) mglLogOdds := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 z) :=
    hasDerivAt_mglLogOdds (w := x) (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hz)
  have hm : MonotoneOn (deriv mglLogOdds) (interior (Icc 0 z)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv, (hd y (Ioo_subset_Icc_self hy)).deriv]
    exact div_le_div_of_nonneg_left (by norm_num)
      (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.1])
  exact hm.convexOn_of_deriv (convex_Icc 0 z)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)

theorem curve_deriv {p u : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (mglFun p) u ∧ deriv (mglFun p) u ≤ (1 - 2 * p) ^ 2 := by
  rw [(hasDerivAt_mglFun hp hp' hu.1 hu.2).deriv]
  set a := 1 - 2 * p
  set z := 1 - 2 * invBinaryEntropy u
  have ha : 0 < a := by linarith
  have ha' : a < 1 := by linarith
  have hi := invBinaryEntropy_mem_Ioo hu.1 hu.2
  have hz : 0 < z := by linarith [hi.2]
  have hz' : z < 1 := by linarith [hi.1]
  have hlog := mglLogOdds_pos hz hz'
  refine ⟨div_pos (mul_pos ha (mglLogOdds_pos (mul_pos ha hz)
    (by nlinarith))) hlog, (div_le_iff₀ hlog).2 ?_⟩
  have h := (log_convex hz').2 (show z ∈ Icc 0 z from ⟨hz.le, le_rfl⟩)
    (show (0 : ℝ) ∈ Icc 0 z from ⟨le_rfl, hz.le⟩)
    ha.le (sub_nonneg.mpr ha'.le) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, mglLogOdds_zero] at h
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (by ring)

theorem increasing_curve {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) :
    StrictMonoOn (mglFun p) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_curve hp.le hp'.le) ?_
  rw [interior_Icc]
  exact fun _ hu => (curve_deriv hp hp' hu).1

theorem decreasing_cost {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) :
    StrictAntiOn (fun u => mglFun p u - u) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    ((continuous_curve hp.le hp'.le).sub continuousOn_id) ?_
  rw [interior_Icc]
  intro u hu
  have hh := (hasDerivAt_mglFun hp hp' hu.1 hu.2).differentiableAt.hasDerivAt
  change deriv (mglFun p - id) u < 0
  rw [(hh.sub (hasDerivAt_id u)).deriv]
  nlinarith [(curve_deriv hp hp' hu).2]

theorem curve_zero (p : ℝ) : mglFun p 0 = binaryEntropy p := by
  have h := mglFun_binaryEntropy p (t := 0) le_rfl zero_le_one
  rwa [binaryEntropy_zero_val, binaryConv_comm, binaryConv_zero_right] at h

theorem curve_one (p : ℝ) : mglFun p 1 = 1 := by
  have h := mglFun_binaryEntropy p (t := 1/2) (by norm_num) (by norm_num)
  rwa [binaryConv_comm, binaryConv_half_right, Known.binaryEntropy_half] at h

theorem chord {p u : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) (hu : u ∈ Ioo (0 : ℝ) 1) :
    mglFun p u < binaryEntropy p + (1 - binaryEntropy p) * u := by
  have h := (strict_curve hp hp').2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_ne_one (sub_pos.mpr hu.2) hu.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, curve_zero, curve_one] at h
  linarith

open Lean in
run_cmd do
  for n in #[``continuous_curve, ``strict_curve, ``curve_deriv, ``increasing_curve, ``decreasing_cost, ``curve_zero, ``curve_one, ``chord] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
