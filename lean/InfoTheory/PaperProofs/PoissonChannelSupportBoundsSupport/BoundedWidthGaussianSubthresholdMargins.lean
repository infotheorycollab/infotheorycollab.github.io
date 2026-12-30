import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCurveContinuity
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianBinaryContacts

/-! # Uniform Gaussian endpoint slopes and interior gaps below the first crossing -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma symBinaryGaussDiv_deriv_neg (a t : ℝ) :
    deriv (symBinaryGaussDiv a) (-t) = -deriv (symBinaryGaussDiv a) t := by
  let f := symBinaryGaussDiv a
  have hd' := ((symBinaryGaussDiv_contDiff_three a).differentiable (by norm_num) (-t)).hasDerivAt
  have h := hd'.comp t (hasDerivAt_neg' t)
  have he : f ∘ Neg.neg = f := funext (symBinaryGaussDiv_neg a)
  change HasDerivAt (f ∘ Neg.neg) (deriv f (-t) * (-1)) t at h
  rw [he] at h
  linarith only [h.deriv]

private lemma symBinaryGaussDiv_center_lt_endpoint {aStar a : ℝ}
    (haStar : 0 < aStar) (ha : 0 < a) (hbound : a < aStar)
    (hroot : symBinaryGaussContrast aStar = 0) :
    symBinaryGaussDiv a 0 < symBinaryGaussDiv a a := by
  have h := ((symBinaryGaussContrast_sign_of_root haStar ha hroot).1).2 hbound
  unfold symBinaryGaussContrast at h
  rw [symBinaryGaussDiv_neg] at h
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- Below the Gaussian crossing on a compact width interval, the endpoint
slopes are uniformly strict and the interior divergence has a uniform gap. -/
theorem symBinaryGaussDiv_subthreshold_margins {l r aStar : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ η m e : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < m ∧ 0 < e ∧
      ∀ a ∈ Icc l r,
        (∀ z ∈ Icc (1 - η) 1, m ≤ deriv (symBinaryGaussDiv a) (a * z)) ∧
        (∀ z ∈ Icc (-1) (-1 + η), deriv (symBinaryGaussDiv a) (a * z) ≤ -m) ∧
        (∀ z ∈ Icc (-1 + η) (1 - η),
          symBinaryGaussDiv a (a * z) - symBinaryGaussDiv a a ≤ -e) := by
  let I := Icc l r
  let U := fun x : ℝ × ℝ => (x.1, x.1 * x.2)
  let E := fun x : ℝ × ℝ => (x.1, x.1)
  let W := fun x : ℝ × ℝ => symBinaryGaussDiv x.1 x.2
  let S := fun x : ℝ × ℝ => deriv (symBinaryGaussDiv x.1) (x.1 * x.2)
  let V := (W ∘ U) - (W ∘ E)
  have hU : Continuous U := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hE : Continuous E := continuous_fst.prodMk continuous_fst
  have hW : Continuous W := symBinaryGaussDiv_joint_continuous
  have hS : Continuous S := symBinaryGaussDiv_slope_joint_continuous.comp hU
  have hV : Continuous V := (hW.comp hU).sub (hW.comp hE)
  have hI : IsCompact I := isCompact_Icc
  have hIl : l ∈ I := ⟨le_rfl, hlr⟩
  have hrootPos : 0 < aStar := hl.trans (hlr.trans_lt hr)
  have hSlope (a : ℝ) (ha : a ∈ I) : 0 < S (a, 1) := by
    have ha' := hl.trans_le ha.1
    have hd := symBinaryGaussDiv_endpoint_deriv_pos ha'
      (symBinaryGaussDiv_center_lt_endpoint hrootPos ha' (ha.2.trans_lt hr) hroot).le
    simpa only [S, mul_one] using hd
  have hxC : Continuous (fun a => S (a, 1)) := hS.comp (continuous_id.prodMk continuous_const)
  obtain ⟨x, hx, hxmin⟩ := hI.exists_isMinOn ⟨l, hIl⟩ hxC.continuousOn
  let m := S (x, 1) / 2
  have hm : 0 < m := div_pos (hSlope x hx) (by norm_num)
  let K := I ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := hI.prod isCompact_Icc
  obtain ⟨η₀, hη₀, hδ⟩ :=
    (Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hS.continuousOn)) m hm
  let η := min (η₀ / 2) (1 / 2)
  have hη : 0 < η := lt_min (div_pos hη₀ (by norm_num)) (by norm_num)
  have hη₀' : η ≤ η₀ / 2 := min_le_left _ _
  have hη₁' : η ≤ 1 / 2 := min_le_right _ _
  have hright (a : ℝ) (ha : a ∈ I) (z : ℝ) (hz : z ∈ Icc (1 - η) 1) : m ≤ S (a, z) := by
    have hza : (a, z) ∈ K := ⟨ha, ⟨by linarith only [hz.1, hη₁'], hz.2⟩⟩
    have h1a : (a, (1 : ℝ)) ∈ K := ⟨ha, ⟨by norm_num, le_rfl⟩⟩
    have he : dist (a, z) (a, (1 : ℝ)) < η₀ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)]
      exact max_lt hη₀ (by linarith only [hz.1, hη₀, hη₀'])
    have h := hδ (a, z) hza (a, 1) h1a he
    rw [Real.dist_eq, abs_lt] at h
    have hM : S (x, 1) ≤ S (a, 1) := hxmin ha
    unfold m at *
    linarith only [h.1, hM]
  have hleft (a : ℝ) (ha : a ∈ I) (z : ℝ) (hz : z ∈ Icc (-1) (-1 + η)) : S (a, z) ≤ -m := by
    have hz' : -z ∈ Icc (1 - η) 1 := ⟨by linarith only [hz.2], by linarith only [hz.1]⟩
    have h := hright a ha (-z) hz'
    unfold S at h ⊢
    rw [mul_neg, symBinaryGaussDiv_deriv_neg] at h
    linarith only [h]
  let J := I ×ˢ Icc (-1 + η) (1 - η)
  have hJ : IsCompact J := hI.prod isCompact_Icc
  have hnJ : J.Nonempty := ⟨(l, 0), hIl, by constructor <;> linarith only [hη₁']⟩
  have hneg (q : ℝ × ℝ) (hq : q ∈ J) : V q < 0 := by
    rcases q with ⟨a, z⟩
    have ha' : 0 < a := hl.trans_le hq.1.1
    have hz : |z| < 1 := abs_lt.mpr ⟨by linarith only [hq.2.1, hη], by linarith only [hq.2.2, hη]⟩
    have ht : |a * z| < a := by
      rw [abs_mul, abs_of_pos ha']
      simpa only [mul_one] using mul_lt_mul_of_pos_left hz ha'
    have hcenter := symBinaryGaussDiv_center_lt_endpoint hrootPos ha' (hq.1.2.trans_lt hr) hroot
    by_cases hZ : a * z = 0
    · change symBinaryGaussDiv a (a * z) - symBinaryGaussDiv a a < 0
      rw [hZ]
      exact sub_neg.mpr hcenter
    have hh := symBinaryGaussDiv_lt_max_center_endpoint ha' ⟨abs_pos.mpr hZ, ht⟩
    rw [max_eq_right hcenter.le] at hh
    change symBinaryGaussDiv a (a * z) - symBinaryGaussDiv a a < 0
    apply sub_neg.mpr
    rcases le_or_gt 0 (a * z) with h | h
    · simpa only [abs_of_nonneg h] using hh
    · simpa only [abs_of_neg h, symBinaryGaussDiv_neg] using hh
  obtain ⟨q, hq, hqm⟩ := hJ.exists_isMaxOn hnJ hV.continuousOn
  let e := -V q
  have he : 0 < e := neg_pos.mpr (hneg q hq)
  refine ⟨η, m, e, hη, hη₁', hm, he, fun a ha => ⟨hright a ha, hleft a ha, ?_⟩⟩
  intro z hz
  have h := hqm (show (a, z) ∈ J from ⟨ha, hz⟩)
  change V (a, z) ≤ V q at h
  change V (a, z) ≤ -e
  simpa only [e, neg_neg] using h

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_subthreshold_margins
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
