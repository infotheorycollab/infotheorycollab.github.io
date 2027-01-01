import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionTiltedOperational
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionTiltLimit

/-! The exact operational compression bound after removal of the linear tilt. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Theorem 4(a) for the actual achievable region, in nonnegative integral
form so the argument also covers zero excess distortion. -/
theorem theorem4_part_a_operational_cutoff_ennreal {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) (hb₁ : b < 1)
    (hD1 : p2pLimit P N1 b ≤ D1) (hD1₁ : D1 ≤ 1)
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) D1 (wParam P N1 N2))
    (hGap : D2 < sub.u (wParam P N1 N2))
    (T : ℝ) (hT : 0 < T) (hT_le : T ≤ Tstar (sub.u (wParam P N1 N2)) D2) :
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    (∫⁻ t in Ioo (0 : ℝ) T, compressionLhsIntegrand (sub.u w) D2 (deltaExcess D1 d1) d1 t) ≤
      ENNReal.ofReal (∫ s in Ioc 0 w, compressionRhsIntegrand sub T s) := by
  intro w d1
  let c := cParam P N1
  let δ := deltaExcess D1 d1
  have hc₀ := cParam_pos hP hN1
  have hc₁ := cParam_lt_one hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hD₂ : 0 < D2 := hAch.1 1
  have hEnd : sub.u w < 1 := sub.u_w_lt_one hP hN1 hN12 hb hb₁ hD1
  have hd₀ : 0 < d1 := p2pLimit_pos hP hN1
  have hd₁ : d1 < 1 := p2pLimit_lt_one hP hN1 hb
  have hδ : 0 ≤ δ := log_nonneg ((one_le_div hd₀).mpr hD1)
  obtain ⟨η, hη, hSep⟩ := sub.sep_linear
  let e := min (η / 2) ((sub.u w - D2) / (2 * w))
  let ε (j : ℕ) := e / ((j : ℝ) + 1)
  have he : 0 < e := lt_min (by positivity) (div_pos (sub_pos.mpr hGap) (by positivity))
  have hε₀ (j : ℕ) : 0 < ε j := div_pos he (by positivity)
  have hεle (j : ℕ) : ε j ≤ e :=
    div_le_self he.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hεη (j : ℕ) : ε j < η := (hεle j).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hεGap (j : ℕ) : D2 < sub.u w - ε j * w := by
    have h := ((hεle j).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * w)).mp h
    nlinarith only [h', hGap]
  have heLim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose v hv hBound using fun j =>
    theorem4_part_a_tilted_operational hP hN1 hN12 hb hb₁ hD1 hD1₁ hAch sub hSep
      (hε₀ j) (hεη j) (hεGap j) T hT
  let TSeq (j : ℕ) := min T (Tstar ((v j).u w) D2)
  have hEndSeq (j : ℕ) : D2 < (v j).u w := by
    rw [hv j]
    exact hεGap j
  have hLe (j : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 w) : (v j).u s ≤ sub.u s := by
    rw [hv j]
    exact sub_le_self _ (mul_nonneg (hε₀ j).le hs.1.le)
  have hTSeq (j : ℕ) : 0 ≤ TSeq j :=
    le_min hT.le (Tstar_pos hD₂ (hEndSeq j) ((hLe j w ⟨hw, le_rfl⟩).trans_lt hEnd)).le
  have hULim : Tendsto (fun j => (v j).u w) atTop (𝓝 (sub.u w)) := by
    simp_rw [hv]
    simpa using tendsto_const_nhds.sub (heLim.mul_const w)
  have hCut : Tendsto TSeq atTop (𝓝 T) :=
    cutoff_converges (compressionCutoff_tendsto hULim tendsto_const_nhds hD₂ hEnd) hT_le
  refine lintegral_Ioo_le_of_movingCutoff hCut
    (fun j => compressionLhsIntegrand_measurable ((v j).u w) D2 δ d1)
    (fun _ ht => compressionLhsIntegrand_tendsto hULim tendsto_const_nhds
      tendsto_const_nhds tendsto_const_nhds hD₂ hd₀ hd₁ hδ ht.1) ?_
  refine Eventually.of_forall fun j => (hBound j).trans (ENNReal.ofReal_le_ofReal ?_)
  refine setIntegral_mono_on
    (compressionRhsIntegrand_integrable hb hb₁ hc₀ hc₁ hw (hTSeq j) (v j))
    (compressionRhsIntegrand_integrable hb hb₁ hc₀ hc₁ hw hT.le sub) measurableSet_Ioc ?_
  intro s hs
  exact compressionRhsIntegrand_mono_of_subsolution_le hb hb₁ hc₀ hc₁ hw
    (v j) sub (hLe j) (hTSeq j) (min_le_left _ _) hs

/-- Endpoint specialization used in the compression exclusion argument. -/
theorem theorem4_part_a_operational_ennreal {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) (hb₁ : b < 1)
    (hD1 : p2pLimit P N1 b ≤ D1) (hD1₁ : D1 ≤ 1)
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) D1 (wParam P N1 N2))
    (hGap : D2 < sub.u (wParam P N1 N2)) :
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    let T := Tstar (sub.u w) D2
    (∫⁻ t in Ioo (0 : ℝ) T, compressionLhsIntegrand (sub.u w) D2 (deltaExcess D1 d1) d1 t) ≤
      ENNReal.ofReal (∫ s in Ioc 0 w, compressionRhsIntegrand sub T s) :=
  theorem4_part_a_operational_cutoff_ennreal hP hN1 hN12 hb hb₁ hD1 hD1₁ hAch sub hGap _
    (Tstar_pos (hAch.1 1) hGap (sub.u_w_lt_one hP hN1 hN12 hb hb₁ hD1)) le_rfl

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
