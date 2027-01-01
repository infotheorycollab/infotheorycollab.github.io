import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionFixedPath
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionFiniteBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionCodeSequence

/-! The operational inequality for a linearly tilted compression subsolution. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A sufficiently small fixed tilt gives a valid subsolution and the
limiting finite-code bound at the actual operational distortion point. -/
theorem theorem4_part_a_tilted_operational {P N1 N2 b D1 D2 η ε : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2)
    (hb : 0 < b) (hb₁ : b < 1) (hD1 : p2pLimit P N1 b ≤ D1) (hD1₁ : D1 ≤ 1)
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) D1 (wParam P N1 N2))
    (hSep : ∀ s ∈ Ioc 0 (wParam P N1 N2), η * s ≤ sub.u s - dFn b (cParam P N1) s)
    (hε : 0 < ε) (hεη : ε < η) (hGap : D2 < sub.u (wParam P N1 N2) - ε * wParam P N1 N2)
    (T : ℝ) (hT : 0 < T) :
    ∃ v : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) D1 (wParam P N1 N2),
      v.u = (fun s => sub.u s - ε * s) ∧
      let w := wParam P N1 N2
      let d1 := p2pLimit P N1 b
      let Tε := min T (Tstar (v.u w) D2)
      (∫⁻ t in Ioo (0 : ℝ) Tε, compressionLhsIntegrand (v.u w) D2 (deltaExcess D1 d1) d1 t) ≤
        ENNReal.ofReal (∫ s in Ioc 0 w, compressionRhsIntegrand v Tε s) := by
  classical
  let w := wParam P N1 N2
  let c := cParam P N1
  let d1 := p2pLimit P N1 b
  let p : ℝ × ℝ × ℝ := (b, D1, d1)
  have hc₀ := cParam_pos hP hN1
  have hc₁ := cParam_lt_one hP hN1
  have hw := wParam_pos hP hN1 hN12
  have hd₁ := p2pLimit_lt_one hP hN1 hb
  have hp : p ∈ varianceExtremaDomain := ⟨hb, hb₁, p2pLimit_pos hP hN1, hD1⟩
  have hD₂ : 0 < D2 := hAch.1 1
  obtain ⟨_, v₀, hv₀⟩ := (sub.eventually_linearTilt (pSeq := fun _ => p)
    hc₀ hc₁ hw hp (Eventually.of_forall fun _ => hp) tendsto_const_nhds hSep hε hεη).exists
  refine ⟨v₀, hv₀, ?_⟩
  have hGap₀ : D2 < v₀.u w := by rwa [hv₀]
  have hEnd₀ : v₀.u w < 1 := by
    rw [hv₀]
    exact (sub_lt_self _ (mul_pos hε hw)).trans_le (sub.u_le_one w ⟨hw.le, le_rfl⟩)
  obtain ⟨k, n, code, ρ, D1Seq, D2Seq, hCode, hB, hD1Lim, hD2Lim⟩ :=
    achievableRegion2_exists_compressionCodeSequence hP hN1 hb₁ hD1₁ hAch
  let bSeq (j : ℕ) := (n j : ℝ) / (k j : ℝ)
  have hB₀ (j : ℕ) : 0 < bSeq j :=
    div_pos (Nat.cast_pos.mpr (hCode j).1) (Nat.cast_pos.mpr ((hCode j).1.trans (hCode j).2.1))
  have hB₁ (j : ℕ) : bSeq j < 1 :=
    (div_lt_one (Nat.cast_pos.mpr ((hCode j).1.trans (hCode j).2.1))).mpr (Nat.cast_lt.mpr (hCode j).2.1)
  let pSeq (j : ℕ) : ℝ × ℝ × ℝ := (bSeq j, D1Seq j, p2pLimit P N1 (bSeq j))
  have hpSeq (j : ℕ) : pSeq j ∈ varianceExtremaDomain :=
    ⟨hB₀ j, hB₁ j, p2pLimit_pos hP hN1, (hCode j).2.2.2.2.2.1⟩
  have hdLim : Tendsto (fun j => p2pLimit P N1 (bSeq j)) atTop (𝓝 d1) := by
    simp_rw [d1, p2pLimit_eq_ratio_rpow hP hN1]
    exact (Real.continuousAt_const_rpow ((div_pos hN1 (add_pos hP hN1)).ne')).tendsto.comp hB
  have hpLim : Tendsto pSeq atTop (𝓝 p) := hB.prodMk_nhds (hD1Lim.prodMk_nhds hdLim)
  have hPersist := sub.eventually_linearTilt hc₀ hc₁ hw hp (Eventually.of_forall hpSeq) hpLim hSep hε hεη
  obtain ⟨M, hTail⟩ := eventually_atTop.mp
    (hPersist.and ((tendsto_order.mp hD2Lim).2 _ hGap₀))
  have hTail' (j : ℕ) := hTail (j + M) (show M ≤ j + M by omega)
  choose v hv using fun j => (hTail' j).1
  have hV (j : ℕ) : (v j).u = v₀.u := (hv j).trans hv₀.symm
  have hAll : insert p (range fun j => pSeq (j + M)) ⊆ varianceExtremaDomain := by
    intro r hr
    rcases hr with rfl | ⟨j, rfl⟩
    · exact hp
    · exact hpSeq (j + M)
  have hDGap (j : ℕ) : 0 < D2Seq (j + M) ∧ D2Seq (j + M) < v₀.u w :=
    ⟨(hCode (j + M)).2.2.2.2.2.2.2, (hTail' j).2⟩
  refine compressionBound_fixedPath_limit hc₀ hc₁ hw (hpLim.comp (tendsto_add_atTop_nat M)) hAll
    (hD2Lim.comp (tendsto_add_atTop_nat M)) hD₂ hd₁ v₀ v hV hEnd₀ hDGap _
    (lt_min hT (Tstar_pos hD₂ hGap₀ hEnd₀)) (min_le_right _ _) ?_
  refine Eventually.of_forall fun j => ?_
  obtain ⟨hn, hnk, hρ, hj1, hj1le, _, hj2, hj2p⟩ := hCode (j + M)
  have hEndJ : D2Seq (j + M) < (v j).u w := by rw [hV j]; exact (hDGap j).2
  let Tε := min T (Tstar (v₀.u w) D2)
  let Tj := min Tε (Tstar (v₀.u w) (D2Seq (j + M)))
  have hTj : 0 < Tj :=
    lt_min (lt_min hT (Tstar_pos hD₂ hGap₀ hEnd₀))
      (Tstar_pos (hDGap j).1 (hDGap j).2 hEnd₀)
  have hTj_le : Tj ≤ Tstar ((v j).u w) (D2Seq (j + M)) := by
    rw [hV j]
    exact min_le_right _ _
  have hFinite := theorem4_part_a_finite_code_actual (code (j + M)) hn hnk hP hN1 hN12
    hρ hj1 hj1le hj2 hj2p (v j) hEndJ Tj hTj hTj_le
  simpa only [hV j, compressionLhsIntegrand, compressionRhsIntegrand, Function.comp_apply,
    pSeq, bSeq, Tj, Tε, w] using hFinite

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
