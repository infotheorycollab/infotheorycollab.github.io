import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianClosedFormFinite
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianClosedFormRadicalLimit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionCodeSequence
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianVarianceExtremaContinuity

/-! Passage of the finite closed-form bound to arbitrary achievable distortions. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The zero decoder caps the first stated distortion at one and preserves
achievability of the original weak distortion at the same bandwidth. -/
theorem achievableRegion2_cap_first {P N1 N2 b D1 D2 : ℝ}
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b) :
    (min 1 D1, D2) ∈ AchievableRegion2 P N1 N2 b := by
  by_cases hD : D1 ≤ 1
  · rwa [min_eq_right hD]
  rw [min_eq_left (le_of_not_ge hD)]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simp [distPair]
    · simpa [distPair] using hAch.1 1
  · intro ε hε
    obtain ⟨k, n, hk, hn, code, hRatio, hDist⟩ := hAch.2 ε hε
    refine ⟨k, n, hk, hn, code.withZeroDecoderAt 0, hRatio, fun i => ?_⟩
    fin_cases i
    · change (code.withZeroDecoderAt 0).distortion 0 ≤ 1 + ε
      rw [code.withZeroDecoderAt_distortion_eq_one hk 0]
      exact le_add_of_nonneg_right hε.le
    · change (code.withZeroDecoderAt 0).distortion 1 ≤ D2 + ε
      rw [code.withZeroDecoderAt_distortion_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simpa [distPair] using hDist 1

/-- The closed-form inequality of Corollary 1(a) for every point in the
actual achievable region, including the zero-excess convention. -/
theorem corollary1_closed_form_actual {P N1 N2 b D1 D2 r u : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) (hb₁ : b < 1)
    (hAch : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hr : 0 ≤ r) (hrw : r < wParam P N1 N2) (hu : 0 < u) :
    let w := wParam P N1 N2
    let c := cParam P N1
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    let δ := deltaExcess D1 d1
    (1 + r) * (dFn b c r / (1 + u) - D2) ≤
      (w - r) * closedFormKu b D1 D2 d1 d2 u +
      closedFormRadical ((w - r) * (1 + w)) u δ := by
  intro w c d1 d2 δ
  let C := min 1 D1
  let E := D1 - C
  have hE : 0 ≤ E := sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨k, n, code, ρ, caps, ys, hCode, hBLim, hCapLim, hYLim⟩ :=
    achievableRegion2_exists_compressionCodeSequence hP hN1 hb₁ (min_le_left _ _)
      (achievableRegion2_cap_first hAch)
  let x (m : ℕ) := caps m + E
  let B (m : ℕ) := (n m : ℝ) / (k m : ℝ)
  let q1 (m : ℕ) := p2pLimit P N1 (B m)
  let q2 (m : ℕ) := p2pLimit P N2 (B m)
  let e (m : ℕ) := deltaExcess (x m) (q1 m)
  have hN2 := hN1.trans hN12
  have hXLim : Tendsto x atTop (𝓝 D1) := by
    have hCap : Tendsto caps atTop (𝓝 C) := hCapLim
    have hEconst : Tendsto (fun _ : ℕ => E) atTop (𝓝 E) := tendsto_const_nhds
    have hSum : C + E = D1 := by dsimp only [E]; ring
    simpa only [x, hSum] using hCap.add hEconst
  have hPLim {N : ℝ} (hN : 0 < N) :
      Tendsto (fun m => p2pLimit P N (B m)) atTop (𝓝 (p2pLimit P N b)) := by
    have h : Continuous (p2pLimit P N) := by
      unfold p2pLimit
      exact (Real.continuous_const_rpow (by positivity : (1 + P / N) ≠ 0)).comp continuous_neg
    exact h.continuousAt.tendsto.comp hBLim
  have hQ1 := hPLim hN1
  have hQ2 := hPLim hN2
  have hB (j : ℕ) : 0 < B j ∧ B j < 1 := by
    have hn := (hCode j).1
    have hnk := (hCode j).2.1
    have hk : 0 < (k j : ℝ) := Nat.cast_pos.mpr (hn.trans hnk)
    exact ⟨div_pos (Nat.cast_pos.mpr hn) hk, (div_lt_one hk).mpr (Nat.cast_lt.mpr hnk)⟩
  have hx (j : ℕ) : q1 j ≤ x j := (hCode j).2.2.2.2.2.1.trans (le_add_of_nonneg_right hE)
  have hy (j : ℕ) : q2 j ≤ ys j := by
    have hn := (hCode j).1
    have hk := hn.trans (hCode j).2.1
    have h : q2 j ≤ (code j).distortion 1 := by
      simpa [B, q2, noisePair] using (code j).p2pLimit_le_distortion hk hn hP 1
        (by simpa [noisePair] using hN2)
    exact h.trans (hCode j).2.2.2.2.2.2.1
  have hd1 := p2pLimit_pos hP hN1 (b := b)
  have hd2 := p2pLimit_pos hP hN2 (b := b)
  have hx0 := le_of_tendsto_of_tendsto hQ1 hXLim (Eventually.of_forall hx)
  have hy0 := le_of_tendsto_of_tendsto hQ2 hYLim (Eventually.of_forall hy)
  have hULim : Tendsto e atTop (𝓝 δ) := by
    unfold e δ deltaExcess
    exact (Real.continuousAt_log (div_pos (hd1.trans_le hx0) hd1).ne').tendsto.comp
      (hXLim.div hQ1 hd1.ne')
  have he₀ (m : ℕ) : e m ∈ Ici (0 : ℝ) :=
    log_nonneg ((one_le_div (p2pLimit_pos hP hN1)).mpr (hx m))
  have hδ₀ : δ ∈ Ici (0 : ℝ) := log_nonneg ((one_le_div hd1).mpr hx0)
  have hRad := ((closedFormRadical_continuousOn (R := (w - r) * (1 + w)) hu) δ hδ₀).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hULim, Eventually.of_forall he₀⟩)
  have h1u : 0 < 1 + u := add_pos zero_lt_one hu
  have h1u_le : 1 ≤ 1 + u := le_add_of_nonneg_right hu.le
  let Q₁ (m : ℕ) : ℝ × ℝ × ℝ := (B m, x m, q1 m / (1 + u))
  let Q₂ (m : ℕ) : ℝ × ℝ × ℝ := (B m, ys m, q2 m / (1 + u))
  have hP₁ (m : ℕ) : Q₁ m ∈ varianceExtremaDomain :=
    ⟨(hB m).1, (hB m).2, div_pos (p2pLimit_pos hP hN1) h1u,
      (div_le_self (p2pLimit_pos hP hN1).le h1u_le).trans (hx m)⟩
  have hP₂ (m : ℕ) : Q₂ m ∈ varianceExtremaDomain :=
    ⟨(hB m).1, (hB m).2, div_pos (p2pLimit_pos hP hN2) h1u,
      (div_le_self (p2pLimit_pos hP hN2).le h1u_le).trans (hy m)⟩
  have hQ₁ : Tendsto Q₁ atTop (𝓝 (b, D1, d1 / (1 + u))) :=
    hBLim.prodMk_nhds (hXLim.prodMk_nhds (hQ1.div_const _))
  have hQ₂ : Tendsto Q₂ atTop (𝓝 (b, D2, d2 / (1 + u))) :=
    hBLim.prodMk_nhds (hYLim.prodMk_nhds (hQ2.div_const _))
  have hMinus := (xMinus_continuousOn_varianceExtremaDomain (b, D1, d1 / (1 + u))
    ⟨hb, hb₁, div_pos hd1 h1u, (div_le_self hd1.le h1u_le).trans hx0⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hQ₁, Eventually.of_forall hP₁⟩)
  have hPlus := (xPlus_continuousOn_varianceExtremaDomain (b, D2, d2 / (1 + u))
    ⟨hb, hb₁, div_pos hd2 h1u, (div_le_self hd2.le h1u_le).trans hy0⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hQ₂, Eventually.of_forall hP₂⟩)
  have hK : Tendsto (fun m => closedFormKu (B m) (x m) (ys m) (q1 m) (q2 m) u)
      atTop (𝓝 (closedFormKu b D1 D2 d1 d2 u)) := hBLim.mul (hPlus.sub hMinus)
  have hD : Tendsto (fun m => dFn (B m) c r) atTop (𝓝 (dFn b c r)) := by
    have hc : c < 1 := cParam_lt_one hP hN1
    simp_rw [dFn_eq_ratio_rpow hc hr]
    have hBase : 0 < (1 + r * (1 - c)) / (1 + r) :=
      div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr (sub_pos.mpr hc).le))
        (add_pos_of_pos_of_nonneg zero_lt_one hr)
    exact (Real.continuousAt_const_rpow hBase.ne').tendsto.comp hBLim
  refine le_of_tendsto_of_tendsto
    (((hD.div_const _).sub hYLim).const_mul (1 + r))
    ((hK.const_mul (w - r)).add hRad) (Eventually.of_forall fun m => ?_)
  obtain ⟨hn, hnk, hρ, hCap, hCap1, _, hY, _⟩ := hCode m
  have h := corollary1_finite_code_actual (code m) hn hnk hP hN1 hN12 hρ
    (hCap.trans hCap1) (hCap.trans (le_add_of_nonneg_right hE)) hY hr hrw hu
  exact h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
