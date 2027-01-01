import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseDecoder
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ExpansionCorner

/-! Passage from code sequences to the operational strong-receiver slice. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A sequence converging in bandwidth ratio and strong-receiver MMSE
gives an achievable pair at any positive upper bound on the weak MMSE
liminf. The same code samples admit actual MMSE decoders. -/
theorem achievableRegion2_of_receiverMmse_liminf {P N1 N2 b D1 D2 : ℝ}
    {k n : ℕ → ℕ} (hk : ∀ m, 0 < k m) (hn : ∀ m, 0 < n m)
    (code : ∀ m, JsccCode 2 P (noisePair N1 N2) (k m) (n m))
    (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hRatio : Tendsto (fun m => (n m : ℝ) / (k m : ℝ)) atTop (𝓝 b))
    (hStrong : Tendsto (fun m => (code m).receiverMmse 0) atTop (𝓝 D1))
    (hWeak : Filter.liminf (fun m => ((code m).receiverMmse 1 : EReal)) atTop ≤ (D2 : EReal)) :
    (D1, D2) ∈ AchievableRegion2 P N1 N2 b := by
  change distPair D1 D2 ∈ AchievableRegionK P (noisePair N1 N2) b
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · simpa [distPair] using hD1
    · simpa [distPair] using hD2
  · intro ε hε
    have hWeakLt : Filter.liminf (fun m => ((code m).receiverMmse 1 : EReal)) atTop <
        ((D2 + ε : ℝ) : EReal) := hWeak.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right D2 hε))
    have hOften : ∃ᶠ m in atTop, ((code m).receiverMmse 1 : EReal) < ((D2 + ε : ℝ) : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hWeakLt
    obtain ⟨a, ha⟩ := Metric.tendsto_atTop.mp hRatio ε hε
    obtain ⟨c, hc⟩ := Metric.tendsto_atTop.mp hStrong ε hε
    obtain ⟨m, hwm, ham, hcm⟩ :=
      ((hOften.and_eventually ((eventually_ge_atTop a).and (eventually_ge_atTop c))).exists)
    have hbw := ha m ham
    have hsm := hc m hcm
    rw [Real.dist_eq] at hbw hsm
    refine ⟨k m, n m, hk m, hn m, (code m).withMmseDecoders, hbw, fun j => ?_⟩
    rw [JsccCode.withMmseDecoders_distortion]
    fin_cases j
    · change (code m).receiverMmse 0 ≤ D1 + ε
      linarith only [(abs_lt.mp hsm).2]
    · change (code m).receiverMmse 1 ≤ D2 + ε
      exact (EReal.coe_lt_coe_iff.mp hwm).le

/-- The operational strong-user converse controls the liminf of actual
weak-receiver MMSEs, even if the latter has no limit. -/
theorem receiverMmse_liminf_ge_of_strongCorner {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {k n : ℕ → ℕ}
    (hk : ∀ m, 0 < k m) (hn : ∀ m, 0 < n m)
    (code : ∀ m, JsccCode 2 P (noisePair N1 N2) (k m) (n m))
    (hRatio : Tendsto (fun m => (n m : ℝ) / (k m : ℝ)) atTop (𝓝 b))
    (hStrong : Tendsto (fun m => (code m).receiverMmse 0) atTop (𝓝 (p2pLimit P N1 b)))
    (hCorner : ∀ D2, (p2pLimit P N1 b, D2) ∈ AchievableRegion2 P N1 N2 b →
      N2 / (P + N2) ≤ D2) :
    ((N2 / (P + N2) : ℝ) : EReal) ≤
      Filter.liminf (fun m => ((code m).receiverMmse 1 : EReal)) atTop := by
  let L := Filter.liminf (fun m => ((code m).receiverMmse 1 : EReal)) atTop
  let C := N2 / (P + N2)
  have hN2 := hN1.trans hN12
  have hC : 0 < C := div_pos hN2 (add_pos hP hN2)
  change (C : EReal) ≤ L
  by_contra! hLC
  have hMax : max ((0 : ℝ) : EReal) L < (C : EReal) := max_lt (EReal.coe_lt_coe_iff.mpr hC) hLC
  obtain ⟨v, hvLow, hvHigh⟩ := exists_between hMax
  have hvTop : v ≠ ⊤ := ne_of_lt (hvHigh.trans (EReal.coe_lt_top C))
  have hvBot : v ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans ((le_max_left _ _).trans_lt hvLow))
  have hvReal := EReal.coe_toReal hvTop hvBot
  have hPos : 0 < v.toReal := by
    apply EReal.coe_lt_coe_iff.mp
    rw [hvReal]
    exact (le_max_left _ _).trans_lt hvLow
  have hWeak : L ≤ (v.toReal : EReal) := by
    rw [hvReal]
    exact (le_max_right _ _).trans hvLow.le
  have hBound : v.toReal < C := by
    apply EReal.coe_lt_coe_iff.mp
    rwa [hvReal]
  have hAch := achievableRegion2_of_receiverMmse_liminf hk hn code
    (p2pLimit_pos hP hN1) hPos hRatio hStrong hWeak
  exact (not_lt_of_ge (hCorner v.toReal hAch)) hBound

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
