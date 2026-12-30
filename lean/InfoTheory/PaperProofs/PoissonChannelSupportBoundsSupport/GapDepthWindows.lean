import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthWindowNonzero
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen

/-! The attained max–min depth and the corresponding finite window witnesses. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

noncomputable def rootWindowMaximum (f : ℝ → ℂ) (s : ℝ) : ℝ :=
  sSup ((fun t => ‖f t‖) '' Icc (s - 1 / 2) (s + 1 / 2))

noncomputable def rootGapDepth (f : ℝ → ℂ) (lo hi : ℝ) : ℝ :=
  sSup ((fun s => -Real.log (rootWindowMaximum f s)) '' Icc (lo + 1 / 2) (hi - 1 / 2))

noncomputable def poissonRootGapDepth {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) : ℝ :=
  rootGapDepth (fun t => complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ))
    (rootCoord lam₀) (rootCoord (A + lam₀))

private theorem continuous_rootWindowMaximum {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (rootWindowMaximum f) := by
  let J := ↥(Icc (-1 / 2 : ℝ) (1 / 2))
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : C(ℝ × J, ℂ) := ⟨fun x => f (x.1 + (x.2 : ℝ)),
    hf.comp (continuous_fst.add (continuous_subtype_val.comp continuous_snd))⟩
  have hEq (s : ℝ) : ‖g.curry s‖ = rootWindowMaximum f s := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    change sSup (range fun v : J => ‖f (s + (v : ℝ))‖) =
      sSup ((fun t => ‖f t‖) '' Icc (s - 1 / 2) (s + 1 / 2))
    congr 1
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      have hv : (v : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := v.2
      exact ⟨s + (v : ℝ), ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t - s, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
      change ‖f (s + (t - s))‖ = ‖f t‖
      rw [show s + (t - s) = t by ring]
  rw [show rootWindowMaximum f = (fun s : ℝ => ‖g.curry s‖) from funext fun s => (hEq s).symm]
  exact continuous_norm.comp g.curry.continuous

private theorem rootWindow_maximizer {f : ℝ → ℂ} (hf : Continuous f) (s : ℝ) :
    ∃ t ∈ Icc (s - 1 / 2) (s + 1 / 2), rootWindowMaximum f s = ‖f t‖ ∧
      ∀ v ∈ Icc (s - 1 / 2) (s + 1 / 2), ‖f v‖ ≤ ‖f t‖ := by
  let J := Icc (s - 1 / 2) (s + 1 / 2)
  have hJ : J.Nonempty := ⟨s, ⟨by linarith, by linarith⟩⟩
  obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn hJ hf.norm.continuousOn
  have hle (v : ℝ) (hv : v ∈ J) : ‖f v‖ ≤ ‖f t‖ := isMaxOn_iff.mp htmax v hv
  have hbd : BddAbove ((fun t => ‖f t‖) '' J) :=
    ⟨‖f t‖, fun _ ⟨v, hv, heq⟩ => heq ▸ hle v hv⟩
  refine ⟨t, ht, ?_, hle⟩
  change sSup ((fun t => ‖f t‖) '' J) = ‖f t‖
  exact le_antisymm (csSup_le (hJ.image _) fun _ ⟨v, hv, heq⟩ => heq ▸ hle v hv)
    (le_csSup hbd ⟨t, ht, rfl⟩)

/-- Each window has a finite logarithmic minimum, and the largest of those minima is attained. -/
theorem attained_root_gap_depth {f : ℝ → ℂ} {lo hi : ℝ} (hf : Continuous f) (hlen : 1 ≤ hi - lo)
    (hnonzero : ∀ s ∈ Icc (lo + 1 / 2) (hi - 1 / 2),
      ∃ t ∈ Icc (s - 1 / 2) (s + 1 / 2), f t ≠ 0) :
    let J := Icc (lo + 1 / 2) (hi - 1 / 2)
    let Λ := rootGapDepth f lo hi
    (∀ s ∈ J, ∃ t ∈ Icc (s - 1 / 2) (s + 1 / 2), f t ≠ 0 ∧
      Real.log (1 / ‖f t‖) ≤ Λ ∧
      ∀ v ∈ Icc (s - 1 / 2) (s + 1 / 2), f v ≠ 0 → Real.log (1 / ‖f t‖) ≤ Real.log (1 / ‖f v‖)) ∧
    ∃ s ∈ J, ∃ t ∈ Icc (s - 1 / 2) (s + 1 / 2), f t ≠ 0 ∧
      Real.log (1 / ‖f t‖) = Λ ∧
      ∀ v ∈ Icc (s - 1 / 2) (s + 1 / 2), f v ≠ 0 → Λ ≤ Real.log (1 / ‖f v‖) := by
  intro J Λ
  let W := rootWindowMaximum f
  let d (s : ℝ) := -Real.log (W s)
  have hWc : Continuous W := continuous_rootWindowMaximum hf
  have hJ : J.Nonempty := nonempty_Icc.mpr (by linarith only [hlen])
  have hW (s : ℝ) (hs : s ∈ J) : 0 < W s := by
    obtain ⟨v, hv, hnv⟩ := hnonzero s hs
    obtain ⟨t, _, ht, hle⟩ := rootWindow_maximizer hf s
    exact ((norm_pos_iff.mpr hnv).trans_le (hle v hv)).trans_eq ht.symm
  have hdc : ContinuousOn d J := by
    intro s hs
    exact (((Real.continuousAt_log (hW s hs).ne').comp hWc.continuousAt).neg).continuousWithinAt
  obtain ⟨s₀, hs₀, hm⟩ := isCompact_Icc.exists_isMaxOn hJ hdc
  have hle (s : ℝ) (hs : s ∈ J) : d s ≤ d s₀ := isMaxOn_iff.mp hm s hs
  have hΛ : Λ = d s₀ := by
    change sSup (d '' J) = d s₀
    have hbd : BddAbove (d '' J) := ⟨d s₀, fun _ ⟨s, hs, heq⟩ => heq ▸ hle s hs⟩
    exact le_antisymm (csSup_le (hJ.image _) fun _ ⟨s, hs, heq⟩ => heq ▸ hle s hs)
      (le_csSup hbd ⟨s₀, hs₀, rfl⟩)
  have hmin (s : ℝ) (hs : s ∈ J) : ∃ t ∈ Icc (s - 1 / 2) (s + 1 / 2), f t ≠ 0 ∧
      Real.log (1 / ‖f t‖) = d s ∧
      ∀ v ∈ Icc (s - 1 / 2) (s + 1 / 2), f v ≠ 0 → d s ≤ Real.log (1 / ‖f v‖) := by
    obtain ⟨t, ht, heq, htmax⟩ := rootWindow_maximizer hf s
    have htn : f t ≠ 0 := norm_pos_iff.mp ((hW s hs).trans_eq heq)
    refine ⟨t, ht, htn, ?_, fun v hv hn => ?_⟩
    · rw [one_div, Real.log_inv, ← heq]
    · rw [one_div, Real.log_inv]
      exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hn) ((htmax v hv).trans_eq heq.symm))
  constructor
  · intro s hs
    obtain ⟨t, ht, hn, heq, hminv⟩ := hmin s hs
    exact ⟨t, ht, hn, heq.le.trans ((hle s hs).trans_eq hΛ.symm), fun v hv hnv => heq.le.trans (hminv v hv hnv)⟩
  · obtain ⟨t, ht, hn, heq, hminv⟩ := hmin s₀ hs₀
    exact ⟨s₀, hs₀, t, ht, hn, heq.trans hΛ.symm, fun v hv hnv => hΛ.le.trans (hminv v hv hnv)⟩

/-- The printed Poisson gap depth supplies a nonzero witness in every window. -/
theorem poissonRootGapDepth_witness {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 1 ≤ A)
    (opt : ShamaiOptimizer lam₀ A) (hlen : 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀) :
    ∀ s : ℝ, rootCoord lam₀ + 1 / 2 ≤ s → s ≤ rootCoord (A + lam₀) - 1 / 2 →
      ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
        complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 ∧
        Real.log (1 / ‖complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ)‖) ≤
          poissonRootGapDepth opt := by
  have hn (s : ℝ) (hs : s ∈ Icc (rootCoord lam₀ + 1 / 2) (rootCoord (A + lam₀) - 1 / 2)) :
      ∃ t ∈ Icc (s - 1 / 2) (s + 1 / 2),
        complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 := by
    have hroot : 0 ≤ rootCoord lam₀ := by unfold rootCoord; positivity
    have hs₀ : 1 / 2 ≤ s := by linarith only [hs.1, hroot]
    obtain ⟨t, ht, hν⟩ := poisson_real_root_gap_nonzero_in_window hlam hA opt (s := s) hs₀
    exact ⟨t, Ioo_subset_Icc_self ht, hν⟩
  obtain ⟨hw, _⟩ := attained_root_gap_depth (continuous_poisson_real_root_gap hlam (zero_lt_one.trans_le hA) opt)
    hlen hn
  intro s hs₁ hs₂
  obtain ⟨t, ht, hne, hle, _⟩ := hw s ⟨hs₁, hs₂⟩
  exact ⟨t, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩, hne, hle⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for result in #[``InfoTheory.PaperProofs.PoissonChannelSupportBounds.attained_root_gap_depth,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonRootGapDepth_witness] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
