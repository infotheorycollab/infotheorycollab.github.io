import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.GenieError
import InfoTheory.Known.Entropy

/-!
# Binary Fano inequality for the synthetic SC channels

For a family of posterior cells with total mass one, the mass-weighted
posterior entropy is at most the binary entropy of the total Bayes error
(Jensen for the concave binary entropy). Applied to the synthetic channel at
an information index, this bounds its entropy by `h₂` of the block error.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

/-- Binary Fano inequality on a finite family of posterior cells. -/
theorem sum_posteriorCellEntropy_le_binaryEntropy {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hsum : ∑ i ∈ s, (a i + b i) = 1) :
    ∑ i ∈ s, posteriorCellEntropy (a i) (b i) ≤ binaryEntropy (∑ i ∈ s, min (a i) (b i)) := by
  set w : ι → ℝ := fun i => a i + b i
  set p : ι → ℝ := fun i => min (a i) (b i) / (a i + b i)
  have hw : ∀ i ∈ s, 0 ≤ w i := fun i hi => add_nonneg (ha i hi) (hb i hi)
  have hp : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨div_nonneg (le_min (ha i hi) (hb i hi)) (hw i hi), ?_⟩
    rcases (hw i hi).eq_or_lt with h | h
    · have h0 : a i + b i = 0 := by simpa [w] using h.symm
      simp [p, h0]
    · exact (div_le_one h).mpr (by linarith [min_le_left (a i) (b i), hb i hi])
  have hwp : ∀ i ∈ s, w i * p i = min (a i) (b i) := by
    intro i hi
    rcases (hw i hi).eq_or_lt with h | h
    · have ha0 : a i = 0 := by linarith [ha i hi, hb i hi, show a i + b i = 0 from h.symm]
      have hb0 : b i = 0 := by linarith [ha i hi, hb i hi, show a i + b i = 0 from h.symm]
      simp [w, p, ha0, hb0]
    · exact mul_div_cancel₀ _ h.ne'
  have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum hw hsum hp
  simp only [smul_eq_mul] at hJ
  have hsp : ∑ i ∈ s, w i * p i = ∑ i ∈ s, min (a i) (b i) := Finset.sum_congr rfl hwp
  rw [hsp] at hJ
  have hm₀ : 0 ≤ ∑ i ∈ s, min (a i) (b i) :=
    Finset.sum_nonneg fun i hi => le_min (ha i hi) (hb i hi)
  have hm₁ : ∑ i ∈ s, min (a i) (b i) ≤ 1 :=
    hsum ▸ Finset.sum_le_sum fun i hi => (min_le_left _ _).trans (le_add_of_nonneg_right (hb i hi))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Known.binaryEntropy_eq_binEntropy hm₀ hm₁, le_div_iff₀ hlog, Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hJ
  unfold posteriorCellEntropy
  rw [Known.binaryEntropy_eq_binEntropy (hp i hi).1 (hp i hi).2]
  field_simp
  simp only [w]
  ring

/-- Binary entropy is nondecreasing on `[0, 1/2]`. -/
theorem binaryEntropy_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binaryEntropy x ≤ binaryEntropy y := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Known.binaryEntropy_eq_binEntropy hx (by linarith),
    Known.binaryEntropy_eq_binEntropy (hx.trans hxy) (by linarith)]
  refine div_le_div_of_nonneg_right ?_ hlog.le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩
    ⟨hx.trans hxy, by norm_num at hy ⊢; linarith⟩ hxy

variable {ℓ m : ℕ}

theorem tensorLikelihood_nonneg (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (t : Fin (ℓ ^ m)) (y : ChannelOutput W ℓ m) (pre : Fin t.val → ZMod 2) (b : ZMod 2) :
    0 ≤ tensorLikelihood hℓ G W t y pre b := by
  classical
  unfold tensorLikelihood
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => W.channel.nonneg _ _
  · exact le_rfl

/-- The synthetic likelihoods have total mass `2^N`. -/
theorem tensorLikelihood_total (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (t : Fin (ℓ ^ m)) :
    ∑ y : ChannelOutput W ℓ m, ∑ pre : Fin t.val → ZMod 2,
      (tensorLikelihood hℓ G W t y pre 0 + tensorLikelihood hℓ G W t y pre 1) =
        (Fintype.card (PolarWord ℓ m) : ℝ) := by
  classical
  have hy (y : ChannelOutput W ℓ m) :
      ∑ pre : Fin t.val → ZMod 2,
        (tensorLikelihood hℓ G W t y pre 0 + tensorLikelihood hℓ G W t y pre 1) =
        ∑ u, polarWeight G W u y := by
    have h := likelihood_weighted_sum hℓ G W t y (fun _ => 1)
    simp only [mul_one] at h
    rw [← h, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun pre _ => (zmodTwo_sum _).symm
  simp_rw [hy]
  rw [Finset.sum_comm]
  simp [polarWeight_sum_one]

private theorem half_cell_scale (a b c : ℝ) :
    (1 / 2) * posteriorCellEntropy ((2 / c) * a) ((2 / c) * b) =
      posteriorCellEntropy (a / c) (b / c) := by
  rw [show (2 / c) * a = 2 * (a / c) by ring, show (2 / c) * b = 2 * (b / c) by ring,
    posteriorCellEntropy_mul (by norm_num)]
  ring

/-- The entropy of the synthetic channel at index `t`, written with the
likelihoods normalized by the number of message words. -/
theorem tensorEntropy_eq_cells (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (t : Fin (ℓ ^ m)) :
    tensorEntropy hℓ G W t =
      ∑ o : ChannelOutput W ℓ m × (Fin t.val → ZMod 2),
        posteriorCellEntropy
          (tensorLikelihood hℓ G W t o.1 o.2 0 / (Fintype.card (PolarWord ℓ m) : ℝ))
          (tensorLikelihood hℓ G W t o.1 o.2 1 / (Fintype.card (PolarWord ℓ m) : ℝ)) := by
  unfold tensorEntropy
  have hn : bitNormalizer (ℓ ^ m) = 2 / (Fintype.card (PolarWord ℓ m) : ℝ) := by
    simp [bitNormalizer, PolarWord, Fintype.card_pi_const, ZMod.card]
  rw [Finset.mul_sum, hn]
  exact Finset.sum_congr rfl fun o _ => half_cell_scale _ _ _

/-- Fano for the synthetic channel: its entropy is at most the binary entropy
of the uniform-message genie error of any SC decision. -/
theorem tensorEntropy_le_binaryEntropy_bitError (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (dec : Decoder W ℓ m) (hdec : IsSCDecision hℓ G W dec) (t : Fin (ℓ ^ m)) :
    tensorEntropy hℓ G W t ≤ binaryEntropy (uniformBitError hℓ G W dec t) := by
  classical
  set c : ℝ := (Fintype.card (PolarWord ℓ m) : ℝ)
  have hc : 0 < c := by simp only [c]; exact_mod_cast Fintype.card_pos
  rw [tensorEntropy_eq_cells, uniformBitError_eq_min hℓ G W dec hdec]
  have hmin : (1 / c) * ∑ y : ChannelOutput W ℓ m, ∑ pre : Fin t.val → ZMod 2,
      min (tensorLikelihood hℓ G W t y pre 0) (tensorLikelihood hℓ G W t y pre 1) =
      ∑ o : ChannelOutput W ℓ m × (Fin t.val → ZMod 2),
        min (tensorLikelihood hℓ G W t o.1 o.2 0 / c) (tensorLikelihood hℓ G W t o.1 o.2 1 / c) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [min_div_div_right hc.le]
    ring
  rw [hmin]
  refine sum_posteriorCellEntropy_le_binaryEntropy _ _ _
    (fun o _ => div_nonneg (tensorLikelihood_nonneg hℓ G W t _ _ _) hc.le)
    (fun o _ => div_nonneg (tensorLikelihood_nonneg hℓ G W t _ _ _) hc.le) ?_
  have htot := tensorLikelihood_total hℓ G W t
  rw [Fintype.sum_prod_type]
  simp_rw [← add_div, ← Finset.sum_div]
  rw [htot, div_self hc.ne']

/-- At an information index, the synthetic channel of a standard SC decoder
has entropy at most `h₂(ε)` once the block error is at most `ε ≤ 1/2`. -/
theorem tensorEntropy_le_of_blockError_le (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (A : Finset (Fin m → Fin ℓ)) (dec : Decoder W ℓ m)
    (hdec : IsStandardSC hℓ G W dec) (t : Fin (ℓ ^ m)) (ht : polarIdx ℓ m hℓ t ∈ A)
    {ε : ℝ} (hε : blockError hℓ G A W dec ≤ ε) (hε₂ : ε ≤ 1 / 2) :
    tensorEntropy hℓ G W t ≤ binaryEntropy ε := by
  have h₁ := tensorEntropy_le_binaryEntropy_bitError hℓ G W dec hdec.1 t
  have h₂ := uniformBitError_le_blockError hℓ G W A dec hdec t ht
  have h₀ : 0 ≤ uniformBitError hℓ G W dec t :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => bitErrorGiven_nonneg hℓ G W dec t u)
  exact h₁.trans (binaryEntropy_le_of_le h₀ (h₂.trans hε) hε₂)

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
