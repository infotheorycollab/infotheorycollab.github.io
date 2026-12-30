import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail

/-! The two-stage polarization estimate at the sharper BEC contraction factor. -/

open InfoTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A minus observation erases if either component erases. -/
noncomputable def erasureMinus (z : OverlapLabel) : OverlapLabel :=
  ⟨2 * z.val - z.val ^ 2, by
    constructor
    · nlinarith [z.property.1, mul_nonneg z.property.1 (sub_nonneg.mpr z.property.2)]
    · nlinarith [sq_nonneg (1 - z.val)]⟩

/-- A plus observation erases precisely when both components erase. -/
noncomputable def erasurePlus (z : OverlapLabel) : OverlapLabel :=
  ⟨z.val ^ 2, ⟨sq_nonneg _, by
    nlinarith [z.property.2, mul_nonneg z.property.1 (sub_nonneg.mpr z.property.2)]⟩⟩

noncomputable def erasurePath {m : ℕ} (z : OverlapLabel) (w : Word m) : OverlapLabel :=
  syntheticPrefix erasureMinus erasurePlus z (List.ofFn w)

theorem erasurePath_join {s t : ℕ} (z : OverlapLabel) (u : Word s) (v : Word t) :
    erasurePath z (joinWords s t (u, v)) = erasurePath (erasurePath z u) v := by
  have h (u v : List Bool) (z : OverlapLabel) :
      syntheticPrefix erasureMinus erasurePlus z (u ++ v) =
        syntheticPrefix erasureMinus erasurePlus (syntheticPrefix erasureMinus erasurePlus z u) v := by
    induction u generalizing z with
    | nil => rfl
    | cons b u ih => cases b <;> simp [syntheticPrefix, ih]
  change syntheticPrefix erasureMinus erasurePlus z (List.ofFn (Fin.append u v)) = _
  rw [List.ofFn_fin_append, h]
  rfl

private theorem becContraction_mem : Real.sqrt (7/8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr (by norm_num), bec_contraction_factor_lt_decimal.trans (by norm_num)⟩

private theorem entropyEntranceThreshold_le_half_pow (n : ℕ) :
    entropyEntranceThreshold n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold entropyEntranceThreshold
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- At the exact ceiling depths, the BEC is at one of the two small endpoints
except on at most the printed fraction of fair synthetic paths. -/
theorem erasure_twoStage_tail (z : OverlapLabel) {m M : ℝ} (hm : 2 ≤ m)
    (hM : m + 2 ≤ M) :
    let n := polarSuffixDepth M
    let k := polarPrefixDepth (Real.sqrt (7/8 : ℝ)) m n
    wordEventFraction (fun w : Word (k + n) =>
      Real.exp (-M * Real.log 2) ≤ (erasurePath z w).val ∧
      Real.exp (-M * Real.log 2) ≤ 1 - (erasurePath z w).val) ≤ 1 / (2 * m ^ 2) := by
  classical
  let ρ := Real.sqrt (7/8 : ℝ)
  let n := polarSuffixDepth M
  let k := polarPrefixDepth ρ m n
  let middle := fun u : Word k => entropyEntranceThreshold n < (erasurePath z u).val ∧
    entropyEntranceThreshold n < 1 - (erasurePath z u).val
  let failure := fun w : Word (k + n) => Real.exp (-M * Real.log 2) ≤ (erasurePath z w).val ∧
    Real.exp (-M * Real.log 2) ≤ 1 - (erasurePath z w).val
  have hk : (n + 2 + 2 * log2 (2 * m)) / log2 (1 / ρ) ≤ (k : ℝ) := Nat.le_ceil _
  have hn : 12 * log2 (2 * M) ≤ (n : ℝ) := Nat.le_ceil _
  have hfirst : wordEventFraction middle ≤ 1 / (4 * m ^ 2) :=
    polarFirstStage_fraction_le erasureMinus erasurePlus Subtype.val becContraction_mem hm
      (fun U => bec_sqrtEntropyPotential_step U.property) k n hk z
  have hsecond (u : Word k) (hu : ¬middle u) :
      wordEventFraction (fun v => failure (joinWords k n (u, v))) ≤ 1 / (4 * m ^ 2) := by
    let U := erasurePath z u
    by_cases hZ : U.val ≤ entropyEntranceThreshold n
    · apply (wordEventFraction_mono (larger := fun v : Word n =>
        Real.exp (-M * Real.log 2) ≤ (erasurePath U v).val) ?_).trans
      · exact polarEndpoint_fraction_le erasureMinus erasurePlus Subtype.val
          (fun V => V.property.1) (fun V => by dsimp [erasureMinus]; nlinarith [sq_nonneg V.val])
          (fun _ => le_rfl) U n hm hM hn (hZ.trans (entropyEntranceThreshold_le_half_pow n))
      · intro v hv
        simpa only [erasurePath_join] using hv.1
    · have hI : 1 - U.val ≤ entropyEntranceThreshold n := by
        by_contra! h
        exact hu ⟨lt_of_not_ge hZ, h⟩
      apply (wordEventFraction_mono (larger := fun v : Word n =>
        Real.exp (-M * Real.log 2) ≤ 1 - (erasurePath U v).val) ?_).trans
      · exact polarEndpoint_fraction_le_swapped erasureMinus erasurePlus (fun V => 1 - V.val)
          (fun V => sub_nonneg.mpr V.property.2)
          (fun V => by dsimp [erasurePlus]; nlinarith [sq_nonneg (1 - V.val)])
          (fun V => by dsimp [erasureMinus]; ring_nf; exact le_rfl)
          U n hm hM hn (hI.trans (entropyEntranceThreshold_le_half_pow n))
      · intro v hv
        simpa only [erasurePath_join] using hv.2
  have h := wordEventFraction_twoStage middle failure (show 0 ≤ 1 / (4 * m ^ 2) by positivity) hfirst hsecond
  apply h.trans
  rw [← add_div]
  ring_nf
  exact le_rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
