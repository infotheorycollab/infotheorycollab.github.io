import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.MixedHistoryEntropy

/-! The deleted-coordinate history and the padded time-sharing auxiliary give the same conditioning. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof

variable {n : ℕ}

private def padHistory (i : Fin (n + 1)) (r : Fin n → ℝ) : RelayAuxiliary (n + 1) :=
  (i, fun j ↦ if j < i then Fin.insertNth (α := fun _ ↦ ℝ) i 0 r j else 0,
    fun j ↦ if i < j then Fin.insertNth (α := fun _ ↦ ℝ) i 0 r j else 0)

private theorem measurable_insertHistory (i : Fin (n + 1)) :
    Measurable (fun r : Fin n → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 0 r) := by
  apply measurable_pi_iff.mpr
  intro j
  cases j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same]; exact measurable_const
  | p j => simp only [Fin.insertNth_apply_succAbove]; exact measurable_pi_apply j

private theorem measurable_padHistory (i : Fin (n + 1)) : Measurable (padHistory i) := by
  unfold padHistory
  apply measurable_const.prodMk
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro j
    by_cases h : j < i
    · simp only [h, ite_true]
      exact (measurable_pi_apply j).comp (measurable_insertHistory i)
    · simp only [h, ite_false]
      exact measurable_const
  · apply measurable_pi_iff.mpr
    intro j
    by_cases h : i < j
    · simp only [h, ite_true]
      exact (measurable_pi_apply j).comp (measurable_insertHistory i)
    · simp only [h, ite_false]
      exact measurable_const

private def recoverHistory (i : Fin (n + 1)) (v : RelayAuxiliary (n + 1)) (j : Fin n) : ℝ :=
  if i.succAbove j < i then v.2.1 (i.succAbove j) else v.2.2 (i.succAbove j)

private theorem measurable_recoverHistory (i : Fin (n + 1)) : Measurable (recoverHistory i) := by
  apply measurable_pi_iff.mpr
  intro j
  unfold recoverHistory
  by_cases h : i.succAbove j < i
  · simp only [h, ite_true]
    exact (measurable_pi_apply (i.succAbove j)).comp (measurable_fst.comp measurable_snd)
  · simp only [h, ite_false]
    exact (measurable_pi_apply (i.succAbove j)).comp (measurable_snd.comp measurable_snd)

private theorem recover_padHistory (i : Fin (n + 1)) (r : Fin n → ℝ) :
    recoverHistory i (padHistory i r) = r := by
  funext j
  have hNe : i.succAbove j ≠ i := Fin.succAbove_ne i j
  rcases lt_or_gt_of_ne hNe with h | h
  · simp [recoverHistory, padHistory, h]
  · simp [recoverHistory, padHistory, h, (not_lt_of_gt h)]

/-- The mixed history with both blocks explicitly padded and the sampled time recorded. -/
def fixedMixedAuxiliary {Ω : Type*} (relay dest : Ω → Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (p : Ω) : RelayAuxiliary (n + 1) :=
  (i, fun j ↦ if j < i then relay p j else 0, fun j ↦ if i < j then dest p j else 0)

private theorem pad_mixedBlockRest {Ω : Type*} (relay dest : Ω → Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (p : Ω) :
    padHistory i (mixedBlockRest relay dest i p) = fixedMixedAuxiliary relay dest i p := by
  have get (j : Fin (n + 1)) (hj : j ≠ i) :
      Fin.insertNth (α := fun _ ↦ ℝ) i 0 (mixedBlockRest relay dest i p) j = mixedBlockOutput relay dest i.val p j := by
    cases j using Fin.succAboveCases i with
    | x => exact (hj rfl).elim
    | p k => exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i 0 _ k
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    by_cases h : j < i
    · simp only [padHistory, fixedMixedAuxiliary, h, ite_true, get j h.ne]
      exact if_pos (show j.val < i.val from h)
    · simp [padHistory, fixedMixedAuxiliary, h]
  · funext j
    by_cases h : i < j
    · simp only [padHistory, fixedMixedAuxiliary, h, ite_true, get j h.ne']
      exact if_neg (show ¬ j.val < i.val from not_lt_of_gt h)
    · simp [padHistory, fixedMixedAuxiliary, h]

/-- The exact conditional entropy is unchanged by using the manuscript's padded
auxiliary in place of a block with the selected coordinate deleted. -/
theorem mixed_auxiliary_entropy_and_finiteness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (relay dest : Ω → Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (hr : Measurable relay) (hd : Measurable dest) (y : Ω → ℝ) (hy : Measurable y)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (c : ℝ → ℝ)
    (hKL : conditionalReferenceKL (μ.map (fun p ↦ (mixedBlockRest relay dest i p, y p))) Q ≠ ⊤) :
    conditionalReferenceKL (μ.map (fun p ↦ (fixedMixedAuxiliary relay dest i p, y p))) Q ≠ ⊤ ∧
    conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay dest i p, y p))) Q c =
      conditionalReferenceEntropy (μ.map (fun p ↦ (fixedMixedAuxiliary relay dest i p, y p))) Q c := by
  let P := μ.map (fun p ↦ (mixedBlockRest relay dest i p, y p))
  let U := μ.map (fun p ↦ (fixedMixedAuxiliary relay dest i p, y p))
  have hRest : Measurable (mixedBlockRest relay dest i) := by
    apply measurable_pi_iff.mpr
    intro j
    let k := i.succAbove j
    change Measurable (fun p ↦ if k.val < i.val then relay p k else dest p k)
    by_cases hk : k.val < i.val
    · simp only [hk, ite_true]
      exact (measurable_pi_apply k).comp hr
    · simp only [hk, ite_false]
      exact (measurable_pi_apply k).comp hd
  have hU : P.map (Prod.map (padHistory i) id) = U := by
    dsimp only [P, U]
    rw [Measure.map_map ((measurable_padHistory i).prodMap measurable_id) (hRest.prodMk hy)]
    congr 1
    funext p
    exact Prod.ext (pad_mixedBlockRest relay dest i p) rfl
  have hP : U.map (Prod.map (recoverHistory i) id) = P := by
    rw [← hU, Measure.map_map ((measurable_recoverHistory i).prodMap measurable_id)
      ((measurable_padHistory i).prodMap measurable_id)]
    have he : Prod.map (recoverHistory i) id ∘ Prod.map (padHistory i) id =
        (id : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ) := by
      funext p
      exact Prod.ext (recover_padHistory i p.1) rfl
    rw [he, Measure.map_id]
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hRest.prodMk hy).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure U := hU ▸ (Measure.isProbabilityMeasure_map_iff
    ((measurable_padHistory i).prodMap measurable_id).aemeasurable).mpr inferInstance
  have hUKL : conditionalReferenceKL U Q ≠ ⊤ := by
    rw [← hU]
    exact ne_top_of_le_ne_top hKL (conditionalReferenceKL_coarsen P Q (padHistory i) (measurable_padHistory i))
  have h₁ := conditionalReferenceEntropy_coarsen P Q c (padHistory i) (measurable_padHistory i) hKL
  have h₂ := conditionalReferenceEntropy_coarsen U Q c (recoverHistory i) (measurable_recoverHistory i) hUKL
  rw [hU] at h₁
  rw [hP] at h₂
  exact ⟨hUKL, le_antisymm h₁ h₂⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
