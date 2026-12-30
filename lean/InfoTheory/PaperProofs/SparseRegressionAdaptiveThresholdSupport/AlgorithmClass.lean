import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Converse
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Achievability

/-! The off-diagonal clause of Lemma 1, and the fact that Algorithm 1 belongs to the class of Definition 1:
its screening trajectory up to the first halting round is an oracle-batch sequence, it respects the
false-selection budget, and so it stalls for `c > c_*`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- Lemma 1, last clause: on the event of Lemma 1, off-diagonal blocks obey the same radii. -/
theorem gram_offDiagonal {k s : ℕ} {σ : ℝ} {S I J : Finset (Fin p)} {ω : Sample n p} (hω : ω ∈ GramEvent k σ S)
    (hs : 1 ≤ s) (hsk : s ≤ k) (hd : Disjoint I J) (hc : (I ∪ J).card ≤ s) :
    ‖gramBlock ω.1 I J‖ ≤ gramDelta n s p ∧ (I ∪ J ⊆ S → ‖gramBlock ω.1 I J‖ ≤ gramDelta n s k) :=
  ⟨offDiagonal_le hd subset_union_left subset_union_right (hω.2.1 s hs hsk _ hc),
    fun h => offDiagonal_le hd subset_union_left subset_union_right (hω.1 s hs hsk _ h hc)⟩

/-- The screening trajectory, stopped at any round before which every step was strict, is an oracle-batch
sequence. -/
theorem screeningActive_oracleBatch (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (t : ℝ) {R : ℕ}
    (hR : ∀ r < R, screeningActive X y t univ (r+1) ≠ screeningActive X y t univ r) :
    OracleBatch X y t R (screeningActive X y t univ) := by
  have hsub (r : ℕ) : screeningActive X y t univ r ⊆ screeningActive X y t univ (r+1) := fun j hj =>
    mem_screeningStep.mpr (Or.inl hj)
  refine ⟨rfl, fun r hr => (hsub r).ssubset_of_ne (hR r hr).symm, fun r hr h => hR r hr ?_, fun r hr j hj => ?_⟩
  · change screeningStep X y t univ _ = _
    unfold screeningStep
    simp only [h, if_true]
  · rcases mem_screeningStep.mp (mem_sdiff.mp hj).1 with h | h
    · exact absurd h (mem_sdiff.mp hj).2
    · exact h.2.2.2

/-- Every active set of Algorithm 1 is a term of an oracle-batch sequence (Definition 1). -/
theorem algorithmOne_in_class (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (t : ℝ) (r : ℕ) :
    ∃ R ≤ r, OracleBatch X y t R (screeningActive X y t univ) ∧
      screeningActive X y t univ R = screeningActive X y t univ r := by
  classical
  by_cases h : ∃ s, s < r ∧ screeningActive X y t univ (s+1) = screeningActive X y t univ s
  · have h1 := Nat.find_spec h
    refine ⟨Nat.find h, h1.1.le, screeningActive_oracleBatch X y t fun s hs he =>
      Nat.find_min h hs ⟨hs.trans h1.1, he⟩, ?_⟩
    have hfix : ∀ m, screeningActive X y t univ (Nat.find h + m) = screeningActive X y t univ (Nat.find h) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        change screeningStep X y t univ (screeningActive X y t univ (Nat.find h + m)) = _
        rw [ih]; exact h1.2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1.1.le
    exact (hfix m).symm.trans (congrArg (screeningActive X y t univ) hm.symm)
  · push Not at h
    exact ⟨r, le_rfl, screeningActive_oracleBatch X y t h, rfl⟩

/-- For `c > c_*` the screening stage of Algorithm 1 itself stalls below `⌈ka⌉` true selections at every round,
with probability `1 - o(1)` uniformly over the supports. -/
theorem algorithmOne_stalls {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) {c : ℝ}
    (hc : criticalConstant < c) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | ∀ r ≤ roundsMax p (k p),
        (activeSet (k p) S ω r ∩ S).card < ⌈(k p : ℝ) * parA p (k p)⌉₊}) := by
  refine ((oracle_batch_converse h hα hc).inter (falseSelections_whp h.k_pos h.small (noiseLevel α))).mono
    (Eventually.of_forall fun p S _ ω hω r hr => ?_)
  obtain ⟨R, hRr, hO, he⟩ := algorithmOne_in_class ω.1 (observation S ω) (parT p (k p)) r
  have h1 := hω.1 R _ hO (fun s hs => ?_) R le_rfl
  · rw [he] at h1; exact h1
  · refine le_trans ?_ hω.2
    exact_mod_cast card_le_card (sdiff_subset_sdiff
      (activeSet_mono (k p) S ω ((hs.trans hRr).trans hr)) le_rfl)

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
