import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser

/-! Constructor for the operational bracketing lemma from a measurable
elapsed-time process with uniform normalized accuracy on its good events. -/

noncomputable section

open Finset MeasureTheory Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The maximum completed phrase count is measurable for measurable elapsed lengths. -/
theorem measurable_phraseCount {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Ω → ℕ) (hS : ∀ m, Measurable (S m)) (n : ℕ) :
    Measurable (phraseCount S n) := by
  let V (ω : Ω) (k : Fin (n + 1)) := S k.val ω
  let g (w : Fin (n + 1) → ℕ) :=
    ((Finset.range (n + 1)).filter (fun k => if hk : k < n + 1 then w ⟨k, hk⟩ ≤ n else False)).sup id
  have hV : Measurable V := Measurable.of_eval fun k => hS k.val
  have hg : Measurable g := Measurable.of_discrete
  rw [show phraseCount S n = g ∘ V by
    funext ω
    unfold phraseCount g
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.1, by simp [h.1, V, h.2]⟩, fun h => ⟨h.1, by simpa [h.1, V] using h.2⟩⟩]
  exact hg.comp hV

private theorem integrable_operational_phraseCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℕ → Ω → ℕ)
    (hS : ∀ m, Measurable (S m)) (s n : ℕ) : Integrable (phraseCost s S n) μ := by
  let C := ∑ k ∈ Finset.range (n + 1), |PosMarkov.idealLZ78Cost s k|
  have hMeas : Measurable (phraseCost s S n) :=
    (Measurable.of_discrete (f := PosMarkov.idealLZ78Cost s)).comp (measurable_phraseCount S hS n)
  refine Integrable.of_bound hMeas.aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, phraseCost]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (PosMarkov.idealLZ78Cost s k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (phraseCount_le_self S n ω)))

/-- A uniform normalized elapsed error on measurable good events
supplies the operational parser argument. Its error sequence is the
supremum of the actual errors on each event with zero adjoined. -/
def operationalParser_of_uniform_elapsed {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (M : PosMarkov s) (B : ℝ → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → ℕ) (hS : ∀ m, Measurable (S m))
    (hS_ge : ∀ m ω, m ≤ S m ω) (hS_mono : ∀ ω, Monotone (fun m => S m ω))
    (hS_bound : ∀ m, ∃ C : ℝ, ∀ ω, (S m ω : ℝ) ≤ C)
    (G : ℕ → Set Ω) (hG : ∀ m, MeasurableSet (G m)) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hProb : ∀ m : ℕ, 1 ≤ m → μ.real (G m)ᶜ ≤ Cf / (m : ℝ) ^ 6)
    (hElapsed : ∀ E > 0, ∀ᶠ m : ℕ in atTop, ∀ ω ∈ G m,
      |M.entropyRate * (S m ω : ℝ) / (m : ℝ) -
        (Real.log (m : ℝ) + B (Real.log (m : ℝ)))| ≤ E) :
    OperationalLZ78Parser (Ω := Ω) M B := by
  let T (m : ℕ) := Real.log (m : ℝ) + B (Real.log (m : ℝ))
  let E (m : ℕ) (ω : Ω) := |M.entropyRate * (S m ω : ℝ) / (m : ℝ) - T m|
  let V (m : ℕ) : Set ℝ := insert 0 (E m '' G m)
  let eta (m : ℕ) := sSup (V m)
  have hNonempty (m : ℕ) : (V m).Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hBound (m : ℕ) : BddAbove (V m) := by
    obtain ⟨C, hC⟩ := hS_bound m
    let c := M.entropyRate * max 0 C / (m : ℝ)
    have hc : 0 ≤ c :=
      div_nonneg (mul_nonneg M.entropyRate_pos.le (le_max_left _ _)) (Nat.cast_nonneg _)
    refine ⟨c + |T m|, ?_⟩
    rintro y (rfl | ⟨ω, _, rfl⟩)
    · exact add_nonneg hc (abs_nonneg _)
    · have hNow : 0 ≤ M.entropyRate * (S m ω : ℝ) / (m : ℝ) :=
        div_nonneg (mul_nonneg M.entropyRate_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      dsimp only [E]
      calc
        _ ≤ |M.entropyRate * (S m ω : ℝ) / (m : ℝ)| + |T m| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (M.entropyRate * (S m ω : ℝ) / (m : ℝ)) 0 (T m)
        _ ≤ _ := by
          rw [abs_of_nonneg hNow]
          refine add_le_add ?_ le_rfl
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((hC ω).trans (le_max_right _ _)) M.entropyRate_pos.le) (by positivity)
  have hEta (m : ℕ) : 0 ≤ eta m := le_csSup (hBound m) (Set.mem_insert _ _)
  have hEtaLimit : Tendsto eta atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun m => ha.trans_le (hEta m)
    · intro a ha
      filter_upwards [hElapsed (a / 2) (by positivity)] with m hm
      have hSmall : eta m ≤ a / 2 := by
        apply csSup_le (hNonempty m)
        rintro y (rfl | ⟨ω, hω, rfl⟩)
        · positivity
        · exact hm ω hω
      linarith
  refine ⟨μ, inferInstance, S, hS_ge, hS_mono, integrable_operational_phraseCost μ S hS s,
    eta, hEta, hEtaLimit, Cf, hCf, G, hG, hProb, ?_⟩
  intro m hm ω hω
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hE : E m ω ≤ eta m := le_csSup (hBound m) (Set.mem_insert_of_mem _ ⟨ω, hω, rfl⟩)
  have hScale : (0 : ℝ) ≤ (m : ℝ) / M.entropyRate := div_nonneg hmR.le M.entropyRate_pos.le
  have h := mul_le_mul_of_nonneg_left hE hScale
  dsimp only [E, T] at h
  rw [← abs_of_nonneg hScale, ← abs_mul] at h
  have hEq : ((m : ℝ) / M.entropyRate) * (M.entropyRate * (S m ω : ℝ) / (m : ℝ) -
      (Real.log (m : ℝ) + B (Real.log (m : ℝ)))) =
        (S m ω : ℝ) - ((m : ℝ) / M.entropyRate) *
          (Real.log (m : ℝ) + B (Real.log (m : ℝ))) := by
    field_simp [hmR.ne', M.entropyRate_pos.ne']
  simpa only [hEq, abs_of_nonneg hScale] using h

end InfoTheory.PaperProofs.MarkovLz78Oscillations
