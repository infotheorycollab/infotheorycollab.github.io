import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStreamPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackParser
import Mathlib.Probability.ProductMeasure

/-! Independent Markov words on the parser's tape addresses, with exact
finite cylinder probabilities. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A tape is indexed by its starting state and its rank in that stack. -/
abbrev MarkovTapeAddress (s : ℕ) := Fin s × ℕ
abbrev MarkovTape (s : ℕ) := MarkovTapeAddress s → ℕ → Fin s

/-- An independent Markov word at every tape address. -/
def independentMarkovTapeLaw {s : ℕ} (M : PosMarkov s) : Measure (MarkovTape s) :=
  Measure.infinitePi fun a : MarkovTapeAddress s => markovWordStreamLaw M a.1

instance {s : ℕ} (M : PosMarkov s) : IsProbabilityMeasure (independentMarkovTapeLaw M) := by
  unfold independentMarkovTapeLaw
  infer_instance

/-- A deterministic feed view with the prescribed initial letter on every
tape, including the null exceptional tapes of the probability space. -/
def markovTapeFeed {s : ℕ} (w : MarkovTape s) : StackFeed s
  | j, _, 0 => j
  | j, k, n + 1 => w (j, k) (n + 1)

@[simp] theorem markovTapeFeed_head {s : ℕ} (w : MarkovTape s) (j : Fin s) (k : ℕ) :
    markovTapeFeed w j k 0 = j := rfl

/-- Every tape starts with its prescribed letter almost surely. -/
theorem independentMarkovTape_head_ae {s : ℕ} (M : PosMarkov s) :
    ∀ᵐ w ∂independentMarkovTapeLaw M, ∀ a, w a 0 = a.1 := by
  refine ae_all_iff.mpr fun a => ?_
  let μ := independentMarkovTapeLaw M
  let A : Set (ℕ → Fin s) := (fun v => v 0) ⁻¹' {a.1}
  have hA : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton _)
  have hEval : μ.map (fun w => w a) = markovWordStreamLaw M a.1 :=
    Measure.infinitePi_map_eval _ a
  have hProb : μ ((fun w => w a) ⁻¹' A) = 1 := by
    rw [← Measure.map_apply (measurable_pi_apply a) hA, hEval]
    change markovWordStreamLaw M a.1 ((fun w => w 0) ⁻¹' {a.1}) = 1
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      markovWordStreamLaw_initial]
    simp
  exact (mem_ae_iff_prob_eq_one (hA.preimage (measurable_pi_apply a))).mpr hProb

/-- Any finite prescription of tape prefixes has exactly the product of
their finite Markov word probabilities. -/
theorem independentMarkovTape_prefix_cylinder {s : ℕ} (M : PosMarkov s)
    (S : Finset (MarkovTapeAddress s)) (n : MarkovTapeAddress s → ℕ)
    (w : ∀ a, Fin (n a + 1) → Fin s) :
    independentMarkovTapeLaw M (Set.pi (↑S : Set (MarkovTapeAddress s)) (fun a =>
      {v : ℕ → Fin s | ∀ k : Fin (n a + 1), v k.val = w a k})) =
      ∏ a ∈ S, markovWordPMF M (n a) a.1 (w a) := by
  unfold independentMarkovTapeLaw
  rw [Measure.infinitePi_pi]
  · exact Finset.prod_congr rfl fun a _ => markovWordStream_prefix_mass M a.1 (n a) (w a)
  · intro a _
    have hPre : {v : ℕ → Fin s | ∀ k : Fin (n a + 1), v k.val = w a k} =
        ⋂ k : Fin (n a + 1), (fun v : ℕ → Fin s => v k.val) ⁻¹' {w a k} := by
      ext v
      simp
    rw [hPre]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k.val (measurableSet_singleton _)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
