import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeGoodEvents
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeSourceMeasure
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackProfileTransfer
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovScalarRenewalLimit
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.OperationalParserAssembly

/-! The operational stationary Markov LZ78 parser and its redundancy
profile. The parser, finite stack means, and renewal reduction are
constructed from the source matrix. -/

noncomputable section

open Finset MeasureTheory Filter
open InfoTheory.PaperProofs.PartiallyAsynchronousMac
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The expected ideal LZ78 redundancy per source symbol under the
actual stationary source and its independent tape realization. -/
def stationaryMarkovTapeRho {s : ℕ} (M : PosMarkov s) (n : ℕ) : ℝ :=
  operationalRho M markovTapeElapsed (stationaryMarkovTapeLaw M) n

/-- The ideal expected redundancy of LZ78 parsed directly on the stationary Markov source. -/
def stationaryMarkovSourceRho {s : ℕ} (M : PosMarkov s) (n : ℕ) : ℝ :=
  operationalRho M lz78SourceElapsed (stationaryMarkovSourceLaw M) n

/-- The independent tapes preserve both the source law and its exact LZ78 cost. -/
theorem stationaryMarkovSourceRho_eq_tape {s : ℕ} (M : PosMarkov s) (n : ℕ) :
    stationaryMarkovSourceRho M n = stationaryMarkovTapeRho M n := by
  let emit (w : Fin s × MarkovTape s) := markovTapeOutput w.1 w.2
  have hEmit : Measurable emit := measurable_from_prod_countable_right measurable_markovTapeOutput
  have hCost : Measurable (phraseCost s (lz78SourceElapsed (s := s)) n) :=
    (Measurable.of_discrete (f := PosMarkov.idealLZ78Cost s)).comp
      (measurable_phraseCount lz78SourceElapsed measurable_lz78SourceElapsed n)
  have hPointwise (w : Fin s × MarkovTape s) :
      phraseCost s lz78SourceElapsed n (emit w) = phraseCost s markovTapeElapsed n w := by
    unfold phraseCost phraseCount
    simp only [markovTapeElapsed_eq_lz78Source, emit]
  unfold stationaryMarkovSourceRho stationaryMarkovTapeRho operationalRho
  rw [← stationaryMarkovTapeOutput_map_eq, integral_map hEmit.aemeasurable hCost.aestronglyMeasurable]
  simp_rw [hPointwise]

/-- The actual stationary tape parser satisfies the hypotheses of the
ideal-cost bracketing result. -/
def stationaryMarkovOperationalParser {s : ℕ} (M : PosMarkov s)
    (hScalar : JansonScalarRenewalInput) (hMc : McDiarmidFiniteTwoSidedInput) :
    OperationalLZ78Parser (Ω := Fin s × MarkovTape s) M
      (M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
        (markovRenewalInput_of_scalar hScalar)).2.1 (renewalProfileA M (canonicalPoissonDSTData M))) := by
  let μ := stationaryMarkovTapeLaw M
  let G (m : ℕ) : Set (Fin s × MarkovTape s) := Prod.snd ⁻¹' adaptiveTapeGood M m
  let C := Classical.choose (adaptiveTapeGood_prob hMc M)
  have hC : 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (independentMarkovTapeLaw M).real (adaptiveTapeGood M m)ᶜ ≤ C / (m : ℝ) ^ 6 :=
    Classical.choose_spec (adaptiveTapeGood_prob hMc M)
  let hJ : JansonRenewalInput := markovRenewalInput_of_scalar hScalar
  have hProb (m : ℕ) (hm : 1 ≤ m) : μ.real (G m)ᶜ ≤ C / (m : ℝ) ^ 6 := by
    have hEq : (G m)ᶜ = (Set.univ : Set (Fin s)) ×ˢ (adaptiveTapeGood M m)ᶜ := by
      ext w; simp [G]
    rw [hEq]
    change ((markovStationaryPMF M).toMeasure.prod (independentMarkovTapeLaw M)).real _ ≤ _
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    exact hC.2 m hm
  have hD (E : ℝ) (hE : 0 < E) :
      ∀ᶠ m : ℕ in atTop, ∀ w ∈ G m, ∀ i : Fin s, ∀ k ≤ m,
        |stackScore (fun d _ => (d : ℝ)) (adaptiveStackWords (markovTapeFeed w.2) i k) -
          markovStackMeanDepth M i k| ≤ E * (m : ℝ) := by
    filter_upwards [adaptiveTapeGood_depth_error M E hE] with m hm
    exact fun w hw => hm w.2 hw
  have hT (E : ℝ) (hE : 0 < E) :
      ∀ᶠ m : ℕ in atTop, ∀ w ∈ G m, ∀ i j : Fin s, ∀ k ≤ m,
        |stackScore (fun _ l => if l = j then 1 else 0)
          (adaptiveStackWords (markovTapeFeed w.2) i k) - markovStackMeanMark M i j k| ≤ E * (m : ℝ) := by
    filter_upwards [adaptiveTapeGood_mark_error M E hE] with m hm
    exact fun w hw => hm w.2 hw
  apply operationalParser_of_uniform_elapsed M _ μ markovTapeElapsed measurable_markovTapeElapsed
    (fun m w => adaptiveStackRun_time_ge (markovTapeFeed w.2) w.1 m)
    (fun w => adaptiveStackRun_time_mono (markovTapeFeed w.2) w.1)
    (fun m => ⟨(m : ℝ) ^ 2, fun w => by
      exact_mod_cast adaptiveStackRun_time_le_square (markovTapeFeed w.2) (markovTapeFeed_head w.2) w.1 m⟩)
    G (fun m => measurableSet_adaptiveTapeGood M m |>.preimage measurable_snd) C hC.1 hProb
  exact markovTapeElapsed_uniform_profile M hJ G hD hT

/-- The continuous and periodic profiles, balance equation,
redundancy expansion, and cluster interval of the actual stationary
Markov LZ78 parser. -/
theorem theorem_markov_lz78_profile {s : ℕ} (M : PosMarkov s)
    (hScalar : JansonScalarRenewalInput) (hMc : McDiarmidFiniteTwoSidedInput) :
    let D := canonicalPoissonDSTData M
    let A := renewalProfileA M D
    let T := renewalProfileT M D
    let h := renewal_profiles_from_janson M D (markovRenewalInput_of_scalar hScalar)
    let q := M.balanceFixedPoint h.2.1
    let B := M.profileB h.2.1 A
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    (∀ i, Continuous (A i) ∧ Continuous (T i)) ∧ Continuous q ∧ Continuous B ∧
    (∀ x, PosMarkov.IsProbVec (q x) ∧ PosMarkov.balanceMap T x (q x) = q x) ∧
    (∀ x, ∃! p, PosMarkov.IsProbVec p ∧ PosMarkov.balanceMap T x p = p) ∧
    (M.IsNonlattice → ∃ (astar : ℝ) (t : Fin s → ℝ),
      (∀ i x, A i x = astar + M.fundCol i ∧ T i x = t) ∧
      (∀ x, q x = t ∧
        B x = M.entropyRate * astar +
          ∑ i, t i * (Real.log (t i) + M.entropyRate * M.fundCol i))) ∧
    (∀ d, M.IsLattice d → (∀ i, Function.Periodic (A i) d ∧ Function.Periodic (T i) d) ∧
      Function.Periodic q d ∧ Function.Periodic B d) ∧
    Tendsto (fun n : ℕ => stationaryMarkovSourceRho M n * Real.logb 2 (n : ℝ) -
      F (PosMarkov.ySeq M.entropyRate n)) atTop (𝓝 0) ∧
    {L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => stationaryMarkovSourceRho M (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ)) atTop (𝓝 L)} =
        Set.range F ∧
    Set.range F = Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) := by
  intro D A T h q B F
  have hJ : JansonRenewalInput := markovRenewalInput_of_scalar hScalar
  let Op := stationaryMarkovOperationalParser M hScalar hMc
  have hMain := theorem_profile_from_janson M D hJ Op
  obtain ⟨hQcont, hBcont, hBalance, hRho, hCluster, hRange⟩ := hMain
  have hSource (n : ℕ) : operationalRho M Op.S Op.μ n = stationaryMarkovSourceRho M n :=
    (stationaryMarkovSourceRho_eq_tape M n).symm
  simp_rw [hSource] at hRho hCluster
  refine ⟨fun i => ⟨h.1 i, h.2.1.cont i⟩, hQcont, hBcont, hBalance,
    M.existsUnique_balanceFixedPoint h.2.1, ?_, ?_, hRho, hCluster, hRange⟩
  · intro hnl
    obtain ⟨astar, t, hA, hT⟩ := h.2.2.1 hnl
    exact ⟨astar, t, fun i x => ⟨hA i x, hT i x⟩, fun x =>
      ⟨M.balanceFixedPoint_const h.2.1 hT x, M.profileB_nonlattice h.2.1 hT hA x⟩⟩
  · intro d hd
    obtain ⟨hA, hT⟩ := h.2.2.2 hd.1 hd
    exact ⟨fun i => ⟨hA i, hT i⟩, M.balanceFixedPoint_periodic h.2.1 hT,
      M.profileB_periodic h.2.1 hT hA⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
