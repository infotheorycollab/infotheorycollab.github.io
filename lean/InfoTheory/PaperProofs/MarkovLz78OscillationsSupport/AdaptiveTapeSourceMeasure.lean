import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeTransition
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeRealization
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackFiniteHorizon
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Finite emitted words and the entire adaptive tape output have
the exact Markov source law, including stationary initialization. -/

noncomputable section

open MeasureTheory
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The finite word emitted through physical time `t`. -/
def adaptiveStreamPrefix {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) : Fin (t + 1) → Fin s :=
  fun k => adaptiveStreamLetter feed (adaptiveStreamRun feed i k.val)

private theorem adaptiveStreamPrefix_zero {s : ℕ} (feed : StackFeed s) (hFeed : ∀ j k, feed j k 0 = j)
    (i : Fin s) : adaptiveStreamPrefix feed i 0 = Fin.cons i Fin.elim0 := by
  funext k
  refine Fin.cases ?_ (fun j => j.elim0) k
  simp [adaptiveStreamPrefix, adaptiveStreamRun, adaptiveStreamLetter, adaptiveSelectedWord,
    adaptiveStackRun, hFeed]

private theorem adaptiveStreamPrefix_snoc {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    adaptiveStreamPrefix feed i (t + 1) = Fin.snoc (adaptiveStreamPrefix feed i t)
      (adaptiveStreamLetter feed (adaptiveStreamRun feed i (t + 1))) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

/-- Every reference output cylinder has its source word probability. -/
theorem adaptiveTape_reference_word_probability {s : ℕ} (M : PosMarkov s) (ref : StackFeed s)
    (hRef : ∀ j k, ref j k 0 = j) (i : Fin s) (t : ℕ) :
    independentMarkovTapeLaw M {v | ∀ k ≤ t, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
        adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} =
      markovWordPMF M t i (adaptiveStreamPrefix ref i t) := by
  induction t with
  | zero =>
    have hSet : {v : MarkovTape s | ∀ k ≤ 0, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
        adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} = Set.univ := by
      ext v
      simp [adaptiveStreamRun, adaptiveStreamLetter, adaptiveSelectedWord, adaptiveStackRun, hRef]
    rw [hSet, measure_univ, adaptiveStreamPrefix_zero ref hRef i, markovWordPMF_cons, markovSuffixPMF]
    simp
  | succ n ih =>
    rw [adaptiveTape_output_next_probability M ref hRef i n, ih, adaptiveStreamPrefix_snoc,
      markovWordPMF_snoc]
    have hNext : adaptiveStreamLetter ref (adaptiveStreamRun ref i (n + 1)) =
        adaptiveStreamTransition ref (adaptiveStreamRun ref i n) :=
      adaptiveStreamStep_letter ref hRef _ (adaptiveStreamRun_offset_lt ref i n)
    rw [hNext]
    rfl

/-- Starting in `i`, the actual adaptive parser produces exactly the
finite word law of the Markov chain starting in `i`. -/
theorem adaptiveTape_emitted_word_probability {s : ℕ} (M : PosMarkov s) (i : Fin s) (t : ℕ)
    (w : Fin (t + 1) → Fin s) :
    independentMarkovTapeLaw M {v | adaptiveStreamPrefix (markovTapeFeed v) i t = w} =
      markovWordPMF M t i w := by
  by_cases hHead : w 0 = i
  · let x (k : ℕ) := if hk : k < t + 1 then w ⟨k, hk⟩ else i
    have hX : x 0 = i := by simp [x, hHead]
    obtain ⟨ref, hRef, hPath⟩ := exists_adaptiveTape_realizing_prefix i x hX t
    have hRefWord : adaptiveStreamPrefix ref i t = w := by
      funext k
      exact (hPath k.val (Nat.lt_succ_iff.mp k.isLt)).trans (dite_eq_left k.isLt)
    have hEvent : {v : MarkovTape s | adaptiveStreamPrefix (markovTapeFeed v) i t = w} =
        {v | ∀ k ≤ t, adaptiveStreamLetter ref (adaptiveStreamRun ref i k) =
          adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i k)} := by
      ext v
      rw [← hRefWord]
      change adaptiveStreamPrefix (markovTapeFeed v) i t = adaptiveStreamPrefix ref i t ↔ _
      exact ⟨fun heq k hk => (congrFun heq ⟨k, Nat.lt_succ_of_le hk⟩).symm,
        fun hEq => funext fun k => (hEq k.val (Nat.lt_succ_iff.mp k.isLt)).symm⟩
    rw [hEvent, adaptiveTape_reference_word_probability M ref hRef i t, hRefWord]
  · have hEmpty : {v : MarkovTape s | adaptiveStreamPrefix (markovTapeFeed v) i t = w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hHead
      have h := (congrFun hv (0 : Fin (t + 1))).symm
      exact h
    rw [hEmpty, measure_empty, markovWordPMF_eq_zero_of_head_ne M i hHead]

/-- The symbol stream produced by the actual parser from the supplied
tapes and initial state. -/
def markovTapeOutput {s : ℕ} (i : Fin s) (v : MarkovTape s) (t : ℕ) : Fin s :=
  adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i t)

private theorem adaptiveStreamRun_addresses_le_time {s : ℕ} (feed : StackFeed s) (i : Fin s) (t : ℕ) :
    let st := adaptiveStreamRun feed i t
    st.phraseState.count st.phraseState.start ≤ t ∧ st.offset ≤ t := by
  obtain ⟨m, ⟨hStart, hEnd⟩, _⟩ := adaptiveStackRun_existsUnique_time_interval feed i t
  dsimp only
  rw [adaptiveStreamRun_of_time_interval feed i t m hStart hEnd]
  let st := adaptiveStackRun feed i m
  change st.count st.start ≤ t ∧ t - st.time ≤ t
  refine ⟨?_, Nat.sub_le _ _⟩
  have hCount : st.count st.start ≤ m := by
    rw [← adaptiveStackRun_count_sum feed i m]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ st.start)
  exact hCount.trans ((adaptiveStackRun_time_ge feed i m).trans hStart)

/-- Each emitted letter depends measurably on a finite tape window. -/
theorem measurable_markovTapeOutput {s : ℕ} (i : Fin s) : Measurable (markovTapeOutput i) := by
  apply Measurable.of_eval
  intro t
  let W := Fin s → Fin (t + 1) → Fin (t + 2) → Fin s
  let obs (v : MarkovTape s) : W := fun j k l => v (j, k.val) l.val
  let feed (x : W) (j : Fin s) (k l : ℕ) : Fin s :=
    if l = 0 then j
    else if hk : k < t + 1 then if hl : l < t + 2 then x j ⟨k, hk⟩ ⟨l, hl⟩ else j else j
  let F (x : W) : Fin s := adaptiveStreamLetter (feed x) (adaptiveStreamRun (feed x) i t)
  have hObs : Measurable obs := Measurable.of_eval fun j => Measurable.of_eval fun k =>
    Measurable.of_eval fun l => (measurable_pi_apply l.val).comp (measurable_pi_apply (j, k.val))
  have hF : Measurable F := Measurable.of_discrete
  have hEq (v : MarkovTape s) : markovTapeOutput i v t = F (obs v) := by
    let feed' := feed (obs v)
    have hHead (j : Fin s) (k : ℕ) : feed' j k 0 = j := by simp [feed', feed]
    have hWindow (j : Fin s) (k l : ℕ) (hk : k < t + 1) (hl : l < t + 2) :
        markovTapeFeed v j k l = feed' j k l := by
      cases l with
      | zero => rw [markovTapeFeed_head, hHead]
      | succ l =>
        simp only [markovTapeFeed, feed', feed, Nat.succ_ne_zero, ite_false,
          dite_eq_left hk, dite_eq_left hl, obs]
    have hRun (n : ℕ) (hn : n ≤ t) :
        adaptiveStreamRun (markovTapeFeed v) i n = adaptiveStreamRun feed' i n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hOld : n ≤ t := by omega
        rw [adaptiveStreamRun, adaptiveStreamRun, ← ih hOld]
        apply adaptiveStreamStep_eq_of_seen _ _ (markovTapeFeed_head v) hHead
        intro l hl
        obtain ⟨hRank, hOff⟩ := adaptiveStreamRun_addresses_le_time (markovTapeFeed v) i n
        exact hWindow _ _ _ (by omega) (by omega)
    change adaptiveStreamLetter (markovTapeFeed v) (adaptiveStreamRun (markovTapeFeed v) i t) =
      adaptiveStreamLetter feed' (adaptiveStreamRun feed' i t)
    rw [← hRun t le_rfl]
    obtain ⟨hRank, hOff⟩ := adaptiveStreamRun_addresses_le_time (markovTapeFeed v) i t
    exact hWindow _ _ _ (by omega) (by omega)
  rw [show (fun v => markovTapeOutput i v t) = F ∘ obs from funext hEq]
  exact hF.comp hObs

private theorem markovTapeOutput_prefix_map {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ) :
    (independentMarkovTapeLaw M).map (fun (v : MarkovTape s) (k : Fin (n + 1)) => markovTapeOutput i v k.val) =
      (markovWordPMF M n i).toMeasure := by
  let F (v : MarkovTape s) (k : Fin (n + 1)) := markovTapeOutput i v k.val
  have hF : Measurable F := Measurable.of_eval fun k =>
    (measurable_pi_apply k.val).comp (measurable_markovTapeOutput i)
  refine Measure.ext_of_singleton fun w => ?_
  rw [Measure.map_apply hF (measurableSet_singleton w),
    PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w)]
  exact adaptiveTape_emitted_word_probability M i n w

/-- The full source trajectory emitted by the adaptive tape has exactly
the Markov law with the specified initial state. -/
theorem markovTapeOutput_map_eq {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    (independentMarkovTapeLaw M).map (markovTapeOutput i) = markovWordStreamLaw M i := by
  let μ := (independentMarkovTapeLaw M).map (markovTapeOutput i)
  let ν := markovWordStreamLaw M i
  let P (I : Finset ℕ) := ν.map (fun x => I.restrict x)
  have hμ : MeasureTheory.IsProjectiveLimit μ P := by
    intro I
    let n := I.sup id
    let R (x : ℕ → Fin s) (k : Fin (n + 1)) := x k.val
    let G (x : Fin (n + 1) → Fin s) (k : I) :=
      x ⟨k.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) k.property)⟩
    have hR : Measurable R := Measurable.of_eval fun k => measurable_pi_apply k.val
    have hG : Measurable G := Measurable.of_discrete
    change μ.map (G ∘ R) = ν.map (G ∘ R)
    rw [← Measure.map_map hG hR, ← Measure.map_map hG hR]
    congr 1
    change ((independentMarkovTapeLaw M).map (markovTapeOutput i)).map R = (markovWordStreamLaw M i).map R
    rw [Measure.map_map hR (measurable_markovTapeOutput i)]
    change (independentMarkovTapeLaw M).map (fun (v : MarkovTape s) (k : Fin (n + 1)) =>
      markovTapeOutput i v k.val) = (markovWordStreamLaw M i).map (fun x (k : Fin (n + 1)) => x k.val)
    rw [markovTapeOutput_prefix_map, markovWordStream_prefix_map]
  exact hμ.unique (fun _ => rfl)

/-- Sample the stationary initial state independently of all tapes. -/
def stationaryMarkovTapeLaw {s : ℕ} (M : PosMarkov s) : Measure (Fin s × MarkovTape s) :=
  (markovStationaryPMF M).toMeasure.prod (independentMarkovTapeLaw M)

instance {s : ℕ} (M : PosMarkov s) : IsProbabilityMeasure (stationaryMarkovTapeLaw M) := by
  unfold stationaryMarkovTapeLaw
  infer_instance

/-- With the stationary initial law, the emitted full stream has the
stationary Markov trajectory measure in the manuscript. -/
theorem stationaryMarkovTapeOutput_map_eq {s : ℕ} (M : PosMarkov s) :
    (stationaryMarkovTapeLaw M).map (fun w => markovTapeOutput w.1 w.2) = stationaryMarkovSourceLaw M := by
  let F (w : Fin s × MarkovTape s) := markovTapeOutput w.1 w.2
  have hF : Measurable F := measurable_from_prod_countable_right fun i => measurable_markovTapeOutput i
  let P := (markovStationaryPMF M).toMeasure
  let e : Fin s ≃ᵐ MarkovHistory s 0 :=
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Fin s)).symm
  let K := Kernel.traj (X := fun _ : ℕ => Fin s) (markovHistoryKernel M) 0
  refine Measure.ext fun A hA => ?_
  have hCond (i : Fin s) : markovWordStreamLaw M i A = K (e i) A := rfl
  change (P.prod (independentMarkovTapeLaw M)).map F A = (Measure.bind (P.map e) K) A
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA),
    Measure.bind_apply hA K.aemeasurable, lintegral_map (K.measurable_coe hA) e.measurable]
  refine lintegral_congr fun i => ?_
  change independentMarkovTapeLaw M ((markovTapeOutput i) ⁻¹' A) = K (e i) A
  rw [← Measure.map_apply (measurable_markovTapeOutput i) hA, markovTapeOutput_map_eq, hCond]

private abbrev LZ78StreamState (s : ℕ) := ℕ × Finset (List (Fin s))

private def lz78StreamStep {s : ℕ} (p : LZ78StreamState s) (x : ℕ → Fin s) : LZ78StreamState s :=
  let tail (k : ℕ) := x (p.1 + k)
  (p.1 + dstInsertDepth p.2 tail, dstInsert p.2 tail)

private def lz78StreamRun {s : ℕ} (x : ℕ → Fin s) : ℕ → LZ78StreamState s
  | 0 => (0, ∅)
  | m + 1 => lz78StreamStep (lz78StreamRun x m) x

/-- Elapsed length after `m` shortest-new-prefix insertions directly on the source string. -/
def lz78SourceElapsed {s : ℕ} (m : ℕ) (x : ℕ → Fin s) : ℕ := (lz78StreamRun x m).1

private theorem lz78StreamRun_eq_adaptive {s : ℕ} (feed : StackFeed s)
    (hHead : ∀ i k, feed i k 0 = i) (i : Fin s) (m : ℕ) :
    lz78StreamRun (fun t => adaptiveStreamLetter feed (adaptiveStreamRun feed i t)) m =
      ((adaptiveStackRun feed i m).time, dstForest (adaptiveStackRun feed i m).children) := by
  induction m with
  | zero => simp [lz78StreamRun, adaptiveStackRun, dstForest, Finset.ext_iff]
  | succ m ih =>
    rw [lz78StreamRun, ih, adaptiveStackRun]
    let st := adaptiveStackRun feed i m
    let D := dstForest st.children
    let x := adaptiveSelectedWord feed st
    let y (r : ℕ) := adaptiveStreamLetter feed (adaptiveStreamRun feed i (st.time + r))
    have hLetter (r : ℕ) (hr : r < dstInsertDepth D x) : x r = y r := by
      dsimp only [y]
      rw [adaptiveStreamRun_within_phrase feed i m r hr]
      rfl
    have hDepth := dstInsertDepth_eq_of_stop_prefix D x y hLetter
    have hPrefix : stringPrefix x (dstInsertDepth D x) = stringPrefix y (dstInsertDepth D x) :=
      congrArg List.ofFn (funext fun r => hLetter r.val r.isLt)
    change (st.time + dstInsertDepth D y, dstInsert D y) =
      ((adaptiveStackStep feed st).time, dstForest (adaptiveStackStep feed st).children)
    rw [adaptiveStackStep_dictionary feed st hHead]
    change (st.time + dstInsertDepth D y, dstInsert D y) =
      (st.time + dstInsertDepth D x, dstInsert D x)
    simp only [dstInsert, hDepth, hPrefix]

/-- Feeding the emitted stream to the ordinary LZ78 parser gives exactly
the tape parser's elapsed length, pointwise. -/
theorem markovTapeElapsed_eq_lz78Source {s : ℕ} (m : ℕ) (w : Fin s × MarkovTape s) :
    markovTapeElapsed m w = lz78SourceElapsed m (markovTapeOutput w.1 w.2) :=
  (congrArg Prod.fst (lz78StreamRun_eq_adaptive
    (markovTapeFeed w.2) (markovTapeFeed_head w.2) w.1 m)).symm

/-- Each completed phrase time is a measurable observable of the source string. -/
theorem measurable_lz78SourceElapsed {s : ℕ} (m : ℕ) : Measurable (lz78SourceElapsed (s := s) m) := by
  letI : MeasurableSpace (Finset (List (Fin s))) := ⊤
  letI : MeasurableSpace (List (Fin s)) := ⊤
  have hStep : Measurable (fun p : LZ78StreamState s × (ℕ → Fin s) => lz78StreamStep p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro p
    let tail (x : ℕ → Fin s) (k : ℕ) := x (p.1 + k)
    have hPrefix (d : ℕ) : Measurable (fun x => stringPrefix (tail x) d) := by
      exact (Measurable.of_discrete (f := List.ofFn)).comp
        (Measurable.of_eval fun k : Fin d => measurable_pi_apply (p.1 + k.val))
    have hFixed (d : ℕ) : Measurable (fun x => (p.1 + d, insert (stringPrefix (tail x) d) p.2)) := by
      exact (Measurable.of_discrete (f := fun w => (p.1 + d, insert w p.2))).comp (hPrefix d)
    have hSet (d : ℕ) : MeasurableSet {x | 1 ≤ d ∧ stringPrefix (tail x) d ∉ p.2} := by
      exact (MeasurableSet.const _).inter
        (hPrefix d (MeasurableSet.of_discrete : MeasurableSet {w : List (Fin s) | w ∉ p.2}))
    have hExists (x : ℕ → Fin s) : ∃ d, 1 ≤ d ∧ stringPrefix (tail x) d ∉ p.2 := by
      refine ⟨p.2.sup List.length + 1, by omega, fun h => ?_⟩
      have hLe := Finset.le_sup (f := List.length) h
      simp only [stringPrefix, List.length_ofFn] at hLe
      omega
    exact Measurable.find hFixed hSet hExists
  have hRun (m : ℕ) : Measurable (fun x => lz78StreamRun (s := s) x m) := by
    induction m with
    | zero => exact measurable_const
    | succ m ih => exact hStep.comp (ih.prodMk measurable_id)
  exact measurable_fst.comp (hRun m)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
