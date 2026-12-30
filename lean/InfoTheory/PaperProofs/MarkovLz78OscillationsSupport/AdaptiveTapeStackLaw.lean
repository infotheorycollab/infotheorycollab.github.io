import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackConcentration
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPairEvent

/-! Fixed tape stacks have the exact independent finite-word law,
including finite matching probabilities between distinct tapes. -/

noncomputable section

open Finset MeasureTheory InfoTheory
open InfoTheory.PaperProofs.PartiallyAsynchronousMac
open scoped ENNReal BigOperators Function
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The first `m` tape words in state `i`, cut at the common horizon `n`. -/
def markovTapeStackWindow {s : ℕ} (i : Fin s) (m n : ℕ) (v : MarkovTape s) :
    Fin m → Fin (n + 1) → Fin s :=
  fun k l => v (i, k.val) l.val

theorem measurable_markovTapeStackWindow {s : ℕ} (i : Fin s) (m n : ℕ) :
    Measurable (markovTapeStackWindow i m n) :=
  Measurable.of_eval fun k => Measurable.of_eval fun l =>
    (measurable_pi_apply l.val).comp (measurable_pi_apply (i, k.val))

/-- Every tuple of fixed tape word windows has the exact product mass. -/
theorem markovTapeStackWindow_mass {s : ℕ} (M : PosMarkov s) (i : Fin s) (m n : ℕ)
    (w : Fin m → Fin (n + 1) → Fin s) :
    independentMarkovTapeLaw M ((markovTapeStackWindow i m n) ⁻¹' {w}) =
      ∏ k : Fin m, markovWordPMF M n i (w k) := by
  classical
  let e : Fin m ↪ MarkovTapeAddress s :=
    ⟨fun k => (i, k.val), fun a b h => Fin.ext (congrArg Prod.snd h)⟩
  let S := Finset.univ.map e
  let w' (a : MarkovTapeAddress s) (l : Fin (n + 1)) :=
    if ha : a.2 < m then w ⟨a.2, ha⟩ l else i
  have hW (k : Fin m) : w' (e k) = w k := by
    funext l
    change (if ha : k.val < m then w ⟨k.val, ha⟩ l else i) = w k l
    rw [dif_pos k.isLt]
  let E : Set (MarkovTape s) := Set.pi (↑S : Set (MarkovTapeAddress s)) fun a =>
    {v : ℕ → Fin s | ∀ l : Fin (n + 1), v l.val = w' a l}
  have hSet : (markovTapeStackWindow i m n) ⁻¹' {w} = E := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, E, Set.mem_pi, Finset.mem_coe,
      Set.mem_ofPred_eq]
    constructor
    · intro hv a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp ha
      rw [hW k]
      exact fun l => congrFun (congrFun hv k) l
    · intro hv
      funext k l
      have hk : e k ∈ S := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
      exact (hv (e k) hk l).trans (congrFun (hW k) l)
  rw [hSet]
  change independentMarkovTapeLaw M (Set.pi (↑S : Set (MarkovTapeAddress s)) (fun a =>
      {v : ℕ → Fin s | ∀ l : Fin (n + 1), v l.val = w' a l})) = _
  rw [independentMarkovTape_prefix_cylinder M S (fun _ => n) w']
  simp only [S, Finset.prod_map, hW] <;> rfl

/-- The real probability of any finite stack event is the exact finite
probability used for its bounded-differences tail. -/
theorem markovTapeStackWindow_event {s : ℕ} (M : PosMarkov s) (i : Fin s) (m n : ℕ)
    (A : (Fin m → Fin (n + 1) → Fin s) → Prop) [DecidablePred A] :
    (independentMarkovTapeLaw M).real {v | A (markovTapeStackWindow i m n v)} =
      distProb (piProdDist fun _ : Fin m => markovWordDist M n i) A := by
  classical
  let F := markovTapeStackWindow i m n
  let μ := independentMarkovTapeLaw M
  let E (w : Fin m → Fin (n + 1) → Fin s) : Set (MarkovTape s) :=
    if A w then F ⁻¹' {w} else ∅
  have hSet : {v | A (F v)} = ⋃ w, E w := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨F v, by simp [E, h]⟩
    · rintro ⟨w, hw⟩
      by_cases h : A w
      · have hF : F v = w := by simpa [E, h] using hw
        simpa only [hF] using h
      · simp [E, h] at hw
  have hMeas (w : Fin m → Fin (n + 1) → Fin s) : MeasurableSet (E w) := by
    unfold E
    split_ifs
    · exact (measurable_markovTapeStackWindow i m n) (measurableSet_singleton w)
    · exact MeasurableSet.empty
  have hDisj : Pairwise (Disjoint on E) := by
    intro w w' h
    refine Set.disjoint_left.mpr fun v hv hv' => ?_
    by_cases hw : A w
    · by_cases hw' : A w'
      · have ha : F v = w := by simpa [E, hw] using hv
        have hb : F v = w' := by simpa [E, hw'] using hv'
        exact h (ha.symm.trans hb)
      · simp [E, hw'] at hv'
    · simp [E, hw] at hv
  change μ.real {v | A (F v)} = _
  rw [hSet, measureReal_iUnion_fintype hDisj hMeas, distProb]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : A w
  · rw [if_pos hw]
    change μ.real (if A w then F ⁻¹' {w} else ∅) = _
    rw [if_pos hw, measureReal_def]
    change (independentMarkovTapeLaw M ((markovTapeStackWindow i m n) ⁻¹' {w})).toReal = _
    rw [markovTapeStackWindow_mass, ENNReal.toReal_prod] <;> rfl
  · simp [E, hw]

/-- Expectation over the fixed tape window is its finite product sum. -/
theorem markovTapeStackWindow_integral {s : ℕ} (M : PosMarkov s) (i : Fin s) (m n : ℕ)
    (f : (Fin m → Fin (n + 1) → Fin s) → ℝ) :
    (∫ v, f (markovTapeStackWindow i m n v) ∂independentMarkovTapeLaw M) =
      distExpect (piProdDist fun _ : Fin m => markovWordDist M n i) f := by
  let W := markovTapeStackWindow i m n
  have hW := measurable_markovTapeStackWindow i m n
  have hf : Measurable f := Measurable.of_discrete
  change (∫ v, f (W v) ∂independentMarkovTapeLaw M) = _
  rw [← integral_map hW.aemeasurable hf.aestronglyMeasurable, integral_fintype .of_finite, distExpect]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hW (measurableSet_singleton _),
    markovTapeStackWindow_mass, ENNReal.toReal_prod]
  rfl

/-- Every real observable of a finite tape window is integrable. -/
theorem integrable_markovTapeStackWindow {s : ℕ} (M : PosMarkov s) (i : Fin s) (m n : ℕ)
    (f : (Fin m → Fin (n + 1) → Fin s) → ℝ) :
    Integrable (fun v => f (markovTapeStackWindow i m n v)) (independentMarkovTapeLaw M) := by
  have hW := measurable_markovTapeStackWindow i m n
  have hf : Measurable f := Measurable.of_discrete
  exact (integrable_map_measure hf.aestronglyMeasurable hW.aemeasurable).mp (.of_finite)

/-- Suffixes of two distinct tapes have the product of their finite laws. -/
theorem independentMarkovTape_suffix_pair_map {s : ℕ} (M : PosMarkov s)
    {a b : MarkovTapeAddress s} (hab : a ≠ b) (n : ℕ) :
    (independentMarkovTapeLaw M).map (fun v => (observedSuffix n (v a), observedSuffix n (v b))) =
      (markovSuffixPMF M n a.1).toMeasure.prod (markovSuffixPMF M n b.1).toMeasure := by
  classical
  let Y := Fin n → Fin s
  let F (v : MarkovTape s) : Y × Y := (observedSuffix n (v a), observedSuffix n (v b))
  have hF : Measurable F := ((measurable_observedSuffix n).comp (measurable_pi_apply a)).prodMk
    ((measurable_observedSuffix n).comp (measurable_pi_apply b))
  have hOne (c : MarkovTapeAddress s) (w : Y) :
      markovWordStreamLaw M c.1 (observedSuffix n ⁻¹' {w}) = markovSuffixPMF M n c.1 w := by
    rw [← Measure.map_apply (measurable_observedSuffix n) (measurableSet_singleton w),
      markovWordStream_suffix_map, PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w)]
  refine Measure.ext_of_singleton fun x => ?_
  let V (c : MarkovTapeAddress s) : Set (ℕ → Fin s) :=
    observedSuffix n ⁻¹' {if c = a then x.1 else x.2}
  have hCylinder : F ⁻¹' {x} = Set.pi (↑({a, b} : Finset (MarkovTapeAddress s))) V := by
    ext v
    have hNe : ¬ (b.1 = a.1 ∧ b.2 = a.2) := fun h => hab (Prod.ext h.1 h.2).symm
    simp [F, V, hNe, Prod.ext_iff]
  change (independentMarkovTapeLaw M).map F {x} = _
  rw [Measure.map_apply hF (measurableSet_singleton x), hCylinder, independentMarkovTapeLaw,
    Measure.infinitePi_pi _ (fun c _ => (measurable_observedSuffix n) (measurableSet_singleton _)),
    Finset.prod_pair hab]
  have hRect : ({x} : Set (Y × Y)) = ({x.1} : Set Y) ×ˢ ({x.2} : Set Y) := by
    ext y
    simp [Prod.ext_iff]
  rw [hRect, Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [V, ite_true, Ne.symm hab, ite_false, hOne]

/-- The event of a match between two distinct tapes beyond their
initial letters has the geometric Markov bound. -/
theorem independentMarkovTape_suffix_match_le {s : ℕ} (M : PosMarkov s)
    {a b : MarkovTapeAddress s} (hab : a ≠ b) (n : ℕ) :
    (independentMarkovTapeLaw M).real {v | observedSuffix n (v a) = observedSuffix n (v b)} ≤ M.pMax ^ n := by
  let Y := Fin n → Fin s
  let F (v : MarkovTape s) : Y × Y := (observedSuffix n (v a), observedSuffix n (v b))
  let A : Set (Y × Y) := {w | w.1 = w.2}
  have hF : Measurable F := ((measurable_observedSuffix n).comp (measurable_pi_apply a)).prodMk
    ((measurable_observedSuffix n).comp (measurable_pi_apply b))
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change (independentMarkovTapeLaw M).real (F ⁻¹' A) ≤ _
  rw [measureReal_def, ← Measure.map_apply hF hA, independentMarkovTape_suffix_pair_map M hab n,
    ← measureReal_def]
  exact markovSuffix_pairMeasure_match_le M a.1 b.1

end InfoTheory.PaperProofs.MarkovLz78Oscillations
