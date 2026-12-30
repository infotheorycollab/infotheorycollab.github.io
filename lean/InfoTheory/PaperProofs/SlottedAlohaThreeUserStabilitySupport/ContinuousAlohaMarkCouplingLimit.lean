import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarrisStep
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-! Convergence from empty by common marks and an invariant upper chain. -/

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- An ordered pair of states coupled by the same mark. -/
def AlohaOrderedPair (X : Type*) [Preorder X] := {s : X × X // s.1 ≤ s.2}

def alohaOrderedMarkUpdate {X Z : Type*} [Preorder X] (U : X → Z → X)
    (hU : ∀ z, Monotone (fun x => U x z)) (s : AlohaOrderedPair X) (z : Z) :
    AlohaOrderedPair X :=
  ⟨(U s.1.1 z, U s.1.2 z), hU z s.2⟩

/-- The two coupled queues disagree at the current tick. -/
def alohaMarkDisagreement {X : Type*} [Preorder X] (s : AlohaOrderedPair X) : ℝ := by
  classical
  exact if s.1.1 = s.1.2 then 0 else 1

private theorem ct_mark_step_order {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (hw : ∀ z, 0 ≤ w z) : Monotone (harrisMarkStep w U) :=
  fun _ _ h x => Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h (U x z)) (hw z)

private theorem ct_mark_step_const {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (hsum : ∑ z, w z = 1) (c : ℝ) :
    harrisMarkStep w U (fun _ => c) = fun _ => c := by
  funext x
  unfold harrisMarkStep
  rw [← Finset.sum_mul, hsum, one_mul]

private theorem ct_mark_step_linear_combination {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (a b : ℝ) (f g : X → ℝ) :
    harrisMarkStep w U (fun x => a * f x + b * g x) =
      fun x => a * harrisMarkStep w U f x + b * harrisMarkStep w U g x := by
  funext x
  simp only [harrisMarkStep, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  ring

private theorem ct_mark_iterate_const {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (hsum : ∑ z, w z = 1) (c : ℝ) (n : ℕ) :
    (harrisMarkStep w U)^[n] (fun _ => c) = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ct_mark_step_const w U hsum c]

private theorem ct_mark_iterate_linear_combination {X Z : Type*} [Fintype Z] (w : Z → ℝ)
    (U : X → Z → X) (a b : ℝ) (f g : X → ℝ) (n : ℕ) :
    (harrisMarkStep w U)^[n] (fun x => a * f x + b * g x) =
      fun x => a * (harrisMarkStep w U)^[n] f x + b * (harrisMarkStep w U)^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, ct_mark_step_linear_combination]

private theorem ct_mark_iterate_bounds {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (hw : ∀ z, 0 ≤ w z) (hsum : ∑ z, w z = 1) (f : X → ℝ) {C D : ℝ}
    (hf : ∀ x, C ≤ f x ∧ f x ≤ D) (n : ℕ) (x : X) :
    C ≤ (harrisMarkStep w U)^[n] f x ∧ (harrisMarkStep w U)^[n] f x ≤ D := by
  have hm := (ct_mark_step_order w U hw).iterate n
  have h1 := hm (show (fun _ => C) ≤ f from fun y => (hf y).1) x
  have h2 := hm (show f ≤ (fun _ => D) from fun y => (hf y).2) x
  simpa only [ct_mark_iterate_const w U hsum] using And.intro h1 h2

/-- Iterating a probability mark step preserves a uniform absolute bound. -/
theorem aloha_ct_mark_iterate_abs_bound {X Z : Type*} [Fintype Z] (w : Z → ℝ) (U : X → Z → X)
    (hw : ∀ z, 0 ≤ w z) (hsum : ∑ z, w z = 1) (f : X → ℝ) {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (n : ℕ) (x : X) :
    |(harrisMarkStep w U)^[n] f x| ≤ C :=
  abs_le.mpr (ct_mark_iterate_bounds w U hw hsum f (fun y => abs_le.mp (hf y)) n x)

/-- If all positive error levels admit a finite contracting block up to
that level, a nonincreasing disagreement probability converges to zero. -/
theorem aloha_ct_block_disagreement_tendsto_zero (r : ℕ → ℝ) (hmono : Antitone r)
    (hnonneg : ∀ n, 0 ≤ r n) (hupper : ∀ n, r n ≤ 1)
    (hcontract : ∀ ε : ℝ, 0 < ε → ∃ (L : ℕ) (c : ℝ), 0 < c ∧ c ≤ 1 ∧
      ∀ n, r (n + L) ≤ (1 - c) * r n + c * ε) :
    Tendsto r atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨L, c, hc₀, hc₁, hstep⟩ := hcontract (ε / 2) (half_pos hε)
  have hcp : 0 ≤ 1 - c := sub_nonneg.mpr hc₁
  have hblocks (k : ℕ) : r (k * L) ≤ (1 - c) ^ k + ε / 2 := by
    induction k with
    | zero => simpa using (hupper 0).trans (le_add_of_nonneg_right (half_pos hε).le)
    | succ k ih =>
      rw [Nat.succ_mul]
      refine (hstep (k * L)).trans ?_
      have hi := mul_le_mul_of_nonneg_left ih hcp
      rw [pow_succ]
      nlinarith only [hi]
  have hgeo : Tendsto (fun k : ℕ => (1 - c) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hcp (by linarith only [hc₀])
  obtain ⟨k, hk⟩ := (eventually_atTop.mp (hgeo.eventually (Iio_mem_nhds (half_pos hε))))
  refine ⟨k * L, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
  exact (hmono hn).trans_lt ((hblocks k).trans_lt (by linarith only [hk k le_rfl]))

private theorem ct_ordered_word_upper {X Z : Type*} [Preorder X] (U : X → Z → X)
    (hU : ∀ z, Monotone (fun x => U x z)) (s : AlohaOrderedPair X) (word : List Z) :
    (word.foldl (alohaOrderedMarkUpdate U hU) s).1.2 = word.foldl U s.1.2 := by
  induction word generalizing s with
  | nil => rfl
  | cons z word ih => exact ih (alohaOrderedMarkUpdate U hU s z)

private theorem ct_disagreement_bounds {X : Type*} [Preorder X] (s : AlohaOrderedPair X) :
    0 ≤ alohaMarkDisagreement s ∧ alohaMarkDisagreement s ≤ 1 := by
  unfold alohaMarkDisagreement
  split_ifs <;> norm_num

private theorem ct_ordered_mark_diagonal_agreement {X Z : Type*} [Preorder X] [Fintype Z]
    (w : Z → ℝ) (U : X → Z → X) (hU : ∀ z, Monotone (fun x => U x z))
    (hsum : ∑ z, w z = 1) (n : ℕ) (s : AlohaOrderedPair X) (hs : s.1.1 = s.1.2) :
    (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[n] (fun t => 1 - alohaMarkDisagreement t) s = 1 := by
  induction n generalizing s with
  | zero => simp [alohaMarkDisagreement, hs]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold harrisMarkStep
    calc
      _ = ∑ z, w z * (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro z _
        change w z * (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[n]
          (fun t => 1 - alohaMarkDisagreement t) (alohaOrderedMarkUpdate U hU s z) = _
        rw [ih _ (congrArg (fun x => U x z) hs)]
      _ = _ := by simp [hsum]

/-- If a finite shared word reaches agreement, the probability of
agreement after any longer run is at least the weight of that word. -/
theorem aloha_ct_mark_drain_word_lower {X Z : Type*} [Preorder X] [Fintype Z]
    (w : Z → ℝ) (U : X → Z → X) (hU : ∀ z, Monotone (fun x => U x z)) (hw : ∀ z, 0 ≤ w z)
    (hsum : ∑ z, w z = 1) (word : List Z) (n : ℕ) (hn : word.length ≤ n)
    (s : AlohaOrderedPair X)
    (hword : (word.foldl (alohaOrderedMarkUpdate U hU) s).1.1 =
      (word.foldl (alohaOrderedMarkUpdate U hU) s).1.2) :
    (word.map w).prod ≤
      (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[n] (fun t => 1 - alohaMarkDisagreement t) s := by
  induction word generalizing n s with
  | nil =>
    exact (ct_ordered_mark_diagonal_agreement w U hU hsum n s hword).symm.le
  | cons z word ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hlen : word.length ≤ n := Nat.le_of_succ_le_succ hn
      have hi := ih n hlen (alohaOrderedMarkUpdate U hU s z) hword
      rw [List.map_cons, List.prod_cons, Function.iterate_succ_apply']
      refine (mul_le_mul_of_nonneg_left hi (hw z)).trans ?_
      unfold harrisMarkStep
      apply Finset.single_le_sum _ (Finset.mem_univ z)
      intro k _
      refine mul_nonneg (hw k) (ct_mark_iterate_bounds w (alohaOrderedMarkUpdate U hU)
        hw hsum (fun t => 1 - alohaMarkDisagreement t) (D := 1) ?_ n _).1
      intro t
      exact ⟨sub_nonneg.mpr (ct_disagreement_bounds t).2, sub_le_self _ (ct_disagreement_bounds t).1⟩

private theorem ct_ordered_agreement_complement {X Z : Type*} [Preorder X] [Fintype Z]
    (w : Z → ℝ) (U : X → Z → X) (hU : ∀ z, Monotone (fun x => U x z))
    (hsum : ∑ z, w z = 1) (n : ℕ) (s : AlohaOrderedPair X) :
    (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[n] (fun t => 1 - alohaMarkDisagreement t) s =
      1 - (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[n] alohaMarkDisagreement s := by
  let Q := harrisMarkStep w (alohaOrderedMarkUpdate U hU)
  have h : (fun t : AlohaOrderedPair X => 1 - alohaMarkDisagreement t) =
      fun t => 1 * 1 + (-1) * alohaMarkDisagreement t := by
    funext t
    ring
  rw [h]
  change Q^[n] (fun t => 1 * (fun _ => (1 : ℝ)) t + (-1) * alohaMarkDisagreement t) s = _
  rw [show Q^[n] (fun t => 1 * (fun _ => (1 : ℝ)) t + (-1) * alohaMarkDisagreement t) =
    (fun t => 1 * Q^[n] (fun _ => 1) t + (-1) * Q^[n] alohaMarkDisagreement t)
    from ct_mark_iterate_linear_combination w (alohaOrderedMarkUpdate U hU) 1 (-1)
      (fun _ => 1) alohaMarkDisagreement n,
    show Q^[n] (fun _ => (1 : ℝ)) = (fun _ => 1) from
      ct_mark_iterate_const w (alohaOrderedMarkUpdate U hU) hsum 1 n]
  ring

/-- A finite set of positive-mass atoms carries all but any prescribed
positive amount of a countable probability law. -/
theorem aloha_ct_finite_stationary_mass {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : ProbabilityMeasure X) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset X, (∀ x ∈ F, 0 < (ν : Measure X).real {x}) ∧
      (ν : Measure X).real (↑F : Set X)ᶜ < ε := by
  classical
  let μ := (ν : Measure X)
  let P := μ.toPMF
  have hsum : (∑' x, (P x).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
  have hHas : HasSum (fun x => (P x).toReal) 1 := by
    rw [← hsum]
    exact (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum
  have hlim : Tendsto (fun F : Finset X => ∑ x ∈ F, (P x).toReal) atTop (𝓝 1) := hHas
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by linarith only [hε] : 1 - ε < 1)))
  let F := S.filter (fun x => 0 < (P x).toReal)
  refine ⟨F, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  have hMass : μ.real (↑F : Set X) = ∑ x ∈ F, (P x).toReal :=
    (sum_measureReal_singleton (μ := μ) F).symm
  have hSum : (∑ x ∈ F, (P x).toReal) = ∑ x ∈ S, (P x).toReal := by
    unfold F
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · rfl
    · exact (le_antisymm (le_of_not_gt hx) ENNReal.toReal_nonneg).symm
  rw [probReal_compl_eq_one_sub F.measurableSet, hMass, hSum]
  exact sub_lt_comm.mp (hS S le_rfl)

/-- A finite set of upper states with positive drain words admits a
uniform block agreement probability. The lower state starts below the
upper one and the common marks preserve that order. -/
theorem aloha_ct_mark_drain_finite_block {X Z : Type*} [PartialOrder X] [Fintype Z]
    (w : Z → ℝ) (U : X → Z → X) (hU : ∀ z, Monotone (fun x => U x z)) (hw : ∀ z, 0 ≤ w z)
    (hsum : ∑ z, w z = 1) (x₀ : X) (hx₀ : ∀ x, x₀ ≤ x)
    (F : Finset X)
    (hDrain : ∀ x ∈ F, ∃ word : List Z, (∀ z ∈ word, 0 < w z) ∧ word.foldl U x = x₀) :
    ∃ (L : ℕ) (c : ℝ), 0 < c ∧ c ≤ 1 ∧
      ∀ s : AlohaOrderedPair X, s.1.2 ∈ F →
        (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[L] alohaMarkDisagreement s ≤ 1 - c := by
  classical
  choose chosen hPos hEnd using hDrain
  let word := fun x => if h : x ∈ F then chosen x h else []
  let L := ∑ x ∈ F, (word x).length
  let a := fun x => ((word x).map w).prod
  let c := ∏ x ∈ F, a x
  have hw₁ (z : Z) : w z ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ z)
  have hwa (x : X) (hx : x ∈ F) : (∀ z ∈ word x, 0 < w z) ∧ (word x).foldl U x = x₀ := by
    simpa only [word, dite_eq_left hx] using And.intro (hPos x hx) (hEnd x hx)
  have ha (x : X) (hx : x ∈ F) : 0 < a x ∧ a x ≤ 1 := by
    unfold a
    refine ⟨List.prod_pos (fun r hr => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
      exact (hwa x hx).1 z hz), ?_⟩
    calc
      _ ≤ ((word x).map (fun _ => (1 : ℝ))).prod :=
        List.prod_map_le_prod_map₀ w (fun _ => 1) (fun z _ => hw z) (fun z _ => hw₁ z)
      _ = 1 := by
        induction word x with
        | nil => rfl
        | cons z tail ih => simp only [List.map_cons, List.prod_cons, one_mul, ih]
  refine ⟨L, c, Finset.prod_pos (fun x hx => (ha x hx).1),
    Finset.prod_le_one₀ (fun x hx => (ha x hx).1.le) (fun x hx => (ha x hx).2), ?_⟩
  intro s hs
  have hLength : (word s.1.2).length ≤ L :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (word x).length) hs
  let t := (word s.1.2).foldl (alohaOrderedMarkUpdate U hU) s
  have ht₂ : t.1.2 = x₀ := (ct_ordered_word_upper U hU s (word s.1.2)).trans (hwa s.1.2 hs).2
  have ht : t.1.1 = t.1.2 := t.2.antisymm (ht₂.symm ▸ hx₀ t.1.1)
  have hWord := aloha_ct_mark_drain_word_lower w U hU hw hsum (word s.1.2) L hLength s ht
  have hc : c ≤ a s.1.2 := by
    unfold c
    rw [← Finset.mul_prod_erase F a hs]
    exact mul_le_of_le_one_right (ha s.1.2 hs).1.le
      (Finset.prod_le_one₀ (fun x hx => (ha x (Finset.mem_of_mem_erase hx)).1.le)
        (fun x hx => (ha x (Finset.mem_of_mem_erase hx)).2))
  have h := hc.trans hWord
  rw [ct_ordered_agreement_complement w U hU hsum] at h
  linarith only [h]

private theorem ct_coupling_projection {X Z : Type*} [Preorder X] [Fintype Z]
    (w : Z → ℝ) (U : X → Z → X) (hU : ∀ z, Monotone (fun x => U x z))
    (proj : AlohaOrderedPair X → X)
    (hproj : ∀ s z, proj (alohaOrderedMarkUpdate U hU s z) = U (proj s) z)
    (f : X → ℝ) (n : ℕ) :
    (harrisMarkStep w (alohaOrderedMarkUpdate U hU))^[n] (fun s => f (proj s)) =
      fun s => (harrisMarkStep w U)^[n] f (proj s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [harrisMarkStep, hproj]

private theorem ct_bounded_integrable {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound AEStronglyMeasurable.of_discrete C
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

/-- Under an invariant upper law and positive drain words from every
stationary atom, common order-preserving marks give convergence from
the minimum state for every bounded real test. -/
theorem aloha_ct_mark_coupling_bounded_test_limit {X Z : Type*}
    [PartialOrder X] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Z]
    (w : Z → ℝ) (U : X → Z → X) (hU : ∀ z, Monotone (fun x => U x z))
    (hw : ∀ z, 0 ≤ w z) (hsum : ∑ z, w z = 1)
    (x₀ : X) (hx₀ : ∀ x, x₀ ≤ x) (ν : ProbabilityMeasure X)
    (hinv : ∀ (f : X → ℝ), (∃ C, ∀ x, |f x| ≤ C) →
      (∫ x, harrisMarkStep w U f x ∂(ν : Measure X)) = ∫ x, f x ∂(ν : Measure X))
    (hDrain : ∀ x, 0 < (ν : Measure X).real {x} →
      ∃ word : List Z, (∀ z ∈ word, 0 < w z) ∧ word.foldl U x = x₀)
    (f : X → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => (harrisMarkStep w U)^[n] f x₀) atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  classical
  let μ := (ν : Measure X)
  let K := harrisMarkStep w U
  let V := alohaOrderedMarkUpdate U hU
  let J := harrisMarkStep w V
  let δ := alohaMarkDisagreement (X := X)
  let s₀ := fun x : X => (⟨(x₀, x), hx₀ x⟩ : AlohaOrderedPair X)
  let d := fun n x => J^[n] δ (s₀ x)
  let r := fun n => ∫ x, d n x ∂μ
  have hD (n : ℕ) (x : X) : 0 ≤ d n x ∧ d n x ≤ 1 :=
    ct_mark_iterate_bounds w V hw hsum δ ct_disagreement_bounds n (s₀ x)
  have hDi (n : ℕ) : Integrable (d n) μ :=
    ct_bounded_integrable μ (fun x => by rw [abs_of_nonneg (hD n x).1]; exact (hD n x).2)
  have hr₀ (n : ℕ) : 0 ≤ r n := integral_nonneg fun x => (hD n x).1
  have hr₁ (n : ℕ) : r n ≤ 1 := by
    calc
      _ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono (hDi n) (integrable_const _) fun x => (hD n x).2
      _ = 1 := by simp only [integral_const, probReal_univ, one_smul]
  have hδ : J δ ≤ δ := by
    intro p
    unfold J harrisMarkStep
    calc
      _ ≤ ∑ z, w z * δ p := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (hw z)
        by_cases hp : p.1.1 = p.1.2
        · simp [δ, alohaMarkDisagreement, V, alohaOrderedMarkUpdate, hp]
        · simpa [δ, alohaMarkDisagreement, hp] using (ct_disagreement_bounds (V p z)).2
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hJ := ct_mark_step_order w V hw
  have hrMono : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    apply integral_mono (hDi (n + 1)) (hDi n)
    intro x
    change J^[n + 1] δ (s₀ x) ≤ J^[n] δ (s₀ x)
    rw [Function.iterate_succ_apply]
    exact hJ.iterate n hδ (s₀ x)
  have hInvN (g : X → ℝ) {B : ℝ} (hg : ∀ x, |g x| ≤ B) (n : ℕ) :
      (∫ x, K^[n] g x ∂μ) = ∫ x, g x ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      refine (hinv (K^[n] g) ⟨B, fun x => ?_⟩).trans ih
      exact abs_le.mpr (ct_mark_iterate_bounds w U hw hsum g (fun y => abs_le.mp (hg y)) n x)
  have hrLim : Tendsto r atTop (𝓝 0) := by
    apply aloha_ct_block_disagreement_tendsto_zero r hrMono hr₀ hr₁
    intro ε hε
    obtain ⟨F, hF, htail⟩ := aloha_ct_finite_stationary_mass ν ε hε
    obtain ⟨L, c, hc₀, hc₁, hblock⟩ := aloha_ct_mark_drain_finite_block w U hU hw hsum
      x₀ hx₀ F (fun x hx => hDrain x (hF x hx))
    let G := fun x : X => if x ∈ F then (0 : ℝ) else 1
    have hG (x : X) : 0 ≤ G x ∧ G x ≤ 1 := by
      unfold G
      split_ifs <;> norm_num
    have hGi (n : ℕ) : Integrable (fun x => K^[n] G x) μ :=
      ct_bounded_integrable μ (fun x => abs_le.mpr ⟨
        (by linarith only [(ct_mark_iterate_bounds w U hw hsum G hG n x).1]),
        (ct_mark_iterate_bounds w U hw hsum G hG n x).2⟩)
    have hGtail : (∫ x, G x ∂μ) < ε := by
      have he : G = (↑F : Set X)ᶜ.indicator (fun _ => (1 : ℝ)) := by
        funext x
        by_cases hx : x ∈ F <;> simp [G, hx, Set.indicator]
      simpa only [he, integral_indicator_const _ (F.measurableSet.compl), smul_eq_mul, mul_one] using htail
    have hb (s : AlohaOrderedPair X) :
        J^[L] δ s ≤ (1 - c) * δ s + c * G s.1.2 := by
      by_cases he : s.1.1 = s.1.2
      · have h := ct_ordered_mark_diagonal_agreement w U hU hsum L s he
        rw [ct_ordered_agreement_complement w U hU hsum] at h
        have hzero : J^[L] δ s = 0 := by change 1 - J^[L] δ s = 1 at h; linarith only [h]
        simpa [hzero, δ, alohaMarkDisagreement, he] using mul_nonneg hc₀.le (hG s.1.2).1
      · by_cases hs : s.1.2 ∈ F
        · simpa [δ, alohaMarkDisagreement, he, G, hs] using hblock s hs
        · have h := (ct_mark_iterate_bounds w V hw hsum δ ct_disagreement_bounds L s).2
          simp only [δ, alohaMarkDisagreement, he, ite_false, G, hs, mul_one]
          change J^[L] δ s ≤ 1 - c + c
          linarith only [h]
    refine ⟨L, c, hc₀, hc₁, fun n => ?_⟩
    have hi (x : X) : d (n + L) x ≤ (1 - c) * d n x + c * K^[n] G x := by
      have h := hJ.iterate n hb (s₀ x)
      rw [← Function.iterate_add_apply,
        ct_mark_iterate_linear_combination w V (1 - c) c δ (fun s => G s.1.2),
        ct_coupling_projection w U hU (fun s => s.1.2) (fun _ _ => rfl) G n] at h
      exact h
    calc
      r (n + L) ≤ ∫ x, (1 - c) * d n x + c * K^[n] G x ∂μ :=
        integral_mono (hDi _) (((hDi n).const_mul _).add ((hGi n).const_mul _)) hi
      _ = (1 - c) * r n + c * (∫ x, G x ∂μ) := by
        rw [integral_add ((hDi n).const_mul _) ((hGi n).const_mul _),
          integral_const_mul, integral_const_mul,
          hInvN G (fun x => by rw [abs_of_nonneg (hG x).1]; exact (hG x).2) n]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hGtail.le hc₀.le)
  let f₁ := fun s : AlohaOrderedPair X => f s.1.1
  let f₂ := fun s : AlohaOrderedPair X => f s.1.2
  have hC : 0 ≤ C := (abs_nonneg (f x₀)).trans (hf x₀)
  have hDiff (s : AlohaOrderedPair X) :
      -(2 * C) * δ s ≤ 1 * f₁ s + (-1) * f₂ s ∧
        1 * f₁ s + (-1) * f₂ s ≤ (2 * C) * δ s := by
    by_cases he : s.1.1 = s.1.2
    · simp [f₁, f₂, δ, alohaMarkDisagreement, he]
    · have h₁ := abs_le.mp (hf s.1.1)
      have h₂ := abs_le.mp (hf s.1.2)
      simp only [f₁, f₂, δ, alohaMarkDisagreement, ite_eq_right he, mul_one, one_mul, neg_one_mul]
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  have hLinear (n : ℕ) :
      J^[n] (fun s => 1 * f₁ s + (-1) * f₂ s) =
        (fun s => K^[n] f s.1.1 - K^[n] f s.1.2) := by
    rw [ct_mark_iterate_linear_combination w V 1 (-1) f₁ f₂ n,
      ct_coupling_projection w U hU (fun s => s.1.1) (fun _ _ => rfl) f n,
      ct_coupling_projection w U hU (fun s => s.1.2) (fun _ _ => rfl) f n]
    simp only [K, one_mul, neg_one_mul, sub_eq_add_neg]
  have hScale (a : ℝ) (n : ℕ) :
      J^[n] (fun s => a * δ s) = fun s => a * J^[n] δ s := by
    simpa only [zero_mul, add_zero] using ct_mark_iterate_linear_combination w V a 0 δ δ n
  have hDiffN (n : ℕ) (x : X) : |K^[n] f x₀ - K^[n] f x| ≤ (2 * C) * d n x := by
    have hL := hJ.iterate n (fun s => (hDiff s).1) (s₀ x)
    have hR := hJ.iterate n (fun s => (hDiff s).2) (s₀ x)
    rw [hScale, hLinear] at hL
    rw [hLinear, hScale] at hR
    refine abs_le.mpr ⟨?_, hR⟩
    simpa only [neg_mul] using hL
  have hIntF (n : ℕ) : Integrable (K^[n] f) μ := ct_bounded_integrable μ (fun x =>
    abs_le.mpr (ct_mark_iterate_bounds w U hw hsum f (fun y => abs_le.mp (hf y)) n x))
  have hErr (n : ℕ) : |K^[n] f x₀ - ∫ x, f x ∂μ| ≤ (2 * C) * r n := by
    calc
      _ = |∫ x, K^[n] f x₀ - K^[n] f x ∂μ| := by
        rw [integral_sub (integrable_const _) (hIntF n), integral_const, probReal_univ, one_smul, hInvN f hf n]
      _ ≤ ∫ x, |K^[n] f x₀ - K^[n] f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * C) * d n x ∂μ :=
        integral_mono ((integrable_const _).sub (hIntF n)).abs ((hDi n).const_mul _) (hDiffN n)
      _ = _ := integral_const_mul _ _
  have ht := (tendsto_const_nhds (x := 2 * C)).mul hrLim
  rw [mul_zero] at ht
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hErr n).trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn))

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_mark_iterate_abs_bound, ``aloha_ct_block_disagreement_tendsto_zero, ``aloha_ct_mark_drain_word_lower,
      ``aloha_ct_finite_stationary_mass, ``aloha_ct_mark_drain_finite_block,
      ``aloha_ct_mark_coupling_bounded_test_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
