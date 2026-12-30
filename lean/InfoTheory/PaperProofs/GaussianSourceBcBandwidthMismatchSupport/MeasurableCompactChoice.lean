import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MatrixPsd
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-! Measurable selection from compact fibers, used for rank-constrained projections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private def compactChoiceRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def compactChoiceRegion {Y : Type*} [MetricSpace Y] (center : ℕ → Y) : List ℕ → Set Y
  | [] => univ
  | j :: rest => compactChoiceRegion center rest ∩ Metric.closedBall (center j) (compactChoiceRadius rest.length)

private theorem compactChoiceRegion_closed {Y : Type*} [MetricSpace Y]
    (center : ℕ → Y) (path : List ℕ) : IsClosed (compactChoiceRegion center path) := by
  induction path with
  | nil => exact isClosed_univ
  | cons j path ih => exact ih.inter Metric.isClosed_closedBall

/-- A nonempty closed-valued family on a compact metric target has a measurable
choice when hitting every fixed closed set is a measurable event. -/
theorem exists_measurable_choice_of_closed_hits {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (F : Ω → Set Y)
    (hFclosed : ∀ ω, IsClosed (F ω)) (hFnonempty : ∀ ω, (F ω).Nonempty)
    (hHits : ∀ K : Set Y, IsClosed K → MeasurableSet {ω | (F ω ∩ K).Nonempty}) :
    ∃ q : Ω → Y, Measurable q ∧ ∀ ω, q ω ∈ F ω := by
  classical
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨center, hDense⟩ := TopologicalSpace.exists_dense_seq Y
  letI : MeasurableSpace (List ℕ) := ⊤
  letI : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩
  let valid (ω : Ω) (path : List ℕ) := (F ω ∩ compactChoiceRegion center path).Nonempty
  let good (ω : Ω) (path : List ℕ) (j : ℕ) := valid ω (j :: path) ∨ ¬valid ω path
  have hGood (ω : Ω) (path : List ℕ) : ∃ j, good ω path j := by
    by_cases hw : valid ω path
    · obtain ⟨y, hy⟩ := hw
      obtain ⟨j, hj⟩ := hDense.exists_dist_lt y (by unfold compactChoiceRadius; positivity :
        0 < compactChoiceRadius path.length)
      exact ⟨j, Or.inl ⟨y, hy.1, hy.2, Metric.mem_closedBall.mpr hj.le⟩⟩
    · exact ⟨0, Or.inr hw⟩
  let next (ω : Ω) (path : List ℕ) := Nat.find (hGood ω path)
  have hNext : Measurable (fun p : Ω × List ℕ => next p.1 p.2) := by
    refine measurable_from_prod_countable_left fun path => ?_
    refine measurable_find (fun ω => hGood ω path) fun j => ?_
    exact (hHits _ (compactChoiceRegion_closed center (j :: path))).union
      (hHits _ (compactChoiceRegion_closed center path)).compl
  let paths : ℕ → Ω → List ℕ := Nat.rec (fun _ => [])
    (fun _ previous ω => next ω (previous ω) :: previous ω)
  have hLength (n : ℕ) (ω : Ω) : (paths n ω).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [paths, ih]
  have hPathMeas (n : ℕ) : Measurable (paths n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_of_countable (fun p : ℕ × List ℕ => p.1 :: p.2)).comp
        ((hNext.comp (measurable_id.prodMk ih)).prodMk ih)
  have hValid (ω : Ω) (n : ℕ) : valid ω (paths n ω) := by
    induction n with
    | zero => simpa [valid, paths, compactChoiceRegion] using hFnonempty ω
    | succ n ih => exact (Nat.find_spec (hGood ω (paths n ω))).resolve_right (not_not.mpr ih)
  let centerAt (n : ℕ) (ω : Ω) := center (next ω (paths n ω))
  have hCenter (n : ℕ) : Measurable (centerAt n) :=
    (measurable_of_countable center).comp (hNext.comp (measurable_id.prodMk (hPathMeas n)))
  let cells (ω : Ω) (n : ℕ) := F ω ∩ compactChoiceRegion center (paths n ω)
  have hCells (ω : Ω) : (⋂ n, cells ω n).Nonempty := by
    have hClosed (n : ℕ) : IsClosed (cells ω n) := (hFclosed ω).inter (compactChoiceRegion_closed _ _)
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (cells ω) _
      (hValid ω) ((hClosed 0).isCompact) hClosed
    intro n y hy
    exact ⟨hy.1, hy.2.1⟩
  let q (ω : Ω) := (hCells ω).choose
  have hq (ω : Ω) (n : ℕ) : q ω ∈ cells ω n := mem_iInter.mp (hCells ω).choose_spec n
  refine ⟨q, measurable_of_tendsto_metrizable hCenter (tendsto_pi_nhds.2 fun ω => ?_), fun ω => (hq ω 0).1⟩
  have hDist (n : ℕ) : dist (q ω) (centerAt n ω) ≤ compactChoiceRadius n := by
    have h := Metric.mem_closedBall.mp (hq ω (n + 1)).2.2
    change dist (q ω) (centerAt n ω) ≤ compactChoiceRadius (paths n ω).length at h
    rwa [hLength n ω] at h
  have hRad : Tendsto compactChoiceRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hRad ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm]
  exact (hDist n).trans_lt ((le_abs_self (compactChoiceRadius n)).trans_lt (by
    simpa only [Real.dist_eq, sub_zero] using hN n hn))

/-- A real orthogonal projection has all entries in `[-1,1]`. -/
theorem abs_projection_entry_le_one {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hsymm : Q.IsSymm) (hidem : Q * Q = Q) (i j : ι) :
    |Q i j| ≤ 1 := by
  classical
  have hsum : ∑ l, (Q i l) ^ 2 = Q i i := by
    calc
      _ = (Q * Q) i i := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ => by rw [hsymm.apply i l, pow_two]
      _ = _ := congrFun (congrFun hidem i) i
  have hsq (l : ι) : (Q i l) ^ 2 ≤ Q i i := by
    rw [← hsum]
    exact Finset.single_le_sum (fun r _ => sq_nonneg (Q i r)) (Finset.mem_univ l)
  have hdiag : Q i i ≤ 1 := by
    by_contra! h
    have hpos := mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)
    nlinarith only [hpos, hsq i]
  apply abs_le_of_sq_le_sq _ zero_le_one
  simpa only [one_pow] using (hsq j).trans hdiag

private def fixedRankProjections (k n : ℕ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {Q | Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ)}

private theorem fixedRankProjections_compact (k n : ℕ) : IsCompact (fixedRankProjections k n) := by
  have hClosed : IsClosed (fixedRankProjections k n) := by
    unfold fixedRankProjections
    exact (isClosed_eq (continuous_id.matrix_transpose) continuous_id).inter
      ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
        (isClosed_eq (continuous_id.matrix_trace) continuous_const))
  apply ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix).of_isClosed_subset hClosed
  intro Q hQ
  exact Set.mem_matrix.mpr fun i j => abs_le.mp (abs_projection_entry_le_one hQ.1 hQ.2.1 i j)

/-- A pointwise trace lower bound can be attained by a measurable rank-`n`
orthogonal projection almost surely whenever it is attained pointwise. -/
theorem exists_measurable_projection_trace_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {m : MeasurableSpace Ω} {k n : ℕ} (hnk : n < k)
    {A : Ω → Matrix (Fin k) (Fin k) ℝ} (hA : ∀ i j, @Measurable Ω ℝ m _ (fun ω => A ω i j))
    {L : Ω → ℝ} (hL : @Measurable Ω ℝ m _ L)
    (hPoint : ∀ᵐ ω ∂μ, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧ L ω ≤ (Q * A ω).trace) :
    ∃ Q : Ω → Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, @Measurable Ω ℝ m _ (fun ω => Q ω i j)) ∧
      (∀ ω, (Q ω).IsSymm ∧ (Q ω) * (Q ω) = Q ω ∧ (Q ω).trace = (n : ℝ)) ∧
      ∀ᵐ ω ∂μ, L ω ≤ (Q ω * A ω).trace := by
  classical
  let M := Matrix (Fin k) (Fin k) ℝ
  let P := fixedRankProjections k n
  letI : TopologicalSpace.MetrizableSpace M :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin k → Fin k → ℝ))
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (fixedRankProjections_compact k n)
  obtain ⟨Q₀, hsym, hidem, htr, _⟩ := exists_rank_n_proj_containing_range hnk
    (0 : Matrix (Fin k) (Fin n) ℝ)
  let q₀ : P := ⟨Q₀, hsym, hidem, htr⟩
  letI : Nonempty P := ⟨q₀⟩
  let input (ω : Ω) : M × ℝ := (A ω, L ω)
  have hInput : @Measurable Ω (M × ℝ) m inferInstance input :=
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr (hA i)).prodMk hL
  let graph : Set ((M × ℝ) × P) := {p | p.1.2 ≤ ((p.2 : M) * p.1.1).trace}
  have hGraph : IsClosed graph :=
    isClosed_le (continuous_snd.comp continuous_fst)
      (((continuous_subtype_val.comp continuous_snd).mul
        (continuous_fst.comp continuous_fst)).matrix_trace)
  have hProjectionClosed (K : Set P) (hK : IsClosed K) :
      IsClosed (Prod.fst '' (graph ∩ Prod.snd ⁻¹' K)) :=
    isClosedMap_fst_of_compactSpace _ (hGraph.inter (hK.preimage continuous_snd))
  let good := input ⁻¹' (Prod.fst '' (graph ∩ Prod.snd ⁻¹' (univ : Set P)))
  have hGoodMeas : MeasurableSet[m] good := (hProjectionClosed univ isClosed_univ).measurableSet.preimage hInput
  have hGood : ∀ᵐ ω ∂μ, ω ∈ good := by
    filter_upwards [hPoint] with ω ⟨Q, hSym, hIdem, hTrace, hBound⟩
    exact ⟨(input ω, (⟨Q, hSym, hIdem, hTrace⟩ : P)), ⟨hBound, mem_univ _⟩, rfl⟩
  letI : MeasurableSpace Ω := m
  let F (ω : good) : Set P := {q | L ω ≤ ((q : M) * A ω).trace}
  have hFclosed (ω : good) : IsClosed (F ω) :=
    isClosed_le continuous_const ((continuous_subtype_val.mul continuous_const).matrix_trace)
  have hFnonempty (ω : good) : (F ω).Nonempty := by
    obtain ⟨⟨v, q⟩, hFeasible, hv⟩ := ω.property
    change v = input ω at hv
    subst v
    exact ⟨q, hFeasible.1⟩
  have hHits (K : Set P) (hK : IsClosed K) : MeasurableSet {ω : good | (F ω ∩ K).Nonempty} := by
    have hEq : {ω : good | (F ω ∩ K).Nonempty} =
        (input ∘ Subtype.val) ⁻¹' (Prod.fst '' (graph ∩ Prod.snd ⁻¹' K)) := by
      ext ω
      constructor
      · rintro ⟨q, hq, hqK⟩
        exact ⟨(input ω, q), ⟨hq, hqK⟩, rfl⟩
      · rintro ⟨⟨v, q⟩, ⟨hq, hqK⟩, hv⟩
        change v = input ω at hv
        subst v
        exact ⟨q, hq, hqK⟩
    rw [hEq]
    exact (hProjectionClosed K hK).measurableSet.preimage (hInput.comp measurable_subtype_coe)
  obtain ⟨chooseOnGood, hChooseMeas, hChoose⟩ :=
    exists_measurable_choice_of_closed_hits F hFclosed hFnonempty hHits
  let q (ω : Ω) : P := if hω : ω ∈ good then chooseOnGood ⟨ω, hω⟩ else q₀
  have hqMeas : Measurable q := hChooseMeas.dite measurable_const hGoodMeas
  refine ⟨fun ω => (q ω : M), fun i j => ?_, fun ω => (q ω).2, ?_⟩
  · exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (measurable_subtype_coe.comp hqMeas)
  · filter_upwards [hGood] with ω hω
    have hBound := hChoose ⟨ω, hω⟩
    change L ω ≤ (((chooseOnGood ⟨ω, hω⟩ : P) : M) * A ω).trace at hBound
    simpa only [q, dif_pos hω] using hBound

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
