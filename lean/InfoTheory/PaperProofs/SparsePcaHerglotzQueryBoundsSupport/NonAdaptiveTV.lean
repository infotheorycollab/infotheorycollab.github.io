import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.CircularVariation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Step 1 of Theorem 2: Non-Adaptive Polynomial-Batch Total-Variation Bound

Proves:
1. Universal constant `C_poly := 156 / (π * truncConst) + 2 * CG_const < 1.76 × 10^8`.
2. Total variation distance `tvDist` on any measurable space, with triangle inequality,
   data processing, and continuous-test-function characterization on metric spaces
   (via Borel inner/outer regularity).
3. Gaussian mollification `mollify δ ψ` producing `C^1` bounded-gradient approximations
   of bounded measurable functions `0 ≤ ψ ≤ 1`.
4. FTC + Lemma 4 (`feps_smooth_diff_bound`) and Step 1 of Theorem 2 (`theorem2_step1_nonadaptive`,
   Eq. (19)):
   `tvDist (L(F(Z_0), g, v)) (L(F(Z_0 + Π_0 S), g, v)) ≤ C_poly * D * M`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped ENNReal NNReal BigOperators Classical

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

private theorem continuous_sum_na {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι)
    {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_prod_na {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integrable_sum_na {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private theorem prod_le_prod_na {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private theorem integrable_fintype_prod_vol {r : ℕ} {f : Fin r → ℝ → ℝ}
    (hf : ∀ j, Integrable (f j) volume) :
    Integrable (fun u : Fin r → ℝ => ∏ j : Fin r, f j (u j)) volume := by
  exact Integrable.fintype_prod (μ := fun _ : Fin r => (volume : Measure ℝ)) hf

private theorem integral_const_mul_vol {r : ℕ} (c : ℝ) (f : (Fin r → ℝ) → ℝ) :
    ∫ u : Fin r → ℝ, c * f u ∂volume = c * ∫ u : Fin r → ℝ, f u ∂volume :=
  integral_const_mul c f

private theorem integral_fintype_prod_vol {r : ℕ} (f : Fin r → ℝ → ℝ) :
    ∫ u : Fin r → ℝ, ∏ j : Fin r, f j (u j) ∂volume = ∏ j : Fin r, ∫ x : ℝ, f j x ∂volume :=
  integral_fintype_prod_eq_prod f

private theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-! ### Part 1: Universal constant `C_poly` and Total Variation distance -/

/-- Universal constant `C_poly := 156 / (π c) + 2 C_G < 1.76 × 10^8` from Theorem 2. -/
def C_poly : ℝ := 156 / (Real.pi * truncConst) + 2 * CG_const

theorem C_poly_pos : 0 < C_poly := by
  unfold C_poly
  have hc := truncConst_pos
  have hG : 0 < CG_const := by
    unfold CG_const; have := C4_const_pos; positivity
  positivity

theorem C_poly_lt : C_poly < 1.76e8 := by
  unfold C_poly CG_const
  have h1 := circular_ibp_const_lt
  have hsqrt32 : Real.sqrt 32 < 5.6569 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC4 := C4_const_lt
  have h2 : Real.sqrt 32 * C4_const < 5.6569 * 809 :=
    mul_lt_mul hsqrt32 hC4.le C4_const_pos (by norm_num)
  linarith

/-- Total variation distance `TV(μ, ν) = sup_{B measurable} |μ(B) - ν(B)|`. -/
def tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  sSup {x : ℝ | ∃ s : Set α, MeasurableSet s ∧ x = |μ.real s - ν.real s|}

theorem tvDist_bddAbove {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove {x : ℝ | ∃ s : Set α, MeasurableSet s ∧ x = |μ.real s - ν.real s|} := by
  refine ⟨1, ?_⟩
  rintro x ⟨s, _, rfl⟩
  have h1 : 0 ≤ μ.real s := measureReal_nonneg
  have h2 : μ.real s ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ ν.real s := measureReal_nonneg
  have h4 : ν.real s ≤ 1 := measureReal_le_one
  rw [abs_le]; constructor <;> linarith

theorem tvDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ tvDist μ ν := by
  refine le_csSup (tvDist_bddAbove μ ν) ⟨∅, MeasurableSet.empty, by simp⟩

theorem abs_measureReal_sub_le_tvDist {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν :=
  le_csSup (tvDist_bddAbove μ ν) ⟨s, hs, rfl⟩

theorem tvDist_le_iff {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ} (hB : 0 ≤ B) :
    tvDist μ ν ≤ B ↔ ∀ s : Set α, MeasurableSet s → |μ.real s - ν.real s| ≤ B := by
  constructor
  · intro h s hs; exact (abs_measureReal_sub_le_tvDist hs).trans h
  · intro h
    refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
    rintro x ⟨s, hs, rfl⟩
    exact h s hs

theorem tvDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : tvDist μ μ = 0 := by
  refine le_antisymm ?_ (tvDist_nonneg μ μ)
  rw [tvDist_le_iff le_rfl]
  intro s _; simp

theorem tvDist_triangle {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    tvDist μ ρ ≤ tvDist μ ν + tvDist ν ρ := by
  rw [tvDist_le_iff (add_nonneg (tvDist_nonneg μ ν) (tvDist_nonneg ν ρ))]
  intro s hs
  calc |μ.real s - ρ.real s|
      = |(μ.real s - ν.real s) + (ν.real s - ρ.real s)| := by ring_nf
    _ ≤ |μ.real s - ν.real s| + |ν.real s - ρ.real s| := abs_add_le _ _
    _ ≤ tvDist μ ν + tvDist ν ρ :=
        add_le_add (abs_measureReal_sub_le_tvDist hs) (abs_measureReal_sub_le_tvDist hs)

theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  haveI : IsProbabilityMeasure (μ.map f) := isProb_map hf
  haveI : IsProbabilityMeasure (ν.map f) := isProb_map hf
  rw [tvDist_le_iff (tvDist_nonneg μ ν)]
  intro s hs
  rw [measureReal_def, measureReal_def, Measure.map_apply hf hs, Measure.map_apply hf hs]
  exact abs_measureReal_sub_le_tvDist (hf hs)

/-- On any metric space with Borel σ-algebra, if `|∫ ψ dμ - ∫ ψ dν| ≤ B` for every continuous
`ψ : α → ℝ` with `0 ≤ ψ ≤ 1`, then `tvDist μ ν ≤ B` (via Borel inner/outer regularity). -/
theorem tvDist_le_of_continuous {α : Type*} [MetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B)
    (hcont : ∀ ψ : α → ℝ, Continuous ψ → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      |∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν| ≤ B) :
    tvDist μ ν ≤ B := by
  rw [tvDist_le_iff hB]
  intro s hs
  refine le_of_forall_pos_le_add fun η hη => ?_
  let m : Measure α := μ + ν
  have hη4 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  -- Outer regularity: open `U ⊇ s` with `m (U \ s) < η / 4`
  obtain ⟨U, hsU, hU_open, hmU⟩ := hs.exists_isOpen_diff_lt (μ := m) (measure_ne_top m s) hη4.ne'
  -- Inner regularity: closed `F ⊆ s` with `m (s \ F) < η / 4`
  obtain ⟨F, hFs, hF_closed, hmF⟩ := hs.exists_isClosed_diff_lt (μ := m) (measure_ne_top m s) hη4.ne'
  -- Construct continuous `ψ : α → ℝ` with `0 ≤ ψ ≤ 1`, `ψ = 1` on `F`, `ψ = 0` on `Uᶜ`
  have hdisj : Disjoint F Uᶜ := Set.disjoint_compl_right_iff_subset.mpr (hFs.trans hsU)
  obtain ⟨ψ, hψ_cont, hψ_F, hψ_Uc, hψ_rng⟩ :
      ∃ ψ : α → ℝ, Continuous ψ ∧ (∀ x ∈ F, ψ x = 1) ∧ (∀ x ∈ Uᶜ, ψ x = 0) ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) := by
    by_cases hFe : F = ∅
    · refine ⟨fun _ => 0, continuous_const, fun x hx => by simp [hFe] at hx, fun _ _ => rfl,
        fun _ => ⟨le_rfl, zero_le_one⟩⟩
    · by_cases hUe : Uᶜ = ∅
      · refine ⟨fun _ => 1, continuous_const, fun _ _ => rfl, fun x hx => by simp [hUe] at hx,
          fun _ => ⟨zero_le_one, le_rfl⟩⟩
      · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
        have hUne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUe
        let dF : α → ℝ := fun x => Metric.infDist x F
        let dU : α → ℝ := fun x => Metric.infDist x Uᶜ
        have hdF_cont : Continuous dF := Metric.continuous_infDist_pt F
        have hdU_cont : Continuous dU := Metric.continuous_infDist_pt Uᶜ
        have hsum_pos : ∀ x : α, 0 < dF x + dU x := by
          intro x
          have h1 : 0 ≤ dF x := Metric.infDist_nonneg
          have h2 : 0 ≤ dU x := Metric.infDist_nonneg
          by_contra hle; push Not at hle
          have hd1 : dF x = 0 := by linarith
          have hd2 : dU x = 0 := by linarith
          have hxF : x ∈ F := by
            rw [← hF_closed.closure_eq]; exact (Metric.mem_closure_iff_infDist_zero hFne).mpr hd1
          have hxU : x ∈ Uᶜ := by
            rw [← hU_open.isClosed_compl.closure_eq]
            exact (Metric.mem_closure_iff_infDist_zero hUne).mpr hd2
          exact Set.disjoint_left.mp hdisj hxF hxU
        refine ⟨fun x => dU x / (dF x + dU x),
          hdU_cont.div (hdF_cont.add hdU_cont) (fun x => (hsum_pos x).ne'), ?_, ?_, ?_⟩
        · intro x hx
          dsimp only
          have : dF x = 0 := Metric.infDist_zero_of_mem hx
          rw [this, zero_add, div_self (by have := hsum_pos x; linarith)]
        · intro x hx
          dsimp only
          have : dU x = 0 := Metric.infDist_zero_of_mem hx
          rw [this, zero_div]
        · intro x
          have h1 : 0 ≤ dF x := Metric.infDist_nonneg
          have h2 : 0 ≤ dU x := Metric.infDist_nonneg
          have hp := hsum_pos x
          exact ⟨div_nonneg h2 hp.le, (div_le_one hp).mpr (by linarith)⟩
  -- For any probability measure `ρ ≤ m`, `|ρ.real s - ∫ ψ dρ| ≤ ρ.real (U \ F)`
  have happrox : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ], ρ ≤ m →
      |ρ.real s - ∫ x, ψ x ∂ρ| ≤ ρ.real (U \ F) := by
    intro ρ _ hρm
    have hint_s : Integrable (s.indicator (fun _ => (1 : ℝ))) ρ :=
      (integrable_const (1 : ℝ)).indicator hs
    have hint_ψ : Integrable ψ ρ :=
      Integrable.of_bound hψ_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_rng x).1]; exact (hψ_rng x).2)
    have hint_diff : Integrable ((U \ F).indicator (fun _ => (1 : ℝ))) ρ :=
      (integrable_const (1 : ℝ)).indicator (hU_open.measurableSet.diff hF_closed.measurableSet)
    have hs_eq : ρ.real s = ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂ρ := by
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
    have hUF_eq : ρ.real (U \ F) = ∫ x, (U \ F).indicator (fun _ => (1 : ℝ)) x ∂ρ := by
      rw [integral_indicator_const _ (hU_open.measurableSet.diff hF_closed.measurableSet),
        smul_eq_mul, mul_one]
    rw [hs_eq, hUF_eq, ← integral_sub hint_s hint_ψ]
    calc |∫ x, (s.indicator (fun _ => (1 : ℝ)) x - ψ x) ∂ρ|
        ≤ ∫ x, |s.indicator (fun _ => (1 : ℝ)) x - ψ x| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (U \ F).indicator (fun _ => (1 : ℝ)) x ∂ρ := by
          refine integral_mono (hint_s.sub hint_ψ).abs hint_diff fun x => ?_
          by_cases hxF : x ∈ F
          · have hxs : x ∈ s := hFs hxF
            simp [Set.indicator_of_mem hxs, hψ_F x hxF,
              Set.indicator_of_notMem (fun h : x ∈ U \ F => h.2 hxF)]
          · by_cases hxU : x ∈ U
            · have hxUF : x ∈ U \ F := ⟨hxU, hxF⟩
              rw [Set.indicator_of_mem hxUF]
              by_cases hxs : x ∈ s
              · rw [Set.indicator_of_mem hxs, abs_of_nonneg (by linarith [(hψ_rng x).2])]
                linarith [(hψ_rng x).1]
              · rw [Set.indicator_of_notMem hxs, zero_sub, abs_neg, abs_of_nonneg (hψ_rng x).1]
                exact (hψ_rng x).2
            · have hxs : x ∉ s := fun h => hxU (hsU h)
              have hxUc : x ∈ Uᶜ := hxU
              simp [Set.indicator_of_notMem hxs, hψ_Uc x hxUc,
                Set.indicator_of_notMem (fun h : x ∈ U \ F => hxU h.1)]
  have hUF_le : μ.real (U \ F) + ν.real (U \ F) ≤ η := by
    have hsub_UF : U \ F ⊆ (U \ s) ∪ (s \ F) := by
      intro x ⟨hxU, hxF⟩
      by_cases hxs : x ∈ s
      · exact Or.inr ⟨hxs, hxF⟩
      · exact Or.inl ⟨hxU, hxs⟩
    have hm_UF : m (U \ F) ≤ m (U \ s) + m (s \ F) :=
      (measure_mono hsub_UF).trans (measure_union_le _ _)
    have hm_lt : m (U \ F) < ENNReal.ofReal (η / 2) := by
      calc m (U \ F) ≤ m (U \ s) + m (s \ F) := hm_UF
        _ < ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := ENNReal.add_lt_add hmU.2 hmF
        _ = ENNReal.ofReal (η / 2) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hm_real : m.real (U \ F) ≤ η / 2 := by
      rw [measureReal_def]
      calc (m (U \ F)).toReal ≤ (ENNReal.ofReal (η / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_lt.le
        _ = η / 2 := ENNReal.toReal_ofReal (by positivity)
    have hsum : μ.real (U \ F) + ν.real (U \ F) = m.real (U \ F) := by
      simp only [m, measureReal_def, Measure.add_apply]
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)]
    linarith
  have hμ := happrox μ (Measure.le_add_right le_rfl)
  have hν := happrox ν (Measure.le_add_left le_rfl)
  have hc := hcont ψ hψ_cont hψ_rng
  have htri : |μ.real s - ν.real s| ≤
      |μ.real s - ∫ x, ψ x ∂μ| + |∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν| + |ν.real s - ∫ x, ψ x ∂ν| := by
    calc |μ.real s - ν.real s|
        = |(μ.real s - ∫ x, ψ x ∂μ) + ((∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν) - (ν.real s - ∫ x, ψ x ∂ν))| := by ring_nf
      _ ≤ |μ.real s - ∫ x, ψ x ∂μ| + |(∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν) - (ν.real s - ∫ x, ψ x ∂ν)| := abs_add_le _ _
      _ ≤ |μ.real s - ∫ x, ψ x ∂μ| + (|∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν| + |ν.real s - ∫ x, ψ x ∂ν|) :=
          add_le_add le_rfl (abs_sub _ _)
      _ = _ := by ring
  linarith

/-- Section-wise continuous approximation on `α × (β × ι)` where `α, β` are metric spaces and `ι`
is finite discrete: avoids needing a `MetricSpace` or `BorelSpace` on `ι`. -/
theorem tvDist_le_of_continuous_sections {α β ι : Type*}
    [MetricSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    [MetricSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ ν : Measure (α × (β × ι))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B)
    (hcont : ∀ Ψ : α × (β × ι) → ℝ,
      (∀ v : ι, Continuous (fun p : α × β => Ψ (p.1, (p.2, v)))) →
      (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) →
      |∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν| ≤ B) :
    tvDist μ ν ≤ B := by
  rw [tvDist_le_iff hB]
  intro s hs
  refine le_of_forall_pos_le_add fun η hη => ?_
  let e : α × (β × ι) ≃ᵐ (α × β) × ι := MeasurableEquiv.prodAssoc.symm
  have hmeas_sec : ∀ v : ι, MeasurableSet {p : α × β | (p.1, (p.2, v)) ∈ s} := fun v =>
    hs.preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let m : Measure (α × (β × ι)) := μ + ν
  let C : ℝ := (Fintype.card ι : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  have hηv : (0 : ℝ≥0∞) < ENNReal.ofReal (η / (4 * C)) := ENNReal.ofReal_pos.mpr (by positivity)
  have hex : ∀ v : ι, ∃ (ψ : α × β → ℝ) (F U : Set (α × β)),
      Continuous ψ ∧ F ⊆ {p : α × β | (p.1, (p.2, v)) ∈ s} ∧
      {p : α × β | (p.1, (p.2, v)) ∈ s} ⊆ U ∧ IsClosed F ∧ IsOpen U ∧
      (∀ p ∈ F, ψ p = 1) ∧ (∀ p ∈ Uᶜ, ψ p = 0) ∧ (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) ∧
      m {q : α × (β × ι) | q.2.2 = v ∧ (q.1, q.2.1) ∈ U \ F} < ENNReal.ofReal (η / (2 * C)) := by
    intro v
    let mv : Measure (α × β) := (m.restrict {q | q.2.2 = v}).map (fun q => (q.1, q.2.1))
    have hm_proj : Measurable (fun q : α × (β × ι) => (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    haveI : IsFiniteMeasure mv := Measure.isFiniteMeasure_map _ _
    let sv : Set (α × β) := {p : α × β | (p.1, (p.2, v)) ∈ s}
    have hsv : MeasurableSet sv := hmeas_sec v
    obtain ⟨U, hsU, hU_open, hmU⟩ := hsv.exists_isOpen_diff_lt (μ := mv) (measure_ne_top mv sv) hηv.ne'
    obtain ⟨F, hFs, hF_closed, hmF⟩ := hsv.exists_isClosed_diff_lt (μ := mv) (measure_ne_top mv sv) hηv.ne'
    have hdisj : Disjoint F Uᶜ := Set.disjoint_compl_right_iff_subset.mpr (hFs.trans hsU)
    obtain ⟨ψ, hψ_c, hψ_F, hψ_Uc, hψ_rng⟩ :
        ∃ ψ : α × β → ℝ, Continuous ψ ∧ (∀ p ∈ F, ψ p = 1) ∧ (∀ p ∈ Uᶜ, ψ p = 0) ∧
          (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) := by
      by_cases hFe : F = ∅
      · exact ⟨fun _ => 0, continuous_const, fun p hp => by simp [hFe] at hp, fun _ _ => rfl,
          fun _ => ⟨le_rfl, zero_le_one⟩⟩
      · by_cases hUe : Uᶜ = ∅
        · exact ⟨fun _ => 1, continuous_const, fun _ _ => rfl, fun p hp => by simp [hUe] at hp,
            fun _ => ⟨zero_le_one, le_rfl⟩⟩
        · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
          have hUne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUe
          have hsum_pos : ∀ p : α × β, 0 < Metric.infDist p F + Metric.infDist p Uᶜ := by
            intro p
            have h1 : 0 ≤ Metric.infDist p F := Metric.infDist_nonneg
            have h2 : 0 ≤ Metric.infDist p Uᶜ := Metric.infDist_nonneg
            by_contra hle; push Not at hle
            have hpF : p ∈ F := by
              rw [← hF_closed.closure_eq]
              exact (Metric.mem_closure_iff_infDist_zero hFne).mpr (by linarith)
            have hpU : p ∈ Uᶜ := by
              rw [← hU_open.isClosed_compl.closure_eq]
              exact (Metric.mem_closure_iff_infDist_zero hUne).mpr (by linarith)
            exact Set.disjoint_left.mp hdisj hpF hpU
          refine ⟨fun p => Metric.infDist p Uᶜ / (Metric.infDist p F + Metric.infDist p Uᶜ),
            (Metric.continuous_infDist_pt Uᶜ).div
              ((Metric.continuous_infDist_pt F).add (Metric.continuous_infDist_pt Uᶜ))
              (fun p => (hsum_pos p).ne'), ?_, ?_, ?_⟩
          · intro p hp
            dsimp only
            have h0 : Metric.infDist p F = 0 := Metric.infDist_zero_of_mem hp
            have hpos := hsum_pos p
            rw [h0, zero_add, div_self (by linarith)]
          · intro p hp; dsimp only; rw [Metric.infDist_zero_of_mem hp, zero_div]
          · intro p
            dsimp only
            have h1 : 0 ≤ Metric.infDist p F := Metric.infDist_nonneg
            have h2 : 0 ≤ Metric.infDist p Uᶜ := Metric.infDist_nonneg
            exact ⟨div_nonneg h2 (hsum_pos p).le, (div_le_one (hsum_pos p)).mpr (by linarith)⟩
    have hmv_UF : mv (U \ F) < ENNReal.ofReal (η / (2 * C)) := by
      have hsub : U \ F ⊆ (U \ sv) ∪ (sv \ F) := by
        intro p ⟨hpU, hpF⟩; by_cases hps : p ∈ sv
        · exact Or.inr ⟨hps, hpF⟩
        · exact Or.inl ⟨hpU, hps⟩
      calc mv (U \ F) ≤ mv (U \ sv) + mv (sv \ F) := (measure_mono hsub).trans (measure_union_le _ _)
        _ < ENNReal.ofReal (η / (4 * C)) + ENNReal.ofReal (η / (4 * C)) := ENNReal.add_lt_add hmU.2 hmF
        _ = ENNReal.ofReal (η / (2 * C)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have heq_m : m {q : α × (β × ι) | q.2.2 = v ∧ (q.1, q.2.1) ∈ U \ F} = mv (U \ F) := by
      rw [Measure.map_apply hm_proj (hU_open.measurableSet.diff hF_closed.measurableSet),
        Measure.restrict_apply (hm_proj (hU_open.measurableSet.diff hF_closed.measurableSet))]
      congr 1; ext q; simp [and_comm]
    exact ⟨ψ, F, U, hψ_c, hFs, hsU, hF_closed, hU_open, hψ_F, hψ_Uc, hψ_rng, heq_m ▸ hmv_UF⟩
  choose ψ F U hψ_c hFs hsU hF_cl hU_op hψ_F hψ_Uc hψ_rng hm_lt using hex
  let Ψ : α × (β × ι) → ℝ := fun q => ψ q.2.2 (q.1, q.2.1)
  have hΨ_meas : Measurable Ψ := by
    have hsum_eq : Ψ = fun q => ∑ v : ι, if q.2.2 = v then ψ v (q.1, q.2.1) else 0 := by
      ext q; simp [Ψ]
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun v _ => Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_snd.comp measurable_snd) (measurableSet_singleton v)
    · exact (hψ_c v).measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let Dset : Set (α × (β × ι)) := ⋃ v : ι, {q | q.2.2 = v ∧ (q.1, q.2.1) ∈ U v \ F v}
  have hDset_meas : MeasurableSet Dset :=
    MeasurableSet.iUnion fun v =>
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton v)).inter
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          ((hU_op v).measurableSet.diff (hF_cl v).measurableSet))
  have happrox : ∀ (ρ : Measure (α × (β × ι))) [IsProbabilityMeasure ρ], ρ ≤ m →
      |ρ.real s - ∫ q, Ψ q ∂ρ| ≤ ρ.real Dset := by
    intro ρ _ _
    have hint_s : Integrable (s.indicator (fun _ => (1 : ℝ))) ρ := (integrable_const 1).indicator hs
    have hint_Ψ : Integrable Ψ ρ := Integrable.of_bound hΨ_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_rng q.2.2 _).1]; exact (hψ_rng q.2.2 _).2)
    have hint_D : Integrable (Dset.indicator (fun _ => (1 : ℝ))) ρ := (integrable_const 1).indicator hDset_meas
    rw [show ρ.real s = ∫ q, s.indicator (fun _ => (1 : ℝ)) q ∂ρ by
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one],
      show ρ.real Dset = ∫ q, Dset.indicator (fun _ => (1 : ℝ)) q ∂ρ by
        rw [integral_indicator_const _ hDset_meas, smul_eq_mul, mul_one],
      ← integral_sub hint_s hint_Ψ]
    calc |∫ q, (s.indicator (fun _ => (1 : ℝ)) q - Ψ q) ∂ρ|
        ≤ ∫ q, |s.indicator (fun _ => (1 : ℝ)) q - Ψ q| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ q, Dset.indicator (fun _ => (1 : ℝ)) q ∂ρ := by
          refine integral_mono (hint_s.sub hint_Ψ).abs hint_D fun q => ?_
          set v := q.2.2
          by_cases hF : (q.1, q.2.1) ∈ F v
          · have hqs : q ∈ s := hFs v hF
            have hnotD : q ∉ Dset := by
              simp only [Dset, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and]
              intro v' hv' hUF; subst hv'; exact hUF.2 hF
            rw [Set.indicator_of_mem hqs, Set.indicator_of_notMem hnotD]
            change |1 - ψ v (q.1, q.2.1)| ≤ 0
            rw [hψ_F v _ hF, sub_self, abs_zero]
          · by_cases hU : (q.1, q.2.1) ∈ U v
            · have hqD : q ∈ Dset := Set.mem_iUnion.mpr ⟨v, rfl, hU, hF⟩
              rw [Set.indicator_of_mem hqD]
              by_cases hqs : q ∈ s
              · rw [Set.indicator_of_mem hqs]
                change |1 - ψ v (q.1, q.2.1)| ≤ 1
                rw [abs_of_nonneg (by linarith [(hψ_rng v (q.1, q.2.1)).2])]
                linarith [(hψ_rng v (q.1, q.2.1)).1]
              · rw [Set.indicator_of_notMem hqs, zero_sub, abs_neg]
                change |ψ v (q.1, q.2.1)| ≤ 1
                rw [abs_of_nonneg (hψ_rng v _).1]
                exact (hψ_rng v _).2
            · have hqs : q ∉ s := fun h => hU (hsU v h)
              have hnotD : q ∉ Dset := by
                simp only [Dset, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and]
                intro v' hv' hUF; subst hv'; exact hU hUF.1
              rw [Set.indicator_of_notMem hqs, Set.indicator_of_notMem hnotD]
              change |0 - ψ v (q.1, q.2.1)| ≤ 0
              rw [hψ_Uc v _ hU, sub_self, abs_zero]
  have hD_le : μ.real Dset + ν.real Dset ≤ η := by
    have hm_D : m Dset ≤ ∑ v : ι, m {q : α × (β × ι) | q.2.2 = v ∧ (q.1, q.2.1) ∈ U v \ F v} :=
      measure_iUnion_fintype_le m _
    have hsum_lt : ∑ v : ι, m {q : α × (β × ι) | q.2.2 = v ∧ (q.1, q.2.1) ∈ U v \ F v} ≤
        (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (η / (2 * C)) := by
      calc _ ≤ ∑ _v : ι, ENNReal.ofReal (η / (2 * C)) := Finset.sum_le_sum fun v _ => (hm_lt v).le
        _ = _ := by simp
    have hle_half : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (η / (2 * C)) ≤ ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (Fintype.card ι : ℝ) * (η / (2 * C)) ≤ C * (η / (2 * C)) :=
        mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (by positivity)
      calc _ ≤ C * (η / (2 * C)) := this
        _ = η / 2 := by field_simp [hC_pos.ne']
    have hm_real : m.real Dset ≤ η / 2 := by
      rw [measureReal_def]
      calc (m Dset).toReal ≤ (ENNReal.ofReal (η / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm_D.trans (hsum_lt.trans hle_half))
        _ = η / 2 := ENNReal.toReal_ofReal (by positivity)
    have hsum : μ.real Dset + ν.real Dset = m.real Dset := by
      simp only [m, measureReal_def, Measure.add_apply]
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)]
    linarith
  have hμ := happrox μ (Measure.le_add_right le_rfl)
  have hν := happrox ν (Measure.le_add_left le_rfl)
  have hc := hcont Ψ (fun v => hψ_c v) (fun q => hψ_rng q.2.2 _)
  have htri : |μ.real s - ν.real s| ≤
      |μ.real s - ∫ q, Ψ q ∂μ| + |∫ q, Ψ q ∂μ - ∫ q, Ψ q ∂ν| + |ν.real s - ∫ q, Ψ q ∂ν| := by
    calc |μ.real s - ν.real s|
        = |(μ.real s - ∫ q, Ψ q ∂μ) + ((∫ q, Ψ q ∂μ - ∫ q, Ψ q ∂ν) - (ν.real s - ∫ q, Ψ q ∂ν))| := by ring_nf
      _ ≤ |μ.real s - ∫ q, Ψ q ∂μ| + |(∫ q, Ψ q ∂μ - ∫ q, Ψ q ∂ν) - (ν.real s - ∫ q, Ψ q ∂ν)| := abs_add_le _ _
      _ ≤ |μ.real s - ∫ q, Ψ q ∂μ| + (|∫ q, Ψ q ∂μ - ∫ q, Ψ q ∂ν| + |ν.real s - ∫ q, Ψ q ∂ν|) :=
          add_le_add le_rfl (abs_sub _ _)
      _ = _ := by ring
  linarith

/-! ### Part 2: Gaussian Mollification (`C^1` with bounded gradient) -/

/-- Gaussian mollification `mollify δ ψ y := E_{W ~ N(0, I_r)}[ψ (y + δ W)]`. -/
def mollify {r : ℕ} (δ : ℝ) (ψ : (Fin r → ℝ) → ℝ) (y : Fin r → ℝ) : ℝ :=
  ∫ w : Fin r → ℝ, ψ (y + δ • w) ∂(gaussVec r)

set_option maxHeartbeats 400000 in
/-- For `gaussVec r`, change of variables `u = y + δ • w` expresses `∫ ψ(y + δ w) d(gaussVec r)`
as the Lebesgue integral `∫ u, ψ u * ∏ j, gaussianPDFReal (y j) δ² (u j) du`. -/
private theorem integral_gaussVec_shift_scale :
    ∀ {r : ℕ} {δ : ℝ} (hδ : 0 < δ) (y : Fin r → ℝ) (f : (Fin r → ℝ) → ℝ)
      (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C),
    ∫ w : Fin r → ℝ, f (y + δ • w) ∂(gaussVec r) =
      ∫ u : Fin r → ℝ, f u * ∏ j : Fin r, gaussianPDFReal (y j) ⟨δ ^ 2, sq_nonneg δ⟩ (u j) ∂volume := by
  intro r
  induction r with
  | zero =>
    intro δ _ y f _ _
    have hy : ∀ w : Fin 0 → ℝ, y + δ • w = ![] := fun _ => Subsingleton.elim _ _
    have hf0 : ∀ u : Fin 0 → ℝ, f u = f ![] := fun u => congr_arg f (Subsingleton.elim _ _)
    simp only [hy, hf0, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have h1 : (gaussVec 0 : Measure (Fin 0 → ℝ)) Set.univ = 1 := measure_univ
    have h2 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    simp [integral_const, measureReal_def, h1, h2]
  | succ r ih =>
    intro δ hδ y f hf_meas ⟨C, hC⟩
    let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
    have hv_ne : v ≠ 0 := by
      intro h; have : δ ^ 2 = 0 := congr_arg NNReal.toReal h; nlinarith
    -- Split `Fin (r + 1) → ℝ` into `ℝ × (Fin r → ℝ)` via `Fin.cons`
    have hmp_g : MeasurePreserving (fun p : ℝ × (Fin r → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
        ((gaussianReal 0 1).prod (gaussVec r)) (gaussVec (r + 1)) := by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => gaussianReal 0 1) 0).symm
      unfold gaussVec
      convert h using 1
      ext ⟨x, u⟩ i; refine Fin.cases ?_ ?_ i <;> simp
    have hmp_v : MeasurePreserving (fun p : ℝ × (Fin r → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
        ((volume : Measure ℝ).prod (volume : Measure (Fin r → ℝ))) (volume : Measure (Fin (r + 1) → ℝ)) := by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => (volume : Measure ℝ)) 0).symm
      convert h using 1
      ext ⟨x, u⟩ i; refine Fin.cases ?_ ?_ i <;> simp
    have hcons_cont : Continuous (fun p : ℝ × (Fin r → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ i
      · exact continuous_fst
      · intro j; exact (continuous_apply j).comp continuous_snd
    have h1 : ∫ w : Fin (r + 1) → ℝ, f (y + δ • w) ∂(gaussVec (r + 1)) =
        ∫ p : ℝ × (Fin r → ℝ), f (Fin.cons (y 0 + δ * p.1) (Fin.tail y + δ • p.2))
          ∂((gaussianReal 0 1).prod (gaussVec r)) := by
      have hm_f : AEStronglyMeasurable (fun w : Fin (r + 1) → ℝ => f (y + δ • w))
          (gaussVec (r + 1)) :=
        (hf_meas.comp (measurable_const.add (measurable_id.const_smul δ))).aestronglyMeasurable
      rw [← hmp_g.map_eq, integral_map hmp_g.measurable.aemeasurable (hmp_g.map_eq.symm ▸ hm_f)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      apply congrArg f
      ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
    rw [h1]
    have hint_g : Integrable (fun p : ℝ × (Fin r → ℝ) =>
        f (Fin.cons (y 0 + δ * p.1) (Fin.tail y + δ • p.2)))
        ((gaussianReal 0 1).prod (gaussVec r)) := by
      have hm1 : Measurable (fun p : ℝ × (Fin r → ℝ) => y 0 + δ * p.1) :=
        measurable_const.add (measurable_fst.const_mul δ)
      have hm2 : Measurable (fun p : ℝ × (Fin r → ℝ) => Fin.tail y + δ • p.2) :=
        measurable_const.add (measurable_snd.const_smul δ)
      have hm : Measurable (fun p : ℝ × (Fin r → ℝ) =>
          f (Fin.cons (y 0 + δ * p.1) (Fin.tail y + δ • p.2))) :=
        hf_meas.comp (hcons_cont.measurable.comp (hm1.prodMk hm2))
      exact Integrable.of_bound hm.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact (hC _).trans (le_max_left _ _))
    rw [integral_prod _ hint_g]
    -- Apply IH to the inner integral over `Fin r → ℝ` for each fixed `x : ℝ`
    have hinner : ∀ x : ℝ,
        ∫ w : Fin r → ℝ, f (Fin.cons (y 0 + δ * x) (Fin.tail y + δ • w)) ∂(gaussVec r) =
        ∫ u : Fin r → ℝ, f (Fin.cons (y 0 + δ * x) u) *
          ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume := by
      intro x
      exact ih hδ (Fin.tail y) (fun u => f (Fin.cons (y 0 + δ * x) u))
        (hf_meas.comp (hcons_cont.measurable.comp (measurable_const.prodMk measurable_id)))
        ⟨C, fun u => hC _⟩
    simp_rw [hinner]
    -- Change of variables in 1D: `x ~ N(0, 1)` → `t = y 0 + δ * x ~ N(y 0, δ^2)`
    have h1d : ∀ (g : ℝ → ℝ), Measurable g → (∃ K, ∀ t, |g t| ≤ K) →
        ∫ x : ℝ, g (y 0 + δ * x) ∂(gaussianReal 0 1) =
        ∫ t : ℝ, g t * gaussianPDFReal (y 0) v t ∂volume := by
      intro g hg ⟨K, hK⟩
      have hmap : (gaussianReal 0 1).map (fun x : ℝ => y 0 + δ * x) = gaussianReal (y 0) v := by
        have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) δ
        have h' := gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) (y 0)
        rw [mul_zero, mul_one] at h
        have h'' : (gaussianReal 0 1).map (fun x : ℝ => δ * x) = gaussianReal 0 v := by
          convert h using 2; ext; rfl
        have hcomp : (fun x : ℝ => y 0 + δ * x) = (fun z : ℝ => z + y 0) ∘ (fun x : ℝ => δ * x) := by
          ext x; change y 0 + δ * x = δ * x + y 0; ring
        rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h'', h', zero_add]
      have hmp1 := integral_map (μ := gaussianReal 0 1) (φ := fun x => y 0 + δ * x) (f := g)
        (by fun_prop) hg.aestronglyMeasurable
      rw [hmap] at hmp1
      rw [← hmp1, gaussianReal_of_var_ne_zero (y 0) hv_ne,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF (y 0) v)
          (ae_of_all _ fun _ => gaussianPDF_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg (y 0) v t),
        smul_eq_mul, mul_comm]
    -- Apply `h1d` to `g t := ∫ u, f (Fin.cons t u) * ∏ j, gaussianPDFReal (Fin.tail y j) v (u j) du`
    have hprod_pdf_int : Integrable (fun u : Fin r → ℝ =>
        ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j)) (volume : Measure (Fin r → ℝ)) :=
      integrable_fintype_prod_vol (f := fun j => gaussianPDFReal (Fin.tail y j) v)
        (fun j => integrable_gaussianPDFReal (Fin.tail y j) v)
    have hg_meas : Measurable (fun t : ℝ =>
        ∫ u : Fin r → ℝ, f (Fin.cons t u) *
          ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume) := by
      have hm_pair : Measurable (fun p : ℝ × (Fin r → ℝ) =>
          f (Fin.cons p.1 p.2) * ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (p.2 j)) :=
        (hf_meas.comp hcons_cont.measurable).mul
          ((Finset.measurable_prod _ fun j _ =>
            (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)).comp measurable_snd)
      exact hm_pair.stronglyMeasurable.integral_prod_right.measurable
    have hg_bdd : ∃ K, ∀ t : ℝ,
        |∫ u : Fin r → ℝ, f (Fin.cons t u) *
          ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume| ≤ K := by
      refine ⟨max C 0 * ∫ u : Fin r → ℝ, ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume,
        fun t => ?_⟩
      calc |∫ u, f (Fin.cons t u) * ∏ j, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume|
          ≤ ∫ u, |f (Fin.cons t u) * ∏ j, gaussianPDFReal (Fin.tail y j) v (u j)| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : Fin r → ℝ, max C 0 * ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume := by
            refine integral_mono ?_ (hprod_pdf_int.const_mul (max C 0)) fun u => ?_
            · have hm : AEStronglyMeasurable (fun u : Fin r → ℝ =>
                  |f (Fin.cons t u) * ∏ j, gaussianPDFReal (Fin.tail y j) v (u j)|) volume :=
                ((hf_meas.comp (hcons_cont.measurable.comp (measurable_const.prodMk measurable_id))).mul
                  (Finset.measurable_prod _ fun j _ =>
                    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).abs.aestronglyMeasurable
              refine (hprod_pdf_int.const_mul (max C 0)).mono' hm (Filter.Eventually.of_forall fun u => ?_)
              rw [Real.norm_eq_abs, abs_abs, abs_mul,
                abs_of_nonneg (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_right ((hC (Fin.cons t u)).trans (le_max_left _ _))
                (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)
            · rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_right ((hC (Fin.cons t u)).trans (le_max_left _ _))
                (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)
        _ = max C 0 * ∫ u : Fin r → ℝ, ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume := by
            rw [integral_const_mul_vol]
    rw [h1d _ hg_meas hg_bdd]
    -- Reassemble the product integral over `ℝ × (Fin r → ℝ)` back to `Fin (r + 1) → ℝ`
    have hint_v : Integrable (fun p : ℝ × (Fin r → ℝ) =>
        f (Fin.cons p.1 p.2) * (gaussianPDFReal (y 0) v p.1 *
          ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (p.2 j)))
        ((volume : Measure ℝ).prod (volume : Measure (Fin r → ℝ))) := by
      have hm : Measurable (fun p : ℝ × (Fin r → ℝ) =>
          f (Fin.cons p.1 p.2) * (gaussianPDFReal (y 0) v p.1 *
            ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (p.2 j))) :=
        (hf_meas.comp hcons_cont.measurable).mul
          (((measurable_gaussianPDFReal _ _).comp measurable_fst).mul
            ((Finset.measurable_prod _ fun j _ =>
              (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)).comp measurable_snd))
      have hdom : Integrable (fun p : ℝ × (Fin r → ℝ) =>
          max C 0 * (gaussianPDFReal (y 0) v p.1 *
            ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (p.2 j)))
          ((volume : Measure ℝ).prod (volume : Measure (Fin r → ℝ))) :=
        ((integrable_gaussianPDFReal (y 0) v).mul_prod hprod_pdf_int).const_mul (max C 0)
      refine hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _))
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _))
    have hpull : ∫ t : ℝ, (∫ u : Fin r → ℝ, f (Fin.cons t u) *
          ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (u j) ∂volume) *
          gaussianPDFReal (y 0) v t ∂volume =
        ∫ p : ℝ × (Fin r → ℝ), f (Fin.cons p.1 p.2) *
          (gaussianPDFReal (y 0) v p.1 *
            ∏ j : Fin r, gaussianPDFReal (Fin.tail y j) v (p.2 j))
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin r → ℝ))) := by
      rw [integral_prod _ hint_v]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    have hm_v : AEStronglyMeasurable (fun u : Fin (r + 1) → ℝ =>
        f u * ∏ j : Fin (r + 1), gaussianPDFReal (y j) v (u j)) volume :=
      (hf_meas.mul (Finset.measurable_prod _ fun j _ =>
        (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).aestronglyMeasurable
    rw [hpull]
    symm
    rw [← hmp_v.map_eq, integral_map hmp_v.measurable.aemeasurable (hmp_v.map_eq.symm ▸ hm_v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    congr 1
    rw [Fin.prod_univ_succ]
    simp only [Fin.tail, Fin.cons_zero, Fin.cons_succ]
    rfl

/-- Elementary Gaussian domination: `exp(-(u - y)^2 / (2 δ^2)) ≤ exp(1 / (2 δ^2)) * exp(-(u - y₀)^2 / (4 δ^2))`
whenever `|y - y₀| ≤ 1`. -/
private theorem exp_shift_le_double_var {δ u y y₀ : ℝ} (hδ : 0 < δ) (hy : |y - y₀| ≤ 1) :
    Real.exp (-(u - y) ^ 2 / (2 * δ ^ 2)) ≤
      Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-(u - y₀) ^ 2 / (4 * δ ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : (y - y₀) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2; simpa [sq_abs] using this
  have hquad : (u - y₀) ^ 2 ≤ 2 * (u - y) ^ 2 + 2 * (y - y₀) ^ 2 := by
    nlinarith [sq_nonneg ((u - y) - (y - y₀))]
  have hden : 0 < 4 * δ ^ 2 := by positivity
  rw [show -(u - y) ^ 2 / (2 * δ ^ 2) = (-2 * (u - y) ^ 2) / (4 * δ ^ 2) by field_simp; ring]
  rw [show 1 / (2 * δ ^ 2) + -(u - y₀) ^ 2 / (4 * δ ^ 2) = (2 - (u - y₀) ^ 2) / (4 * δ ^ 2) by
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

set_option maxHeartbeats 600000 in
/-- `mollify δ ψ` is `C^1`, takes values in `[0, 1]`, and has gradient entries bounded by `δ⁻¹`. -/
theorem mollify_properties {r : ℕ} {δ : ℝ} (hδ : 0 < δ) {ψ : (Fin r → ℝ) → ℝ}
    (hψ_meas : Measurable ψ) (hψ_rng : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ContDiff ℝ 1 (mollify δ ψ) ∧
    (∀ y, 0 ≤ mollify δ ψ y ∧ mollify δ ψ y ≤ 1) ∧
    (∀ y i, |fderiv ℝ (mollify δ ψ) y (Pi.single i 1)| ≤ δ⁻¹) := by
  let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) := sq_pos_of_pos hδ
  have hv_ne : v ≠ 0 := by intro h; exact hv_pos.ne' (by rw [h]; rfl)
  -- Value bounds `0 ≤ mollify δ ψ y ≤ 1`
  have hrng : ∀ y, 0 ≤ mollify δ ψ y ∧ mollify δ ψ y ≤ 1 := by
    intro y
    unfold mollify
    have hint : Integrable (fun w : Fin r → ℝ => ψ (y + δ • w)) (gaussVec r) :=
      Integrable.of_bound
        (hψ_meas.comp (measurable_const.add (measurable_id.const_smul δ))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ_rng _).1]; exact (hψ_rng _).2)
    refine ⟨integral_nonneg fun w => (hψ_rng _).1, ?_⟩
    calc ∫ w, ψ (y + δ • w) ∂(gaussVec r)
        ≤ ∫ _w, (1 : ℝ) ∂(gaussVec r) := integral_mono hint (integrable_const 1) fun w => (hψ_rng _).2
      _ = 1 := by simp
  -- Integral formula for `mollify δ ψ`
  have hmoll_eq : ∀ y : Fin r → ℝ,
      mollify δ ψ y = ∫ u : Fin r → ℝ, ψ u * ∏ j : Fin r, gaussianPDFReal (y j) v (u j) ∂volume :=
    fun y => integral_gaussVec_shift_scale hδ y ψ hψ_meas ⟨1, fun u => by
      rw [abs_of_nonneg (hψ_rng u).1]; exact (hψ_rng u).2⟩
  -- Define candidate Fréchet derivative `L y : (Fin r → ℝ) →L[ℝ] ℝ`
  let K : (Fin r → ℝ) → (Fin r → ℝ) → ℝ := fun y u =>
    ∏ j : Fin r, gaussianPDFReal (y j) v (u j)
  let G : (Fin r → ℝ) → (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] ℝ := fun y u =>
    ∑ i : Fin r, (ψ u * ((u i - y i) / δ ^ 2) * K y u) • ContinuousLinearMap.proj i
  -- Prove `HasFDerivAt (fun y => ψ u * K y u) (G y u) y` for each `y, u`
  have hK_fderiv : ∀ y u : Fin r → ℝ,
      HasFDerivAt (fun y' : Fin r → ℝ => ψ u * K y' u) (G y u) y := by
    intro y u
    have hfac : ∀ j : Fin r, HasFDerivAt (fun y' : Fin r → ℝ => gaussianPDFReal (y' j) v (u j))
        ((((u j - y j) / δ ^ 2) * gaussianPDFReal (y j) v (u j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) y := by
      intro j
      have h1d : HasDerivAt (fun t : ℝ => gaussianPDFReal t v (u j))
          (((u j - y j) / δ ^ 2) * gaussianPDFReal (y j) v (u j)) (y j) := by
        have hv_val : (v : ℝ) = δ ^ 2 := rfl
        have heq : (fun t : ℝ => gaussianPDFReal t v (u j)) =
            fun t => (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ * Real.exp (-(u j - t) ^ 2 / (2 * δ ^ 2)) := by
          ext t; rw [gaussianPDFReal, hv_val]
        rw [heq]
        have hinner : HasDerivAt (fun t : ℝ => -(u j - t) ^ 2 / (2 * δ ^ 2))
            ((u j - y j) / δ ^ 2) (y j) := by
          have hsub : HasDerivAt (fun t : ℝ => u j - t) (-1) (y j) :=
            (hasDerivAt_id (y j)).const_sub (u j)
          have hsq := (hsub.pow 2).neg.div_const (2 * δ ^ 2)
          convert hsq using 1; field_simp [hδ.ne']; ring
        have hexp := (hinner.exp).const_mul (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹
        convert hexp using 1
        rw [gaussianPDFReal, hv_val]; ring
      have hcomp := (h1d.hasFDerivAt).comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).hasFDerivAt
      have heq_clm : (((u j - y j) / δ ^ 2) * gaussianPDFReal (y j) v (u j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j =
          (ContinuousLinearMap.toSpanSingleton ℝ
            (((u j - y j) / δ ^ 2) * gaussianPDFReal (y j) v (u j))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j) := by
        ext h; simp [mul_comm]
      rw [heq_clm]
      exact hcomp
    have hprod_finset : ∀ s : Finset (Fin r),
        HasFDerivAt (fun y' : Fin r → ℝ => ∏ j ∈ s, gaussianPDFReal (y' j) v (u j))
          (∑ i ∈ s, (∏ j ∈ s.erase i, gaussianPDFReal (y j) v (u j)) •
            ((((u i - y i) / δ ^ 2) * gaussianPDFReal (y i) v (u i)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i)) y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact hasFDerivAt_const (1 : ℝ) y
      | @insert a s ha ih =>
        have hmul_a := (hfac a).mul ih
        convert hmul_a using 1
        · ext y'; exact Finset.prod_insert ha
        · rw [Finset.sum_insert ha, Finset.erase_insert ha]
          ext h
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h' => ha (h' ▸ hi)
          have herase : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne.symm
          rw [herase, Finset.prod_insert (by simp [ha])]; ring
    have hmul := (hprod_finset Finset.univ).const_mul (ψ u)
    convert hmul using 1
    ext h
    simp only [G, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hK_split : K y u = gaussianPDFReal (y i) v (u i) *
        ∏ j ∈ Finset.univ.erase i, gaussianPDFReal (y j) v (u j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => gaussianPDFReal (y j) v (u j))
        (Finset.mem_univ i)).symm
    rw [hK_split]; ring
  -- Local dominating bound on `Metric.ball y₀ 1`
  have hdom_ball : ∀ y₀ : Fin r → ℝ,
      ∃ B : (Fin r → ℝ) → ℝ, Integrable B volume ∧
        ∀ y ∈ Metric.ball y₀ 1, ∀ u : Fin r → ℝ, ‖G y u‖ ≤ B u := by
    intro y₀
    let v2 : ℝ≥0 := ⟨2 * δ ^ 2, by positivity⟩
    let c0 : ℝ := Real.sqrt 2 * Real.exp (1 / (2 * δ ^ 2))
    have hc0_pos : 0 < c0 := by positivity
    have hfac_dom : ∀ (j : Fin r) (y : Fin r → ℝ), y ∈ Metric.ball y₀ 1 → ∀ u : Fin r → ℝ,
        gaussianPDFReal (y j) v (u j) ≤ c0 * gaussianPDFReal (y₀ j) v2 (u j) := by
      intro j y hy u
      have hyj : |y j - y₀ j| ≤ 1 := by
        have h1 : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        exact ((norm_le_pi_norm (y - y₀) j).trans h1.le)
      have hv_coe : (v : ℝ) = δ ^ 2 := rfl
      have hv2_coe : (v2 : ℝ) = 2 * δ ^ 2 := rfl
      unfold gaussianPDFReal
      rw [hv_coe, hv2_coe]
      simp only [c0]
      have hsqrt : Real.sqrt (2 * Real.pi * (2 * δ ^ 2)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi * δ ^ 2) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      rw [hsqrt, mul_inv, show Real.sqrt 2 * Real.exp (1 / (2 * δ ^ 2)) *
          ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ *
            Real.exp (-(u j - y₀ j) ^ 2 / (2 * (2 * δ ^ 2)))) =
          (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ *
            (Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-(u j - y₀ j) ^ 2 / (4 * δ ^ 2))) by
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          rw [show -(u j - y₀ j) ^ 2 / (2 * (2 * δ ^ 2)) = -(u j - y₀ j) ^ 2 / (4 * δ ^ 2) by ring]
          field_simp [hs2]]
      exact mul_le_mul_of_nonneg_left (exp_shift_le_double_var hδ hyj) (by positivity)
    -- Bound `‖G y u‖ ≤ (c0^r / δ^2) * (∑ i, (|u i - y₀ i| + 1)) * ∏ j, gaussianPDFReal (y₀ j) v2 (u j)`
    let B : (Fin r → ℝ) → ℝ := fun u =>
      (c0 ^ r / δ ^ 2) * (∑ i : Fin r, (|u i - y₀ i| + 1)) *
        ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j)
    have hB_int : Integrable B volume := by
      have hterm : ∀ i : Fin r, Integrable (fun u : Fin r → ℝ =>
          (|u i - y₀ i| + 1) * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j)) volume := by
        intro i
        have hsplit : (fun u : Fin r → ℝ =>
            (|u i - y₀ i| + 1) * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j)) =
            fun u => ∏ j : Fin r, (if j = i then (|u j - y₀ j| + 1) * gaussianPDFReal (y₀ j) v2 (u j)
              else gaussianPDFReal (y₀ j) v2 (u j)) := by
          ext u
          rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussianPDFReal (y₀ j) v2 (u j)) (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if j = i then (|u j - y₀ j| + 1) * gaussianPDFReal (y₀ j) v2 (u j)
              else gaussianPDFReal (y₀ j) v2 (u j)) (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : ∏ j ∈ Finset.univ.erase i,
              (if j = i then (|u j - y₀ j| + 1) * gaussianPDFReal (y₀ j) v2 (u j)
                else gaussianPDFReal (y₀ j) v2 (u j)) =
              ∏ j ∈ Finset.univ.erase i, gaussianPDFReal (y₀ j) v2 (u j) :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]; ring
        rw [hsplit]
        let f1d : Fin r → ℝ → ℝ := fun j x =>
          if j = i then (|x - y₀ j| + 1) * gaussianPDFReal (y₀ j) v2 x
          else gaussianPDFReal (y₀ j) v2 x
        have h1d : ∀ j : Fin r, Integrable (f1d j) volume := by
          intro j
          by_cases hji : j = i
          · simp only [f1d, hji, ↓reduceIte]
            have hv2_pos : (0 : ℝ) < (v2 : ℝ) := by change 0 < 2 * δ ^ 2; positivity
            have hv2_ne : v2 ≠ 0 := by intro h; exact hv2_pos.ne' (by rw [h]; rfl)
            have hmem : Integrable (fun x : ℝ => |x - y₀ i| + 1) (gaussianReal (y₀ i) v2) :=
              ((memLp_id_gaussianReal (μ := y₀ i) (v := v2) 1).integrable le_rfl |>.sub
                (integrable_const (y₀ i))).abs.add (integrable_const 1)
            rw [gaussianReal_of_var_ne_zero (y₀ i) hv2_ne,
              integrable_withDensity_iff (measurable_gaussianPDF (y₀ i) v2)
                (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hmem
            refine hmem.congr (Filter.Eventually.of_forall fun x => ?_)
            simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
              smul_eq_mul, mul_comm]
          · simp only [f1d, hji, ↓reduceIte]
            exact integrable_gaussianPDFReal (y₀ j) v2
        change Integrable (fun u : Fin r → ℝ => ∏ j : Fin r, f1d j (u j)) volume
        exact integrable_fintype_prod_vol h1d
      have hsum_int : Integrable (fun u : Fin r → ℝ =>
          ∑ i : Fin r, (|u i - y₀ i| + 1) * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j)) volume :=
        integrable_sum_na Finset.univ (fun i _ => hterm i)
      have hB_eq : B = fun u => (c0 ^ r / δ ^ 2) *
          ∑ i : Fin r, (|u i - y₀ i| + 1) * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j) := by
        ext u; simp only [B, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hB_eq]
      exact hsum_int.const_mul _
    refine ⟨B, hB_int, fun y hy u => ?_⟩
    have hK_le : K y u ≤ c0 ^ r * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j) := by
      calc K y u ≤ ∏ j : Fin r, (c0 * gaussianPDFReal (y₀ j) v2 (u j)) :=
            prod_le_prod_na Finset.univ (fun j _ => gaussianPDFReal_nonneg _ _ _)
              (fun j _ => hfac_dom j y hy u)
        _ = c0 ^ r * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖G y u‖
        ≤ ∑ i : Fin r, ‖(ψ u * ((u i - y i) / δ ^ 2) * K y u) • ContinuousLinearMap.proj (R := ℝ) i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin r, |ψ u * ((u i - y i) / δ ^ 2) * K y u| * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa [one_mul] using norm_le_pi_norm v i
      _ ≤ ∑ i : Fin r, ((|u i - y₀ i| + 1) / δ ^ 2) *
            (c0 ^ r * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_one, abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ),
            abs_of_nonneg (hψ_rng u).1, abs_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
          have hyi : |y i - y₀ i| ≤ 1 := by
            have h1 : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            exact (norm_le_pi_norm (y - y₀) i).trans h1.le
          have htri : |u i - y i| ≤ |u i - y₀ i| + 1 := by
            calc |u i - y i| = |(u i - y₀ i) - (y i - y₀ i)| := by ring_nf
              _ ≤ |u i - y₀ i| + |y i - y₀ i| := abs_sub _ _
              _ ≤ |u i - y₀ i| + 1 := by linarith
          calc ψ u * (|u i - y i| / δ ^ 2) * K y u
              ≤ 1 * ((|u i - y₀ i| + 1) / δ ^ 2) *
                  (c0 ^ r * ∏ j : Fin r, gaussianPDFReal (y₀ j) v2 (u j)) := by
                refine mul_le_mul (mul_le_mul (hψ_rng u).2
                  (div_le_div_of_nonneg_right htri (sq_nonneg δ)) (by positivity) zero_le_one)
                  hK_le (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _) (by positivity)
            _ = _ := by rw [one_mul]
      _ = B u := by
          simp only [B, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
  -- Apply `hasFDerivAt_integral_of_dominated_of_fderiv_le` at every `y₀`
  have hfderiv : ∀ y₀ : Fin r → ℝ,
      HasFDerivAt (mollify δ ψ) (∫ u : Fin r → ℝ, G y₀ u ∂volume) y₀ := by
    intro y₀
    obtain ⟨B, hB_int, hB_le⟩ := hdom_ball y₀
    have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (fun u => ψ u * K y u) volume :=
      Filter.Eventually.of_forall fun y =>
        (hψ_meas.mul (Finset.measurable_prod _ fun j _ =>
          (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).aestronglyMeasurable
    have hF_int : Integrable (fun u => ψ u * K y₀ u) volume := by
      have hK_int : Integrable (fun u => K y₀ u) volume :=
        integrable_fintype_prod_vol (f := fun j => gaussianPDFReal (y₀ j) v)
          (fun j => integrable_gaussianPDFReal (y₀ j) v)
      refine hK_int.mono' (hψ_meas.mul (Finset.measurable_prod _ fun j _ =>
        (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_rng u).1,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _) (hψ_rng u).2
    have hG_meas : AEStronglyMeasurable (fun u => G y₀ u) volume := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      exact (((hψ_meas.mul (((measurable_pi_apply i).sub measurable_const).div_const _)).mul
        (Finset.measurable_prod _ fun j _ =>
          (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).aestronglyMeasurable).smul
        aestronglyMeasurable_const
    have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y₀ zero_lt_one)
      hF_meas hF_int hG_meas
      (Filter.Eventually.of_forall fun u y hy => hB_le y hy u) hB_int
      (Filter.Eventually.of_forall fun u y _ => hK_fderiv y u)
    have hfun_eq : (fun y => ∫ u, ψ u * K y u ∂volume) = mollify δ ψ := by
      ext y; exact (hmoll_eq y).symm
    rw [hfun_eq] at hres
    exact hres
  -- Continuity of `fderiv ℝ (mollify δ ψ)` via `continuousAt_of_dominated`
  have hfderiv_cont : Continuous (fderiv ℝ (mollify δ ψ)) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    have heq : fderiv ℝ (mollify δ ψ) = fun y => ∫ u : Fin r → ℝ, G y u ∂volume := by
      funext y; exact (hfderiv y).fderiv
    rw [heq]
    obtain ⟨B, hB_int, hB_le⟩ := hdom_ball y₀
    refine continuousAt_of_dominated (bound := B) ?_ ?_ hB_int ?_
    · exact Filter.Eventually.of_forall fun y =>
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          (((hψ_meas.mul (((measurable_pi_apply i).sub measurable_const).div_const _)).mul
            (Finset.measurable_prod _ fun j _ =>
              (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).aestronglyMeasurable).smul
            aestronglyMeasurable_const
    · filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
      exact Filter.Eventually.of_forall fun u => hB_le y hy u
    · refine Filter.Eventually.of_forall fun u => ?_
      have hG_cont : Continuous (fun y : Fin r → ℝ => G y u) := by
        refine continuous_sum_na Finset.univ fun i _ =>
          Continuous.smul (f := fun y : Fin r → ℝ => ψ u * ((u i - y i) / δ ^ 2) * K y u)
            (g := fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i)
            ?_ continuous_const
        refine (continuous_const.mul ((continuous_const.sub (continuous_apply i)).div_const _)).mul ?_
        refine continuous_prod_na (Finset.univ : Finset (Fin r)) fun j _ => ?_
        have hpdf_cont : Continuous (fun t : ℝ => gaussianPDFReal t v (u j)) := by
          unfold gaussianPDFReal
          exact continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub continuous_id).pow 2).neg.div_const _))
        exact hpdf_cont.comp (continuous_apply j)
      exact hG_cont.continuousAt
  have hC1 : ContDiff ℝ 1 (mollify δ ψ) :=
    contDiff_one_iff_fderiv.mpr ⟨fun y => (hfderiv y).differentiableAt, hfderiv_cont⟩
  -- Gradient entry bound `|fderiv ℝ (mollify δ ψ) y (Pi.single i 1)| ≤ δ⁻¹`
  have hgrad_bd : ∀ y i, |fderiv ℝ (mollify δ ψ) y (Pi.single i 1)| ≤ δ⁻¹ := by
    intro y i
    rw [(hfderiv y).fderiv]
    have hint_G : Integrable (fun u => G y u) volume := by
      obtain ⟨B, hB_int, hB_le⟩ := hdom_ball y
      have hG_meas : AEStronglyMeasurable (fun u => G y u) volume :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ =>
          (((hψ_meas.mul (((measurable_pi_apply k).sub measurable_const).div_const _)).mul
            (Finset.measurable_prod _ fun j _ =>
              (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).aestronglyMeasurable).smul
            aestronglyMeasurable_const
      exact hB_int.mono' hG_meas (Filter.Eventually.of_forall fun u =>
        hB_le y (Metric.mem_ball_self zero_lt_one) u)
    have heval := ContinuousLinearMap.integral_apply hint_G (Pi.single i (1 : ℝ))
    rw [heval]
    have hsimp : ∀ u : Fin r → ℝ, G y u (Pi.single i 1) = ψ u * ((u i - y i) / δ ^ 2) * K y u := by
      intro u
      simp only [G, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hsimp]
    -- Bound `|∫ ψ u * ((u i - y i) / δ^2) * K y u du| ≤ ∫ |u i - y i| / δ^2 * K y u du`
    have hint_abs : Integrable (fun u : Fin r → ℝ => (|u i - y i| / δ ^ 2) * K y u) volume := by
      have hsplit : (fun u : Fin r → ℝ => (|u i - y i| / δ ^ 2) * K y u) =
          fun u => (δ ^ 2)⁻¹ * ∏ j : Fin r,
            (if j = i then |u j - y j| * gaussianPDFReal (y j) v (u j)
             else gaussianPDFReal (y j) v (u j)) := by
        ext u
        simp only [K]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussianPDFReal (y j) v (u j)) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then |u j - y j| * gaussianPDFReal (y j) v (u j)
            else gaussianPDFReal (y j) v (u j)) (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∏ j ∈ Finset.univ.erase i,
            (if j = i then |u j - y j| * gaussianPDFReal (y j) v (u j)
              else gaussianPDFReal (y j) v (u j)) =
            ∏ j ∈ Finset.univ.erase i, gaussianPDFReal (y j) v (u j) :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hrest]; ring
      rw [hsplit]
      let g1d : Fin r → ℝ → ℝ := fun j x =>
        if j = i then |x - y j| * gaussianPDFReal (y j) v x
        else gaussianPDFReal (y j) v x
      have h1d : ∀ j : Fin r, Integrable (g1d j) volume := by
        intro j
        by_cases hji : j = i
        · simp only [g1d, hji, ↓reduceIte]
          have hmem : Integrable (fun x : ℝ => |x - y i|) (gaussianReal (y i) v) :=
            ((memLp_id_gaussianReal (μ := y i) (v := v) 1).integrable le_rfl |>.sub
              (integrable_const (y i))).abs
          rw [gaussianReal_of_var_ne_zero (y i) hv_ne,
            integrable_withDensity_iff (measurable_gaussianPDF (y i) v)
              (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hmem
          refine hmem.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
            smul_eq_mul, mul_comm]
        · simp only [g1d, hji, ↓reduceIte]; exact integrable_gaussianPDFReal (y j) v
      exact (integrable_fintype_prod_vol (f := g1d) h1d).const_mul _
    have hle1 : |∫ u : Fin r → ℝ, ψ u * ((u i - y i) / δ ^ 2) * K y u ∂volume| ≤
        ∫ u : Fin r → ℝ, (|u i - y i| / δ ^ 2) * K y u ∂volume := by
      calc |∫ u, ψ u * ((u i - y i) / δ ^ 2) * K y u ∂volume|
          ≤ ∫ u, |ψ u * ((u i - y i) / δ ^ 2) * K y u| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ u, (|u i - y i| / δ ^ 2) * K y u ∂volume := by
            refine integral_mono ?_ hint_abs fun u => ?_
            · refine hint_abs.mono'
                (((hψ_meas.mul (((measurable_pi_apply i).sub measurable_const).div_const _)).mul
                  (Finset.measurable_prod _ fun j _ =>
                    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))).abs).aestronglyMeasurable
                (Filter.Eventually.of_forall fun u => ?_)
              rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ),
                abs_of_nonneg (hψ_rng u).1,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (by positivity) (hψ_rng u).2)
                (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
            · rw [abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ),
                abs_of_nonneg (hψ_rng u).1,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (by positivity) (hψ_rng u).2)
                (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
    -- Compute `∫ u, (|u i - y i| / δ^2) * K y u du = δ⁻¹ * ∫ x, |x| ∂(gaussianReal 0 1) ≤ δ⁻¹`
    have hsplit_eq : ∫ u : Fin r → ℝ, (|u i - y i| / δ ^ 2) * K y u ∂volume =
        (δ ^ 2)⁻¹ * ∫ x : ℝ, |x - y i| * gaussianPDFReal (y i) v x ∂volume := by
      let g1d : Fin r → ℝ → ℝ := fun j x =>
        if j = i then |x - y j| * gaussianPDFReal (y j) v x
        else gaussianPDFReal (y j) v x
      have hfn : (fun u : Fin r → ℝ => (|u i - y i| / δ ^ 2) * K y u) =
          fun u => (δ ^ 2)⁻¹ * ∏ j : Fin r, g1d j (u j) := by
        ext u; simp only [K, g1d]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussianPDFReal (y j) v (u j)) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then |u j - y j| * gaussianPDFReal (y j) v (u j)
            else gaussianPDFReal (y j) v (u j)) (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∏ j ∈ Finset.univ.erase i,
            (if j = i then |u j - y j| * gaussianPDFReal (y j) v (u j)
              else gaussianPDFReal (y j) v (u j)) =
            ∏ j ∈ Finset.univ.erase i, gaussianPDFReal (y j) v (u j) :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hrest]; ring
      rw [hfn, integral_const_mul_vol, integral_fintype_prod_vol g1d]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ∫ x : ℝ, g1d j x ∂volume) (Finset.mem_univ i)]
      simp only [g1d, ↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i,
          ∫ x : ℝ, (if j = i then |x - y j| * gaussianPDFReal (y j) v x
            else gaussianPDFReal (y j) v x) ∂volume = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
        exact integral_gaussianPDFReal_eq_one (y j) hv_ne
      rw [hrest, mul_one]
    have h1d_abs : ∫ x : ℝ, |x - y i| * gaussianPDFReal (y i) v x ∂volume ≤ δ := by
      have hmeas : ∫ x : ℝ, |x - y i| * gaussianPDFReal (y i) v x ∂volume =
          ∫ x : ℝ, |x - y i| ∂(gaussianReal (y i) v) := by
        rw [gaussianReal_of_var_ne_zero (y i) hv_ne,
          integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF (y i) v)
            (ae_of_all _ fun _ => gaussianPDF_lt_top)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
          smul_eq_mul, mul_comm]
      rw [hmeas]
      -- `|x - y i| ≤ (|x - y i|^2 / (2 δ) + δ / 2)` (AM-GM!) and `E[(X - μ)^2] = δ^2`!
      have hint_sq : Integrable (fun x : ℝ => (x - y i) ^ 2) (gaussianReal (y i) v) := by
        have h2 := memLp_id_gaussianReal (μ := y i) (v := v) 2
        have hsub := h2.sub (memLp_const (y i))
        exact hsub.integrable_sq
      have hvar : ∫ x : ℝ, (x - y i) ^ 2 ∂(gaussianReal (y i) v) = δ ^ 2 := by
        have h := variance_id_gaussianReal (μ := y i) (v := v)
        rw [variance_eq_integral (by fun_prop)] at h
        simp only [id_eq, integral_id_gaussianReal] at h
        exact h
      have hint_lhs : Integrable (fun x : ℝ => |x - y i|) (gaussianReal (y i) v) :=
        ((memLp_id_gaussianReal (μ := y i) (v := v) 1).integrable le_rfl |>.sub
          (integrable_const (y i))).abs
      calc ∫ x : ℝ, |x - y i| ∂(gaussianReal (y i) v)
          ≤ ∫ x : ℝ, ((x - y i) ^ 2 / (2 * δ) + δ / 2) ∂(gaussianReal (y i) v) := by
            refine integral_mono hint_lhs ((hint_sq.div_const _).add (integrable_const _)) fun x => ?_
            have h0 : 0 ≤ (|x - y i| - δ) ^ 2 := sq_nonneg _
            have habs2 : |x - y i| ^ 2 = (x - y i) ^ 2 := sq_abs _
            have h2δ : 0 < 2 * δ := by positivity
            rw [show (x - y i) ^ 2 / (2 * δ) + δ / 2 = ((x - y i) ^ 2 + δ ^ 2) / (2 * δ) by
              field_simp [hδ.ne']]
            rw [le_div_iff₀ h2δ]
            nlinarith
        _ = (∫ x : ℝ, (x - y i) ^ 2 ∂(gaussianReal (y i) v)) / (2 * δ) + δ / 2 := by
            rw [integral_add (hint_sq.div_const _) (integrable_const _), integral_div, integral_const]
            simp
        _ = δ := by rw [hvar]; field_simp [hδ.ne']; ring
    calc |∫ u, ψ u * ((u i - y i) / δ ^ 2) * K y u ∂volume|
        ≤ ∫ u, (|u i - y i| / δ ^ 2) * K y u ∂volume := hle1
      _ = (δ ^ 2)⁻¹ * ∫ x, |x - y i| * gaussianPDFReal (y i) v x ∂volume := hsplit_eq
      _ ≤ (δ ^ 2)⁻¹ * δ := mul_le_mul_of_nonneg_left h1d_abs (by positivity)
      _ = δ⁻¹ := by field_simp [hδ.ne']
  exact ⟨hC1, hrng, hgrad_bd⟩

/-! ### Part 3: Polynomial integrability helpers & FTC + Lemma 4 for `F_ε` -/

/-- Any multivariate polynomial `p` on `Fin N → ℝ` is dominated by `C * (1 + ∑ a, z a ^ 2) ^ p.totalDegree`. -/
private theorem mvPoly_abs_le_const_mul_one_add_sq_pow {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin N → ℝ,
      |MvPolynomial.eval z p| ≤ C * (1 + ∑ a : Fin N, z a ^ 2) ^ p.totalDegree := by
  refine ⟨∑ s ∈ p.support, |p.coeff s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  conv_lhs => rw [p.as_sum, map_sum]
  calc |∑ s ∈ p.support, MvPolynomial.eval z (MvPolynomial.monomial s (p.coeff s))|
      ≤ ∑ s ∈ p.support, |MvPolynomial.eval z (MvPolynomial.monomial s (p.coeff s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ p.support, |p.coeff s| * (1 + ∑ a : Fin N, z a ^ 2) ^ p.totalDegree := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [MvPolynomial.eval_monomial, abs_mul, Finsupp.prod, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hbase : 1 ≤ 1 + ∑ a : Fin N, z a ^ 2 := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun a (_ : a ∈ Finset.univ) => sq_nonneg (z a)]
        have hfac : ∀ a ∈ s.support, |z a ^ s a| ≤ (1 + ∑ c : Fin N, z c ^ 2) ^ s a := by
          intro a _
          rw [abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ (s a)
          have hza : z a ^ 2 ≤ ∑ c : Fin N, z c ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          have : |z a| ≤ 1 + z a ^ 2 := by nlinarith [sq_nonneg (|z a| - 1), sq_abs (z a)]
          linarith
        calc ∏ a ∈ s.support, |z a ^ s a|
            ≤ ∏ a ∈ s.support, (1 + ∑ c : Fin N, z c ^ 2) ^ s a :=
              prod_le_prod_na s.support (fun _ _ => abs_nonneg _) hfac
          _ = (1 + ∑ c : Fin N, z c ^ 2) ^ (∑ a ∈ s.support, s a) := Finset.prod_pow_eq_pow_sum ..
          _ ≤ (1 + ∑ c : Fin N, z c ^ 2) ^ p.totalDegree :=
              pow_le_pow_right₀ hbase (MvPolynomial.le_totalDegree hs)
    _ = (∑ s ∈ p.support, |p.coeff s|) * (1 + ∑ a : Fin N, z a ^ 2) ^ p.totalDegree :=
        (Finset.sum_mul ..).symm

private theorem integrable_one_add_sq_pow_gaussVec (N j : ℕ) :
    Integrable (fun z : Fin N → ℝ => (1 + ∑ a : Fin N, z a ^ 2) ^ j) (gaussVec N) := by
  have hmeas : AEStronglyMeasurable (fun z : Fin N → ℝ => (1 + ∑ a : Fin N, z a ^ 2) ^ j) (gaussVec N) :=
    ((continuous_const.add (continuous_sum_na (M := ℝ) Finset.univ fun a _ => (continuous_apply a).pow 2)).pow j).aestronglyMeasurable
  have hsq_int : Integrable (fun z : Fin N → ℝ => (∑ a : Fin N, z a ^ 2) ^ j) (gaussVec N) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [integrable_const]
    · have hcoord : ∀ a : Fin N, Integrable (fun z : Fin N → ℝ => (z a) ^ (2 * j)) (gaussVec N) := by
        intro a
        have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * j : ℕ) : NNReal)).integrable_norm_rpow
          (by exact_mod_cast (by omega : 2 * j ≠ 0)) ENNReal.coe_ne_top
        have hm' : Integrable (fun x : ℝ => x ^ (2 * j)) (gaussianReal 0 1) := by
          refine hm.congr (Filter.Eventually.of_forall fun x => ?_)
          change ‖x‖ ^ ((((2 * j : ℕ) : NNReal) : ℝ≥0∞).toReal) = x ^ (2 * j)
          rw [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast,
            pow_mul, sq_abs, ← pow_mul]
        exact (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) a).integrable_comp_of_integrable hm'
      have hdom : Integrable (fun z : Fin N → ℝ =>
          ((N : ℝ) ^ (j - 1)) * ∑ a : Fin N, (z a) ^ (2 * j)) (gaussVec N) := by
        have hsum : Integrable (fun z : Fin N → ℝ => ∑ a : Fin N, (z a) ^ (2 * j)) (gaussVec N) := by
          clear hmeas
          induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => simp [integrable_zero]
          | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hcoord a).add ih
        exact hsum.const_mul _
      refine hdom.mono' ((continuous_sum_na _ fun a _ => (continuous_apply a).pow 2).pow j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) j)]
      have hr := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun a : Fin N => z a ^ 2)
        (by exact_mod_cast hjpos : (1 : ℝ) ≤ (j : ℝ))
      have hpow_l : (∑ a : Fin N, |z a ^ 2|) ^ (j : ℝ) = (∑ a : Fin N, z a ^ 2) ^ j := by
        rw [Real.rpow_natCast]; congr 1; exact Finset.sum_congr rfl fun a _ => abs_of_nonneg (sq_nonneg _)
      have hpow_r : ∑ a : Fin N, |z a ^ 2| ^ (j : ℝ) = ∑ a : Fin N, (z a) ^ (2 * j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul]
      have hsub : ((Finset.univ : Finset (Fin N)).card : ℝ) ^ ((j : ℝ) - 1) = (N : ℝ) ^ (j - 1) := by
        rw [Finset.card_univ, Fintype.card_fin, ← Nat.cast_one, ← Nat.cast_sub hjpos, Real.rpow_natCast]
      rw [hpow_l, hpow_r, hsub] at hr
      exact hr
  have hdom : Integrable (fun z : Fin N → ℝ => (2 : ℝ) ^ j * (1 + (∑ a : Fin N, z a ^ 2) ^ j)) (gaussVec N) :=
    ((integrable_const (1 : ℝ)).add hsq_int).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  have hS : 0 ≤ ∑ a : Fin N, z a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) j)]
  calc (1 + ∑ a : Fin N, z a ^ 2) ^ j
      ≤ (2 * max 1 (∑ a : Fin N, z a ^ 2)) ^ j := by
        refine pow_le_pow_left₀ (by linarith) ?_ j
        linarith [le_max_left 1 (∑ a : Fin N, z a ^ 2), le_max_right 1 (∑ a : Fin N, z a ^ 2)]
    _ = (2 : ℝ) ^ j * (max 1 (∑ a : Fin N, z a ^ 2)) ^ j := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ j * (1 + (∑ a : Fin N, z a ^ 2) ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total 1 (∑ a : Fin N, z a ^ 2) with h1 | h1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg hS j]

/-- For fixed `(ε, s)` and any `C^1` function `φ` with `|φ| ≤ 1` and bounded gradient `|∂_i φ| ≤ Bφ`,
`|E[φ(F_ε(Z + s))] - E[φ(F_ε(Z))]| ≤ (156 / (π c)) D M + 2 Pr(¬ G(Z, s))`. -/
theorem feps_smooth_diff_bound {d r' D : ℕ} {ε M Bφ : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hD : 1 ≤ D) (hrD : r' + 1 ≤ D) (hBφ : 0 ≤ Bφ)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hf1 : ∀ i, 1 ≤ (f i).totalDegree) (hsum : ∑ i, (f i).totalDegree ≤ D)
    {φ : (Fin (r' + 1) → ℝ) → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_bdd : ∀ v, |φ v| ≤ 1)
    (hφ_grad : ∀ v i, |fderiv ℝ φ v (Pi.single i 1)| ≤ Bφ)
    (s : Fin (d + (r' + 1)) → ℝ) :
    let N := d + (r' + 1)
    let D_U := D - (r' + 1)
    |∫ z : Fin N → ℝ, φ (fepsMap ε f (z + s)) ∂(gaussVec N) -
      ∫ z : Fin N → ℝ, φ (fepsMap ε f z) ∂(gaussVec N)| ≤
      (156 / (Real.pi * truncConst)) * (D : ℝ) * M +
        2 * (gaussVec N).real {z | ¬ eventG ε f D_U M z s} := by
  intro N D_U
  -- Uniform polynomial bound on `|gradHt ε f φ s t z a|` for `t ∈ [0, 1]`
  have hgrad_dom : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∀ (z : Fin N → ℝ) (a : Fin N),
        |gradHt ε f φ s t z a| ≤ C * (1 + ∑ c : Fin N, z c ^ 2) ^ K := by
    have hpoly : ∀ (i : Fin (r' + 1)) (a : Fin N), ∃ C : ℝ, 0 ≤ C ∧
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ z : Fin N → ℝ,
          |gradFepsEval ε f (z + t • s) i a| ≤ C * (1 + ∑ c : Fin N, z c ^ 2) ^ D := by
      intro i a
      obtain ⟨C₀, hC₀, hbd⟩ := mvPoly_abs_le_const_mul_one_add_sq_pow (gradFeps ε f i a)
      have hdeg_le : (gradFeps ε f i a).totalDegree ≤ D := by
        have h1 : (gradFeps ε f i a).totalDegree ≤ (feps ε f i).totalDegree - 1 := by
          have h := totalDegree_iterPd_le (feps ε f i) 1 (fun _ => a)
          simpa [iterPd, gradFeps] using h
        have h2 : (feps ε f i).totalDegree ≤ (f i).totalDegree := by
          unfold feps
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact MvPolynomial.totalDegree_rename_le _ _
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
            exact hf1 i
        have h3 : (f i).totalDegree ≤ D :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
        omega
      let S2 := ∑ c : Fin N, s c ^ 2
      refine ⟨C₀ * (2 + 2 * S2) ^ D, by positivity, fun t ht0 ht1 z => ?_⟩
      have hzt : 1 + ∑ c : Fin N, (z + t • s) c ^ 2 ≤ (2 + 2 * S2) * (1 + ∑ c : Fin N, z c ^ 2) := by
        have h1 : ∀ c : Fin N, (z c + t * s c) ^ 2 ≤ 2 * z c ^ 2 + 2 * s c ^ 2 := by
          intro c
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (z c - t * s c), sq_nonneg (s c)]
        have hsum_zt : ∑ c : Fin N, (z + t • s) c ^ 2 ≤ 2 * (∑ c : Fin N, z c ^ 2) + 2 * S2 := by
          calc ∑ c : Fin N, (z c + t * s c) ^ 2
              ≤ ∑ c : Fin N, (2 * z c ^ 2 + 2 * s c ^ 2) := Finset.sum_le_sum fun c _ => h1 c
            _ = 2 * (∑ c : Fin N, z c ^ 2) + 2 * S2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hZ_nn : 0 ≤ ∑ c : Fin N, z c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hge1 : 1 ≤ 1 + ∑ c : Fin N, (z + t • s) c ^ 2 := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun c (_ : c ∈ Finset.univ) => sq_nonneg ((z + t • s) c)]
      calc |gradFepsEval ε f (z + t • s) i a|
          ≤ C₀ * (1 + ∑ c : Fin N, (z + t • s) c ^ 2) ^ (gradFeps ε f i a).totalDegree := hbd (z + t • s)
        _ ≤ C₀ * (1 + ∑ c : Fin N, (z + t • s) c ^ 2) ^ D :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 hdeg_le) hC₀
        _ ≤ C₀ * ((2 + 2 * S2) * (1 + ∑ c : Fin N, z c ^ 2)) ^ D :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hzt D) hC₀
        _ = C₀ * (2 + 2 * S2) ^ D * (1 + ∑ c : Fin N, z c ^ 2) ^ D := by rw [mul_pow]; ring
    choose Cia hCia_nn hCia_bd using hpoly
    refine ⟨Bφ * ∑ i : Fin (r' + 1), ∑ a : Fin N, Cia i a, D,
      mul_nonneg hBφ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hCia_nn i a),
      fun t ht0 ht1 z a => ?_⟩
    unfold gradHt
    calc |∑ i : Fin (r' + 1), fderiv ℝ φ (fepsMap ε f (z + t • s)) (Pi.single i 1) *
            gradFepsEval ε f (z + t • s) i a|
        ≤ ∑ i : Fin (r' + 1), |fderiv ℝ φ (fepsMap ε f (z + t • s)) (Pi.single i 1) *
            gradFepsEval ε f (z + t • s) i a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (r' + 1), Bφ * (Cia i a * (1 + ∑ c : Fin N, z c ^ 2) ^ D) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hφ_grad _ i) (hCia_bd i a t ht0 ht1 z) (abs_nonneg _) hBφ
      _ ≤ ∑ i : Fin (r' + 1), Bφ * ((∑ a' : Fin N, Cia i a') * (1 + ∑ c : Fin N, z c ^ 2) ^ D) := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun a' _ => hCia_nn i a') (Finset.mem_univ a)) (by positivity)) hBφ
      _ = Bφ * (∑ i : Fin (r' + 1), ∑ a' : Fin N, Cia i a') * (1 + ∑ c : Fin N, z c ^ 2) ^ D := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  obtain ⟨Cg, Kg, hCg_nn, hCg_bd⟩ := hgrad_dom
  -- Measurability of `eventG` in `z`
  have hG_meas : MeasurableSet {z : Fin N → ℝ | eventG ε f D_U M z s} := by
    have hU_cont : ∀ I, Continuous (fun z : Fin N → ℝ => UwedgeEval ε f z I) :=
      fun I => MvPolynomial.continuous_eval (Uwedge ε f I)
    have hden_cont : Continuous (fun z : Fin N → ℝ => bladeNormSq (UwedgeEval ε f z)) := by
      unfold bladeNormSq; exact continuous_sum_na _ fun I _ => (hU_cont I).pow 2
    have h1_cont : Continuous (fun z : Fin N → ℝ => ∑ a : Fin N, (projV ε f z s a) ^ 2) := by
      have heq : (fun z : Fin N → ℝ => ∑ a : Fin N, (projV ε f z s a) ^ 2) =
          fun z => bladeNormSq (interiorMult s (UwedgeEval ε f z)) / bladeNormSq (UwedgeEval ε f z) := by
        ext z; exact projV_normSq_eq_interiorMult hε f z s
      rw [heq]
      refine Continuous.div ?_ hden_cont (fun z => (bladeNormSq_UwedgeEval_pos hε f z).ne')
      exact continuous_sum_na Finset.univ fun J _ =>
        (continuous_sum_na Finset.univ fun I _ => (hU_cont I).mul continuous_const).pow 2
    have hQ_cont : ∀ a, Continuous (fun z : Fin N → ℝ => Qproj ε f z s a) := by
      intro a; unfold Qproj projV bladeInner
      refine continuous_const.sub (Continuous.div ?_ hden_cont (fun z => (bladeNormSq_UwedgeEval_pos hε f z).ne'))
      exact continuous_sum_na _ fun J _ =>
        (continuous_sum_na _ fun I _ => (hU_cont I).mul continuous_const).mul
          (continuous_sum_na _ fun I _ => (hU_cont I).mul continuous_const)
    have hUterm_cont : ∀ j I, Continuous (fun z : Fin N → ℝ => Uterm ε f j z s I) := by
      intro j I; unfold Uterm
      exact continuous_const.mul (continuous_sum_na _ fun a _ =>
        continuous_const.mul (MvPolynomial.continuous_eval _))
    have h2_cont : Continuous (fun z : Fin N → ℝ =>
        ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z s) +
          M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f z s) (Uterm ε f j z s)))) := by
      refine continuous_sum_na _ fun j _ => continuous_const.mul (Continuous.add ?_ ?_)
      · exact continuous_sum_na Finset.univ fun I _ => (hUterm_cont j I).pow 2
      · refine continuous_const.mul ?_
        refine continuous_sum_na Finset.univ fun J _ => (continuous_sum_na Finset.univ fun I _ =>
          (hUterm_cont j I).mul (continuous_sum_na Finset.univ fun k _ => by
            split_ifs
            · exact continuous_const.mul (hQ_cont _)
            · exact continuous_const)).pow 2
    have hG1_m : MeasurableSet {z : Fin N → ℝ | eventG1 ε f M z s} :=
      (isClosed_le h1_cont continuous_const).measurableSet
    have hG2_m : MeasurableSet {z : Fin N → ℝ | eventG2 ε f D_U M z s} :=
      (isClosed_le h2_cont (hden_cont.div_const 4)).measurableSet
    exact hG1_m.inter hG2_m
  -- Continuity of `gradHt` in `(t, z)`
  have hgradHt_cont : ∀ a : Fin N,
      Continuous (fun p : ℝ × (Fin N → ℝ) => gradHt ε f φ s p.1 p.2 a) := by
    intro a; unfold gradHt
    refine continuous_sum_na _ fun i _ => Continuous.mul ?_ ?_
    · have hfderiv_c : Continuous (fun v : Fin (r' + 1) → ℝ => fderiv ℝ φ v (Pi.single i 1)) :=
        (hφ_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have harg_c : Continuous (fun p : ℝ × (Fin N → ℝ) => p.2 + p.1 • s) :=
        continuous_snd.add (continuous_fst.smul continuous_const)
      exact hfderiv_c.comp (continuous_pi fun j => (MvPolynomial.continuous_eval (feps ε f j)).comp harg_c)
    · have harg_c : Continuous (fun p : ℝ × (Fin N → ℝ) => p.2 + p.1 • s) :=
        continuous_snd.add (continuous_fst.smul continuous_const)
      exact (MvPolynomial.continuous_eval (gradFeps ε f i a)).comp harg_c
  -- Continuity of `fepsMap`
  have hfeps_cont : Continuous (fepsMap ε f) :=
    continuous_pi fun i => MvPolynomial.continuous_eval (feps ε f i)
  -- Split `E[h_1 - h_0] = E[1_G (h_1 - h_0)] + E[1_{G^c} (h_1 - h_0)]`
  have hint_h1 : Integrable (fun z : Fin N → ℝ => φ (fepsMap ε f (z + s))) (gaussVec N) :=
    Integrable.of_bound
      ((hφ_diff.continuous.comp (hfeps_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφ_bdd _)
  have hint_h0 : Integrable (fun z : Fin N → ℝ => φ (fepsMap ε f z)) (gaussVec N) :=
    Integrable.of_bound
      ((hφ_diff.continuous.comp hfeps_cont).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφ_bdd _)
  have hsplit_G : (∫ z, φ (fepsMap ε f (z + s)) ∂(gaussVec N)) -
      (∫ z, φ (fepsMap ε f z) ∂(gaussVec N)) =
      (∫ z, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
        (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N)) +
      (∫ z, (if ¬ eventG ε f D_U M z s then (1 : ℝ) else 0) *
        (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N)) := by
    rw [← integral_sub hint_h1 hint_h0]
    have hi1 : Integrable (fun z : Fin N → ℝ =>
        (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z))) (gaussVec N) :=
      Integrable.of_bound
        ((Measurable.ite hG_meas measurable_const measurable_const).mul
          ((hφ_diff.continuous.comp (hfeps_cont.comp (continuous_id.add continuous_const))).measurable.sub
            (hφ_diff.continuous.comp hfeps_cont).measurable)).aestronglyMeasurable
        2 (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |if eventG ε f D_U M z s then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
          have h2 : |φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hφ_bdd (fepsMap ε f (z + s)), hφ_bdd (fepsMap ε f z)])
          nlinarith [abs_nonneg (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z))])
    have hi2 : Integrable (fun z : Fin N → ℝ =>
        (if ¬ eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z))) (gaussVec N) :=
      Integrable.of_bound
        ((Measurable.ite hG_meas.compl measurable_const measurable_const).mul
          ((hφ_diff.continuous.comp (hfeps_cont.comp (continuous_id.add continuous_const))).measurable.sub
            (hφ_diff.continuous.comp hfeps_cont).measurable)).aestronglyMeasurable
        2 (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |if ¬ eventG ε f D_U M z s then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
          have h2 : |φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hφ_bdd (fepsMap ε f (z + s)), hφ_bdd (fepsMap ε f z)])
          nlinarith [abs_nonneg (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z))])
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hG : eventG ε f D_U M z s <;> simp [hG]
  -- Bound the `G^c` term by `2 * Pr(G^c)`
  have hGc_bd : |∫ z : Fin N → ℝ, (if ¬ eventG ε f D_U M z s then (1 : ℝ) else 0) *
      (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N)| ≤
      2 * (gaussVec N).real {z | ¬ eventG ε f D_U M z s} := by
    have hdom_int : Integrable (fun z : Fin N → ℝ =>
        ({z | ¬ eventG ε f D_U M z s}).indicator (fun _ => (2 : ℝ)) z) (gaussVec N) :=
      (integrable_const (2 : ℝ)).indicator hG_meas.compl
    calc |∫ z, (if ¬ eventG ε f D_U M z s then (1 : ℝ) else 0) *
            (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N)|
        ≤ ∫ z, |(if ¬ eventG ε f D_U M z s then (1 : ℝ) else 0) *
            (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z))| ∂(gaussVec N) := abs_integral_le_integral_abs
      _ ≤ ∫ z, ({z | ¬ eventG ε f D_U M z s}).indicator (fun _ => (2 : ℝ)) z ∂(gaussVec N) := by
          refine integral_mono ?_ hdom_int fun z => ?_
          · refine hdom_int.mono' (((Measurable.ite hG_meas.compl measurable_const measurable_const).mul
              ((hφ_diff.continuous.comp (hfeps_cont.comp (continuous_id.add continuous_const))).measurable.sub
                (hφ_diff.continuous.comp hfeps_cont).measurable)).abs).aestronglyMeasurable
              (Filter.Eventually.of_forall fun z => ?_)
            rw [Real.norm_eq_abs, abs_abs]
            by_cases hG : ¬ eventG ε f D_U M z s
            · rw [if_pos hG, one_mul, Set.indicator_of_mem hG]
              exact (abs_sub _ _).trans (by linarith [hφ_bdd (fepsMap ε f (z + s)), hφ_bdd (fepsMap ε f z)])
            · rw [if_neg hG, zero_mul, abs_zero, Set.indicator_of_notMem hG]
          · by_cases hG : ¬ eventG ε f D_U M z s
            · rw [if_pos hG, one_mul, Set.indicator_of_mem hG]
              exact (abs_sub _ _).trans (by linarith [hφ_bdd (fepsMap ε f (z + s)), hφ_bdd (fepsMap ε f z)])
            · rw [if_neg hG, zero_mul, abs_zero, Set.indicator_of_notMem hG]
      _ = 2 * (gaussVec N).real {z | ¬ eventG ε f D_U M z s} := by
          have hGc_meas : MeasurableSet {z : Fin N → ℝ | ¬ eventG ε f D_U M z s} := hG_meas.compl
          rw [integral_indicator hGc_meas, setIntegral_const, smul_eq_mul, mul_comm]
  -- Bound the `G` term by `(156 / (π c)) D M` via FTC + Fubini + Lemma 4(2)
  have hG_bd : |∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
      (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N)| ≤
      (156 / (Real.pi * truncConst)) * (D : ℝ) * M := by
    let νI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hνI_fin : IsFiniteMeasure νI := ⟨by simp [νI, Real.volume_Ioc]⟩
    -- FTC for each `z`
    have hftc : ∀ z : Fin N → ℝ,
        φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z) =
        ∫ t in (0 : ℝ)..1, ∑ a : Fin N, gradHt ε f φ s t z a * s a := by
      intro z
      have h1 : fepsMap ε f (z + (1 : ℝ) • s) = fepsMap ε f (z + s) := by simp
      have h0 : fepsMap ε f (z + (0 : ℝ) • s) = fepsMap ε f z := by simp
      rw [← h1, ← h0]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => φ (fepsMap ε f (z + t • s)))
        (fun t _ => hasDerivAt_ht ε f (hφ_diff.differentiable one_ne_zero) s z t) ?_).symm
      exact (continuous_sum_na _ fun a _ =>
        ((hgradHt_cont a).comp (continuous_id.prodMk continuous_const)).mul continuous_const).intervalIntegrable 0 1
    -- Joint integrability of `(t, z) ↦ 1_G(z) * ∑ a, gradHt ε f φ s t z a * s a` on `νI.prod (gaussVec N)`
    have hprod_int : Integrable (fun p : ℝ × (Fin N → ℝ) =>
        (if eventG ε f D_U M p.2 s then (1 : ℝ) else 0) *
          (∑ a : Fin N, gradHt ε f φ s p.1 p.2 a * s a)) (νI.prod (gaussVec N)) := by
      have hmeas : Measurable (fun p : ℝ × (Fin N → ℝ) =>
          (if eventG ε f D_U M p.2 s then (1 : ℝ) else 0) *
            (∑ a : Fin N, gradHt ε f φ s p.1 p.2 a * s a)) :=
        (Measurable.ite (measurable_snd hG_meas) measurable_const measurable_const).mul
          (Finset.measurable_sum Finset.univ fun a _ => (hgradHt_cont a).measurable.mul measurable_const)
      let Ctot := Cg * ∑ a : Fin N, |s a|
      have hdom : Integrable (fun p : ℝ × (Fin N → ℝ) =>
          (1 : ℝ) * (Ctot * (1 + ∑ c : Fin N, p.2 c ^ 2) ^ Kg)) (νI.prod (gaussVec N)) :=
        (integrable_const (1 : ℝ) (μ := νI)).mul_prod ((integrable_one_add_sq_pow_gaussVec N Kg).const_mul Ctot)
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      have hae : ∀ᵐ p ∂(νI.prod (gaussVec N)), p.1 ∈ Set.Ioc (0 : ℝ) 1 := by
        have h1 : ∀ᵐ t ∂νI, t ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
        exact Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [hae] with ⟨t, z⟩ ht
      rw [Real.norm_eq_abs, abs_mul, one_mul]
      have h1 : |if eventG ε f D_U M z s then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |∑ a : Fin N, gradHt ε f φ s t z a * s a| ≤
          Ctot * (1 + ∑ c : Fin N, z c ^ 2) ^ Kg := by
        calc |∑ a : Fin N, gradHt ε f φ s t z a * s a|
            ≤ ∑ a : Fin N, |gradHt ε f φ s t z a * s a| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin N, (Cg * (1 + ∑ c : Fin N, z c ^ 2) ^ Kg) * |s a| := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hCg_bd t ht.1.le ht.2 z a) (abs_nonneg _)
          _ = Ctot * (1 + ∑ c : Fin N, z c ^ 2) ^ Kg := by
              rw [← Finset.mul_sum]; simp only [Ctot]; ring
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    -- Fubini: `∫ z, 1_G(z) (h_1(z) - h_0(z)) = ∫ t in 0..1, ∫ z, 1_G(z) ∂_t h_t(z)`
    have hfub : ∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N) =
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
            (∑ a : Fin N, gradHt ε f φ s t z a * s a) ∂(gaussVec N)) := by
      have hlhs : ∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
            (φ (fepsMap ε f (z + s)) - φ (fepsMap ε f z)) ∂(gaussVec N) =
          ∫ z : Fin N → ℝ, (∫ t : ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
            (∑ a : Fin N, gradHt ε f φ s t z a * s a) ∂νI) ∂(gaussVec N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [hftc z, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      rw [hlhs, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    rw [hfub]
    -- For each `t ∈ (0, 1]`, apply `lemma4_circular_variation_bound`
    have hpt_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (∑ a : Fin N, gradHt ε f φ s t z a * s a) ∂(gaussVec N)| ≤
        (156 / (Real.pi * truncConst)) * (D : ℝ) * M := by
      intro t ht
      -- Prove `hInt_joint` for `lemma4_circular_variation_bound`
      have hInt_joint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
          (∑ a, gradHt ε f φ s t p.1 a * p.2 a) *
          (if eventG ε f D_U M p.1 s then 1 else 0) *
          (∑ a, p.2 a * projV ε f (p.1 + t • s) s a) *
          (if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
              Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then 1 else 0))
          ((gaussVec N).prod (gaussVec N)) := by
        have hproj_cont : ∀ a, Continuous (fun z : Fin N → ℝ => projV ε f (z + t • s) s a) := by
          intro a
          have hU_c : ∀ I, Continuous (fun z : Fin N → ℝ => UwedgeEval ε f (z + t • s) I) :=
            fun I => (MvPolynomial.continuous_eval (Uwedge ε f I)).comp (continuous_id.add continuous_const)
          have hden_c : Continuous (fun z : Fin N → ℝ => bladeNormSq (UwedgeEval ε f (z + t • s))) := by
            unfold bladeNormSq; exact continuous_sum_na _ fun I _ => (hU_c I).pow 2
          unfold projV bladeInner
          refine Continuous.div ?_ hden_c (fun z => (bladeNormSq_UwedgeEval_pos hε f (z + t • s)).ne')
          exact continuous_sum_na _ fun J _ =>
            (continuous_sum_na _ fun I _ => (hU_c I).mul continuous_const).mul
              (continuous_sum_na _ fun I _ => (hU_c I).mul continuous_const)
        have hdot_cont : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
            ∑ a : Fin N, p.2 a * projV ε f (p.1 + t • s) s a) :=
          continuous_sum_na _ fun a _ =>
            ((continuous_apply a).comp continuous_snd).mul ((hproj_cont a).comp continuous_fst)
        have hnorm_cont : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
            Real.sqrt (∑ a : Fin N, (projV ε f (p.1 + t • s) s a) ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_sum_na _ fun a _ =>
            ((hproj_cont a).comp continuous_fst).pow 2)
        have hmeas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
            (∑ a, gradHt ε f φ s t p.1 a * p.2 a) *
            (if eventG ε f D_U M p.1 s then 1 else 0) *
            (∑ a, p.2 a * projV ε f (p.1 + t • s) s a) *
            (if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
                Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then 1 else 0)) := by
          have hm1 : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
              ∑ a, gradHt ε f φ s t p.1 a * p.2 a) :=
            Finset.measurable_sum _ fun a _ =>
              ((hgradHt_cont a).comp (continuous_const.prodMk continuous_fst)).measurable.mul
                ((measurable_pi_apply a).comp measurable_snd)
          have hm2 : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
              if eventG ε f D_U M p.1 s then (1 : ℝ) else 0) :=
            Measurable.ite (measurable_fst hG_meas) measurable_const measurable_const
          have hm3 : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
              if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
                Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then (1 : ℝ) else 0) :=
            Measurable.ite (isClosed_le hdot_cont.abs hnorm_cont).measurableSet
              measurable_const measurable_const
          exact ((hm1.mul hm2).mul hdot_cont.measurable).mul hm3
        -- Dominate by `(2 M * Cg * (1 + ‖z‖²)^Kg) * (∑ |y_a|)`!
        have hy_int : Integrable (fun y : Fin N → ℝ => ∑ a : Fin N, |y a|) (gaussVec N) := by
          have h1 : ∀ a : Fin N, Integrable (fun y : Fin N → ℝ => |y a|) (gaussVec N) := fun a =>
            ((measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) a).integrable_comp_of_integrable
              ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)).abs
          induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => simp [integrable_zero]
          | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (h1 a).add ih
        have hdom : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
            (2 * M * Cg * (1 + ∑ c : Fin N, p.1 c ^ 2) ^ Kg) * (∑ a : Fin N, |p.2 a|))
            ((gaussVec N).prod (gaussVec N)) :=
          ((integrable_one_add_sq_pow_gaussVec N Kg).const_mul (2 * M * Cg)).mul_prod hy_int
        refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨z, y⟩ => ?_)
        rw [Real.norm_eq_abs]
        by_cases hG : eventG ε f D_U M z s
        · by_cases hcut : |∑ a, y a * projV ε f (z + t • s) s a| ≤
              Real.sqrt (∑ a, (projV ε f (z + t • s) s a) ^ 2)
          · simp only [hG, hcut, ↓reduceIte, mul_one]
            rw [abs_mul]
            have hPt : Real.sqrt (∑ a, (projV ε f (z + t • s) s a) ^ 2) ≤ 2 * M := by
              have hdegU : ∀ I, (Uwedge ε f I).totalDegree ≤ D_U := fun I =>
                totalDegree_Uwedge_le ε f hf1 hsum I
              have hsq := (lemma3_part2_path_control hε hM f hdegU hG ht.1.le ht.2).2
              exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
            have hdot_le : |∑ a, gradHt ε f φ s t z a * y a| ≤
                (Cg * (1 + ∑ c : Fin N, z c ^ 2) ^ Kg) * ∑ a : Fin N, |y a| := by
              calc |∑ a, gradHt ε f φ s t z a * y a|
                  ≤ ∑ a, |gradHt ε f φ s t z a * y a| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ a, (Cg * (1 + ∑ c : Fin N, z c ^ 2) ^ Kg) * |y a| := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (hCg_bd t ht.1.le ht.2 z a) (abs_nonneg _)
                _ = _ := (Finset.mul_sum ..).symm
            calc |∑ a, gradHt ε f φ s t z a * y a| * |∑ a, y a * projV ε f (z + t • s) s a|
                ≤ ((Cg * (1 + ∑ c : Fin N, z c ^ 2) ^ Kg) * ∑ a : Fin N, |y a|) * (2 * M) :=
                  mul_le_mul hdot_le (hcut.trans hPt) (abs_nonneg _)
                    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
              _ = _ := by ring
          · simp only [hcut, ↓reduceIte, mul_zero, abs_zero]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        · simp only [hG, ↓reduceIte, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact (lemma4_circular_variation_bound hε hM hD hrD f hf1 hsum hφ_diff hφ_bdd hφ_grad s
        ht.1.le ht.2 hInt_joint).1
    calc |∫ t in Set.Ioc (0 : ℝ) 1,
            (∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
              (∑ a : Fin N, gradHt ε f φ s t z a * s a) ∂(gaussVec N))|
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
            |∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
              (∑ a : Fin N, gradHt ε f φ s t z a * s a) ∂(gaussVec N)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, ((156 / (Real.pi * truncConst)) * (D : ℝ) * M) := by
          refine setIntegral_mono_on (hprod_int.integral_prod_left.norm.congr
            (Filter.Eventually.of_forall fun t => by simp [Real.norm_eq_abs]))
            (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt_t
      _ = (156 / (Real.pi * truncConst)) * (D : ℝ) * M := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  rw [hsplit_G]
  exact (abs_add_le _ _).trans (add_le_add hG_bd hGc_bd)

/-! ### Part 4: Step 1 of Theorem 2 — Non-Adaptive Polynomial Batch TV Bound (Eq. (19)) -/

/-- Auxiliary: lift a linear contraction `Π₀ : ℝ^{n × p} → ℝ^d` to `Π̃ : ℝ^{n × p} → ℝ^{d + r}`
by padding with `0` on the last `r` coordinates. -/
private def padContraction {n p d r : ℕ}
    (P0 : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin (d + r) → ℝ) where
  toFun x a := if h : a.val < d then P0 x ⟨a.val, h⟩ else 0
  map_add' x y := by
    ext a; simp only [Pi.add_apply]; split_ifs with h
    · exact congr_fun (P0.map_add x y) ⟨a.val, h⟩
    · simp
  map_smul' c x := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs with h
    · exact congr_fun (P0.map_smul c x) ⟨a.val, h⟩
    · simp

private theorem padContraction_isLinearContraction {n p d r : ℕ}
    {P0 : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hP0 : IsLinearContraction P0) :
    IsLinearContraction (padContraction (r := r) P0) := by
  intro x
  have hsum : ∑ a : Fin (d + r), (padContraction (r := r) P0 x a) ^ 2 =
      ∑ a : Fin d, (P0 x a) ^ 2 := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin d, (padContraction (r := r) P0 x (Fin.castAdd r i)) ^ 2 =
        ∑ i : Fin d, (P0 x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [padContraction, i.isLt]
    have h2 : ∑ j : Fin r, (padContraction (r := r) P0 x (Fin.natAdd d j)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [padContraction]
    rw [h1, h2, add_zero]
  rw [hsum]
  exact hP0 x

/-- Split `gaussVec (d + r)` into `(gaussVec d).prod (gaussVec r)`. -/
private theorem measurePreserving_append_gaussVec (d r : ℕ) :
    MeasurePreserving (fun p : (Fin d → ℝ) × (Fin r → ℝ) => Fin.append p.1 p.2)
      ((gaussVec d).prod (gaussVec r)) (gaussVec (d + r)) := by
  let e : (Fin d → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (d + r) → ℝ) :=
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin r => ℝ)).symm).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv)
  have hmp : MeasurePreserving e ((gaussVec d).prod (gaussVec r)) (gaussVec (d + r)) := by
    have h1 := measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin r => gaussianReal 0 1)
    have h2 := measurePreserving_piCongrLeft (fun _ : Fin (d + r) => gaussianReal 0 1) finSumFinEquiv
    exact h2.comp h1.symm
  convert hmp using 1
  ext ⟨z, w⟩ a
  rcases Fin.addCases (m := d) (n := r) (motive := fun a =>
      Fin.append z w a = e (z, w) a)
      (fun i => by
        rw [Fin.append_left]
        dsimp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.sumPiEquivProdPi]
        simp [Equiv.piCongrLeft_apply, Equiv.sumPiEquivProdPi_symm_apply])
      (fun j => by
        rw [Fin.append_right]
        dsimp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.sumPiEquivProdPi]
        simp [Equiv.piCongrLeft_apply, Equiv.sumPiEquivProdPi_symm_apply]) a with h
  exact h

set_option maxHeartbeats 1200000 in
/-- **Step 1 of Theorem 2 (Non-adaptive polynomial batch, nonconstant coordinates, Eq. (19)):**
For any linear contraction `P0 : ℝ^{n × p} → ℝ^d` and `r = r' + 1` nonconstant polynomials
`f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ` with `∑ deg(f_i) ≤ D ≤ n`,
`TV(L(F(Z_0), g, v), L(F(Z_0 + P0 S), g, v)) ≤ C_poly * D * M`. -/
theorem theorem2_step1_nonconstant {n p k d r' D : ℕ} {lam : ℝ}
    (hk : 1 ≤ k) (hkp : k ^ 2 < p) (hlam : 0 < lam)
    (hrD : r' + 1 ≤ D) (hDn : D ≤ n)
    (hlam_M : lam / (p : ℝ) ≤ (paramM n p k lam) ^ 3)
    (P0 : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hP0 : IsLinearContraction P0)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hf1 : ∀ i, 1 ≤ (f i).totalDegree) (hsum : ∑ i, (f i).totalDegree ≤ D) :
    let hkp' : k ≤ p := le_trans (Nat.le_self_pow (by norm_num) k) hkp.le
    let μ0 := ((gaussVec d).prod (shiftLaw n p k hkp')).map
      (fun q => (fun i => MvPolynomial.eval q.1 (f i), q.2))
    let μ1 := ((gaussVec d).prod (shiftLaw n p k hkp')).map
      (fun q => (fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i), q.2))
    tvDist μ0 μ1 ≤ C_poly * (D : ℝ) * paramM n p k lam := by
  intro hkp' μ0 μ1
  let r := r' + 1
  let N := d + r
  let D_U := D - r
  let M := paramM n p k lam
  have hD1 : 1 ≤ D := le_trans (Nat.succ_pos r') hrD
  have hn1 : 1 ≤ n := le_trans hD1 hDn
  have hM : 0 < M := paramM_pos hn1 hk hkp hlam
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans_le hD1)
  have hP0_meas : Measurable P0 := (LinearMap.continuous_of_finiteDimensional P0).measurable
  have hshift_meas : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k => shiftMat lam gv.1 gv.2) := by
    refine measurable_pi_iff.mpr fun ia => ?_
    unfold shiftMat
    exact (measurable_const.mul ((measurable_pi_apply ia.1).comp measurable_fst)).mul
      ((measurable_of_countable (f := fun v : SpikeIndex p k => (spikeVector v : Fin p → ℝ) ia.2)).comp measurable_snd)
  have hf_meas : Measurable (fun z : Fin d → ℝ => fun i : Fin r => MvPolynomial.eval z (f i)) :=
    measurable_pi_iff.mpr fun i => (MvPolynomial.continuous_eval (f i)).measurable
  have hmap0_meas : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
      (fun i => MvPolynomial.eval q.1 (f i), q.2)) :=
    (hf_meas.comp measurable_fst).prodMk measurable_snd
  have hmap1_meas : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
      (fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i), q.2)) :=
    (hf_meas.comp (measurable_fst.add (hP0_meas.comp (hshift_meas.comp measurable_snd)))).prodMk
      measurable_snd
  haveI : IsProbabilityMeasure μ0 := isProb_map hmap0_meas
  haveI : IsProbabilityMeasure μ1 := isProb_map hmap1_meas
  -- Use `tvDist_le_of_continuous_sections` on `(Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)`
  refine tvDist_le_of_continuous_sections (by have := C_poly_pos; positivity) fun Ψ hΨ_cont hΨ_rng => ?_
  have hΨ_meas : Measurable Ψ := by
    have hsum_eq : Ψ = fun q => ∑ v : SpikeIndex p k, if q.2.2 = v then Ψ (q.1, (q.2.1, v)) else 0 := by
      ext q; simp
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun v _ => Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_snd.comp measurable_snd) (measurableSet_singleton v)
    · exact (hΨ_cont v).measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hΨ_sec_meas : ∀ gv : (Fin n → ℝ) × SpikeIndex p k, Measurable (fun y : Fin r → ℝ => Ψ (y, gv)) :=
    fun gv => hΨ_meas.comp (measurable_id.prodMk measurable_const)
  have hΨ_sec_cont : ∀ gv : (Fin n → ℝ) × SpikeIndex p k, Continuous (fun y : Fin r → ℝ => Ψ (y, gv)) :=
    fun gv => (hΨ_cont gv.2).comp (continuous_id.prodMk continuous_const)
  -- Step A: For every `ε > 0`, `|E[mollify ε (Ψ · gv) (F_ε(Z̃ + S̃))] - E[mollify ε (Ψ · gv) (F_ε(Z̃))]| ≤ C_poly D M`
  let Ptilde := padContraction (r := r) P0
  have hPtilde : IsLinearContraction Ptilde := padContraction_isLinearContraction hP0
  have hPtilde_meas : Measurable Ptilde := (LinearMap.continuous_of_finiteDimensional Ptilde).measurable
  have hfeps_meas : ∀ ε : ℝ, Measurable (fepsMap ε f) := fun ε =>
    measurable_pi_iff.mpr fun i => (MvPolynomial.continuous_eval (feps ε f i)).measurable
  have hmoll_meas : ∀ ε : ℝ, Measurable (fun p : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
      mollify ε (fun y => Ψ (y, p.2)) p.1) := by
    intro ε
    have hm : Measurable (fun t : ((Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) =>
        Ψ (t.1.1 + ε • t.2, t.1.2)) :=
      hΨ_meas.comp (((measurable_fst.comp measurable_fst).add (measurable_snd.const_smul ε)).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hfeps_append : ∀ (ε : ℝ) (z : Fin d → ℝ) (w : Fin r → ℝ),
      fepsMap ε f (Fin.append z w) = (fun i => MvPolynomial.eval z (f i)) + ε • w := by
    intro ε z w; ext i
    simp only [fepsMap, feps, map_add, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.append_right]
    congr 1
    exact congr_arg (fun v => MvPolynomial.eval v (f i)) (funext fun j => Fin.append_left z w j)
  have hfeps_append_shift : ∀ (ε : ℝ) (z : Fin d → ℝ) (w : Fin r → ℝ) (x : Fin n × Fin p → ℝ),
      fepsMap ε f (Fin.append z w + Ptilde x) =
        (fun i => MvPolynomial.eval (z + P0 x) (f i)) + ε • w := by
    intro ε z w x
    have hadd : Fin.append z w + Ptilde x = Fin.append (z + P0 x) w := by
      ext a
      rcases Fin.addCases (m := d) (n := r) (motive := fun a =>
          (Fin.append z w + Ptilde x) a = Fin.append (z + P0 x) w a)
        (fun i => by simp [Fin.append_left, Ptilde, padContraction, i.isLt])
        (fun j => by simp [Fin.append_right, Ptilde, padContraction]) a with h
      exact h
    rw [hadd, hfeps_append]
  have hε_bound : ∀ (ε : ℝ), 0 < ε →
      |∫ q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k),
          (∫ w : Fin r → ℝ,
            mollify ε (fun y => Ψ (y, q.2)) ((fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i)) + ε • w)
            ∂(gaussVec r))
          ∂((gaussVec d).prod (shiftLaw n p k hkp')) -
        ∫ q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k),
          (∫ w : Fin r → ℝ,
            mollify ε (fun y => Ψ (y, q.2)) ((fun i => MvPolynomial.eval q.1 (f i)) + ε • w)
            ∂(gaussVec r))
          ∂((gaussVec d).prod (shiftLaw n p k hkp'))| ≤
        C_poly * (D : ℝ) * M := by
    intro ε hε
    have hstep_gv : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
        |∫ z : Fin N → ℝ, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2))) ∂(gaussVec N) -
          ∫ z : Fin N → ℝ, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f z) ∂(gaussVec N)| ≤
        (156 / (Real.pi * truncConst)) * (D : ℝ) * M +
          2 * (gaussVec N).real {z | ¬ eventG ε f D_U M z (Ptilde (shiftMat lam gv.1 gv.2))} := by
      intro gv
      obtain ⟨hC1, hrng, hgrad⟩ := mollify_properties hε (hΨ_sec_meas gv) (fun y => hΨ_rng (y, gv))
      exact feps_smooth_diff_bound hε hM hD1 hrD (by positivity) f hf1 hsum hC1
        (fun v => by rw [abs_of_nonneg (hrng v).1]; exact (hrng v).2) hgrad
        (Ptilde (shiftMat lam gv.1 gv.2))
    have hrewrite : ∀ (shift_fn : (Fin n → ℝ) × SpikeIndex p k → Fin N → ℝ)
        (eval_fn : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → (Fin r → ℝ) → Fin r → ℝ),
        (∀ z w gv, fepsMap ε f (Fin.append z w + shift_fn gv) = eval_fn (z, gv) w) →
        Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) =>
          eval_fn t.1 t.2) →
        ∫ q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k),
            (∫ w : Fin r → ℝ, mollify ε (fun y => Ψ (y, q.2)) (eval_fn q w) ∂(gaussVec r))
            ∂((gaussVec d).prod (shiftLaw n p k hkp')) =
          ∫ gv : (Fin n → ℝ) × SpikeIndex p k,
            (∫ z : Fin N → ℝ, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + shift_fn gv)) ∂(gaussVec N))
            ∂(shiftLaw n p k hkp') := by
      intro shift_fn eval_fn heq_fn heval_meas
      have hint_q : Integrable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          ∫ w : Fin r → ℝ, mollify ε (fun y => Ψ (y, q.2)) (eval_fn q w) ∂(gaussVec r))
          ((gaussVec d).prod (shiftLaw n p k hkp')) := by
        have hm : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            ∫ w : Fin r → ℝ, mollify ε (fun y => Ψ (y, q.2)) (eval_fn q w) ∂(gaussVec r)) := by
          set M0 : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → ℝ :=
            fun p => mollify ε (fun y => Ψ (y, p.2)) p.1
          have hM0 : Measurable M0 := hmoll_meas ε
          have h2 : Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) => t.1.2) :=
            measurable_snd.comp measurable_fst
          have hpair : Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) =>
              (eval_fn t.1 t.2, t.1.2)) :=
            heval_meas.prodMk h2
          have h1 : Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) =>
              M0 (eval_fn t.1 t.2, t.1.2)) := hM0.comp hpair
          exact h1.stronglyMeasurable.integral_prod_right.measurable
        exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]
          calc |∫ w, mollify ε (fun y => Ψ (y, q.2)) (eval_fn q w) ∂(gaussVec r)|
              ≤ ∫ w, |mollify ε (fun y => Ψ (y, q.2)) (eval_fn q w)| ∂(gaussVec r) := abs_integral_le_integral_abs
            _ ≤ ∫ _w, (1 : ℝ) ∂(gaussVec r) := by
                refine integral_mono ?_ (integrable_const 1) fun w => ?_
                · exact Integrable.of_bound
                    (((hmoll_meas ε).comp ((heval_meas.comp (measurable_const.prodMk measurable_id)).prodMk
                      measurable_const)).abs).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => by
                        rw [Real.norm_eq_abs, abs_abs]
                        have := (mollify_properties hε (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).2.1 (eval_fn q w)
                        rw [abs_of_nonneg this.1]; exact this.2)
                · have := (mollify_properties hε (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).2.1 (eval_fn q w)
                  rw [abs_of_nonneg this.1]; exact this.2
            _ = 1 := by simp)
      rw [integral_prod_symm _ hint_q]
      refine integral_congr_ae (Filter.Eventually.of_forall fun gv => ?_)
      have hmp := measurePreserving_append_gaussVec d r
      have happ_eq : ∫ z : Fin N → ℝ, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + shift_fn gv)) ∂(gaussVec N) =
          ∫ p : (Fin d → ℝ) × (Fin r → ℝ),
            mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (Fin.append p.1 p.2 + shift_fn gv))
            ∂((gaussVec d).prod (gaussVec r)) := by
        have hm_fn : AEStronglyMeasurable (fun z : Fin N → ℝ =>
            mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + shift_fn gv))) (gaussVec N) :=
          ((hmoll_meas ε).comp (((hfeps_meas ε).comp (measurable_id.add measurable_const)).prodMk
            measurable_const)).aestronglyMeasurable
        have h1 := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hm_fn)
        rw [hmp.map_eq] at h1
        exact h1
      dsimp only
      rw [happ_eq]
      have hint_zw : Integrable (fun p : (Fin d → ℝ) × (Fin r → ℝ) =>
          mollify ε (fun y => Ψ (y, gv)) (eval_fn (p.1, gv) p.2)) ((gaussVec d).prod (gaussVec r)) :=
        Integrable.of_bound
          (((hmoll_meas ε).comp ((heval_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).prodMk
            measurable_const)).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs]
              have := (mollify_properties hε (hΨ_sec_meas gv) (fun y => hΨ_rng (y, gv))).2.1 (eval_fn (p.1, gv) p.2)
              rw [abs_of_nonneg this.1]; exact this.2)
      rw [← integral_prod _ hint_zw]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨z, w⟩ => ?_)
      dsimp only
      rw [heq_fn z w gv]
    rw [hrewrite (fun gv => Ptilde (shiftMat lam gv.1 gv.2))
      (fun q w => (fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i)) + ε • w)
      (fun z w gv => hfeps_append_shift ε z w (shiftMat lam gv.1 gv.2))
      ((hf_meas.comp ((measurable_fst.comp measurable_fst).add
        (hP0_meas.comp (hshift_meas.comp (measurable_snd.comp measurable_fst))))).add
        (measurable_snd.const_smul ε))]
    rw [hrewrite (fun _ => 0)
      (fun q w => (fun i => MvPolynomial.eval q.1 (f i)) + ε • w)
      (fun z w _ => by rw [add_zero]; exact hfeps_append ε z w)
      ((hf_meas.comp (measurable_fst.comp measurable_fst)).add (measurable_snd.const_smul ε))]
    -- Subtract under `∫ gv` and average `hstep_gv` using `lemma3_part3_failure_prob`
    set M0 : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → ℝ :=
      fun p => mollify ε (fun y => Ψ (y, p.2)) p.1
    have hM0 : Measurable M0 := hmoll_meas ε
    have hint1 : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        ∫ z : Fin N → ℝ, mollify ε (fun y => Ψ (y, gv))
          (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2))) ∂(gaussVec N)) (shiftLaw n p k hkp') := by
      have hpair1 : Measurable (fun p : ((Fin n → ℝ) × SpikeIndex p k) × (Fin N → ℝ) =>
          (fepsMap ε f (p.2 + Ptilde (shiftMat lam p.1.1 p.1.2)), p.1)) :=
        ((hfeps_meas ε).comp
          (measurable_snd.add (hPtilde_meas.comp (hshift_meas.comp measurable_fst)))).prodMk measurable_fst
      have hm_z : Measurable (fun p : ((Fin n → ℝ) × SpikeIndex p k) × (Fin N → ℝ) =>
          M0 (fepsMap ε f (p.2 + Ptilde (shiftMat lam p.1.1 p.1.2)), p.1)) := hM0.comp hpair1
      exact Integrable.of_bound hm_z.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun gv => by
          rw [Real.norm_eq_abs]
          calc |∫ z, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2))) ∂(gaussVec N)|
              ≤ ∫ z, |mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2)))| ∂(gaussVec N) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _z, (1 : ℝ) ∂(gaussVec N) := by
                refine integral_mono ?_ (integrable_const 1) fun z => ?_
                · exact Integrable.of_bound
                    ((hm_z.comp (measurable_const.prodMk measurable_id)).abs).aestronglyMeasurable 1
                    (Filter.Eventually.of_forall fun z => by
                      rw [Real.norm_eq_abs, abs_abs]
                      have := (mollify_properties hε (hΨ_sec_meas gv) (fun y => hΨ_rng (y, gv))).2.1
                        (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2)))
                      rw [abs_of_nonneg this.1]; exact this.2)
                · have := (mollify_properties hε (hΨ_sec_meas gv) (fun y => hΨ_rng (y, gv))).2.1
                    (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2)))
                  rw [abs_of_nonneg this.1]; exact this.2
            _ = 1 := by simp)
    have hint0 : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        ∫ z : Fin N → ℝ, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + 0)) ∂(gaussVec N))
        (shiftLaw n p k hkp') := by
      have hpair0 : Measurable (fun p : ((Fin n → ℝ) × SpikeIndex p k) × (Fin N → ℝ) =>
          (fepsMap ε f (p.2 + 0), p.1)) :=
        ((hfeps_meas ε).comp (measurable_snd.add measurable_const)).prodMk measurable_fst
      have hm_z : Measurable (fun p : ((Fin n → ℝ) × SpikeIndex p k) × (Fin N → ℝ) =>
          M0 (fepsMap ε f (p.2 + 0), p.1)) := hM0.comp hpair0
      exact Integrable.of_bound hm_z.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun gv => by
          rw [Real.norm_eq_abs]
          calc |∫ z, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + 0)) ∂(gaussVec N)|
              ≤ ∫ z, |mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + 0))| ∂(gaussVec N) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _z, (1 : ℝ) ∂(gaussVec N) := by
                refine integral_mono ?_ (integrable_const 1) fun z => ?_
                · exact Integrable.of_bound
                    ((hm_z.comp (measurable_const.prodMk measurable_id)).abs).aestronglyMeasurable 1
                    (Filter.Eventually.of_forall fun z => by
                      rw [Real.norm_eq_abs, abs_abs]
                      have := (mollify_properties hε (hΨ_sec_meas gv) (fun y => hΨ_rng (y, gv))).2.1
                        (fepsMap ε f (z + 0))
                      rw [abs_of_nonneg this.1]; exact this.2)
                · have := (mollify_properties hε (hΨ_sec_meas gv) (fun y => hΨ_rng (y, gv))).2.1
                    (fepsMap ε f (z + 0))
                  rw [abs_of_nonneg this.1]; exact this.2
            _ = 1 := by simp)
    rw [← integral_sub hint1 hint0]
    -- Bound by `(156 / (π c)) D M + 2 * Pr(G^c)` via Fubini on `G^c` and `lemma3_part3_failure_prob`
    let Sbad : Set ((Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) :=
      {q | ¬ eventG ε f D_U M q.1 (Ptilde (shiftMat lam q.2.1 q.2.2))}
    have hSbad_meas : MeasurableSet Sbad := by
      have hP_m : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          Ptilde (shiftMat lam q.2.1 q.2.2)) :=
        hPtilde_meas.comp (hshift_meas.comp measurable_snd)
      have hU_m : ∀ I, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          UwedgeEval ε f q.1 I) := fun I => (MvPolynomial.continuous_eval _).measurable.comp measurable_fst
      have hden_m : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          bladeNormSq (UwedgeEval ε f q.1)) :=
        Finset.measurable_sum _ fun I _ => (hU_m I).pow_const 2
      have h1_m : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          ∑ a : Fin N, (projV ε f q.1 (Ptilde (shiftMat lam q.2.1 q.2.2)) a) ^ 2) := by
        have heq : (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            ∑ a : Fin N, (projV ε f q.1 (Ptilde (shiftMat lam q.2.1 q.2.2)) a) ^ 2) =
            fun q => bladeNormSq (interiorMult (Ptilde (shiftMat lam q.2.1 q.2.2)) (UwedgeEval ε f q.1)) /
              bladeNormSq (UwedgeEval ε f q.1) := by
          ext q; exact projV_normSq_eq_interiorMult hε f q.1 _
        rw [heq]
        refine Measurable.div ?_ hden_m
        refine Finset.measurable_sum Finset.univ fun J _ => (Finset.measurable_sum Finset.univ fun I _ =>
          (hU_m I).mul (Finset.measurable_sum Finset.univ fun k _ => by
            split_ifs
            · exact measurable_const.mul ((measurable_pi_apply _).comp hP_m)
            · exact measurable_const)).pow_const 2
      have hQ_m : ∀ a, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          Qproj ε f q.1 (Ptilde (shiftMat lam q.2.1 q.2.2)) a) := by
        intro a; unfold Qproj projV bladeInner
        refine ((measurable_pi_apply a).comp hP_m).sub (Measurable.div ?_ hden_m)
        exact Finset.measurable_sum Finset.univ fun J _ =>
          (Finset.measurable_sum Finset.univ fun I _ => (hU_m I).mul measurable_const).mul
            (Finset.measurable_sum Finset.univ fun I _ => (hU_m I).mul (Finset.measurable_sum Finset.univ fun k _ => by
              split_ifs
              · exact measurable_const.mul ((measurable_pi_apply _).comp hP_m)
              · exact measurable_const))
      have hUterm_m : ∀ j I, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          Uterm ε f j q.1 (Ptilde (shiftMat lam q.2.1 q.2.2)) I) := by
        intro j I; unfold Uterm
        refine Measurable.const_mul (Finset.measurable_sum (Finset.univ : Finset (Fin j → Fin N)) fun a _ =>
          (Finset.measurable_prod (Finset.univ : Finset (Fin j)) fun m _ =>
            (measurable_pi_apply (a m)).comp hP_m).mul
            ((MvPolynomial.continuous_eval _).measurable.comp measurable_fst)) _
      have h2_m : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j q.1 (Ptilde (shiftMat lam q.2.1 q.2.2))) +
            M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f q.1 (Ptilde (shiftMat lam q.2.1 q.2.2)))
              (Uterm ε f j q.1 (Ptilde (shiftMat lam q.2.1 q.2.2)))))) := by
        refine Finset.measurable_sum (Finset.Icc 1 D_U) fun j _ => Measurable.const_mul ?_ ((2 : ℝ) ^ j)
        unfold bladeNormSq
        refine Measurable.add (Finset.measurable_sum _ fun I _ => (hUterm_m j I).pow_const 2)
          (Measurable.const_mul (Finset.measurable_sum _ fun J _ => Measurable.pow_const ?_ 2) _)
        unfold interiorMult
        refine Finset.measurable_sum _ fun I _ => (hUterm_m j I).mul (Finset.measurable_sum _ fun k _ => ?_)
        split_ifs
        · exact measurable_const.mul (hQ_m _)
        · exact measurable_const
      have hG_m : MeasurableSet {q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) |
          eventG ε f D_U M q.1 (Ptilde (shiftMat lam q.2.1 q.2.2))} :=
        (measurableSet_le h1_m measurable_const).inter (measurableSet_le h2_m (hden_m.div_const 4))
      exact hG_m.compl
    have hprob_int : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        (gaussVec N).real {z | ¬ eventG ε f D_U M z (Ptilde (shiftMat lam gv.1 gv.2))})
        (shiftLaw n p k hkp') := by
      have hm : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
          (gaussVec N).real {z | ¬ eventG ε f D_U M z (Ptilde (shiftMat lam gv.1 gv.2))}) := by
        have h1 := measurable_measure_prodMk_right (μ := gaussVec N) hSbad_meas
        exact ENNReal.measurable_toReal.comp h1
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun gv => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hprob_eq : ∫ gv : (Fin n → ℝ) × SpikeIndex p k,
          (gaussVec N).real {z | ¬ eventG ε f D_U M z (Ptilde (shiftMat lam gv.1 gv.2))}
          ∂(shiftLaw n p k hkp') =
        ((gaussVec N).prod (shiftLaw n p k hkp')).real Sbad := by
      rw [measureReal_def, Measure.prod_apply_symm hSbad_meas]
      have hof : ∫⁻ gv : (Fin n → ℝ) × SpikeIndex p k,
          ENNReal.ofReal ((gaussVec N).real {z | ¬ eventG ε f D_U M z (Ptilde (shiftMat lam gv.1 gv.2))})
          ∂(shiftLaw n p k hkp') =
          ∫⁻ gv : (Fin n → ℝ) × SpikeIndex p k,
            gaussVec N ((fun z => (z, gv)) ⁻¹' Sbad) ∂(shiftLaw n p k hkp') := by
        refine lintegral_congr fun gv => ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
      rw [← hof, ← ofReal_integral_eq_lintegral_ofReal hprob_int
        (Filter.Eventually.of_forall fun _ => measureReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
    calc |∫ gv, ((∫ z, mollify ε (fun y => Ψ (y, gv))
            (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2))) ∂(gaussVec N)) -
            (∫ z, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + 0)) ∂(gaussVec N)))
            ∂(shiftLaw n p k hkp')|
        ≤ ∫ gv, |(∫ z, mollify ε (fun y => Ψ (y, gv))
            (fepsMap ε f (z + Ptilde (shiftMat lam gv.1 gv.2))) ∂(gaussVec N)) -
            (∫ z, mollify ε (fun y => Ψ (y, gv)) (fepsMap ε f (z + 0)) ∂(gaussVec N))|
            ∂(shiftLaw n p k hkp') := abs_integral_le_integral_abs
      _ ≤ ∫ gv, ((156 / (Real.pi * truncConst)) * (D : ℝ) * M +
            2 * (gaussVec N).real {z | ¬ eventG ε f D_U M z (Ptilde (shiftMat lam gv.1 gv.2))})
            ∂(shiftLaw n p k hkp') := by
          refine integral_mono (hint1.sub hint0).abs ((integrable_const _).add (hprob_int.const_mul 2))
            fun gv => by simpa only [add_zero] using hstep_gv gv
      _ = (156 / (Real.pi * truncConst)) * (D : ℝ) * M +
            2 * ((gaussVec N).prod (shiftLaw n p k hkp')).real Sbad := by
          rw [integral_add (integrable_const _) (hprob_int.const_mul 2), integral_const,
            integral_const_mul, hprob_eq]; simp
      _ ≤ (156 / (Real.pi * truncConst)) * (D : ℝ) * M + 2 * (CG_const * (D : ℝ) * M) := by
          have hL3 := lemma3_part3_failure_prob hk hkp hlam hε hrD hDn hlam_M Ptilde hPtilde f hf1 hsum
          linarith
      _ = C_poly * (D : ℝ) * M := by unfold C_poly; ring
  -- Step B: Send `ε_m = 1 / (m + 1) → 0` via Dominated Convergence!
  have htend_seq : ∀ (shift_fn : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → Fin r → ℝ),
      Measurable shift_fn →
      Tendsto (fun m : ℕ =>
        ∫ q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k),
          (∫ w : Fin r → ℝ,
            mollify ((m + 1 : ℝ)⁻¹) (fun y => Ψ (y, q.2)) (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)
            ∂(gaussVec r))
          ∂((gaussVec d).prod (shiftLaw n p k hkp')))
        atTop
        (𝓝 (∫ q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k), Ψ (shift_fn q, q.2)
          ∂((gaussVec d).prod (shiftLaw n p k hkp')))) := by
    intro shift_fn hshift_m
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro m
      set M_m : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → ℝ :=
        fun p => mollify ((m + 1 : ℝ)⁻¹) (fun y => Ψ (y, p.2)) p.1
      have hM_m : Measurable M_m := hmoll_meas ((m + 1 : ℝ)⁻¹)
      have h2 : Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) => t.1.2) :=
        measurable_snd.comp measurable_fst
      have hpair : Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) =>
          (shift_fn t.1 + ((m + 1 : ℝ)⁻¹) • t.2, t.1.2)) :=
        ((hshift_m.comp measurable_fst).add (measurable_snd.const_smul ((m + 1 : ℝ)⁻¹))).prodMk h2
      have h1 : Measurable (fun t : ((Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin r → ℝ) =>
          M_m (shift_fn t.1 + ((m + 1 : ℝ)⁻¹) • t.2, t.1.2)) := hM_m.comp hpair
      exact h1.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
    · intro m
      refine Filter.Eventually.of_forall fun q => ?_
      have hεm : 0 < ((m + 1 : ℝ)⁻¹) := by positivity
      rw [Real.norm_eq_abs]
      calc |∫ w, mollify ((m + 1 : ℝ)⁻¹) (fun y => Ψ (y, q.2)) (shift_fn q + ((m + 1 : ℝ)⁻¹) • w) ∂(gaussVec r)|
          ≤ ∫ w, |mollify ((m + 1 : ℝ)⁻¹) (fun y => Ψ (y, q.2)) (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)| ∂(gaussVec r) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _w, (1 : ℝ) ∂(gaussVec r) := by
            refine integral_mono ?_ (integrable_const 1) fun w => ?_
            · have hC1 := (mollify_properties hεm (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).1
              have hgw : Continuous (fun w : Fin r → ℝ =>
                  mollify ((m + 1 : ℝ)⁻¹) (fun y => Ψ (y, q.2)) (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)) :=
                hC1.continuous.comp (continuous_const.add (continuous_id.const_smul ((m + 1 : ℝ)⁻¹)))
              exact Integrable.of_bound hgw.abs.aestronglyMeasurable
                1 (Filter.Eventually.of_forall fun w => by
                  rw [Real.norm_eq_abs, abs_abs]
                  have hr := (mollify_properties hεm (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).2.1
                    (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)
                  rw [abs_of_nonneg hr.1]; exact hr.2)
            · have hr := (mollify_properties hεm (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).2.1
                (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)
              rw [abs_of_nonneg hr.1]; exact hr.2
        _ = 1 := by simp
    · refine Filter.Eventually.of_forall fun q => ?_
      have h0 : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinner : Tendsto (fun m : ℕ =>
          ∫ w : Fin r → ℝ,
            mollify ((m + 1 : ℝ)⁻¹) (fun y => Ψ (y, q.2)) (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)
            ∂(gaussVec r)) atTop (𝓝 (∫ _w : Fin r → ℝ, Ψ (shift_fn q, q.2) ∂(gaussVec r))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
        · intro m
          have hεm : 0 < ((m + 1 : ℝ)⁻¹) := by positivity
          have hC1 := (mollify_properties hεm (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).1
          exact (hC1.continuous.comp (continuous_const.add (continuous_id.const_smul ((m + 1 : ℝ)⁻¹)))).aestronglyMeasurable
        · intro m
          refine Filter.Eventually.of_forall fun w => ?_
          have hεm : 0 < ((m + 1 : ℝ)⁻¹) := by positivity
          have hr := (mollify_properties hεm (hΨ_sec_meas q.2) (fun y => hΨ_rng (y, q.2))).2.1
            (shift_fn q + ((m + 1 : ℝ)⁻¹) • w)
          rw [Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2
        · refine Filter.Eventually.of_forall fun w => ?_
          unfold mollify
          have h2 : Tendsto (fun m : ℕ =>
              ∫ w' : Fin r → ℝ, Ψ (shift_fn q + ((m + 1 : ℝ)⁻¹) • w + ((m + 1 : ℝ)⁻¹) • w', q.2)
                ∂(gaussVec r)) atTop (𝓝 (∫ _w' : Fin r → ℝ, Ψ (shift_fn q, q.2) ∂(gaussVec r))) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
            · intro m
              exact ((hΨ_sec_cont q.2).comp (continuous_const.add (continuous_id.const_smul ((m + 1 : ℝ)⁻¹)))).aestronglyMeasurable
            · intro m
              exact Filter.Eventually.of_forall fun w' => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_rng _).1]; exact (hΨ_rng _).2
            · refine Filter.Eventually.of_forall fun w' => ?_
              have h1 : Tendsto (fun m : ℕ => shift_fn q + ((m + 1 : ℝ)⁻¹) • w + ((m + 1 : ℝ)⁻¹) • w')
                  atTop (𝓝 (shift_fn q + (0 : ℝ) • w + (0 : ℝ) • w')) :=
                ((tendsto_const_nhds.add (h0.smul tendsto_const_nhds)).add (h0.smul tendsto_const_nhds))
              simp only [zero_smul, add_zero] at h1
              exact (hΨ_sec_cont q.2).continuousAt.tendsto.comp h1
          simpa using h2
      simpa using hinner
  have ht1 := htend_seq (fun q => fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i))
    (hf_meas.comp (measurable_fst.add (hP0_meas.comp (hshift_meas.comp measurable_snd))))
  have ht0 := htend_seq (fun q => fun i => MvPolynomial.eval q.1 (f i))
    (hf_meas.comp measurable_fst)
  have hdiff_tend := (ht1.sub ht0).abs
  have hle_lim : |∫ q, Ψ ((fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i)), q.2)
        ∂((gaussVec d).prod (shiftLaw n p k hkp')) -
      ∫ q, Ψ ((fun i => MvPolynomial.eval q.1 (f i)), q.2)
        ∂((gaussVec d).prod (shiftLaw n p k hkp'))| ≤ C_poly * (D : ℝ) * M :=
    le_of_tendsto hdiff_tend (Filter.Eventually.of_forall fun m => hε_bound ((m + 1 : ℝ)⁻¹) (by positivity))
  -- Rewrite `∫ Ψ dμ0` and `∫ Ψ dμ1` via `integral_map`
  have hmap0 : ∫ x, Ψ x ∂μ0 =
      ∫ q, Ψ ((fun i => MvPolynomial.eval q.1 (f i)), q.2) ∂((gaussVec d).prod (shiftLaw n p k hkp')) :=
    integral_map hmap0_meas.aemeasurable hΨ_meas.aestronglyMeasurable
  have hmap1 : ∫ x, Ψ x ∂μ1 =
      ∫ q, Ψ ((fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i)), q.2)
        ∂((gaussVec d).prod (shiftLaw n p k hkp')) :=
    integral_map hmap1_meas.aemeasurable hΨ_meas.aestronglyMeasurable
  rw [hmap0, hmap1, abs_sub_comm]
  exact hle_lim

/-- **Step 1 of Theorem 2 (General non-adaptive polynomial batch, Eq. (19)):**
Handles arbitrary `r₀` polynomials `f : Fin r₀ → MvPolynomial (Fin d) ℝ` with `∑ deg(f_i) ≤ D ≤ n`,
including constant coordinates and `D = 0`, by projecting out constant coordinates. -/
theorem theorem2_step1_nonadaptive {n p k d r₀ D : ℕ} {lam : ℝ}
    (hk : 1 ≤ k) (hkp : k ^ 2 < p) (hlam : 0 < lam) (hDn : D ≤ n)
    (hlam_M : lam / (p : ℝ) ≤ (paramM n p k lam) ^ 3)
    (P0 : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hP0 : IsLinearContraction P0)
    (f : Fin r₀ → MvPolynomial (Fin d) ℝ) (hsum : ∑ i, (f i).totalDegree ≤ D) :
    let hkp' : k ≤ p := le_trans (Nat.le_self_pow (by norm_num) k) hkp.le
    let μ0 := ((gaussVec d).prod (shiftLaw n p k hkp')).map
      (fun q => (fun i => MvPolynomial.eval q.1 (f i), q.2))
    let μ1 := ((gaussVec d).prod (shiftLaw n p k hkp')).map
      (fun q => (fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i), q.2))
    tvDist μ0 μ1 ≤ C_poly * (D : ℝ) * paramM n p k lam := by
  intro hkp' μ0 μ1
  -- Partition coordinates into nonconstant (`S := {i | 1 ≤ (f i).totalDegree}`) and constant
  let S : Finset (Fin r₀) := Finset.univ.filter fun i => 1 ≤ (f i).totalDegree
  -- For constant coordinates (`totalDegree = 0`), `MvPolynomial.eval z (f i) = MvPolynomial.eval 0 (f i)`
  have hconst_eval : ∀ (i : Fin r₀), i ∉ S → ∀ z : Fin d → ℝ,
      MvPolynomial.eval z (f i) = MvPolynomial.eval 0 (f i) := by
    intro i hi z
    have hdeg0 : (f i).totalDegree = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, MvPolynomial.eval_C, MvPolynomial.eval_C]
  have hP0_meas : Measurable P0 := (LinearMap.continuous_of_finiteDimensional P0).measurable
  have hshift_meas : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k => shiftMat lam gv.1 gv.2) := by
    refine measurable_pi_iff.mpr fun ia => ?_
    unfold shiftMat
    exact (measurable_const.mul ((measurable_pi_apply ia.1).comp measurable_fst)).mul
      ((measurable_of_countable (f := fun v : SpikeIndex p k => (spikeVector v : Fin p → ℝ) ia.2)).comp measurable_snd)
  have hf_meas : Measurable (fun z : Fin d → ℝ => fun i : Fin r₀ => MvPolynomial.eval z (f i)) :=
    measurable_pi_iff.mpr fun i => (MvPolynomial.continuous_eval (f i)).measurable
  have hmap0_meas : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
      (fun i => MvPolynomial.eval q.1 (f i), q.2)) :=
    (hf_meas.comp measurable_fst).prodMk measurable_snd
  have hmap1_meas : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
      (fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i), q.2)) :=
    (hf_meas.comp (measurable_fst.add (hP0_meas.comp (hshift_meas.comp measurable_snd)))).prodMk
      measurable_snd
  haveI : IsProbabilityMeasure μ0 := isProb_map hmap0_meas
  haveI : IsProbabilityMeasure μ1 := isProb_map hmap1_meas
  rcases Nat.eq_zero_or_pos S.card with hcard0 | hcard_pos
  · -- All coordinates are constant: `μ0 = μ1`, so `tvDist μ0 μ1 = 0 ≤ C_poly * D * M`
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard0
    have heq : μ0 = μ1 := by
      have hfun : (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
          (fun i => MvPolynomial.eval q.1 (f i), q.2)) =
          fun q => (fun i => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f i), q.2) := by
        funext q
        refine Prod.ext (funext fun i => ?_) rfl
        dsimp only
        have hi : i ∉ S := by simp [hEmpty]
        rw [hconst_eval i hi q.1, hconst_eval i hi (q.1 + P0 (shiftMat lam q.2.1 q.2.2))]
      simp only [μ0, μ1, hfun]
    rw [heq, tvDist_self]
    have hM_nn : 0 ≤ paramM n p k lam := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · unfold paramM; simp
      · exact (paramM_pos hn1 hk hkp hlam).le
    have := C_poly_pos
    positivity
  · -- `S.card = r' + 1 ≥ 1` nonconstant coordinates: reconstruct full output via deterministic map `Φ`
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
    let e : Fin (r' + 1) ≃ {i : Fin r₀ // i ∈ S} :=
      (Fintype.equivFinOfCardEq (by simp [hr'])).symm
    let f' : Fin (r' + 1) → MvPolynomial (Fin d) ℝ := fun j => f (e j).1
    have hf'1 : ∀ j, 1 ≤ (f' j).totalDegree := fun j => (Finset.mem_filter.mp (e j).2).2
    have hsum' : ∑ j : Fin (r' + 1), (f' j).totalDegree ≤ D := by
      have h1 : ∑ j : Fin (r' + 1), (f' j).totalDegree = ∑ i ∈ S, (f i).totalDegree := by
        rw [← Finset.sum_attach S (fun i => (f i).totalDegree)]
        exact Fintype.sum_equiv e (fun j => (f' j).totalDegree)
          (fun i => (f i.1).totalDegree) (fun _ => rfl)
      rw [h1]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans hsum
    have hrD : r' + 1 ≤ D := by
      calc r' + 1 = ∑ _j : Fin (r' + 1), 1 := by simp
        _ ≤ ∑ j : Fin (r' + 1), (f' j).totalDegree := Finset.sum_le_sum fun j _ => hf'1 j
        _ ≤ D := hsum'
    -- Reconstruct full output `(Fin r₀ → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)` from `Fin (r' + 1)` via `Φ`
    let Φ : (Fin (r' + 1) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) →
        (Fin r₀ → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) :=
      fun p => (fun i => if hi : i ∈ S then p.1 (e.symm ⟨i, hi⟩) else MvPolynomial.eval 0 (f i), p.2)
    have hΦ_meas : Measurable Φ := by
      refine (measurable_pi_iff.mpr fun i => ?_).prodMk measurable_snd
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [hi, ↓reduceDIte]
        exact measurable_const
    let ν0 := ((gaussVec d).prod (shiftLaw n p k hkp')).map
      (fun q => (fun j => MvPolynomial.eval q.1 (f' j), q.2))
    let ν1 := ((gaussVec d).prod (shiftLaw n p k hkp')).map
      (fun q => (fun j => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f' j), q.2))
    have hf'_meas : Measurable (fun z : Fin d → ℝ => fun j : Fin (r' + 1) => MvPolynomial.eval z (f' j)) :=
      measurable_pi_iff.mpr fun j => (MvPolynomial.continuous_eval (f' j)).measurable
    have hν0_m : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
        (fun j => MvPolynomial.eval q.1 (f' j), q.2)) :=
      (hf'_meas.comp measurable_fst).prodMk measurable_snd
    have hν1_m : Measurable (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
        (fun j => MvPolynomial.eval (q.1 + P0 (shiftMat lam q.2.1 q.2.2)) (f' j), q.2)) :=
      (hf'_meas.comp (measurable_fst.add (hP0_meas.comp (hshift_meas.comp measurable_snd)))).prodMk
        measurable_snd
    haveI : IsProbabilityMeasure ν0 := isProb_map hν0_m
    haveI : IsProbabilityMeasure ν1 := isProb_map hν1_m
    have hμ0_eq : μ0 = ν0.map Φ := by
      rw [Measure.map_map hΦ_meas hν0_m]
      refine congr_arg (fun g => ((gaussVec d).prod (shiftLaw n p k hkp')).map g) ?_
      funext q
      refine Prod.ext (funext fun i => ?_) rfl
      dsimp only [Function.comp_apply, Φ]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte, f', Equiv.apply_symm_apply]
      · simp only [hi, ↓reduceDIte]; exact hconst_eval i hi q.1
    have hμ1_eq : μ1 = ν1.map Φ := by
      rw [Measure.map_map hΦ_meas hν1_m]
      refine congr_arg (fun g => ((gaussVec d).prod (shiftLaw n p k hkp')).map g) ?_
      funext q
      refine Prod.ext (funext fun i => ?_) rfl
      dsimp only [Function.comp_apply, Φ]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte, f', Equiv.apply_symm_apply]
      · simp only [hi, ↓reduceDIte]; exact hconst_eval i hi _
    rw [hμ0_eq, hμ1_eq]
    exact (tvDist_map_le hΦ_meas).trans
      (theorem2_step1_nonconstant hk hkp hlam hrD hDn hlam_M P0 hP0 f' hf'1 hsum')

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
