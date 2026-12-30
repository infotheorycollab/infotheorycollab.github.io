import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MarkedConfigurationSplit
import Mathlib.Data.Fintype.EquivFin
import Lean.Util.CollectAxioms

/-! Finite-horizon Boolean refinements and the ordered Poisson restrictions on their cells. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- A cell of the common refinement of finitely many spatial tests. -/
def horizonBooleanAtom {n : ℕ} (U : Set α) (test : Fin n → Set α) (b : Fin n → Bool) : Set α :=
  U ∩ ⋂ i, if b i then test i else (test i)ᶜ

private def horizonMembership {n : ℕ} (test : Fin n → Set α) (x : α) : Fin n → Bool := by
  classical
  exact fun i => decide (x ∈ test i)

omit [MeasurableSpace α] in
private theorem mem_horizonBooleanAtom {n : ℕ} {U : Set α} {test : Fin n → Set α}
    {b : Fin n → Bool} {x : α} :
    x ∈ horizonBooleanAtom U test b ↔ x ∈ U ∧ b = horizonMembership test x := by
  classical
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, funext ?_⟩
    intro i
    have hi := mem_iInter.mp hm i
    cases h : b i with
    | false =>
      have hnot : x ∉ test i := by simpa [h] using hi
      simp [horizonMembership, h, hnot]
    | true =>
      have hin : x ∈ test i := by simpa [h] using hi
      simp [horizonMembership, h, hin]
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, mem_iInter.mpr fun i => ?_⟩
    by_cases hi : x ∈ test i <;> simp [horizonMembership, hi]

theorem horizonBooleanAtom_measurable {n : ℕ} {U : Set α} {test : Fin n → Set α}
    (hU : MeasurableSet U) (hTest : ∀ i, MeasurableSet (test i)) (b : Fin n → Bool) :
    MeasurableSet (horizonBooleanAtom U test b) := by
  exact hU.inter (MeasurableSet.iInter fun i => by
    cases hi : b i <;> simp [hi, hTest i, (hTest i).compl])

omit [MeasurableSpace α] in
theorem horizonBooleanAtom_pairwise {n : ℕ} (U : Set α) (test : Fin n → Set α) :
    Pairwise (Disjoint on horizonBooleanAtom U test) := by
  intro b b' hne
  apply disjoint_left.2
  intro x hb hb'
  exact hne ((mem_horizonBooleanAtom.mp hb).2.trans (mem_horizonBooleanAtom.mp hb').2.symm)

omit [MeasurableSpace α] in
theorem horizonBooleanAtom_cover {n : ℕ} (U : Set α) (test : Fin n → Set α) :
    (⋃ b, horizonBooleanAtom U test b) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    exact (mem_horizonBooleanAtom.mp hb).1
  · intro hx
    exact mem_iUnion.mpr ⟨horizonMembership test x, mem_horizonBooleanAtom.mpr ⟨hx, rfl⟩⟩

omit [MeasurableSpace α] in
/-- Each test is exactly the union of atoms where its membership bit is true. -/
theorem horizonBooleanAtom_recovers_test {n : ℕ} (U : Set α) (test : Fin n → Set α) (i : Fin n) :
    U ∩ test i = ⋃ b : {b : Fin n → Bool // b i = true}, horizonBooleanAtom U test b.1 := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hi⟩
    have hb : horizonMembership test x i = true := by simp [horizonMembership, hi]
    exact mem_iUnion.mpr ⟨⟨horizonMembership test x, hb⟩, mem_horizonBooleanAtom.mpr ⟨hx, rfl⟩⟩
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    obtain ⟨hU, he⟩ := mem_horizonBooleanAtom.mp hb
    refine ⟨hU, ?_⟩
    have hi := congrFun he i
    simpa [horizonMembership, b.2] using hi.symm

/-- Keep only positive-intensity cells. No positions are lost under the
spatial Poisson law, since the omitted portion is intensity-null. -/
def horizonPositiveRegion {n : ℕ} (μ : Measure α) (U : Set α) (test : Fin n → Set α) : Set α :=
  ⋃ b : {b : Fin n → Bool // μ (horizonBooleanAtom U test b) ≠ 0}, horizonBooleanAtom U test b.1

theorem horizonPositiveRegion_ae {n : ℕ} (μ : Measure α) (U : Set α) (test : Fin n → Set α) :
    U =ᵐ[μ] horizonPositiveRegion μ U test := by
  classical
  let N := ⋃ b : {b : Fin n → Bool // μ (horizonBooleanAtom U test b) = 0}, horizonBooleanAtom U test b.1
  have hz : μ N = 0 := measure_iUnion_null fun b => b.2
  have havoid : ∀ᵐ x ∂μ, x ∉ N := by simpa [ae_iff] using hz
  filter_upwards [havoid] with x hx
  constructor
  · intro hxU
    have ha : x ∈ horizonBooleanAtom U test (horizonMembership test x) :=
      mem_horizonBooleanAtom.mpr ⟨hxU, rfl⟩
    have hpos : μ (horizonBooleanAtom U test (horizonMembership test x)) ≠ 0 :=
      fun hz => hx (mem_iUnion.mpr ⟨⟨horizonMembership test x, hz⟩, ha⟩)
    exact mem_iUnion.mpr ⟨⟨horizonMembership test x, hpos⟩, ha⟩
  · intro hxPos
    obtain ⟨b, hb⟩ := mem_iUnion.mp hxPos
    exact (mem_horizonBooleanAtom.mp hb).1

private theorem spatialPoissonCellLaw_ae_congr (μ : Measure α) {C D : Set α} (h : C =ᵐ[μ] D) :
    spatialPoissonCellLaw μ C = spatialPoissonCellLaw μ D := by
  unfold spatialPoissonCellLaw ProbabilityTheory.cond
  rw [measure_congr h, Measure.restrict_congr_set h]

/-- Repeated ordered restriction, leaving the last subconfiguration after all
preceding cells have been removed. -/
def poissonFinitePartitionSplit : (n : ℕ) → (Fin (n + 1) → Set α) →
    PoissonCellConfiguration α → Fin (n + 1) → PoissonCellConfiguration α
  | 0, _, z => fun _ => z
  | n + 1, cell, z =>
    let split := poissonOrderedConfigurationSplit (cell 0) z
    Fin.cons split.1 (poissonFinitePartitionSplit n (fun i => cell i.succ) split.2)

private theorem measurable_fin_cons {X : Type*} [MeasurableSpace X] {n : ℕ} :
    Measurable (fun z : X × (Fin n → X) => Fin.cons (α := fun _ : Fin (n + 1) => X) z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : X × (Fin n → X) → X))
  · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : X × (Fin n → X) → (Fin n → X)))

theorem poissonFinitePartitionSplit_measurable (n : ℕ) (cell : Fin (n + 1) → Set α)
    (hm : ∀ i, MeasurableSet (cell i)) : Measurable (poissonFinitePartitionSplit n cell) := by
  induction n with
  | zero => exact measurable_pi_iff.mpr (fun _ => measurable_id)
  | succ n ih =>
    have ht := ih (fun i => cell i.succ) (fun i => hm i.succ)
    exact measurable_fin_cons.comp
      ((measurable_fst.prodMk (ht.comp measurable_snd)).comp
        (poissonOrderedConfigurationSplit_measurable (hm 0)))

private theorem measure_pi_fin_cons {X : Type*} [MeasurableSpace X] {n : ℕ}
    (ν : Fin (n + 1) → Measure X) [∀ i, SigmaFinite (ν i)] :
    ((ν 0).prod (Measure.pi (fun i : Fin n => ν i.succ))).map
      (fun z => Fin.cons z.1 z.2) = Measure.pi ν := by
  have h := ((measurePreserving_piFinSuccAbove ν 0).symm).map_eq
  simpa only [Fin.succAbove_zero, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero'] using h

/-- The actual recursive split of a finite positive-intensity spatial
partition has the product of the independent cell configuration laws. -/
theorem poissonFinitePartitionSplit_map (n : ℕ) (μ : Measure α) (C : Set α)
    (cell : Fin (n + 1) → Set α) (hC : MeasurableSet C) (hCfin : μ C ≠ ∞)
    (hm : ∀ i, MeasurableSet (cell i)) (hpos : ∀ i, μ (cell i) ≠ 0)
    (hdisj : Pairwise (Disjoint on cell)) (hcover : C = ⋃ i, cell i) :
    (spatialPoissonCellLaw μ C).map (poissonFinitePartitionSplit n cell) =
      Measure.pi (fun i => spatialPoissonCellLaw μ (cell i)) := by
  induction n generalizing C with
  | zero =>
    have hzero : C = cell 0 := by
      rw [hcover]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        simpa only [Fin.eq_zero i] using hi
      · intro hx
        exact mem_iUnion.mpr ⟨0, hx⟩
    rw [hzero]
    let ν := spatialPoissonCellLaw μ (cell 0)
    letI : IsProbabilityMeasure (ProbabilityTheory.cond μ (cell 0)) :=
      cond_isProbabilityMeasure_of_finite (hpos 0) (by simpa [hzero] using hCfin)
    letI : IsProbabilityMeasure ν := by
      change IsProbabilityMeasure (poissonConfigurationLaw (μ (cell 0)).toNNReal
        (ProbabilityTheory.cond μ (cell 0)))
      infer_instance
    change ν.map (fun x : PoissonCellConfiguration α => fun _ : Fin 1 => x) =
      Measure.pi (fun i : Fin 1 => spatialPoissonCellLaw μ (cell i))
    have he : (fun i : Fin 1 => spatialPoissonCellLaw μ (cell i)) = fun _ => ν := by
      funext i
      rw [Fin.eq_zero i]
    rw [he]
    apply (Measure.pi_eq (μ := fun _ : Fin 1 => ν) ?_).symm
    intro A hA
    have hdiag : Measurable (fun x : PoissonCellConfiguration α => fun _ : Fin 1 => x) :=
      measurable_pi_iff.mpr (fun _ => measurable_id)
    rw [Measure.map_apply hdiag (MeasurableSet.univ_pi hA), Fin.prod_univ_one]
    congr 1
    ext x
    simp [Set.mem_pi, Fin.forall_fin_one]
  | succ n ih =>
    let head := cell 0
    let tail := fun i : Fin (n + 1) => cell i.succ
    have hsub (i) : cell i ⊆ C := by
      rw [hcover]
      exact subset_iUnion cell i
    have htail : C \ head = ⋃ i, tail i := by
      ext x
      constructor
      · rintro ⟨hx, hhead⟩
        rw [hcover] at hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        refine Fin.cases ?_ (fun j => ?_) i hi
        · exact fun h => (hhead h).elim
        · exact fun h => mem_iUnion.mpr ⟨j, h⟩
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        refine ⟨hsub _ hj, fun hhead => ?_⟩
        exact disjoint_left.mp (hdisj (Fin.succ_ne_zero j)) hj hhead
    have htailM : MeasurableSet (C \ head) := hC.diff (hm 0)
    have htailFin : μ (C \ head) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hCfin
    have htailPos : μ (C \ head) ≠ 0 := by
      intro hz
      apply hpos (Fin.succ 0)
      apply measure_mono_null _ hz
      rw [htail]
      exact subset_iUnion tail 0
    have hr := ih (C \ head) tail htailM htailFin (fun i => hm i.succ) (fun i => hpos i.succ)
      (fun i j hij => hdisj ((Fin.succ_injective _).ne hij)) htail
    have hs := spatial_poisson_ordered_split_map μ hC (hm 0) (hsub 0) hCfin (hpos 0) htailPos
    have ht := poissonFinitePartitionSplit_measurable n tail (fun i => hm i.succ)
    let ν := fun i => spatialPoissonCellLaw μ (cell i)
    letI (i : Fin (n + 2)) : IsProbabilityMeasure (ProbabilityTheory.cond μ (cell i)) :=
      cond_isProbabilityMeasure_of_finite (hpos i) (measure_ne_top_of_subset (hsub i) hCfin)
    letI (i : Fin (n + 2)) : IsProbabilityMeasure (ν i) := by
      change IsProbabilityMeasure (poissonConfigurationLaw (μ (cell i)).toNNReal
        (ProbabilityTheory.cond μ (cell i)))
      infer_instance
    letI : IsProbabilityMeasure (ProbabilityTheory.cond μ (C \ head)) :=
      cond_isProbabilityMeasure_of_finite htailPos htailFin
    letI : IsProbabilityMeasure (spatialPoissonCellLaw μ (C \ head)) := by
      unfold spatialPoissonCellLaw
      infer_instance
    have hmap :
        ((spatialPoissonCellLaw μ C).map (poissonOrderedConfigurationSplit head)).map
          (Prod.map id (poissonFinitePartitionSplit n tail)) =
          (ν 0).prod (Measure.pi fun i : Fin (n + 1) => ν i.succ) := by
      rw [hs, ← Measure.map_prod_map _ _ measurable_id ht, Measure.map_id, hr]
    change (spatialPoissonCellLaw μ C).map
      ((fun z => Fin.cons z.1 z.2) ∘ (Prod.map id (poissonFinitePartitionSplit n tail)) ∘
        poissonOrderedConfigurationSplit head) = Measure.pi ν
    rw [← Measure.map_map measurable_fin_cons
      ((measurable_id.prodMap ht).comp (poissonOrderedConfigurationSplit_measurable (hm 0))),
      ← Measure.map_map (measurable_id.prodMap ht) (poissonOrderedConfigurationSplit_measurable (hm 0)),
      hmap, measure_pi_fin_cons]

/-- Independent configurations in the positive atoms of a finite Boolean
spatial refinement, obtained from one ambient configuration. -/
theorem horizon_positive_atom_configurations {n : ℕ} (μ : Measure α) (U : Set α)
    (test : Fin n → Set α) (hU : MeasurableSet U) (hTest : ∀ i, MeasurableSet (test i))
    (hU₀ : μ U ≠ 0) (hUfin : μ U ≠ ∞) :
    ∃ (k : ℕ) (index : Fin (k + 1) ≃ {b : Fin n → Bool // μ (horizonBooleanAtom U test b) ≠ 0}),
      let cell := fun i => horizonBooleanAtom U test (index i).1
      (spatialPoissonCellLaw μ U).map (poissonFinitePartitionSplit k cell) =
        Measure.pi (fun i => spatialPoissonCellLaw μ (cell i)) := by
  classical
  let D := horizonPositiveRegion μ U test
  let B := {b : Fin n → Bool // μ (horizonBooleanAtom U test b) ≠ 0}
  have hUD : U =ᵐ[μ] D := horizonPositiveRegion_ae μ U test
  have hD₀ : μ D ≠ 0 := fun hz => hU₀ ((measure_congr hUD).trans hz)
  have hDfin : μ D ≠ ∞ := fun ht => hUfin ((measure_congr hUD).trans ht)
  have hD : MeasurableSet D := by
    change MeasurableSet (⋃ b : B, horizonBooleanAtom U test b.1)
    exact MeasurableSet.iUnion fun b : B => horizonBooleanAtom_measurable hU hTest b.1
  have hB : Nonempty B := by
    by_contra h
    haveI : IsEmpty B := not_nonempty_iff.mp h
    apply hD₀
    change μ (⋃ b : B, horizonBooleanAtom U test b.1) = 0
    simp
  let k := Fintype.card B - 1
  have hcard : Fintype.card B = k + 1 := by
    have hpos := Fintype.card_pos_iff.mpr hB
    dsimp [k]
    omega
  let index := (Fintype.equivFinOfCardEq hcard).symm
  let cell := fun i : Fin (k + 1) => horizonBooleanAtom U test (index i).1
  have hcover : D = ⋃ i, cell i := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm b, by simpa [cell] using hb⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index i, hi⟩
  refine ⟨k, index, ?_⟩
  change (spatialPoissonCellLaw μ U).map (poissonFinitePartitionSplit k cell) =
    Measure.pi (fun i => spatialPoissonCellLaw μ (cell i))
  rw [spatialPoissonCellLaw_ae_congr μ hUD]
  exact poissonFinitePartitionSplit_map k μ D cell hD hDfin
    (fun i => horizonBooleanAtom_measurable hU hTest (index i).1) (fun i => (index i).2)
    (fun i j hij => horizonBooleanAtom_pairwise U test
      (fun he => hij (index.injective (Subtype.ext he)))) hcover

/-- The ambient region can be the union of every test in a finite horizon.
Finite mass of the individual tests implies finite mass of this region. -/
theorem horizon_test_union_finite {n : ℕ} (μ : Measure α) (test : Fin n → Set α)
    (hTest : ∀ i, MeasurableSet (test i)) (hfin : ∀ i, μ (test i) ≠ ∞) :
    MeasurableSet (⋃ i, test i) ∧ μ (⋃ i, test i) ≠ ∞ := by
  refine ⟨MeasurableSet.iUnion hTest, ne_of_lt ((measure_iUnion_le _).trans_lt ?_)⟩
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (hfin i)

open Lean Elab Command in
run_cmd do
  for n in [``horizonBooleanAtom_measurable, ``horizonBooleanAtom_pairwise, ``horizonBooleanAtom_cover,
      ``horizonBooleanAtom_recovers_test, ``horizonPositiveRegion_ae,
      ``poissonFinitePartitionSplit_measurable, ``poissonFinitePartitionSplit_map,
      ``horizon_positive_atom_configurations, ``horizon_test_union_finite] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
