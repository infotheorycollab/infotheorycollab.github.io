import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AmbientPoissonSplit
import Mathlib.Data.Finset.Sort
import Lean.Util.CollectAxioms

/-! Ordered restriction of a finite Poisson configuration to a set and its complement. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Enumerate the marked coordinates in their original order. -/
def markedPositionIndex {n : ℕ} (u : Set (Fin n)) : Fin u.ncard ≃ u := by
  classical
  let hu : u.Finite := toFinite u
  let e := hu.toFinset.orderIsoOfFin (Set.ncard_eq_toFinset_card u hu).symm
  exact e.toEquiv.trans (Equiv.subtypeEquivRight (fun i => hu.mem_toFinset))

/-- The two ordered lists of positions selected by a fixed pattern. -/
def splitPositions {n : ℕ} (u : Set (Fin n)) (x : Fin n → α) :
    (Fin u.ncard → α) × (Fin (uᶜ : Set (Fin n)).ncard → α) :=
  (fun i => x (markedPositionIndex u i), fun i => x (markedPositionIndex uᶜ i))

theorem splitPositions_measurable {n : ℕ} (u : Set (Fin n)) :
    Measurable (splitPositions (α := α) u) :=
  (measurable_pi_iff.mpr (fun i => measurable_pi_apply (markedPositionIndex u i).1)).prodMk
    (measurable_pi_iff.mpr (fun i => measurable_pi_apply (markedPositionIndex uᶜ i).1))

private theorem pattern_measurable {n : ℕ} {P : Set α} (hP : MeasurableSet P) :
    Measurable (poissonPositionMarks (n := n) P) :=
  MeasurableEquiv.setOfPred.measurable.comp
    (measurable_pi_iff.mpr (fun i => hP.mem.comp (measurable_pi_apply i)))

/-- On each fixed mark pattern, the retained and rejected positions, in
their original order, are two independent i.i.d. samples with the two
normalized restrictions as their one-point laws. -/
theorem iid_splitPositions_given_pattern (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Set α} (hP : MeasurableSet P) (n : ℕ) (u : Set (Fin n)) :
    (ProbabilityTheory.cond (Measure.pi (fun _ : Fin n => ν)) ((poissonPositionMarks P) ⁻¹' {u})).map
      (splitPositions u) =
      (Measure.pi (fun _ : Fin u.ncard => ProbabilityTheory.cond ν P)).prod
        (Measure.pi (fun _ : Fin (uᶜ : Set (Fin n)).ncard => ProbabilityTheory.cond ν Pᶜ)) := by
  classical
  let μ := fun i : Fin n => ProbabilityTheory.cond ν (if i ∈ u then P else Pᶜ)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) (fun i => i ∈ u)
  let left := MeasurableEquiv.piCongrLeft (fun _ : Fin u.ncard => α) (markedPositionIndex u).symm
  let right := MeasurableEquiv.piCongrLeft (fun _ : Fin (uᶜ : Set (Fin n)).ncard => α)
    (markedPositionIndex uᶜ).symm
  have hsplit : (Measure.pi μ).map split =
      (Measure.pi (fun _ : u => ProbabilityTheory.cond ν P)).prod
        (Measure.pi (fun _ : (uᶜ : Set (Fin n)) => ProbabilityTheory.cond ν Pᶜ)) := by
    have hL : (fun i : u => μ i) = fun _ => ProbabilityTheory.cond ν P := by
      funext i
      simp [μ, i.property]
    have hR : (fun i : (uᶜ : Set (Fin n)) => μ i) = fun _ => ProbabilityTheory.cond ν Pᶜ := by
      funext i
      simp [μ, show (i : Fin n) ∉ u from i.property]
    rw [← hL, ← hR]
    exact (measurePreserving_piEquivPiSubtypeProd μ (fun i : Fin n => i ∈ u)).map_eq
  have hleft := (measurePreserving_piCongrLeft
    (fun _ : Fin u.ncard => ProbabilityTheory.cond ν P) (markedPositionIndex u).symm).map_eq
  have hright := (measurePreserving_piCongrLeft
    (fun _ : Fin (uᶜ : Set (Fin n)).ncard => ProbabilityTheory.cond ν Pᶜ)
    (markedPositionIndex uᶜ).symm).map_eq
  have he : splitPositions (α := α) u = (Prod.map left right) ∘ split := by
    funext x
    ext i <;>
      simp [splitPositions, left, right, split, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast]
  rw [iid_positions_given_split_marks ν hP n u]
  change (Measure.pi μ).map (splitPositions u) = _
  rw [he, ← Measure.map_map (left.measurable.prodMap right.measurable) split.measurable,
    hsplit, ← Measure.map_prod_map _ _ left.measurable right.measurable]
  exact congrArg₂ Measure.prod hleft hright

private theorem markedConfiguration_mk_measurable (n : ℕ) :
    Measurable (Sigma.mk (β := fun j : ℕ => Fin j → α) n) := by
  intro B hB
  exact (MeasurableSpace.measurableSet_iInf.mp hB) n

/-- Reinsert the lengths of the two samples in their configuration records. -/
def configurationPairWithCounts (k l : ℕ) :
    ((Fin k → α) × (Fin l → α)) → (PoissonCellConfiguration α × PoissonCellConfiguration α) :=
  Prod.map (Sigma.mk (β := fun n : ℕ => Fin n → α) k)
    (Sigma.mk (β := fun n : ℕ => Fin n → α) l)

theorem configurationPairWithCounts_measurable (k l : ℕ) :
    Measurable (configurationPairWithCounts (α := α) k l) :=
  (markedConfiguration_mk_measurable k).prodMap (markedConfiguration_mk_measurable l)

/-- Restrict the actual configuration, preserving the relative order in
both subconfigurations. -/
def poissonOrderedConfigurationSplit (P : Set α) (z : PoissonCellConfiguration α) :
    PoissonCellConfiguration α × PoissonCellConfiguration α :=
  let u := poissonPositionMarks P z.2
  configurationPairWithCounts u.ncard (uᶜ : Set (Fin z.1)).ncard (splitPositions u z.2)

private theorem measurable_by_countable_cases {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {tag : Ω → γ} (htag : Measurable tag) (f : γ → Ω → β)
    (hf : ∀ j, Measurable (f j)) : Measurable (fun ω => f (tag ω) ω) := by
  intro B hB
  have he : (fun ω => f (tag ω) ω) ⁻¹' B =
      ⋃ j, (tag ⁻¹' {j}) ∩ (f j ⁻¹' B) := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.2 ⟨tag ω, ⟨by simp, h⟩⟩
    · intro h
      obtain ⟨j, hj, hB'⟩ := mem_iUnion.1 h
      have heq : tag ω = j := hj
      simpa only [mem_preimage, heq] using hB'
  rw [he]
  exact MeasurableSet.iUnion (fun j => (htag (measurableSet_singleton _)).inter (hf j hB))

theorem poissonOrderedConfigurationSplit_measurable {P : Set α} (hP : MeasurableSet P) :
    Measurable (poissonOrderedConfigurationSplit P) := by
  classical
  intro B hB
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have h : Measurable (fun x : Fin n → α =>
      configurationPairWithCounts (poissonPositionMarks P x).ncard
        ((poissonPositionMarks P x)ᶜ : Set (Fin n)).ncard (splitPositions (poissonPositionMarks P x) x)) :=
    measurable_by_countable_cases (pattern_measurable hP)
      (fun u => configurationPairWithCounts u.ncard (uᶜ : Set (Fin n)).ncard ∘ splitPositions u)
      (fun u => (configurationPairWithCounts_measurable _ _).comp (splitPositions_measurable u))
  exact h hB

theorem poissonOrderedConfigurationSplit_counts (P : Set α) (z : PoissonCellConfiguration α) :
    ((poissonOrderedConfigurationSplit P z).1.1, (poissonOrderedConfigurationSplit P z).2.1) =
      poissonConfigurationSplitCount P z := by
  apply Prod.ext
  · rfl
  · exact (poissonConfigurationSplitCount_snd P z).symm

private def splitPositionLaw (ν₀ ν₁ : Measure α) (q : ℕ × ℕ) :
    Measure (PoissonCellConfiguration α × PoissonCellConfiguration α) :=
  ((Measure.pi (fun _ : Fin q.1 => ν₀)).map (Sigma.mk q.1)).prod
    ((Measure.pi (fun _ : Fin q.2 => ν₁)).map (Sigma.mk q.2))

private def configurationPairCounts (z : PoissonCellConfiguration α × PoissonCellConfiguration α) :
    ℕ × ℕ := (z.1.1, z.2.1)

private theorem configurationPairCounts_measurable : Measurable (configurationPairCounts (α := α)) :=
  (measurable_configuration_count.comp measurable_fst).prodMk
    (measurable_configuration_count.comp measurable_snd)

private theorem splitPositionLaw_map_counts (ν₀ ν₁ : Measure α)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (q : ℕ × ℕ) :
    (splitPositionLaw ν₀ ν₁ q).map configurationPairCounts = Measure.dirac q := by
  rw [splitPositionLaw, Measure.map_prod_map _ _ (markedConfiguration_mk_measurable q.1)
    (markedConfiguration_mk_measurable q.2),
    Measure.map_map configurationPairCounts_measurable
      ((markedConfiguration_mk_measurable q.1).prodMap (markedConfiguration_mk_measurable q.2))]
  change ((Measure.pi (fun _ : Fin q.1 => ν₀)).prod (Measure.pi (fun _ : Fin q.2 => ν₁))).map
    (fun _ => q) = _
  rw [Measure.map_const, measure_univ, one_smul]

private theorem iid_splitConfiguration_mixture (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Set α} (hP : MeasurableSet P) (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    μ.map (fun x : Fin n → α => poissonOrderedConfigurationSplit P ⟨n, x⟩) =
      Measure.sum (fun u : Set (Fin n) => (μ ((poissonPositionMarks P) ⁻¹' {u})) •
        splitPositionLaw (ProbabilityTheory.cond ν P) (ProbabilityTheory.cond ν Pᶜ)
          (u.ncard, (uᶜ : Set (Fin n)).ncard)) := by
  classical
  let μ := Measure.pi (fun _ : Fin n => ν)
  let F := fun x : Fin n → α => poissonOrderedConfigurationSplit P ⟨n, x⟩
  let fiber := fun u : Set (Fin n) => (poissonPositionMarks P) ⁻¹' {u}
  let L := splitPositionLaw (ProbabilityTheory.cond ν P) (ProbabilityTheory.cond ν Pᶜ)
  change μ.map F = Measure.sum (fun u : Set (Fin n) => μ (fiber u) • L (u.ncard, (uᶜ : Set (Fin n)).ncard))
  have hF : Measurable F :=
    (poissonOrderedConfigurationSplit_measurable hP).comp (markedConfiguration_mk_measurable n)
  have hE (u) : MeasurableSet (fiber u) := pattern_measurable hP (measurableSet_singleton _)
  ext B hB
  rw [Measure.map_apply hF hB, Measure.sum_apply _ hB]
  have hu : (⋃ u : Set (Fin n), fiber u ∩ F ⁻¹' B) = F ⁻¹' B := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := mem_iUnion.1 hx
      exact hu.2
    · intro hx
      exact mem_iUnion.2 ⟨poissonPositionMarks P x, by exact ⟨rfl, hx⟩⟩
  have hd : Pairwise (Disjoint on (fun u : Set (Fin n) => fiber u ∩ F ⁻¹' B)) := by
    intro u v huv
    apply disjoint_left.2
    intro x hu hv
    have he₁ : poissonPositionMarks P x = u := hu.1
    have he₂ : poissonPositionMarks P x = v := hv.1
    exact huv (he₁.symm.trans he₂)
  rw [← hu, measure_iUnion hd (fun u => (hE u).inter (hF hB))]
  apply tsum_congr
  intro u
  let E := configurationPairWithCounts (α := α) u.ncard (uᶜ : Set (Fin n)).ncard ∘ splitPositions u
  have hEm : Measurable E :=
    (configurationPairWithCounts_measurable _ _).comp (splitPositions_measurable u)
  have he : fiber u ∩ F ⁻¹' B = fiber u ∩ E ⁻¹' B := by
    ext x
    change (x ∈ fiber u ∧ F x ∈ B) ↔ (x ∈ fiber u ∧ E x ∈ B)
    apply and_congr_right
    intro hx
    have hx' : poissonPositionMarks P x = u := hx
    have hsplit : F x = E x := congrArg (fun v : Set (Fin n) =>
      configurationPairWithCounts v.ncard (vᶜ : Set (Fin n)).ncard (splitPositions v x)) hx'
    rw [hsplit]
  have hmap : (ProbabilityTheory.cond μ (fiber u)).map E =
      L (u.ncard, (uᶜ : Set (Fin n)).ncard) := by
    change (ProbabilityTheory.cond μ (fiber u)).map
      (configurationPairWithCounts _ _ ∘ splitPositions u) = _
    rw [← Measure.map_map (configurationPairWithCounts_measurable _ _) (splitPositions_measurable u),
      iid_splitPositions_given_pattern ν hP n u]
    exact (Measure.map_prod_map _ _ (markedConfiguration_mk_measurable _)
      (markedConfiguration_mk_measurable _)).symm
  rw [he, ← cond_mul_eq_inter (hE u) (E ⁻¹' B) μ, ← Measure.map_apply hEm hB, hmap,
    smul_apply, smul_eq_mul, mul_comm]

private theorem poisson_splitConfiguration_mixture (ν : Measure α) [IsProbabilityMeasure ν]
    (r : ℝ≥0) {P : Set α} (hP : MeasurableSet P) :
    (poissonConfigurationLaw r ν).map (poissonOrderedConfigurationSplit P) =
      Measure.sum (fun u : Σ n : ℕ, Set (Fin n) =>
        (poissonMeasure r {u.1} * (Measure.pi (fun _ : Fin u.1 => ν))
          ((poissonPositionMarks P) ⁻¹' {u.2})) •
        splitPositionLaw (ProbabilityTheory.cond ν P) (ProbabilityTheory.cond ν Pᶜ)
          (u.2.ncard, (u.2ᶜ : Set (Fin u.1)).ncard)) := by
  have hf := poissonOrderedConfigurationSplit_measurable hP
  rw [poissonConfigurationLaw, Measure.map_sum hf.aemeasurable]
  ext B hB
  simp only [Measure.sum_apply _ hB]
  rw [tsum_sigma']
  apply tsum_congr
  intro n
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_map hf (markedConfiguration_mk_measurable n)]
  change (poissonMeasure r {n} • ((Measure.pi (fun _ : Fin n => ν)).map
    (fun x => poissonOrderedConfigurationSplit P ⟨n, x⟩))) B = _
  rw [iid_splitConfiguration_mixture ν hP n]
  simp only [smul_apply, smul_eq_mul, Measure.sum_apply _ hB, ← ENNReal.tsum_mul_left, mul_assoc]

/-- A mixture of distinct count slices is determined by the count pushforward
and the normalized law on each slice. -/
private theorem mixture_eq_sum_count {X J K : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] {count : X → J} (hc : Measurable count)
    (g : K → J) (w : K → ℝ≥0∞) (L : J → Measure X)
    (hL : ∀ j, (L j).map count = Measure.dirac j) {M : Measure X}
    (hM : M = Measure.sum (fun k => w k • L (g k))) :
    M = Measure.sum (fun j => M.map count {j} • L j) := by
  classical
  have hmap : M.map count = Measure.sum (fun k => w k • Measure.dirac (g k)) := by
    rw [hM, Measure.map_sum hc.aemeasurable]
    simp_rw [Measure.map_smul _ hc.aemeasurable, hL]
  have hmass (j : J) : M.map count {j} = ∑' k : g ⁻¹' {j}, w k := by
    rw [hmap, Measure.sum_apply _ (measurableSet_singleton _), tsum_subtype]
    apply tsum_congr
    intro k
    by_cases he : g k = j <;>
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator, he]
  ext B hB
  calc
    M B = ∑' k, w k * L (g k) B := by
      rw [hM, Measure.sum_apply _ hB]
      simp only [smul_apply, smul_eq_mul]
    _ = ∑' j, (∑' k : g ⁻¹' {j}, w k * L (g k) B) := (tsum_fiberwise _ g).symm
    _ = ∑' j, M.map count {j} * L j B := by
      apply tsum_congr
      intro j
      have he (k : g ⁻¹' {j}) : g k = j := k.2
      simp only [he, ENNReal.tsum_mul_right, hmass]
    _ = _ := by simp only [Measure.sum_apply _ hB, smul_apply, smul_eq_mul]

/-- The product of two Poisson configuration laws is the mixture of the
ordered i.i.d. pair laws with weights given by the independent counts. -/
private theorem poissonConfigurationLaw_prod_mixture (ν₀ ν₁ : Measure α)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (r₀ r₁ : ℝ≥0) :
    (poissonConfigurationLaw r₀ ν₀).prod (poissonConfigurationLaw r₁ ν₁) =
      Measure.sum (fun q : ℕ × ℕ => ((poissonMeasure r₀).prod (poissonMeasure r₁)) {q} •
        splitPositionLaw ν₀ ν₁ q) := by
  rw [poissonConfigurationLaw, poissonConfigurationLaw, Measure.prod_sum]
  congr 1
  funext q
  have he : ({q} : Set (ℕ × ℕ)) = {q.1} ×ˢ {q.2} := by ext x; simp [Prod.ext_iff]
  rw [he, Measure.prod_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  <;> rfl

/-- The actual ordered restriction is the product Poisson configuration law
when the split counts have the indicated independent Poisson laws. -/
theorem poisson_ordered_split_map_of_counts (ν : Measure α) [IsProbabilityMeasure ν] (r r₀ r₁ : ℝ≥0)
    {P : Set α} (hP : MeasurableSet P) (h₀ : ν P ≠ 0) (h₁ : ν Pᶜ ≠ 0)
    (hcount : (poissonConfigurationLaw r ν).map (poissonConfigurationSplitCount P) =
      (poissonMeasure r₀).prod (poissonMeasure r₁)) :
    (poissonConfigurationLaw r ν).map (poissonOrderedConfigurationSplit P) =
      (poissonConfigurationLaw r₀ (ProbabilityTheory.cond ν P)).prod
        (poissonConfigurationLaw r₁ (ProbabilityTheory.cond ν Pᶜ)) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond ν P) := cond_isProbabilityMeasure h₀
  letI : IsProbabilityMeasure (ProbabilityTheory.cond ν Pᶜ) := cond_isProbabilityMeasure h₁
  let M := (poissonConfigurationLaw r ν).map (poissonOrderedConfigurationSplit P)
  have hm : M.map configurationPairCounts = (poissonMeasure r₀).prod (poissonMeasure r₁) := by
    dsimp only [M]
    rw [Measure.map_map configurationPairCounts_measurable (poissonOrderedConfigurationSplit_measurable hP)]
    have he : configurationPairCounts ∘ poissonOrderedConfigurationSplit P =
        poissonConfigurationSplitCount P := funext (poissonOrderedConfigurationSplit_counts P)
    rw [he, hcount]
  have hs := mixture_eq_sum_count configurationPairCounts_measurable
    (fun u : Σ n : ℕ, Set (Fin n) => (u.2.ncard, (u.2ᶜ : Set (Fin u.1)).ncard))
    (fun u => poissonMeasure r {u.1} * (Measure.pi (fun _ : Fin u.1 => ν))
      ((poissonPositionMarks P) ⁻¹' {u.2}))
    (splitPositionLaw (ProbabilityTheory.cond ν P) (ProbabilityTheory.cond ν Pᶜ))
    (splitPositionLaw_map_counts _ _) (poisson_splitConfiguration_mixture ν r hP)
  change M = Measure.sum (fun q => M.map configurationPairCounts {q} •
    splitPositionLaw (ProbabilityTheory.cond ν P) (ProbabilityTheory.cond ν Pᶜ) q) at hs
  change M = _
  rw [hs, hm, ← poissonConfigurationLaw_prod_mixture]

/-- Measurable restriction of a spatial Poisson cell to the inspected piece
and its remainder preserves the original order within each piece and gives
independent spatial Poisson configurations. Both piece masses are positive. -/
theorem spatial_poisson_ordered_split_map (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hCfin : μ C ≠ ∞) (hP₀ : μ P ≠ 0) (hR₀ : μ (C \ P) ≠ 0) :
    (spatialPoissonCellLaw μ C).map (poissonOrderedConfigurationSplit P) =
      (spatialPoissonCellLaw μ P).prod (spatialPoissonCellLaw μ (C \ P)) := by
  have hC₀ : μ C ≠ 0 := fun h => hP₀ (measure_mono_null hPC h)
  let ν := ProbabilityTheory.cond μ C
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hC₀ hCfin
  have hp : ν P ≠ 0 := by
    change ProbabilityTheory.cond μ C P ≠ 0
    rw [cond_apply hC, inter_eq_right.mpr hPC]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hCfin) hP₀
  have hr : ν Pᶜ ≠ 0 := by
    change ProbabilityTheory.cond μ C Pᶜ ≠ 0
    rw [cond_apply hC]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hCfin) hR₀
  have hcondP : ProbabilityTheory.cond ν P = ProbabilityTheory.cond μ P :=
    (cond_cond_eq_cond_inter' hC hP hCfin).trans (by rw [inter_eq_right.mpr hPC])
  have hcondR : ProbabilityTheory.cond ν Pᶜ = ProbabilityTheory.cond μ (C \ P) :=
    cond_cond_eq_cond_inter' hC hP.compl hCfin
  have hcount := spatial_poisson_configuration_split_count_map μ hC hP hPC hC₀ hCfin
  have he := poisson_ordered_split_map_of_counts ν (μ C).toNNReal (μ P).toNNReal
    (μ (C \ P)).toNNReal hP hp hr hcount
  rw [hcondP, hcondR] at he
  exact he

open Lean Elab Command in
run_cmd do
  for n in [``splitPositions_measurable, ``iid_splitPositions_given_pattern,
      ``configurationPairWithCounts_measurable, ``poissonOrderedConfigurationSplit_measurable,
      ``poissonOrderedConfigurationSplit_counts, ``poisson_ordered_split_map_of_counts,
      ``spatial_poisson_ordered_split_map] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
