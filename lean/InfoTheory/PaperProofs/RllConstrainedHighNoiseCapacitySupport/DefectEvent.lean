import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PastWord

/-! The actual two-sided defect indicator and its context probability. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

variable {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) {m : ℕ}

def defectEvent (a : ℤ) := {z : Paths | z a = false ∧ z (a+1) = false}

lemma defectEvent_meas (a : ℤ) : MeasurableSet (defectEvent a) :=
  by
    have ha : MeasurableSet {z : Paths | z a = false} :=
      (measurable_pi_apply _) (measurableSet_singleton _)
    have hb : MeasurableSet {z : Paths | z (a+1) = false} :=
      (measurable_pi_apply _) (measurableSet_singleton _)
    exact ha.inter hb

lemma defectEvent_mass (hl : LegalPaths μ) (a : ℤ) :
    (μ : Measure Paths).real (defectEvent a) = (fromPaths μ hs).bias := by
  let z : Words 2 := fun _ => false
  have he : defectEvent a = readWindow a 2 ⁻¹' {z} := by
    ext x
    change x a = false ∧ x (a+1) = false ↔ readWindow a 2 x = z
    constructor
    · rintro ⟨ha,hb⟩
      funext j
      fin_cases j <;> simp [z,readWindow,ha,hb]
    intro hx
    exact ⟨by simpa [z,readWindow] using congrFun hx 0,
      by simpa [z,readWindow] using congrFun hx 1⟩
  rw [he,← stationary_word_mass hs,← defect_probability (fromPaths_legal _ _ hl)]
  have hf (x : Words 2) : (bitAt 0 x = false ∧ bitAt 1 x = false) ↔ x = z := by
    constructor
    · intro hx
      funext j
      simp [bitAt] at hx
      fin_cases j
      · exact hx.1
      exact hx.2
    intro h
    simp [h,z,bitAt]
  simp [defectProbability,av,hf,fromPaths]

lemma pastWord_zero (a : ℤ) {x : Paths} (hx : x ∈ pastWord a (altWord false m)) : x a = false := by
  have hh := congrFun (show readWindow (a-m) (m+1) x = altWord false m from hx) (Fin.last m)
  simpa [readWindow,altWord,altBit] using hh

lemma pastWord_transition (hm : MarkovOrder μ (m+1)) (a : ℤ)
    {P : Set Paths} (hp : MeasurableSet[historySigma a] P)
    (hsP : P ⊆ pastWord a (altWord false m)) (ha : 0 < (windowLaw μ (m+1)).pmf (altWord false m)) :
    (μ : Measure Paths).real (P ∩ defectEvent a) = (μ : Measure Paths).real P * contextQ hs m := by
  have hw : 0 < (μ : Measure Paths).real (pastWord a (altWord false m)) := by
    rwa [stationary_word_mass hs (a-m)] at ha
  obtain ⟨x,hx,_⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show (μ : Measure Paths) (pastWord a (altWord false m)) ≠ 0 by
      intro hz
      simp [Measure.real,hz] at hw) (Eventually.of_forall fun _ => True.intro)
  have he : P ∩ defectEvent a = P ∩ {z : Paths | z (a+1) = false} := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,pastWord_zero a (hsP h.1),h.2⟩⟩
  rw [he,pastWord_step hm _ _ _ hp hsP hx]
  congr 1
  apply mul_left_cancel₀ ha.ne'
  unfold contextQ
  rw [historyRow_mass hs,stationary_word_mass hs (a-m),stationary_word_mass hs (a-m),
    pastWord_snoc,pastWord_step hm _ _ _ (pastWord_meas a _) (Set.Subset.refl _) hx]
  rfl

end
run_cmd do
  for result in #[``defectEvent_meas, ``defectEvent_mass, ``pastWord_zero, ``pastWord_transition] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
