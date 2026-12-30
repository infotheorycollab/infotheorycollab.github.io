import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectEvent

/-! Approximate Bernoulli hazards valid on arbitrary history events. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory MeasurableSpace Filter
noncomputable section

lemma history_mono {a b : ℤ} (h : a ≤ b) : historySigma a ≤ historySigma b := by
  apply comap_le_comap_of_eq_comp (fun z : ℕ → Bool => fun j : ℕ => z ((b-a).toNat+j))
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  funext x j
  simp only [Function.comp_apply]
  congr 1
  omega

lemma defect_past (a : ℤ) : MeasurableSet[historySigma (a+1)] (defectEvent a) := by
  let D := {x : ℕ → Bool | x 1 = false ∧ x 0 = false}
  have ha : MeasurableSet {z : ℕ → Bool | z 1 = false} :=
    (measurable_pi_apply _) (measurableSet_singleton _)
  have hb : MeasurableSet {z : ℕ → Bool | z 0 = false} :=
    (measurable_pi_apply _) (measurableSet_singleton _)
  have hd : MeasurableSet D := ha.inter hb
  refine ⟨D,hd,?_⟩
  ext x
  simp [D,defectEvent]

def contextMass (μ : ProbabilityMeasure Paths) (m : ℕ) :=
  (windowLaw μ (m+1)).pmf (altWord false m)

variable {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) {m : ℕ}
local notation "M" => (μ : Measure Paths)
local notation "d" => StationaryInput.bias (fromPaths μ hs)
local notation "q" => contextQ hs m
local notation "p" => contextMass μ m

lemma hazard_upper (hl : LegalPaths μ) (hm : MarkovOrder μ (m+1)) (ha : 0 < p)
    (a : ℤ) {P : Set Paths} (hp : MeasurableSet[historySigma a] P) :
    (M).real (P ∩ defectEvent a) ≤
      (M).real (P ∩ pastWord a (altWord false m))*q+(d-p*q) := by
  let A := pastWord a (altWord false m)
  have hm' : (M).real A = p := (stationary_word_mass hs (a-m) _).symm
  have hA : MeasurableSet[historySigma a] A := pastWord_meas _ _
  have he := pastWord_transition hs hm a (hp.inter hA) Set.inter_subset_right ha
  have hc := pastWord_transition hs hm a hA (Set.Subset.refl _) ha
  rw [hm'] at hc
  have ht := measureReal_inter_add_sdiff (μ := M) (s := defectEvent a)
    (history_le a _ hA)
  rw [Set.inter_comm,hc,defectEvent_mass hs hl] at ht
  have hu : P ∩ defectEvent a ⊆ P ∩ A ∩ defectEvent a ∪ (defectEvent a \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl ⟨⟨hz.1,h⟩,hz.2⟩
    exact Or.inr ⟨hz.2,h⟩
  refine (measureReal_mono (μ := M) hu).trans ((measureReal_union_le _ _).trans ?_)
  rw [he]
  exact add_le_add le_rfl (le_of_eq (by linarith only [ht]))

lemma paired_upper (hl : LegalPaths μ) (hm : MarkovOrder μ (m+1)) (ha : 0 < p)
    (a : ℤ) {P : Set Paths} (hp : MeasurableSet[historySigma a] P) :
    (M).real (P ∩ defectEvent a)+(M).real (P ∩ defectEvent (a+1)) ≤
      (M).real P*q+d*q+2*(d-p*q) := by
  let A := P ∩ pastWord a (altWord false m)
  let B := P ∩ pastWord (a+1) (altWord false m)
  have ht : MeasurableSet B := (history_le a _ hp).inter
    (history_le (a+1) _ (pastWord_meas _ _))
  have hx : A ∩ B ⊆ defectEvent a := fun _ h => ⟨pastWord_zero _ h.1.2,pastWord_zero _ h.2.2⟩
  have hu : A ∪ B ⊆ P := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hv : (M).real A + (M).real B ≤ (M).real P+d := by
    rw [← measureReal_union_add_inter (μ := M) (s := A) ht]
    exact add_le_add (measureReal_mono hu) ((measureReal_mono hx).trans_eq (defectEvent_mass hs hl a))
  have hq : 0 ≤ q := (historyRow hs (altWord false m)).nonneg false
  have hu' := mul_le_mul_of_nonneg_right hv hq
  unfold A B at hu'
  linarith only [hu',hazard_upper hs hl hm ha a hp,
    hazard_upper hs hl hm ha (a+1) (history_mono (by omega : a ≤ a+1) _ hp)]

end
run_cmd do
  for result in #[``history_mono, ``defect_past, ``hazard_upper, ``paired_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
