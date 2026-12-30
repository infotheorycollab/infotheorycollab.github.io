import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MarkovCapacity

/-! Alternating cylinders ending at time zero, and their relation
to the stationary window law after extension by one bit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory
noncomputable section

def altBit (b : Bool) : ℕ → Bool
  | 0 => b
  | j+1 => !(altBit b j)

lemma altBit_flip (b : Bool) (j : ℕ) : altBit (!b) j = !(altBit b j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [altBit,ih]

def altWord (b : Bool) (k : ℕ) : Words (k+1) := fun i => altBit b (k-i.val)

def altHistory (b : Bool) (k : ℕ) : Set Paths :=
  {x | ∀ j : ℕ, j ≤ k → x (-(j:ℤ)) = altBit b j}

lemma altHistory_meas (b : Bool) (k : ℕ) : MeasurableSet[historySigma 0] (altHistory b k) := by
  let A := {z : ℕ → Bool | ∀ j : ℕ, j ≤ k → z j = altBit b j}
  have ha : MeasurableSet A := by
    have he : A = ⋂ j : ℕ, ⋂ _ : j ≤ k, {z : ℕ → Bool | z j = altBit b j} := by
      ext z
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply j) (measurableSet_singleton _)
  refine ⟨A,ha,?_⟩
  ext x
  simp [A,altHistory]

lemma alt_cylinder (b : Bool) (k : ℕ) (a : ℤ) :
    readWindow (a-k) (k+1) ⁻¹' {altWord b k} =
      {x | ∀ j : ℕ, j ≤ k → x (a-j) = altBit b j} := by
  ext x
  change (readWindow (a-k) (k+1) x = altWord b k) ↔ _
  constructor
  · intro h j hj
    have he := congrFun h ⟨k-j,by omega⟩
    change x (a-k+↑(k-j:ℕ)) = altBit b (k-(k-j)) at he
    rwa [show a-k+↑(k-j:ℕ) = a-j by omega,show k-(k-j) = j by omega] at he
  intro h
  funext i
  change x (a-k+i.val) = altBit b (k-i.val)
  rw [show a-k+i.val = a-↑(k-i.val:ℕ) by omega]
  exact h _ (by omega)

lemma alt_extension (b : Bool) (k : ℕ) :
    readWindow (-(k:ℤ)) (k+2) ⁻¹' {altWord (!b) (k+1)} =
      altHistory b k ∩ {x | x 1 = !b} := by
  rw [show -(k:ℤ) = 1-↑(k+1:ℕ) by omega,alt_cylinder]
  ext x
  constructor
  · intro h
    refine ⟨?_,by simpa [altBit] using h 0 (by omega)⟩
    intro j hj
    have hh := h (j+1) (by omega)
    rw [show (1:ℤ)-↑(j+1:ℕ) = -↑j by omega,altBit,altBit_flip,Bool.not_not] at hh
    exact hh
  rintro ⟨h,hb⟩ j hj
  cases j with
  | zero => simpa [altBit] using (show x 1 = !b from hb)
  | succ j =>
    rw [show (1:ℤ)-↑(j+1:ℕ) = -↑j by omega,altBit,altBit_flip,Bool.not_not]
    exact h j (by omega)

lemma alt_mass {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) (b : Bool) (k : ℕ)
    (a : ℤ) : (windowLaw μ (k+1)).pmf (altWord b k) =
      (μ : Measure Paths).real (readWindow a (k+1) ⁻¹' {altWord b k}) := by
  unfold windowLaw Measure.real
  dsimp only
  rw [← Measure.map_apply (continuous_readWindow a _).measurable (measurableSet_singleton _),hs a (k+1)]

end
run_cmd do
  for result in #[``altBit_flip, ``altHistory_meas, ``alt_cylinder, ``alt_extension,
      ``alt_mass] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
