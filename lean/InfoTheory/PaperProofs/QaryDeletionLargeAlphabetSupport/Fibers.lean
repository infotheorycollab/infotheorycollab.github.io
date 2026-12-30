import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Poisson

/-! Cells grouped by input letter. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Cells carrying the letter `a`. -/
abbrev Fb (x : Fin n → α) (a : α) := {i : Fin n // x i = a}

/-- Counts split by letter. -/
def blk (x : Fin n → α) (m : Fin n → ℕ) (a : α) (i : Fb x a) : ℕ := m i

/-- Law of the counts in the cells of one letter. -/
def fib (ν : Measure ℕ) (x : Fin n → α) (a : α) : Measure (Fb x a → ℕ) := Measure.pi fun _ => ν

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

instance (x : Fin n → α) (a : α) : IsProbabilityMeasure (fib ν x a) := by
  unfold fib; infer_instance

theorem blk_law (x : Fin n → α) :
    (iid ν n).map (blk x) = Measure.pi fun a => fib ν x a := by
  refine Measure.ext_of_singleton fun g => ?_
  have h1 : blk x ⁻¹' {g} = {fun i => g (x i) ⟨i, rfl⟩} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; rfl
    · rintro rfl; ext a ⟨i, rfl⟩; rfl
  rw [Measure.map_apply .of_discrete (.singleton _), h1, iid, Measure.pi_singleton,
    Measure.pi_singleton]
  simp only [fib, Measure.pi_singleton]
  rw [← Fintype.prod_fiberwise x]
  refine Finset.prod_congr rfl fun a _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  rfl

theorem blk_prob (x : Fin n → α) (E : ∀ a, Set (Fb x a → ℕ)) :
    (iid ν n).real {m | ∀ a, blk x m a ∈ E a} = ∏ a, (fib ν x a).real (E a) := by
  have h : {m | ∀ a, blk x m a ∈ E a} = blk x ⁻¹' (Set.univ.pi E) := by ext m; simp
  rw [h, measureReal_def, ← Measure.map_apply .of_discrete (.of_discrete), blk_law,
    Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem indep_events {S T : Finset (Fin n)} (hST : Disjoint S T) {A B : Set (Fin n → ℕ)}
    (hA : ∀ m m' : Fin n → ℕ, (∀ i ∈ S, m i = m' i) → (m ∈ A ↔ m' ∈ A))
    (hB : ∀ m m' : Fin n → ℕ, (∀ i ∈ T, m i = m' i) → (m ∈ B ↔ m' ∈ B)) :
    (iid ν n).real (A ∩ B) = (iid ν n).real A * (iid ν n).real B := by
  have h : iIndepFun (fun (i : Fin n) (t : Fin n → ℕ) => t i) (iid ν n) :=
    iIndepFun_pi (X := fun _ : Fin n => id) (μ := fun _ => ν) (fun _ => aemeasurable_id)
  have h2 := h.indepFun_finset S T hST fun _ => .of_discrete
  have eA : A = (fun (t : Fin n → ℕ) (i : S) => t i) ⁻¹'
      ((fun (t : Fin n → ℕ) (i : S) => t i) '' A) := by
    ext m
    refine ⟨fun hm => ⟨m, hm, rfl⟩, ?_⟩
    rintro ⟨m', hm', he⟩
    exact (hA m' m fun i hi => congrFun he ⟨i, hi⟩).mp hm'
  have eB : B = (fun (t : Fin n → ℕ) (i : T) => t i) ⁻¹'
      ((fun (t : Fin n → ℕ) (i : T) => t i) '' B) := by
    ext m
    refine ⟨fun hm => ⟨m, hm, rfl⟩, ?_⟩
    rintro ⟨m', hm', he⟩
    exact (hB m' m fun i hi => congrFun he ⟨i, hi⟩).mp hm'
  have h3 := h2.measure_inter_preimage_eq_mul _ _
    (.of_discrete : MeasurableSet ((fun (t : Fin n → ℕ) (i : S) => t i) '' A))
    (.of_discrete : MeasurableSet ((fun (t : Fin n → ℕ) (i : T) => t i) '' B))
  rw [← eA, ← eB] at h3
  rw [measureReal_def, h3, ENNReal.toReal_mul]
  rfl

section single
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_one_iff (v : ι → ℕ) : ∑ i, v i = 1 ↔ ∃ i, v = Pi.single i 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at h
    refine ⟨i, ?_⟩
    have h2 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    rw [h] at h2
    have h3 : v i = 1 := by omega
    have h4 : ∑ j ∈ Finset.univ.erase i, v j = 0 := by omega
    ext j
    by_cases hj : j = i
    · subst hj; simp [h3]
    · rw [Pi.single_eq_of_ne hj]
      exact Finset.sum_eq_zero_iff.mp h4 j (by simp [hj])
  · rintro ⟨i, rfl⟩; simp

theorem single_prob (i : ι) : (Measure.pi fun _ : ι => ν).real {Pi.single i 1} =
    ν.real {1} * ν.real {0} ^ (Fintype.card ι - 1) := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.single_eq_same]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => ν.real {0}) fun j hj => by
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]; rfl]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- Law of the position of a unique copy, seen through a labelling `b` of the cells. -/
theorem single_label (b : ι → ℕ) (g : ℕ) :
    (Measure.pi fun _ : ι => ν).real {v | ∑ i, v i = 1 ∧ ∑ i, v i * b i = g} =
      (Finset.univ.filter fun i => b i = g).card *
        (ν.real {1} * ν.real {0} ^ (Fintype.card ι - 1)) := by
  have h : {v : ι → ℕ | ∑ i, v i = 1 ∧ ∑ i, v i * b i = g} =
      ↑((Finset.univ.filter fun i => b i = g).image fun i => (Pi.single i 1 : ι → ℕ)) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sum_one_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, h2⟩
      refine ⟨i, ?_, rfl⟩
      simpa [Pi.single_apply] using h2
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, by simpa [Pi.single_apply] using hi⟩
  rw [h, ← sum_measureReal_singleton, Finset.sum_image]
  · simp [single_prob]
  · intro i _ j _ hij
    by_contra hne
    have := congrFun hij i
    simp [Pi.single_apply, hne] at this

theorem single_total : (Measure.pi fun _ : ι => ν).real {v | ∑ i, v i = 1} =
    Fintype.card ι * (ν.real {1} * ν.real {0} ^ (Fintype.card ι - 1)) := by
  have h := single_label ν (fun _ : ι => 0) 0
  simpa using h

end single
end InfoTheory.PaperProofs.QaryDeletion
end
