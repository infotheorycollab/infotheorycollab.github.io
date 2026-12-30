import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Blocks

/-! Repeat channels: each input letter is copied a random number of times,
independently, and the copies are concatenated without boundaries. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} {n k : ℕ}

/-- The output word when letter `x i` is emitted `m i` times, in order. -/
def copies (x : Fin n → α) (m : Fin n → ℕ) : List α :=
  (List.ofFn fun i => List.replicate (m i) (x i)).flatten

theorem copies_length (x : Fin n → α) (m : Fin n → ℕ) : (copies x m).length = ∑ i, m i := by
  simp [copies, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem copies_eq (x : Fin n → α) (m : Fin n → ℕ) :
    copies x m = (List.finRange n).flatMap fun i => List.replicate (m i) (x i) := by
  rw [copies, List.ofFn_eq_map, List.flatMap_def]

theorem copies_append {a b : ℕ} (x : Fin (a + b) → α) (m : Fin (a + b) → ℕ) :
    copies x m = copies (x ∘ Fin.castAdd b) (m ∘ Fin.castAdd b) ++
      copies (x ∘ Fin.natAdd a) (m ∘ Fin.natAdd a) := by
  simp only [copies, List.ofFn_add, List.flatten_append, Function.comp_def]
  rfl

/-- The noise law: i.i.d. copy counts. -/
def iid (ν : Measure ℕ) (n : ℕ) : Measure (Fin n → ℕ) := Measure.pi fun _ => ν

section laws
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (iid ν n) := by unfold iid; infer_instance

theorem iid_reindex (e : Fin k → Fin n) (he : Function.Injective e) :
    (iid ν n).map (fun t => t ∘ e) = iid ν k := by
  have h : iIndepFun (fun (i : Fin n) (t : Fin n → ℕ) => t i) (iid ν n) :=
    iIndepFun_pi (X := fun _ : Fin n => id) (μ := fun _ => ν) (fun _ => aemeasurable_id)
  have h' := h.precomp he
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (Measurable.of_discrete).aemeasurable)] at h'
  refine Eq.trans h' ?_
  unfold iid
  congr 1
  ext1 i
  exact (measurePreserving_eval (fun _ : Fin n => ν) (e i)).map_eq

/-- Splitting the noise into two independent blocks. -/
theorem iid_append (a b : ℕ) :
    ((iid ν a).prod (iid ν b)).map (fun p => Fin.append p.1 p.2) = iid ν (a + b) := by
  refine (Measure.ext_of_singleton fun t => ?_)
  rw [Measure.map_apply .of_discrete (.singleton _)]
  have : (fun p : (Fin a → ℕ) × (Fin b → ℕ) => Fin.append p.1 p.2) ⁻¹' {t} =
      {t ∘ Fin.castAdd b} ×ˢ {t ∘ Fin.natAdd a} := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
    constructor
    · rintro rfl
      constructor <;> ext i <;> simp
    · rintro ⟨rfl, rfl⟩
      exact Fin.append_castAdd_natAdd
  rw [this, Measure.prod_prod]
  unfold iid
  rw [Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, Fin.prod_univ_add]
  rfl

end laws
end InfoTheory.PaperProofs.QaryDeletion
end
