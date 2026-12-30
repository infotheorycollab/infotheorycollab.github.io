import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Channel

/-! Factoring the copy counts, and discarding input letters with no copies. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval
namespace InfoTheory.PaperProofs.QaryDeletion

variable {n : ℕ}

/-- Positions with a nonzero count. -/
def occupied (v : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0

/-- Increasing enumeration of the occupied positions. -/
def pick (v : Fin n → ℕ) : Fin (occupied v).card ↪o Fin n := (occupied v).orderEmbOfFin rfl

theorem pick_mem (v : Fin n → ℕ) (i) : v (pick v i) ≠ 0 := by
  have := (occupied v).orderEmbOfFin_mem rfl i
  simpa [occupied, pick] using this

theorem pick_list (v : Fin n → ℕ) :
    List.ofFn (pick v) = (List.finRange n).filter (fun i => v i ≠ 0) := by
  have h1 : (List.ofFn (pick v)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun i j h => (pick v).strictMono h
  have h2 : ((List.finRange n).filter (fun i => v i ≠ 0)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd (h.trans h') (lt_irrefl _)) h1 h2 ?_
  refine (List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).mpr fun i => ?_
  have hr : Set.range (pick v) = occupied v := Finset.range_orderEmbOfFin _ rfl
  rw [List.mem_ofFn]
  change i ∈ Set.range (pick v) ↔ _
  rw [hr]
  simp [occupied]

theorem flatMap_filter' {β γ : Type*} (l : List β) (f : β → List γ) (p : β → Bool)
    (h : ∀ a, p a = false → f a = []) : (l.filter p).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a
    · simp [List.filter_cons, ha, h a ha, ih]
    · simp [List.filter_cons, ha, ih]

variable {α : Type*}

theorem copies_pick (x : Fin n → α) (v m : Fin n → ℕ) (h : ∀ i, v i = 0 → m i = 0) :
    copies x m = copies (x ∘ pick v) (m ∘ pick v) := by
  rw [copies_eq, ← flatMap_filter' _ _ (fun i => decide (v i ≠ 0)) (fun i hi => by
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hi
    simp [h i hi]), ← pick_list, copies, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_def,
    List.map_map]
  rfl

theorem copies_one {k : ℕ} (y : Fin k → α) (m : Fin k → ℕ) (h : ∀ i, m i = 1) :
    copies y m = List.ofFn y := by
  rw [copies_eq, List.ofFn_eq_map, show (fun i => List.replicate (m i) (y i)) = fun i => [y i] by
    ext1 i; simp [h]]
  induction List.finRange k with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The i.i.d. law of coordinatewise functions of independent pairs. -/
theorem iid_map₂ {ν₁ ν₂ ν : Measure ℕ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure ν] (g : ℕ → ℕ → ℕ) (h : (ν₁.prod ν₂).map (fun p => g p.1 p.2) = ν) :
    ((iid ν₁ n).prod (iid ν₂ n)).map (fun z i => g (z.1 i) (z.2 i)) = iid ν n := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℕ ℕ (Fin n) (fun _ => ν₁)
    (fun _ => ν₂)).map_eq
  unfold iid
  rw [← h1, Measure.map_map .of_discrete .of_discrete]
  subst h
  rw [← Measure.pi_map_pi (fun _ => (Measurable.of_discrete).aemeasurable)]
  rfl

theorem iid_ae {ν : Measure ℕ} [IsProbabilityMeasure ν] {p : ℕ → Prop} (h : ∀ᵐ k ∂ν, p k) :
    ∀ᵐ t ∂(iid ν n), ∀ i, p (t i) :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae h

theorem pr_swap {Ω Ω' B : Type*} [Countable B] [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace Ω'] [Countable Ω'] [DiscreteMeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Measure Ω'} [IsProbabilityMeasure κ] (f : Ω × Ω' → B) (b : B) :
    pr (κ.prod μ) (fun z => f (z.2, z.1)) b = pr (μ.prod κ) f b := by
  rw [← Measure.prod_swap (μ := κ) (ν := μ), pr_map]
  rfl

section bern

/-- One copy with probability `p`, none otherwise. -/
def bern (p : I) : Measure ℕ := bernoulliMeasure 1 0 p

instance (p : I) : IsProbabilityMeasure (bern p) := by unfold bern; infer_instance

theorem bern_ae (p : I) : ∀ᵐ k ∂(bern p), k = 0 ∨ k = 1 := by
  rw [ae_iff_of_countable]
  intro k hk
  by_contra h
  push Not at h
  apply hk
  rw [bern, bernoulliMeasure_apply_of_notMem_of_notMem] <;> simp [h.1, h.2, eq_comm]

theorem bern_integrable (p : I) (f : ℕ → ℝ) : Integrable f (bern p) :=
  integrable_bernoulliMeasure _ _ _ _

theorem bern_integral (p : I) (f : ℕ → ℝ) :
    ∫ k, f k ∂(bern p) = p * f 1 + (1 - p) * f 0 := by
  rw [bern, integral_bernoulliMeasure]
  simp [smul_eq_mul]

theorem bern_mean (p : I) : mean (bern p) = p := by simp [mean, bern_integral]

theorem bern_real (p : I) (k : ℕ) :
    (bern p).real {k} = if k = 0 then 1 - (p:ℝ) else if k = 1 then (p:ℝ) else 0 := by
  rw [← integral_indicator_one (.singleton k), bern_integral]
  rcases k with _ | _ | k <;> simp [Set.indicator]

theorem measure_ext_real {ν₁ ν₂ : Measure ℕ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ k, ν₁.real {k} = ν₂.real {k}) : ν₁ = ν₂ := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [← ofReal_measureReal (measure_ne_top ν₁ _), h, ofReal_measureReal (measure_ne_top ν₂ _)]

theorem prod_map_real {ν₁ ν₂ : Measure ℕ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (g : ℕ → ℕ → ℕ) (k : ℕ) : ((ν₁.prod ν₂).map (fun p => g p.1 p.2)).real {k} =
      ∫ a, ν₂.real {b | g a b = k} ∂ν₁ := by
  have h1 := pr_map (μ := ν₁.prod ν₂) (fun p => g p.1 p.2) (fun x : ℕ => x) k
  have h2 := pr_mix (κ := ν₁) (μ := ν₂) g k
  exact h1.trans h2

theorem bern_mul (a p : I) :
    ((bern a).prod (bern p)).map (fun z => z.1 * z.2) = bern (a * p) := by
  refine measure_ext_real fun k => ?_
  rw [prod_map_real, bern_integral, bern_real]
  have e1 : {b | 1 * b = k} = {k} := by ext; simp
  rw [e1, bern_real]
  rcases k with _ | _ | k
  · simp; ring
  · simp
  · simp

end bern
end InfoTheory.PaperProofs.QaryDeletion
end
