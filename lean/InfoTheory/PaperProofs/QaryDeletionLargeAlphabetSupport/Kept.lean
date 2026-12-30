import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Flags

/-! The kept-letter output of a repeat channel: upper and lower comparison. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval
namespace InfoTheory.PaperProofs.QaryDeletion

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- Probability that a letter is copied at least once. -/
def occ (ν : Measure ℕ) [IsProbabilityMeasure ν] : I :=
  ⟨ν.real {0}ᶜ, measureReal_nonneg, measureReal_le_one⟩

theorem occ_eq : (occ ν : ℝ) = 1 - ν.real {0} := by
  simp [occ, probReal_compl_eq_one_sub (MeasurableSet.singleton 0)]

theorem min_map : ν.map (fun k => min k 1) = bern (occ ν) := by
  haveI := map_prob ν (fun k => min k 1)
  refine measure_ext_real fun k => ?_
  rw [measureReal_def, Measure.map_apply .of_discrete (.singleton _), bern_real, ← measureReal_def]
  rcases k with _ | _ | k
  · have : (fun k => min k 1) ⁻¹' {0} = ({0} : Set ℕ) := by ext a; simp
    rw [this]; simp [occ_eq]
  · have : (fun k => min k 1) ⁻¹' {1} = ({0}ᶜ : Set ℕ) := by ext a; simp; omega
    rw [this]; simp [occ]
  · have : (fun k => min k 1) ⁻¹' {k + 1 + 1} = (∅ : Set ℕ) := by ext a; simp; omega
    rw [this]; simp

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {n : ℕ}

theorem kept_law (x : Fin n → α) (c : List α) :
    pr (iid ν n) (fun m => copies x (fun i => min (m i) 1)) c =
      pr (iid (bern (occ ν)) n) (copies x) c := by
  have h : (iid ν n).map (fun m i => min (m i) 1) = iid (bern (occ ν)) n := by
    unfold iid
    haveI : ∀ i : Fin n, SigmaFinite (ν.map fun k => min k 1) := fun _ => by
      haveI := map_prob ν (fun k => min k 1); infer_instance
    have e := Measure.pi_map_pi (μ := fun _ : Fin n => ν) (f := fun _ k => min k 1)
      (fun _ => (Measurable.of_discrete).aemeasurable)
    rw [e, min_map]
  rw [← h, pr_map]

theorem count_flags_mean (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) :
    ∫ m, ((flags m).count true : ℝ) ∂(iid ν n) = n * (mean ν - occ ν) := by
  have e (k : ℕ) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - Set.indicator {0}ᶜ 1 k := by
    rcases k with _ | k <;> simp [Set.indicator]
  have h1 : Integrable (fun k : ℕ => Set.indicator ({0}ᶜ) (1 : ℕ → ℝ) k) ν :=
    (integrable_const (1:ℝ)).mono' .of_discrete (.of_forall fun k => by
      rcases k with _ | k <;> simp [Set.indicator])
  have hi : Integrable (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) ν := by
    simp_rw [e]; exact hν.sub h1
  have hc (i : Fin n) : ∫ m : Fin n → ℕ, ((m i - 1 : ℕ) : ℝ) ∂(iid ν n) = mean ν - occ ν := by
    have h := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
    have h2 : ∫ k, ((k - 1 : ℕ) : ℝ) ∂ν = mean ν - occ ν := by
      simp_rw [e]
      rw [integral_sub hν h1, integral_indicator_one .of_discrete]
      rfl
    rw [← h2]
    nth_rw 2 [← h]
    rw [integral_map .of_discrete .of_discrete]
    rfl
  simp_rw [flags_count]
  push_cast
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
      (fun m : Fin n → ℕ => ((m i - 1 : ℕ) : ℝ)) (iid ν n) := fun i _ =>
    (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ hs]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Keeping one copy per nonempty cell gains at most the entropy of the continuation flags. -/
theorem info_kept_le (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (h0 : 0 < (occ ν : ℝ))
    (h1 : (occ ν : ℝ) < mean ν) (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    info P (iid (bern (occ ν)) n) copies ≤
      info P (iid ν n) copies + n * mean ν * hb (1 - occ ν / mean ν) := by
  have hm : 0 < mean ν := h0.trans h1
  have hpair : ∀ x : Fin n → α, FinEnt (iid ν n) (fun m => (copies x m, flags m)) := fun x => by
    have hf : FinEnt (iid ν n) flags := finEnt_words (by
      simpa only [flags_length] using total_integrable hν n)
    exact (ent_pair_le (finEnt_copies hν x) hf).1
  have hlen : ∫ z : (Fin n → α) × (Fin n → ℕ), ((copies z.1 z.2).length : ℝ) ∂(P.prod (iid ν n)) =
      n * mean ν := by
    simp only [copies_length]
    rw [← total_mean hν n]
    simpa using integral_fun_snd (μ := P) (ν := iid ν n)
      (fun t : Fin n → ℕ => ((∑ i, t i : ℕ) : ℝ))
  have hcnt : ∫ z : (Fin n → α) × (Fin n → ℕ), ((flags z.2).count true : ℝ) ∂(P.prod (iid ν n)) =
      n * (mean ν - occ ν) := by
    rw [← count_flags_mean hν]
    simpa using integral_fun_snd (μ := P) (ν := iid ν n)
      (fun t : Fin n → ℕ => ((flags t).count true : ℝ))
  have hb := flag_bound (μ := P.prod (iid ν n)) (Y := fun z => copies z.1 z.2)
    (Z := fun z => flags z.2) (finEnt_mix (finEnt_copies hν)).2
    (fun z => by simp only [flags_length, copies_length]) (out_integrable hν P)
    (θ := 1 - occ ν / mean ν) (by rw [sub_pos, div_lt_one hm]; exact h1)
    (by have := div_pos h0 hm; linarith) (by
      rw [hlen, hcnt]
      refine le_of_eq (congrArg (· * _) ?_)
      field_simp)
  rw [hlen] at hb
  have hr := info_refine (P := P) (μ := iid ν n) (f := copies)
    (h := fun x m => (copies x m, flags m)) hpair Prod.fst (fun _ _ => rfl) hb
  have hk := info_comp_le (P := P) (μ := iid ν n) (f := fun x m => (copies x m, flags m))
    (finEnt_mix hpair).2 keep
  simp only [keep_copies] at hk
  have hq := info_law (P := P) (f := fun (x : Fin n → α) (m : Fin n → ℕ) =>
    copies x (fun i => min (m i) 1)) (g := copies) (μ := iid ν n)
    (μ₂ := iid (bern (occ ν)) n) kept_law
  rw [← hq]
  exact hk.trans hr

/-- Every count law is a Bernoulli indicator times an independent positive count. -/
theorem occ_factor (h0 : 0 < (occ ν : ℝ)) :
    ((bern (occ ν)).prod (ν[|{0}ᶜ])).map (fun p => p.1 * p.2) = ν := by
  have hne : ν {0}ᶜ ≠ 0 := by
    intro h; apply h0.ne'; simp [occ, measureReal_def, h]
  haveI : IsProbabilityMeasure (ν[|{0}ᶜ]) := cond_isProbabilityMeasure hne
  refine measure_ext_real fun k => ?_
  rw [prod_map_real, bern_integral]
  have e1 : {b | 1 * b = k} = {k} := by ext; simp
  have cr (t : Set ℕ) : (ν[|{0}ᶜ]).real t = (ν.real {0}ᶜ)⁻¹ * ν.real ({0}ᶜ ∩ t) := by
    rw [measureReal_def, cond_apply (MeasurableSet.singleton 0).compl, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    rfl
  rw [e1, cr {k}]
  have hu : ν.real {0}ᶜ = (occ ν : ℝ) := rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : {b : ℕ | 0 * b = 0} = Set.univ := by ext; simp
    rw [this, probReal_univ]
    simp [occ_eq]
  · have e2 : {b : ℕ | 0 * b = k} = ∅ := by ext; simp; omega
    have e3 : ({0}ᶜ ∩ {k} : Set ℕ) = {k} := by ext a; simp; omega
    rw [e2, e3, hu]
    simp
    field_simp

theorem info_le_occ (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (h0 : 0 < (occ ν : ℝ))
    (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    info P (iid ν n) copies ≤ info P (iid (bern (occ ν)) n) copies := by
  have hne : ν {0}ᶜ ≠ 0 := by
    intro h; apply h0.ne'; simp [occ, measureReal_def, h]
  haveI : IsProbabilityMeasure (ν[|{0}ᶜ]) := cond_isProbabilityMeasure hne
  refine info_le_kept hν ?_ (occ ν) (occ_factor h0) P
  unfold ProbabilityTheory.cond
  exact hν.restrict.smul_measure (ENNReal.inv_ne_top.mpr hne)

end InfoTheory.PaperProofs.QaryDeletion
end
