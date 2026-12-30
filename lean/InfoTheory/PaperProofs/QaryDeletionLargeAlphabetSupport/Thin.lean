import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Reindex

/-! Composing deletion channels, and comparing a repeat channel with the
deletion channel that keeps one copy of every nonempty cell. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {n : ℕ}

theorem finEnt_counts {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) : FinEnt (iid ν n) (fun t => t) := by
  cases n with
  | zero => exact finEnt_finite _
  | succ n =>
    have h := finEnt_comp _ (finEnt_copies (α := Fin (n + 1)) hν (fun i => i))
      (fun l i => l.count i)
    have e : ∀ t : Fin (n+1) → ℕ, (fun i => (copies (fun i => i) t).count i) = t := by
      intro t
      ext1 i
      rw [copies, List.count_flatten, List.map_ofFn, List.sum_ofFn]
      simp [List.count_replicate]
    have e' : (fun t : Fin (n+1) → ℕ => fun i => (copies (fun i => i) t).count i) = fun t => t :=
      funext e
    exact e' ▸ h

/-- Conditionally on the first mask, a composed deletion is a deletion on the surviving letters. -/
theorem masked_info_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (P : Measure (Fin n → α)) [IsProbabilityMeasure P]
    (a : Fin n → ℕ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    info P (iid ν n) (fun x b => copies x (fun i => a i * b i)) ≤ J α ν (∑ i, a i) := by
  have hc : (occupied a).card = ∑ i, a i := by
    rw [occupied, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases ha i with h | h <;> simp [h]
  have e : info P (iid ν n) (fun x b => copies x (fun i => a i * b i)) =
      info P (iid ν (occupied a).card) (fun x => copies (x ∘ pick a)) := by
    refine info_law fun x c => ?_
    rw [← iid_reindex ν (pick a) (pick a).injective, pr_map]
    congr 1
    ext1 b
    rw [copies_pick x a _ (fun i hi => by simp [hi])]
    congr 1
    ext1 i
    have := (ha (pick a i)).resolve_left (pick_mem a i)
    simp [this]
  rw [e, info_input (fun x : Fin n → α => x ∘ pick a) copies, ← hc]
  exact info_le_J hν _

theorem cascade_law (a p : I) (x : Fin n → α) (c : List α) :
    pr (iid (bern (a * p)) n) (copies x) c =
      pr ((iid (bern a) n).prod (iid (bern p) n)) (fun z => copies x (fun i => z.1 i * z.2 i)) c := by
  rw [← iid_map₂ (fun a b => a * b) (bern_mul a p), pr_map]

theorem J_random_integrable (a p : I) (n : ℕ) :
    Integrable (fun v : Fin n → ℕ => J α (bern p) (∑ i, v i)) (iid (bern a) n) := by
  have hν := bern_integrable p (fun k => (k:ℝ))
  have hκ := bern_integrable a (fun k => (k:ℝ))
  have hb := (total_integrable hκ n).mul_const (mean (bern p) * log (Fintype.card α))
  refine hb.mono' .of_discrete (.of_forall fun v => ?_)
  rw [norm_eq_abs, abs_of_nonneg (J_nonneg hν _), ← mul_assoc]
  exact J_le (α := α) hν _

theorem info_cascade (a p : I) (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    info P (iid (bern (a * p)) n) copies ≤ ∫ v, J α (bern p) (∑ i, v i) ∂(iid (bern a) n) := by
  have hν := bern_integrable p (fun k => (k:ℝ))
  have hκ := bern_integrable a (fun k => (k:ℝ))
  have hν' := bern_integrable (a * p) (fun k => (k:ℝ))
  have hl : ∀ (x : Fin n → α) c, pr (iid (bern (a * p)) n) (copies x) c =
      pr ((iid (bern a) n).prod (iid (bern p) n)) (fun z => copies x (fun i => z.1 i * z.2 i)) c :=
    cascade_law a p
  rw [info_law (P := P) hl]
  have hf : ∀ x : Fin n → α, FinEnt ((iid (bern a) n).prod (iid (bern p) n))
      (fun z => copies x (fun i => z.1 i * z.2 i)) :=
    fun x => (finEnt_congr (hl x)).mp (finEnt_copies hν' x)
  obtain ⟨h1, h2⟩ := info_convex (P := P) (κ := iid (bern a) n) (μ := iid (bern p) n)
    (finEnt_counts hκ) (f := fun (x : Fin n → α) (v b : Fin n → ℕ) =>
      copies x (fun i => v i * b i)) hf
  have h3 : ∀ᵐ v ∂(iid (bern a) n), info P (iid (bern p) n)
      (fun x b => copies x (fun i => v i * b i)) ≤ J α (bern p) (∑ i, v i) := by
    filter_upwards [iid_ae (n := n) (bern_ae a)] with v hv
    exact masked_info_le hν P v hv
  have h4 := integral_mono_ae h1 (J_random_integrable (α := α) a p n) h3
  exact h2.trans h4

theorem J_cascade (a p : I) (n : ℕ) :
    J α (bern (a * p)) n ≤ ∫ v, J α (bern p) (∑ i, v i) ∂(iid (bern a) n) := by
  refine csSup_le (J_nonempty _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact info_cascade a p P

/-- Letters of `w` repeated `t 0, t 1, ...` times. -/
def expand (w : List α) (t : List ℕ) : List α :=
  (List.zipWith (fun a j => List.replicate j a) w t).flatten

theorem expand_ofFn {k : ℕ} (hk : k ≤ n) (y : Fin k → α) (t : Fin n → ℕ) :
    expand (List.ofFn y) (List.ofFn t) = copies y (t ∘ Fin.castLE hk) := by
  unfold expand copies
  congr 1
  refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
  simp

/-- Law of a composition `v * T` seen as a stochastic degradation of the kept letters. -/
theorem expand_law {ν : Measure ℕ} [IsProbabilityMeasure ν] (x : Fin n → α) (v : Fin n → ℕ)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (c : List α) :
    pr (iid ν n) (fun t => copies x (fun i => v i * t i)) c =
      pr (iid ν n) (fun t => expand (copies x v) (List.ofFn t)) c := by
  have hk : (occupied v).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have e1 (t : Fin n → ℕ) : copies x (fun i => v i * t i) = copies (x ∘ pick v) (t ∘ pick v) := by
    rw [copies_pick x v _ (fun i hi => by simp [hi])]
    congr 1
    ext1 i
    simp [(hv (pick v i)).resolve_left (pick_mem v i)]
  have e2 (t : Fin n → ℕ) : expand (copies x v) (List.ofFn t) =
      copies (x ∘ pick v) (t ∘ Fin.castLE hk) := by
    rw [copies_pick x v v (fun _ h => h), copies_one (x ∘ pick v) (v ∘ pick v)
      (fun i => (hv (pick v i)).resolve_left (pick_mem v i)), expand_ofFn hk]
  simp_rw [e1, e2]
  rw [← pr_map (fun t : Fin n → ℕ => t ∘ pick v) (copies (x ∘ pick v)),
    ← pr_map (fun t : Fin n → ℕ => t ∘ Fin.castLE hk) (copies (x ∘ pick v)),
    iid_reindex ν _ (pick v).injective, iid_reindex ν _ (Fin.castLE_injective hk)]

/-- If `ν` is a `Bern(u)` count times an independent count, the deletion output at
retention `u` is at least as informative as the repeat output. -/
theorem info_le_kept {ν τ : Measure ℕ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (hτ : Integrable (fun k : ℕ => (k : ℝ)) τ) (u : I)
    (h : ((bern u).prod τ).map (fun p => p.1 * p.2) = ν)
    (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    info P (iid ν n) copies ≤ info P (iid (bern u) n) copies := by
  have hb := bern_integrable u (fun k => (k:ℝ))
  have hl : ∀ (x : Fin n → α) c, pr (iid ν n) (copies x) c =
      pr ((iid τ n).prod (iid (bern u) n)) (fun z => expand (copies x z.2) (List.ofFn z.1)) c := by
    intro x c
    rw [pr_swap (μ := iid (bern u) n) (κ := iid τ n)
      (fun z => expand (copies x z.1) (List.ofFn z.2)) c,
      ← iid_map₂ (fun a b => a * b) h, pr_map,
      pr_mix (κ := iid (bern u) n) (μ := iid τ n) (fun v t => copies x (fun i => v i * t i)) c,
      pr_mix (κ := iid (bern u) n) (μ := iid τ n) (fun v t => expand (copies x v) (List.ofFn t)) c]
    refine integral_congr_ae ?_
    filter_upwards [iid_ae (n := n) (bern_ae u)] with v hv
    exact expand_law x v hv c
  rw [info_law (P := P) hl]
  have hf : ∀ x : Fin n → α, FinEnt ((iid τ n).prod (iid (bern u) n))
      (fun z => expand (copies x z.2) (List.ofFn z.1)) :=
    fun x => (finEnt_congr (hl x)).mp (finEnt_copies hν x)
  obtain ⟨h1, h2⟩ := info_convex (P := P) (finEnt_counts hτ)
    (f := fun x t v => expand (copies x v) (List.ofFn t)) hf
  refine h2.trans ?_
  have h3 := integral_mono h1 (integrable_const (info P (iid (bern u) n) copies)) (fun t =>
    info_comp_le (P := P) (finEnt_mix (finEnt_copies hb)).2 (fun w => expand w (List.ofFn t)))
  simpa using h3

end InfoTheory.PaperProofs.QaryDeletion
end
