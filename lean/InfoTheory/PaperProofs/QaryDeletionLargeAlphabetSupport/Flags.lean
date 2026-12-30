import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Thin

/-! Marking continued copies with binary flags. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval
namespace InfoTheory.PaperProofs.QaryDeletion

/-- Binary entropy in nats. -/
def hb (v : ℝ) : ℝ := negMulLog v + negMulLog (1 - v)

/-- Product Bernoulli weight of a flag word. -/
def flagWeight (θ : ℝ) (z : List Bool) : ℝ := (z.map fun b => if b then θ else 1 - θ).prod

theorem flagWeight_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (z : List Bool) : 0 < flagWeight θ z := by
  unfold flagWeight
  refine List.prod_pos fun a ha => ?_
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  split <;> linarith

theorem flagWeight_log {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (z : List Bool) :
    log (flagWeight θ z) = z.count true * log θ + (z.length - z.count true) * log (1 - θ) := by
  induction z with
  | nil => simp [flagWeight]
  | cons b z ih =>
    have hz := flagWeight_pos h0 h1 z
    have e : flagWeight θ (b :: z) = (if b then θ else 1 - θ) * flagWeight θ z := rfl
    rw [e]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [log_mul (by linarith) hz.ne', ih]
      simp
      ring
    · simp only [if_true]
      rw [log_mul h0.ne' hz.ne', ih]
      simp
      ring

theorem flagWeight_total (θ : ℝ) (k : ℕ) :
    ∑ w : Fin k → Bool, flagWeight θ (List.ofFn w) = 1 := by
  have e (w : Fin k → Bool) : flagWeight θ (List.ofFn w) = ∏ i, if w i then θ else 1 - θ := by
    simp [flagWeight, List.map_ofFn, List.prod_ofFn]
  simp_rw [e]
  have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
    (fun _ b => if b then θ else 1 - θ)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp

variable {Ω α : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
  [Countable α] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A flag word with mean weight at most `θ E|Y|` costs at most `E|Y| h(θ)`. -/
theorem flag_bound {Y : Ω → List α} {Z : Ω → List Bool} (hY : FinEnt μ Y)
    (hl : ∀ ω, (Z ω).length = (Y ω).length)
    (hi : Integrable (fun ω => ((Y ω).length : ℝ)) μ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hw : (∫ ω, ((Z ω).count true : ℝ) ∂μ) * (log (1 - θ) - log θ) ≤
      θ * (∫ ω, ((Y ω).length : ℝ) ∂μ) * (log (1 - θ) - log θ)) :
    ent μ (fun ω => (Y ω, Z ω)) ≤ ent μ Y + (∫ ω, ((Y ω).length : ℝ) ∂μ) * hb θ := by
  have hZi : Integrable (fun ω => ((Z ω).length : ℝ)) μ := by simpa only [hl] using hi
  have hZ : FinEnt μ Z := finEnt_words hZi
  have hK : FinEnt μ (fun ω => (Z ω).length) := finEnt_nat hZi
  have hc : Integrable (fun ω => ((Z ω).count true : ℝ)) μ := hZi.mono' .of_discrete
    (.of_forall fun ω => by simpa using List.count_le_length)
  have hp (ω : Ω) : -log (flagWeight θ (Z ω)) =
      ((Z ω).count true : ℝ) * (log (1 - θ) - log θ) + ((Z ω).length : ℝ) * (-log (1 - θ)) := by
    rw [flagWeight_log h0 h1]; ring
  have hp2 : ∀ᵐ ω ∂μ, sur μ (fun ω => (Z ω).length) ω +
      (((Z ω).count true : ℝ) * (log (1 - θ) - log θ) + ((Z ω).length : ℝ) * (-log (1 - θ))) =
      -log (pr μ (fun ω => (Z ω).length) (Z ω).length * flagWeight θ (Z ω)) := by
    filter_upwards [ae_pr_pos μ (fun ω => (Z ω).length)] with ω hω
    rw [log_mul hω.ne' (flagWeight_pos h0 h1 _).ne', ← hp, sur]
    ring
  have hi1 := (hc.mul_const (log (1 - θ) - log θ))
  have hi2 := (hZi.mul_const (-log (1 - θ)))
  have hi3 := (finEnt_iff _ _).mp hK
  have hle : ∀ z, 0 < pr μ Z z → 0 < pr μ (fun ω => (Z ω).length) z.length := fun y hy =>
    hy.trans_le (measureReal_mono (by
      intro ω h; simp only [Set.mem_preimage, Set.mem_singleton_iff] at h ⊢; rw [h]))
  have ht : ∑' z : List Bool, ENNReal.ofReal
      (pr μ (fun ω => (Z ω).length) z.length * flagWeight θ z) ≤ 1 := by
    rw [tsum_words]
    refine le_of_eq (Eq.trans (tsum_congr fun k => ?_) (sum_pr μ (fun ω => (Z ω).length)))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (pr_nonneg _ _ _)
      (flagWeight_pos h0 h1 _).le)]
    simp only [List.length_ofFn]
    rw [← Finset.mul_sum, flagWeight_total, mul_one]
  have g := (gibbs μ Z (g := fun z => pr μ (fun ω => (Z ω).length) z.length * flagWeight θ z)
    (fun z => mul_nonneg (pr_nonneg _ _ _) (flagWeight_pos h0 h1 _).le) ht
    (fun z hz => mul_pos (hle z hz) (flagWeight_pos h0 h1 _))
    ((hi3.add (hi1.add hi2)).congr hp2)).2
  have hi12 : Integrable (fun ω => ((Z ω).count true : ℝ) * (log (1 - θ) - log θ) +
    ((Z ω).length : ℝ) * (-log (1 - θ))) μ := hi1.add hi2
  rw [← integral_congr_ae hp2, integral_add hi3 hi12, integral_add hi1 hi2, ← ent_eq,
    integral_mul_const, integral_mul_const] at g
  have hYK : FinEnt μ (fun ω => (Y ω, (Z ω).length)) := by
    have := finEnt_comp μ hY (fun y => (y, y.length))
    simpa only [hl] using this
  have hYK2 : ent μ (fun ω => (Y ω, (Z ω).length)) ≤ ent μ Y := by
    have := ent_comp_le μ hY (fun y => (y, y.length))
    simpa only [hl] using this
  have hZK2 : ent μ (fun ω => (Z ω, (Z ω).length)) ≤ ent μ Z :=
    ent_comp_le μ hZ (fun y => (y, y.length))
  obtain ⟨s1, s2⟩ := submodular hYK (finEnt_comp μ hZ (fun y => (y, y.length)))
  have s3 : ent μ (fun ω => (Y ω, Z ω)) ≤ ent μ (fun ω => (Y ω, Z ω, (Z ω).length)) :=
    ent_comp_le μ s1 (fun t => (t.1, t.2.1))
  simp only [hl] at g s2 s3 hYK2 hZK2
  have e : (∫ ω, ((Y ω).length : ℝ) ∂μ) * hb θ =
      θ * (∫ ω, ((Y ω).length : ℝ) ∂μ) * (log (1 - θ) - log θ) +
      (∫ ω, ((Y ω).length : ℝ) ∂μ) * (-log (1 - θ)) := by
    unfold hb negMulLog; ring
  rw [e]
  linarith

/-- Flags of one cell: the first copy is unmarked, later copies are marked. -/
def cellFlags : ℕ → List Bool
  | 0 => []
  | k + 1 => false :: List.replicate k true

theorem cellFlags_length (k : ℕ) : (cellFlags k).length = k := by cases k <;> simp [cellFlags]

theorem cellFlags_count (k : ℕ) : (cellFlags k).count true = k - 1 := by
  cases k <;> simp [cellFlags]

variable {n : ℕ}

def flags (m : Fin n → ℕ) : List Bool := (List.finRange n).flatMap fun i => cellFlags (m i)

theorem flags_length (m : Fin n → ℕ) : (flags m).length = ∑ i, m i := by
  simp only [flags, List.length_flatMap, cellFlags_length]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem flags_count (m : Fin n → ℕ) : (flags m).count true = ∑ i, (m i - 1) := by
  simp only [flags, List.count_flatMap, Function.comp_def, cellFlags_count]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- Letters at unmarked positions. -/
def keep (p : List α × List Bool) : List α :=
  ((List.zip p.1 p.2).filter fun t => !t.2).map Prod.fst

theorem keep_append {y₁ y₂ : List α} {z₁ z₂ : List Bool} (h : y₁.length = z₁.length) :
    keep (y₁ ++ y₂, z₁ ++ z₂) = keep (y₁, z₁) ++ keep (y₂, z₂) := by
  simp [keep, List.zip_append h]

theorem keep_cell (a : α) (k : ℕ) :
    keep (List.replicate k a, cellFlags k) = List.replicate (min k 1) a := by
  cases k with
  | zero => rfl
  | succ k =>
    have : ∀ k : ℕ, ((List.zip (List.replicate k a) (List.replicate k true)).filter
        fun t => !t.2) = [] := fun k => by
      rw [List.filter_eq_nil_iff]
      intro t ht
      have := (List.of_mem_zip ht).2
      simp only [List.mem_replicate] at this
      simp [this.2]
    simp [keep, cellFlags, List.replicate_succ, this]

theorem keep_copies (x : Fin n → α) (m : Fin n → ℕ) :
    keep (copies x m, flags m) = copies x (fun i => min (m i) 1) := by
  rw [copies_eq, copies_eq, flags]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [keep_append (by simp [cellFlags_length]), keep_cell, ih]

end InfoTheory.PaperProofs.QaryDeletion
end
