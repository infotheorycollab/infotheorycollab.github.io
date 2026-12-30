import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Landmark

/-! Poisson letter counts and their entropies. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

theorem pois_zero : poissonMeasure 0 = Measure.dirac 0 := by
  haveI : IsProbabilityMeasure (Measure.dirac (0:ℕ)) := inferInstance
  refine measure_ext_real fun k => ?_
  rw [poissonMeasure_real_singleton]
  rcases k with _ | k
  · simp [measureReal_def]
  · simp [measureReal_def, Set.indicator]

/-- Thinned totals of independent Poisson counts are Poisson. -/
theorem pois_select (r : ℝ≥0) (n : ℕ) (c : Fin n → Bool) :
    (iid (poissonMeasure r) n).map (fun m => ∑ i, if c i then m i else 0) =
      poissonMeasure (∑ i, if c i then r else 0) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pois_zero]
    rw [Measure.map_const]; simp
  | succ n ih =>
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => poissonMeasure r) 0).map_eq
    have h1 : (poissonMeasure r).map (fun k => if c 0 then k else 0) =
        poissonMeasure (if c 0 then r else 0) := by
      by_cases hc : c 0
      · simp only [hc, ite_true]; exact Measure.map_id
      · simp only [hc, Bool.false_eq_true, ite_false, pois_zero]
        rw [Measure.map_const]; simp
    have h2 := ih fun i => c i.succ
    have h3 : (iid (poissonMeasure r) (n + 1)).map (fun m => ∑ i, if c i then m i else 0) =
        ((poissonMeasure r).prod (iid (poissonMeasure r) n)).map
          (fun p => (if c 0 then p.1 else 0) + ∑ i, if c i.succ then p.2 i else 0) := by
      have h' : ((poissonMeasure r).prod (iid (poissonMeasure r) n)) =
          (iid (poissonMeasure r) (n + 1)).map
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0) := h.symm
      rw [h', Measure.map_map .of_discrete .of_discrete]
      congr 1
      ext m
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.removeNth]
      rfl
    rw [h3, Fin.sum_univ_succ, ← poissonMeasure_conv_poissonMeasure, ← h1, ← h2,
      Measure.conv, Measure.map_prod_map _ _ .of_discrete .of_discrete,
      Measure.map_map .of_discrete .of_discrete]
    rfl

theorem pois_total (r : ℝ≥0) (n : ℕ) :
    (iid (poissonMeasure r) n).map (fun m => ∑ i, m i) = poissonMeasure (n * r) := by
  have h := pois_select r n fun _ => true
  simpa using h

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

theorem cnt_law (r : ℝ≥0) (x : Fin n → α) (a : α) :
    (iid (poissonMeasure r) n).map (fun m => cnt x m a) =
      poissonMeasure (Fintype.card (Fb x a) * r) := by
  have h := pois_select r n fun i => decide (x i = a)
  simp only [decide_eq_true_eq] at h
  have e : (∑ i, if x i = a then r else 0) = Fintype.card (Fb x a) * r := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  rw [e] at h
  rw [← h]
  congr 1
  ext1 m
  exact cnt_eq x m a

theorem cnt_marginal (ν : Measure ℕ) [IsProbabilityMeasure ν] (x : Fin n → α) (a : α) (k : ℕ) :
    pr (iid ν n) (fun m => cnt x m a) k = (fib ν x a).real {v | ∑ i, v i = k} := by
  have h : (iid ν n).map (fun m => blk x m a) = fib ν x a := by
    have h1 := blk_law ν x
    have h2 := (measurePreserving_eval (fun a => fib ν x a) a).map_eq
    rw [← h1, Measure.map_map .of_discrete .of_discrete] at h2
    exact h2
  rw [← h, pr, measureReal_def, measureReal_def, Measure.map_apply .of_discrete .of_discrete]
  rfl

/-- The letter counts are independent. -/
theorem cnt_prod (ν : Measure ℕ) [IsProbabilityMeasure ν] (x : Fin n → α) (g : α → ℕ) :
    pr (iid ν n) (cnt x) g = ∏ a, pr (iid ν n) (fun m => cnt x m a) (g a) := by
  simp_rw [cnt_marginal]
  rw [← blk_prob ν x fun a => {v | ∑ i, v i = g a}, pr]
  congr 1
  ext m
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact funext_iff

theorem cnt_ent {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (x : Fin n → α) :
    ent (iid ν n) (cnt x) = ∑ a, ent (iid ν n) (fun m => cnt x m a) := by
  have hid : FinEnt (iid ν n) (fun t : Fin n → ℕ => t) := finEnt_counts hν
  have h1 (a : α) : Integrable (sur (iid ν n) (fun m => cnt x m a)) (iid ν n) :=
    (finEnt_iff _ _).mp (finEnt_comp _ hid (fun m => cnt x m a))
  rw [ent_eq]
  simp_rw [ent_eq (iid ν n)]
  rw [← integral_finsetSum _ fun a _ => h1 a]
  refine integral_congr_ae ?_
  filter_upwards [ae_pr_pos (iid ν n) (cnt x)] with m hm
  simp only [sur]
  rw [cnt_prod] at hm ⊢
  rw [log_prod fun a ha => (Finset.prod_ne_zero_iff.mp hm.ne') a ha, Finset.sum_neg_distrib]

theorem log_fact_le (k : ℕ) : 0 ≤ log (k !) ∧ log (k !) ≤ (k:ℝ) ^ 2 := by
  have h1 : (1:ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos k
  refine ⟨log_nonneg h1, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h2 : (k ! : ℝ) ≤ (k:ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  calc log (k !) ≤ log ((k:ℝ) ^ k) := log_le_log (by positivity) h2
    _ = k * log k := log_pow _ _
    _ ≤ k * k := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hk']) hk'.le
    _ = _ := by ring

theorem pois_sq (r : ℝ≥0) : Integrable (fun k : ℕ => (k:ℝ) ^ 2) (poissonMeasure r) ∧
    ∫ k : ℕ, (k:ℝ) ^ 2 ∂(poissonMeasure r) = r ^ 2 + r := by
  obtain ⟨h1, h2⟩ := pois_shift r (pois_integrable r)
  have h3 := pois_integrable r
  have h4 : ∫ k : ℕ, (k:ℝ) ∂(poissonMeasure r) = r := pois_mean r
  have e (k : ℕ) : (k:ℝ) ^ 2 = (k:ℝ) * ((k - 1 : ℕ) : ℝ) + k := by
    rcases k with _ | k <;> simp; ring
  simp_rw [e]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, h2, h4]; ring

theorem pois_fact_integrable (r : ℝ≥0) :
    Integrable (fun k : ℕ => log (k !)) (poissonMeasure r) :=
  (pois_sq r).1.mono' .of_discrete (.of_forall fun k => by
    rw [norm_eq_abs, abs_of_nonneg (log_fact_le k).1]; exact (log_fact_le k).2)

/-- Entropy of a Poisson law. -/
theorem pois_ent (r : ℝ≥0) : ent (poissonMeasure r) (fun k => k) =
    r - r * log r + ∫ k : ℕ, log (k !) ∂(poissonMeasure r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h : ent (poissonMeasure 0) (fun k : ℕ => k) = 0 := by
      unfold ent
      refine (tsum_congr fun k => ?_).trans tsum_zero
      rw [pr, Set.preimage_id', poissonMeasure_real_singleton]
      rcases k with _ | k <;> simp
    rw [h, pois_zero, integral_dirac]; simp
  have hr' : (0:ℝ) < r := by exact_mod_cast pos_iff_ne_zero.mpr hr
  rw [ent_eq]
  have e (k : ℕ) : sur (poissonMeasure r) (fun k => k) k = (r - k * log r) + log (k !) := by
    rw [sur, pr, Set.preimage_id', poissonMeasure_real_singleton, log_div (by positivity)
      (by positivity), log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow]
    ring
  simp_rw [e]
  have h1 := pois_integrable r
  have h2 : Integrable (fun k : ℕ => (r:ℝ) - k * log r) (poissonMeasure r) :=
    (integrable_const _).sub (h1.mul_const _)
  rw [integral_add h2 (pois_fact_integrable r), integral_sub (integrable_const _) (h1.mul_const _),
    integral_mul_const]
  have h4 : ∫ k : ℕ, (k:ℝ) ∂(poissonMeasure r) = r := pois_mean r
  rw [h4]; simp

theorem runsFrom_le_count (a : α) (p : Option α) (y : List α) : runsFrom a p y ≤ y.count a := by
  induction y generalizing p with
  | nil => simp [runsFrom]
  | cons b l ih =>
    have := ih (some b)
    simp only [runsFrom, List.count_cons]
    by_cases h : b = a
    · subst h; by_cases h2 : p = some b <;> simp [h2] <;> omega
    · simp [h]; exact this

theorem extra_le_count (a : α) (y : List α) : extra a y ≤ y.count a - 1 :=
  Nat.sub_le_sub_right (runsFrom_le_count a none y) 1

end InfoTheory.PaperProofs.QaryDeletion
end
