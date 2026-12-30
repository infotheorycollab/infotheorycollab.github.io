import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Finite

/-! Independent uniform letters: the collision-flag lower bound. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

section words
variable {α : Type*} [DecidableEq α]

/-- Flags: marked at the start of an occupied cell whose letter repeats the previous letter. -/
def collFlags : Option α → List (α × ℕ) → List Bool
  | _, [] => []
  | p, (_, 0) :: l => collFlags p l
  | p, (a, k + 1) :: l => decide (p = some a) :: (List.replicate k false ++ collFlags (some a) l)

/-- Recover the kept letters from the output and the collision flags. -/
def recover : Option α → List (α × Bool) → List α
  | _, [] => []
  | p, (a, b) :: l => if b = true ∨ p ≠ some a then a :: recover (some a) l else recover (some a) l

theorem recover_run (a : α) (k : ℕ) (r : List α) (s : List Bool) :
    recover (some a) (List.zip (List.replicate k a ++ r) (List.replicate k false ++ s)) =
      recover (some a) (List.zip r s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, recover, ih]

theorem recover_collFlags (p : Option α) (l : List (α × ℕ)) :
    recover p (List.zip (l.flatMap fun t => List.replicate t.2 t.1) (collFlags p l)) =
      l.flatMap fun t => List.replicate (min t.2 1) t.1 := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, k⟩ := t
    cases k with
    | zero => simpa [collFlags] using ih p
    | succ k =>
      simp only [List.flatMap_cons, collFlags, List.replicate_succ, List.cons_append,
        List.zip_cons_cons, recover, recover_run, ih]
      by_cases h : p = some a <;> simp [h]

theorem collFlags_length (p : Option α) (l : List (α × ℕ)) :
    (collFlags p l).length = (l.flatMap fun t => List.replicate t.2 t.1).length := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, k⟩ := t
    cases k with
    | zero => simpa [collFlags] using ih p
    | succ k =>
      simp only [collFlags, List.flatMap_cons, List.length_cons, List.length_append,
        List.length_replicate, ih]
      omega

theorem copies_ofFn {n : ℕ} (x : Fin n → α) (m : Fin n → ℕ) :
    copies x m = (List.ofFn fun i => (x i, m i)).flatMap fun t => List.replicate t.2 t.1 := by
  rw [copies_eq, List.ofFn_eq_map, List.flatMap_map]

variable [Fintype α]

/-- Averaged over the input word, a flag is set at an occupied cell with probability at most
`1/q`. -/
theorem collFlags_sum (n : ℕ) (m : Fin n → ℕ) (p : Option α) :
    Fintype.card α * ∑ x : Fin n → α, (collFlags p (List.ofFn fun i => (x i, m i))).count true ≤
      Fintype.card α ^ n * ∑ i, min (m i) 1 := by
  induction n generalizing p with
  | zero => simp [collFlags]
  | succ n ih =>
    have e (g : (Fin (n + 1) → α) → ℕ) : ∑ x, g x = ∑ a : α, ∑ y : Fin n → α, g (Fin.cons a y) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
      rfl
    rw [e, Fin.sum_univ_succ]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have ih' := fun p => ih (fun i => m i.succ) p
    generalize m 0 = k
    cases k with
    | zero =>
      simp only [collFlags, Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ]
      calc Fintype.card α * (Fintype.card α * _) ≤ Fintype.card α * _ :=
            Nat.mul_le_mul_left _ (ih' p)
        _ = _ := by simp; ring
    | succ k =>
      simp only [collFlags, List.count_cons, List.count_append, List.count_replicate]
      have h1 : ∑ a : α, (if p = some a then 1 else 0) ≤ 1 := by
        cases p with
        | none => simp
        | some b => simp
      have h2 : ∑ a : α, ∑ y : Fin n → α,
          (0 + (collFlags (some a) (List.ofFn fun i => (y i, m i.succ))).count true +
            if (decide (p = some a) == true) = true then 1 else 0) =
          (∑ a : α, ∑ y : Fin n → α,
            (collFlags (some a) (List.ofFn fun i => (y i, m i.succ))).count true) +
            Fintype.card α ^ n * ∑ a : α, (if p = some a then 1 else 0) := by
        simp only [zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, smul_eq_mul, beq_true, decide_eq_true_eq,
          Finset.mul_sum]
      have h3 : Fintype.card α * ∑ a : α, ∑ y : Fin n → α,
          (collFlags (some a) (List.ofFn fun i => (y i, m i.succ))).count true ≤
          Fintype.card α * (Fintype.card α ^ n * ∑ i : Fin n, min (m i.succ) 1) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun a _ => ih' (some a)).trans (le_of_eq ?_)
        simp
      have h4 := Nat.mul_le_mul_left (Fintype.card α) (Nat.mul_le_mul_left (Fintype.card α ^ n) h1)
      simp only [Bool.false_eq_true, beq_iff_eq, if_false] at h2 ⊢
      rw [h2, Nat.mul_add]
      have h5 : min (k + 1) 1 = 1 := by omega
      rw [h5, pow_succ]
      nlinarith

end words

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- One uniform letter. -/
def letter (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (letter α) := ⟨by
  rw [letter, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp [ENNReal.inv_mul_cancel]⟩

/-- Independent uniform letters. -/
def unif (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] (n : ℕ) : Measure (Fin n → α) :=
  Measure.pi fun _ => letter α

instance (n : ℕ) : IsProbabilityMeasure (unif α n) := by unfold unif; infer_instance

theorem unif_real (n : ℕ) (x : Fin n → α) :
    (unif α n).real {x} = ((Fintype.card α : ℝ) ^ n)⁻¹ := by
  rw [unif, measureReal_def, Measure.pi_singleton]
  simp [letter, inv_pow]

theorem unif_integral (n : ℕ) (g : (Fin n → α) → ℝ) :
    ∫ x, g x ∂(unif α n) = ((Fintype.card α : ℝ) ^ n)⁻¹ * ∑ x, g x := by
  rw [integral_fintype (integral_fin g), Finset.mul_sum]
  simp [unif_real]

theorem unif_reindex {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e) :
    (unif α n).map (fun t => t ∘ e) = unif α k := by
  have h : iIndepFun (fun (i : Fin n) (t : Fin n → α) => t i) (unif α n) :=
    iIndepFun_pi (X := fun _ : Fin n => id) (μ := fun _ => letter α)
      (fun _ => aemeasurable_id)
  have h' := h.precomp he
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (Measurable.of_discrete).aemeasurable)] at h'
  refine Eq.trans h' ?_
  unfold unif
  congr 1
  ext1 i
  exact (measurePreserving_eval (fun _ : Fin n => letter α) (e i)).map_eq

theorem unif_list (k : ℕ) (w : List α) :
    pr (unif α k) (fun y => List.ofFn y) w ≤ ((Fintype.card α : ℝ) ^ w.length)⁻¹ := by
  unfold pr
  by_cases h : ∃ y : Fin k → α, List.ofFn y = w
  · obtain ⟨y, rfl⟩ := h
    have : (fun y : Fin k → α => List.ofFn y) ⁻¹' {List.ofFn y} = {y} := by
      ext z; simp [List.ofFn_injective.eq_iff]
    rw [this, unif_real, List.length_ofFn]
  · have : (fun y : Fin k → α => List.ofFn y) ⁻¹' {w} = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun hz => h ⟨z, hz⟩
    rw [this]; simp

theorem unif_word {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, b i = 0 ∨ b i = 1) (w : List α) :
    pr (unif α n) (fun x => copies x b) w ≤ ((Fintype.card α : ℝ) ^ w.length)⁻¹ := by
  have e : (fun x : Fin n → α => copies x b) = fun x => List.ofFn (x ∘ pick b) := by
    ext1 x
    rw [copies_pick x b b (fun _ h => h), copies_one (x ∘ pick b) (b ∘ pick b)
      (fun i => (hb (pick b i)).resolve_left (pick_mem b i))]
  have e2 := pr_map (μ := unif α n) (fun x : Fin n → α => x ∘ pick b)
    (fun y : Fin (occupied b).card → α => List.ofFn y) w
  rw [unif_reindex (pick b) (pick b).injective] at e2
  rw [e, ← e2]
  exact unif_list _ w

/-- The kept letters of a uniform word carry `E|W| ln q` nats. -/
theorem unif_output (u : I) (n : ℕ) : n * (u:ℝ) * log (Fintype.card α) ≤
    ent ((unif α n).prod (iid (bern u) n)) (fun z => copies z.1 z.2) := by
  have hν := bern_integrable u (fun k => (k:ℝ))
  have hf := (finEnt_mix (P := unif α n) (finEnt_copies (α := α) (n := n) hν)).2
  have hq : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hp (w : List α) : pr ((unif α n).prod (iid (bern u) n)) (fun z => copies z.1 z.2) w ≤
      ((Fintype.card α : ℝ) ^ w.length)⁻¹ := by
    rw [← pr_swap (μ := unif α n) (κ := iid (bern u) n) (fun z => copies z.1 z.2) w,
      pr_mix (κ := iid (bern u) n) (μ := unif α n) (fun b x => copies x b) w]
    have h1 := integral_mono_ae (μ := iid (bern u) n)
      (f := fun b => pr (unif α n) (fun x => copies x b) w)
      (g := fun _ => ((Fintype.card α : ℝ) ^ w.length)⁻¹)
      ((integrable_const (1:ℝ)).mono' .of_discrete (.of_forall fun b => by
        rw [norm_eq_abs, abs_of_nonneg (pr_nonneg _ _ _)]; exact pr_le_one _ _ _))
      (integrable_const _) (by
        filter_upwards [iid_ae (n := n) (bern_ae u)] with b hb using unif_word b hb w)
    simpa using h1
  rw [ent_eq]
  have hm : ∫ z, ((copies z.1 z.2).length : ℝ) * log (Fintype.card α)
      ∂((unif α n).prod (iid (bern u) n)) = n * (u:ℝ) * log (Fintype.card α) := by
    rw [integral_mul_const]
    congr 1
    simp only [copies_length]
    rw [← bern_mean u, ← total_mean hν n]
    simpa using integral_fun_snd (μ := unif α n) (ν := iid (bern u) n)
      (fun t : Fin n → ℕ => ((∑ i, t i : ℕ) : ℝ))
  rw [← hm]
  refine integral_mono_ae ((out_integrable hν (unif α n)).mul_const _) ((finEnt_iff _ _).mp hf) ?_
  filter_upwards [ae_pr_pos ((unif α n).prod (iid (bern u) n)) (fun z => copies z.1 z.2)] with z hz
  have := log_le_log hz (hp (copies z.1 z.2))
  rw [log_inv, log_pow] at this
  unfold sur
  linarith

theorem bern_ent (u : I) : ent (bern u) (fun k => k) = hb u := by
  unfold ent
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
  · rw [Finset.sum_pair (by norm_num)]
    simp only [pr, Set.preimage_id', bern_real]
    simp [hb, add_comm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [pr, Set.preimage_id', bern_real, hk.1, hk.2, ite_false, negMulLog_zero]

theorem iid_one_ent {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) :
    ent (iid ν 1) (fun t : Fin 1 → ℕ => t) ≤ ent ν (fun k : ℕ => k) := by
  have h0 : FinEnt ν (fun k : ℕ => k) := finEnt_nat hν
  have e1 (k : ℕ) : pr (iid ν 1) (fun t : Fin 1 → ℕ => t 0) k = pr ν (fun k : ℕ => k) k := by
    have h := pr_map (μ := iid ν 1) (fun t : Fin 1 → ℕ => t 0) (fun k : ℕ => k) k
    have h' : (iid ν 1).map (fun t : Fin 1 → ℕ => t 0) = ν :=
      (measurePreserving_eval (fun _ : Fin 1 => ν) 0).map_eq
    rw [h'] at h
    exact h.symm
  have h1 : FinEnt (iid ν 1) (fun t : Fin 1 → ℕ => t 0) := (finEnt_congr e1).mpr h0
  have h4 := ent_comp_le (iid ν 1) h1 (fun k (_ : Fin 1) => k)
  have e2 : (fun (t : Fin 1 → ℕ) (_ : Fin 1) => t 0) = fun t => t := by
    ext t i; rw [Subsingleton.elim i 0]
  rw [e2, ent_congr e1] at h4
  exact h4

theorem iid_ent_append {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (a b : ℕ) :
    ent (iid ν (a + b)) (fun t : Fin (a + b) → ℕ => t) ≤
      ent (iid ν a) (fun t : Fin a → ℕ => t) + ent (iid ν b) (fun t : Fin b → ℕ => t) := by
  have h1 : FinEnt (iid ν a) (fun t : Fin a → ℕ => t) := finEnt_counts hν
  have h2 : FinEnt (iid ν b) (fun t : Fin b → ℕ => t) := finEnt_counts hν
  have e3 (t : Fin (a + b) → ℕ) : pr (iid ν (a + b)) (fun t : Fin (a + b) → ℕ => t) t =
      pr ((iid ν a).prod (iid ν b)) (fun z => Fin.append z.1 z.2) t := by
    have h := pr_map (μ := (iid ν a).prod (iid ν b))
      (fun z : (Fin a → ℕ) × (Fin b → ℕ) => Fin.append z.1 z.2)
      (fun t : Fin (a + b) → ℕ => t) t
    rw [iid_append] at h
    exact h
  have h6 := ent_prod_indep (κ := iid ν a) (μ := iid ν b) (X := fun t : Fin a → ℕ => t)
    (Y := fun t : Fin b → ℕ => t) h1 h2
  have h7 := finEnt_prodMk h1 h2
  have h8 := ent_comp_le _ h7 (fun p => Fin.append p.1 p.2)
  rw [ent_congr e3]
  exact h8.trans h6.le

/-- Entropy of independent counts is at most additive. -/
theorem iid_ent_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (n : ℕ) :
    ent (iid ν n) (fun t : Fin n → ℕ => t) ≤ n * ent ν (fun k : ℕ => k) := by
  induction n with
  | zero =>
    have : (fun t : Fin 0 → ℕ => t) = fun _ => (fun i => i.elim0) := by
      ext t i; exact i.elim0
    rw [this, ent_const]; simp
  | succ n ih =>
    have h3 := iid_one_ent hν
    have h5 := iid_ent_append hν n 1
    push_cast
    linarith

theorem unif_info (u : I) (n : ℕ) : n * (u:ℝ) * log (Fintype.card α) - n * hb u ≤
    info (unif α n) (iid (bern u) n) copies := by
  have hν := bern_integrable u (fun k => (k:ℝ))
  have h1 := unif_output (α := α) u n
  have h2 : ∫ x : Fin n → α, ent (iid (bern u) n) (copies x) ∂(unif α n) ≤ n * hb u := by
    have h3 := integral_mono (μ := unif α n) (integral_fin fun x => ent (iid (bern u) n) (copies x))
      (integrable_const (n * hb u)) (fun x => by
        have h0 : FinEnt (iid (bern u) n) (fun t : Fin n → ℕ => t) := finEnt_counts hν
        have h4 := ent_comp_le (iid (bern u) n) h0 (copies x)
        have h5 := iid_ent_le hν n
        rw [bern_ent] at h5
        exact h4.trans h5)
    simpa using h3
  unfold info
  linarith

theorem occupied_mean {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (n : ℕ) :
    Integrable (fun m : Fin n → ℕ => ((∑ i, min (m i) 1 : ℕ) : ℝ)) (iid ν n) ∧
    ∫ m, ((∑ i, min (m i) 1 : ℕ) : ℝ) ∂(iid ν n) = n * occ ν := by
  have e (m : Fin n → ℕ) : ((∑ i, min (m i) 1 : ℕ) : ℝ) =
      ((∑ i, m i : ℕ) : ℝ) - ((flags m).count true : ℝ) := by
    rw [flags_count, eq_sub_iff_add_eq, ← Nat.cast_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by omega
  have h1 := total_integrable hν n
  have h2 : Integrable (fun m : Fin n → ℕ => ((flags m).count true : ℝ)) (iid ν n) :=
    h1.mono' .of_discrete (.of_forall fun m => by
      rw [← flags_length m]
      simpa using List.count_le_length)
  simp_rw [e]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, total_mean hν, count_flags_mean hν]
  ring

open Classical in
/-- Collision-flag lower bound for the Poisson-copy channel with uniform letters. -/
theorem unif_pois_info (hq : 2 ≤ Fintype.card α) {s : ℝ≥0} (hs : 0 < s) (n : ℕ) :
    n * ((1 - exp (-s)) * log (Fintype.card α) - hb (1 - exp (-s)) -
      s * hb ((1 - exp (-s)) / (s * Fintype.card α))) ≤
      info (unif α n) (iid (poissonMeasure s) n) copies := by
  set ν := poissonMeasure s with hνd
  have hν : Integrable (fun k : ℕ => (k : ℝ)) ν := pois_integrable s
  have hm : mean ν = s := pois_mean s
  have hu : (occ ν : ℝ) = 1 - exp (-s) := pois_occ s
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hu0 : 0 < (occ ν : ℝ) := pois_occ_pos hs
  have hu1 : (occ ν : ℝ) < s := pois_occ_lt hs
  have hq' : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hq
  have hq0 : (0:ℝ) < Fintype.card α := by linarith
  rw [← hu]
  set θ : ℝ := occ ν / (s * Fintype.card α) with hθ
  have h0 : 0 < θ := by positivity
  have hh : θ ≤ 1 / 2 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : θ < 1 := by linarith
  let G : (Fin n → α) → (Fin n → ℕ) → List Bool :=
    fun x m => collFlags none (List.ofFn fun i => (x i, m i))
  have hl (x : Fin n → α) (m : Fin n → ℕ) : (G x m).length = (copies x m).length := by
    rw [copies_ofFn]; exact collFlags_length _ _
  have hpair : ∀ x : Fin n → α, FinEnt (iid ν n) (fun m => (copies x m, G x m)) := fun x => by
    have hf : FinEnt (iid ν n) (G x) := finEnt_words (by
      simpa only [hl, copies_length] using total_integrable hν n)
    exact (ent_pair_le (finEnt_copies hν x) hf).1
  have hlen : ∫ z : (Fin n → α) × (Fin n → ℕ), ((copies z.1 z.2).length : ℝ)
      ∂((unif α n).prod (iid ν n)) = n * s := by
    simp only [copies_length]
    rw [← hm, ← total_mean hν n]
    simpa using integral_fun_snd (μ := unif α n) (ν := iid ν n)
      (fun t : Fin n → ℕ => ((∑ i, t i : ℕ) : ℝ))
  have hci : Integrable (fun z : (Fin n → α) × (Fin n → ℕ) => ((G z.1 z.2).count true : ℝ))
      ((unif α n).prod (iid ν n)) :=
    (out_integrable hν (unif α n)).mono' .of_discrete (.of_forall fun z => by
      rw [← hl z.1 z.2]; simpa using List.count_le_length)
  have hcnt : ∫ z : (Fin n → α) × (Fin n → ℕ), ((G z.1 z.2).count true : ℝ)
      ∂((unif α n).prod (iid ν n)) ≤ n * occ ν / Fintype.card α := by
    obtain ⟨o1, o2⟩ := occupied_mean hν n
    rw [integral_prod_symm _ hci, ← o2, ← integral_div]
    refine integral_mono hci.integral_prod_right (o1.div_const _) fun m => ?_
    have h3 := collFlags_sum n m (none : Option α)
    have h4 : (Fintype.card α : ℝ) * ∑ x : Fin n → α, ((G x m).count true : ℝ) ≤
        (Fintype.card α : ℝ) ^ n * ((∑ i, min (m i) 1 : ℕ) : ℝ) := by exact_mod_cast h3
    change ∫ x, ((G x m).count true : ℝ) ∂(unif α n) ≤ _
    rw [unif_integral, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hq0]
    linarith
  have hw : 0 ≤ log (1 - θ) - log θ := sub_nonneg.mpr (log_le_log h0 (by linarith))
  have hb1 := flag_bound (μ := (unif α n).prod (iid ν n)) (Y := fun z => copies z.1 z.2)
    (Z := fun z => G z.1 z.2) (finEnt_mix (finEnt_copies hν)).2 (fun z => hl z.1 z.2)
    (out_integrable hν (unif α n)) (θ := θ) h0 h1 (by
      rw [hlen]
      refine mul_le_mul_of_nonneg_right (hcnt.trans (le_of_eq ?_)) hw
      rw [hθ]; field_simp)
  rw [hlen] at hb1
  have hr := info_refine (P := unif α n) (μ := iid ν n) (f := copies)
    (h := fun x m => (copies x m, G x m)) hpair Prod.fst (fun _ _ => rfl) hb1
  have hk := info_comp_le (P := unif α n) (μ := iid ν n) (f := fun x m => (copies x m, G x m))
    (finEnt_mix hpair).2 (fun t => recover none (List.zip t.1 t.2))
  have e (x : Fin n → α) (m : Fin n → ℕ) : recover none (List.zip (copies x m) (G x m)) =
      copies x (fun i => min (m i) 1) := by
    have h3 := recover_collFlags none (List.ofFn fun i => (x i, m i))
    rw [← copies_ofFn] at h3
    refine h3.trans ?_
    rw [copies_ofFn, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  simp only [e] at hk
  have hq2 := info_law (P := unif α n) (f := fun (x : Fin n → α) (m : Fin n → ℕ) =>
    copies x (fun i => min (m i) 1)) (g := copies) (μ := iid ν n)
    (μ₂ := iid (bern (occ ν)) n) kept_law
  rw [hq2] at hk
  have h9 := unif_info (α := α) (occ ν) n
  calc _ = (n * (occ ν : ℝ) * log (Fintype.card α) - n * hb (occ ν)) - n * s * hb θ := by ring
    _ ≤ _ := by linarith

/-- Repetition loss at mean `x`, for `B = ln q`. -/
def repLoss (B x : ℝ) : ℝ := B * rdef x + hb (1 - exp (-x)) / x

/-- Repetition lower bound with the collision-flag loss. -/
theorem repetition_bound (hq : 2 ≤ Fintype.card α) {s : ℝ} (hs : 0 < s) :
    log (Fintype.card α) - repLoss (log (Fintype.card α)) s -
        hb ((1 - exp (-s)) / (s * Fintype.card α)) ≤ ell α ∧
      hb ((1 - exp (-s)) / (s * Fintype.card α)) ≤ hb (1 / Fintype.card α) := by
  have hq' : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hq
  have hq0 : (0:ℝ) < Fintype.card α := by linarith
  constructor
  · let r : ℝ≥0 := ⟨s, hs.le⟩
    have hr : 0 < r := hs
    have h := le_of_blocks (a := (1 - exp (-s)) * log (Fintype.card α) - hb (1 - exp (-s)) -
      s * hb ((1 - exp (-s)) / (s * Fintype.card α))) (b := s * ell α) (c := s) hs.le
      fun n hn => by
        have hn' : (0:ℝ) < n := by exact_mod_cast hn
        have h1 := unif_pois_info (α := α) hq hr n
        have h2 := pois_upper hr n (unif α n)
        have h3 := HK_le (pois_integrable r) n (m := n * s) (by positivity) (by rw [pois_mean]; rfl)
        have h4 : (r:ℝ) = s := rfl
        rw [h4] at h1 h2
        linarith
    have h5 : log (Fintype.card α) - repLoss (log (Fintype.card α)) s -
        hb ((1 - exp (-s)) / (s * Fintype.card α)) = ((1 - exp (-s)) * log (Fintype.card α) -
        hb (1 - exp (-s)) - s * hb ((1 - exp (-s)) / (s * Fintype.card α))) / s := by
      unfold repLoss rdef; field_simp; ring
    rw [h5, div_le_iff₀ hs]; linarith
  · have h1 : 1 - exp (-s) ≤ s := by linarith [add_one_le_exp (-s)]
    have h2 : 0 ≤ 1 - exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    refine hb_mono (by positivity) ?_ (one_div_le_one_div_of_le (by norm_num) hq')
    rw [div_le_div_iff₀ (by positivity) hq0]
    nlinarith

end InfoTheory.PaperProofs.QaryDeletion
end
