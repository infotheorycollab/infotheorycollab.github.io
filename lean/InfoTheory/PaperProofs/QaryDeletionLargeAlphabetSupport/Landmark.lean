import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Gaps

/-! The random-landmark lower bound on the order entropy. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The gap of a unique non-landmark letter, and zero for other letters. -/
def gap (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) : ℕ :=
  if c a = false ∧ cnt x m a = 1 then ∑ i : Fb x a, m i * before (lmk x c m) i else 0

/-- Conditional probability of the observed gap. -/
def wt (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) : ℝ :=
  if c a = false ∧ cnt x m a = 1 then
    ((Finset.univ.filter fun i : Fb x a => before (lmk x c m) i = gap x c m a).card : ℝ) /
      Fintype.card (Fb x a) else 1

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

theorem fib_total (x : Fin n → α) (a : α) (b : Fb x a → ℕ) (g : ℕ) :
    (fib ν x a).real {v | ∑ i, v i = 1 ∧ ∑ i, v i * b i = g} =
      ((Finset.univ.filter fun i => b i = g).card : ℝ) / Fintype.card (Fb x a) *
        (fib ν x a).real {v | ∑ i, v i = 1} := by
  unfold fib
  rw [single_label, single_total]
  rcases Nat.eq_zero_or_pos (Fintype.card (Fb x a)) with h | h
  · have : (Finset.univ.filter fun i => b i = g).card = 0 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fb x a)) (fun i => b i = g)
      rw [Finset.card_univ, h] at this; omega
    rw [this]; simp
  · have h' : (Fintype.card (Fb x a) : ℝ) ≠ 0 := by positivity
    field_simp

theorem wt_pos (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) : 0 < wt x c m a := by
  unfold wt
  split
  · rename_i h
    obtain ⟨i, hi⟩ := (sum_one_iff _).mp h.2
    have hg : before (lmk x c m) i = gap x c m a := by
      unfold gap
      rw [ite_eq_left h]
      have e : ∀ k : Fb x a, m k = (Pi.single i 1 : Fb x a → ℕ) k := fun k => congrFun hi k
      simp only [e]
      simp [Pi.single_apply]
    have h1 : 0 < (Finset.univ.filter fun i : Fb x a => before (lmk x c m) i = gap x c m a).card :=
      Finset.card_pos.mpr ⟨i, by simp [hg]⟩
    have h2 : 0 < Fintype.card (Fb x a) := Fintype.card_pos_iff.mpr ⟨i⟩
    positivity
  · exact one_pos

/-- Conditional independence of the gaps given the landmark cells and the letter counts. -/
theorem gap_prob (x : Fin n → α) (c : α → Bool) (ω : Fin n → ℕ) :
    pr (iid ν n) (fun m => (gap x c m, (lmk x c m, cnt x m))) (gap x c ω, (lmk x c ω, cnt x ω)) =
      (∏ a, wt x c ω a) *
        pr (iid ν n) (fun m => (lmk x c m, cnt x m)) (lmk x c ω, cnt x ω) := by
  let E' : ∀ a, Set (Fb x a → ℕ) := fun a =>
    if c a = true then {v | v = fun i : Fb x a => ω i.1} else {v | ∑ i, v i = cnt x ω a}
  let E : ∀ a, Set (Fb x a → ℕ) := fun a =>
    if c a = false ∧ cnt x ω a = 1 then
      {v | ∑ i, v i = 1 ∧ ∑ i, v i * before (lmk x c ω) i = gap x c ω a} else E' a
  have k1 (m : Fin n → ℕ) : (lmk x c m = lmk x c ω ∧ cnt x m = cnt x ω) ↔
      ∀ a, blk x m a ∈ E' a := by
    constructor
    · rintro ⟨h1, h2⟩ a
      by_cases hc : c a = true
      · simp only [E', hc, ite_true, Set.mem_ofPred_eq]
        ext i
        have := congrFun h1 i
        simpa [lmk, i.2, hc, blk] using this
      · simp only [E', hc, ite_false, Set.mem_ofPred_eq]
        exact congrFun h2 a
    · intro h
      have h1 : lmk x c m = lmk x c ω := by
        ext i
        unfold lmk
        by_cases hc : c (x i) = true
        · have := h (x i)
          simp only [E', hc, ite_true, Set.mem_ofPred_eq] at this
          simpa [hc, blk] using congrFun this ⟨i, rfl⟩
        · simp [hc]
      refine ⟨h1, ?_⟩
      ext a
      have := h a
      by_cases hc : c a = true
      · simp only [E', hc, ite_true, Set.mem_ofPred_eq] at this
        exact Finset.sum_congr rfl fun i _ => congrFun this i
      · simp only [E', hc, ite_false, Set.mem_ofPred_eq] at this
        exact this
  have k2 (m : Fin n → ℕ) : (gap x c m = gap x c ω ∧ lmk x c m = lmk x c ω ∧ cnt x m = cnt x ω) ↔
      ∀ a, blk x m a ∈ E a := by
    constructor
    · rintro ⟨h0, h12⟩ a
      by_cases h : c a = false ∧ cnt x ω a = 1
      · simp only [E, h, and_self, ite_true, Set.mem_ofPred_eq]
        have h3 : cnt x m a = 1 := by rw [h12.2]; exact h.2
        refine ⟨h3, ?_⟩
        have h4 := congrFun h0 a
        rw [← h4, gap, ite_eq_left ⟨h.1, h3⟩, h12.1]
        rfl
      · simp only [E, h, ite_false]
        exact (k1 m).mp h12 a
    · intro h
      have h12 : lmk x c m = lmk x c ω ∧ cnt x m = cnt x ω := (k1 m).mpr fun a => by
        have := h a
        by_cases hh : c a = false ∧ cnt x ω a = 1
        · simp only [E, hh, and_self, ite_true, Set.mem_ofPred_eq] at this
          simp only [E', hh.1, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq, hh.2]
          exact this.1
        · simpa only [E, hh, ite_false] using this
      refine ⟨?_, h12⟩
      ext a
      have := h a
      by_cases hh : c a = false ∧ cnt x ω a = 1
      · simp only [E, hh, and_self, ite_true, Set.mem_ofPred_eq] at this
        rw [gap, ite_eq_left ⟨hh.1, by rw [h12.2]; exact hh.2⟩, h12.1]
        exact this.2
      · rw [gap, gap, ite_eq_right hh, ite_eq_right (by rw [h12.2]; exact hh)]
  have p1 : pr (iid ν n) (fun m => (lmk x c m, cnt x m)) (lmk x c ω, cnt x ω) =
      ∏ a, (fib ν x a).real (E' a) := by
    rw [← blk_prob ν x E', pr]
    congr 1
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
    exact k1 m
  have p2 : pr (iid ν n) (fun m => (gap x c m, (lmk x c m, cnt x m)))
      (gap x c ω, (lmk x c ω, cnt x ω)) = ∏ a, (fib ν x a).real (E a) := by
    rw [← blk_prob ν x E, pr]
    congr 1
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
    exact k2 m
  rw [p1, p2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : c a = false ∧ cnt x ω a = 1
  · simp only [E, E', wt, h, and_self, ite_true, Bool.false_eq_true, ite_false]
    exact fib_total x a _ _
  · simp only [E, wt, h, ite_false, one_mul]

theorem bdd_integrable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (K : ℝ) (h : ∀ ω, |f ω| ≤ K) : Integrable f μ :=
  (integrable_const K).mono' .of_discrete (.of_forall h)

theorem real_eq_integral {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : Ω → Prop) [DecidablePred p] :
    μ.real {ω | p ω} = ∫ ω, (if p ω then (1:ℝ) else 0) ∂μ := by
  rw [← integral_indicator_one .of_discrete]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp [Set.indicator]

/-- Real-valued indicator of a proposition. -/
def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg q
theorem ind_cast (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℕ) : ℝ) = ind p := by
  by_cases h : p <;> simp [ind, h]

section indicators
variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

theorem ind_integrable (p : Ω → Prop) : Integrable (fun ω => ind (p ω)) μ :=
  bdd_integrable _ 1 fun ω => by rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _

theorem real_eq_ind (p : Ω → Prop) : μ.real {ω | p ω} = ∫ ω, ind (p ω) ∂μ := by
  classical exact real_eq_integral p

theorem ind_sum {ι : Type*} [Fintype ι] (p : ι → Ω → Prop) :
    Integrable (fun ω => ∑ i, ind (p i ω)) μ ∧
    ∫ ω, ∑ i, ind (p i ω) ∂μ = ∑ i, μ.real {ω | p i ω} := by
  refine ⟨integrable_finsetSum _ fun i _ => ind_integrable _, ?_⟩
  rw [integral_finsetSum _ fun i _ => ind_integrable _]
  exact Finset.sum_congr rfl fun i _ => (real_eq_ind _).symm

theorem ind_sum₂ {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → κ → Ω → Prop) :
    Integrable (fun ω => ∑ i, ∑ k, ind (p i k ω)) μ ∧
    ∫ ω, ∑ i, ∑ k, ind (p i k ω) ∂μ = ∑ i, ∑ k, μ.real {ω | p i k ω} := by
  refine ⟨integrable_finsetSum _ fun i _ => (ind_sum _).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (ind_sum _).1]
  exact Finset.sum_congr rfl fun i _ => (ind_sum _).2
end indicators

theorem wt_le_one (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) : wt x c m a ≤ 1 := by
  unfold wt
  split
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  · exact le_rfl

/-- The order entropy is at least the expected conditional gap collisions. -/
theorem order_ge_wt [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (x : Fin n → α) (c : α → Bool) :
    ∫ m, ∑ a, (1 - wt x c m a) ∂(iid ν n) ≤
      ent (iid ν n) (copies x) - ent (iid ν n) (cnt x) := by
  have hid : FinEnt (iid ν n) (fun t : Fin n → ℕ => t) := finEnt_counts hν
  have hY : FinEnt (iid ν n) (copies x) := finEnt_copies hν x
  have hLN : FinEnt (iid ν n) (fun m => (lmk x c m, cnt x m)) :=
    finEnt_comp _ hid (fun m => (lmk x c m, cnt x m))
  have hG : FinEnt (iid ν n) (fun m => (gap x c m, (lmk x c m, cnt x m))) :=
    finEnt_comp _ hid (fun m => (gap x c m, (lmk x c m, cnt x m)))
  let ψ : List α → α → ℕ := fun y a => y.count a
  have hψ (m : Fin n → ℕ) : ψ (copies x m) = cnt x m := by ext a; exact (cnt_copies x m a).symm
  have hYN : FinEnt (iid ν n) (fun m => (copies x m, cnt x m)) := by
    have := finEnt_comp _ hY (fun y => (y, ψ y))
    simpa only [hψ] using this
  have hYN2 : ent (iid ν n) (fun m => (copies x m, cnt x m)) ≤ ent (iid ν n) (copies x) := by
    have := ent_comp_le _ hY (fun y => (y, ψ y))
    simpa only [hψ] using this
  obtain ⟨s1, s2⟩ := submodular hYN hLN
  let Ψ : List α × (Fin n → ℕ) × (α → ℕ) → (α → ℕ) × (Fin n → ℕ) × (α → ℕ) := fun t =>
    (fun a => if c a = false ∧ t.2.2 a = 1 then gapOf c a t.1 else 0, t.2)
  have hΨ (m : Fin n → ℕ) : Ψ (copies x m, (lmk x c m, cnt x m)) =
      (gap x c m, (lmk x c m, cnt x m)) := by
    simp only [Ψ, Prod.mk.injEq, and_true]
    ext a
    unfold gap
    by_cases h : c a = false ∧ cnt x m a = 1
    · rw [ite_eq_left h, ite_eq_left h, gapOf_copies x c m a h.1 (by rw [← cnt_eq]; exact h.2),
        ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
    · rw [ite_eq_right h, ite_eq_right h]
  have s3 := ent_comp_le _ s1 Ψ
  simp only [hΨ] at s3
  have hi1 := (finEnt_iff _ _).mp hG
  have hi2 := (finEnt_iff _ _).mp hLN
  have key : ∫ m, ∑ a, (1 - wt x c m a) ∂(iid ν n) ≤
      ent (iid ν n) (fun m => (gap x c m, (lmk x c m, cnt x m))) -
        ent (iid ν n) (fun m => (lmk x c m, cnt x m)) := by
    rw [ent_eq, ent_eq, ← integral_sub hi1 hi2]
    refine integral_mono_ae (bdd_integrable _ (∑ _a : α, 1) fun m => ?_) (hi1.sub hi2) ?_
    · rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => sub_nonneg.mpr (wt_le_one x c m a))]
      exact Finset.sum_le_sum fun a _ => by linarith [wt_pos x c m a]
    · filter_upwards [ae_pr_pos (iid ν n) (fun m => (lmk x c m, cnt x m))] with m hm
      simp only [sur]
      rw [gap_prob x c m, log_mul (Finset.prod_pos fun a _ => wt_pos x c m a).ne' hm.ne',
        log_prod fun a _ => (wt_pos x c m a).ne']
      have : ∑ a, (1 - wt x c m a) ≤ -∑ a, log (wt x c m a) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun a _ => by linarith [log_le_sub_one_of_pos (wt_pos x c m a)]
      linarith
  linarith

theorem sum_Fb (x : Fin n → α) (a : α) (f : Fin n → ℝ) :
    ∑ i : Fb x a, f i = ∑ i, if x i = a then f i else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl)

theorem gap_single (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) (hc : c a = false)
    (i : Fb x a) (h : blk x m a = Pi.single i 1) :
    cnt x m a = 1 ∧ gap x c m a = before (lmk x c m) i := by
  have h1 : cnt x m a = 1 := (sum_one_iff (blk x m a)).mpr ⟨i, h⟩
  refine ⟨h1, ?_⟩
  rw [gap, ite_eq_left ⟨hc, h1⟩]
  have e : ∀ k : Fb x a, m k = (Pi.single i 1 : Fb x a → ℕ) k := fun k => congrFun h k
  simp only [e]
  simp [Pi.single_apply]

open Classical in
theorem wt_ge_hits (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) (hc : c a = false) :
    (∑ i : Fb x a, ∑ i' : Fb x a, ind (blk x m a = Pi.single i 1 ∧
      (sepc x c m i i' ∨ sepc x c m i' i))) / Fintype.card (Fb x a) ≤
      1 - wt x c m a := by
  by_cases h : ∃ i : Fb x a, blk x m a = Pi.single i 1
  · obtain ⟨i, hi⟩ := h
    obtain ⟨h1, h2⟩ := gap_single x c m a hc i hi
    have hk : (0:ℝ) < Fintype.card (Fb x a) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    rw [wt, ite_eq_left ⟨hc, h1⟩, h2, le_sub_iff_add_le, ← add_div, div_le_one hk]
    have e : ∀ k : Fb x a, (∑ i' : Fb x a, ind (blk x m a = Pi.single k 1 ∧
        (sepc x c m k i' ∨ sepc x c m i' k))) = if k = i then
        ((Finset.univ.filter fun i' : Fb x a => sepc x c m i i' ∨ sepc x c m i' i).card : ℝ)
          else 0 := fun k => by
      by_cases hk : k = i
      · subst hk; simp [hi, ind, Finset.sum_ite]
      · have : blk x m a ≠ Pi.single k 1 := fun h => by
          have := congrFun (hi.symm.trans h) k
          simp [Pi.single_apply, hk] at this
        simp [this, hk, ind]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · exact_mod_cast Finset.card_le_univ _
    · rw [Finset.disjoint_filter]
      rintro k - (h | h) h3
      · exact absurd h3 (before_lt x c m h).ne'
      · exact absurd h3 (before_lt x c m h).ne
  · push Not at h
    simp only [h, false_and, ind_neg not_false, Finset.sum_const_zero, zero_div]
    linarith [wt_le_one x c m a]

/-- Probability that all copies of `a` form one given cell. -/
def oneProb (ν : Measure ℕ) (x : Fin n → α) (a : α) : ℝ :=
  ν.real {1} * ν.real {0} ^ (Fintype.card (Fb x a) - 1)

theorem blk_single (x : Fin n → α) (a : α) (i : Fb x a) :
    (iid ν n).real {m | blk x m a = Pi.single i 1} = oneProb ν x a := by
  let E : ∀ b, Set (Fb x b → ℕ) := Function.update (fun _ => Set.univ) a {Pi.single i 1}
  have hEa : E a = {Pi.single i 1} := Function.update_self _ _ _
  have hEb (b : α) (hb : b ≠ a) : E b = Set.univ := Function.update_of_ne hb _ _
  have h := blk_prob ν x E
  have e : {m : Fin n → ℕ | ∀ b, blk x m b ∈ E b} = {m | blk x m a = Pi.single i 1} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have := h a
      rw [hEa] at this
      exact this
    · intro h b
      by_cases hb : b = a
      · subst hb; rw [hEa]; exact h
      · rw [hEb b hb]; trivial
  rw [e] at h
  rw [h, Finset.prod_eq_single a]
  · rw [hEa]; exact single_prob ν i
  · intro b _ hb
    rw [hEb b hb]; simp
  · simp

theorem oneProb_nonneg (x : Fin n → α) (a : α) : 0 ≤ oneProb ν x a :=
  mul_nonneg measureReal_nonneg (pow_nonneg measureReal_nonneg _)

theorem wt_integral (x : Fin n → α) (c : α → Bool) (a : α) (hc : c a = false) :
    oneProb ν x a / Fintype.card (Fb x a) * ∑ i : Fb x a, ∑ i' : Fb x a,
      (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} ≤
      ∫ m, (1 - wt x c m a) ∂(iid ν n) := by
  have hind (i i' : Fb x a) : (iid ν n).real {m | blk x m a = Pi.single i 1 ∧
      (sepc x c m i i' ∨ sepc x c m i' i)} =
      oneProb ν x a * (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} := by
    have hd : Disjoint (Finset.univ.filter fun j => x j = a) (Finset.univ.filter fun j => x j ≠ a) :=
      Finset.disjoint_filter_filter_not _ _ _
    have hA : ∀ m m' : Fin n → ℕ, (∀ j ∈ (Finset.univ.filter fun j => x j = a), m j = m' j) →
        (m ∈ {m : Fin n → ℕ | blk x m a = Pi.single i 1} ↔
          m' ∈ {m : Fin n → ℕ | blk x m a = Pi.single i 1}) := by
      intro m m' h
      have : blk x m a = blk x m' a := by
        ext j; exact h j (by simp [j.2])
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, this]
    have hB : ∀ m m' : Fin n → ℕ, (∀ j ∈ (Finset.univ.filter fun j => x j ≠ a), m j = m' j) →
        (m ∈ {m : Fin n → ℕ | sepc x c m i i' ∨ sepc x c m i' i} ↔
          m' ∈ {m : Fin n → ℕ | sepc x c m i i' ∨ sepc x c m i' i}) := by
      intro m m' h
      have e : ∀ j, c (x j) = true → m j = m' j := fun j hj =>
        h j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hh; simp [hh, hc] at hj)
      have e2 : ∀ i i', sepc x c m i i' ↔ sepc x c m' i i' := fun i i' => by
        constructor
        · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, h1, h2, h3, e j h3 ▸ h4⟩
        · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, h1, h2, h3, (e j h3).symm ▸ h4⟩
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e2, e2]
    have h := indep_events ν hd hA hB
    rw [blk_single x a i] at h
    exact h
  obtain ⟨i1, i2⟩ := ind_sum₂ (μ := iid ν n) fun (i i' : Fb x a) (m : Fin n → ℕ) =>
    blk x m a = Pi.single i 1 ∧ (sepc x c m i i' ∨ sepc x c m i' i)
  have h1 := integral_mono (μ := iid ν n) (i1.div_const (Fintype.card (Fb x a) : ℝ))
    (bdd_integrable (fun m => 1 - wt x c m a) 1 fun m => by
      rw [abs_of_nonneg (by linarith [wt_le_one x c m a])]; linarith [wt_pos x c m a])
    (fun m => wt_ge_hits x c m a hc)
  rw [integral_div, i2] at h1
  refine le_trans (le_of_eq ?_) h1
  simp_rw [hind, ← Finset.mul_sum]
  ring

/-- One quarter of all colourings give two prescribed letters prescribed colours. -/
theorem colour_count {a b : α} (h : a ≠ b) :
    4 * (Finset.univ.filter fun c : α → Bool => c a = false ∧ c b = true).card =
      2 ^ Fintype.card α := by
  have e : (Finset.univ.filter fun c : α → Bool => c a = false ∧ c b = true) =
      Fintype.piFinset fun d => if d = a then {false} else if d = b then {true} else Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ d
      by_cases h3 : d = a
      · simp [h3, h1]
      · by_cases h4 : d = b
        · subst h4; simp [h3, h2]
        · simp [h3, h4]
    · intro h1
      have h2 := h1 a
      have h3 := h1 b
      simp [h.symm] at h2 h3
      exact ⟨h2, h3⟩
  rw [e, Fintype.card_piFinset]
  have e1 : (2 ^ Fintype.card α : ℕ) = ∏ _d : α, 2 := by simp
  have e2 : (4:ℕ) = (∏ d : α, if d = a then 2 else 1) * ∏ d : α, if d = b then 2 else 1 := by
    simp
  rw [e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  by_cases h3 : d = a
  · subst h3; simp [h]
  · by_cases h4 : d = b
    · simp only [h3, h4, ite_false, ite_true, ite_eq_right (h4 ▸ h3 : ¬ b = a)]
      simp
    · simp [h3, h4]

theorem colour_average (x : Fin n → α) (a : α) (i i' : Fin n) :
    2 ^ Fintype.card α / 4 * (iid ν n).real {m | sep x a m i i' ∨ sep x a m i' i} ≤
      ∑ c : α → Bool, if c a = false then
        (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} else 0 := by
  have e (c : α → Bool) : (if c a = false then
      (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} else 0) =
      (iid ν n).real {m | c a = false ∧ (sepc x c m i i' ∨ sepc x c m i' i)} := by
    by_cases h : c a = false
    · simp only [h, ite_true, true_and]
    · simp [h]
  obtain ⟨i1, i2⟩ := ind_sum (μ := iid ν n) fun (c : α → Bool) (m : Fin n → ℕ) =>
    c a = false ∧ (sepc x c m i i' ∨ sepc x c m i' i)
  simp_rw [e]
  rw [← i2, real_eq_ind, ← integral_const_mul]
  refine integral_mono ((ind_integrable _).const_mul _) i1 fun m => ?_
  simp only
  by_cases h : sep x a m i i' ∨ sep x a m i' i
  · obtain ⟨j, hj, hall⟩ : ∃ j, x j ≠ a ∧ ∀ c : α → Bool, c (x j) = true →
        (sepc x c m i i' ∨ sepc x c m i' i) := by
      rcases h with ⟨j, h1, h2, h3, h4⟩ | ⟨j, h1, h2, h3, h4⟩
      · exact ⟨j, h3, fun c hc => Or.inl ⟨j, h1, h2, hc, h4⟩⟩
      · exact ⟨j, h3, fun c hc => Or.inr ⟨j, h1, h2, hc, h4⟩⟩
    have h1 := colour_count hj.symm
    have h2 : (2:ℝ) ^ Fintype.card α / 4 =
        (Finset.univ.filter fun c : α → Bool => c a = false ∧ c (x j) = true).card := by
      rw [div_eq_iff (by norm_num)]; exact_mod_cast (by omega :
        2 ^ Fintype.card α = (Finset.univ.filter fun c : α → Bool =>
          c a = false ∧ c (x j) = true).card * 4)
    rw [ind_pos h, mul_one, h2, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with h3
    · rw [ind_pos ⟨h3.1, hall c h3.2⟩]
    · exact ind_nonneg _
  · rw [ind_neg h, mul_zero]
    exact Finset.sum_nonneg fun c _ => ind_nonneg _

/-- Random-landmark bound in terms of separated pairs. -/
theorem order_ge_pairs [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (x : Fin n → α) :
    ∑ a, oneProb ν x a / (4 * Fintype.card (Fb x a)) * ∑ i : Fb x a, ∑ i' : Fb x a,
      (iid ν n).real {m | sep x a m i i' ∨ sep x a m i' i} ≤
      ent (iid ν n) (copies x) - ent (iid ν n) (cnt x) := by
  set R := ent (iid ν n) (copies x) - ent (iid ν n) (cnt x) with hR
  let q : (α → Bool) → α → ℝ := fun c a => if c a = false then
    oneProb ν x a / Fintype.card (Fb x a) * ∑ i : Fb x a, ∑ i' : Fb x a,
      (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} else 0
  have h1 (c : α → Bool) : ∑ a, q c a ≤ R := by
    refine le_trans ?_ (order_ge_wt hν x c)
    rw [integral_finsetSum _ fun a _ => bdd_integrable (fun m => 1 - wt x c m a) 1 fun m => by
      rw [abs_of_nonneg (by linarith [wt_le_one x c m a])]; linarith [wt_pos x c m a]]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [q]
    split_ifs with h
    · exact wt_integral x c a h
    · exact integral_nonneg fun m => by have := wt_le_one x c m a; simp only [Pi.zero_apply]; linarith
  have h2 : ∑ c, ∑ a, q c a ≤ 2 ^ Fintype.card α * R := by
    refine (Finset.sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
    simp
  rw [Finset.sum_comm] at h2
  have h3 (a : α) : 2 ^ Fintype.card α * (oneProb ν x a / (4 * Fintype.card (Fb x a)) *
      ∑ i : Fb x a, ∑ i' : Fb x a, (iid ν n).real {m | sep x a m i i' ∨ sep x a m i' i}) ≤
      ∑ c, q c a := by
    have e : ∑ c, q c a = oneProb ν x a / Fintype.card (Fb x a) * ∑ i : Fb x a, ∑ i' : Fb x a,
        ∑ c : α → Bool, if c a = false then
          (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} else 0 := by
      have e1 (c : α → Bool) : q c a = oneProb ν x a / Fintype.card (Fb x a) *
          ∑ i : Fb x a, ∑ i' : Fb x a, if c a = false then
          (iid ν n).real {m | sepc x c m i i' ∨ sepc x c m i' i} else 0 := by
        simp only [q]; split_ifs with h <;> simp
      simp_rw [e1]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [e]
    have h4 := Finset.sum_le_sum fun (i : Fb x a) (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun (i' : Fb x a) (_ : i' ∈ Finset.univ) =>
        colour_average (ν := ν) x a i i'
    simp only [← Finset.mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left h4
      (div_nonneg (oneProb_nonneg (ν := ν) x a) (Nat.cast_nonneg (Fintype.card (Fb x a))))
    refine le_trans (le_of_eq ?_) h5
    rw [← div_div, div_right_comm]
    ring
  have h4 := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h3 a).trans h2
  rw [← Finset.mul_sum] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem extra_mean (x : Fin n → α) (a : α) :
    ∫ m, (extra a (copies x m) : ℝ) ∂(iid ν n) ≤ (1 - ν.real {0}) ^ 2 / 2 *
      ∑ i : Fb x a, ∑ i' : Fb x a, (iid ν n).real {m | sep x a m i i' ∨ sep x a m i' i} := by
  let s : Fin n → Fin n → ℝ := fun i i' => (iid ν n).real {m | sep x a m i i' ∨ sep x a m i' i}
  let g : Fin n → Fin n → ℝ := fun i i' =>
    if i < i' ∧ x i = a ∧ x i' = a then (iid ν n).real {m | sep x a m i i'} else 0
  have hocc (i : Fin n) : (iid ν n).real {m | 0 < m i} = 1 - ν.real {0} := by
    have h := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
    have e : {m : Fin n → ℕ | 0 < m i} = Function.eval i ⁻¹' ({0}ᶜ : Set ℕ) := by
      ext m; simp [Nat.pos_iff_ne_zero]
    rw [← probReal_compl_eq_one_sub (MeasurableSet.singleton 0)]
    nth_rw 2 [← h]
    rw [e, measureReal_def, measureReal_def, Measure.map_apply .of_discrete .of_discrete]
    rfl
  have hpair (i i' : Fin n) : (iid ν n).real {m | i < i' ∧ x i = a ∧ x i' = a ∧ 0 < m i ∧ 0 < m i' ∧
      sep x a m i i'} = (1 - ν.real {0}) ^ 2 * g i i' := by
    by_cases h : i < i' ∧ x i = a ∧ x i' = a
    · have e : {m : Fin n → ℕ | i < i' ∧ x i = a ∧ x i' = a ∧ 0 < m i ∧ 0 < m i' ∧
          sep x a m i i'} = {m | 0 < m i} ∩ ({m | 0 < m i'} ∩ {m | sep x a m i i'}) := by
        ext m; simp [h]
      have hsep : ∀ m m' : Fin n → ℕ, (∀ j, x j ≠ a → m j = m' j) →
          (sep x a m i i' → sep x a m' i i') := by
        rintro m m' he ⟨j, h1, h2, h3, h4⟩; exact ⟨j, h1, h2, h3, he j h3 ▸ h4⟩
      rw [e, indep_events ν (S := {i}) (T := {i}ᶜ) (disjoint_compl_right),
        indep_events ν (S := {i'}) (T := Finset.univ.filter fun j => x j ≠ a), hocc, hocc]
      · simp only [g, h, and_self, ite_true]; ring
      · rw [Finset.disjoint_singleton_left]; simp [h.2.2]
      · intro m m' he; simp [he i' (by simp)]
      · intro m m' he
        exact ⟨hsep m m' fun j hj => he j (by simp [hj]),
          hsep m' m fun j hj => (he j (by simp [hj])).symm⟩
      · intro m m' he; simp [he i (by simp)]
      · intro m m' he
        have h1 : m i' = m' i' := he i' (by simp [h.1.ne'])
        have h2 : ∀ j, x j ≠ a → m j = m' j := fun j hj => he j (by
          simp only [Finset.mem_compl, Finset.mem_singleton]; rintro rfl; exact hj h.2.1)
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h1]
        exact and_congr_right fun _ => ⟨hsep m m' h2, hsep m' m fun j hj => (h2 j hj).symm⟩
    · have e : {m : Fin n → ℕ | i < i' ∧ x i = a ∧ x i' = a ∧ 0 < m i ∧ 0 < m i' ∧
          sep x a m i i'} = ∅ := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; tauto
      simp only [g, h, ite_false, mul_zero, e, measureReal_empty]
  have h1 : ∫ m, (extra a (copies x m) : ℝ) ∂(iid ν n) ≤
      (1 - ν.real {0}) ^ 2 * ∑ i, ∑ i', g i i' := by
    obtain ⟨i1, i2⟩ := ind_sum₂ (μ := iid ν n) fun (i i' : Fin n) (m : Fin n → ℕ) =>
      i < i' ∧ x i = a ∧ x i' = a ∧ 0 < m i ∧ 0 < m i' ∧ sep x a m i i'
    have e (m : Fin n → ℕ) : (pairs x a m : ℝ) = ∑ i, ∑ i', ind (i < i' ∧ x i = a ∧ x i' = a ∧
        0 < m i ∧ 0 < m i' ∧ sep x a m i i') := by
      unfold pairs
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      by_cases h : i < i' ∧ x i = a ∧ x i' = a ∧ 0 < m i ∧ 0 < m i' ∧ sep x a m i i'
      · rw [ind_pos h, ite_eq_left h, Nat.cast_one]
      · rw [ind_neg h, ite_eq_right h, Nat.cast_zero]
    have hpi : Integrable (fun m => (pairs x a m : ℝ)) (iid ν n) := by
      simp_rw [e]; exact i1
    have h2 : ∫ m, (pairs x a m : ℝ) ∂(iid ν n) = (1 - ν.real {0}) ^ 2 * ∑ i, ∑ i', g i i' := by
      simp_rw [e]
      rw [i2]
      simp_rw [hpair, ← Finset.mul_sum]
    rw [← h2]
    refine integral_mono (hpi.mono' .of_discrete (.of_forall fun m => ?_)) hpi fun m => ?_
    · rw [Real.norm_natCast]; exact_mod_cast extra_le_pairs x a m
    · exact_mod_cast extra_le_pairs x a m
  have h3 : 2 * ∑ i, ∑ i', g i i' ≤ ∑ i : Fb x a, ∑ i' : Fb x a, s i i' := by
    have e1 : ∑ i : Fb x a, ∑ i' : Fb x a, s i i' =
        ∑ i, ∑ i', if x i = a ∧ x i' = a then s i i' else 0 := by
      rw [sum_Fb x a fun i => ∑ i' : Fb x a, s i i']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_Fb x a fun i' => s i i']
      by_cases h : x i = a <;> simp [h]
    have e2 : ∑ i, ∑ i', g i i' = ∑ i, ∑ i', g i' i := Finset.sum_comm
    have e3 : 2 * ∑ i, ∑ i', g i i' = ∑ i, ∑ i', (g i i' + g i' i) := by
      simp only [Finset.sum_add_distrib]; rw [← e2]; ring
    rw [e1, e3]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
    have m1 : (iid ν n).real {m | sep x a m i i'} ≤ s i i' :=
      measureReal_mono fun m hm => Or.inl hm
    have m2 : (iid ν n).real {m | sep x a m i' i} ≤ s i i' :=
      measureReal_mono fun m hm => Or.inr hm
    have m3 : 0 ≤ s i i' := measureReal_nonneg
    simp only [g]
    by_cases hx : x i = a ∧ x i' = a
    · rcases lt_trichotomy i i' with h | h | h
      · simp [hx, h, h.not_gt, m1]
      · subst h; simp [hx, m3]
      · simp [hx, h, h.not_gt, m2]
    · have h4 : ¬ (x i' = a ∧ x i = a) := fun h => hx h.symm
      simp [hx, h4]
  have hu : 0 ≤ (1 - ν.real {0}) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left h3 hu
  change _ ≤ (1 - ν.real {0}) ^ 2 / 2 * ∑ i : Fb x a, ∑ i' : Fb x a, s i i'
  linarith

/-- Random-landmark order-entropy inequality for the Poisson-copy channel: with letter masses
`x_a = λ |{i : x_i = a}|`, `H(Y | N) ≥ ∑_a e^{-x_a}/(2 x_a) E[S_a]`. -/
theorem landmark [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {r : ℝ≥0} (hr : 0 < r) (x : Fin n → α) :
    ∑ a, exp (-(r * Fintype.card (Fb x a))) / (2 * (r * Fintype.card (Fb x a))) *
      ∫ m, (extra a (copies x m) : ℝ) ∂(iid (poissonMeasure r) n) ≤
      ent (iid (poissonMeasure r) n) (copies x) - ent (iid (poissonMeasure r) n) (cnt x) := by
  classical
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (order_ge_pairs (pois_integrable r) x)
  set k := Fintype.card (Fb x a) with hk
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h]; simp
  · have hk' : (0:ℝ) < k := by exact_mod_cast h
    have h1 := extra_mean (ν := poissonMeasure r) x a
    set S := ∑ i : Fb x a, ∑ i' : Fb x a,
      (iid (poissonMeasure r) n).real {m | sep x a m i i' ∨ sep x a m i' i}
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have hu : 1 - (poissonMeasure r).real {0} ≤ r := by
      rw [← occ_eq]; exact (pois_occ_lt hr).le
    have hu0 : 0 ≤ 1 - (poissonMeasure r).real {0} := by
      rw [← occ_eq]; exact (pois_occ_pos hr).le
    have h2 : (1 - (poissonMeasure r).real {0}) ^ 2 / 2 * S ≤ r ^ 2 / 2 * S := by
      refine mul_le_mul_of_nonneg_right ?_ hS
      have := pow_le_pow_left₀ hu0 hu 2
      linarith
    have h3 : oneProb (poissonMeasure r) x a = r * exp (-(r * k)) := by
      unfold oneProb
      rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, ← hk]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hj]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_one, pow_zero, Nat.factorial_one,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      rw [← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
      push_cast
      rw [mul_comm]; congr 2; ring
    rw [h3]
    calc _ ≤ exp (-(r * k)) / (2 * (r * k)) * (r ^ 2 / 2 * S) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by field_simp; ring

end InfoTheory.PaperProofs.QaryDeletion
end
