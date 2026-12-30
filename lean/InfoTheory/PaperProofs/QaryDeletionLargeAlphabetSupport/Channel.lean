import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Concat
import Mathlib.Analysis.Subadditive

/-! Block information of a repeat channel, its limit, and the finite-block sandwich. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- `max I(X^n; Y)` over input laws, in nats, for the repeat channel with count law `ν`. -/
def J (α : Type*) [Fintype α] [MeasurableSpace α] (ν : Measure ℕ) (n : ℕ) : ℝ :=
  sSup {r | ∃ P : Measure (Fin n → α), IsProbabilityMeasure P ∧ r = info P (iid ν n) copies}

/-- Entropy of the output length of an `n`-letter block. -/
def HK (ν : Measure ℕ) (n : ℕ) : ℝ := ent (iid ν n) (fun t => ∑ i, t i)

/-- Mean number of copies per letter. -/
def mean (ν : Measure ℕ) : ℝ := ∫ k, (k : ℝ) ∂ν

theorem mean_nonneg : 0 ≤ mean ν := integral_nonneg fun _ => Nat.cast_nonneg _

section one
variable (hν : Integrable (fun k : ℕ => (k : ℝ)) ν)
include hν

theorem coord_integrable (n : ℕ) (i : Fin n) :
    Integrable (fun t : Fin n → ℕ => (t i : ℝ)) (iid ν n) :=
  (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable hν

theorem coord_mean (n : ℕ) (i : Fin n) : ∫ t, (t i : ℝ) ∂(iid ν n) = mean ν := by
  have h := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  unfold mean
  nth_rw 2 [← h]
  rw [integral_map .of_discrete .of_discrete]
  rfl

theorem total_integrable (n : ℕ) :
    Integrable (fun t : Fin n → ℕ => ((∑ i, t i : ℕ) : ℝ)) (iid ν n) := by
  push_cast
  exact integrable_finsetSum _ fun i _ => coord_integrable hν n i

theorem total_mean (n : ℕ) : ∫ t, ((∑ i, t i : ℕ) : ℝ) ∂(iid ν n) = n * mean ν := by
  push_cast
  rw [integral_finsetSum _ fun i _ => coord_integrable hν n i]
  simp [coord_mean hν]

theorem finEnt_total (n : ℕ) : FinEnt (iid ν n) (fun t => ∑ i, t i) :=
  finEnt_nat (total_integrable hν n)

theorem finEnt_copies {n : ℕ} (x : Fin n → α) : FinEnt (iid ν n) (copies x) :=
  finEnt_words (by simpa only [copies_length] using total_integrable hν n)

theorem out_integrable {n : ℕ} (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    Integrable (fun z : (Fin n → α) × (Fin n → ℕ) => ((copies z.1 z.2).length : ℝ))
      (P.prod (iid ν n)) := by
  simp only [copies_length]
  exact (total_integrable hν n).comp_snd P

/-- `I(X;Y) ≤ E|Y| log q`: the output length alone carries no information. -/
theorem info_le_mean {n : ℕ} (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    info P (iid ν n) copies ≤ n * mean ν * log (Fintype.card α) := by
  have h := ent_words_le (out_integrable hν P)
  have h1 : ent (P.prod (iid ν n)) (fun z => (copies z.1 z.2).length) = HK ν n := by
    simp only [copies_length]
    exact ent_snd (X := fun t : Fin n → ℕ => ∑ i, t i)
  have h2 : ∫ z : (Fin n → α) × (Fin n → ℕ), ((copies z.1 z.2).length : ℝ) ∂(P.prod (iid ν n)) =
      n * mean ν := by
    simp only [copies_length]
    rw [← total_mean hν n]
    simpa using integral_fun_snd (μ := P) (ν := iid ν n)
      (fun t : Fin n → ℕ => ((∑ i, t i : ℕ) : ℝ))
  have h3 (x : Fin n → α) : HK ν n ≤ ent (iid ν n) (copies x) := by
    have := ent_comp_le (iid ν n) (finEnt_copies hν x) (fun l => l.length)
    simp only [copies_length] at this
    exact this
  have h4 : HK ν n ≤ ∫ x, ent (iid ν n) (copies x) ∂P := by
    have := integral_mono (μ := P) (integrable_const (HK ν n)) (integral_fin _) h3
    simpa using this
  rw [h1, h2] at h
  unfold info
  linarith

theorem J_bdd (n : ℕ) : BddAbove {r | ∃ P : Measure (Fin n → α), IsProbabilityMeasure P ∧
    r = info P (iid ν n) copies} := by
  refine ⟨n * mean ν * log (Fintype.card α), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact info_le_mean hν P

omit hν in
theorem J_nonempty (n : ℕ) : {r | ∃ P : Measure (Fin n → α), IsProbabilityMeasure P ∧
    r = info P (iid ν n) copies}.Nonempty :=
  ⟨_, Measure.dirac (fun _ => Classical.arbitrary α), inferInstance, rfl⟩

theorem info_le_J {n : ℕ} (P : Measure (Fin n → α)) [hP : IsProbabilityMeasure P] :
    info P (iid ν n) copies ≤ J α ν n := le_csSup (J_bdd hν n) ⟨P, hP, rfl⟩

theorem J_le (n : ℕ) : J α ν n ≤ n * mean ν * log (Fintype.card α) := by
  refine csSup_le (J_nonempty n) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact info_le_mean hν P

theorem J_nonneg (n : ℕ) : 0 ≤ J α ν n := by
  obtain ⟨_, P, hP, rfl⟩ := J_nonempty (α := α) (ν := ν) n
  exact (info_nonneg (finEnt_mix (finEnt_copies hν)).2).trans (info_le_J hν P)

omit hν in
theorem pr_append {a b : ℕ} (x : Fin (a + b) → α) (c : List α) :
    pr (iid ν (a + b)) (copies x) c = pr ((iid ν a).prod (iid ν b))
      (fun z => copies (x ∘ Fin.castAdd b) z.1 ++ copies (x ∘ Fin.natAdd a) z.2) c := by
  rw [← iid_append, pr_map]
  congr 1
  ext1 z
  rw [copies_append]
  congr 2 <;> ext i <;> simp

omit hν in
instance map_prob {β γ : Type*} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ] (P : Measure β) [IsProbabilityMeasure P] (g : β → γ) :
    IsProbabilityMeasure (P.map g) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

theorem info_append_le {a b : ℕ} (P : Measure (Fin (a + b) → α)) [IsProbabilityMeasure P] :
    info P (iid ν (a + b)) copies ≤ J α ν a + J α ν b := by
  rw [info_law (P := P) (f := copies) pr_append]
  refine (concat_upper (fun x => finEnt_copies hν _) (fun x => finEnt_copies hν _)).trans ?_
  have h1 := info_input (P := P) (μ := iid ν a) (fun x : Fin (a+b) → α => x ∘ Fin.castAdd b) copies
  have h2 := info_input (P := P) (μ := iid ν b) (fun x : Fin (a+b) → α => x ∘ Fin.natAdd a) copies
  rw [h1, h2]
  exact add_le_add (info_le_J hν _) (info_le_J hν _)

set_option maxHeartbeats 400000 in
theorem J_subadditive : Subadditive (J α ν) := fun a b => by
  refine csSup_le (J_nonempty _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact info_append_le hν P

/-- Superadditivity up to the entropy of one block length. -/
theorem J_super (a b : ℕ) : J α ν a + J α ν b ≤ J α ν (a + b) + HK ν a := by
  suffices h : ∀ (P₁ : Measure (Fin a → α)) (P₂ : Measure (Fin b → α)), IsProbabilityMeasure P₁ →
      IsProbabilityMeasure P₂ → info P₁ (iid ν a) copies + info P₂ (iid ν b) copies ≤
        J α ν (a + b) + HK ν a by
    have h1 : ∀ P₁ : Measure (Fin a → α), IsProbabilityMeasure P₁ →
        J α ν b ≤ J α ν (a + b) + HK ν a - info P₁ (iid ν a) copies := fun P₁ hP₁ => by
      refine csSup_le (J_nonempty _) ?_
      rintro _ ⟨P₂, hP₂, rfl⟩
      linarith [h P₁ P₂ hP₁ hP₂]
    have : J α ν a ≤ J α ν (a + b) + HK ν a - J α ν b := by
      refine csSup_le (J_nonempty _) ?_
      rintro _ ⟨P₁, hP₁, rfl⟩
      linarith [h1 P₁ hP₁]
    linarith
  intro P₁ P₂ hP₁ hP₂
  have hJ := info_le_J hν ((P₁.prod P₂).map fun x => Fin.append x.1 x.2)
  rw [← info_input (P := P₁.prod P₂) (fun x => Fin.append x.1 x.2) copies] at hJ
  have e : info (P₁.prod P₂) (iid ν (a + b)) (fun x => copies (Fin.append x.1 x.2)) =
      info (P₁.prod P₂) ((iid ν a).prod (iid ν b))
      (fun x z => copies x.1 z.1 ++ copies x.2 z.2) := by
    refine info_law fun x c => (pr_append _ _).trans ?_
    congr 1
    ext1 z
    congr 2 <;> ext i <;> simp
  rw [e] at hJ
  have := concat_lower (P₁ := P₁) (P₂ := P₂) (finEnt_copies (α := α) hν (n := a))
    (finEnt_copies (α := α) hν (n := b)) (finEnt_total hν a) (fun x ω => copies_length x ω)
  unfold HK
  linarith

theorem J_mul (n k : ℕ) : (k + 1) * J α ν n ≤ J α ν ((k + 1) * n) + k * HK ν n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := J_super (α := α) hν n ((k + 1) * n)
    rw [show (k + 1 + 1) * n = n + (k + 1) * n by ring]
    push_cast at ih ⊢
    linarith

/-- Capacity of the repeat channel per input letter, in nats. -/
def cap (α : Type*) [Fintype α] [MeasurableSpace α] (ν : Measure ℕ) : ℝ :=
  sInf ((fun n : ℕ => J α ν n / n) '' Set.Ici 1)

theorem J_div_bdd : BddBelow (Set.range fun n : ℕ => J α ν n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (J_nonneg hν n) (Nat.cast_nonneg _)⟩

theorem cap_eq : (J_subadditive (α := α) hν).lim = cap α ν := by
  apply le_antisymm
  · refine le_csInf ⟨_, 1, by simp, rfl⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    exact (J_subadditive hν).lim_le_div (J_div_bdd hν) (Nat.one_le_iff_ne_zero.mp hn)
  · refine ge_of_tendsto ((J_subadditive (α := α) hν).tendsto_lim (J_div_bdd hν)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (J_nonneg hν n) (Nat.cast_nonneg _)

/-- The normalized block optimum converges; its limit is the infimum. -/
theorem tendsto_cap : Tendsto (fun n : ℕ => J α ν n / n) atTop (𝓝 (cap α ν)) :=
  cap_eq (α := α) hν ▸ (J_subadditive hν).tendsto_lim (J_div_bdd hν)

theorem HK_nonneg (n : ℕ) : 0 ≤ HK ν n := ent_nonneg _ _

theorem cap_nonneg : 0 ≤ cap α ν :=
  ge_of_tendsto' (tendsto_cap hν) fun n => div_nonneg (J_nonneg hν n) (Nat.cast_nonneg _)

/-- `J_n - H(K_n) ≤ n C ≤ J_n`. -/
theorem block_sandwich {n : ℕ} (hn : 0 < n) :
    J α ν n - HK ν n ≤ n * cap α ν ∧ n * cap α ν ≤ J α ν n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · have hs : Tendsto (fun k : ℕ => (k + 1) * n) atTop atTop :=
      (tendsto_add_atTop_nat 1).atTop_mul_const' hn
    have h := (tendsto_cap (α := α) hν).comp hs
    have h' : (J α ν n - HK ν n) / n ≤ cap α ν := by
      refine ge_of_tendsto' h fun k => ?_
      simp only [Function.comp]
      have hk : (0:ℝ) < k + 1 := by positivity
      rw [div_le_div_iff₀ hn' (by push_cast; positivity)]
      have := J_mul (α := α) hν n k
      have h0 := HK_nonneg hν n
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right this hn'.le, mul_nonneg h0 hn'.le]
    rwa [div_le_iff₀ hn', mul_comm] at h'
  · have := (J_subadditive (α := α) hν).lim_le_div (J_div_bdd hν) hn.ne'
    rw [cap_eq hν] at this
    rw [le_div_iff₀ hn', mul_comm] at this
    exact this

end one
end InfoTheory.PaperProofs.QaryDeletion
end
