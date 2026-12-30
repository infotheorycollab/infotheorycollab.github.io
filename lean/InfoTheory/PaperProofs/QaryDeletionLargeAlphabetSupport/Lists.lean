import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Copies

/-! Entropy bounds for random words of random length. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.QaryDeletion

variable {Ω Ω' Ω₂ B : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
  [MeasurableSpace Ω'] [Countable Ω'] [DiscreteMeasurableSpace Ω']
  [MeasurableSpace Ω₂] [Countable Ω₂] [DiscreteMeasurableSpace Ω₂] [Countable B]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
  {α : Type*} [Fintype α] [Nonempty α]

theorem info_law {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → Ω → B} {g : Ω' → Ω₂ → B}
    (h : ∀ x b, pr μ (f x) b = pr μ₂ (g x) b) : info P μ f = info P μ₂ g := by
  unfold info
  congr 1
  · refine ent_congr fun b => ?_
    rw [pr_mix, pr_mix]
    simp_rw [h]
  · exact integral_congr_ae (.of_forall fun x => ent_congr (h x))

theorem finEnt_prodMk {X : Ω → B} {C : Type*} [Countable C] {Y : Ω₂ → C} (hx : FinEnt μ X)
    (hy : FinEnt μ₂ Y) : FinEnt (μ.prod μ₂) (fun z => (X z.1, Y z.2)) := by
  have h1 : FinEnt (μ.prod μ₂) (fun z => X z.1) := (finEnt_congr (pr_fst X)).mpr hx
  have h2 : FinEnt (μ.prod μ₂) (fun z => Y z.2) := (finEnt_congr (pr_snd Y)).mpr hy
  exact (ent_pair_le h1 h2).1

theorem pr_map (φ : Ω → Ω₂) (X : Ω₂ → B) (b : B) :
    pr (μ.map φ) X b = pr μ (fun ω => X (φ ω)) b := by
  unfold pr
  rw [measureReal_def, Measure.map_apply .of_discrete .of_discrete]
  rfl

/-- Summation over words, sorted by length. -/
theorem tsum_words (F : List α → ℝ≥0∞) :
    ∑' y, F y = ∑' k, ∑ w : Fin k → α, F (List.ofFn w) := by
  rw [← List.equivSigmaTuple.symm.tsum_eq F, ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  rfl

theorem card_pos' : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos

/-- A length law followed by uniform letters is a subprobability on words. -/
theorem words_total {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hs : ∑' k, ENNReal.ofReal (c k) ≤ 1) :
    ∑' y : List α, ENNReal.ofReal (c y.length * ((Fintype.card α : ℝ) ^ y.length)⁻¹) ≤ 1 := by
  rw [tsum_words]
  refine (ENNReal.summable.tsum_le_tsum (fun k => ?_) ENNReal.summable).trans hs
  simp only [List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := card_pos' (α := α)
  push_cast
  field_simp
  exact le_rfl

theorem geometric_total {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∑' k : ℕ, ENNReal.ofReal ((1 - θ) * θ ^ k) ≤ 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by linarith) (pow_nonneg h0 k))
    ((summable_geometric_of_lt_one h0 h1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one h0 h1, mul_inv_cancel₀ (by linarith)]
  simp

theorem finEnt_words {Y : Ω → List α} (h : Integrable (fun ω => ((Y ω).length : ℝ)) μ) :
    FinEnt μ Y := by
  have hq := card_pos' (α := α)
  refine (gibbs μ Y (g := fun y => (1 - 1/2) * (1/2 : ℝ) ^ y.length *
    ((Fintype.card α : ℝ) ^ y.length)⁻¹) (fun y => by positivity)
    (words_total (c := fun k => (1 - 1/2) * (1/2 : ℝ) ^ k) (fun k => by positivity)
      (geometric_total (by norm_num) (by norm_num))) (fun y _ => by positivity) ?_).1
  have e (ω : Ω) : -log ((1 - 1/2) * (1/2 : ℝ) ^ (Y ω).length *
      ((Fintype.card α : ℝ) ^ (Y ω).length)⁻¹) =
      -log (1/2) + ((Y ω).length : ℝ) * (log (Fintype.card α) - log (1/2)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_inv, log_pow, log_pow]
    norm_num
    ring
  simp_rw [e]
  exact (integrable_const _).add (h.mul_const _)

theorem finEnt_nat {K : Ω → ℕ} (h : Integrable (fun ω => (K ω : ℝ)) μ) : FinEnt μ K := by
  have := finEnt_words (α := Unit) (Y := fun ω => List.replicate (K ω) ()) (by simpa using h)
  simpa using finEnt_comp μ this (fun l => l.length)

/-- `H(Y) ≤ H(|Y|) + E|Y| log q`. -/
theorem ent_words_le {Y : Ω → List α} (h : Integrable (fun ω => ((Y ω).length : ℝ)) μ) :
    ent μ Y ≤ ent μ (fun ω => (Y ω).length) +
      (∫ ω, ((Y ω).length : ℝ) ∂μ) * log (Fintype.card α) := by
  have hq := card_pos' (α := α)
  have hK := finEnt_nat h
  have hi := ((finEnt_iff _ _).mp hK).add (h.mul_const (log (Fintype.card α)))
  have hp : ∀ᵐ ω ∂μ, sur μ (fun ω => (Y ω).length) ω +
      ((Y ω).length : ℝ) * log (Fintype.card α) =
      -log (pr μ (fun ω => (Y ω).length) (Y ω).length *
        ((Fintype.card α : ℝ) ^ (Y ω).length)⁻¹) := by
    filter_upwards [ae_pr_pos μ (fun ω => (Y ω).length)] with ω hω
    rw [log_mul hω.ne' (by positivity), log_inv, log_pow, sur]
    ring
  have hle : ∀ y, 0 < pr μ Y y → 0 < pr μ (fun ω => (Y ω).length) y.length := fun y hy =>
    hy.trans_le (measureReal_mono (by
      intro ω h; simp only [Set.mem_preimage, Set.mem_singleton_iff] at h ⊢; rw [h]))
  have := (gibbs μ Y (g := fun y => pr μ (fun ω => (Y ω).length) y.length *
    ((Fintype.card α : ℝ) ^ y.length)⁻¹)
    (fun y => mul_nonneg (pr_nonneg _ _ _) (by positivity))
    (words_total (pr_nonneg _ _) (sum_pr _ _).le) (fun y hy => mul_pos (hle y hy) (by positivity))
    (hi.congr hp)).2
  refine this.trans ?_
  rw [← integral_congr_ae hp, integral_add ((finEnt_iff _ _).mp hK) (h.mul_const _), ← ent_eq,
    integral_mul_const]

/-- Geometric maximum entropy: a count with mean at most `m` has entropy at most `log(e(m+1))`. -/
theorem ent_nat_le {K : Ω → ℕ} (h : Integrable (fun ω => (K ω : ℝ)) μ) {m : ℝ} (hm : 0 < m)
    (hK : ∫ ω, (K ω : ℝ) ∂μ ≤ m) : ent μ K ≤ log (exp 1 * (m + 1)) := by
  have h1 : 0 < m + 1 := by linarith
  have ht : m / (m + 1) < 1 := (div_lt_one h1).mpr (by linarith)
  have h0 : 0 < m / (m + 1) := div_pos hm h1
  have h2 : 1 - m / (m + 1) = (m + 1)⁻¹ := by field_simp; ring
  have e (ω : Ω) : -log ((1 - m / (m + 1)) * (m / (m + 1)) ^ K ω) =
      log (m + 1) + (K ω : ℝ) * log ((m + 1) / m) := by
    rw [log_mul (by linarith) (by positivity), log_pow, h2, log_inv, ← inv_div, log_inv]
    ring
  have hi : Integrable (fun ω => log (m + 1) + (K ω : ℝ) * log ((m + 1) / m)) μ :=
    (integrable_const _).add (h.mul_const _)
  have := (gibbs μ K (g := fun k => (1 - m / (m + 1)) * (m / (m + 1)) ^ k)
    (fun k => mul_nonneg (by linarith) (by positivity)) (geometric_total h0.le ht)
    (fun k _ => mul_pos (by linarith) (by positivity)) (by simpa only [e] using hi)).2
  refine this.trans ?_
  simp_rw [e]
  rw [integral_add (integrable_const _) (h.mul_const _), integral_mul_const, integral_const,
    probReal_univ, one_smul, log_mul (exp_pos _).ne' h1.ne', log_exp]
  have hl : log ((m + 1) / m) ≤ 1 / m := by
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hl0 : 0 ≤ log ((m + 1) / m) := log_nonneg ((one_le_div hm).mpr (by linarith))
  have : (∫ ω, (K ω : ℝ) ∂μ) * log ((m + 1) / m) ≤ m * (1 / m) :=
    mul_le_mul hK hl hl0 hm.le
  rw [mul_one_div_cancel hm.ne'] at this
  linarith

end InfoTheory.PaperProofs.QaryDeletion
end
