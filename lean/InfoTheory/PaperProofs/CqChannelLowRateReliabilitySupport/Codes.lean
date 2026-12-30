import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.CitedInputs

/-!
# Code utilities: subcodes, existence of codes, `P_e^*`, and the exponent map `expo`

* `Code.restrict`: the subcode on an injection `e : Fin K ↪ Fin M` (discarded POVM elements are
  merged into the first retained one); its error probabilities do not increase.
* `Code.ofSubPOVM`: completes a decision rule with `∑ Λ ≤ I` to a POVM without increasing errors.
* `PeStar_le`, `exists_code_lt`: basic facts about `P_e^*(n, M)`.
* `expo` lemmas.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} {W : CQChannel X d} {n M : ℕ}

/-! ## Subcodes -/

/-- Subcode along an injection: words `C.word ∘ e`, POVM `Λ' k = Λ (e k)`, plus the discarded
elements merged into `Λ' 0`. -/
noncomputable def Code.restrict (C : Code W n M) {K : ℕ} (e : Fin K ↪ Fin M) (hK : 0 < K) :
    Code W n K where
  word := fun k => C.word (e k)
  meas := fun k => C.meas (e k) +
    if k = ⟨0, hK⟩ then ∑ i ∈ (Finset.univ.map e)ᶜ, C.meas i else 0
  meas_psd := fun k => by
    refine (C.meas_psd (e k)).add ?_
    split_ifs
    · exact Matrix.posSemidef_sum _ fun i _ => C.meas_psd i
    · exact Matrix.PosSemidef.zero
  meas_sum := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _),
      ← Finset.sum_map Finset.univ e C.meas, Finset.sum_add_sum_compl, C.meas_sum]

lemma Code.restrict_word (C : Code W n M) {K : ℕ} (e : Fin K ↪ Fin M) (hK : 0 < K) (k : Fin K) :
    (C.restrict e hK).word k = C.word (e k) := rfl

lemma Code.restrict_errProb_le (C : Code W n M) {K : ℕ} (e : Fin K ↪ Fin M) (hK : 0 < K)
    (k : Fin K) : (C.restrict e hK).errProb k ≤ C.errProb (e k) := by
  unfold Code.errProb
  simp only [Code.restrict, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have : 0 ≤ ((if k = ⟨0, hK⟩ then ∑ i ∈ (Finset.univ.map e)ᶜ, C.meas i else 0) *
      prodState W (C.word (e k))).trace.re := by
    refine trace_mul_re_nonneg ?_ (prodState_psd W _)
    split_ifs
    · exact Matrix.posSemidef_sum _ fun i _ => C.meas_psd i
    · exact Matrix.PosSemidef.zero
  linarith

lemma Code.restrict_maxErr_le (C : Code W n M) {K : ℕ} (e : Fin K ↪ Fin M) (hK : 0 < K) :
    (C.restrict e hK).maxErr ≤ C.maxErr := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact ciSup_le fun k => (C.restrict_errProb_le e hK k).trans (C.errProb_le_maxErr _)

/-- If every retained error is at most `b`, the restricted code has maximal error at most `b`. -/
lemma Code.restrict_maxErr_le_of (C : Code W n M) {K : ℕ} (e : Fin K ↪ Fin M) (hK : 0 < K)
    {b : ℝ} (hb : ∀ k, C.errProb (e k) ≤ b) : (C.restrict e hK).maxErr ≤ b := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact ciSup_le fun k => (C.restrict_errProb_le e hK k).trans (hb k)

/-! ## Completing a decision rule -/

/-- Completing a decision rule `Λ` with `∑ Λ ≤ I` to a POVM (the defect is added to `Λ 0`). -/
noncomputable def Code.ofSubPOVM (L : Fin M → Fin n → X)
    (Λ : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hΛ : ∀ j, (Λ j).PosSemidef)
    (hsum : (1 - ∑ j, Λ j).PosSemidef) (hM : 0 < M) : Code W n M where
  word := L
  meas := fun j => Λ j + if j = ⟨0, hM⟩ then 1 - ∑ j, Λ j else 0
  meas_psd := fun j => by
    refine (hΛ j).add ?_
    split_ifs
    · exact hsum
    · exact Matrix.PosSemidef.zero
  meas_sum := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    abel

lemma Code.ofSubPOVM_errProb_le (L : Fin M → Fin n → X)
    (Λ : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hΛ : ∀ j, (Λ j).PosSemidef)
    (hsum : (1 - ∑ j, Λ j).PosSemidef) (hM : 0 < M) (j : Fin M) :
    (Code.ofSubPOVM (W := W) L Λ hΛ hsum hM).errProb j ≤
      1 - (Λ j * prodState W (L j)).trace.re := by
  unfold Code.errProb
  simp only [Code.ofSubPOVM, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have : 0 ≤ ((if j = ⟨0, hM⟩ then 1 - ∑ j, Λ j else 0) * prodState W (L j)).trace.re := by
    refine trace_mul_re_nonneg ?_ (prodState_psd W _)
    split_ifs
    · exact hsum
    · exact Matrix.PosSemidef.zero
  linarith

/-! ## Existence of codes and `P_e^*` -/

/-- The trivial code (always decide message `0`). -/
noncomputable def Code.trivial (L : Fin M → Fin n → X) (hM : 0 < M) : Code W n M where
  word := L
  meas := fun j => if j = ⟨0, hM⟩ then 1 else 0
  meas_psd := fun j => by
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  meas_sum := by rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

lemma code_nonempty [Nonempty X] (hM : 0 < M) : Nonempty (Code W n M) :=
  ⟨Code.trivial (fun _ _ => Classical.arbitrary X) hM⟩

lemma maxErr_bddBelow : BddBelow (Set.range fun C : Code W n M => C.maxErr) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact C.maxErr_nonneg⟩

lemma PeStar_le (C : Code W n M) : PeStar W n M ≤ C.maxErr :=
  ciInf_le maxErr_bddBelow C

lemma PeStar_nonneg : 0 ≤ PeStar W n M :=
  Real.iInf_nonneg fun C => C.maxErr_nonneg

lemma exists_code_lt [Nonempty X] (hM : 0 < M) {b : ℝ} (h : PeStar W n M < b) :
    ∃ C : Code W n M, C.maxErr < b := by
  haveI := code_nonempty (W := W) (n := n) hM
  exact exists_lt_of_ciInf_lt h

/-! ## The exponent map -/

lemma expo_of_pos {p : ℝ} (hp : 0 < p) (n : ℕ) :
    expo p n = ((-Real.log p / n : ℝ) : EReal) := by
  unfold expo; rw [if_neg (not_le.mpr hp)]

/-- `expo` is antitone in the probability. -/
lemma expo_anti {p q : ℝ} (hq : 0 < q) (hpq : p ≤ q) (n : ℕ) : expo q n ≤ expo p n := by
  by_cases hp : p ≤ 0
  · unfold expo; rw [if_pos hp]; exact le_top
  push Not at hp
  rw [expo_of_pos hp, expo_of_pos hq]
  refine EReal.coe_le_coe_iff.mpr ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := Real.log_le_log hp hpq
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_div_iff_of_pos_right hn']; linarith

/-- If `E < expo p n` with `n ≥ 1`, then `p < e^{-nE}`. -/
lemma lt_exp_of_lt_expo {p E : ℝ} {n : ℕ} (hn : 0 < n) (h : (E : EReal) < expo p n) :
    p < Real.exp (-(n * E)) := by
  by_cases hp : p ≤ 0
  · exact lt_of_le_of_lt hp (Real.exp_pos _)
  push Not at hp
  rw [expo_of_pos hp, EReal.coe_lt_coe_iff] at h
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lt_div_iff₀ hn'] at h
  calc p = Real.exp (Real.log p) := (Real.exp_log hp).symm
    _ < Real.exp (-(n * E)) := Real.exp_lt_exp.mpr (by linarith)

/-- `p ≤ e^{-n c}` with `p > 0`, `n ≥ 1` gives `c ≤ expo p n`. -/
lemma le_expo_of_le_exp {p c : ℝ} {n : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : p ≤ Real.exp (-(n * c))) : (c : EReal) ≤ expo p n := by
  rw [expo_of_pos hp, EReal.coe_le_coe_iff]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn']
  have := Real.log_le_log hp h
  rw [Real.log_exp] at this; linarith

/-! ## Message sizes -/

lemma msgSize_pos (R : ℝ) (n : ℕ) : 0 < msgSize R n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

lemma le_msgSize (R : ℝ) (n : ℕ) : Real.exp (n * R) ≤ msgSize R n := Nat.le_ceil _

lemma msgSize_lt (R : ℝ) (n : ℕ) : (msgSize R n : ℝ) < Real.exp (n * R) + 1 :=
  Nat.ceil_lt_add_one (Real.exp_pos _).le

lemma msgSize_mono {R R' : ℝ} {n n' : ℕ} (h : n * R ≤ n' * R') : msgSize R n ≤ msgSize R' n' :=
  Nat.ceil_mono (Real.exp_le_exp.mpr h)

lemma two_le_msgSize {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) : 2 ≤ msgSize R n := by
  have h1 : (1 : ℝ) < Real.exp (n * R) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (Nat.cast_pos.mpr hn) hR)
  have h2 := le_msgSize R n
  have : (1 : ℝ) < msgSize R n := lt_of_lt_of_le h1 h2
  exact_mod_cast this

end InfoTheory.PaperProofs.CqChannelLowRateReliability
