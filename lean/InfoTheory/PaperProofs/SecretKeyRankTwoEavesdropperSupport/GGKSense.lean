import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Transport

/-!
# Positivity in the sense of Gohari–Günlü–Kramer, and a perfect shared bit

* `GGKPositive P`: there is `R > 0` such that for every `δ > 0` some protocol of some blocklength
  `n ≥ 1` satisfies GGK's (1)–(3) and `H(K_A) ≥ nR`.
* `ggkPositive_of_pos`: `S(X;Y‖Z) > 0` implies `GGKPositive`.
* `perfectBit`: `X = Y` a uniform bit, `Z` constant; `one_le_perfectBit` shows `S ≥ 1` directly in
  Core's model. It serves as a check that the assumed literature statements are not vacuous.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- An `(n, δ)` code of [GGK, eqs. (1)–(3)] with `H(K_A) ≥ nR`. -/
def GGKCode (P : ProbDist (X × Y × Z)) (n : ℕ) (δ R : ℝ) : Prop :=
  ∃ (r kK kM kRA kRB : ℕ) (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB))
    (aliceMsg : (t : ℕ) → (Fin n → X) → Fin kRA → (Fin t → Fin kM) → Fin kM)
    (bobMsg : (t : ℕ) → (Fin n → Y) → Fin kRB → (Fin t → Fin kM) → Fin kM)
    (keyA : (Fin n → X) → Fin kRA → (Fin r → Fin kM) → Fin kK)
    (keyB : (Fin n → Y) → Fin kRB → (Fin r → Fin kM) → Fin kK),
    0 < kK ∧
    (∑ w, if skrKAW aliceMsg bobMsg keyA w ≠ skrKBW aliceMsg bobMsg keyB w then
      (skrFull P n kRA kRB Pa Pb).pmf w else 0) ≤ δ ∧
    log2 (kK : ℝ) - n * δ ≤
      shannonEntropy ((skrFull P n kRA kRB Pa Pb).map (skrKAW aliceMsg bobMsg keyA)) ∧
    mutualInfo ((skrFull P n kRA kRB Pa Pb).map (fun w =>
      (skrKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg r w)))) ≤
        n * δ ∧
    n * R ≤ shannonEntropy ((skrFull P n kRA kRB Pa Pb).map (skrKAW aliceMsg bobMsg keyA))

/-- **Positivity in the GGK sense.** -/
def GGKPositive (P : ProbDist (X × Y × Z)) : Prop :=
  ∃ R > 0, ∀ δ > 0, ∃ n : ℕ, 1 ≤ n ∧ GGKCode P n δ R

/-- `S(X;Y‖Z) > 0` implies positivity in the GGK sense. -/
theorem ggkPositive_of_pos (P : ProbDist (X × Y × Z)) (h : 0 < secretKeyCapacity P) :
    GGKPositive P := by
  classical
  have hne : (rateSet P).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [secretKeyCapacity_eq, hc, Real.sSup_empty] at h
    exact lt_irrefl _ h
  obtain ⟨R, hR, hRpos⟩ := exists_lt_of_lt_csSup hne h
  refine ⟨R / 2, by linarith, fun δ hδ => ?_⟩
  set ε := min δ (R / 4) with hε
  have hε0 : 0 < ε := lt_min hδ (by linarith)
  have hε1 : ε ≤ δ := min_le_left _ _
  have hε2 : ε ≤ R / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := hR.2 ε hε0
  obtain ⟨n, hnN, hn1⟩ : ∃ n, N ≤ n ∧ 1 ≤ n := ⟨max N 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, -, -, -, hrate, herr,
    hsec⟩ := hN n hnN
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  set Q := (skrFull P n kRA kRB Pa Pb).map (fun w =>
      (skrKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, skrTrW aliceMsg bobMsg r w))) with hQ
  have hfst : Q.fst = (skrFull P n kRA kRB Pa Pb).map (skrKAW aliceMsg bobMsg keyA) := by
    rw [hQ, fst_map']
  have hMI : mutualInfo Q = shannonEntropy Q.fst - condEntropy Q := mutualInfo_eq_sub Q
  have hMI0 := mutualInfo_nonneg Q
  have : Nonempty (Fin kK) := ⟨⟨0, hkK⟩⟩
  have hcard := shannonEntropy_le_log2_card Q.fst
  rw [Fintype.card_fin] at hcard
  have hnε : (n : ℝ) * ε ≤ n * δ := mul_le_mul_of_nonneg_left hε1 hn.le
  have hnR : (n : ℝ) * ε ≤ n * (R / 4) := mul_le_mul_of_nonneg_left hε2 hn.le
  have hL : (n : ℝ) * (R - ε) ≤ log2 (kK : ℝ) := by
    rw [ge_iff_le, le_div_iff₀ hn] at hrate
    linarith
  refine ⟨n, hn1, r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK,
    herr.trans hε1, ?_, ?_, ?_⟩
  · rw [← hfst]; linarith
  · rw [← hQ]; linarith
  · rw [← hfst]; nlinarith

/-! ## A perfect shared bit -/

/-- `X = Y` uniform on two points, `Z` constant. -/
noncomputable def perfectBit : ProbDist (Fin 2 × Fin 2 × Fin 1) where
  pmf w := if w.1 = w.2.1 then 1 / 2 else 0
  nonneg w := by split_ifs <;> norm_num
  sum_one := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]

lemma perfectBit_code (n : ℕ) : SKCode perfectBit n 0 1 ∨ n = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact Or.inr h0
  left
  let one : ProbDist (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let eK : (Fin n → Fin 2) ≃ Fin (2 ^ n) := finFunctionFinEquiv
  let aM : (t : ℕ) → (Fin n → Fin 2) → Fin 1 → (Fin t → Fin 1) → Fin 1 := fun _ _ _ _ => 0
  let kA : (Fin n → Fin 2) → Fin 1 → (Fin 0 → Fin 1) → Fin (2 ^ n) := fun x _ _ => eK x
  have hlog : log2 ((2 ^ n : ℕ) : ℝ) = n := by
    unfold log2; push_cast; rw [Real.log_pow]; field_simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨0, 2 ^ n, 1, 1, 1, one, one, aM, aM, kA, kA, by positivity, one_pos, one_pos, one_pos,
    ?_, ?_, ?_⟩
  · rw [hlog, div_self hn']; norm_num
  · refine (Finset.sum_eq_zero fun w _ => ?_).le
    split_ifs with h
    · by_contra hne
      apply h
      have hw : (∏ i, perfectBit.pmf (w.1 i)) * (one.pmf w.2.1 * one.pmf w.2.2) ≠ 0 := hne
      have h1 := left_ne_zero_of_mul hw
      show eK (fun i => (w.1 i).1) = eK (fun i => (w.1 i).2.1)
      congr 1
      funext i
      have h2 := Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
      by_contra hc
      exact h2 (if_neg hc)
    · rfl
  · rw [hlog, mul_zero, sub_nonpos]
    set F := skrFull perfectBit n 1 1 one one
    -- the key is uniform and Eve's view is constant
    have hsub : Subsingleton ((Fin n → Fin 1) × (Fin 0 → Fin 1)) := inferInstance
    have hK : ∀ k, (F.map fun w => skrKAW aM aM kA w).pmf k = 1 / 2 ^ n := by
      intro k
      rw [ivsk_map_pmf]
      have h1 : ∀ w : (Fin n → Fin 2 × Fin 2 × Fin 1) × Fin 1 × Fin 1,
          (if skrKAW aM aM kA w = k then F.pmf w else 0) =
          if (fun i => (w.1 i).1) = eK.symm k then ∏ i, perfectBit.pmf (w.1 i) else 0 := by
        intro w
        have e1 : (skrKAW aM aM kA w = k) ↔ (fun i => (w.1 i).1) = eK.symm k := by
          show eK _ = k ↔ _
          rw [Equiv.eq_symm_apply]
        have e2 : F.pmf w = ∏ i, perfectBit.pmf (w.1 i) := by
          show (∏ i, perfectBit.pmf (w.1 i)) * (1 * 1) = _
          ring
        rw [e2]
        exact if_congr e1 rfl rfl
      trans ∑ w : (Fin n → Fin 2 × Fin 2 × Fin 1) × Fin 1 × Fin 1,
        if (fun i => (w.1 i).1) = eK.symm k then ∏ i, perfectBit.pmf (w.1 i) else 0
      · exact Finset.sum_congr rfl fun w _ => by convert h1 w
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, one_mul,
        one_smul]
      have h2 : ∀ s : Fin n → Fin 2 × Fin 2 × Fin 1,
          (if (fun i => (s i).1) = eK.symm k then ∏ i, perfectBit.pmf (s i) else 0) =
          ∏ i, if (s i).1 = eK.symm k i then perfectBit.pmf (s i) else 0 := by
        intro s
        by_cases h : (fun i => (s i).1) = eK.symm k
        · rw [if_pos h]
          exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
        · rw [if_neg h]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
      simp only [h2]
      rw [← Fintype.prod_sum (fun i a => if a.1 = eK.symm k i then perfectBit.pmf a else 0)]
      have h3 : ∀ c : Fin 2, ∑ a : Fin 2 × Fin 2 × Fin 1,
          (if a.1 = c then perfectBit.pmf a else 0) = 1 / 2 := by
        intro c
        fin_cases c <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, perfectBit]
      simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [div_pow, one_pow]
    set Q := F.map (fun w => (skrKAW aM aM kA w, ((fun i => (w.1 i).2.2), skrTrW aM aM 0 w)))
    have hcond : condEntropy Q = shannonEntropy (F.map fun w => skrKAW aM aM kA w) := by
      rw [ivsk_condEntropy_eq]
      have : Unique ((Fin n → Fin 1) × (Fin 0 → Fin 1)) := Unique.mk' _
      rw [Fintype.sum_unique]
      unfold colEnt shannonEntropy
      have hQ : ∀ k c, Q.pmf (k, c) = (F.map fun w => skrKAW aM aM kA w).pmf k := by
        intro k c
        rw [ivsk_map_pmf, ivsk_map_pmf]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : skrKAW aM aM kA w = k
        · rw [if_pos h, if_pos (Prod.ext h (Subsingleton.elim _ _))]
        · rw [if_neg h, if_neg (fun hh => h (congrArg Prod.fst hh))]
      simp only [hQ, ProbDist.sum_one]
      have : negPLogP 1 = 0 := by simp [negPLogP, log2]
      rw [this, sub_zero]
    rw [hcond]
    unfold shannonEntropy
    simp only [hK]
    have hp : negPLogP (1 / 2 ^ n : ℝ) = n / 2 ^ n := by
      unfold negPLogP log2
      rw [if_neg (by push Not; positivity), one_div, Real.log_inv, Real.log_pow]
      field_simp
    rw [hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]

/-- The perfect bit has `S ≥ 1`. -/
theorem one_le_perfectBit : 1 ≤ secretKeyCapacity perfectBit := by
  refine le_csSup (rateSet_bddAbove perfectBit) ⟨zero_le_one, fun ε hε => ⟨1, fun n hn => ?_⟩⟩
  rcases perfectBit_code n with h | h
  · obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, h1, h2, h3, hrate,
      herr, hsec⟩ := h
    refine ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, h1, h2, h3, ?_,
      herr.trans hε.le, ?_⟩
    · linarith
    · have : (0 : ℝ) ≤ n * ε := by positivity
      rw [mul_zero] at hsec
      exact hsec.trans this
  · omega

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
