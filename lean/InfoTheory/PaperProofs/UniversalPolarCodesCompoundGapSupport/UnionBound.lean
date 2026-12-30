import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.DepthConverse

/-!
# Entropy union bound for plain SC decoding, under arbitrary ties

An SC decision is wrong at an index only if the wrong value is at least as
likely as the right one. That tie-inclusive event is decoder-free and
translation invariant, so its probability is the same for every message word.
Averaging over all words bounds it by twice the Bayes error of the synthetic
channel, hence by the channel's entropy. Summing over the information set:

`P_SC(W, A) ≤ Σ_{v ∈ A} H(W_m^{(v)})`,

for every SC decision rule, with no assumption on how ties are broken.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

variable {ℓ m : ℕ}

open Classical in
/-- Probability, given the word `u`, that the wrong value of bit `t` is at
least as likely as the right one under the true prefix. -/
noncomputable def tieErrorGiven (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) : ℝ :=
  ∑ y : ChannelOutput W ℓ m,
    if tensorLikelihood hℓ G W t y (polarPrefix hℓ t u) (u (polarIdx ℓ m hℓ t)) ≤
        tensorLikelihood hℓ G W t y (polarPrefix hℓ t u) (u (polarIdx ℓ m hℓ t) + 1)
    then polarWeight G W u y else 0

theorem zmodTwo_add_one_ne (b : ZMod 2) : b + 1 ≠ b := by
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> decide

/-- A wrong SC decision forces the wrong value to be at least as likely. -/
theorem wrong_imp_tie (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (dec : Decoder W ℓ m) (hdec : IsSCDecision hℓ G W dec) (t : Fin (ℓ ^ m))
    (y : ChannelOutput W ℓ m) (pre : Fin t.val → ZMod 2) (b : ZMod 2)
    (h : dec t y pre ≠ b) :
    tensorLikelihood hℓ G W t y pre b ≤ tensorLikelihood hℓ G W t y pre (b + 1) := by
  by_contra hlt
  push_neg at hlt
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · exact h ((hdec t y pre).1 (by simpa using hlt))
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11] at hlt
    exact h ((hdec t y pre).2 hlt)

theorem tieErrorGiven_translate (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (t : Fin (ℓ ^ m)) (u v : PolarWord ℓ m) :
    tieErrorGiven hℓ G W t (u + v) = tieErrorGiven hℓ G W t u := by
  classical
  unfold tieErrorGiven
  let e := (shiftOutput_involutive G W v).toPerm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hey : e y = shiftOutput G W v y := rfl
  rw [hey, polarWeight_shift, polarPrefix_add, Pi.add_apply,
    show u (polarIdx ℓ m hℓ t) + v (polarIdx ℓ m hℓ t) + 1 =
      (u (polarIdx ℓ m hℓ t) + 1) + v (polarIdx ℓ m hℓ t) by ring,
    tensorLikelihood_translate hℓ G W t y _ (u (polarIdx ℓ m hℓ t)) v,
    tensorLikelihood_translate hℓ G W t y _ (u (polarIdx ℓ m hℓ t) + 1) v]

theorem tieErrorGiven_eq_zero_word (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) :
    tieErrorGiven hℓ G W t u = tieErrorGiven hℓ G W t 0 := by
  simpa using tieErrorGiven_translate hℓ G W t 0 u

/-- Two-point inequality behind the Bayes comparison. -/
theorem tie_cell_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (if a ≤ b then a else 0) + (if b ≤ a then b else 0) ≤ 2 * min a b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h.le, if_neg (not_le.mpr h), min_eq_left h.le]; linarith
  · subst h; rw [if_pos le_rfl, min_self]; linarith
  · rw [if_neg (not_le.mpr h), if_pos h.le, min_eq_right h.le]; linarith

/-- The tie-inclusive error at any word is at most the synthetic entropy. -/
theorem tieErrorGiven_le_tensorEntropy (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) :
    tieErrorGiven hℓ G W t u ≤ tensorEntropy hℓ G W t := by
  classical
  set c : ℝ := (Fintype.card (PolarWord ℓ m) : ℝ)
  have hc : 0 < c := by simp only [c]; exact_mod_cast Fintype.card_pos
  set L := tensorLikelihood hℓ G W t
  -- average over all words
  have havg : c * tieErrorGiven hℓ G W t u =
      ∑ y : ChannelOutput W ℓ m, ∑ pre : Fin t.val → ZMod 2,
        ((if L y pre 0 ≤ L y pre 1 then L y pre 0 else 0) +
          (if L y pre 1 ≤ L y pre 0 then L y pre 1 else 0)) := by
    have hsum : ∑ w : PolarWord ℓ m, tieErrorGiven hℓ G W t w = c * tieErrorGiven hℓ G W t u := by
      simp_rw [tieErrorGiven_eq_zero_word hℓ G W t _ ]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hsum]
    unfold tieErrorGiven
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := likelihood_weighted_sum hℓ G W t y
      (fun a => if L y a.1 a.2 ≤ L y a.1 (a.2 + 1) then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [← h, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [zmodTwo_sum]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [zero_add, h11, L]
  have hcell : ∀ y pre,
      (if L y pre 0 ≤ L y pre 1 then L y pre 0 else 0) +
        (if L y pre 1 ≤ L y pre 0 then L y pre 1 else 0) ≤
      c * posteriorCellEntropy (L y pre 0 / c) (L y pre 1 / c) := by
    intro y pre
    have h0 := tensorLikelihood_nonneg hℓ G W t y pre 0
    have h1 := tensorLikelihood_nonneg hℓ G W t y pre 1
    refine (tie_cell_le _ _ h0 h1).trans ?_
    have := twice_min_le_posteriorCellEntropy (div_nonneg h0 hc.le) (div_nonneg h1 hc.le)
    rw [min_div_div_right hc.le] at this
    have h2 : 2 * min (L y pre 0) (L y pre 1) = c * (2 * (min (L y pre 0) (L y pre 1) / c)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hle : c * tieErrorGiven hℓ G W t u ≤ c * tensorEntropy hℓ G W t := by
    rw [havg, tensorEntropy_eq_cells, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun pre _ => hcell y pre
  exact le_of_mul_le_mul_left hle hc

/-- **Entropy union bound.** For every SC decision rule (ties arbitrary),
the SC block error is at most the sum of the synthetic entropies over the
information set. -/
theorem seqBlockError_le_sum_entropy (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (W : FiniteBMS) (A : Finset (Fin m → Fin ℓ))
    (dec : Decoder W ℓ m) (hdec : IsSCDecision hℓ G W dec) :
    seqBlockError hℓ G A W dec ≤ ∑ i ∈ A, (descend (FiniteBMS.child G) m W i).entropy := by
  classical
  rw [seqBlockError_eq_blockError]
  unfold blockError
  set T : Finset (Fin (ℓ ^ m)) := Finset.univ.filter fun t => polarIdx ℓ m hℓ t ∈ A
  set L := tensorLikelihood hℓ G W
  let tie (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) (y : ChannelOutput W ℓ m) : ℝ :=
    if L t y (polarPrefix hℓ t u) (u (polarIdx ℓ m hℓ t)) ≤
        L t y (polarPrefix hℓ t u) (u (polarIdx ℓ m hℓ t) + 1)
    then polarWeight G W u y else 0
  have htie_nonneg : ∀ t u y, 0 ≤ tie t u y := fun t u y => by
    simp only [tie]; split_ifs
    · exact polarWeight_nonneg G W u y
    · exact le_rfl
  have hpoint : ∀ u y, (if GenieError hℓ A dec u y then polarWeight G W u y else 0) ≤
      ∑ t ∈ T, tie t u y := by
    intro u y
    split_ifs with hE
    · obtain ⟨t, ht, hwrong⟩ := hE
      have hmem : t ∈ T := by simp [T, ht]
      refine le_trans ?_ (Finset.single_le_sum (fun t _ => htie_nonneg t u y) hmem)
      simp only [tie]
      rw [if_pos (wrong_imp_tie hℓ G W dec hdec t y _ _ hwrong)]
    · exact Finset.sum_nonneg fun t _ => htie_nonneg t u y
  have hcard : ((2 ^ A.card : ℕ) : ℝ) = ((codeWords A).card : ℝ) := by rw [codeWords_card]
  calc (1 / ((2 ^ A.card : ℕ) : ℝ)) * ∑ u ∈ codeWords A, ∑ y : ChannelOutput W ℓ m,
        (if GenieError hℓ A dec u y then polarWeight G W u y else 0)
      ≤ (1 / ((2 ^ A.card : ℕ) : ℝ)) * ∑ u ∈ codeWords A, ∑ y : ChannelOutput W ℓ m,
          ∑ t ∈ T, tie t u y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum fun y _ => hpoint u y) (by positivity)
    _ = ∑ t ∈ T, tieErrorGiven hℓ G W t 0 := by
        have hswap : ∑ u ∈ codeWords A, ∑ y : ChannelOutput W ℓ m, ∑ t ∈ T, tie t u y =
            ∑ t ∈ T, ∑ u ∈ codeWords A, tieErrorGiven hℓ G W t u := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ChannelOutput W ℓ m)))]
          rw [Finset.sum_comm]
          rfl
        rw [hswap]
        simp_rw [tieErrorGiven_eq_zero_word hℓ G W _ _]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have : ((codeWords A).card : ℝ) ≠ 0 := by
          rw [codeWords_card]; positivity
        field_simp
    _ ≤ ∑ t ∈ T, tensorEntropy hℓ G W t :=
        Finset.sum_le_sum fun t _ => tieErrorGiven_le_tensorEntropy hℓ G W t 0
    _ = ∑ i ∈ A, (descend (FiniteBMS.child G) m W i).entropy := by
        simp_rw [tensorEntropy_descend hℓ G hG]
        rw [Finset.sum_filter]
        have h := (polarIndexEquiv ℓ m hℓ).sum_comp
          (fun i => if i ∈ A then (descend (FiniteBMS.child G) m W i).entropy else 0)
        simp only [polarIndexEquiv_apply] at h
        calc _ = ∑ i, (if i ∈ A then (descend (FiniteBMS.child G) m W i).entropy else 0) := by
              rw [← h]; exact Finset.sum_congr rfl fun t _ => by split_ifs with h1 <;> simp [h1]
          _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
