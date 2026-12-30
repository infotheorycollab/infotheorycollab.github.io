import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Ident

/-!
# Lemma 2, equality cases: one step

At an informative query of a block-product state, either the parent bound of Lemma 2 is strictly
below one test plus the children's costs, or the query is one of the exact transitions and the
children's costs equal their Lemma 2 bounds. In the exact transitions:
* a fresh singleton is exact only with no triple and either `p = U` or a lone fresh item;
* a triple member is exact only for `p = R` with no fresh item and no pair.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

/-! ### Scalar facts on `[R, U]` -/

lemma sqrt2_lt : √2 < (142 / 100 : ℝ) := by
  rw [sqrt_lt' (by norm_num)]; norm_num

lemma sqrt5_lt : √5 < (224 / 100 : ℝ) := by
  rw [sqrt_lt' (by norm_num)]; norm_num

lemma Rc_lt_Uc : Rc < Uc := by
  unfold Rc Uc
  have h2 : (0 : ℝ) < √2 := by positivity
  have := sqrt2_lt; have := sqrt5_lt
  have : (7 / 10 : ℝ) < 1 / √2 := by rw [lt_div_iff₀ h2]; nlinarith
  linarith

lemma q_sq_lt_of_gt_R {p : ℝ} (hp : Rc < p) (hp1 : p ≤ 1) : (1 - p) ^ 2 < 1 / 2 := by
  unfold Rc at hp
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hq : 1 - p < 1 / √2 := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  calc (1 - p) ^ 2 < (1 / √2) ^ 2 := pow_lt_pow_left₀ hq hq0 (by norm_num)
    _ = 1 / 2 := by field_simp; linarith

lemma W_pos_of_lt_U {p : ℝ} (hp : p < Uc) : 0 < Wc p := by
  unfold Uc at hp
  have hs : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  have h5 : 0 ≤ √5 := sqrt_nonneg 5
  have hpos : 0 < 1 + (1 - p) := by nlinarith
  have hfac : (1 - p) ^ 2 - p = (p - (3 - √5) / 2) * (p - (3 + √5) / 2) := by nlinarith
  have hW : Wc p = ((1 - p) ^ 2 - p) / (1 + (1 - p)) := by
    unfold Wc cc; field_simp; ring
  rw [hW]
  apply div_pos _ hpos
  rw [hfac]
  apply mul_pos_of_neg_of_neg <;> nlinarith

lemma Xc_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s r : ℕ} (hX : Xc p s r = 1) :
    s = 0 ∧ r = 0 := by
  unfold Xc at hX
  split_ifs at hX with hr
  · refine ⟨?_, hr⟩
    by_contra hs
    have hq : 0 < 1 - p := by linarith
    have : |(-(1 - p)) ^ s| < 1 := by
      rw [abs_pow, abs_neg, abs_of_pos hq]; exact pow_lt_one₀ hq.le (by linarith) hs
    rw [hX] at this; norm_num at this
  · norm_num at hX

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

lemma triEx_nonneg (s r : ℕ) : 0 ≤ triEx p s r := by
  unfold triEx
  have h1 := h.tie_nonneg
  have h2 := h.X_le_one s r
  have hK := h.K_nonneg; have hf := h.f_nonneg; have ha := h.ac_lt_one
  have : 0 ≤ (1 - ac p) * KK p * (1 - p) ^ 2 + fc p := by
    have : 0 ≤ (1 - ac p) * KK p * (1 - p) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hK) (by positivity)
    linarith
  unfold tieV
  nlinarith

lemma triEx_zero (hR : Rc ≤ p) (hU : p ≤ Uc) {s r : ℕ} (h0 : triEx p s r ≤ 0) :
    p = Rc ∧ s = 0 ∧ r = 0 := by
  have hX := h.X_le_one s r
  have hK := h.K_nonneg; have hf := h.f_nonneg; have ha := h.ac_lt_one
  have hq := h.q_pos
  have hcf : 0 ≤ (1 - ac p) * KK p * (1 - p) ^ 2 + fc p := by
    have : 0 ≤ (1 - ac p) * KK p * (1 - p) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hK) (by positivity)
    linarith
  have ht0 := h.tie_nonneg
  have hprod : 0 ≤ (1 - Xc p s r) * ((1 - ac p) * KK p * (1 - p) ^ 2 + fc p) :=
    mul_nonneg (by linarith) hcf
  unfold triEx at h0
  have htie : tieV p = 0 := by unfold tieV at *; linarith
  have hpR : p = Rc := by
    by_contra hne
    have hlt : Rc < p := lt_of_le_of_ne hR (Ne.symm hne)
    have hq2 := q_sq_lt_of_gt_R hlt h.p_lt.le
    have : 0 < tieV p := by
      unfold tieV
      exact div_pos (mul_pos hq (by linarith)) h.q3_lt
    linarith
  refine ⟨hpR, ?_⟩
  have hWp : 0 < Wc p := W_pos_of_lt_U (hpR ▸ Rc_lt_Uc)
  have hKp : 0 < KK p := by unfold KK; exact div_pos hWp (by linarith)
  have hcf' : 0 < (1 - ac p) * KK p * (1 - p) ^ 2 + fc p := by
    have : 0 < (1 - ac p) * KK p * (1 - p) ^ 2 :=
      mul_pos (mul_pos (by linarith) hKp) (by positivity)
    linarith
  have hprod0 : (1 - Xc p s r) * ((1 - ac p) * KK p * (1 - p) ^ 2 + fc p) = 0 := by linarith
  rcases mul_eq_zero.1 hprod0 with h1 | h1
  · exact Xc_eq_one h.p_pos h.p_lt (by linarith)
  · linarith

lemma freshEx_zero (hU : p ≤ Uc) {s r : ℕ} (h0 : Wc p * (1 - Xc p s r) ≤ 0) :
    p = Uc ∨ (s = 0 ∧ r = 0) := by
  have hX := h.X_le_one s r
  have hW := h.W_nonneg
  have : Wc p * (1 - Xc p s r) = 0 := le_antisymm h0 (mul_nonneg hW (by linarith))
  rcases mul_eq_zero.1 this with h1 | h1
  · left
    by_contra hne
    have := W_pos_of_lt_U (lt_of_le_of_ne hU hne)
    linarith
  · right; exact Xc_eq_one h.p_pos h.p_lt (by linarith)

variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)} {c0 c1 : ℝ} {T : Finset (Fin n)}

/-- A fresh singleton while a triple is outstanding is strictly suboptimal. -/
lemma case_fresh_j1 (hPS : IsPS S Fr Pr Tr) (hTr : Tr ≠ ∅) {f : Fin n} (hf : f ∈ Fr)
    (hTe : T = {f}) (hT : Informative S T) (hTA : T ⊆ act S)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  subst hTe
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hfP : f ∉ mem2 Pr := Finset.disjoint_left.1 hPS.disjFP hf
  refine bound_case_lt h hPS hT hTA l0 l1 (a0 := 1) (b0 := 0)
    ((card_le_card inter_subset_left).trans (card_singleton f).le)
    (by rw [Finset.singleton_inter_of_notMem hfP]; simp) ?_
  rw [y_eq_of h hW (y_fresh h hPS hf), card_singleton, Fst_ne p t hTr]
  have := h.L1q; have := h.F1_lt_W Fr.card Pr.card
  push_cast; linarith

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
