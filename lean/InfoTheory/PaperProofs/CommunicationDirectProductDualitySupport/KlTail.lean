import InfoTheory.Bridge.Mathlib

/-! Lemma 3 (constant-free KL tail inequality):
for `P ≪ Q` on a finite set and `t > 1 / ln 2`,
`P[log₂ (P/Q) > t] ≤ D(P ‖ Q) / (t - 1 / ln 2)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- `P`-probability of the event `{ω : log₂ (P ω / Q ω) > t}`. -/
def klTailMass (P Q : ProbDist Ω) (t : ℝ) : ℝ :=
  ∑ ω, if t < log2 (P.pmf ω / Q.pmf ω) then P.pmf ω else 0

private lemma log2_pos_const : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma map_true_eq (P : ProbDist Ω) (E : Ω → Prop) [DecidablePred E] :
    (P.map (fun ω => decide (E ω))).pmf true = ∑ ω, if E ω then P.pmf ω else 0 := by
  classical
  simp only [ProbDist.map]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : E ω <;> simp [h]

private lemma map_false_eq (P : ProbDist Ω) (g : Ω → Bool) :
    (P.map g).pmf false = 1 - (P.map g).pmf true := by
  have h := (P.map g).sum_one
  rw [Fintype.sum_bool] at h
  linarith

/-- `(1 - p) log₂ (1 - p) ≥ -p / ln 2` for `0 ≤ p < 1`. -/
private lemma one_sub_mul_log2_ge {p : ℝ} (hp1 : p < 1) :
    -p / Real.log 2 ≤ (1 - p) * log2 (1 - p) := by
  have hx : 0 < 1 - p := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have h2 : -p ≤ (1 - p) * Real.log (1 - p) := by
    have : (1 - p) * (1 - (1 - p)⁻¹) = -p := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hlog hx.le]
  unfold log2
  rw [mul_div_assoc', div_le_div_iff_of_pos_right log2_pos_const]
  exact h2

/-- **Lemma 3.** Constant-free KL tail inequality. -/
theorem kl_tail (P Q : ProbDist Ω) (hac : AbsCont P Q) {t : ℝ}
    (ht : 1 / Real.log 2 < t) :
    klTailMass P Q t ≤ klDivergence P Q / (t - 1 / Real.log 2) := by
  classical
  have hL := log2_pos_const
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have hden : 0 < t - 1 / Real.log 2 := by linarith
  set E : Ω → Prop := fun ω => t < log2 (P.pmf ω / Q.pmf ω) with hE
  set g : Ω → Bool := fun ω => decide (E ω) with hg
  set p := klTailMass P Q t with hp
  have hpg : (P.map g).pmf true = p := by
    rw [hg, map_true_eq]; rfl
  set q := (Q.map g).pmf true with hq
  have hqg : q = ∑ ω, if E ω then Q.pmf ω else 0 := by rw [hq, hg, map_true_eq]
  have hD0 := klDivergence_nonneg P Q hac
  -- pointwise facts on the event
  have hEpos : ∀ ω, E ω → 0 < P.pmf ω ∧ 0 < Q.pmf ω ∧ Q.pmf ω ≤ (2 : ℝ) ^ (-t) * P.pmf ω := by
    intro ω hω
    have hPpos : 0 < P.pmf ω := by
      rcases (P.nonneg ω).lt_or_eq with h | h
      · exact h
      · exfalso
        have : log2 (P.pmf ω / Q.pmf ω) = 0 := by rw [← h]; simp [log2]
        simp only [hE] at hω; linarith
    have hQpos : 0 < Q.pmf ω := by
      rcases (Q.nonneg ω).lt_or_eq with h | h
      · exact h
      · exact absurd (hac ω h.symm) hPpos.ne'
    refine ⟨hPpos, hQpos, ?_⟩
    have hr : 0 < P.pmf ω / Q.pmf ω := div_pos hPpos hQpos
    have h1 : t * Real.log 2 < Real.log (P.pmf ω / Q.pmf ω) := by
      have := hω; simp only [hE, log2] at this
      rwa [lt_div_iff₀ hL] at this
    have h2 : (2 : ℝ) ^ t < P.pmf ω / Q.pmf ω := by
      rw [← Real.exp_log hr, Real.rpow_def_of_pos (by norm_num), mul_comm]
      exact Real.exp_lt_exp.mpr h1
    rw [lt_div_iff₀ hQpos] at h2
    rw [Real.rpow_neg (by norm_num)]
    have h2t : 0 < (2 : ℝ) ^ t := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ h2t]
    linarith
  by_cases hp0 : p ≤ 0
  · have : p = 0 := le_antisymm hp0 (by
      rw [hp, klTailMass]; exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [P.nonneg]))
    rw [this]; exact div_nonneg hD0 hden.le
  push Not at hp0
  -- `q ≤ 2^{-t} p` and `q > 0`
  have hq_le : q ≤ (2 : ℝ) ^ (-t) * p := by
    rw [hqg, hp, klTailMass, Finset.mul_sum]
    refine Finset.sum_le_sum (fun ω _ => ?_)
    by_cases h : E ω
    · have h' : t < log2 (P.pmf ω / Q.pmf ω) := h
      simp only [if_pos h, if_pos h']
      exact (hEpos ω h).2.2
    · have h' : ¬ t < log2 (P.pmf ω / Q.pmf ω) := h
      simp only [if_neg h, if_neg h', mul_zero, le_refl]
  have hq_pos : 0 < q := by
    obtain ⟨ω, -, hω⟩ : ∃ ω ∈ (Finset.univ : Finset Ω),
        (if t < log2 (P.pmf ω / Q.pmf ω) then P.pmf ω else 0) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : p = 0 := by rw [hp, klTailMass]; exact Finset.sum_eq_zero hcon
      linarith
    have hEω : E ω := by
      by_contra hn
      have hn' : ¬ t < log2 (P.pmf ω / Q.pmf ω) := hn
      simp [hn'] at hω
    rw [hqg]
    refine lt_of_lt_of_le (hEpos ω hEω).2.1 ?_
    have : Q.pmf ω = (if E ω then Q.pmf ω else 0) := by simp [hEω]
    rw [this]
    exact Finset.single_le_sum (f := fun ω => if E ω then Q.pmf ω else 0)
      (fun ω _ => by split_ifs <;> simp [Q.nonneg]) (Finset.mem_univ ω)
  have h2t_le : (2 : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hp1 : p ≤ 1 := by
    rw [← hpg]
    have := map_false_eq P g
    have := (P.map g).nonneg false
    linarith
  have hq_lt_one : q < 1 := by
    have : q ≤ p := le_trans hq_le (by nlinarith)
    have hq_ne : q ≠ p ∨ p < 1 := by
      by_cases hpl : p < 1
      · exact Or.inr hpl
      · left
        intro hqp
        have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hpl)
        have h2t_lt : (2 : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        nlinarith
    rcases hq_ne with h | h
    · rcases lt_or_eq_of_le this with h' | h'
      · linarith
      · exact absurd h' h
    · linarith
  -- lower bound on the binary divergence
  have htrue : p * t ≤ p * log2 (p / q) := by
    apply mul_le_mul_of_nonneg_left _ hp0.le
    have hratio : (2 : ℝ) ^ t ≤ p / q := by
      rw [le_div_iff₀ hq_pos]
      have : (2 : ℝ) ^ t * (2 : ℝ) ^ (-t) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      nlinarith [hq_le, Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) t]
    unfold log2
    rw [le_div_iff₀ hL]
    have := Real.log_le_log (by positivity) hratio
    rw [Real.log_rpow (by norm_num)] at this
    linarith
  have hfalse : -p / Real.log 2 ≤
      (if 1 - p ≤ 0 then 0 else (1 - p) * log2 ((1 - p) / (1 - q))) := by
    split_ifs with h1
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
    · push Not at h1
      have hpl : p < 1 := by linarith
      refine le_trans (one_sub_mul_log2_ge hpl) ?_
      apply mul_le_mul_of_nonneg_left _ h1.le
      unfold log2
      apply div_le_div_of_nonneg_right _ hL.le
      apply Real.log_le_log h1
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have hbool : klDivergence (P.map g) (Q.map g) =
      (if 1 - p ≤ 0 then 0 else (1 - p) * log2 ((1 - p) / (1 - q))) +
      (if p ≤ 0 then 0 else p * log2 (p / q)) := by
    unfold klDivergence
    rw [Fintype.sum_bool, map_false_eq P g, map_false_eq Q g, hpg, ← hq, add_comm]
  have hmain : p * (t - 1 / Real.log 2) ≤ klDivergence P Q := by
    have hdp := klDivergence_map_le g P Q hac
    rw [hbool, if_neg (not_le.mpr hp0)] at hdp
    have : p * (t - 1 / Real.log 2) = p * t + -p / Real.log 2 := by ring
    linarith
  rw [le_div_iff₀ hden]
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
