import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.KmAchievability
import InfoTheory.Bridge.Coding

/-!
# Tensorization of a strong data-processing inequality

`relDef r Q = ∑ Q log Q - ∑ Q log r^m`. If a binary channel `T` contracts divergence from `r` by
the factor `ζ` on one letter, the memoryless extension does so on words.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

/-- One-letter divergence from `r`, homogeneous form. -/
noncomputable def pairF (r : Bool → ℝ) (a b : ℝ) : ℝ :=
  pairJ a b - (a + b) * log 2 - a * log (r false) - b * log (r true)

/-- `∑ Q log Q - ∑ Q log r^m`. -/
noncomputable def relDef {m : ℕ} (r : Bool → ℝ) (Q : (Fin m → Bool) → ℝ) : ℝ :=
  -∑ t, negMulLog (Q t) - ∑ t, Q t * ∑ i, log (r (t i))

lemma relDef_succ {m : ℕ} (r : Bool → ℝ) (Q : (Fin (m + 1) → Bool) → ℝ) :
    relDef r Q = relDef r (tailMarg Q) +
      ∑ w, pairF r (Q (Fin.cons false w)) (Q (Fin.cons true w)) := by
  unfold relDef pairF pairJ tailMarg
  rw [sum_word_succ, sum_word_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← sub_eq_zero]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun w _ => by ring

/-- Memoryless extension of the channel `T output input`. -/
noncomputable def chan {m : ℕ} (T : Bool → Bool → ℝ) (Q : (Fin m → Bool) → ℝ) (t : Fin m → Bool) :
    ℝ := ∑ t', (∏ i, T (t i) (t' i)) * Q t'

lemma chan_cons {m : ℕ} (T : Bool → Bool → ℝ) (Q : (Fin (m + 1) → Bool) → ℝ) (b : Bool)
    (w : Fin m → Bool) : chan T Q (Fin.cons b w) = ∑ w', (∏ i, T (w i) (w' i)) *
      (T b false * Q (Fin.cons false w') + T b true * Q (Fin.cons true w')) := by
  unfold chan
  rw [sum_word_succ]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]; ring

lemma pairF_smul (r : Bool → ℝ) (c a b : ℝ) : pairF r (c * a) (c * b) = c * pairF r a b := by
  unfold pairF; rw [pairJ_smul]; ring

lemma pairF_sum_le (r : Bool → ℝ) {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) : pairF r (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, pairF r (a i) (b i) := by
  have h := pairJ_sum_le s a b ha hb
  unfold pairF
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
  linarith

/-- Channel contraction for words, homogeneous in the total mass. -/
theorem relDef_contract (T : Bool → Bool → ℝ) (hT : ∀ b b', 0 ≤ T b b')
    (hT1 : ∀ b', T false b' + T true b' = 1) (r r' : Bool → ℝ) (ζ : ℝ)
    (hone : ∀ a b, 0 ≤ a → 0 ≤ b → pairF r' (T false false * a + T false true * b)
      (T true false * a + T true true * b) ≤ ζ * pairF r a b) :
    ∀ {m : ℕ} (Q : (Fin m → Bool) → ℝ), (∀ t, 0 ≤ Q t) →
      relDef r' (chan T Q) + negMulLog (∑ t, Q t) ≤
        ζ * (relDef r Q + negMulLog (∑ t, Q t))
  | 0, Q, _ => by
    have h : ∀ (r : Bool → ℝ) (R : (Fin 0 → Bool) → ℝ),
        relDef r R + negMulLog (∑ t, R t) = 0 := fun r R => by
      unfold relDef
      simp only [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, mul_zero,
        Finset.sum_const_zero, sub_zero]
      rw [Fintype.sum_unique, Fintype.sum_unique]; ring
    have h2 : ∑ t, chan T Q t = ∑ t, Q t := by
      unfold chan
      rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul]
    rw [h, ← h2, h]; simp
  | m + 1, Q, hQ => by
    have ih := relDef_contract T hT hT1 r r' ζ hone (tailMarg Q) fun w => add_nonneg (hQ _) (hQ _)
    rw [sum_tailMarg] at ih
    have hK0 : ∀ w w' : Fin m → Bool, 0 ≤ ∏ i, T (w i) (w' i) := fun w w' =>
      Finset.prod_nonneg fun i _ => hT _ _
    have hK1 : ∀ w' : Fin m → Bool, ∑ w : Fin m → Bool, ∏ i, T (w i) (w' i) = 1 := fun w' => by
      rw [← Fintype.prod_sum (fun i b => T b (w' i))]
      exact Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool, add_comm]; exact hT1 _
    have htail : tailMarg (chan T Q) = chan T (tailMarg Q) := by
      funext w
      unfold tailMarg
      rw [chan_cons, chan_cons, ← Finset.sum_add_distrib]
      unfold chan
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [← mul_add]
      congr 1
      linear_combination Q (Fin.cons false w') * hT1 false + Q (Fin.cons true w') * hT1 true
    have hpair : ∑ w, pairF r' (chan T Q (Fin.cons false w)) (chan T Q (Fin.cons true w)) ≤
        ζ * ∑ w, pairF r (Q (Fin.cons false w)) (Q (Fin.cons true w)) := by
      have h : ∀ w, pairF r' (chan T Q (Fin.cons false w)) (chan T Q (Fin.cons true w)) ≤
          ∑ w', (∏ i, T (w i) (w' i)) *
            (ζ * pairF r (Q (Fin.cons false w')) (Q (Fin.cons true w'))) := by
        intro w
        rw [chan_cons, chan_cons]
        refine (pairF_sum_le _ _ _ _ (fun w' => ?_) (fun w' => ?_)).trans
          (Finset.sum_le_sum fun w' _ => ?_)
        · exact mul_nonneg (hK0 _ _) (add_nonneg (mul_nonneg (hT _ _) (hQ _))
            (mul_nonneg (hT _ _) (hQ _)))
        · exact mul_nonneg (hK0 _ _) (add_nonneg (mul_nonneg (hT _ _) (hQ _))
            (mul_nonneg (hT _ _) (hQ _)))
        · rw [pairF_smul]
          exact mul_le_mul_of_nonneg_left (hone _ _ (hQ _) (hQ _)) (hK0 _ _)
      refine (Finset.sum_le_sum fun w _ => h w).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hK1, one_mul, Finset.mul_sum]
    rw [relDef_succ r' (chan T Q), htail, relDef_succ r Q]
    linarith

/-! ### One-letter contraction coefficients -/

lemma probDist_bool_ac (A B : ProbDist Bool) (hB : ∀ b, 0 < B.pmf b) : AbsCont A B :=
  fun b h => absurd h (hB b).ne'

/-- `pairF` of a probability pair is the divergence in nats. -/
lemma pairF_eq_kl (A R : ProbDist Bool) (hR : ∀ b, 0 < R.pmf b) :
    pairF R.pmf (A.pmf false) (A.pmf true) = log 2 * klDivergence A R := by
  have hs := A.sum_one
  rw [Fintype.sum_bool] at hs
  have hs' : A.pmf false + A.pmf true = 1 := by linarith
  have h : ∀ b, log 2 * (if A.pmf b ≤ 0 then 0 else A.pmf b * log2 (A.pmf b / R.pmf b)) =
      -negMulLog (A.pmf b) - A.pmf b * log (R.pmf b) := fun b => by
    split_ifs with h0
    · have : A.pmf b = 0 := le_antisymm h0 (A.nonneg b)
      simp [this]
    · push Not at h0
      unfold log2 negMulLog
      rw [log_div h0.ne' (hR b).ne']
      field_simp [log_two_pos.ne']
  unfold pairF pairJ klDivergence
  rw [Finset.mul_sum, Fintype.sum_bool, h, h, hs']; simp; ring

/-- One-letter strong data processing: contraction by any `ζ ≥ 1`, or by
`2 t² / (1 - ρ'²)`-type constants obtained from Pinsker's inequality and the `χ²` bound. -/
lemma pair_contract (T : Bool → Bool → ℝ) (hT : ∀ b b', 0 ≤ T b b')
    (hT1 : ∀ b', T false b' + T true b' = 1) (R R' : ProbDist Bool) (hR : ∀ b, 0 < R.pmf b)
    (hR' : ∀ b, 0 < R'.pmf b)
    (hRR : ∀ b, R'.pmf b = T b false * R.pmf false + T b true * R.pmf true)
    {ζ : ℝ} (hζ : min 1 ((T true true - T true false) ^ 2 /
      (2 * (R'.pmf false * R'.pmf true))) ≤ ζ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairF R'.pmf (T false false * a + T false true * b) (T true false * a + T true true * b) ≤
      ζ * pairF R.pmf a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2, pairF, pairJ]
  -- normalize
  let A : ProbDist Bool :=
    { pmf := fun x => if x then b / (a + b) else a / (a + b)
      nonneg := fun x => by split_ifs <;> positivity
      sum_one := by simp; field_simp; ring }
  let W : DMC Bool Bool :=
    { trans := fun x y => T y x
      nonneg := fun x y => hT y x
      sum_one := fun x => by rw [Fintype.sum_bool, add_comm]; exact hT1 x }
  have hout : ∀ (Q : ProbDist Bool) y, (W.joint Q).snd.pmf y =
      T y false * Q.pmf false + T y true * Q.pmf true := fun Q y => by
    simp only [ProbDist.snd, DMC.joint, Fintype.sum_bool, W]; ring
  have hR'eq : (W.joint R).snd = R' := probDist_ext fun y => by rw [hout, hRR]
  set B := (W.joint A).snd with hB
  have hAf : A.pmf false = a / (a + b) := by simp [A]
  have hAt : A.pmf true = b / (a + b) := by simp [A]
  have e1 : pairF R.pmf a b = (a + b) * (log 2 * klDivergence A R) := by
    rw [← pairF_eq_kl A R hR, hAf, hAt, ← pairF_smul]
    congr 1 <;> field_simp
  have e2 : pairF R'.pmf (T false false * a + T false true * b)
      (T true false * a + T true true * b) = (a + b) * (log 2 * klDivergence B R') := by
    rw [← pairF_eq_kl B R' hR', hB, hout, hout, hAf, hAt, ← pairF_smul]
    congr 1 <;> field_simp
  have hD0 : 0 ≤ log 2 * klDivergence A R :=
    mul_nonneg log_two_pos.le (klDivergence_nonneg A R (probDist_bool_ac A R hR))
  have hdpi : log 2 * klDivergence B R' ≤ log 2 * klDivergence A R := by
    have := klDivergence_channel_le W A R (probDist_bool_ac A R hR)
    rw [hR'eq] at this
    exact mul_le_mul_of_nonneg_left this log_two_pos.le
  have hchi : log 2 * klDivergence B R' ≤ (T true true - T true false) ^ 2 /
      (2 * (R'.pmf false * R'.pmf true)) * (log 2 * klDivergence A R) := by
    have h1 := klDivergence_le_chi B R' (probDist_bool_ac B R' hR')
    have h2 := pinsker_bool A R (probDist_bool_ac A R hR)
    have hAs : A.pmf false = 1 - A.pmf true := by
      have := A.sum_one; rw [Fintype.sum_bool] at this; linarith
    have hRs : R.pmf false = 1 - R.pmf true := by
      have := R.sum_one; rw [Fintype.sum_bool] at this; linarith
    have hRs' : R'.pmf false + R'.pmf true = 1 := by
      have := R'.sum_one; rw [Fintype.sum_bool] at this; linarith
    have d1 : B.pmf true - R'.pmf true =
        (T true true - T true false) * (A.pmf true - R.pmf true) := by
      rw [hB, hout, hRR, hAs, hRs]; ring
    have d2 : B.pmf false - R'.pmf false =
        -((T true true - T true false) * (A.pmf true - R.pmf true)) := by
      rw [hB, hout, hRR, hAs, hRs]
      linear_combination (R.pmf true - A.pmf true) * hT1 false + (A.pmf true - R.pmf true) * hT1 true
    have hf := hR' false
    have ht := hR' true
    rw [Fintype.sum_bool, d1, d2] at h1
    refine h1.trans ?_
    have e : ((T true true - T true false) * (A.pmf true - R.pmf true)) ^ 2 / R'.pmf true +
        (-((T true true - T true false) * (A.pmf true - R.pmf true))) ^ 2 / R'.pmf false =
        (T true true - T true false) ^ 2 / (2 * (R'.pmf false * R'.pmf true)) *
          (2 * (A.pmf true - R.pmf true) ^ 2) := by
      field_simp
      linear_combination ((A.pmf true - R.pmf true) ^ 2 * (T true true - T true false) ^ 2) * hRs'
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [e1, e2]
  have hmin : log 2 * klDivergence B R' ≤ ζ * (log 2 * klDivergence A R) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hζ hD0)
    rcases min_choice 1 ((T true true - T true false) ^ 2 / (2 * (R'.pmf false * R'.pmf true)))
      with h' | h' <;> rw [h']
    · rw [one_mul]; exact hdpi
    · exact hchi
  have := mul_le_mul_of_nonneg_left hmin h.le
  linarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
