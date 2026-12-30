import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.AhMain

/-!
# Quadratic contraction of divergence from uniform under random sign noise

`defect m Q = ∑ Q log (2^m Q)` for a nonnegative array on `{0,1}^m`. Averaged over independent
per-coordinate noise levels `c(Z_i)`, multiplication of the signs by noise of bias `c(Z_i)` reduces
the defect by the factor `E c(Z)²`.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

/-! ### One bit -/

/-- `2 D(Bern((1+x)/2) ‖ Bern(1/2))` in nats. -/
noncomputable def phi (x : ℝ) : ℝ := (1 + x) * log (1 + x) + (1 - x) * log (1 - x)

lemma phi_continuous : Continuous phi := by
  unfold phi
  exact (continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (continuous_mul_log.comp (continuous_const.sub continuous_id))

lemma phi_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (2 * (1 / (2 * (k : ℝ) + 1)) - 1 / ((k : ℝ) + 1)) * (x ^ 2) ^ (k + 1))
      (phi x) := by
  have h1 := (hasSum_log_sub_log_of_abs_lt_one hx).mul_left x
  have hx2 : |x ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hx two_ne_zero
  have h2 := (hasSum_pow_div_log_of_abs_lt_one hx2).neg
  have h3 := h1.add h2
  obtain ⟨hx3, hx4⟩ := abs_lt.1 hx
  have e : x * (log (1 + x) - log (1 - x)) + - -log (1 - x ^ 2) = phi x := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, log_mul (by linarith) (by linarith)]
    unfold phi; ring
  rw [e] at h3
  refine h3.congr_fun ?_ |> fun h => h
  intro k; ring

lemma phi_contract_aux {c x : ℝ} (hc : |c| ≤ 1) (hx : |x| < 1) : phi (c * x) ≤ c ^ 2 * phi x := by
  have hcx : |c * x| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x]
  refine hasSum_le (fun k => ?_) (phi_hasSum hcx) ((phi_hasSum hx).mul_left (c ^ 2))
  have h0 : 0 ≤ 2 * (1 / (2 * (k : ℝ) + 1)) - 1 / ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [mul_one_div, sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h1 : (c ^ 2) ^ (k + 1) ≤ c ^ 2 := by
    have : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
    calc _ ≤ (c ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg _) this (by omega)
      _ = _ := pow_one _
  have h2 : 0 ≤ (x ^ 2) ^ (k + 1) := by positivity
  rw [mul_pow, mul_pow]
  calc _ = (2 * (1 / (2 * (k : ℝ) + 1)) - 1 / ((k : ℝ) + 1)) * (x ^ 2) ^ (k + 1) *
        (c ^ 2) ^ (k + 1) := by ring
    _ ≤ (2 * (1 / (2 * (k : ℝ) + 1)) - 1 / ((k : ℝ) + 1)) * (x ^ 2) ^ (k + 1) * c ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 h2)
    _ = _ := by ring

/-- `φ(c x) ≤ c² φ(x)`. -/
theorem phi_contract {c x : ℝ} (hc : |c| ≤ 1) (hx : |x| ≤ 1) : phi (c * x) ≤ c ^ 2 * phi x := by
  have hcl : IsClosed {x : ℝ | phi (c * x) ≤ c ^ 2 * phi x} :=
    isClosed_le (phi_continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul phi_continuous)
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ {x : ℝ | phi (c * x) ≤ c ^ 2 * phi x} := fun y hy =>
    phi_contract_aux hc (abs_lt.2 hy)
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioo (by norm_num)] at this
  exact this (abs_le.1 hx)

/-- Unnormalized divergence from uniform of a pair of masses. -/
noncomputable def pairJ (a b : ℝ) : ℝ := negMulLog (a + b) - negMulLog a - negMulLog b
  + (a + b) * log 2

lemma pairJ_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    pairJ a b = (a + b) / 2 * phi ((a - b) / (a + b)) := by
  have e1 : 1 + (a - b) / (a + b) = 2 * a / (a + b) := by field_simp; ring
  have e2 : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by field_simp; ring
  have key : ∀ t : ℝ, 0 ≤ t → (a + b) / 2 * (2 * t / (a + b) * log (2 * t / (a + b))) =
      -negMulLog t + t * log 2 - t * log (a + b) := by
    intro t ht
    rcases ht.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [log_div (by positivity) h.ne', log_mul two_ne_zero h0.ne', negMulLog]
      field_simp; ring
  unfold phi
  rw [e1, e2, mul_add, key a ha, key b hb, pairJ, negMulLog]; ring

lemma pairJ_contract {c a b : ℝ} (hc : |c| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairJ ((1 + c) / 2 * a + (1 - c) / 2 * b) ((1 - c) / 2 * a + (1 + c) / 2 * b) ≤
      c ^ 2 * pairJ a b := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2, pairJ]
  · set a' := (1 + c) / 2 * a + (1 - c) / 2 * b
    set b' := (1 - c) / 2 * a + (1 + c) / 2 * b
    have hs : a' + b' = a + b := by simp only [a', b']; ring
    have hd : a' - b' = c * (a - b) := by simp only [a', b']; ring
    have ha' : 0 ≤ a' := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) hb)
    have hb' : 0 ≤ b' := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) hb)
    rw [pairJ_eq ha' hb' (by rw [hs]; exact h), pairJ_eq ha hb h, hs, hd, mul_div_assoc]
    have hx : |(a - b) / (a + b)| ≤ 1 := by
      rw [abs_div, abs_of_pos h, div_le_one h, abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left (phi_contract hc hx) (by linarith : 0 ≤ (a + b) / 2)
    linarith

lemma pairJ_smul (r : ℝ) (a b : ℝ) : pairJ (r * a) (r * b) = r * pairJ a b := by
  unfold pairJ
  rw [← mul_add, negMulLog_mul, negMulLog_mul, negMulLog_mul]; ring

/-- `a log(a/b)`-type tangent bound behind the log-sum inequality. -/
lemma pairJ_ge {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpa : p = 0 → a = 0) (hqb : q = 0 → b = 0) :
    (if a = 0 then 0 else a * (log p - log (p + q))) + (if b = 0 then 0 else b * (log q - log (p + q)))
      + (a + b) * log 2 ≤ pairJ a b := by
  have g : ∀ x y : ℝ, 0 ≤ x → 0 < y → negMulLog x ≤ -x * log y + (y - x) := by
    intro x y hx hy
    rcases hx.eq_or_lt with h | h
    · simp [← h, hy.le]
    · have := log_le_sub_one_of_pos (div_pos hy h)
      rw [log_div hy.ne' h.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have h3 : x * (y / x - 1) = y - x := by field_simp
      rw [h3] at h2
      unfold negMulLog; linarith
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2, pairJ]
  have hpq : 0 < p + q := by
    rcases (add_nonneg hp hq).eq_or_lt with h' | h'
    · have h1 := hpa (by linarith)
      have h2 := hqb (by linarith)
      linarith
    · exact h'
  -- compare with the point `((a+b)p/(p+q), (a+b)q/(p+q))`
  have ga : negMulLog a ≤ (if a = 0 then 0 else -a * (log (a + b) + log p - log (p + q)))
      + ((a + b) * p / (p + q) - a) := by
    split_ifs with h0
    · rw [h0]; simp; positivity
    · have hp0 : 0 < p := lt_of_le_of_ne hp fun h' => h0 (hpa h'.symm)
      have := g a ((a + b) * p / (p + q)) ha (by positivity)
      rwa [log_div (by positivity) hpq.ne', log_mul h.ne' hp0.ne'] at this
  have gb : negMulLog b ≤ (if b = 0 then 0 else -b * (log (a + b) + log q - log (p + q)))
      + ((a + b) * q / (p + q) - b) := by
    split_ifs with h0
    · rw [h0]; simp; positivity
    · have hq0 : 0 < q := lt_of_le_of_ne hq fun h' => h0 (hqb h'.symm)
      have := g b ((a + b) * q / (p + q)) hb (by positivity)
      rwa [log_div (by positivity) hpq.ne', log_mul h.ne' hq0.ne'] at this
  have hsum : (a + b) * p / (p + q) + (a + b) * q / (p + q) = a + b := by field_simp
  unfold pairJ
  have hab : negMulLog (a + b) = -(a + b) * log (a + b) := rfl
  split_ifs at ga gb ⊢ with h1 h2 h2 <;> (try subst h1) <;> (try subst h2) <;>
    rw [hab] <;> nlinarith

/-- Subadditivity (joint convexity) of `pairJ`. -/
lemma pairJ_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) : pairJ (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, pairJ (a i) (b i) := by
  classical
  set p := ∑ i ∈ s, a i with hpdef
  set q := ∑ i ∈ s, b i with hqdef
  have hp : 0 ≤ p := Finset.sum_nonneg fun i _ => ha i
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => hb i
  have h : ∀ i ∈ s, a i * (log p - log (p + q)) + b i * (log q - log (p + q))
      + (a i + b i) * log 2 ≤ pairJ (a i) (b i) := by
    intro i hi
    have := pairJ_ge (ha i) (hb i) hp hq
      (fun h => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h i hi)
      (fun h => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hb i).1 h i hi)
    refine le_trans (le_of_eq ?_) this
    congr 2 <;> split_ifs with h0 <;> simp [h0]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_add_distrib, ← hpdef, ← hqdef]
  unfold pairJ negMulLog; ring

/-! ### Words -/

/-- `∑ Q log (2^m Q)`. -/
noncomputable def defect {m : ℕ} (Q : (Fin m → Bool) → ℝ) : ℝ :=
  (m * log 2) * ∑ t, Q t - ∑ t, negMulLog (Q t)

/-- Transition kernel of independent sign noise with biases `c i`. -/
noncomputable def noiseK {m : ℕ} (c : Fin m → ℝ) (t t' : Fin m → Bool) : ℝ :=
  ∏ i, (1 + c i * (sgn (t i) * sgn (t' i))) / 2

/-- Action of the noise kernel. -/
noncomputable def noise {m : ℕ} (c : Fin m → ℝ) (Q : (Fin m → Bool) → ℝ) (t : Fin m → Bool) : ℝ :=
  ∑ t', noiseK c t t' * Q t'

lemma sum_word_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ t, f t = ∑ w : Fin m → Bool, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp f, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool, add_comm]; rfl

lemma sgn_mul_abs (a b : Bool) : sgn a * sgn b = 1 ∨ sgn a * sgn b = -1 := by
  cases a <;> cases b <;> simp [sgn]

lemma noiseK_nonneg {m : ℕ} {c : Fin m → ℝ} (hc : ∀ i, |c i| ≤ 1) (t t' : Fin m → Bool) :
    0 ≤ noiseK c t t' := by
  refine Finset.prod_nonneg fun i _ => ?_
  obtain ⟨h1, h2⟩ := abs_le.1 (hc i)
  rcases sgn_mul_abs (t i) (t' i) with h | h <;> rw [h] <;> linarith

lemma noiseK_sum {m : ℕ} (c : Fin m → ℝ) (t' : Fin m → Bool) : ∑ t, noiseK c t t' = 1 := by
  unfold noiseK
  rw [← Fintype.prod_sum (fun i b => (1 + c i * (sgn b * sgn (t' i))) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]; cases t' i <;> simp [sgn] <;> ring

/-- Marginal on the last `m` coordinates. -/
def tailMarg {m : ℕ} (Q : (Fin (m + 1) → Bool) → ℝ) (w : Fin m → Bool) : ℝ :=
  Q (Fin.cons false w) + Q (Fin.cons true w)

lemma defect_succ {m : ℕ} (Q : (Fin (m + 1) → Bool) → ℝ) :
    defect Q = defect (tailMarg Q) + ∑ w, pairJ (Q (Fin.cons false w)) (Q (Fin.cons true w)) := by
  unfold defect pairJ tailMarg
  rw [sum_word_succ, sum_word_succ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  push_cast; ring

lemma noise_cons {m : ℕ} (c : Fin (m + 1) → ℝ) (Q : (Fin (m + 1) → Bool) → ℝ) (b : Bool)
    (w : Fin m → Bool) : noise c Q (Fin.cons b w) = ∑ w', noiseK (Fin.tail c) w w' *
      ((1 + c 0 * sgn b) / 2 * Q (Fin.cons false w') + (1 - c 0 * sgn b) / 2 * Q (Fin.cons true w')) := by
  unfold noise
  rw [sum_word_succ]
  refine Finset.sum_congr rfl fun w' _ => ?_
  unfold noiseK
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
  simp [sgn]; ring

lemma tailMarg_noise {m : ℕ} (c : Fin (m + 1) → ℝ) (Q : (Fin (m + 1) → Bool) → ℝ) :
    tailMarg (noise c Q) = noise (Fin.tail c) (tailMarg Q) := by
  funext w
  unfold tailMarg
  rw [noise_cons, noise_cons, ← Finset.sum_add_distrib]
  unfold noise
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp [sgn]; ring

lemma pair_noise_le {m : ℕ} (c : Fin (m + 1) → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (Q : (Fin (m + 1) → Bool) → ℝ) (hQ : ∀ t, 0 ≤ Q t) :
    ∑ w, pairJ (noise c Q (Fin.cons false w)) (noise c Q (Fin.cons true w)) ≤
      c 0 ^ 2 * ∑ w, pairJ (Q (Fin.cons false w)) (Q (Fin.cons true w)) := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 (hc 0)
  have hK := fun w w' => noiseK_nonneg (c := Fin.tail c) (fun i => hc i.succ) w w'
  have h : ∀ w, pairJ (noise c Q (Fin.cons false w)) (noise c Q (Fin.cons true w)) ≤
      ∑ w', noiseK (Fin.tail c) w w' *
        (c 0 ^ 2 * pairJ (Q (Fin.cons false w')) (Q (Fin.cons true w'))) := by
    intro w
    rw [noise_cons, noise_cons]
    refine (pairJ_sum_le _ _ _ (fun w' => ?_) (fun w' => ?_)).trans
      (Finset.sum_le_sum fun w' _ => ?_)
    · refine mul_nonneg (hK _ _) (add_nonneg (mul_nonneg ?_ (hQ _)) (mul_nonneg ?_ (hQ _))) <;>
        simp [sgn] <;> linarith
    · refine mul_nonneg (hK _ _) (add_nonneg (mul_nonneg ?_ (hQ _)) (mul_nonneg ?_ (hQ _))) <;>
        simp [sgn] <;> linarith
    · rw [pairJ_smul]
      refine mul_le_mul_of_nonneg_left ?_ (hK _ _)
      have := pairJ_contract (hc 0) (hQ (Fin.cons false w')) (hQ (Fin.cons true w'))
      simpa [sgn, sub_eq_add_neg] using this
  refine (Finset.sum_le_sum fun w _ => h w).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, noiseK_sum, one_mul, Finset.mul_sum]

lemma sum_tailMarg {m : ℕ} (Q : (Fin (m + 1) → Bool) → ℝ) : ∑ w, tailMarg Q w = ∑ t, Q t :=
  (sum_word_succ Q).symm

lemma defect_zero (Q : (Fin 0 → Bool) → ℝ) (h : ∑ t, Q t = 1) : defect Q = 0 := by
  rw [Fintype.sum_unique] at h
  unfold defect
  rw [Fintype.sum_unique, Fintype.sum_unique, h]; simp

/-- **Contraction.** With coordinate weights `r ≥ 0`, `∑ r = 1`, and noise levels `c(z_i)`. -/
theorem defect_contract (r c : Bool → ℝ) (hr : ∀ b, 0 ≤ r b) (hr1 : ∑ b, r b = 1)
    (hc : ∀ b, |c b| ≤ 1) : ∀ {m : ℕ} (Q : (Fin m → Bool) → ℝ), (∀ t, 0 ≤ Q t) → ∑ t, Q t = 1 →
    ∑ z : Fin m → Bool, (∏ i, r (z i)) * defect (noise (fun i => c (z i)) Q) ≤
      (∑ b, r b * c b ^ 2) * defect Q
  | 0, Q, _, h1 => by
    have h : ∀ z : Fin 0 → Bool, noise (fun i => c (z i)) Q = Q := fun z => by
      funext t
      unfold noise
      rw [Fintype.sum_unique, noiseK, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg Q (Subsingleton.elim _ _)
    simp [h, defect_zero Q h1]
  | m + 1, Q, hQ, h1 => by
    set τ := ∑ b, r b * c b ^ 2 with hτ
    have hq : ∀ w, 0 ≤ tailMarg Q w := fun w => add_nonneg (hQ _) (hQ _)
    have ih := defect_contract r c hr hr1 hc (tailMarg Q) hq (by rw [sum_tailMarg, h1])
    set A := ∑ w, pairJ (Q (Fin.cons false w)) (Q (Fin.cons true w)) with hA
    set W : (Fin m → Bool) → ℝ := fun z => ∏ i, r (z i) with hW
    have hWs : ∑ z, W z = 1 := by
      rw [hW, ← Fintype.prod_sum (fun _ b => r b)]
      exact Finset.prod_eq_one fun _ _ => hr1
    have hW0 : ∀ z, 0 ≤ W z := fun z => Finset.prod_nonneg fun i _ => hr _
    have step : ∀ (b : Bool) (z : Fin m → Bool),
        (∏ i, r ((Fin.cons b z : Fin (m + 1) → Bool) i)) *
          defect (noise (fun i => c ((Fin.cons b z : Fin (m + 1) → Bool) i)) Q) ≤
        r b * (W z * defect (noise (fun i => c (z i)) (tailMarg Q)) + W z * (c b ^ 2 * A)) := by
      intro b z
      rw [Fin.prod_univ_succ, defect_succ, tailMarg_noise]
      have hp := pair_noise_le (fun i => c ((Fin.cons b z : Fin (m + 1) → Bool) i))
        (fun i => hc _) Q hQ
      simp only [Fin.cons_zero, Fin.cons_succ] at hp ⊢
      have ht : Fin.tail (fun i => c ((Fin.cons b z : Fin (m + 1) → Bool) i)) =
          fun i => c (z i) := by funext i; simp [Fin.tail]
      rw [ht, ← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (hW0 z)) (hr b)
    rw [sum_word_succ, Finset.sum_add_distrib]
    have hsum : ∀ b, ∑ z, r b * (W z * defect (noise (fun i => c (z i)) (tailMarg Q)) +
        W z * (c b ^ 2 * A)) = r b * (∑ z, W z * defect (noise (fun i => c (z i)) (tailMarg Q)))
          + r b * c b ^ 2 * A := fun b => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hWs]; ring
    refine (add_le_add (Finset.sum_le_sum fun z _ => step false z)
      (Finset.sum_le_sum fun z _ => step true z)).trans ?_
    rw [hsum, hsum, defect_succ Q, ← hA]
    rw [Fintype.sum_bool] at hr1 hτ
    set X := ∑ z, W z * defect (noise (fun i => c (z i)) (tailMarg Q))
    calc _ = (r true + r false) * X + (r true * c true ^ 2 + r false * c false ^ 2) * A := by ring
      _ = X + τ * A := by rw [hr1, ← hτ, one_mul]
      _ ≤ τ * defect (tailMarg Q) + τ * A := by linarith
      _ = _ := by ring

end InfoTheory.PaperProofs.KornerMartonModuloSum
