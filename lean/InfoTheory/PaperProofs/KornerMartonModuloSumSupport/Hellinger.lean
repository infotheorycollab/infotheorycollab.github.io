import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy

/-!
# Divergence versus squared Hellinger distance

Elementary finite inequalities, in nats: `D(P‖Q) ≥ ∑ (√P - √Q)²`, its consequence for test
functions, and the `χ²` upper bound `D(P‖Q) ≤ ∑ (P - Q)²/Q`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Unnormalized squared Hellinger distance `∑ (√p - √q)²` of two finite arrays. -/
noncomputable def hell (p q : α → ℝ) : ℝ := ∑ a, (√(p a) - √(q a)) ^ 2

/-- Bhattacharyya coefficient `∑ √p √q`. -/
noncomputable def bhat (p q : α → ℝ) : ℝ := ∑ a, √(p a) * √(q a)

lemma hell_nonneg (p q : α → ℝ) : 0 ≤ hell p q := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bhat_nonneg (p q : α → ℝ) : 0 ≤ bhat p q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma hell_comm (p q : α → ℝ) : hell p q = hell q p :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma bhat_comm (p q : α → ℝ) : bhat p q = bhat q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma hell_self (p : α → ℝ) : hell p p = 0 := by simp [hell]

lemma hell_eq (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) : hell p q = 2 - 2 * bhat p q := by
  have : ∀ a, (√(p a) - √(q a)) ^ 2 = p a + q a - 2 * (√(p a) * √(q a)) := fun a => by
    rw [sub_sq, Real.sq_sqrt (hp a), Real.sq_sqrt (hq a)]; ring
  unfold hell bhat
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]; ring

/-- Parallelogram-type bound: `h(p,r) ≤ 2 h(p,q) + 2 h(q,r)`. -/
lemma hell_triangle (p q r : α → ℝ) : hell p r ≤ 2 * hell p q + 2 * hell q r := by
  unfold hell
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  nlinarith [sq_nonneg ((√(p a) - √(q a)) - (√(q a) - √(r a)))]

lemma eq_of_hell_eq_zero (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (h : hell p q = 0) : p = q := by
  funext a
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (√(p a) - √(q a)))).1 h a
    (Finset.mem_univ a)
  have h2 : √(p a) = √(q a) := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h1; linarith
  rw [← Real.sq_sqrt (hp a), h2, Real.sq_sqrt (hq a)]

/-- Convexity of the squared Hellinger distance in its second argument, for mixtures. -/
lemma hell_mix_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (p : α → ℝ) (L : ι → α → ℝ) (hp : ∀ a, 0 ≤ p a) (hL : ∀ i a, 0 ≤ L i a)
    {η : ℝ} (hη : ∀ i, hell p (L i) ≤ η) :
    hell p (fun a => ∑ i, w i * L i a) ≤ η := by
  have key : ∀ a, (√(p a) - √(∑ i, w i * L i a)) ^ 2 ≤ ∑ i, w i * (√(p a) - √(L i a)) ^ 2 := by
    intro a
    set s := ∑ i, w i * √(L i a) with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _)
    have hQ0 : 0 ≤ ∑ i, w i * L i a := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hL i a)
    have hcs : s ^ 2 ≤ ∑ i, w i * L i a := by
      have h := Finset.sum_nonneg (s := Finset.univ)
        (f := fun i => w i * (√(L i a) - s) ^ 2) fun i _ => mul_nonneg (hw i) (sq_nonneg _)
      have he : ∑ i, w i * (√(L i a) - s) ^ 2 = (∑ i, w i * L i a) - s ^ 2 := by
        have : ∀ i, w i * (√(L i a) - s) ^ 2
            = w i * L i a - 2 * s * (w i * √(L i a)) + w i * s ^ 2 := fun i => by
          rw [sub_sq, Real.sq_sqrt (hL i a)]; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hw1, ← hs]; ring
      rw [he] at h; linarith
    have hle : s ≤ √(∑ i, w i * L i a) := Real.le_sqrt_of_sq_le hcs
    have he : ∑ i, w i * (√(p a) - √(L i a)) ^ 2
        = p a - 2 * √(p a) * s + ∑ i, w i * L i a := by
      have : ∀ i, w i * (√(p a) - √(L i a)) ^ 2
          = w i * p a - 2 * √(p a) * (w i * √(L i a)) + w i * L i a := fun i => by
        rw [sub_sq, Real.sq_sqrt (hL i a), Real.sq_sqrt (hp a)]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hw1, ← hs]; ring
    rw [he, sub_sq, Real.sq_sqrt (hp a), Real.sq_sqrt hQ0]
    have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (p a))
    linarith
  calc hell p (fun a => ∑ i, w i * L i a)
      ≤ ∑ a, ∑ i, w i * (√(p a) - √(L i a)) ^ 2 := Finset.sum_le_sum fun a _ => key a
    _ = ∑ i, w i * hell p (L i) := by
        rw [Finset.sum_comm]; simp_rw [hell, Finset.mul_sum]
    _ ≤ ∑ i, w i * η := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hη i) (hw i)
    _ = η := by rw [← Finset.sum_mul, hw1, one_mul]

/-- `BC² ≤ 2 ∑ min(p,q)` for probability vectors. -/
lemma bhat_sq_le (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    bhat p q ^ 2 ≤ 2 * ∑ a, min (p a) (q a) := by
  have h1 : bhat p q = ∑ a, √(min (p a) (q a)) * √(max (p a) (q a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases le_total (p a) (q a) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => √(min (p a) (q a))) (fun a => √(max (p a) (q a)))
  have h3 : ∑ a, √(min (p a) (q a)) ^ 2 = ∑ a, min (p a) (q a) :=
    Finset.sum_congr rfl fun a _ => Real.sq_sqrt (le_min (hp a) (hq a))
  have h4 : ∑ a, √(max (p a) (q a)) ^ 2 ≤ 2 := by
    calc _ = ∑ a, max (p a) (q a) :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt (le_max_of_le_left (hp a))
      _ ≤ ∑ a, (p a + q a) := Finset.sum_le_sum fun a _ =>
          max_le (by linarith [hq a]) (by linarith [hp a])
      _ = 2 := by rw [Finset.sum_add_distrib, hp1, hq1]; norm_num
  rw [h1]
  have h5 : 0 ≤ ∑ a, min (p a) (q a) := Finset.sum_nonneg fun a _ => le_min (hp a) (hq a)
  rw [h3] at h2
  nlinarith

/-- `D(P‖Q) ≥ ∑ (√P - √Q)²` in nats. -/
theorem hell_le_klDivergence (P Q : ProbDist α) (hac : AbsCont P Q) :
    hell P.pmf Q.pmf ≤ Real.log 2 * klDivergence P Q := by
  rw [hell_eq _ _ P.nonneg Q.nonneg P.sum_one Q.sum_one]
  have h : ∀ a, 2 * P.pmf a - 2 * (√(P.pmf a) * √(Q.pmf a)) ≤
      Real.log 2 * (if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a)) := by
    intro a
    split_ifs with h0
    · have : P.pmf a = 0 := le_antisymm h0 (P.nonneg a)
      simp [this]
    · push Not at h0
      have hq : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) fun h => h0.ne' (hac a h.symm)
      set s := √(P.pmf a)
      set t := √(Q.pmf a)
      have hs : 0 < s := Real.sqrt_pos.2 h0
      have ht : 0 < t := Real.sqrt_pos.2 hq
      have hs2 : s ^ 2 = P.pmf a := Real.sq_sqrt h0.le
      have ht2 : t ^ 2 = Q.pmf a := Real.sq_sqrt hq.le
      have hlog : Real.log (P.pmf a / Q.pmf a) = -(2 * Real.log (t / s)) := by
        have e1 : P.pmf a / Q.pmf a = ((t / s) ^ 2)⁻¹ := by
          rw [← hs2, ← ht2, div_pow, inv_div]
        rw [e1, Real.log_inv, Real.log_pow]; norm_num
      have hl := Real.log_le_sub_one_of_pos (div_pos ht hs)
      have e : Real.log 2 * (P.pmf a * log2 (P.pmf a / Q.pmf a))
          = P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
        unfold log2; field_simp [log_two_pos.ne']
      rw [e, hlog, ← hs2]
      have h3 : s ^ 2 * (t / s) = s * t := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg s)]
  calc 2 - 2 * bhat P.pmf Q.pmf
      = ∑ a, (2 * P.pmf a - 2 * (√(P.pmf a) * √(Q.pmf a))) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one]
        simp [bhat]
    _ ≤ _ := by
        unfold klDivergence; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => h a

/-- Test-function bound: `(∑ (P-Q) f)² ≤ 4 D(P‖Q)` (nats) for `|f| ≤ 1`. -/
theorem test_sq_le_klDivergence (P Q : ProbDist α) (hac : AbsCont P Q) (f : α → ℝ)
    (hf : ∀ a, |f a| ≤ 1) :
    (∑ a, (P.pmf a - Q.pmf a) * f a) ^ 2 ≤ 4 * (Real.log 2 * klDivergence P Q) := by
  have hH := hell_le_klDivergence P Q hac
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => √(P.pmf a) - √(Q.pmf a)) (fun a => (√(P.pmf a) + √(Q.pmf a)) * f a)
  have e1 : ∑ a, (√(P.pmf a) - √(Q.pmf a)) * ((√(P.pmf a) + √(Q.pmf a)) * f a)
      = ∑ a, (P.pmf a - Q.pmf a) * f a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := Real.sq_sqrt (P.nonneg a)
    have h2 := Real.sq_sqrt (Q.nonneg a)
    calc _ = (√(P.pmf a) ^ 2 - √(Q.pmf a) ^ 2) * f a := by ring
      _ = _ := by rw [h1, h2]
  have e2 : ∑ a, ((√(P.pmf a) + √(Q.pmf a)) * f a) ^ 2 ≤ 4 := by
    calc _ ≤ ∑ a, (2 * P.pmf a + 2 * Q.pmf a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 := Real.sq_sqrt (P.nonneg a)
          have h2 := Real.sq_sqrt (Q.nonneg a)
          have h3 : f a ^ 2 ≤ 1 := by
            have := hf a; rw [← sq_abs]; nlinarith [abs_nonneg (f a)]
          have h4 : (√(P.pmf a) + √(Q.pmf a)) ^ 2 ≤ 2 * P.pmf a + 2 * Q.pmf a := by
            nlinarith [sq_nonneg (√(P.pmf a) - √(Q.pmf a))]
          rw [mul_pow]
          nlinarith [sq_nonneg (√(P.pmf a) + √(Q.pmf a)), sq_nonneg (f a)]
      _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, Q.sum_one]
          norm_num
  rw [e1] at hcs
  have h0 : 0 ≤ hell P.pmf Q.pmf := hell_nonneg _ _
  have : (∑ a, (√(P.pmf a) - √(Q.pmf a)) ^ 2) = hell P.pmf Q.pmf := rfl
  rw [this] at hcs
  nlinarith [mul_le_mul_of_nonneg_left e2 h0]

/-- `D(P‖Q) ≤ ∑ (P-Q)²/Q` in nats. -/
theorem klDivergence_le_chi (P Q : ProbDist α) (hac : AbsCont P Q) :
    Real.log 2 * klDivergence P Q ≤ ∑ a, (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a := by
  have h : ∀ a, Real.log 2 * (if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a))
      ≤ (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a + (P.pmf a - Q.pmf a) := by
    intro a
    split_ifs with h0
    · have h1 : P.pmf a = 0 := le_antisymm h0 (P.nonneg a)
      rw [h1]
      by_cases hq : Q.pmf a = 0
      · simp [hq]
      · have : (0 - Q.pmf a) ^ 2 / Q.pmf a = Q.pmf a := by field_simp; ring
        rw [this]; simp
    · push Not at h0
      have hq : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) fun h => h0.ne' (hac a h.symm)
      have e : Real.log 2 * (P.pmf a * log2 (P.pmf a / Q.pmf a))
          = P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
        unfold log2; field_simp [log_two_pos.ne']
      rw [e]
      have hl := Real.log_le_sub_one_of_pos (div_pos h0 hq)
      have h3 := mul_le_mul_of_nonneg_left hl h0.le
      have h4 : P.pmf a * (P.pmf a / Q.pmf a - 1)
          = (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a + (P.pmf a - Q.pmf a) := by field_simp; ring
      linarith
  unfold klDivergence
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, P.sum_one, Q.sum_one]; simp

end InfoTheory.PaperProofs.KornerMartonModuloSum
