import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Defs

/-!
# The two-state backward representation

Hidden path `h : Word (n+1)`, reconstruction `y : Word n`, source `x : Word n`. `jointW p d d'` is
the joint law of the hidden chain, the emissions `A_y(d)` and a binary symmetric channel with
crossover `d'`.
-/

open scoped BigOperators
open Finset InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- Spin of a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
lemma sg_mul_ne {a b : Bool} (h : a ≠ b) : sg a * sg b = -1 := by
  cases a <;> cases b <;> simp_all [sg]

/-- `r = √ρ`, `ρ = 1 - 2p`. -/
noncomputable def rr (p : ℝ) : ℝ := Real.sqrt (1 - 2 * p)

/-- The matrices `A_y(d)`, entry `(a, b)`. -/
noncomputable def A (p d : ℝ) (y a b : Bool) : ℝ :=
  1 / 4 * (if a = b then 1 + (1 - 2 * p) + 2 * sg y * sg a * rr p / (1 - 2 * d)
    else 1 - (1 - 2 * p))

/-- Transition matrix of the hidden chain. -/
noncomputable def T (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

lemma A_ne {p d : ℝ} {a b : Bool} (h : a ≠ b) (y : Bool) : A p d y a b = p / 2 := by
  rw [A, if_neg h]; ring

lemma A_eq {p d : ℝ} (y a : Bool) :
    A p d y a a = (1 - p) / 2 + sg y * sg a * (rr p / (2 * (1 - 2 * d))) := by
  rw [A, if_pos rfl]
  by_cases h : 1 - 2 * d = 0
  · simp [h]; ring
  · field_simp; ring

lemma A_add_not (p d : ℝ) (y a b : Bool) : A p d y a b + A p d (!y) a b = T p a b := by
  by_cases h : a = b
  · subst h; rw [A_eq, A_eq, sg_not, T, if_pos rfl]; ring
  · rw [A_ne h, A_ne h, T, if_neg h]; ring

lemma sum_A (p d : ℝ) (a b : Bool) : ∑ y : Bool, A p d y a b = T p a b := by
  rw [Fintype.sum_bool]; exact A_add_not p d true a b

lemma T_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (a b : Bool) : 0 < T p a b := by
  unfold T; split_ifs <;> linarith

/-- **Threshold.** For `0 ≤ d < 1/2` the entries are nonnegative iff `d ≤ D_c`. -/
theorem A_nonneg_iff {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd : d < 1 / 2) :
    (∀ y a b, 0 ≤ A p d y a b) ↔ d ≤ criticalDistortion p := by
  have h1 : 0 < 1 - p := by linarith
  have hz : 0 < 1 - 2 * d := by linarith
  have hD := one_sub_two_Dc hp
  have key : d ≤ criticalDistortion p ↔ rr p / (2 * (1 - 2 * d)) ≤ (1 - p) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), rr]
    have e : Real.sqrt (1 - 2 * p) = (1 - 2 * criticalDistortion p) * (1 - p) := by
      rw [hD]; field_simp
    rw [e]
    constructor
    · intro h; nlinarith
    · intro h
      by_contra hc
      push Not at hc
      nlinarith
  have hr : 0 ≤ rr p / (2 * (1 - 2 * d)) := by unfold rr; positivity
  rw [key]
  constructor
  · intro h
    have := h true false false
    rw [A_eq] at this
    simp [sg] at this
    linarith
  · intro h y a b
    by_cases hab : a = b
    · subst hab
      rw [A_eq]
      have : -(rr p / (2 * (1 - 2 * d))) ≤ sg y * sg a * (rr p / (2 * (1 - 2 * d))) := by
        cases y <;> cases a <;> simp [sg] <;> linarith
      linarith
    · rw [A_ne hab]; positivity

/-- Edge weight of `(h_{i-1}, h_i, x_i)` when the channel crossover is `d'`. -/
noncomputable def G (p d d' : ℝ) (x a b : Bool) : ℝ :=
  (1 - d') * A p d x a b + d' * A p d (!x) a b

/-- `u_x(a) = 1 + x a r`. -/
noncomputable def uu (p : ℝ) (x a : Bool) : ℝ := 1 + sg x * sg a * rr p

lemma rr_sq {p : ℝ} (hp : p < 1 / 2) : rr p ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)

lemma rr_nonneg (p : ℝ) : 0 ≤ rr p := Real.sqrt_nonneg _

lemma rr_lt_one {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : rr p < 1 := by
  have := rr_sq hp; have := rr_nonneg p; nlinarith

/-- **Rank one:** `G_x = ¼ u_x u_xᵀ` when the channel crossover is `d`. -/
theorem G_rank_one {p d : ℝ} (hp : p < 1 / 2) (hd : d < 1 / 2) (x a b : Bool) :
    G p d d x a b = 1 / 4 * (uu p x a * uu p x b) := by
  have hz : 1 - 2 * d ≠ 0 := by linarith
  have hr := rr_sq hp
  unfold G uu
  by_cases h : a = b
  · subst h
    rw [A_eq, A_eq, sg_not]
    have e : (1 + sg x * sg a * rr p) * (1 + sg x * sg a * rr p) =
        1 + 2 * (sg x * sg a * rr p) + (sg x * sg x) * (sg a * sg a) * rr p ^ 2 := by ring
    have hq : rr p / (2 * (1 - 2 * d)) * (1 - 2 * d) = rr p / 2 := by field_simp
    rw [e, sg_mul_self, sg_mul_self, hr]
    linear_combination (sg x * sg a) * hq
  · rw [A_ne h, A_ne h]
    have e : (1 + sg x * sg a * rr p) * (1 + sg x * sg b * rr p) =
        1 + sg x * sg a * rr p + sg x * sg b * rr p
          + (sg x * sg x) * (sg a * sg b) * rr p ^ 2 := by ring
    have e2 : sg b = -sg a := by cases a <;> cases b <;> simp_all [sg]
    rw [e, sg_mul_self, sg_mul_ne h, hr, e2]
    ring

lemma uu_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (x a : Bool) : 0 < uu p x a := by
  have := rr_lt_one hp0 hp; have := rr_nonneg p
  cases x <;> cases a <;> simp [uu, sg] <;> linarith

lemma G_pos {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd : d < 1 / 2) (x a b : Bool) :
    0 < G p d d x a b := by
  rw [G_rank_one hp hd]
  have := uu_pos hp0 hp x a; have := uu_pos hp0 hp x b
  positivity

lemma sum_uu (p : ℝ) (x : Bool) : ∑ a : Bool, uu p x a = 2 := by
  simp [uu, sg]; ring

lemma sum_uu_mul {p : ℝ} (hp : p < 1 / 2) (x x' : Bool) :
    ∑ a : Bool, uu p x a * uu p x' a = 4 * (if x = x' then 1 - p else p) := by
  have hr := rr_sq hp
  cases x <;> cases x' <;> simp [uu, sg] <;> nlinarith

/-- Joint weight of hidden path, reconstruction and source word. -/
noncomputable def jointW (p d d' : ℝ) {n : ℕ} (h : Word (n + 1)) (y x : Word n) : ℝ :=
  1 / 2 * ∏ i : Fin n, (A p d (y i) (h i.castSucc) (h i.succ) *
    (if x i = y i then 1 - d' else d'))

/-- Reconstruction law `Q_{n,d}`. -/
noncomputable def Qlaw (p d : ℝ) {n : ℕ} (y : Word n) : ℝ :=
  ∑ h : Word (n + 1), 1 / 2 * ∏ i : Fin n, A p d (y i) (h i.castSucc) (h i.succ)

/-- Joint weight of hidden path and source word. -/
noncomputable def hx (p d d' : ℝ) {n : ℕ} (h : Word (n + 1)) (x : Word n) : ℝ :=
  1 / 2 * ∏ i : Fin n, G p d d' (x i) (h i.castSucc) (h i.succ)

lemma sum_prod_word {n : ℕ} (f : Fin n → Bool → ℝ) :
    ∑ y : Word n, ∏ i, f i (y i) = ∏ i, ∑ b : Bool, f i b := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- Summing out the reconstruction. -/
theorem sum_y_jointW (p d d' : ℝ) {n : ℕ} (h : Word (n + 1)) (x : Word n) :
    ∑ y, jointW p d d' h y x = hx p d d' h x := by
  unfold jointW hx
  rw [← mul_sum, sum_prod_word (fun i b => A p d b (h i.castSucc) (h i.succ) *
    (if x i = b then 1 - d' else d'))]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, G]
  cases x i <;> simp <;> ring

/-- Joint law of reconstruction and source: `Q(y) w_d(d_H(x,y))`. -/
theorem sum_h_jointW (p d : ℝ) {n : ℕ} (y x : Word n) :
    ∑ h, jointW p d d h y x = Qlaw p d y * wt d n (hammingDist x y) := by
  unfold jointW Qlaw
  rw [sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, prod_bsc, mul_assoc]

/-- Partial sums over the hidden path from a fixed initial state. -/
lemma sum_path_aux {p d : ℝ} (hp : p < 1 / 2) (hd : d < 1 / 2) :
    ∀ {n : ℕ} (x : Word (n + 1)) (a : Bool),
      ∑ t : Word (n + 1), ∏ i : Fin (n + 1),
        G p d d (x i) ((Fin.cons a t : Word (n + 2)) i.castSucc) ((Fin.cons a t : Word (n + 2)) i.succ)
        = uu p (x 0) a * bsmsPmf p (n + 1) x
  | 0, x, a => by
      rw [sum_word_succ]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.castSucc_zero, Fin.cons_zero,
        Fin.cons_succ, Fintype.sum_unique]
      simp_rw [G_rank_one hp hd, ← mul_sum]
      rw [sum_uu]
      simp [bsmsPmf]
      ring
  | n + 1, x, a => by
      rw [sum_word_succ]
      have step : ∀ (b : Bool) (t : Word (n + 1)),
          ∏ i : Fin (n + 2), G p d d (x i)
            ((Fin.cons a (Fin.cons b t : Word (n + 2)) : Word (n + 3)) i.castSucc)
            ((Fin.cons a (Fin.cons b t : Word (n + 2)) : Word (n + 3)) i.succ) =
          G p d d (x 0) a b * ∏ i : Fin (n + 1), G p d d ((Fin.tail x : Word (n + 1)) i)
            ((Fin.cons b t : Word (n + 2)) i.castSucc) ((Fin.cons b t : Word (n + 2)) i.succ) := by
        intro b t
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [step, ← mul_sum, sum_path_aux hp hd (Fin.tail x)]
      have e : ∀ b, G p d d (x 0) a b *
          (uu p ((Fin.tail x : Word (n + 1)) 0) b * bsmsPmf p (n + 1) (Fin.tail x)) =
          1 / 4 * uu p (x 0) a * bsmsPmf p (n + 1) (Fin.tail x) *
            (uu p (x 0) b * uu p (x 1) b) := by
        intro b
        rw [G_rank_one hp hd, show (Fin.tail x : Word (n + 1)) 0 = x 1 from rfl]
        ring
      simp_rw [e, ← mul_sum]
      rw [sum_uu_mul hp, bsmsPmf]
      ring

/-- **The source marginal is the Markov law.** -/
theorem sum_hx {p d : ℝ} (hp : p < 1 / 2) (hd : d < 1 / 2) {n : ℕ} (hn : 0 < n) (x : Word n) :
    ∑ h, hx p d d h x = bsmsPmf p n x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold hx
  rw [← mul_sum, sum_word_succ]
  simp_rw [sum_path_aux hp hd x, ← sum_mul]
  rw [sum_uu]
  ring

/-- The two marginal routes agree: `∑_y Q(y) w_d(d_H(x,y)) = P_n(x)`. -/
theorem sum_y_Qlaw {p d : ℝ} (hp : p < 1 / 2) (hd : d < 1 / 2) {n : ℕ} (hn : 0 < n)
    (x : Word n) : ∑ y, Qlaw p d y * wt d n (hammingDist x y) = bsmsPmf p n x := by
  simp_rw [← sum_h_jointW]
  rw [sum_comm]
  simp_rw [sum_y_jointW]
  exact sum_hx hp hd hn x

/-- Conditional probability of an error at an edge, given hidden states and the source bit. -/
noncomputable def qe (p d : ℝ) (x a b : Bool) : ℝ := d * A p d (!x) a b / G p d d x a b

/-- **Errors on hidden flips are `Bern(d)`.** -/
theorem qe_flip {p d : ℝ} (hp0 : 0 < p) {x a b : Bool} (h : a ≠ b) : qe p d x a b = d := by
  rw [qe, G, A_ne h, A_ne h]
  field_simp
  ring

lemma one_sub_qe {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd : d < 1 / 2) (x a b : Bool) :
    1 - qe p d x a b = (1 - d) * A p d x a b / G p d d x a b := by
  have := (G_pos hp0 hp hd x a b).ne'
  rw [qe, eq_div_iff this, sub_mul, div_mul_cancel₀ _ this, G]
  ring

lemma qe_mem {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd0 : 0 < d) (hd : d < 1 / 2)
    (hA : ∀ y a b, 0 ≤ A p d y a b) (x a b : Bool) : 0 ≤ qe p d x a b ∧ qe p d x a b ≤ 1 := by
  have hG := G_pos hp0 hp hd x a b
  constructor
  · exact div_nonneg (mul_nonneg hd0.le (hA _ _ _)) hG.le
  · have := one_sub_qe hp0 hp hd x a b
    have h2 : 0 ≤ (1 - d) * A p d x a b / G p d d x a b :=
      div_nonneg (mul_nonneg (by linarith) (hA _ _ _)) hG.le
    linarith

/-- **Conditional independence of the errors** given the hidden path and the source word. -/
theorem jointW_factor {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd : d < 1 / 2) {n : ℕ}
    (h : Word (n + 1)) (y x : Word n) :
    jointW p d d h y x = hx p d d h x *
      ∏ i : Fin n, (if x i = y i then 1 - qe p d (x i) (h i.castSucc) (h i.succ)
        else qe p d (x i) (h i.castSucc) (h i.succ)) := by
  unfold jointW hx
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hG := (G_pos hp0 hp hd (x i) (h i.castSucc) (h i.succ)).ne'
  split_ifs with hc
  · rw [one_sub_qe hp0 hp hd, mul_div_cancel₀ _ hG, hc]; ring
  · have : y i = !(x i) := by revert hc; cases x i <;> cases y i <;> simp
    rw [qe, mul_div_cancel₀ _ hG, this]; ring

lemma hx_nonneg {p d d' : ℝ} (h0 : 0 ≤ d') (h1 : d' ≤ 1) (hA : ∀ y a b, 0 ≤ A p d y a b) {n : ℕ}
    (h : Word (n + 1)) (x : Word n) : 0 ≤ hx p d d' h x := by
  unfold hx G
  refine mul_nonneg (by norm_num) (prod_nonneg fun i _ => ?_)
  exact add_nonneg (mul_nonneg (by linarith) (hA _ _ _)) (mul_nonneg h0 (hA _ _ _))

lemma Qlaw_nonneg {p d : ℝ} (hA : ∀ y a b, 0 ≤ A p d y a b) {n : ℕ} (y : Word n) :
    0 ≤ Qlaw p d y :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (prod_nonneg fun _ _ => hA _ _ _)

/-- The hidden path is the Markov chain with law `P_{n+1}`. -/
theorem half_prod_T (p : ℝ) {n : ℕ} (h : Word (n + 1)) :
    1 / 2 * ∏ i : Fin n, T p (h i.castSucc) (h i.succ) = bsmsPmf p (n + 1) h :=
  (bsmsPmf_prod p h).symm

/-- **Given the hidden path the source bits are independent** with laws `G/T`. -/
theorem hx_factor {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (d d' : ℝ) {n : ℕ} (h : Word (n + 1))
    (x : Word n) :
    hx p d d' h x = bsmsPmf p (n + 1) h *
      ∏ i : Fin n, (G p d d' (x i) (h i.castSucc) (h i.succ) / T p (h i.castSucc) (h i.succ)) := by
  rw [← half_prod_T, hx, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [mul_div_cancel₀ _ (T_pos hp0 hp _ _).ne']

lemma sum_G (p d d' : ℝ) (a b : Bool) : ∑ x : Bool, G p d d' x a b = T p a b := by
  rw [Fintype.sum_bool, ← A_add_not p d true a b]
  simp only [G, Bool.not_true, Bool.not_false]
  ring

/-- **Balance:** each source bit has conditional probabilities at least `min(d', 1-d')`. -/
theorem G_div_T_ge {p d d' : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hA : ∀ y a b, 0 ≤ A p d y a b)
    (x a b : Bool) : min d' (1 - d') ≤ G p d d' x a b / T p a b := by
  rw [le_div_iff₀ (T_pos hp0 hp a b), ← A_add_not p d x a b, G, mul_add]
  have h1 := mul_le_mul_of_nonneg_right (min_le_right d' (1 - d')) (hA x a b)
  have h2 := mul_le_mul_of_nonneg_right (min_le_left d' (1 - d')) (hA (!x) a b)
  linarith

lemma sum_Qlaw {p d : ℝ} (n : ℕ) : ∑ y : Word n, Qlaw p d y = 1 := by
  unfold Qlaw
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun h _ => ?_) (bsmsPmf_sum p (n + 1))
  rw [← mul_sum, sum_prod_word (fun i b => A p d b (h i.castSucc) (h i.succ))]
  simp_rw [sum_A]
  exact half_prod_T p h

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
