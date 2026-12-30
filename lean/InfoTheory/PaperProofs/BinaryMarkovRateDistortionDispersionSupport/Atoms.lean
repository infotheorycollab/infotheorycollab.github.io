import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Fourier

/-!
# Atoms of the transition count, alone and jointly with a Hamming distance

For independent balanced bits the joint characteristic function of `(F(X), d_H(X,y))` contracts by
a fixed factor every two steps. Fourier inversion then bounds the atoms.
-/

open scoped BigOperators Real
open Finset

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

lemma ph_re (θ : ℝ) : (ph θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
lemma ph_im (θ : ℝ) : (ph θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

/-- Two-point contraction. -/
lemma two_point {η α β : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hα : η ≤ α) (hβ : η ≤ β)
    (hs : α + β = 1) (s t : ℝ) :
    ‖(α : ℂ) * ph s + (β : ℂ) * ph t‖ ≤ 1 - η / 2 * (1 - Real.cos (t - s)) := by
  have hw0 : 0 ≤ 1 - Real.cos (t - s) := by linarith [Real.cos_le_one (t - s)]
  have hw2 : 1 - Real.cos (t - s) ≤ 2 := by linarith [Real.neg_one_le_cos (t - s)]
  have hR : 0 ≤ 1 - η / 2 * (1 - Real.cos (t - s)) := by nlinarith
  have hab : η / 2 ≤ α * β := by nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hβ)]
  refine le_of_sq_le_sq ?_ hR
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ph_re, ph_im, zero_mul, sub_zero, add_zero]
  have e : (α * Real.cos s + β * Real.cos t) * (α * Real.cos s + β * Real.cos t) +
      (α * Real.sin s + β * Real.sin t) * (α * Real.sin s + β * Real.sin t) =
      1 - 2 * (α * β) * (1 - Real.cos (t - s)) := by
    rw [Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq s
    have h2 := Real.sin_sq_add_cos_sq t
    have h3 : (α + β) ^ 2 = 1 := by rw [hs]; norm_num
    linear_combination α ^ 2 * h1 + β ^ 2 * h2 + h3
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hab hw0, sq_nonneg (η / 2 * (1 - Real.cos (t - s)))]

/-- Balanced independent laws. -/
structure Bal {n : ℕ} (η : ℝ) (g : Fin n → Bool → ℝ) : Prop where
  ge : ∀ i b, η ≤ g i b
  sum : ∀ i, ∑ b, g i b = 1

/-- Characteristic function of `(F, d_H)` for a word preceded by the bit `a`. -/
noncomputable def Psi {n : ℕ} (g : Fin n → Bool → ℝ) (y : Word n) (a : Bool) (u v : ℝ) : ℂ :=
  ∑ x : Word n, ((∏ i, g i (x i) : ℝ) : ℂ) *
    ph (u * (trans (Fin.cons a x : Word (n + 1)) : ℝ) + v * (hammingDist x y : ℝ))

noncomputable def bne (a b : Bool) : ℝ := if a = b then 0 else 1

/-- The factor contributed by the middle of three consecutive bits. -/
noncomputable def mid (g : Bool → ℝ) (y a c : Bool) (u v : ℝ) : ℂ :=
  ∑ b : Bool, (g b : ℂ) * ph (u * (bne a b + bne b c) + v * bne b y)

/-- Worst contraction exponent. -/
noncomputable def wm (u v : ℝ) : ℝ :=
  min (1 - Real.cos (2 * u + v)) (1 - Real.cos (2 * u + -v))

lemma wm_nonneg (u v : ℝ) : 0 ≤ wm u v :=
  le_min (by linarith [Real.cos_le_one (2 * u + v)]) (by linarith [Real.cos_le_one (2 * u + -v)])

lemma mid_ne {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {g : Bool → ℝ} (hg : ∀ b, η ≤ g b)
    (hs : ∑ b, g b = 1) (y a : Bool) (u v : ℝ) :
    ‖mid g y a (!a) u v‖ ≤ 1 - η / 2 * (1 - Real.cos v) := by
  rw [Fintype.sum_bool] at hs
  have h := two_point hη0 hη (hg true) (hg false) hs (u * (bne a true + bne true (!a)) + v * bne true y)
    (u * (bne a false + bne false (!a)) + v * bne false y)
  have hc : Real.cos ((u * (bne a false + bne false (!a)) + v * bne false y) -
      (u * (bne a true + bne true (!a)) + v * bne true y)) = Real.cos v := by
    cases a <;> cases y <;>
      simp only [bne, Bool.not_true, Bool.not_false, if_true, if_false, reduceCtorEq] <;>
      first
        | (congr 1; ring1)
        | (rw [← Real.cos_neg]; congr 1; ring1)
  rw [hc] at h
  rw [mid, Fintype.sum_bool]
  exact h

lemma mid_eq {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {g : Bool → ℝ} (hg : ∀ b, η ≤ g b)
    (hs : ∑ b, g b = 1) (y a : Bool) (u v : ℝ) :
    ‖mid g y a a u v‖ ≤ 1 - η / 2 * wm u v := by
  rw [Fintype.sum_bool] at hs
  have h := two_point hη0 hη (hg true) (hg false) hs (u * (bne a true + bne true a) + v * bne true y)
    (u * (bne a false + bne false a) + v * bne false y)
  rw [mid, Fintype.sum_bool]
  refine h.trans ?_
  have : wm u v ≤ 1 - Real.cos ((u * (bne a false + bne false a) + v * bne false y) -
      (u * (bne a true + bne true a) + v * bne true y)) := by
    unfold wm
    cases a <;> cases y
    · refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [← Real.cos_neg]; congr 2; simp [bne]; ring
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [← Real.cos_neg]; congr 2; simp [bne]; ring
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      congr 2; simp [bne]; ring
    · refine (min_le_left _ _).trans (le_of_eq ?_)
      congr 2; simp [bne]; ring
  nlinarith

lemma Psi_step {n : ℕ} (g : Fin (n + 2) → Bool → ℝ) (y : Word (n + 2)) (a : Bool) (u v : ℝ) :
    Psi g y a u v = ∑ c : Bool, ((g 1 c : ℂ) * ph (v * bne c (y 1))) * mid (g 0) (y 0) a c u v *
      Psi (fun i => g i.succ.succ) (fun i => y i.succ.succ) c u v := by
  unfold Psi mid
  rw [sum_word_succ]
  simp_rw [sum_word_succ (n := n)]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hy : y = Fin.cons (y 0) (Fin.cons (y 1) (fun i => y i.succ.succ) : Word (n + 1)) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
  have ht : (trans (Fin.cons a (Fin.cons b (Fin.cons c x : Word (n + 1)) : Word (n + 2)) :
      Word (n + 3)) : ℝ) = bne a b + bne b c + trans (Fin.cons c x : Word (n + 1)) := by
    rw [trans_cons, trans_cons]
    simp only [Fin.cons_zero, bne]
    split_ifs <;> push_cast <;> ring
  have hd : (hammingDist (Fin.cons b (Fin.cons c x : Word (n + 1)) : Word (n + 2)) y : ℝ) =
      bne b (y 0) + bne c (y 1) + hammingDist x (fun i => y i.succ.succ) := by
    conv_lhs => rw [hy]
    rw [hammingDist_cons, hammingDist_cons]
    simp only [bne]
    split_ifs <;> push_cast <;> ring
  have h1 : (Fin.cons b (Fin.cons c x : Word (n + 1)) : Word (n + 2)) 1 = c := rfl
  rw [ht, hd, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, h1]
  rw [show u * (bne a b + bne b c + (trans (Fin.cons c x : Word (n + 1)) : ℝ)) +
      v * (bne b (y 0) + bne c (y 1) + (hammingDist x (fun i => y i.succ.succ) : ℝ)) =
      v * bne c (y 1) + ((u * (bne a b + bne b c) + v * bne b (y 0)) +
        (u * (trans (Fin.cons c x : Word (n + 1)) : ℝ) +
          v * (hammingDist x (fun i => y i.succ.succ) : ℝ))) by ring, ph_add, ph_add]
  push_cast
  ring

lemma norm_weights {n : ℕ} {η : ℝ} (hη0 : 0 < η) {g : Fin n → Bool → ℝ} (hg : Bal η g)
    (θ : Word n → ℝ) : ‖∑ x : Word n, ((∏ i, g i (x i) : ℝ) : ℂ) * ph (θ x)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  have : ∀ x : Word n, ‖((∏ i, g i (x i) : ℝ) : ℂ) * ph (θ x)‖ = ∏ i, g i (x i) := fun x => by
    rw [norm_mul, norm_ph, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (prod_nonneg fun i _ => hη0.le.trans (hg.ge _ _))]
  simp_rw [this]
  have := (prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  exact prod_eq_one fun i _ => hg.sum i

set_option maxHeartbeats 1000000 in
/-- **Contraction every two steps.** -/
theorem norm_Psi_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (u v : ℝ) (n : ℕ) :
    ∀ (g : Fin n → Bool → ℝ) (_ : Bal η g) (y : Word n) (a : Bool),
      ‖Psi g y a u v‖ ≤
        Real.exp (-(η ^ 2 / 2 * (n / 2 : ℕ) * ((1 - Real.cos v) + wm u v))) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      intro g hg y a
      have h : ‖Psi g y a u v‖ ≤ 1 := norm_weights hη0 hg _
      refine h.trans (le_of_eq ?_)
      norm_num
  | one =>
      intro g hg y a
      have h : ‖Psi g y a u v‖ ≤ 1 := norm_weights hη0 hg _
      refine h.trans (le_of_eq ?_)
      norm_num
  | more n ih0 _ =>
      intro g hg y a
      have hg' : Bal η (fun i : Fin n => g i.succ.succ) :=
        ⟨fun i b => hg.ge i.succ.succ b, fun i => hg.sum i.succ.succ⟩
      have ih := ih0 (fun i => g i.succ.succ) hg' (fun i => y i.succ.succ)
      set E := Real.exp (-(η ^ 2 / 2 * (n / 2 : ℕ) * ((1 - Real.cos v) + wm u v))) with hE
      have hE0 : 0 < E := Real.exp_pos _
      have hw0 : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
      have hw1 := wm_nonneg u v
      have hpt : ∀ c m, ‖mid (g 0) (y 0) a c u v‖ ≤ m →
          ‖((g 1 c : ℂ) * ph (v * bne c (y 1))) * mid (g 0) (y 0) a c u v *
            Psi (fun i => g i.succ.succ) (fun i => y i.succ.succ) c u v‖ ≤ g 1 c * m * E := by
        intro c m hm
        have hgc : 0 ≤ g 1 c := hη0.le.trans (hg.ge _ _)
        rw [norm_mul, norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hgc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hm hgc) (ih c) (norm_nonneg _)
          (mul_nonneg hgc ((norm_nonneg _).trans hm))
      have h1 := hpt a _ (mid_eq hη0 hη (hg.ge 0) (hg.sum 0) (y 0) a u v)
      have h2 := hpt (!a) _ (mid_ne hη0 hη (hg.ge 0) (hg.sum 0) (y 0) a u v)
      rw [Psi_step]
      have hsum : ∀ f : Bool → ℂ, ∑ c, f c = f a + f (!a) := by
        intro f; cases a <;> simp [add_comm]
      rw [hsum]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have hgs : g 1 a + g 1 (!a) = 1 := by
        have := hg.sum 1; rw [Fintype.sum_bool] at this; cases a <;> simp <;> linarith
      have hga := hg.ge 1 a
      have hgb := hg.ge 1 (!a)
      have key : g 1 a * (1 - η / 2 * wm u v) + g 1 (!a) * (1 - η / 2 * (1 - Real.cos v)) ≤
          Real.exp (-(η ^ 2 / 2 * ((1 - Real.cos v) + wm u v))) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        nlinarith [mul_le_mul_of_nonneg_right hga (mul_nonneg hη0.le hw1),
          mul_le_mul_of_nonneg_right hgb (mul_nonneg hη0.le hw0)]
      calc g 1 a * (1 - η / 2 * wm u v) * E + g 1 (!a) * (1 - η / 2 * (1 - Real.cos v)) * E
          = (g 1 a * (1 - η / 2 * wm u v) + g 1 (!a) * (1 - η / 2 * (1 - Real.cos v))) * E := by
            ring
        _ ≤ Real.exp (-(η ^ 2 / 2 * ((1 - Real.cos v) + wm u v))) * E :=
            mul_le_mul_of_nonneg_right key hE0.le
        _ = _ := by
            rw [hE, ← Real.exp_add, show (n + 2) / 2 = n / 2 + 1 by omega]
            congr 1; push_cast; ring

/-- Characteristic function of the full word. -/
theorem norm_char_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (u v : ℝ) {n : ℕ}
    {g : Fin (n + 1) → Bool → ℝ} (hg : Bal η g) (y : Word (n + 1)) :
    ‖∑ x : Word (n + 1), ((∏ i, g i (x i) : ℝ) : ℂ) *
        ph (u * (trans x : ℝ) + v * (hammingDist x y : ℝ))‖ ≤
      Real.exp (-(η ^ 2 / 2 * (n / 2 : ℕ) * ((1 - Real.cos v) + wm u v))) := by
  have e : ∑ x : Word (n + 1), ((∏ i, g i (x i) : ℝ) : ℂ) *
        ph (u * (trans x : ℝ) + v * (hammingDist x y : ℝ)) =
      ∑ a : Bool, ((g 0 a : ℂ) * ph (v * bne a (y 0))) *
        Psi (fun i => g i.succ) (fun i => y i.succ) a u v := by
    rw [sum_word_succ]
    refine sum_congr rfl fun a _ => ?_
    unfold Psi
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hy : y = Fin.cons (y 0) (fun i => y i.succ) := by
      funext i; exact Fin.cases rfl (fun j => rfl) i
    have hd : (hammingDist (Fin.cons a x : Word (n + 1)) y : ℝ) =
        bne a (y 0) + hammingDist x (fun i => y i.succ) := by
      conv_lhs => rw [hy]
      rw [hammingDist_cons]; simp only [bne]; split_ifs <;> push_cast <;> ring
    rw [hd, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [show u * (trans (Fin.cons a x : Word (n + 1)) : ℝ) +
        v * (bne a (y 0) + (hammingDist x (fun i => y i.succ) : ℝ)) =
        v * bne a (y 0) + (u * (trans (Fin.cons a x : Word (n + 1)) : ℝ) +
          v * (hammingDist x (fun i => y i.succ) : ℝ)) by ring, ph_add]
    push_cast
    ring
  rw [e]
  have h := norm_Psi_le hη0 hη u v n (fun i => g i.succ) ⟨fun i b => hg.ge _ _, fun i => hg.sum _⟩
    (fun i => y i.succ)
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ a, ‖((g 0 a : ℂ) * ph (v * bne a (y 0))) *
      Psi (fun i => g i.succ) (fun i => y i.succ) a u v‖ ≤ g 0 a *
        Real.exp (-(η ^ 2 / 2 * (n / 2 : ℕ) * ((1 - Real.cos v) + wm u v))) := by
    intro a
    have hga : 0 ≤ g 0 a := hη0.le.trans (hg.ge _ _)
    rw [norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg hga]
    gcongr
    exact h a
  refine (sum_le_sum fun a _ => hb a).trans ?_
  rw [← sum_mul, hg.sum, one_mul]

lemma half_ge {n : ℕ} (hn : 3 ≤ n + 1) : ((n : ℝ) + 1) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
  have : n + 1 ≤ 4 * (n / 2) := by omega
  have h : ((n + 1 : ℕ) : ℝ) ≤ ((4 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h
  linarith

/-- **Atoms of the transition count** of independent `η`-balanced bits: at most
`√π / (η √n)` for `n ≥ 3`. -/
theorem trans_atom_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Bool → ℝ} (hg : Bal η g) (f : ℕ) :
    ∑ x : Word n, (if trans x = f then ∏ i, g i (x i) else 0) ≤
      Real.sqrt π / (η * Real.sqrt n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set K := η ^ 2 / 2 * (m / 2 : ℕ) with hK
  have hm := half_ge hn
  have hK0 : 0 < K := by
    have : (0 : ℝ) < (m / 2 : ℕ) := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    positivity
  have hc : ∀ u : ℝ, ‖∑ x : Word (m + 1), ((∏ i, g i (x i) : ℝ) : ℂ) * ph (u * (trans x : ℝ))‖ ≤
      Real.exp (-(K * (1 - Real.cos (2 * u + 0)))) := by
    intro u
    have h := norm_char_le hη0 hη u 0 hg (fun _ => false)
    simpa [wm] using h
  have h := norm_atom_le (fun x : Word (m + 1) => ((∏ i, g i (x i) : ℝ) : ℂ)) trans f
    (g := fun u => Real.exp (-(K * (1 - Real.cos (2 * u + 0))))) (by fun_prop) hc
  rw [peak_double] at h
  have e : ∑ x : Word (m + 1), (if trans x = f then ((∏ i, g i (x i) : ℝ) : ℂ) else 0) =
      ((∑ x : Word (m + 1), (if trans x = f then ∏ i, g i (x i) else 0) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [e, Complex.norm_real] at h
  have h2 := h.trans (peak_le hK0)
  have h3 := (le_abs_self _).trans (le_of_eq (Real.norm_eq_abs _).symm) |>.trans
    ((le_div_iff₀' (by positivity : 0 < 2 * π)).2 h2)
  refine h3.trans ?_
  have hle : π / (2 * K) ≤ (2 * (Real.sqrt π / (η * Real.sqrt ((m + 1 : ℕ) : ℝ)))) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (Nat.cast_nonneg _),
      hK]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by linarith
    push_cast
    rw [show (2 : ℝ) ^ 2 * (π / (η ^ 2 * ((m : ℝ) + 1))) = 4 * π / (η ^ 2 * ((m : ℝ) + 1)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * π * η ^ 2)
    nlinarith
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (by positivity)] at hs
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- **Joint atoms** of the transition count and the Hamming distance to a fixed word: at most
`2π / (η² n)` for `n ≥ 3`. -/
theorem joint_atom_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Bool → ℝ} (hg : Bal η g) (y : Word n) (f j : ℕ) :
    ∑ x : Word n, (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) ≤
      2 * π / (η ^ 2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set K := η ^ 2 / 2 * (m / 2 : ℕ) with hK
  have hm := half_ge hn
  have hm2 : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hK0 : 0 < K := by positivity
  let w : Word (m + 1) → ℂ := fun x => ((∏ i, g i (x i) : ℝ) : ℂ)
  -- first inversion, in the transition count
  have h1 : ∀ v : ℝ, ‖∑ x, (if trans x = f then w x else 0) * ph (v * (hammingDist x y : ℝ))‖ ≤
      peak K / π * Real.exp (-(K * (1 - Real.cos v))) := by
    intro v
    have hc : ∀ u : ℝ, ‖∑ x, (w x * ph (v * (hammingDist x y : ℝ))) * ph (u * (trans x : ℝ))‖ ≤
        Real.exp (-(K * (1 - Real.cos v))) * (Real.exp (-(K * (1 - Real.cos (2 * u + v)))) +
          Real.exp (-(K * (1 - Real.cos (2 * u + -v))))) := by
      intro u
      have h := norm_char_le hη0 hη u v hg y
      have e : ∀ x, (w x * ph (v * (hammingDist x y : ℝ))) * ph (u * (trans x : ℝ)) =
          ((∏ i, g i (x i) : ℝ) : ℂ) * ph (u * (trans x : ℝ) + v * (hammingDist x y : ℝ)) := by
        intro x; rw [ph_add]; ring
      simp_rw [e]
      refine h.trans ?_
      rw [← hK, mul_add, neg_add, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      unfold wm
      rcases min_cases (1 - Real.cos (2 * u + v)) (1 - Real.cos (2 * u + -v)) with h' | h' <;>
        rw [h'.1]
      · linarith [Real.exp_pos (-(K * (1 - Real.cos (2 * u + -v))))]
      · linarith [Real.exp_pos (-(K * (1 - Real.cos (2 * u + v))))]
    have h := norm_atom_le (fun x => w x * ph (v * (hammingDist x y : ℝ))) trans f
      (by fun_prop) hc
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), peak_double, peak_double] at h
    have e : ∀ x, (if trans x = f then w x * ph (v * (hammingDist x y : ℝ)) else 0) =
        (if trans x = f then w x else 0) * ph (v * (hammingDist x y : ℝ)) := by
      intro x; split_ifs <;> simp
    simp_rw [e] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith
  have h2 := norm_atom_le (fun x => if trans x = f then w x else 0) (fun x => hammingDist x y) j
    (by fun_prop) h1
  have e : ∑ x, (if hammingDist x y = j then (if trans x = f then w x else 0) else 0) =
      ((∑ x : Word (m + 1), (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) : ℝ)
        : ℂ) := by
    push_cast
    refine sum_congr rfl fun x _ => ?_
    by_cases hA : trans x = f <;> by_cases hB : hammingDist x y = j <;> simp [hA, hB, w]
  rw [e, Complex.norm_real, intervalIntegral.integral_const_mul] at h2
  change _ ≤ peak K / π * peak K at h2
  have hp := peak_le hK0
  have hp0 := peak_nonneg K
  have hpp : peak K * peak K ≤ π ^ 2 * (π / (2 * K)) := by
    have := mul_le_mul hp hp hp0 (by positivity)
    have e2 : π * Real.sqrt (π / (2 * K)) * (π * Real.sqrt (π / (2 * K))) =
        π ^ 2 * (Real.sqrt (π / (2 * K)) * Real.sqrt (π / (2 * K))) := by ring
    rwa [e2, Real.mul_self_sqrt (by positivity)] at this
  have h3 := (le_abs_self _).trans (le_of_eq (Real.norm_eq_abs _).symm) |>.trans
    ((le_div_iff₀' (by positivity : 0 < 2 * π)).2 h2)
  refine h3.trans ?_
  have h4 : peak K / π * peak K / (2 * π) ≤ π / (4 * K) := by
    rw [show peak K / π * peak K / (2 * π) = peak K * peak K / (2 * π ^ 2) by
      field_simp, div_le_iff₀ (by positivity)]
    refine hpp.trans (le_of_eq ?_)
    field_simp; ring
  refine h4.trans ?_
  rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * π * η ^ 2)
  nlinarith

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
