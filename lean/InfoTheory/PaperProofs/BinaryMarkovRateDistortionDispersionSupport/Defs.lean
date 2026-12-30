import InfoTheory.Known.MarkovSource
import Mathlib.InformationTheory.Hamming
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lossy compression of the binary symmetric Markov source: objects

Words are `Fin n → Bool`. The source law is `Known.MarkovSource.bsmsPmf p n`, distortion is the
Hamming distance, and `Mstar p n D ε` is the least size of a codebook whose excess-distortion
probability is at most `ε`. All logarithms are natural.
-/

open scoped BigOperators
open Finset InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Number of transitions `|{i : i + 1 < n, x_i ≠ x_{i+1}}|`. -/
def trans : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | n + 1, x => (univ.filter fun i : Fin n => x i.castSucc ≠ x i.succ).card

/-- Excess-distortion probability of the codebook `c` at distortion level `D`. -/
noncomputable def failProb (p : ℝ) (n : ℕ) (D : ℝ) {M : ℕ} (c : Fin M → Word n) : ℝ :=
  ∑ x : Word n, if ∀ m, (n : ℝ) * D < hammingDist x (c m) then bsmsPmf p n x else 0

/-- Minimum code size at blocklength `n`, distortion `D` and excess probability `ε`. -/
noncomputable def Mstar (p : ℝ) (n : ℕ) (D ε : ℝ) : ℕ :=
  sInf {M : ℕ | ∃ c : Fin M → Word n, failProb p n D c ≤ ε}

/-- Varentropy rate `V = p(1-p) ln²((1-p)/p)`. -/
noncomputable def V (p : ℝ) : ℝ := p * (1 - p) * Real.log ((1 - p) / p) ^ 2

/-- Standard Gaussian upper tail. -/
noncomputable def Q (z : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi z)

/-- Inverse of the Gaussian tail. -/
noncomputable def Qinv (ε : ℝ) : ℝ := sInf {z : ℝ | Q z ≤ ε}

/-- The expansion `L_n(D) = n[h(p)-h(D)] + √(nV) Q⁻¹(ε) + ½ ln n`. -/
noncomputable def Lexp (p : ℝ) (n : ℕ) (D ε : ℝ) : ℝ :=
  n * (Real.binEntropy p - Real.binEntropy D) + Real.sqrt (n * V p) * Qinv ε + Real.log n / 2

/-- Rate-distortion function in nats per symbol. -/
noncomputable def Rnat (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (D : ℝ) : ℝ :=
  Real.log 2 * bsmsRateDistortion p h0 h1 D

/-- Information density `-ln P_n(x)`. -/
noncomputable def info (p : ℝ) (n : ℕ) (x : Word n) : ℝ := -Real.log (bsmsPmf p n x)

/-- The slope `a = ln((1-p)/p)`. -/
noncomputable def slope (p : ℝ) : ℝ := Real.log ((1 - p) / p)

/-- Weight of a particular pattern of `j` errors, `(1-d)^(n-j) d^j`. -/
noncomputable def wt (d : ℝ) (n j : ℕ) : ℝ := (1 - d) ^ (n - j) * d ^ j

/-! ### Recursions -/

lemma sum_word_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Word (n + 1) → M) :
    ∑ y : Word (n + 1), f y = ∑ b : Bool, ∑ t : Word n, f (Fin.cons b t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm

@[simp] lemma trans_zero (x : Word 0) : trans x = 0 := rfl

@[simp] lemma trans_one (x : Word 1) : trans x = 0 := by simp [trans]

lemma trans_cons {n : ℕ} (b : Bool) (t : Word (n + 1)) :
    trans (Fin.cons b t : Word (n + 2)) = (if b = t 0 then 0 else 1) + trans t := by
  simp only [trans, card_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  simp [ite_not]

lemma trans_lt {n : ℕ} (hn : 0 < n) (x : Word n) : trans x < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [trans]
  exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

lemma hammingDist_cons {n : ℕ} (a b : Bool) (s t : Word n) :
    hammingDist (Fin.cons a s : Word (n + 1)) (Fin.cons b t) =
      (if a = b then 0 else 1) + hammingDist s t := by
  simp only [hammingDist, card_filter]
  rw [Fin.sum_univ_succ]
  simp [ite_not]

lemma hammingDist_le (n : ℕ) (x y : Word n) : hammingDist x y ≤ n := by
  simpa using hammingDist_le_card_fintype (x := x) (y := y)

/-- `P_{n+1}(x) = ½ p^F (1-p)^(n-F)`. -/
theorem bsmsPmf_eq (p : ℝ) : ∀ {n : ℕ} (x : Word (n + 1)),
    bsmsPmf p (n + 1) x = 1 / 2 * p ^ trans x * (1 - p) ^ (n - trans x)
  | 0, x => by simp [bsmsPmf]
  | n + 1, x => by
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      have ht := trans_lt (Nat.succ_pos n) (Fin.tail x)
      have h01 : (Fin.tail x : Word (n + 1)) 0 = x 1 := rfl
      have h : trans x = (if x 0 = x 1 then 0 else 1) + trans (Fin.tail x) := by
        conv_lhs => rw [hx]
        rw [trans_cons, h01]
      rw [bsmsPmf, bsmsPmf_eq p (Fin.tail x), h]
      split_ifs with hc
      · rw [zero_add, show n + 1 - trans (Fin.tail x) = (n - trans (Fin.tail x)) + 1 by omega,
          pow_succ]
        ring
      · rw [show n + 1 - (1 + trans (Fin.tail x)) = n - trans (Fin.tail x) by omega, pow_add]
        ring

lemma bsmsPmf_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1) {n : ℕ} (x : Word n) :
    0 < bsmsPmf p n x := by
  rcases n with _ | n
  · simp [bsmsPmf]
  · rw [bsmsPmf_eq]
    have : 0 < 1 - p := by linarith
    positivity

/-- Product form over transitions, prepending. -/
lemma bsmsPmf_prod (p : ℝ) : ∀ {n : ℕ} (x : Word (n + 1)),
    bsmsPmf p (n + 1) x =
      1 / 2 * ∏ i : Fin n, (if x i.castSucc = x i.succ then 1 - p else p)
  | 0, x => by simp [bsmsPmf]
  | n + 1, x => by
      rw [bsmsPmf, bsmsPmf_prod p (Fin.tail x), Fin.prod_univ_succ]
      have : ∀ i : Fin n, (if (Fin.tail x : Word (n+1)) i.castSucc = (Fin.tail x : Word (n+1)) i.succ
          then 1 - p else p) = (if x i.succ.castSucc = x i.succ.succ then 1 - p else p) :=
        fun i => rfl
      simp_rw [this]
      rw [mul_assoc, mul_comm (∏ i : Fin n, _)]
      rfl

lemma slope_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < slope p :=
  Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)

/-- `ι(x) = ln 2 - (n-1) ln(1-p) + a F(x)`. -/
theorem info_eq {p : ℝ} (hp0 : 0 < p) (hp : p < 1) {n : ℕ} (hn : 0 < n) (x : Word n) :
    info p n x = Real.log 2 - ((n : ℝ) - 1) * Real.log (1 - p) + slope p * trans x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 0 < 1 - p := by linarith
  have ht : trans x ≤ m := Nat.lt_succ_iff.mp (trans_lt hn x)
  rw [info, bsmsPmf_eq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, slope,
    Real.log_div h1.ne' hp0.ne', Nat.cast_sub ht, one_div, Real.log_inv]
  push_cast
  ring

lemma exp_neg_info {p : ℝ} (hp0 : 0 < p) (hp : p < 1) {n : ℕ} (x : Word n) :
    Real.exp (-info p n x) = bsmsPmf p n x := by
  rw [info, neg_neg, Real.exp_log (bsmsPmf_pos hp0 hp x)]

lemma V_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < V p := by
  have := slope_pos hp0 hp
  have h1 : 0 < 1 - p := by linarith
  unfold V; unfold slope at this; positivity

lemma wt_pos {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (n j : ℕ) : 0 < wt d n j := by
  have : 0 < 1 - d := by linarith
  unfold wt; positivity

/-- The BSC likelihood is `w_d(d_H(x,y))`. -/
lemma prod_bsc (d : ℝ) {n : ℕ} (x y : Word n) :
    ∏ i, (if x i = y i then 1 - d else d) = wt d n (hammingDist x y) := by
  rw [prod_ite, prod_const, prod_const, wt]
  have h1 : (univ.filter fun i => ¬ x i = y i).card = hammingDist x y := rfl
  have h2 : (univ.filter fun i => x i = y i).card = n - hammingDist x y := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = y i)
    simp only [card_univ, Fintype.card_fin] at this
    rw [h1] at this
    omega
  rw [h1, h2]

/-- `ln w_d(j) = (n-j) ln(1-d) + j ln d`. -/
lemma log_wt {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {n j : ℕ} (hj : j ≤ n) :
    Real.log (wt d n j) = ((n : ℝ) - j) * Real.log (1 - d) + j * Real.log d := by
  have : 0 < 1 - d := by linarith
  rw [wt, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub hj]

/-- `ln w_d(j) = -n h(d) - (j - nd) s_d`. -/
lemma log_wt' {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {n j : ℕ} (hj : j ≤ n) :
    Real.log (wt d n j) = -(n * Real.binEntropy d) - (j - n * d) * slope d := by
  have : 0 < 1 - d := by linarith
  rw [log_wt h0 h1 hj, slope, Real.log_div this.ne' h0.ne', Real.binEntropy, Real.log_inv,
    Real.log_inv]
  ring

/-! ### Gray's critical distortion -/

/-- `1 - 2 D_c = √(1-2p)/(1-p)`. -/
theorem one_sub_two_Dc {p : ℝ} (hp : p < 1 / 2) :
    1 - 2 * criticalDistortion p = Real.sqrt (1 - 2 * p) / (1 - p) := by
  have h1 : 0 < 1 - p := by linarith
  unfold criticalDistortion
  have : 1 - (p / (1 - p)) ^ 2 = (1 - 2 * p) / (1 - p) ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h1.le]
  ring

/-- The second closed form, with `r = √(1-2p)`. -/
theorem Dc_eq {p : ℝ} (hp : p < 1 / 2) :
    criticalDistortion p =
      (1 - Real.sqrt (1 - 2 * p)) ^ 2 / (2 * (1 + (1 - 2 * p))) := by
  have h1 : 0 < 1 - p := by linarith
  have h := one_sub_two_Dc hp
  have hs : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have h2 : criticalDistortion p = (1 - Real.sqrt (1 - 2 * p) / (1 - p)) / 2 := by linarith
  have h3 : (2 * (1 + (1 - 2 * p))) ≠ 0 := by linarith
  rw [h2, eq_div_iff h3, sub_sq, hs]
  field_simp
  ring

theorem Dc_lt {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : criticalDistortion p < p := by
  have h1 : 0 < 1 - p := by linarith
  have h := one_sub_two_Dc hp
  have hr : 0 < Real.sqrt (1 - 2 * p) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have hr1 : Real.sqrt (1 - 2 * p) < 1 := by nlinarith
  have : 1 - 2 * p < Real.sqrt (1 - 2 * p) / (1 - p) := by
    rw [lt_div_iff₀ h1]
    nlinarith
  linarith

/-- The value printed in the paper: `0.0285 < D_c(1/4) < 0.0287`. -/
theorem Dc_quarter : (0.02855 : ℝ) < criticalDistortion (1 / 4) ∧
    criticalDistortion (1 / 4) < 0.02865 ∧
    criticalDistortion (1 / 4) = (3 - 2 * Real.sqrt 2) / 6 := by
  have h := one_sub_two_Dc (p := 1 / 4) (by norm_num)
  have h2 : Real.sqrt (1 - 2 * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [show (1 : ℝ) - 2 * (1 / 4) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h2] at h
  have e : criticalDistortion (1 / 4) = (3 - 2 * Real.sqrt 2) / 6 := by
    have h3 : Real.sqrt 2 / 2 / (1 - 1 / 4) = 2 * Real.sqrt 2 / 3 := by ring
    rw [h3] at h
    linarith
  have l : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : Real.sqrt 2 < 1.41425 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by rw [e]; linarith, by rw [e]; linarith, e⟩

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
