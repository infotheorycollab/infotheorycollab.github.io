import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Defs

/-! # Elementary facts about binomial probabilities, `H(a,b)` and the harmonic weights -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

lemma binW_nonneg {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℕ) : 0 ≤ binW n p s := by
  have : 0 ≤ 1 - p := by linarith
  unfold binW; positivity

lemma binW_pos {n : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {s : ℕ} (hs : s ≤ n) :
    0 < binW n p s := by
  have : 0 < 1 - p := by linarith
  have : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs
  unfold binW; positivity

lemma binW_sum (n : ℕ) (p : ℝ) : ∑ s ∈ Finset.range (n + 1), binW n p s = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun s _ => by unfold binW; ring

lemma binW_le_one {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℕ) : binW n p s ≤ 1 := by
  by_cases hs : s ∈ Finset.range (n + 1)
  · rw [← binW_sum n p]
    exact Finset.single_le_sum (f := fun s => binW n p s) (fun i _ => binW_nonneg h0 h1 i) hs
  · have : n < s := by simpa using hs
    simp [binW, Nat.choose_eq_zero_of_lt this]

lemma binW_symm {n s : ℕ} (hs : s ≤ n) (p : ℝ) : binW n (1 - p) (n - s) = binW n p s := by
  unfold binW
  rw [Nat.choose_symm hs, Nat.sub_sub_self hs]; ring

lemma continuous_binW (n s : ℕ) : Continuous fun p => binW n p s := by unfold binW; fun_prop

lemma binW_zero_zero (n : ℕ) : binW n 0 0 = 1 := by simp [binW]

lemma binW_one_self (n : ℕ) : binW n 1 n = 1 := by simp [binW]

lemma Hn_zero : Hn 0 = 0 := by simp [Hn]
lemma Hn_succ (j : ℕ) : Hn (j + 1) = Hn j + 1 / ((j : ℝ) + 1) := by simp [Hn, Finset.sum_range_succ]
lemma Hn_nonneg (j : ℕ) : 0 ≤ Hn j := Finset.sum_nonneg fun i _ => by positivity

lemma Hn_eq_harmonic (j : ℕ) : Hn j = (harmonic j : ℝ) := by
  simp [Hn, harmonic]

lemma hh_zero : hh 0 = 0 := by simp [hh]
lemma hh_succ (s : ℕ) : hh (s + 1) = ((s : ℝ) + 1) * Hn s := by simp [hh]
lemma hh_one : hh 1 = 0 := by simp [hh, Hn]
lemma hh_nonneg (s : ℕ) : 0 ≤ hh s := by unfold hh; have := Hn_nonneg (s - 1); positivity

lemma hh_eq (s : ℕ) (hs : 1 ≤ s) : hh s = s * Hn s - 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [hh_succ, Hn_succ]; push_cast; field_simp; ring

lemma vv_pos {n s : ℕ} (hs : s ≤ n) : 0 < vv n s := by
  have : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs
  unfold vv; positivity

lemma vv_symm {n s : ℕ} (hs : s ≤ n) : vv n (n - s) = vv n s := by
  unfold vv; rw [Nat.choose_symm hs, Nat.sub_sub_self hs, add_comm (hh (n - s))]

lemma vv_zero (n : ℕ) : vv n 0 = 1 := by simp [vv, hh_zero]
lemma vv_self (n : ℕ) : vv n n = 1 := by simp [vv, hh_zero]

lemma ZZ_pos (n : ℕ) : 0 < ZZ n :=
  Finset.sum_pos (fun s hs => vv_pos (by simpa [Nat.lt_succ_iff] using hs)) ⟨0, by simp⟩

lemma dd_pos (s : ℕ) : 0 < dd s := by unfold dd; positivity
lemma dd_zero : dd 0 = 1 := by simp [dd, hh_zero]
lemma qq_pos (s : ℕ) : 0 < qq s := by
  have : (0 : ℝ) < (2 * s).choose s := by exact_mod_cast Nat.choose_pos (by omega)
  unfold qq; positivity

/-! ### The integrand `H(a,b)` -/

lemma Hent_zero (b : ℝ) : Hent 0 b = b := by simp [Hent]

lemma Hent_self {b : ℝ} (hb : 0 < b) : Hent b b = 0 := by simp [Hent, hb.ne']

/-- Tangent-line (Fenchel) inequality: `a z ≤ H(a,b) + b (e^z - 1)`. -/
lemma Hent_fenchel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℝ) :
    a * z ≤ Hent a b + b * (Real.exp z - 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Hent_zero]; have := Real.exp_pos z; nlinarith
  · have h := Real.add_one_le_exp (z - Real.log (a / b))
    rw [Real.exp_sub, Real.exp_log (by positivity)] at h
    have h2 : a * (z - Real.log (a / b) + 1) ≤ a * (Real.exp z / (a / b)) :=
      mul_le_mul_of_nonneg_left h ha.le
    have h3 : a * (Real.exp z / (a / b)) = b * Real.exp z := by field_simp
    unfold Hent; linarith [h2.trans_eq h3]

lemma Hent_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ Hent a b := by
  simpa using Hent_fenchel ha hb 0

/-- First bound of (8): `H(a,b) ≤ (a-b)²/b`. -/
lemma Hent_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : Hent a b ≤ (a - b) ^ 2 / b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Hent_zero]; field_simp; simp
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : a * Real.log (a / b) ≤ a * (a / b - 1) := mul_le_mul_of_nonneg_left h ha.le
    have h3 : a * (a / b - 1) - a + b = (a - b) ^ 2 / b := by field_simp; ring
    unfold Hent; linarith

/-- Second bound of (8): `a ≤ H(a,b) + (e-1) b`. -/
lemma le_Hent_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a ≤ Hent a b + (Real.exp 1 - 1) * b := by
  have := Hent_fenchel ha hb 1; linarith

/-- Hellinger-type lower bound `(√a - √b)² ≤ H(a,b)`. -/
lemma sqrt_sub_sq_le_Hent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (√a - √b) ^ 2 ≤ Hent a b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Hent_zero]; simp [Real.sq_sqrt hb.le]
  · have hsa : 0 < √a := Real.sqrt_pos.2 ha
    have hsb : 0 < √b := Real.sqrt_pos.2 hb
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hsa hsb)
    have hl : Real.log (a / b) = 2 * Real.log (√a / √b) := by
      rw [← Real.sqrt_div ha.le, Real.log_sqrt (by positivity)]; ring
    have h2 : √a * √a = a := Real.mul_self_sqrt ha.le
    have h3 : √b * √b = b := Real.mul_self_sqrt hb.le
    have h4 : a * (2 * (1 - (√a / √b)⁻¹)) ≤ a * (2 * Real.log (√a / √b)) := by gcongr
    have h5 : a * (2 * (1 - (√a / √b)⁻¹)) = 2 * a - 2 * √a * √b := by
      have h6 : a * (√b / √a) = √a * √b := by
        rw [mul_div_assoc', div_eq_iff hsa.ne']; linear_combination (-√b) * h2
      rw [inv_div]; linear_combination (-2) * h6
    unfold Hent; rw [hl]; nlinarith

lemma Hent_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : Hent a b = 0 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact Hent_self hb⟩
  have h1 := sqrt_sub_sq_le_Hent ha hb
  rw [h] at h1
  have h2 : √a - √b = 0 := by nlinarith [sq_nonneg (√a - √b)]
  exact (Real.sqrt_inj ha hb.le).1 (by linarith)

/-- Upper tangent bound: `H(a+w,b) - H(a,b) ≤ w ln((a+w)/b)`. -/
lemma Hent_add_sub_le {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hw : 0 < w) :
    Hent (a + w) b - Hent a b ≤ w * Real.log ((a + w) / b) := by
  have haw : 0 < a + w := by linarith
  have h := Hent_fenchel ha hb (Real.log ((a + w) / b))
  rw [Real.exp_log (by positivity)] at h
  have h3 : b * ((a + w) / b - 1) = a + w - b := by field_simp
  rw [h3] at h
  have : Hent (a + w) b = (a + w) * Real.log ((a + w) / b) - (a + w) + b := rfl
  rw [this]; linarith

lemma continuous_Hent {b : ℝ} (hb : 0 < b) : Continuous fun a => Hent a b := by
  have : (fun a => Hent a b) = fun a => a * Real.log a - a * Real.log b - a + b := by
    ext a; unfold Hent
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.log_div ha hb.ne']; ring
  rw [this]
  have := Real.continuous_mul_log
  fun_prop

/-- Strict midpoint convexity of `H(·,b)`. -/
lemma Hent_midpoint_lt {a a' b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 < b) (hne : a ≠ a') :
    Hent ((a + a') / 2) b < (Hent a b + Hent a' b) / 2 := by
  have h := Real.strictConvexOn_mul_log.2 (mem_Ici.2 ha) (mem_Ici.2 ha') hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have e : ∀ x : ℝ, 0 ≤ x → Hent x b = x * Real.log x - x * Real.log b - x + b := by
    intro x _; unfold Hent
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.log_div hx hb.ne']; ring
  rw [e _ ha, e _ ha', e _ (by linarith)]
  simp only [smul_eq_mul] at h
  have e2 : (a + a') / 2 = 1 / 2 * a + 1 / 2 * a' := by ring
  rw [e2]; linarith

lemma Hent_midpoint_le {a a' b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 < b) :
    Hent ((a + a') / 2) b ≤ (Hent a b + Hent a' b) / 2 := by
  rcases eq_or_ne a a' with rfl | h
  · rw [add_self_div_two, add_self_div_two]
  · exact (Hent_midpoint_lt ha ha' hb h).le

/-- Second-order lower bound for ratios at most `M`: `(a-b)² ≤ (1+√M)² b H(a,b)`. -/
lemma sq_le_Hent {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hM : 0 ≤ M) (h : a ≤ M * b) :
    (a - b) ^ 2 / b ≤ (1 + √M) ^ 2 * Hent a b := by
  have h1 := sqrt_sub_sq_le_Hent ha hb
  have h2 : √a ≤ √M * √b := by rw [← Real.sqrt_mul hM]; exact Real.sqrt_le_sqrt h
  have h3 : a - b = (√a - √b) * (√a + √b) := by
    have := Real.mul_self_sqrt ha; have := Real.mul_self_sqrt hb.le; nlinarith
  have h4 : (√a + √b) ^ 2 ≤ (1 + √M) ^ 2 * b := by
    have : √a + √b ≤ (1 + √M) * √b := by linarith
    calc (√a + √b) ^ 2 ≤ ((1 + √M) * √b) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hb.le]
  rw [div_le_iff₀ hb, h3, mul_pow]
  calc (√a - √b) ^ 2 * (√a + √b) ^ 2 ≤ Hent a b * ((1 + √M) ^ 2 * b) := by
        gcongr; exact Hent_nonneg ha hb
    _ = _ := by ring

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
