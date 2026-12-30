import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SoftRule

/-!
# Upper half of the vanishing-signal expansion (Theorem 6(2))
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α] {ε : ℝ} {Q : DMC (Fin k) α}

lemma GM_diag_mem (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (i : Fin k) :
    0 ≤ GM Q (Real.exp ε - 1) i i ∧ GM Q (Real.exp ε - 1) i i ≤ 1 := by
  refine ⟨?_, (le_abs_self _).trans (GM_abs_le hk hε hQ i i)⟩
  simp only [GM, Matrix.of_apply]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (qu_nonneg Q y) (mul_self_nonneg _)

/-- The vertex-balancing shift. -/
noncomputable def balC (Q : DMC (Fin k) α) (δ : ℝ) (i : Fin k) : ℝ := (GM Q δ).trace / k - GM Q δ i i

lemma balC_sum (hk : 1 ≤ k) (Q : DMC (Fin k) α) (δ : ℝ) : ∑ i, balC Q δ i = 0 := by
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold balC
  rw [Finset.sum_sub_distrib]
  simp [Matrix.trace, mul_div_cancel₀, hkr]

lemma balC_abs (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (i : Fin k) : |balC Q (Real.exp ε - 1) i| ≤ 1 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have h := fun i => GM_diag_mem hk hε hQ i
  have h1 : 0 ≤ (GM Q (Real.exp ε - 1)).trace / k := div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hkr.le
  have h2 : (GM Q (Real.exp ε - 1)).trace / k ≤ 1 := by
    rw [div_le_one hkr]
    calc _ ≤ ∑ _i : Fin k, (1:ℝ) := Finset.sum_le_sum fun i _ => (h i).2
      _ = k := by simp
  unfold balC
  exact abs_le.mpr ⟨by linarith [(h i).2], by linarith [(h i).1]⟩

/-- Moments of the shifted score, first order. -/
lemma W_mean (hk : 1 ≤ k) (hε : 0 < ε) (p : ProbDist (Fin k)) (n : ℕ) (c : ℝ) (i : Fin k) :
    EE (outputMarginal Q p.pmf) n (fun y => scS Q (Real.exp ε - 1) y i + c) =
      n * (Real.exp ε - 1) ^ 2 * Gp Q (Real.exp ε - 1) p.pmf i + c := by
  have h1 : ∑ a, outputMarginal Q p.pmf a = 1 := marg_sum' Q p
  unfold scS
  rw [EE_add, EE_const h1, EE_linear h1 n fun a => (Real.exp ε - 1) * vS Q (Real.exp ε - 1) a i, sc_mean hk hε p i]
  ring

lemma W_sq (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1) (i : Fin k) :
    EE (outputMarginal Q p.pmf) n (fun y => (scS Q (Real.exp ε - 1) y i + n * (Real.exp ε - 1) ^ 2 * c) ^ 2) ≤
      n * (Real.exp ε - 1) ^ 2 * GM Q (Real.exp ε - 1) i i + n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) +
        4 * (n * (Real.exp ε - 1) ^ 2) ^ 2 := by
  have h0 := fun a => marg_nonneg' Q p a
  have h1 : ∑ a, outputMarginal Q p.pmf a = 1 := marg_sum' Q p
  set δ := Real.exp ε - 1 with hδd
  have e : (fun y : Fin n → α => (scS Q δ y i + n * δ ^ 2 * c) ^ 2) = fun y =>
      (∑ r, δ * vS Q δ (y r) i) ^ 2 + ((2 * (n * δ ^ 2 * c)) * (∑ r, δ * vS Q δ (y r) i) + (n * δ ^ 2 * c) ^ 2) := by
    funext y; unfold scS; ring
  have a1 := EE_sq_sum h0 h1 n fun a => δ * vS Q δ a i
  have a2 := sc_mean (Q := Q) hk hε p i
  have a3 := (abs_le.mp (sc_second hk hε hQ p i i)).2
  rw [← hδd] at a2 a3
  rw [a2] at a1
  have a4 : ∑ a, outputMarginal Q p.pmf a * (δ * vS Q δ a i) ^ 2 ≤ δ ^ 2 * GM Q δ i i + δ ^ 3 := by
    simp only [sq (δ * vS Q δ _ i)]; linarith
  have hg := Gp_abs hk hε hQ p i
  rw [← hδd] at hg
  rw [e, EE_add, EE_add, EE_const_mul, EE_const h1, EE_linear h1 n fun a => δ * vS Q δ a i, a2]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have a5 := mul_le_mul_of_nonneg_left a4 hn
  set b := n * δ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have b1 : (n * (δ ^ 2 * Gp Q δ p.pmf i)) ^ 2 ≤ b ^ 2 := by
    rw [← mul_assoc, ← hb, mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hg
  have b2 : 2 * (b * c) * (n * (δ ^ 2 * Gp Q δ p.pmf i)) ≤ 2 * b ^ 2 := by
    have : c * Gp Q δ p.pmf i ≤ 1 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ hc (abs_nonneg _) hg)
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * b ^ 2)
    calc _ = 2 * b ^ 2 * (c * Gp Q δ p.pmf i) := by rw [hb]; ring
      _ ≤ _ := by linarith
  have b3 : (b * c) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow]; refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
  have b4 : n * (δ ^ 2 * GM Q δ i i + δ ^ 3) = b * GM Q δ i i + b * δ := by rw [hb]; ring
  linarith

lemma S_exp (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (n : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (hl1 : l * (Real.exp ε - 1) ≤ 1) (i : Fin k) :
    EE (outputMarginal Q p.pmf) n (fun y => Real.exp (l * |scS Q (Real.exp ε - 1) y i|)) ≤
      2 * Real.exp (n * (Real.exp ε - 1) ^ 2 * (l + l ^ 2)) := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  refine EE_mgf_abs (marg_nonneg' Q p) (marg_sum' Q p) n (x := fun a => (Real.exp ε - 1) * vS Q (Real.exp ε - 1) a i)
    (fun a => abs_x_le hδ0 (vS_abs_le hk hε hQ a i)) ?_ hl hl1
  rw [sc_mean hk hε p i, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Gp_abs hk hε hQ p i)

lemma W_cube (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) {n : ℕ} (hn : 0 < n)
    (hb : n * (Real.exp ε - 1) ^ 2 ≤ 1) {c : ℝ} (hc : |c| ≤ 1) (i : Fin k) :
    EE (outputMarginal Q p.pmf) n (fun y => |scS Q (Real.exp ε - 1) y i + n * (Real.exp ε - 1) ^ 2 * c| ^ 3) ≤
      388 * (n * (Real.exp ε - 1) ^ 2 * Real.sqrt (n * (Real.exp ε - 1) ^ 2)) := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have h0 := fun a => marg_nonneg' Q p a
  have h1 : ∑ a, outputMarginal Q p.pmf a = 1 := marg_sum' Q p
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hS := S_exp hk hε hQ p n (l := (Real.sqrt (n * (Real.exp ε - 1) ^ 2))⁻¹) (by positivity) ?_ i
  swap
  · rw [inv_mul_le_one₀ (Real.sqrt_pos.mpr (by positivity))]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (Real.exp ε - 1)]
  set δ := Real.exp ε - 1
  have hb0 : 0 < n * δ ^ 2 := by positivity
  generalize hbb : (n:ℝ) * δ ^ 2 = b at *
  set t := Real.sqrt b
  have ht : 0 < t := Real.sqrt_pos.mpr hb0
  have ht2 : t * t = b := Real.mul_self_sqrt hb0.le
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hb
  have e1 : b * (t⁻¹ + t⁻¹ ^ 2) = t + 1 := by rw [← ht2]; field_simp
  rw [e1] at hS
  have h8 : Real.exp (t + 1) ≤ 8 := by
    calc _ ≤ Real.exp (1 + 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add _ _
      _ ≤ 2.7182818286 * 2.7182818286 := mul_le_mul Real.exp_one_lt_d9.le Real.exp_one_lt_d9.le (Real.exp_pos _).le (by norm_num)
      _ ≤ 8 := by norm_num
  have pt : ∀ y : Fin n → α, |scS Q δ y i + b * c| ^ 3 ≤ (24 * (b * t)) * Real.exp (t⁻¹ * |scS Q δ y i|) + 4 * b ^ 3 := by
    intro y
    set s := scS Q δ y i
    have h2 : |s + b * c| ≤ |s| + b := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos hb0]; nlinarith)
    have h3 : (|s| + b) ^ 3 ≤ 4 * (|s| ^ 3 + b ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg (abs_nonneg s) hb0.le) (sq_nonneg (|s| - b))]
    have h4 : (t⁻¹ * |s|) ^ 3 / ((3:ℕ).factorial : ℝ) ≤ Real.exp (t⁻¹ * |s|) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 3
    have h5 : |s| ^ 3 = 6 * (b * t) * ((t⁻¹ * |s|) ^ 3 / ((3:ℕ).factorial : ℝ)) := by
      rw [← ht2]; simp only [Nat.factorial]; push_cast; field_simp; try ring
    have h6 : |s| ^ 3 ≤ 6 * (b * t) * Real.exp (t⁻¹ * |s|) := by
      rw [h5]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    calc _ ≤ (|s| + b) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
      _ ≤ _ := by linarith
  refine (EE_mono h0 pt).trans ?_
  rw [EE_add, EE_const_mul, EE_const h1]
  have h9 : b ^ 3 ≤ b * t := by
    have : b ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le ht.le, hb0.le]
    calc b ^ 3 = b * b ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hb0.le
  have h10 := mul_le_mul_of_nonneg_left (hS.trans (by linarith : 2 * Real.exp (t + 1) ≤ 16)) (by positivity : 0 ≤ 24 * (b * t))
  linarith

/-- **Upper half of the vanishing-signal expansion.** -/
theorem vanish_upper (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) {n : ℕ} (hn : 0 < n)
    (hb : n * (Real.exp ε - 1) ^ 2 ≤ 1) :
    minimaxRisk Q n ≤ ENNReal.ofReal (Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * (GM Q (Real.exp ε - 1)).trace +
      400 * k * (n * (Real.exp ε - 1) ^ 2 * (Real.exp ε - 1) +
        n * (Real.exp ε - 1) ^ 2 * Real.sqrt (n * (Real.exp ε - 1) ^ 2))) := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine iInf_le_of_le (fun y => smD hk fun i => scS Q (Real.exp ε - 1) y i +
    n * (Real.exp ε - 1) ^ 2 * balC Q (Real.exp ε - 1) i) (iSup_le fun p => ENNReal.ofReal_le_ofReal ?_)
  have h0 := fun a => marg_nonneg' Q p a
  have h1 : ∑ a, outputMarginal Q p.pmf a = 1 := marg_sum' Q p
  have hc := fun i => balC_abs hk hε hQ i
  have hsq := fun i => W_sq hk hε hQ p n (hc i) i
  have hcu := fun i => W_cube hk hε hQ p hn hb (hc i) i
  have hme := fun i => W_mean (Q := Q) hk hε p n (n * (Real.exp ε - 1) ^ 2 * balC Q (Real.exp ε - 1) i) i
  have hvar := var_le hk hε hQ p
  have hbs := balC_sum hk Q (Real.exp ε - 1)
  have hSs := fun y : Fin n → α => scS_sum hk Q (Real.exp ε - 1) y
  rw [expRisk_eq_EE]
  simp only [klNat_soft hk]
  set δ := Real.exp ε - 1
  have hb0 : 0 < n * δ ^ 2 := by have : (0:ℝ) < n := by exact_mod_cast hn
                                 positivity
  generalize hbb : (n:ℝ) * δ ^ 2 = b at *
  set t := Real.sqrt b
  have ht : 0 < t := Real.sqrt_pos.mpr hb0
  have ht2 : t * t = b := Real.mul_self_sqrt hb0.le
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hb
  set W : (Fin n → α) → Fin k → ℝ := fun y i => scS Q δ y i + b * balC Q δ i with hW
  have hW0 : ∀ y, ∑ i, W y i = 0 := fun y => by
    simp only [hW]; rw [Finset.sum_add_distrib, hSs, ← Finset.mul_sum, hbs, mul_zero, add_zero]
  have pt : ∀ y, -shannonEntropyNat p.pmf + (lse (W y) - ∑ i, p.pmf i * W y i) ≤
      (-shannonEntropyNat p.pmf + Real.log k) + ((2 * (k:ℝ))⁻¹ * ∑ i, W y i ^ 2 + (∑ i, |W y i| ^ 3 +
        ∑ i, (-p.pmf i) * W y i)) := by
    intro y
    have := lse_le hk (hW0 y)
    rw [div_eq_inv_mul] at this
    simp only [neg_mul, Finset.sum_neg_distrib]; linarith
  refine (EE_mono h0 pt).trans ?_
  rw [EE_add, EE_const h1, EE_add, EE_const_mul, EE_add, EE_sum, EE_sum, EE_sum]
  simp only [EE_const_mul]
  have s1 : ∑ i, EE (outputMarginal Q p.pmf) n (fun y => W y i ^ 2) ≤ b * (GM Q δ).trace + k * (b * δ + 4 * b ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => hsq i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Matrix.trace]; ring
  have s2 : ∑ i, EE (outputMarginal Q p.pmf) n (fun y => |W y i| ^ 3) ≤ k * (388 * (b * t)) := by
    refine (Finset.sum_le_sum fun i _ => hcu i).trans (le_of_eq (by simp))
  have s3 : ∑ i, -p.pmf i * EE (outputMarginal Q p.pmf) n (fun y => W y i) =
      b * (∑ i, p.pmf i * GM Q δ i i - ∑ i, p.pmf i * Gp Q δ p.pmf i) - b * (GM Q δ).trace / k := by
    simp only [hW, hme]
    have e : ∀ i, -p.pmf i * (b * Gp Q δ p.pmf i + b * balC Q δ i) =
        b * (p.pmf i * GM Q δ i i) - b * (p.pmf i * Gp Q δ p.pmf i) - b * (GM Q δ).trace / k * p.pmf i := fun i => by
      unfold balC; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; ring
  rw [s3]
  have hl2 : (1:ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have s4 := (mul_le_mul_of_nonneg_left hvar hb0.le).trans (impurity_absorb p (hb.trans hl2))
  have s5 := mul_le_mul_of_nonneg_left s1 (by positivity : (0:ℝ) ≤ (2 * (k:ℝ))⁻¹)
  have e5 : (2 * (k:ℝ))⁻¹ * (b * (GM Q δ).trace + k * (b * δ + 4 * b ^ 2)) =
      b / (2 * k) * (GM Q δ).trace + (b * δ + 4 * b ^ 2) / 2 := by field_simp
  have e6 : b * (GM Q δ).trace / k = 2 * (b / (2 * k) * (GM Q δ).trace) := by field_simp
  rw [e5] at s5
  rw [e6]
  have h7 : b ^ 2 ≤ b * t := by rw [sq]; exact mul_le_mul_of_nonneg_left (by nlinarith) hb0.le
  have h8 : 0 ≤ b * δ := by positivity
  have h9 : 0 ≤ b * t := by positivity
  have h10 : b * δ ≤ k * (b * δ) := le_mul_of_one_le_left h8 hk1
  have h11 : b * t ≤ k * (b * t) := le_mul_of_one_le_left h9 hk1
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
