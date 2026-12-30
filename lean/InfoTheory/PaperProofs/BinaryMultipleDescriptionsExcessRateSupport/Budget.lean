import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Code

/-!
# Lemma 2 (joint budget) and the error bound of Lemma 3

`budget`: for a length-`n` code with `d̄₀ ≤ d' ∈ (0, 1/2]`, in bits,
`ω, z ≥ 0`, `z ≤ h(d')` and `ω + z ≤ ρ₁ + ρ₂ - 1 + h(d')` with `ρ_j = log₂ K_j / n`.

`err_sq_le`: `‖e‖² = (1/n) Σ_i E[e_i(M)²] ≤ 2 ln 2 · z`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real InfoTheory InfoTheory.Bridge

section Entropy

variable {S : Type} [Fintype S]

/-- Divergence from a constant reference. -/
lemma klN_const (P : S → ℝ) (hP : IsLaw P) (u : ℝ) (hu : 0 < u) :
    klN P (fun _ => u) = -Hn P - Real.log u := by
  unfold klN Hn
  have : Real.log u = ∑ s, P s * Real.log u := by rw [← Finset.sum_mul, hP.2, one_mul]
  rw [this, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases eq_or_lt_of_le (hP.1 s) with h | h
  · rw [← h]; simp
  · rw [Real.log_div h.ne' hu.ne']; unfold Real.negMulLog; ring

lemma Hn_le_log_card [Nonempty S] (P : S → ℝ) (hP : IsLaw P) :
    Hn P ≤ Real.log (Fintype.card S) := by
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h := klN_nonneg P (fun _ => 1 / (Fintype.card S : ℝ)) hP (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; exact le_rfl)
    (fun s h => absurd h (by positivity))
  rw [klN_const P hP _ (by positivity), one_div, Real.log_inv] at h
  linarith

lemma Hn_nonneg (P : S → ℝ) (hP : IsLaw P) : 0 ≤ Hn P :=
  Finset.sum_nonneg fun s _ => Real.negMulLog_nonneg (hP.1 s)
    (by rw [← hP.2]; exact Finset.single_le_sum (fun t _ => hP.1 t) (Finset.mem_univ s))

/-- `H(P) = -Σ P log β - D(P‖β)` for a reference law `β > 0`. -/
lemma Hn_eq_cross (P β : S → ℝ) (hP : IsLaw P) (hβ : ∀ s, 0 < β s) :
    Hn P = -(∑ s, P s * Real.log (β s)) - klN P β := by
  unfold Hn klN
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases eq_or_lt_of_le (hP.1 s) with h | h
  · rw [← h]; simp
  · rw [Real.log_div h.ne' (hβ s).ne']; unfold Real.negMulLog; ring

end Entropy

lemma Hn_subadd {n : ℕ} (μ : (Fin n → Bool) → ℝ) (hμ : IsLaw μ) :
    Hn μ ≤ ∑ i, Hn (coordLaw μ i) := by
  have h := sum_coord_klN_le μ hμ
  have e1 : klN μ (unifN n) = -Hn μ - n * Real.log (1 / 2) := by
    have := klN_const μ hμ ((1 / 2 : ℝ) ^ n) (by positivity)
    rw [Real.log_pow] at this; exact this
  have e2 : ∀ i, klN (coordLaw μ i) (fun _ => 1 / 2) = -Hn (coordLaw μ i) - Real.log (1 / 2) :=
    fun i => klN_const _ (push_isLaw _ μ hμ) _ (by norm_num)
  rw [e1] at h; simp_rw [e2] at h
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- **Binary Pinsker** for an arbitrary positive reference law on `Bool`. -/
lemma binary_pinsker_gen (p q : Bool → ℝ) (hp : IsLaw p) (hq : IsLaw q) (hq0 : ∀ b, 0 < q b) :
    ((p false - p true) - (q false - q true)) ^ 2 ≤ 2 * klN p q := by
  have hpi := pinsker_inequality (toPD p hp) (toPD q hq) (fun a h => absurd h (hq0 a).ne')
  have e := klN_eq_klDivergence (toPD p hp) (toPD q hq)
  simp only [toPD] at e hpi
  rw [e]
  unfold tvDistance at hpi
  simp only [Fintype.sum_bool] at hpi
  have hs := hp.2; have hs' := hq.2
  simp only [Fintype.sum_bool] at hs hs'
  have h1 : p true - q true = -(p false - q false) := by linarith
  rw [h1, abs_neg] at hpi
  have hsq := sq_abs (p false - q false)
  have : ((p false - p true) - (q false - q true)) ^ 2 = 4 * (p false - q false) ^ 2 := by
    have : (p false - p true) - (q false - q true) = 2 * (p false - q false) := by linarith
    rw [this]; ring
  rw [this]
  have : 2 * (1 / 2 * (|p false - q false| + |p false - q false|)) ^ 2
      = 2 * (p false - q false) ^ 2 := by rw [← hsq]; ring
  linarith

namespace MDCode

variable {n K1 K2 : ℕ} (C : MDCode n K1 K2)

lemma beta_isLaw (d' : ℝ) (h0 : 0 ≤ d') (h1 : d' ≤ 1) (y : Bool) : IsLaw (beta d' y) :=
  ⟨fun b => by unfold beta; split_ifs <;> linarith, by
    cases y <;> simp [beta, Fintype.sum_bool]⟩

lemma beta_pos (d' : ℝ) (h0 : 0 < d') (h1 : d' < 1) (y b : Bool) : 0 < beta d' y b := by
  unfold beta; split_ifs <;> linarith

lemma coord_mean (m) (i : Fin n) :
    coordLaw (C.Tk m) i false - coordLaw (C.Tk m) i true = C.xi i m := by
  unfold xi coordLaw
  rw [sum_mul_comp (fun x : Fin n → Bool => x i) (C.Tk m) sg]
  simp [sg]; ring

lemma Hn_Tk (m) (hc : C.cnt m ≠ 0) : Hn (C.Tk m) = Real.log (C.cnt m) := by
  unfold Hn Tk; simp only [hc, if_false]
  have : ∀ x, Real.negMulLog (if C.enc x = m then 1 / C.cnt m else 0)
      = (if C.enc x = m then (1 : ℝ) else 0) * Real.negMulLog (1 / C.cnt m) := by
    intro x; split_ifs <;> simp
  simp_rw [this]; rw [← Finset.sum_mul]
  change C.cnt m * _ = _
  unfold Real.negMulLog; rw [one_div, Real.log_inv]; field_simp

/-- Entropy chain rule for a deterministic encoder: `H(M) + H(Xⁿ|M) = n ln 2`. -/
lemma Hn_PM_add : Hn C.PM + ∑ m, C.PM m * Hn (C.Tk m) = n * Real.log 2 := by
  have hterm : ∀ m, Real.negMulLog (C.PM m) + C.PM m * Hn (C.Tk m) = C.PM m * (n * Real.log 2) := by
    intro m
    by_cases h0 : C.cnt m = 0
    · rw [C.PM_eq, h0]; simp
    · have hc : 0 < C.cnt m := lt_of_le_of_ne (C.cnt_nonneg m) (Ne.symm h0)
      rw [C.Hn_Tk m h0, C.PM_eq]
      unfold Real.negMulLog
      rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
  have e : Hn C.PM + ∑ m, C.PM m * Hn (C.Tk m)
      = ∑ m, (Real.negMulLog (C.PM m) + C.PM m * Hn (C.Tk m)) := by
    unfold Hn; rw [← Finset.sum_add_distrib]
  rw [e, Finset.sum_congr rfl fun m _ => hterm m, ← Finset.sum_mul, C.PM_isLaw.2, one_mul]

lemma cross_eval (d' : ℝ) (y : Bool) (p : Bool → ℝ) (hp : IsLaw p) :
    -(∑ b, p b * Real.log (beta d' y b))
      = -Real.log (1 - d') + p (!y) * (Real.log (1 - d') - Real.log d') := by
  have hs := hp.2; simp only [Fintype.sum_bool] at hs
  have ht : p true = 1 - p false := by linarith
  cases y <;> simp [beta, Fintype.sum_bool] <;> rw [ht] <;> ring

lemma coord_not (μ : (Fin n → Bool) → ℝ) (i : Fin n) (y : Bool) :
    coordLaw μ i (!y) = ∑ x, μ x * ind (x i) y := by
  unfold coordLaw push
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : x i <;> cases y <;> simp [ind, h]

lemma dist0_eq (hn : 0 < n) :
    ∑ i, ∑ m, C.PM m * coordLaw (C.Tk m) i (!(C.g0 m.1 m.2 i)) = n * C.dist0 := by
  unfold dist0
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hn']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g0 (C.f1 x) (C.f2 x) i)) = _
      from C.disint (fun x (m : Fin K1 × Fin K2) => ind (x i) (C.g0 m.1 m.2 i))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coord_not]

lemma binaryEntropy_mul_log (d : ℝ) (h0 : 0 < d) (h1 : d < 1) :
    binaryEntropy d * Real.log 2 = -(d * Real.log d) - (1 - d) * Real.log (1 - d) := by
  unfold binaryEntropy negPLogP log2
  rw [if_neg (by linarith), if_neg (by linarith)]
  have : Real.log 2 ≠ 0 := by positivity
  field_simp; ring

/-- **Lemma 2 (joint budget)**, in bits. -/
theorem budget (hn : 0 < n) (d' : ℝ) (hd0 : 0 < d') (hd1 : d' ≤ 1 / 2) (hdist : C.dist0 ≤ d') :
    0 ≤ C.ωN / Real.log 2 ∧ 0 ≤ C.zN d' / Real.log 2 ∧ C.zN d' / Real.log 2 ≤ binaryEntropy d' ∧
    C.ωN / Real.log 2 + C.zN d' / Real.log 2
      ≤ Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1 + binaryEntropy d' := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  haveI : Nonempty (Fin K1) := ⟨C.f1 fun _ => false⟩
  haveI : Nonempty (Fin K2) := ⟨C.f2 fun _ => false⟩
  have hβ := fun y => beta_isLaw d' hd0.le (by linarith) y
  have hβp := fun y b => beta_pos d' hd0 (by linarith) y b
  set Λ := Real.log (1 - d') - Real.log d' with hΛ
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ, sub_nonneg]; exact Real.log_le_log hd0 (by linarith)
  set hN := -(d' * Real.log d') - (1 - d') * Real.log (1 - d') with hhN
  have hhN' : hN = -Real.log (1 - d') + d' * Λ := by rw [hhN, hΛ]; ring
  have hbin := binaryEntropy_mul_log d' hd0 (by linarith)
  -- the coordinate laws
  have hcl : ∀ m i, IsLaw (coordLaw (C.Tk m) i) := fun m i => push_isLaw _ _ (C.Tk_isLaw m)
  have hHc : ∀ m i, Hn (coordLaw (C.Tk m) i)
      = (-Real.log (1 - d') + coordLaw (C.Tk m) i (!(C.g0 m.1 m.2 i)) * Λ)
        - klN (coordLaw (C.Tk m) i) (beta d' (C.g0 m.1 m.2 i)) := by
    intro m i
    rw [Hn_eq_cross _ _ (hcl m i) (hβp _), cross_eval d' _ _ (hcl m i)]
  have hkl0 : ∀ m i, 0 ≤ klN (coordLaw (C.Tk m) i) (beta d' (C.g0 m.1 m.2 i)) := fun m i =>
    klN_nonneg _ _ (hcl m i) (hβ _).1 (hβ _).2.le (fun b h => absurd h (hβp _ b).ne')
  have hPM := C.PM_isLaw
  -- Σ_m PM Σ_i (cross) and Σ_m PM Σ_i klN
  have hcross : ∑ m, C.PM m * ∑ i, (-Real.log (1 - d')
      + coordLaw (C.Tk m) i (!(C.g0 m.1 m.2 i)) * Λ) = -(n * Real.log (1 - d')) + n * C.dist0 * Λ := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hPM.2, one_mul]
    have : ∑ m, C.PM m * ∑ i, coordLaw (C.Tk m) i (!(C.g0 m.1 m.2 i)) * Λ
        = (∑ i, ∑ m, C.PM m * coordLaw (C.Tk m) i (!(C.g0 m.1 m.2 i))) * Λ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    rw [this, C.dist0_eq hn]; ring
  have hkl : ∑ m, C.PM m * ∑ i, klN (coordLaw (C.Tk m) i) (beta d' (C.g0 m.1 m.2 i))
      = n * C.zN d' := by
    unfold zN; rw [mul_div_cancel₀ _ hnR.ne', Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  -- H(Xⁿ|M) ≤ Σ_i H(X_i|M)
  have hsub : ∑ m, C.PM m * Hn (C.Tk m)
      ≤ -(n * Real.log (1 - d')) + n * C.dist0 * Λ - n * C.zN d' := by
    rw [← hcross, ← hkl, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (hPM.1 m)
    calc Hn (C.Tk m) ≤ ∑ i, Hn (coordLaw (C.Tk m) i) := Hn_subadd _ (C.Tk_isLaw m)
      _ = _ := Finset.sum_congr rfl fun i _ => hHc m i
  have hchain := C.Hn_PM_add
  have hA := Hn_le_log_card (mA C.PM) (mA_isLaw _ hPM)
  have hB := Hn_le_log_card (mB C.PM) (mB_isLaw _ hPM)
  simp only [Fintype.card_fin] at hA hB
  have hMI0 := MI_nonneg C.PM hPM
  have hz0 : 0 ≤ C.zN d' := by
    unfold zN
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (hPM.1 m) (hkl0 m i)) hnR.le
  have hdΛ : C.dist0 * Λ ≤ d' * Λ := mul_le_mul_of_nonneg_right hdist hΛ0
  -- z ≤ h(d')
  have hzh : n * C.zN d' ≤ n * hN := by
    have hH0 : 0 ≤ ∑ m, C.PM m * Hn (C.Tk m) :=
      Finset.sum_nonneg fun m _ => mul_nonneg (hPM.1 m) (Hn_nonneg _ (C.Tk_isLaw m))
    rw [hhN']; nlinarith
  have hzh' : C.zN d' ≤ hN := le_of_mul_le_mul_left hzh hnR
  -- ω + z
  have hmain : n * C.ωN + n * C.zN d'
      ≤ Real.log K1 + Real.log K2 - n * Real.log 2 + n * hN := by
    unfold ωN MI; rw [mul_div_cancel₀ _ hnR.ne', hhN']; nlinarith
  refine ⟨div_nonneg (div_nonneg hMI0 hnR.le) hl2.le, div_nonneg hz0 hl2.le, ?_, ?_⟩
  · rw [div_le_iff₀ hl2, hbin]; exact hzh'
  · unfold Real.logb
    rw [← add_div, div_le_iff₀ hl2]
    have e : (Real.log K1 / Real.log 2 / n + Real.log K2 / Real.log 2 / n - 1 + binaryEntropy d')
        * Real.log 2 = (Real.log K1 + Real.log K2 - n * Real.log 2) / n + hN := by
      rw [hhN, ← hbin]; field_simp
    rw [e, div_add' _ _ _ hnR.ne', le_div_iff₀ hnR]
    linarith

/-- **Lemma 3, error bound**: `‖e‖² ≤ 2 ln 2 · z` (nats: `≤ 2 zN`). -/
theorem err_sq_le (d' : ℝ) (hd0 : 0 < d') (hd1 : d' < 1) :
    (∑ i, ∑ m, C.PM m * C.err d' i m ^ 2) / n ≤ 2 * C.zN d' := by
  have key : ∀ i m, C.err d' i m ^ 2
      ≤ 2 * klN (coordLaw (C.Tk m) i) (beta d' (C.g0 m.1 m.2 i)) := by
    intro i m
    have h := binary_pinsker_gen (coordLaw (C.Tk m) i) (beta d' (C.g0 m.1 m.2 i))
      (push_isLaw _ _ (C.Tk_isLaw m)) (beta_isLaw d' hd0.le hd1.le _) (beta_pos d' hd0 hd1 _)
    rw [C.coord_mean] at h
    have hb : beta d' (C.g0 m.1 m.2 i) false - beta d' (C.g0 m.1 m.2 i) true
        = (1 - 2 * d') * C.Ysg i m := by
      unfold beta Ysg; cases C.g0 m.1 m.2 i <;> simp [sg] <;> ring
    rw [hb] at h; unfold err; exact h
  unfold zN
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have := mul_le_mul_of_nonneg_left (key i m) (C.PM_isLaw.1 m)
  linarith

end MDCode

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
