import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CritScore

/-!
# Softmax rules, the uniform vertex prior and the vanishing-signal expansion (Theorem 6(2))
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-! ### Softmax -/

section Soft
variable {k : ℕ}

noncomputable def Zs (z : Fin k → ℝ) : ℝ := ∑ i, Real.exp (z i)
noncomputable def sm (z : Fin k → ℝ) (i : Fin k) : ℝ := Real.exp (z i) / Zs z
noncomputable def lse (z : Fin k → ℝ) : ℝ := Real.log (Zs z)
/-- Entropy of the softmax of a log-likelihood vector. -/
noncomputable def Hs (z : Fin k → ℝ) : ℝ := shannonEntropyNat (sm z)

lemma Zs_pos (hk : 1 ≤ k) (z : Fin k → ℝ) : 0 < Zs z :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

lemma sm_pos (hk : 1 ≤ k) (z : Fin k → ℝ) (i : Fin k) : 0 < sm z i := div_pos (Real.exp_pos _) (Zs_pos hk z)

lemma sm_sum (hk : 1 ≤ k) (z : Fin k → ℝ) : ∑ i, sm z i = 1 := by
  unfold sm; rw [← Finset.sum_div]; exact div_self (Zs_pos hk z).ne'

lemma log_sm (hk : 1 ≤ k) (z : Fin k → ℝ) (i : Fin k) : Real.log (sm z i) = z i - lse z := by
  unfold sm lse; rw [Real.log_div (Real.exp_pos _).ne' (Zs_pos hk z).ne', Real.log_exp]

lemma Hs_eq (hk : 1 ≤ k) (z : Fin k → ℝ) : Hs z = lse z - ∑ i, sm z i * z i := by
  unfold Hs shannonEntropyNat Real.negMulLog
  simp only [log_sm hk]
  have : ∀ i, -sm z i * (z i - lse z) = lse z * sm z i - sm z i * z i := fun i => by ring
  simp only [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sm_sum hk, mul_one]

lemma continuous_Zs : Continuous (Zs (k := k)) :=
  continuous_finsetSum _ fun i _ => Real.continuous_exp.comp (continuous_apply i)

lemma continuous_sm (hk : 1 ≤ k) (i : Fin k) : Continuous fun z : Fin k → ℝ => sm z i :=
  (Real.continuous_exp.comp (continuous_apply i)).div continuous_Zs fun z => (Zs_pos hk z).ne'

lemma continuous_lse (hk : 1 ≤ k) : Continuous (lse (k := k)) :=
  continuous_Zs.log fun z => (Zs_pos hk z).ne'

lemma continuous_Hs (hk : 1 ≤ k) : Continuous (Hs (k := k)) := by
  unfold Hs shannonEntropyNat
  exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_sm hk i)

lemma sm_le_one (hk : 1 ≤ k) (z : Fin k → ℝ) (i : Fin k) : sm z i ≤ 1 := by
  rw [← sm_sum hk z]
  exact Finset.single_le_sum (fun j _ => (sm_pos hk z j).le) (Finset.mem_univ i)

lemma Hs_nonneg (hk : 1 ≤ k) (z : Fin k → ℝ) : 0 ≤ Hs z := by
  unfold Hs shannonEntropyNat
  exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (sm_pos hk z i).le (sm_le_one hk z i)

lemma sm_add_const (z : Fin k → ℝ) (c : ℝ) (i : Fin k) : sm (fun i => z i + c) i = sm z i := by
  unfold sm Zs
  simp only [Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos c).ne']

lemma Hs_add_const (z : Fin k → ℝ) (c : ℝ) : Hs (fun i => z i + c) = Hs z := by
  unfold Hs; congr 1; funext i; exact sm_add_const z c i

/-- Softmax as a full-support probability vector. -/
noncomputable def smD (hk : 1 ≤ k) (z : Fin k → ℝ) : FullDist k :=
  ⟨⟨sm z, fun i => (sm_pos hk z i).le, sm_sum hk z⟩, sm_pos hk z⟩

lemma klNat_nonneg' (p : ProbDist (Fin k)) (q : FullDist k) : 0 ≤ klNat p.pmf q.1.pmf := by
  rw [klNat_eq_sum_phi p.nonneg p.sum_one q.2 q.1.sum_one]
  exact Finset.sum_nonneg fun i _ => phi_nonneg (p.nonneg i) (q.2 i)

lemma klNat_split {p q : Fin k → ℝ} (hq : ∀ i, 0 < q i) :
    klNat p q = -shannonEntropyNat p - ∑ i, p i * Real.log (q i) := by
  unfold klNat shannonEntropyNat Real.negMulLog
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h]; ring
  · rw [Real.log_div h (hq i).ne']; ring

lemma gibbs (p : ProbDist (Fin k)) (q : FullDist k) :
    shannonEntropyNat p.pmf ≤ ∑ i, p.pmf i * -Real.log (q.1.pmf i) := by
  have := klNat_nonneg' p q
  rw [klNat_split q.2] at this
  simp only [mul_neg, Finset.sum_neg_distrib]; linarith

lemma klNat_soft (hk : 1 ≤ k) (p : ProbDist (Fin k)) (z : Fin k → ℝ) :
    klNat p.pmf (smD hk z).1.pmf = -shannonEntropyNat p.pmf + (lse z - ∑ i, p.pmf i * z i) := by
  rw [klNat_split (smD hk z).2]
  simp only [smD, log_sm hk, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one]
  ring

lemma klNat_vertex (j : Fin k) (q : FullDist k) : klNat (vertex j).pmf q.1.pmf = -Real.log (q.1.pmf j) := by
  unfold klNat vertex
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

lemma Hs_le_log (hk : 1 ≤ k) (z : Fin k → ℝ) : Hs z ≤ Real.log k := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  let u : FullDist k := ⟨⟨fun _ => 1 / k, fun _ => by positivity, by simp [hkr.ne']⟩, fun _ => by positivity⟩
  have := gibbs (smD hk z).1 u
  refine this.trans (le_of_eq ?_)
  simp only [u, one_div, Real.log_inv, neg_neg]
  rw [← Finset.sum_mul, (smD hk z).1.sum_one, one_mul]

lemma vertex_dot (j : Fin k) (f : Fin k → ℝ) : ∑ i, (vertex j).pmf i * f i = f j := by simp [vertex]

end Soft

/-! ### Uniform vertex prior -/

section Prior
variable {k : ℕ} {α : Type*} [Fintype α] {ε : ℝ} {Q : DMC (Fin k) α}

/-- Log-likelihood vector of a sample. -/
noncomputable def llv (Q : DMC (Fin k) α) (δ : ℝ) {n : ℕ} (y : Fin n → α) : Fin k → ℝ :=
  fun i => ∑ r, (cS Q δ (y r)).ofLp i

lemma one_add_pos (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (y : α) (i : Fin k) :
    0 < 1 + (Real.exp ε - 1) * vS Q (Real.exp ε - 1) y i := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have := (abs_le.mp ((abs_x_le hδ0 (vS_abs_le hk hε hQ y i)).trans hδ)).1
  linarith

lemma prod_vertex (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) {n : ℕ} (y : Fin n → α)
    (j : Fin k) : ∏ r, outputMarginal Q (vertex j).pmf (y r) =
      (∏ r, qu Q (y r)) * Real.exp (llv Q (Real.exp ε - 1) y j) := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  unfold llv
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [marg_eq hk Q hδ0, vertex_dot]
  simp only [cS]
  rw [Real.exp_log (one_add_pos hk hε hδ hQ _ _)]

/-- Average Bayes risk of the uniform vertex prior, `H(J | Yⁿ)`. -/
noncomputable def vBayes (Q : DMC (Fin k) α) (δ : ℝ) (n : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j, EE (outputMarginal Q (vertex j).pmf) n fun y => Hs (llv Q δ y)

lemma avg_EE (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (n : ℕ)
    (F : Fin k → (Fin n → α) → ℝ) :
    ∑ j, EE (outputMarginal Q (vertex j).pmf) n (F j) =
      ∑ y : Fin n → α, (∏ r, qu Q (y r)) * ∑ j, Real.exp (llv Q (Real.exp ε - 1) y j) * F j y := by
  unfold EE
  simp only [prod_vertex hk hε hδ hQ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma sum_exp_mul (hk : 1 ≤ k) (z f : Fin k → ℝ) : ∑ j, Real.exp (z j) * f j = Zs z * ∑ j, sm z j * f j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold sm; field_simp [(Zs_pos hk z).ne']

/-- **Lower bound by the uniform vertex prior.** -/
theorem vBayes_le (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (n : ℕ) :
    ENNReal.ofReal (vBayes Q (Real.exp ε - 1) n) ≤ minimaxRisk Q n := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  refine le_iInf fun est => ?_
  have h1 : vBayes Q (Real.exp ε - 1) n ≤ (k : ℝ)⁻¹ * ∑ j, expRisk Q n est (vertex j) := by
    unfold vBayes
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [expRisk_eq_EE, klNat_vertex]
    rw [avg_EE hk hε hδ hQ, avg_EE hk hε hδ hQ]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ => qu_nonneg Q _)
    rw [sum_exp_mul hk, sum_exp_mul hk]
    refine mul_le_mul_of_nonneg_left ?_ (Zs_pos hk _).le
    rw [← Finset.sum_mul, sm_sum hk, one_mul]
    exact gibbs (smD hk _).1 (est y)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => expRisk Q n est (vertex j)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (h1.trans ?_)) (le_iSup (fun p => ENNReal.ofReal (expRisk Q n est p)) (vertex j))
  rw [inv_mul_le_iff₀ hkr]
  calc _ ≤ ∑ _i : Fin k, expRisk Q n est (vertex j) := Finset.sum_le_sum fun i hi => hj i hi
    _ = _ := by simp

lemma EE_linear {q : α → ℝ} (h1 : ∑ a, q a = 1) (n : ℕ) (g : α → ℝ) :
    EE q n (fun y => ∑ r, g (y r)) = n * ∑ a, q a * g a := by
  set m := ∑ a, q a * g a with hm
  have h0 : ∑ a, q a * (g a - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]; rw [← hm]; ring
  have h2 := (EE_centered (n := n) (q := q) (by first | exact h1 | exact h0) (by first | exact h0 | exact h1)).1
  have e : (fun y : Fin n → α => ∑ r, g (y r)) = fun y => (∑ r, (g (y r) - m)) + n * m := by
    funext y; rw [Finset.sum_sub_distrib]; simp
  rw [e, EE_add, h2, EE_const h1, zero_add]

/-- **Lower half of the vanishing-signal expansion.** -/
theorem vBayes_lower (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (n : ℕ) :
    Real.log k - n * (Real.exp ε - 1) ^ 2 / (2 * k) * (GM Q (Real.exp ε - 1)).trace - 4 * (n * (Real.exp ε - 1) ^ 3) ≤
      vBayes Q (Real.exp ε - 1) n := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  set δ := Real.exp ε - 1 with hδd
  have hm1 : ∀ p : ProbDist (Fin k), ∑ a, outputMarginal Q p.pmf a = 1 := fun p => marg_sum' Q p
  -- expected own log-likelihood
  have hown : ∀ j, EE (outputMarginal Q (vertex j).pmf) n (fun y => llv Q δ y j) ≤
      n * (δ ^ 2 * (GM Q δ j j / 2) + 4 * δ ^ 3) := by
    intro j
    unfold llv
    rw [EE_linear (hm1 _) n fun a => (cS Q δ a).ofLp j]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (abs_le.mp (cS_mean hk hε hδ hQ (vertex j) j)).2
    have e : ∑ i, GM Q δ j i * (vertex j).pmf i = GM Q δ j j := by
      simp only [mul_comm (GM Q δ j _)]; exact vertex_dot j _
    rw [← hδd, e] at h
    linarith
  have key : ∑ j, EE (outputMarginal Q (vertex j).pmf) n (fun y => Hs (llv Q δ y)) ≥
      k * Real.log k - ∑ j, EE (outputMarginal Q (vertex j).pmf) n (fun y => llv Q δ y j) := by
    have hone : ∑ y : Fin n → α, (∏ r, qu Q (y r)) * Zs (llv Q δ y) = k := by
      have := avg_EE hk hε hδ hQ n (fun _ _ => 1)
      simp only [EE_const (hm1 _), mul_one] at this
      rw [← hδd] at this
      simpa [Zs] using this.symm
    have hq1 : ∑ y : Fin n → α, ∏ r, qu Q (y r) = 1 := sum_prod_iid _ (qu_sum hk Q) n
    rw [avg_EE hk hε hδ hQ, avg_EE hk hε hδ hQ, ge_iff_le, sub_le_iff_le_add, ← Finset.sum_add_distrib]
    have pt : ∀ y : Fin n → α, (∏ r, qu Q (y r)) * (Zs (llv Q δ y) * Real.log k + (Zs (llv Q δ y) - k)) ≤
        (∏ r, qu Q (y r)) * ∑ j, Real.exp (llv Q δ y j) * Hs (llv Q δ y) +
        (∏ r, qu Q (y r)) * ∑ j, Real.exp (llv Q δ y j) * llv Q δ y j := by
      intro y
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ => qu_nonneg Q _)
      set z := llv Q δ y
      have hZ := Zs_pos hk z
      rw [sum_exp_mul hk, sum_exp_mul hk, ← Finset.sum_mul, sm_sum hk, one_mul, Hs_eq hk, ← mul_add, sub_add_cancel]
      unfold lse
      have h2 : Real.log ((k:ℝ) / Zs z) ≤ k / Zs z - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hkr.ne' hZ.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hZ.le
      have h4 : Zs z * (k / Zs z - 1) = k - Zs z := by field_simp
      rw [h4] at h3; linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun y _ => pt y)
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [hone, hq1]; ring
  have hsum : ∑ j, EE (outputMarginal Q (vertex j).pmf) n (fun y => llv Q δ y j) ≤
      n * (δ ^ 2 * ((GM Q δ).trace / 2) + k * (4 * δ ^ 3)) := by
    refine (Finset.sum_le_sum fun j _ => hown j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    simp [Matrix.trace]
  unfold vBayes
  have h5 : k * Real.log k - n * (δ ^ 2 * ((GM Q δ).trace / 2) + k * (4 * δ ^ 3)) ≤
      ∑ j, EE (outputMarginal Q (vertex j).pmf) n (fun y => Hs (llv Q δ y)) := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ (k:ℝ)⁻¹))
  field_simp
  ring

end Prior

/-! ### Exponential moments of score sums -/

section Mgf
variable {α : Type*} [Fintype α] {q : α → ℝ}

lemma EE_prod (n : ℕ) (f : α → ℝ) : EE q n (fun y => ∏ r, f (y r)) = (∑ a, q a * f a) ^ n := by
  unfold EE
  simp only [← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) fun _ a => q a * f a
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
  exact this.symm

theorem EE_mgf (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) (n : ℕ) {x : α → ℝ} {δ l : ℝ} (hx : ∀ a, |x a| ≤ δ)
    (hm : |∑ a, q a * x a| ≤ δ ^ 2) (hl : |l| * δ ≤ 1) :
    EE q n (fun y => Real.exp (l * ∑ r, x (y r))) ≤ Real.exp (n * δ ^ 2 * (|l| + l ^ 2)) := by
  have e : (fun y : Fin n → α => Real.exp (l * ∑ r, x (y r))) = fun y => ∏ r, Real.exp (l * x (y r)) := by
    funext y; rw [Finset.mul_sum, Real.exp_sum]
  rw [e, EE_prod n fun a => Real.exp (l * x a)]
  have h2 : ∑ a, q a * Real.exp (l * x a) ≤ 1 + δ ^ 2 * (|l| + l ^ 2) := by
    have pt : ∀ a, q a * Real.exp (l * x a) ≤ q a + l * (q a * x a) + q a * (l ^ 2 * δ ^ 2) := by
      intro a
      have hu : |l * x a| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hx a) (abs_nonneg _)).trans hl
      have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
      have h4 : (l * x a) ^ 2 ≤ l ^ 2 * δ ^ 2 := by
        rw [mul_pow, ← sq_abs (x a)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx a) 2) (sq_nonneg _)
      have h5 : Real.exp (l * x a) ≤ 1 + l * x a + l ^ 2 * δ ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left h5 (h0 a)
      linarith [this]
    refine (Finset.sum_le_sum fun a _ => pt a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, ← Finset.mul_sum, ← Finset.sum_mul, h1]
    have : l * ∑ a, q a * x a ≤ |l| * δ ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    linarith
  have h3 : 0 ≤ ∑ a, q a * Real.exp (l * x a) := Finset.sum_nonneg fun a _ => mul_nonneg (h0 a) (Real.exp_pos _).le
  calc _ ≤ (Real.exp (δ ^ 2 * (|l| + l ^ 2))) ^ n :=
        pow_le_pow_left₀ h3 (h2.trans (by linarith [Real.add_one_le_exp (δ ^ 2 * (|l| + l ^ 2))])) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma EE_mgf_abs (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) (n : ℕ) {x : α → ℝ} {δ l : ℝ} (hx : ∀ a, |x a| ≤ δ)
    (hm : |∑ a, q a * x a| ≤ δ ^ 2) (hl0 : 0 ≤ l) (hl : l * δ ≤ 1) :
    EE q n (fun y => Real.exp (l * |∑ r, x (y r)|)) ≤ 2 * Real.exp (n * δ ^ 2 * (l + l ^ 2)) := by
  have a1 := EE_mgf h0 h1 n hx hm (l := l) (by rwa [abs_of_nonneg hl0])
  have a2 := EE_mgf h0 h1 n hx hm (l := -l) (by rwa [abs_neg, abs_of_nonneg hl0])
  rw [abs_of_nonneg hl0] at a1
  rw [abs_neg, abs_of_nonneg hl0, neg_sq] at a2
  have h3 : EE q n (fun y => Real.exp (l * |∑ r, x (y r)|)) ≤
      EE q n (fun y => Real.exp (l * ∑ r, x (y r)) + Real.exp (-l * ∑ r, x (y r))) := by
    refine EE_mono h0 fun y => ?_
    rcases abs_cases (∑ r, x (y r)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-l * ∑ r, x (y r))]
    · have : l * -(∑ r, x (y r)) = -l * ∑ r, x (y r) := by ring
      rw [this]; linarith [Real.exp_pos (l * ∑ r, x (y r))]
  rw [EE_add] at h3; linarith

end Mgf

/-! ### The balanced softmax rule -/

section Upper
variable {k : ℕ}

/-- One-sided third-order bound for `lse` on mean-zero vectors. -/
lemma lse_le (hk : 1 ≤ k) {w : Fin k → ℝ} (hw : ∑ i, w i = 0) :
    lse w ≤ Real.log k + (∑ i, w i ^ 2) / (2 * k) + ∑ i, |w i| ^ 3 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hZ := Zs_pos hk w
  have hq0 : 0 ≤ (∑ i, w i ^ 2) / (2 * k) := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  by_cases h : ∀ i, |w i| ≤ 1
  · have h2 : Real.log (Zs w / k) ≤ Zs w / k - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hZ.ne' hkr.ne'] at h2
    have h3 : Zs w ≤ k + (∑ i, w i ^ 2) / 2 + ∑ i, |w i| ^ 3 := by
      have pt : ∀ i, Real.exp (w i) ≤ 1 + w i + w i ^ 2 / 2 + |w i| ^ 3 := by
        intro i
        have := (abs_le.mp (Real.exp_bound (h i) (n := 3) (by norm_num))).2
        have e : ∑ m ∈ Finset.range 3, w i ^ m / (m.factorial : ℝ) = 1 + w i + w i ^ 2 / 2 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        rw [e] at this
        have h4 : |w i| ^ 3 * (((3:ℕ).succ : ℝ) / ((3:ℕ).factorial * (3:ℕ))) ≤ |w i| ^ 3 :=
          mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
        linarith
      refine (Finset.sum_le_sum fun i _ => pt i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hw, ← Finset.sum_div]; simp
    have h5 : 0 ≤ ∑ i, |w i| ^ 3 := Finset.sum_nonneg fun i _ => by positivity
    have h6 : Zs w / k ≤ 1 + (∑ i, w i ^ 2) / (2 * k) + ∑ i, |w i| ^ 3 := by
      rw [div_le_iff₀ hkr]
      have e : (1 + (∑ i, w i ^ 2) / (2 * k) + ∑ i, |w i| ^ 3) * k =
          k + (∑ i, w i ^ 2) / 2 + (∑ i, |w i| ^ 3) * k := by field_simp
      rw [e]; nlinarith
    unfold lse; linarith
  · push Not at h
    obtain ⟨i₀, h0⟩ := h
    haveI : Nonempty (Fin k) := ⟨i₀⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun i => |w i|
    have h1 : 1 ≤ |w m| := h0.le.trans (hm i₀)
    have h2 : Zs w ≤ k * Real.exp |w m| := by
      calc _ ≤ ∑ _i : Fin k, Real.exp |w m| := Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (hm i))
        _ = _ := by simp
    have h3 : lse w ≤ Real.log k + |w m| := by
      unfold lse
      refine (Real.log_le_log hZ h2).trans (le_of_eq ?_)
      rw [Real.log_mul hkr.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h4 : |w m| ≤ |w m| ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h5 : |w m| ^ 3 ≤ ∑ i, |w i| ^ 3 := Finset.single_le_sum (f := fun i => |w i| ^ 3) (fun i _ => by positivity) (Finset.mem_univ m)
    linarith

variable {α : Type*} [Fintype α] {ε : ℝ} {Q : DMC (Fin k) α}

/-- Total score of a sample, `S = δ Σ_r v_{y_r}`. -/
noncomputable def scS (Q : DMC (Fin k) α) (δ : ℝ) {n : ℕ} (y : Fin n → α) : Fin k → ℝ :=
  fun i => ∑ r, δ * vS Q δ (y r) i

lemma scS_sum (hk : 1 ≤ k) (Q : DMC (Fin k) α) (δ : ℝ) {n : ℕ} (y : Fin n → α) : ∑ i, scS Q δ y i = 0 := by
  unfold scS; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, vS_sum hk, mul_zero]

/-- `(G p)_i`. -/
noncomputable def Gp (Q : DMC (Fin k) α) (δ : ℝ) (p : Fin k → ℝ) (i : Fin k) : ℝ := ∑ j, GM Q δ i j * p j

lemma sc_mean (hk : 1 ≤ k) (hε : 0 < ε) (p : ProbDist (Fin k)) (i : Fin k) :
    ∑ y, outputMarginal Q p.pmf y * ((Real.exp ε - 1) * vS Q (Real.exp ε - 1) y i) =
      (Real.exp ε - 1) ^ 2 * Gp Q (Real.exp ε - 1) p.pmf i := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  set δ := Real.exp ε - 1
  have hz := qu_vS_sum hk Q hδ0 i
  have e : ∀ y, outputMarginal Q p.pmf y * (δ * vS Q δ y i) =
      δ * (qu Q y * vS Q δ y i) + δ ^ 2 * ∑ j, qu Q y * (vS Q δ y i * vS Q δ y j) * p.pmf j := by
    intro y
    rw [marg_eq hk Q hδ0]
    have : ∑ j, qu Q y * (vS Q δ y i * vS Q δ y j) * p.pmf j = qu Q y * vS Q δ y i * ∑ j, p.pmf j * vS Q δ y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, zero_add]
  congr 1
  unfold Gp GM
  simp only [Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma Gp_abs (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (i : Fin k) :
    |Gp Q (Real.exp ε - 1) p.pmf i| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j, p.pmf j := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (p.nonneg j)]
        exact mul_le_of_le_one_left (p.nonneg j) (GM_abs_le hk hε hQ i j)
    _ = 1 := p.sum_one

lemma sc_second (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (i j : Fin k) :
    |∑ y, outputMarginal Q p.pmf y * ((Real.exp ε - 1) * vS Q (Real.exp ε - 1) y i * ((Real.exp ε - 1) * vS Q (Real.exp ε - 1) y j)) -
      (Real.exp ε - 1) ^ 2 * GM Q (Real.exp ε - 1) i j| ≤ (Real.exp ε - 1) ^ 3 := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  set δ := Real.exp ε - 1 with hδd
  have e : ∑ y, outputMarginal Q p.pmf y * (δ * vS Q δ y i * (δ * vS Q δ y j)) - δ ^ 2 * GM Q δ i j =
      ∑ y, qu Q y * (δ ^ 3 * ((∑ l, p.pmf l * vS Q δ y l) * (vS Q δ y i * vS Q δ y j))) := by
    unfold GM
    rw [Matrix.of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [marg_eq hk Q hδ0]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y, qu Q y * δ ^ 3 := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (qu_nonneg Q y), abs_mul, abs_of_pos (pow_pos hδ0 3)]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ?_) (qu_nonneg Q y)
        rw [abs_mul, abs_mul]
        exact mul_le_one₀ (pv_abs hk hε hQ p y) (by positivity)
          (mul_le_one₀ (vS_abs_le hk hε hQ y i) (abs_nonneg _) (vS_abs_le hk hε hQ y j))
    _ = _ := by rw [← Finset.sum_mul, qu_sum hk, one_mul]

lemma EE_sq_sum {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) (n : ℕ) (g : α → ℝ) :
    EE q n (fun y => (∑ r, g (y r)) ^ 2) ≤ n * ∑ a, q a * g a ^ 2 + (n * ∑ a, q a * g a) ^ 2 := by
  set m := ∑ a, q a * g a with hm
  have hc : ∑ a, q a * (g a - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]; rw [← hm]; ring
  have h2 := (EE_centered (n := n) (q := q) (by first | exact h1 | exact hc) (by first | exact hc | exact h1))
  have e : (fun y : Fin n → α => (∑ r, g (y r)) ^ 2) = fun y => (∑ r, (g (y r) - m)) ^ 2 +
      ((2 * (n * m)) * (∑ r, (g (y r) - m)) + (n * m) ^ 2) := by
    funext y; rw [Finset.sum_sub_distrib]; simp; ring
  rw [e, EE_add, EE_add, EE_const_mul, h2.1, h2.2, EE_const h1]
  have h3 : ∑ a, q a * (g a - m) ^ 2 ≤ ∑ a, q a * g a ^ 2 := by
    have : ∑ a, q a * (g a - m) ^ 2 = ∑ a, q a * g a ^ 2 - m ^ 2 := by
      have e2 : ∀ a, q a * (g a - m) ^ 2 = q a * g a ^ 2 - 2 * m * (q a * g a) + m ^ 2 * q a := fun a => by ring
      simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]; rw [← hm]; ring
    rw [this]; linarith [sq_nonneg m]
  have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

/-- Posterior variance is dominated by the impurity. -/
lemma var_le (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) :
    ∑ i, p.pmf i * GM Q (Real.exp ε - 1) i i - ∑ i, p.pmf i * Gp Q (Real.exp ε - 1) p.pmf i ≤
      1 - ∑ i, p.pmf i ^ 2 := by
  set δ := Real.exp ε - 1
  have hv : ∀ y, ∑ i, p.pmf i * vS Q δ y i ^ 2 - (∑ i, p.pmf i * vS Q δ y i) ^ 2 ≤ 1 - ∑ i, p.pmf i ^ 2 := by
    intro y
    set v := vS Q δ y
    have e1 : ∑ i, ∑ j, p.pmf i * p.pmf j * (v i - v j) ^ 2 =
        2 * (∑ i, p.pmf i * v i ^ 2 - (∑ i, p.pmf i * v i) ^ 2) := by
      have : ∀ i, ∑ j, p.pmf i * p.pmf j * (v i - v j) ^ 2 =
          p.pmf i * v i ^ 2 - 2 * (∑ j, p.pmf j * v j) * (p.pmf i * v i) + (∑ j, p.pmf j * v j ^ 2) * p.pmf i := by
        intro i
        have e2 : ∀ j, p.pmf i * p.pmf j * (v i - v j) ^ 2 =
            p.pmf i * v i ^ 2 * p.pmf j - 2 * (p.pmf i * v i) * (p.pmf j * v j) + p.pmf i * (p.pmf j * v j ^ 2) := fun j => by ring
        simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; ring
    have e3 : ∑ i, ∑ j, p.pmf i * p.pmf j * (if i = j then (0:ℝ) else 1) = 1 - ∑ i, p.pmf i ^ 2 := by
      have : ∀ i, ∑ j, p.pmf i * p.pmf j * (if i = j then (0:ℝ) else 1) = p.pmf i - p.pmf i ^ 2 := by
        intro i
        have e2 : ∀ j, p.pmf i * p.pmf j * (if i = j then (0:ℝ) else 1) =
            p.pmf i * p.pmf j - if i = j then p.pmf i * p.pmf j else 0 := fun j => by split_ifs <;> ring
        simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; simp; ring
      simp only [this, Finset.sum_sub_distrib, p.sum_one]
    have h4 : ∑ i, ∑ j, p.pmf i * p.pmf j * (v i - v j) ^ 2 ≤ ∑ i, ∑ j, p.pmf i * p.pmf j * (if i = j then (0:ℝ) else 1) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p.nonneg i) (p.nonneg j))
      split_ifs with h
      · rw [h, sub_self]; norm_num
      · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (vS_diff_le hk hε hQ y i j)
    have h5 : 0 ≤ ∑ i, ∑ j, p.pmf i * p.pmf j * (v i - v j) ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (p.nonneg i) (p.nonneg j)) (sq_nonneg _)
    rw [e1, e3] at h4; rw [e1] at h5; linarith
  have e : ∑ i, p.pmf i * GM Q δ i i - ∑ i, p.pmf i * Gp Q δ p.pmf i =
      ∑ y, qu Q y * (∑ i, p.pmf i * vS Q δ y i ^ 2 - (∑ i, p.pmf i * vS Q δ y i) ^ 2) := by
    unfold Gp GM
    simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, sq]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    · calc _ = ∑ i, ∑ y, ∑ j, p.pmf i * (qu Q y * (vS Q δ y i * vS Q δ y j) * p.pmf j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ y, ∑ i, ∑ j, p.pmf i * (qu Q y * (vS Q δ y i * vS Q δ y j) * p.pmf j) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc _ ≤ ∑ y, qu Q y * (1 - ∑ i, p.pmf i ^ 2) := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv y) (qu_nonneg Q y)
    _ = _ := by rw [← Finset.sum_mul, qu_sum hk, one_mul]

lemma impurity_absorb (p : ProbDist (Fin k)) {b : ℝ} (hb : b ≤ 2 * Real.log 2) :
    b * (1 - ∑ i, p.pmf i ^ 2) ≤ shannonEntropyNat p.pmf := by
  refine le_trans (mul_le_mul_of_nonneg_right hb ?_) (shannon_entropy_ge_impurity p.pmf p.nonneg p.sum_one)
  have : ∑ i, p.pmf i ^ 2 ≤ ∑ i, p.pmf i := Finset.sum_le_sum fun i _ => by
    have := probDist_le_one p i; nlinarith [p.nonneg i]
  rw [p.sum_one] at this; linarith

end Upper

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
