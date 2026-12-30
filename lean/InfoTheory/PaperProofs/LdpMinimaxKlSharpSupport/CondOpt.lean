import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondEnt

/-!
# Isotropic score covariance uniquely minimizes the limiting conditional entropy
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-! ### Identification with the critical value -/

lemma condEnt_iso_raw (hk : 1 ≤ k) (a : ℝ) (j : Fin k) {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hinv : ∀ z c, F (fun i => z i + c) = F z) (ha : 0 ≤ a) :
    ∫⁻ z, F z.ofLp ∂(gN (fun l => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l j - (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2) (a • 1)) =
      ∫⁻ z, F z.ofLp ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  have h := lintegral_invariant (Matrix.PosSemidef.one.smul ha) (le_refl (0:ℝ)) (fun i => a * (if i = j then 1 else 0)) (-(a / 2)) hF hinv
  rw [zero_smul, add_zero] at h
  rw [← h]
  congr 2; funext l; simp [Matrix.one_apply]; ring

/-- Tower identity: averaging the posterior entropy equals averaging the log loss. -/
lemma tower_lint (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal (Hs x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal (Lj j x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  have hS : (a • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := Matrix.PosDef.one.smul ha
  have hcH : Measurable fun x : EuclideanSpace ℝ (Fin k) => Hs x.ofLp :=
    ((continuous_Hs hk).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hcL : ∀ j : Fin k, Measurable fun x : EuclideanSpace ℝ (Fin k) => Lj j x.ofLp := fun j =>
    ((continuous_Lj hk j).comp (PiLp.continuous_ofLp 2 _)).measurable
  have h1 := sum_lintegral_gLR hS (fun (j : Fin k) i => a * (if i = j then (1:ℝ) else 0)) (fun _ => (1 : ℝ≥0))
    (F := fun _ x => Hs x.ofLp) (fun _ => hcH) fun _ x => Hs_nonneg hk _
  have h2 := sum_lintegral_gLR hS (fun (j : Fin k) i => a * (if i = j then (1:ℝ) else 0)) (fun _ => (1 : ℝ≥0))
    (F := fun j x => Lj j x.ofLp) hcL fun j x => Lj_nonneg hk j _
  simp only [ENNReal.coe_one, one_mul, NNReal.coe_one] at h1 h2
  rw [h1, h2]
  refine lintegral_congr fun x => ?_
  congr 1
  have hg : ∀ j : Fin k, gLR (a • (1 : Matrix (Fin k) (Fin k) ℝ)) (fun i => a * (if i = j then (1:ℝ) else 0)) x =
      Real.exp (-(a / 2)) * Real.exp (x.ofLp j) := by
    intro j
    unfold gLR
    rw [← Real.exp_add]
    congr 1
    have hinv : (a • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = a⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hinv]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    field_simp; ring
  simp only [hg, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [sum_exp_mul hk, sum_exp_mul hk, ← Finset.sum_mul, sm_sum hk, one_mul]
  congr 1
  unfold Hs shannonEntropyNat Real.negMulLog Lj
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The two integrals of `Lj` and their common finite value. -/
theorem crit_values (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (j₀ : Fin k) :
    condEnt (a • (1 : Matrix (Fin k) (Fin k) ℝ)) = critVal j₀ a ∧
    ∀ j : Fin k, ∫⁻ x, ENNReal.ofReal (Lj j x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ENNReal.ofReal (critVal j₀ a) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  -- finiteness of the log loss
  have htower : ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal (Hs x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal (Lj j x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
    rcases ha.eq_or_lt with h | h
    · subst h
      simp only [zero_mul, zero_smul, gN_zero_cov]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_dirac, lintegral_dirac]
      congr 1
      have hZ : Zs (fun _ : Fin k => (0:ℝ)) = k := by simp [Zs]
      show Hs (fun _ => (0:ℝ)) = Lj j fun _ => 0
      rw [Hs_eq hk, Lj_eq hk]; simp
    · exact tower_lint hk h
  have hfinH : ∀ j : Fin k, ∫⁻ x, ENNReal.ofReal (Hs x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) ≠ ∞ :=
    fun j => (integrable_Hs hk _).lintegral_lt_top.ne
  have hfinL : ∀ j : Fin k, ∫⁻ x, ENNReal.ofReal (Lj j x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) ≠ ∞ := by
    have h1 := ENNReal.sum_ne_top.mpr fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => hfinH j
    rw [htower] at h1
    exact fun j => ENNReal.sum_ne_top.mp h1 j (Finset.mem_univ j)
  have hL : ∀ j : Fin k, ∫⁻ x, ENNReal.ofReal (Lj j x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ENNReal.ofReal (critVal j₀ a) := by
    intro j
    have h2 := hfinL j
    rw [critVal_const j₀ j]
    rw [lint_Lj hk ha] at h2 ⊢
    unfold critVal
    rw [integral_eq_lintegral_of_nonneg_ae, ENNReal.ofReal_toReal h2]
    · exact Eventually.of_forall fun z => Real.log_nonneg (by
        have : 0 ≤ ∑ i ∈ Finset.univ.erase j, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j)) :=
          Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        linarith)
    · have hcont : Continuous fun z : EuclideanSpace ℝ (Fin k) =>
        1 + ∑ i ∈ Finset.univ.erase j, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j)) := by fun_prop
      exact (hcont.log fun z => by positivity).aestronglyMeasurable
  refine ⟨?_, hL⟩
  have hc0 : 0 ≤ critVal j₀ a := integral_nonneg fun z => Real.log_nonneg (by
    have : 0 ≤ ∑ i ∈ Finset.univ.erase j₀, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j₀)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    linarith)
  unfold condEnt
  have e : ∀ j : Fin k, ∫ z, Hs z.ofLp ∂(gN (fun l => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l j -
      (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2) (a • 1)) =
      (∫⁻ x, ENNReal.ofReal (Hs x.ofLp) ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ)))).toReal := by
    intro j
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => Hs_nonneg hk _)
      ((continuous_Hs hk).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable]
    congr 1
    exact condEnt_iso_raw hk a j (F := fun z => ENNReal.ofReal (Hs z)) (continuous_Hs hk).measurable.ennreal_ofReal
      (fun z c => by rw [Hs_add_const]) ha
  simp only [e]
  rw [← ENNReal.toReal_sum fun j _ => hfinH j, htower]
  simp only [hL]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
  simp [hkr.ne']

/-! ### Posterior covariance -/

/-- `diag(P) - P Pᵀ` for the softmax posterior. -/
noncomputable def PhiS (z : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r c => (if r = c then sm z r else 0) - sm z r * sm z c

lemma PhiS_symm (z : Fin k → ℝ) (r c : Fin k) : PhiS z r c = PhiS z c r := by
  simp only [PhiS, Matrix.of_apply]
  by_cases h : r = c
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma PhiS_abs (hk : 1 ≤ k) (z : Fin k → ℝ) (r c : Fin k) : |PhiS z r c| ≤ 1 := by
  simp only [PhiS, Matrix.of_apply]
  have h1 := sm_pos hk z r; have h2 := sm_le_one hk z r; have h3 := sm_pos hk z c; have h4 := sm_le_one hk z c
  have h5 : sm z r * sm z c ≤ 1 := mul_le_one₀ h2 h3.le h4
  have h6 : 0 < sm z r * sm z c := mul_pos h1 h3
  split_ifs with h
  · subst h; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma continuous_PhiS (hk : 1 ≤ k) (r c : Fin k) : Continuous fun z : Fin k → ℝ => PhiS z r c := by
  by_cases h : r = c
  · have e : (fun z : Fin k → ℝ => PhiS z r c) = fun z => sm z r - sm z r * sm z c := by
      funext z; simp [PhiS, h]
    rw [e]; exact (continuous_sm hk r).sub ((continuous_sm hk r).mul (continuous_sm hk c))
  · have e : (fun z : Fin k → ℝ => PhiS z r c) = fun z => 0 - sm z r * sm z c := by
      funext z; simp [PhiS, h]
    rw [e]; exact continuous_const.sub ((continuous_sm hk r).mul (continuous_sm hk c))

lemma trace_mul_eq (H M : Matrix (Fin k) (Fin k) ℝ) : (H * M).trace = ∑ r, ∑ c, H r c * M c r := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- The Hessian form is a weighted sum of squares of a doubly centred matrix. -/
lemma hess_form (hk : 1 ≤ k) (z : Fin k → ℝ) {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsSymm) :
    (H * PhiS z * (H * PhiS z)).trace = ∑ i, ∑ j, sm z i * sm z j *
      (H i j - (∑ l, sm z l * H i l) - (∑ l, sm z l * H j l) + ∑ l, sm z l * ∑ l', sm z l' * H l l') ^ 2 := by
  set P := sm z with hP
  have hP1 : ∑ l, P l = 1 := sm_sum hk z
  set h : Fin k → ℝ := fun i => ∑ l, P l * H i l with hh
  set m := ∑ l, P l * h l with hm
  have hs : ∀ i j, H i j = H j i := fun i j => hH.apply j i
  have e1 : ∀ i j, (H * PhiS z) i j = (H i j - h i) * P j := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [PhiS, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun l _ => by rw [mul_ite, mul_zero], Finset.sum_ite_eq' _ j, if_pos (Finset.mem_univ _)]
    simp only [hh, sub_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun l _ => by ring
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have e2 : ∀ i, (H * PhiS z * (H * PhiS z)) i i = ∑ j, P i * P j * ((H i j - h i) * (H i j - h j)) := by
    intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e1, e1, hs j i]; ring
  simp only [e2]
  -- expand both sides in the basic sums
  have r1 : ∀ i, ∑ j, P i * P j * ((H i j - h i) * (H i j - h j)) =
      P i * (∑ j, P j * H i j ^ 2) - P i * h i ^ 2 - P i * (∑ j, P j * (H i j * h j)) + P i * h i * m := by
    intro i
    have : ∀ j, P i * P j * ((H i j - h i) * (H i j - h j)) =
        P i * (P j * H i j ^ 2) - P i * h i * (P j * H i j) - P i * (P j * (H i j * h j)) + P i * h i * (P j * h j) := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ j, P j * H i j = h i from rfl]; ring
  have r2 : ∀ i, ∑ j, P i * P j * (H i j - h i - h j + m) ^ 2 =
      P i * (∑ j, P j * H i j ^ 2) + P i * (∑ j, P j * h j ^ 2) - 2 * (P i * (∑ j, P j * (H i j * h j))) -
        P i * h i ^ 2 + P i * (2 * h i * m) - P i * m ^ 2 := by
    intro i
    have : ∀ j, P i * P j * (H i j - h i - h j + m) ^ 2 =
        P i * (P j * H i j ^ 2) + P i * (P j * h j ^ 2) + (P i * (m - h i) ^ 2) * P j - 2 * (P i * (P j * (H i j * h j))) +
        (2 * P i * (m - h i)) * (P j * H i j) - (2 * P i * (m - h i)) * (P j * h j) := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP1]
    rw [show ∑ j, P j * H i j = h i from rfl, show ∑ j, P j * h j = m from rfl]; ring
  have cross : ∑ i, P i * (∑ j, P j * (H i j * h j)) = ∑ j, P j * h j ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ i, P i * (P j * (H i j * h j)) = P j * h j * ∑ i, P i * H j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs i j]; ring
    rw [this, show ∑ i, P i * H j i = h j from rfl]; ring
  have hhm : ∑ i, P i * h i * m = m ^ 2 := by rw [← Finset.sum_mul, sq]
  show _ = ∑ i, ∑ j, P i * P j * (H i j - h i - h j + m) ^ 2
  simp only [r1, r2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cross, hhm, ← Finset.sum_mul, hP1]
  have : ∑ i, P i * (2 * h i * m) = 2 * m ^ 2 := by
    rw [← hhm, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

lemma hess_nonneg (hk : 1 ≤ k) (z : Fin k → ℝ) {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsSymm) :
    0 ≤ (H * PhiS z * (H * PhiS z)).trace := by
  rw [hess_form hk z hH]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (sm_pos hk z i).le (sm_pos hk z j).le) (sq_nonneg _)

lemma hess_pos (hk : 1 ≤ k) (z : Fin k → ℝ) {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsSymm)
    (hrow : ∀ i, ∑ j, H i j = 0) (hne : H ≠ 0) : 0 < (H * PhiS z * (H * PhiS z)).trace := by
  refine lt_of_le_of_ne (hess_nonneg hk z hH) fun h0 => hne ?_
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [hess_form hk z hH] at h0
  have hn : ∀ i j, 0 ≤ sm z i * sm z j *
      (H i j - (∑ l, sm z l * H i l) - (∑ l, sm z l * H j l) + ∑ l, sm z l * ∑ l', sm z l' * H l l') ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (sm_pos hk z i).le (sm_pos hk z j).le) (sq_nonneg _)
  have h1 : ∀ i j, H i j = (∑ l, sm z l * H i l) + (∑ l, sm z l * H j l) - ∑ l, sm z l * ∑ l', sm z l' * H l l' := by
    intro i j
    have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j).mp h0.symm i (Finset.mem_univ i)
    have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn i j).mp a1 j (Finset.mem_univ j)
    have a3 := (mul_eq_zero.mp a2).resolve_left (mul_pos (sm_pos hk z i) (sm_pos hk z j)).ne'
    have a4 := pow_eq_zero_iff (two_ne_zero) |>.mp a3
    linarith
  set h : Fin k → ℝ := fun i => ∑ l, sm z l * H i l
  set m := ∑ l, sm z l * ∑ l', sm z l' * H l l'
  have h1' : ∀ i j, H i j = h i + h j - m := h1
  have h2 : ∀ i, (k:ℝ) * h i + ∑ j, h j - k * m = 0 := by
    intro i
    have := hrow i
    simp only [h1'] at this
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
    simpa using this
  have h3 : ∀ i i', h i = h i' := fun i i' => by
    have := h2 i; have := h2 i'
    exact mul_left_cancel₀ hkr (by linarith)
  ext i j
  have h4 : ∀ j', H i j' = H i j := fun j' => by rw [h1', h1', h3 j' j]
  have h5 := hrow i
  simp only [h4] at h5
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  exact (mul_eq_zero.mp h5).resolve_left hkr

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
