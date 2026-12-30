import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantUnknownCov

/-!
# Theorem 2, Part (b): Non-Equivariant Unknown-Covariance Barrier

Completes the formal proof of Theorem 2, Part (b) (`thm:nonequivariant`, eq. (14)):
1. `hasDerivAt_H_alpha_shear_uniform`: uniform off-diagonal shear derivative bound `|g'(t)| ≤ 8`
   on `t ∈ ball 0 (1/4)` with `g'(0) = -(H a a - 2 * (H b a)²)` for the regularized covariance
   matrix `H(C) = C / (α² + tr C)` under `C ↦ E_{ba}(-s) C E_{ba}(-s)ᵀ`.
2. `fixed_p_block_shear_rhs_le`: fixed-`(μ, T)` disjoint-block shear score RHS bound via
   `psd_polarization`, `stdGaussian_sqrt_disjoint_blockQuadForm_le`, and `integral_sqrt_mul_le`.
3. `thm_nonequivariant_unknown_cov`: Theorem 2, Part (b) — for `d ≥ 4 ⌈4 log L⌉`, `L ≥ 640`,
   `e^{-L/16} ≤ ε ≤ 1`, and either `d ≤ e^{L/8}` or constant seed,
   `n ≥ c * d * L / (ε * (log L)²)` with explicit universal constant `c > 0`.
-/

open scoped BigOperators NNReal Real MatrixOrder
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-! ### 0. Small PSD Entry Helpers -/

private lemma psd_diag_le_one_of_trace_le_one {d : ℕ} {H : Mat d} (hH : H.PosSemidef)
    (htr : H.trace ≤ 1) (j : Fin d) : H j j ≤ 1 := by
  have h1 : H j j ≤ H.trace := by
    simpa [Matrix.trace, Matrix.diag] using
      Finset.single_le_sum (f := fun i : Fin d => H i i) (fun i _ => psd_diag_nonneg hH i) (Finset.mem_univ j)
  exact le_trans h1 htr

private lemma psd_entry_abs_le_one_of_trace_le_one {d : ℕ} {H : Mat d} (hH : H.PosSemidef)
    (htr : H.trace ≤ 1) (j k : Fin d) : |H j k| ≤ 1 := by
  have hsq := psd_entry_sq_le hH j k
  have hjj := psd_diag_le_one_of_trace_le_one hH htr j
  have hkk := psd_diag_le_one_of_trace_le_one hH htr k
  have h1 : |H j k| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [psd_diag_nonneg hH j, psd_diag_nonneg hH k]
  nlinarith [abs_nonneg (H j k)]

private lemma measurable_fix_fst_of_3 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {f : (α × β) × γ → δ} (hf : Measurable f) (a : α) :
    Measurable (fun q : β × γ => f ((a, q.1), q.2)) :=
  hf.comp ((Measurable.prodMk (measurable_const (a := a)) measurable_fst).prodMk measurable_snd)

private lemma measurable_blockTrace_comp {α β : Type*} {d : ℕ}
    [MeasurableSpace α] [MeasurableSpace β]
    {S : Finset (Fin d)} {H : β → Mat d} {g : α → β}
    (hH : ∀ a : Fin d, Measurable (fun b => H b a a)) (hg : Measurable g) :
    Measurable (fun x => blockTrace S (H (g x))) := by
  unfold blockTrace
  exact Finset.measurable_sum S fun a _ => (hH a).comp hg

/-! ### 1. Uniform Off-Diagonal Shear Derivative Bound -/

/-- For PSD `C`, `α > 0`, `b ≠ a`, and `Ct s := elemDefMatInv b a s * C * (elemDefMatInv b a s)ᵀ`,
the `(b, a)` entry of `Ct s / (α² + tr(Ct s))` is differentiable on `ball 0 (1/4)` with derivative
uniformly bounded by `8`, and at `s = 0` its derivative equals `-(H a a - 2 * (H b a)²)` where
`H := (α² + tr C)⁻¹ • C`. -/
lemma hasDerivAt_H_alpha_shear_uniform {d : ℕ} {C : Mat d} (hC : C.PosSemidef)
    {α : ℝ} (hα : 0 < α) {b a : Fin d} (hba : b ≠ a) :
    let Ct : ℝ → Mat d := fun s => elemDefMatInv b a s * C * Matrix.transpose (elemDefMatInv b a s)
    let f : ℝ → ℝ := fun s => Ct s b a / (α ^ 2 + (Ct s).trace)
    let den : ℝ → ℝ := fun s => α ^ 2 + C.trace - 2 * s * C b a + s ^ 2 * C a a
    let f' : ℝ → ℝ := fun s =>
      ((-C a a) * den s - (C b a - s * C a a) * (-2 * C b a + 2 * s * C a a)) / (den s) ^ 2
    (∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), HasDerivAt f (f' t) t ∧ |f' t| ≤ 8) ∧
    f' 0 = -((α ^ 2 + C.trace)⁻¹ * C a a - 2 * ((α ^ 2 + C.trace)⁻¹ * C b a) ^ 2) := by
  intro Ct f den f'
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hC_sym : ∀ i j, C i j = C j i := fun i j => by
    have h1 := congrFun (congrFun hC.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using h1
  have htr_nn : 0 ≤ C.trace := psd_trace_nonneg hC
  have hCaa_nn : 0 ≤ C a a := psd_diag_nonneg hC a
  have hCbb_nn : 0 ≤ C b b := psd_diag_nonneg hC b
  have hCaa_le_tr : C a a ≤ C.trace := by
    simpa [Matrix.trace, Matrix.diag] using
      Finset.single_le_sum (f := fun i : Fin d => C i i) (fun i _ => psd_diag_nonneg hC i) (Finset.mem_univ a)
  have hCab_sq : (C b a) ^ 2 ≤ C b b * C a a := psd_entry_sq_le hC b a
  have hCbb_add_Caa : C b b + C a a ≤ C.trace := by
    have hsub : ({b, a} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => psd_diag_nonneg hC i)
    rw [Finset.sum_pair hba] at hsum
    simpa [Matrix.trace, Matrix.diag] using hsum
  have hCab_abs : |C b a| ≤ C.trace / 2 := by
    have hsq : |C b a| ^ 2 ≤ (C.trace / 2) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (C b b - C a a)]
    nlinarith [abs_nonneg (C b a)]
  -- Explicit formula for Ct s i j
  have hCt_entry : ∀ s i j, Ct s i j =
      C i j - (if i = b then s * C a j else 0) - (if j = b then s * C i a else 0) +
      (if i = b ∧ j = b then s ^ 2 * C a a else 0) := by
    intro s i j
    have h1 : ∀ k l, (elemDefMatInv b a s * C) k l = C k l - (if k = b then s * C a l else 0) := by
      intro k l
      have hEdef : elemDefMatInv b a s = (1 : Mat d) - s • elemMat b a := by
        simp [elemDefMatInv, hba]
      rw [hEdef, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, elemMat, Matrix.of_apply]
      have hsum : (∑ m : Fin d, (if k = b ∧ m = a then (1 : ℝ) else 0) * C m l) =
          if k = b then C a l else 0 := by
        by_cases hkb : k = b <;> simp [hkb]
      rw [hsum]; split_ifs <;> ring
    dsimp only [Ct]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, h1]
    have hE : ∀ k, elemDefMatInv b a s j k = (if j = k then 1 else 0) - (if j = b ∧ k = a then s else 0) := by
      intro k; simp [elemDefMatInv, hba, elemMat, Matrix.one_apply]
    simp_rw [hE, mul_sub, Finset.sum_sub_distrib]
    have hsum1 : (∑ k : Fin d, (C i k - if i = b then s * C a k else 0) * (if j = k then 1 else 0)) =
        C i j - (if i = b then s * C a j else 0) := by
      have : ∀ k : Fin d, (C i k - if i = b then s * C a k else 0) * (if j = k then 1 else 0) =
          if k = j then C i k - if i = b then s * C a k else 0 else 0 := fun k => by
        by_cases hjk : k = j
        · subst hjk; simp
        · have : j ≠ k := Ne.symm hjk; simp [hjk, this]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsum2 : (∑ k : Fin d, (C i k - if i = b then s * C a k else 0) * (if j = b ∧ k = a then s else 0)) =
        if j = b then s * (C i a - if i = b then s * C a a else 0) else 0 := by
      by_cases hjb : j = b
      · simp only [hjb, true_and, if_true]
        have : ∀ k : Fin d, (C i k - if i = b then s * C a k else 0) * (if k = a then s else 0) =
            if k = a then s * (C i k - if i = b then s * C a k else 0) else 0 := fun k => by
          split_ifs <;> ring
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · simp [hjb]
    rw [hsum1, hsum2]
    by_cases hib : i = b <;> by_cases hjb : j = b <;> simp [hib, hjb] <;> ring
  have hCt_ba : ∀ s, Ct s b a = C b a - s * C a a := fun s => by
    rw [hCt_entry s b a]; simp [hba.symm]
  have hCt_tr : ∀ s, (Ct s).trace = C.trace - 2 * s * C b a + s ^ 2 * C a a := fun s => by
    simp only [Matrix.trace, Matrix.diag]
    simp_rw [hCt_entry s]
    have hdiag : ∀ i : Fin d, C i i - (if i = b then s * C a i else 0) - (if i = b then s * C i a else 0) +
        (if i = b ∧ i = b then s ^ 2 * C a a else 0) =
        C i i + (if i = b then -2 * s * C b a + s ^ 2 * C a a else 0) := fun i => by
      by_cases hib : i = b
      · subst hib; simp only [and_self, if_true]; rw [hC_sym a i]; ring
      · simp [hib]
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hf_eq : ∀ s, f s = (C b a - s * C a a) / den s := fun s => by
    dsimp only [f, den]; rw [hCt_ba s, hCt_tr s]; ring_nf
  set D0 : ℝ := α ^ 2 + C.trace
  have hD0_pos : 0 < D0 := by dsimp only [D0]; linarith
  have hden_pos : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), (3 / 4 : ℝ) * D0 ≤ den t := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h1 : |2 * t * C b a| ≤ D0 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 * |t| * |C b a| ≤ 2 * (1 / 4) * (C.trace / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht.le (by norm_num)) hCab_abs (abs_nonneg _) (by positivity)
      dsimp only [D0]; linarith
    have h2 : -(D0 / 4) ≤ -(2 * t * C b a) := by linarith [(abs_le.mp h1).2]
    dsimp only [den, D0] at h2 ⊢
    nlinarith [sq_nonneg t]
  refine ⟨fun t ht => ⟨?_, ?_⟩, ?_⟩
  · have hden_ne : den t ≠ 0 := (lt_of_lt_of_le (by positivity) (hden_pos t ht)).ne'
    have hnum : HasDerivAt (fun s => C b a - s * C a a) (-C a a) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * C a a) (C a a) t := by simpa using (hasDerivAt_id t).mul_const (C a a)
      convert (hasDerivAt_const t (C b a)).sub h1 using 1; ring
    have hden_d : HasDerivAt den (-2 * C b a + 2 * t * C a a) t := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * s * C b a) (2 * C b a) t := by
        have := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (C b a)
        simpa [mul_assoc] using this
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * C a a) (2 * t * C a a) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).mul_const (C a a)
      have h3 := ((hasDerivAt_const t (α ^ 2 + C.trace)).sub h1).add h2
      convert h3 using 1; ring
    rw [show f = fun s => (C b a - s * C a a) / den s from funext hf_eq]
    exact hnum.div hden_d hden_ne
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hden_ge : (3 / 4 : ℝ) * D0 ≤ den t := hden_pos t (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact ht)
    have hden_pos' : 0 < den t := lt_of_lt_of_le (by positivity) hden_ge
    have hden_le : den t ≤ 2 * D0 := by
      have h1 : |2 * t * C b a| ≤ D0 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : 2 * |t| * |C b a| ≤ 2 * (1 / 4) * (C.trace / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.le (by norm_num)) hCab_abs (abs_nonneg _) (by positivity)
        dsimp only [D0]; linarith
      have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith [(abs_le.mp ht.le).1, (abs_le.mp ht.le).2]
      dsimp only [den, D0] at h1 ⊢
      nlinarith [(abs_le.mp h1).1]
    have hnum_abs : |C b a - t * C a a| ≤ D0 := by
      have h1 : |t * C a a| ≤ D0 / 4 := by
        rw [abs_mul, abs_of_nonneg hCaa_nn]
        have h2 : |t| * C a a ≤ (1 / 4) * D0 := mul_le_mul ht.le (by dsimp only [D0]; linarith) hCaa_nn (by norm_num)
        linarith
      exact le_trans (abs_sub _ _) (by dsimp only [D0] at h1 ⊢; linarith)
    have hden'_abs : |-2 * C b a + 2 * t * C a a| ≤ (3 / 2 : ℝ) * D0 := by
      have h1 : |-2 * C b a| ≤ D0 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [D0]; linarith
      have h2 : |2 * t * C a a| ≤ D0 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hCaa_nn]
        have h3 : 2 * |t| * C a a ≤ 2 * (1 / 4) * D0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.le (by norm_num)) (by dsimp only [D0]; linarith) hCaa_nn (by norm_num)
        linarith
      exact le_trans (abs_add_le _ _) (by linarith)
    have htop : |(-C a a) * den t - (C b a - t * C a a) * (-2 * C b a + 2 * t * C a a)| ≤ 4 * D0 ^ 2 := by
      have h1 : |(-C a a) * den t| ≤ 2 * D0 ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_nonneg hCaa_nn, abs_of_pos hden_pos']
        have h2 : C a a * den t ≤ D0 * (2 * D0) :=
          mul_le_mul (by dsimp only [D0]; linarith) hden_le hden_pos'.le hD0_pos.le
        linarith
      have h2 : |(C b a - t * C a a) * (-2 * C b a + 2 * t * C a a)| ≤ (3 / 2 : ℝ) * D0 ^ 2 := by
        rw [abs_mul]
        have h3 := mul_le_mul hnum_abs hden'_abs (abs_nonneg _) hD0_pos.le
        linarith
      exact le_trans (abs_sub _ _) (by nlinarith)
    dsimp only [f']
    rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos'), div_le_iff₀ (sq_pos_of_pos hden_pos')]
    have hden2 : (9 / 16 : ℝ) * D0 ^ 2 ≤ (den t) ^ 2 := by nlinarith
    nlinarith
  · dsimp only [f', den]
    have hD0_ne : α ^ 2 + C.trace ≠ 0 := hD0_pos.ne'
    field_simp [hD0_ne]
    ring

/-! ### 2. Fixed-`(μ, T)` Disjoint-Block Shear Score RHS Bound -/

set_option maxHeartbeats 1200000 in
/-- **Fixed-`(μ, T)` disjoint-block shear score RHS bound** (Appendix C):
For fixed `(μ, T)` (`Tmat := unitLTMat T`), disjoint blocks `A, B ⊆ Fin d`, `L ≥ 640`,
`0 < ε ≤ 1`, `0 < α`, `r_exp = 32 log L / L`, `τ = L⁻⁴`, and a good-seed family `G` with
`ρ_R.real (G D D')ᶜ ≤ bad_prob` and covariance sensitivity `|vᵀ (V - V') v| ≤ (160 ε / L) vᵀ V' v`:
`∑ a ∈ A, ∑ b ∈ B, ∫ Z, (∫ r, wS Z r * HS Z r b a ∂ρ_R) * (∑ i, Z i b * Z i a) ∂μ0 ≤ n * (12 * r_exp * ε * √((qA + τ) * (qB + τ)) + 2 * √(|A| * |B|) * bad_prob)`. -/
lemma fixed_p_block_shear_rhs_le {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (A B : Finset (Fin d)) (hdisj : Disjoint A B)
    {α ε L bad_prob : ℝ} (hα_pos : 0 < α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hL : 640 ≤ L) (hbad_nn : 0 ≤ bad_prob)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_p : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      p_fn D r ≤ Real.exp (2 * ε) * p_fn D' r ∧ p_fn D' r ≤ Real.exp (2 * ε) * p_fn D r)
    (hG_V : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      ∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤
        (160 * ε / L) * dot v ((V_fn D' r).mulVec v))
    (μ : Vec d) (T : LTIdx d → ℝ) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let Tmat := unitLTMat T
    let r_exp : ℝ := 32 * Real.log L / L
    let τ : ℝ := L ^ (-4 : ℝ)
    let wS : (Fin n → Vec d) → R → ℝ := fun Z r => powWeight L (p_fn (affineDataset Tmat μ Z) r)
    let CS : (Fin n → Vec d) → R → Mat d := fun Z r =>
      Tmat⁻¹ * V_fn (affineDataset Tmat μ Z) r * Matrix.transpose Tmat⁻¹
    let HS : (Fin n → Vec d) → R → Mat d := fun Z r => (α ^ 2 + (CS Z r).trace)⁻¹ • CS Z r
    let qA : ℝ := ∫ Z, ∫ r, wS Z r * blockTrace A (HS Z r) ∂ρ_R ∂μ0
    let qB : ℝ := ∫ Z, ∫ r, wS Z r * blockTrace B (HS Z r) ∂ρ_R ∂μ0
    (∑ a ∈ A, ∑ b ∈ B, ∫ Z, (∫ r, wS Z r * HS Z r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) ≤
      (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((qA + τ) * (qB + τ)) +
        2 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * bad_prob) := by
  intro μ0 Tmat r_exp τ wS CS HS qA qB
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos (-4 : ℝ)
  have hr_pos : 0 < r_exp := (powWeight_exp_bounds hL).1
  have hηV_le : 160 * ε / L ≤ 1 / 4 := by rw [div_le_iff₀ hL_pos]; linarith
  have hηV_le_rε : 160 * ε / L ≤ r_exp * ε := by
    have hlog5 : (5 : ℝ) ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hL_pos]
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 5 = Real.exp ((5 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 5 := Real.exp_nat_mul 1 5
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he 5
        _ ≤ L := by linarith
    dsimp only [r_exp]
    rw [show 32 * Real.log L / L * ε = (32 * Real.log L * ε) / L by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hL_pos.le
  haveI : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  -- PSD & basic bounds on CS and HS
  have hCS_psd : ∀ Z r, (CS Z r).PosSemidef := fun Z r => by
    dsimp only [CS]
    have h1 := (hV_psd (affineDataset Tmat μ Z) r).mul_mul_conjTranspose_same Tmat⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hHS_psd : ∀ Z r, (HS Z r).PosSemidef := fun Z r =>
    (hCS_psd Z r).smul (inv_nonneg.mpr (by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)]))
  have htrHS_le1 : ∀ Z r, (HS Z r).trace ≤ 1 := fun Z r => by
    dsimp only [HS]
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div, div_le_one (by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)])]
    linarith
  have hHS_entry_le1 : ∀ Z r j k, |HS Z r j k| ≤ 1 := fun Z r j k =>
    psd_entry_abs_le_one_of_trace_le_one (hHS_psd Z r) (htrHS_le1 Z r) j k
  have hwS_le1 : ∀ Z r, wS Z r ≤ 1 := fun Z r => by
    linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2]
  -- Measurability
  have hm_aff : Measurable (affineDataset (n := n) Tmat μ) :=
    measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
  have hwS_meas : Measurable (fun q : (Fin n → Vec d) × R => wS q.1 q.2) :=
    (measurable_powWeight L).comp (hp_meas.comp ((hm_aff.comp measurable_fst).prodMk measurable_snd))
  have hCS_meas : ∀ j k : Fin d, Measurable (fun q : (Fin n → Vec d) × R => CS q.1 q.2 j k) := fun j k => by
    dsimp only [CS]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun l _ =>
      (Finset.measurable_sum Finset.univ fun s _ =>
        measurable_const.mul ((hV_meas s l).comp ((hm_aff.comp measurable_fst).prodMk measurable_snd))).mul measurable_const
  have htrCS_meas : Measurable (fun q : (Fin n → Vec d) × R => (CS q.1 q.2).trace) :=
    Finset.measurable_sum Finset.univ fun k _ => hCS_meas k k
  have hHS_meas : ∀ j k : Fin d, Measurable (fun q : (Fin n → Vec d) × R => HS q.1 q.2 j k) := fun j k => by
    dsimp only [HS]; simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_const.add htrCS_meas).inv).mul (hCS_meas j k)
  let K : (Fin n → Vec d) → R → Mat d := fun Z r => wS Z r • HS Z r
  let Kbar : (Fin n → Vec d) → Mat d := fun Z j k => ∫ r, K Z r j k ∂ρ_R
  have hK_meas : ∀ j k, Measurable (fun q : (Fin n → Vec d) × R => K q.1 q.2 j k) := fun j k =>
    hwS_meas.mul (hHS_meas j k)
  have hK_bdd : ∀ Z r j k, |K Z r j k| ≤ 1 := fun Z r j k => by
    dsimp only [K]; simp only [Matrix.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
    calc wS Z r * |HS Z r j k| ≤ 1 * 1 := mul_le_mul (hwS_le1 Z r) (hHS_entry_le1 Z r j k) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hKbar_meas : ∀ j k, Measurable (fun Z => Kbar Z j k) := fun j k =>
    measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R => K q.1 q.2 j k) (ν := ρ_R) (hK_meas j k)
  have hKbar_bdd : ∀ Z j k, |Kbar Z j k| ≤ 1 := fun Z j k => by
    calc |∫ r, K Z r j k ∂ρ_R| ≤ ∫ r, |K Z r j k| ∂ρ_R := abs_integral_le_integral_abs
      _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
          (measurable_snd_fix (hK_meas j k) Z).aestronglyMeasurable 1
          (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hK_bdd Z r j k)).abs
          (integrable_const 1) (fun r => hK_bdd Z r j k)
      _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  -- Helper: integrability of Z i b * Z i a under μ0
  have hint_prod_coord : ∀ (i : Fin n) (b a : Fin d), Integrable (fun Z : Fin n → Vec d => Z i b * Z i a) μ0 := fun i b a => by
    have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
      dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
    have hsq_int : Integrable (fun x : Vec d => x b * x a) (stdGaussian d) := by
      have hm : Measurable (fun x : Vec d => x b * x a) := (measurable_pi_apply b).mul (measurable_pi_apply a)
      refine ((stdGaussian_integrable_sq b).add (stdGaussian_integrable_sq a)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      have h1 := abs_mul (x b) (x a); have h2 := sq_abs (x b); have h3 := sq_abs (x a)
      have h4 : 2 * |x b| * |x a| ≤ |x b| ^ 2 + |x a| ^ 2 := by nlinarith [sq_nonneg (|x b| - |x a|)]
      have h5 : |x b * x a| ≤ (x b) ^ 2 + (x a) ^ 2 := by nlinarith [abs_nonneg (x b), abs_nonneg (x a)]
      simpa [Real.norm_of_nonneg (add_nonneg (sq_nonneg (x b)) (sq_nonneg (x a)))] using h5
    exact hmp_i.integrable_comp_of_integrable hsq_int
  -- Step 1: Swap sums to ∑ i : Fin n, ∫ Z, dot (blockVec B (Z i)) ((Kbar Z).mulVec (blockVec A (Z i))) ∂μ0
  have hlhs_eq : (∑ a ∈ A, ∑ b ∈ B, ∫ Z, (∫ r, wS Z r * HS Z r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) =
      ∑ i : Fin n, ∫ Z, dot (blockVec B (Z i)) ((Kbar Z).mulVec (blockVec A (Z i))) ∂μ0 := by
    have h1 : ∀ a ∈ A, ∀ b ∈ B, (∫ Z, (∫ r, wS Z r * HS Z r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) =
        ∑ i : Fin n, ∫ Z, Kbar Z b a * (Z i b * Z i a) ∂μ0 := fun a _ b _ => by
      have heq : ∀ Z, (∫ r, wS Z r * HS Z r b a ∂ρ_R) = Kbar Z b a := fun Z => rfl
      simp_rw [heq, Finset.mul_sum]
      refine integral_finset_sum' Finset.univ fun i _ => ?_
      refine ((hint_prod_coord i b a).abs).mono'
        (Measurable.mul (f := fun Z : Fin n → Vec d => Kbar Z b a) (g := fun Z : Fin n → Vec d => Z i b * Z i a)
          (hKbar_meas b a)
          (Measurable.mul (f := fun Z : Fin n → Vec d => Z i b) (g := fun Z : Fin n → Vec d => Z i a)
            ((measurable_pi_apply b).comp (measurable_pi_apply i))
            ((measurable_pi_apply a).comp (measurable_pi_apply i)))).aestronglyMeasurable
        (ae_of_all _ fun Z => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hKbar_bdd Z b a))
    calc ∑ a ∈ A, ∑ b ∈ B, ∫ Z, (∫ r, wS Z r * HS Z r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0
        = ∑ a ∈ A, ∑ b ∈ B, ∑ i : Fin n, ∫ Z, Kbar Z b a * (Z i b * Z i a) ∂μ0 :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb
      _ = ∑ a ∈ A, ∑ i : Fin n, ∑ b ∈ B, ∫ Z, Kbar Z b a * (Z i b * Z i a) ∂μ0 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a ∈ A, ∑ b ∈ B, ∫ Z, Kbar Z b a * (Z i b * Z i a) ∂μ0 := Finset.sum_comm
      _ = ∑ i : Fin n, ∫ Z, dot (blockVec B (Z i)) ((Kbar Z).mulVec (blockVec A (Z i))) ∂μ0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hint_ba : ∀ a ∈ A, ∀ b ∈ B, Integrable (fun Z => Kbar Z b a * (Z i b * Z i a)) μ0 := fun a _ b _ =>
            ((hint_prod_coord i b a).abs).mono'
              (Measurable.mul (f := fun Z : Fin n → Vec d => Kbar Z b a) (g := fun Z : Fin n → Vec d => Z i b * Z i a)
                (hKbar_meas b a)
                (Measurable.mul (f := fun Z : Fin n → Vec d => Z i b) (g := fun Z : Fin n → Vec d => Z i a)
                  ((measurable_pi_apply b).comp (measurable_pi_apply i))
                  ((measurable_pi_apply a).comp (measurable_pi_apply i)))).aestronglyMeasurable
              (ae_of_all _ fun Z => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hKbar_bdd Z b a))
          have hsum_in : (∑ a ∈ A, ∑ b ∈ B, ∫ Z, Kbar Z b a * (Z i b * Z i a) ∂μ0) =
              ∫ Z, ∑ a ∈ A, ∑ b ∈ B, Kbar Z b a * (Z i b * Z i a) ∂μ0 := by
            rw [Finset.sum_congr rfl fun a ha => (integral_finset_sum' B (fun b hb => hint_ba a ha b hb)).symm]
            rw [← integral_finset_sum' A (fun a ha => integrable_finset_sum' B (fun b hb => hint_ba a ha b hb))]
          rw [hsum_in]
          refine integral_congr_ae (ae_of_all _ fun Z => ?_)
          exact (dot_blockVec_mulVec_blockVec A B (Kbar Z) (Z i) (Z i)).symm
  rw [hlhs_eq]
  -- Step 2: Pointwise good-seed and bad-seed bounds on |dot (blockVec B z) ((K Z r - K Z' r).mulVec (blockVec A z))|
  have hgood_pt : ∀ Z Z' r z, Neighboring (affineDataset Tmat μ Z) (affineDataset Tmat μ Z') →
      r ∈ G (affineDataset Tmat μ Z) (affineDataset Tmat μ Z') →
      |dot (blockVec B z) ((K Z r - K Z' r).mulVec (blockVec A z))| ≤
        12 * r_exp * ε * (wS Z' r + τ) *
          Real.sqrt (dot (blockVec B z) ((HS Z' r).mulVec (blockVec B z)) *
            dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z))) := by
    intro Z Z' r z hnb hrG
    by_cases hmax : 0 < max (wS Z r) (wS Z' r)
    · have hp_gt : Real.exp (-L / 8) < max (p_fn (affineDataset Tmat μ Z) r) (p_fn (affineDataset Tmat μ Z') r) := by
        rcases lt_max_iff.mp hmax with h1 | h2
        · exact lt_of_lt_of_le ((powWeight_pos_iff hL).mp h1) (le_max_left _ _)
        · exact lt_of_lt_of_le ((powWeight_pos_iff hL).mp h2) (le_max_right _ _)
      have hp_ind := hG_p _ _ hnb r hrG hp_gt
      have hV_sens := hG_V _ _ hnb r hrG hp_gt
      have hCS_sens : ∀ v : Vec d, |dot v ((CS Z r - CS Z' r).mulVec v)| ≤
          (160 * ε / L) * dot v ((CS Z' r).mulVec v) := fun v => by
        let u := (Matrix.transpose Tmat⁻¹).mulVec v
        have h1 : dot v ((CS Z r - CS Z' r).mulVec v) =
            dot u ((V_fn (affineDataset Tmat μ Z) r - V_fn (affineDataset Tmat μ Z') r).mulVec u) := by
          dsimp only [CS, u]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
              dot_mulVec_eq_dot_transpose_mulVec, ← Matrix.mulVec_mulVec]
        have h2 : dot v ((CS Z' r).mulVec v) = dot u ((V_fn (affineDataset Tmat μ Z') r).mulVec u) := by
          dsimp only [CS, u]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_eq_dot_transpose_mulVec, ← Matrix.mulVec_mulVec]
        rw [h1, h2]; exact hV_sens u
      have htr_diff : |(CS Z r).trace - (CS Z' r).trace| ≤ (160 * ε / L) * (CS Z' r).trace := by
        have h1 : (CS Z r).trace - (CS Z' r).trace = ∑ k : Fin d, dot (stdBasis k) ((CS Z r - CS Z' r).mulVec (stdBasis k)) := by
          simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp [dot, stdBasis, Matrix.mulVec, dotProduct]
        have h2 : (CS Z' r).trace = ∑ k : Fin d, dot (stdBasis k) ((CS Z' r).mulVec (stdBasis k)) := by
          simp only [Matrix.trace, Matrix.diag]
          refine Finset.sum_congr rfl fun k _ => by simp [dot, stdBasis, Matrix.mulVec, dotProduct]
        rw [h1, h2, Finset.mul_sum]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => hCS_sens (stdBasis k))
      have hD_pos : 0 < α ^ 2 + (CS Z r).trace := by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)]
      have hD'_pos : 0 < α ^ 2 + (CS Z' r).trace := by linarith [hα2, psd_trace_nonneg (hCS_psd Z' r)]
      have hD_ge : (3 / 4 : ℝ) * (α ^ 2 + (CS Z' r).trace) ≤ α ^ 2 + (CS Z r).trace := by
        have h1 := (abs_le.mp htr_diff).1
        nlinarith [psd_trace_nonneg (hCS_psd Z' r)]
      have hHS_sens : ∀ v : Vec d, |dot v ((HS Z r - HS Z' r).mulVec v)| ≤
          (8 / 3 : ℝ) * (160 * ε / L) * dot v ((HS Z' r).mulVec v) := fun v => by
        set D := α ^ 2 + (CS Z r).trace
        set D' := α ^ 2 + (CS Z' r).trace
        have hq_nn : 0 ≤ dot v ((CS Z' r).mulVec v) := by
          simpa [dot, dotProduct, star_trivial] using (hCS_psd Z' r).dotProduct_mulVec_nonneg v
        have hrew : dot v ((HS Z r - HS Z' r).mulVec v) =
            (dot v ((CS Z r - CS Z' r).mulVec v) + dot v ((CS Z' r).mulVec v) * ((CS Z' r).trace - (CS Z r).trace) / D') / D := by
          have hD_ne : α ^ 2 + (CS Z r).trace ≠ 0 := hD_pos.ne'
          have hD'_ne : α ^ 2 + (CS Z' r).trace ≠ 0 := hD'_pos.ne'
          dsimp only [HS, D, D']
          rw [Matrix.sub_mulVec, dot_sub_right, Matrix.smul_mulVec, Matrix.smul_mulVec,
              dot_smul_right, dot_smul_right, Matrix.sub_mulVec, dot_sub_right]
          field_simp [hD_ne, hD'_ne]; ring
        rw [hrew, abs_div, abs_of_pos hD_pos]
        have hnum : |dot v ((CS Z r - CS Z' r).mulVec v) + dot v ((CS Z' r).mulVec v) * ((CS Z' r).trace - (CS Z r).trace) / D'| ≤
            2 * (160 * ε / L) * dot v ((CS Z' r).mulVec v) := by
          have h1 := hCS_sens v
          have h2 : |dot v ((CS Z' r).mulVec v) * ((CS Z' r).trace - (CS Z r).trace) / D'| ≤
              (160 * ε / L) * dot v ((CS Z' r).mulVec v) := by
            rw [abs_div, abs_of_pos hD'_pos, abs_mul, abs_of_nonneg hq_nn, abs_sub_comm]
            have htr_le_D' : (CS Z' r).trace / D' ≤ 1 := by
              rw [div_le_one hD'_pos]; dsimp only [D']; linarith
            calc dot v ((CS Z' r).mulVec v) * |(CS Z r).trace - (CS Z' r).trace| / D'
                ≤ dot v ((CS Z' r).mulVec v) * ((160 * ε / L) * (CS Z' r).trace) / D' :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr_diff hq_nn) hD'_pos.le
              _ = (160 * ε / L) * dot v ((CS Z' r).mulVec v) * ((CS Z' r).trace / D') := by ring
              _ ≤ (160 * ε / L) * dot v ((CS Z' r).mulVec v) * 1 :=
                  mul_le_mul_of_nonneg_left htr_le_D' (by positivity)
              _ = _ := mul_one _
          exact le_trans (abs_add_le _ _) (by linarith)
        have hqHS : dot v ((HS Z' r).mulVec v) = dot v ((CS Z' r).mulVec v) / D' := by
          dsimp only [HS, D']; rw [Matrix.smul_mulVec, dot_smul_right, inv_mul_eq_div]
        rw [hqHS]
        calc _ ≤ (2 * (160 * ε / L) * dot v ((CS Z' r).mulVec v)) / D :=
              div_le_div_of_nonneg_right hnum hD_pos.le
          _ ≤ (2 * (160 * ε / L) * dot v ((CS Z' r).mulVec v)) / ((3 / 4 : ℝ) * D') :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
          _ = (8 / 3 : ℝ) * (160 * ε / L) * (dot v ((CS Z' r).mulVec v) / D') := by ring
      have hp_pos_both : 0 < p_fn (affineDataset Tmat μ Z) r ∧ 0 < p_fn (affineDataset Tmat μ Z') r := by
        rcases lt_max_iff.mp hp_gt with h1 | h2
        · have hp1 : 0 < p_fn (affineDataset Tmat μ Z) r := lt_trans (Real.exp_pos _) h1
          have hp2 : 0 < p_fn (affineDataset Tmat μ Z') r := by
            by_contra hle; push Not at hle
            have h0 : p_fn (affineDataset Tmat μ Z') r = 0 := le_antisymm hle (hp_range _ r).1
            rw [h0, mul_zero] at hp_ind; linarith [hp_ind.1]
          exact ⟨hp1, hp2⟩
        · have hp2 : 0 < p_fn (affineDataset Tmat μ Z') r := lt_trans (Real.exp_pos _) h2
          have hp1 : 0 < p_fn (affineDataset Tmat μ Z) r := by
            by_contra hle; push Not at hle
            have h0 : p_fn (affineDataset Tmat μ Z) r = 0 := le_antisymm hle (hp_range _ r).1
            rw [h0, mul_zero] at hp_ind; linarith [hp_ind.2]
          exact ⟨hp1, hp2⟩
      have hlog_p : |Real.log (p_fn (affineDataset Tmat μ Z) r / p_fn (affineDataset Tmat μ Z') r)| ≤ 2 * ε := by
        rw [abs_le]
        constructor
        · have h1 : p_fn (affineDataset Tmat μ Z') r / p_fn (affineDataset Tmat μ Z) r ≤ Real.exp (2 * ε) :=
            (div_le_iff₀ hp_pos_both.1).mpr hp_ind.2
          have h2 := Real.log_le_log (div_pos hp_pos_both.2 hp_pos_both.1) h1
          rw [Real.log_exp, Real.log_div hp_pos_both.2.ne' hp_pos_both.1.ne'] at h2
          rw [Real.log_div hp_pos_both.1.ne' hp_pos_both.2.ne']; linarith
        · have h1 : p_fn (affineDataset Tmat μ Z) r / p_fn (affineDataset Tmat μ Z') r ≤ Real.exp (2 * ε) :=
            (div_le_iff₀ hp_pos_both.2).mpr hp_ind.1
          have h2 := Real.log_le_log (div_pos hp_pos_both.1 hp_pos_both.2) h1
          rwa [Real.log_exp] at h2
      have hw_sens := powWeight_sens hL hε_pos hε_le hp_pos_both.1 hp_pos_both.2 hlog_p
      have hK_quad : ∀ v : Vec d, |dot v ((K Z r - K Z' r).mulVec v)| ≤
          (12 * r_exp * ε * (wS Z' r + τ)) * dot v ((HS Z' r).mulVec v) := fun v => by
        have hq_nn : 0 ≤ dot v ((HS Z' r).mulVec v) := by
          simpa [dot, dotProduct, star_trivial] using (hHS_psd Z' r).dotProduct_mulVec_nonneg v
        have hsplit : K Z r - K Z' r = wS Z r • (HS Z r - HS Z' r) + (wS Z r - wS Z' r) • HS Z' r := by
          dsimp only [K]; rw [smul_sub, sub_smul]; abel
        rw [hsplit, Matrix.add_mulVec, dot_add_right, Matrix.smul_mulVec, Matrix.smul_mulVec,
            dot_smul_right, dot_smul_right]
        have h1 : |wS Z r * dot v ((HS Z r - HS Z' r).mulVec v)| ≤
            8 * r_exp * ε * (wS Z' r + τ) * dot v ((HS Z' r).mulVec v) := by
          rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
          calc wS Z r * |dot v ((HS Z r - HS Z' r).mulVec v)|
              ≤ (3 * (wS Z' r + τ)) * ((8 / 3 : ℝ) * (160 * ε / L) * dot v ((HS Z' r).mulVec v)) :=
                mul_le_mul hw_sens.2 (hHS_sens v) (abs_nonneg _) (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)])
            _ = 8 * (160 * ε / L) * (wS Z' r + τ) * dot v ((HS Z' r).mulVec v) := by ring
            _ ≤ 8 * (r_exp * ε) * (wS Z' r + τ) * dot v ((HS Z' r).mulVec v) := by
                have hnn : 0 ≤ (wS Z' r + τ) * dot v ((HS Z' r).mulVec v) :=
                  mul_nonneg (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]) hq_nn
                nlinarith
            _ = _ := by ring
        have h2 : |(wS Z r - wS Z' r) * dot v ((HS Z' r).mulVec v)| ≤
            4 * r_exp * ε * (wS Z' r + τ) * dot v ((HS Z' r).mulVec v) := by
          rw [abs_mul, abs_of_nonneg hq_nn]
          exact mul_le_mul_of_nonneg_right hw_sens.1 hq_nn
        exact le_trans (abs_add_le _ _) (by linarith)
      have hK_sym : Matrix.transpose (K Z r - K Z' r) = K Z r - K Z' r := by
        have h1 := ((hHS_psd Z r).smul (powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r))).isHermitian.eq
        have h2 := ((hHS_psd Z' r).smul (powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r))).isHermitian.eq
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
        dsimp only [K]; rw [Matrix.transpose_sub, h1, h2]
      exact psd_polarization (hHS_psd Z' r) hK_sym
        (by have := powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r); positivity)
        hK_quad (blockVec B z) (blockVec A z)
    · push Not at hmax
      have hw1 : wS Z r = 0 := le_antisymm (le_trans (le_max_left _ _) hmax) (powWeight_nonneg L _)
      have hw2 : wS Z' r = 0 := le_antisymm (le_trans (le_max_right _ _) hmax) (powWeight_nonneg L _)
      have hK0 : K Z r - K Z' r = 0 := by dsimp only [K]; simp [hw1, hw2]
      rw [hK0, Matrix.zero_mulVec]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
      have : 0 ≤ wS Z' r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]
      positivity
  have hbad_pt : ∀ Z Z' r z,
      |dot (blockVec B z) ((K Z r - K Z' r).mulVec (blockVec A z))| ≤
        2 * Real.sqrt (blockNormSq B z * blockNormSq A z) := fun Z Z' r z => by
    have hK_le_I : ∀ Z0, |dot (blockVec B z) ((K Z0 r).mulVec (blockVec A z))| ≤
        Real.sqrt (blockNormSq B z * blockNormSq A z) := fun Z0 => by
      have hquad : ∀ v : Vec d, |dot v ((K Z0 r).mulVec v)| ≤ 1 * dot v ((1 : Mat d).mulVec v) := fun v => by
        have hK_psd : (K Z0 r).PosSemidef := (hHS_psd Z0 r).smul (powWeight_nonneg L _)
        have hnn : 0 ≤ dot v ((K Z0 r).mulVec v) := by
          simpa [dot, dotProduct, star_trivial] using hK_psd.dotProduct_mulVec_nonneg v
        rw [abs_of_nonneg hnn, one_mul, Matrix.one_mulVec, dot_self]
        dsimp only [K]; rw [Matrix.smul_mulVec, dot_smul_right]
        -- vᵀ (HS v) ≤ tr(HS) * ‖v‖² ≤ ‖v‖²
        have hHS_le : dot v ((HS Z0 r).mulVec v) ≤ euclidNormSq v := by
          have hcs : dot v ((HS Z0 r).mulVec v) ≤ (HS Z0 r).trace * euclidNormSq v := by
            have hsum : dot v ((HS Z0 r).mulVec v) = ∑ j : Fin d, ∑ k : Fin d, v j * HS Z0 r j k * v k := by
              simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
            rw [hsum]
            calc ∑ j : Fin d, ∑ k : Fin d, v j * HS Z0 r j k * v k
                ≤ ∑ j : Fin d, ∑ k : Fin d, |v j| * Real.sqrt (HS Z0 r j j) * (|v k| * Real.sqrt (HS Z0 r k k)) := by
                  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
                  have hsq := psd_entry_sq_le (hHS_psd Z0 r) j k
                  have hjk : |HS Z0 r j k| ≤ Real.sqrt (HS Z0 r j j) * Real.sqrt (HS Z0 r k k) := by
                    rw [← Real.sqrt_mul (psd_diag_nonneg (hHS_psd Z0 r) j), ← Real.sqrt_sq_eq_abs]
                    exact Real.sqrt_le_sqrt hsq
                  calc v j * HS Z0 r j k * v k ≤ |v j * HS Z0 r j k * v k| := le_abs_self _
                    _ = |v j| * |HS Z0 r j k| * |v k| := by rw [abs_mul, abs_mul]
                    _ ≤ |v j| * (Real.sqrt (HS Z0 r j j) * Real.sqrt (HS Z0 r k k)) * |v k| :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjk (abs_nonneg _)) (abs_nonneg _)
                    _ = _ := by ring
              _ = (∑ j : Fin d, |v j| * Real.sqrt (HS Z0 r j j)) ^ 2 := by
                  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
              _ ≤ (∑ j : Fin d, (|v j|) ^ 2) * (∑ j : Fin d, (Real.sqrt (HS Z0 r j j)) ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
              _ = euclidNormSq v * (HS Z0 r).trace := by
                  simp_rw [sq_abs, Real.sq_sqrt (psd_diag_nonneg (hHS_psd Z0 r) _)]; rfl
              _ = (HS Z0 r).trace * euclidNormSq v := mul_comm _ _
          exact le_trans hcs (mul_le_of_le_one_left (euclidNormSq_nonneg v) (htrHS_le1 Z0 r))
        calc wS Z0 r * dot v ((HS Z0 r).mulVec v) ≤ 1 * euclidNormSq v :=
              mul_le_mul (hwS_le1 Z0 r) hHS_le (by simpa [dot, dotProduct, star_trivial] using (hHS_psd Z0 r).dotProduct_mulVec_nonneg v) zero_le_one
          _ = euclidNormSq v := one_mul _
      have hK_sym : Matrix.transpose (K Z0 r) = K Z0 r := by
        have h1 := ((hHS_psd Z0 r).smul (powWeight_nonneg L (p_fn (affineDataset Tmat μ Z0) r))).isHermitian.eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
      have hpol := psd_polarization Matrix.PosSemidef.one hK_sym zero_le_one hquad (blockVec B z) (blockVec A z)
      rw [one_mul, Matrix.one_mulVec, Matrix.one_mulVec, dot_self, dot_self,
          ← blockNormSq_eq_euclidNormSq_blockVec, ← blockNormSq_eq_euclidNormSq_blockVec] at hpol
      exact hpol
    rw [Matrix.sub_mulVec, dot_sub_right]
    exact le_trans (abs_sub _ _) (by linarith [hK_le_I Z, hK_le_I Z'])
  -- Step 3: Good-seed expectation bound
  let Φ_good : (Fin n → Vec d) × Vec d → ℝ := fun p =>
    ∫ r, (wS p.1 r + τ) *
      Real.sqrt (dot (blockVec B p.2) ((HS p.1 r).mulVec (blockVec B p.2)) *
        dot (blockVec A p.2) ((HS p.1 r).mulVec (blockVec A p.2))) ∂ρ_R
  have hΦ_inner_meas : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
      (wS q.1.1 q.2 + τ) *
        Real.sqrt (dot (blockVec B q.1.2) ((HS q.1.1 q.2).mulVec (blockVec B q.1.2)) *
          dot (blockVec A q.1.2) ((HS q.1.1 q.2).mulVec (blockVec A q.1.2)))) := by
    have hm_w : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => wS q.1.1 q.2 + τ) :=
      (hwS_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add measurable_const
    have hm_bvec : ∀ (S : Finset (Fin d)) (k : Fin d),
        Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => blockVec S q.1.2 k) := fun S k => by
      dsimp only [blockVec]; split_ifs
      · exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
      · exact measurable_const
    have hm_quad : ∀ S : Finset (Fin d),
        Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => dot (blockVec S q.1.2) ((HS q.1.1 q.2).mulVec (blockVec S q.1.2))) := fun S => by
      simp only [dot, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ =>
        (hm_bvec S j).mul (Finset.measurable_sum Finset.univ fun k _ =>
          ((hHS_meas j k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hm_bvec S k))
    exact hm_w.mul (Real.continuous_sqrt.measurable.comp ((hm_quad B).mul (hm_quad A)))
  have hΦ_inner_le : ∀ Z x r,
      |(wS Z r + τ) * Real.sqrt (dot (blockVec B x) ((HS Z r).mulVec (blockVec B x)) *
        dot (blockVec A x) ((HS Z r).mulVec (blockVec A x)))| ≤
      2 * euclidNormSq x := fun Z x r => by
    have hnn_w : 0 ≤ wS Z r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)]
    have hw_le2 : wS Z r + τ ≤ 2 := by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2]
    rw [abs_of_nonneg (mul_nonneg hnn_w (Real.sqrt_nonneg _))]
    have hq_le : ∀ S : Finset (Fin d), dot (blockVec S x) ((HS Z r).mulVec (blockVec S x)) ≤ euclidNormSq x := fun S => by
      have h1 : dot (blockVec S x) ((HS Z r).mulVec (blockVec S x)) ≤ (HS Z r).trace * euclidNormSq (blockVec S x) := by
        have hsum : dot (blockVec S x) ((HS Z r).mulVec (blockVec S x)) =
            ∑ j : Fin d, ∑ k : Fin d, blockVec S x j * HS Z r j k * blockVec S x k := by
          simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hsum]
        calc _ ≤ ∑ j : Fin d, ∑ k : Fin d, |blockVec S x j| * Real.sqrt (HS Z r j j) * (|blockVec S x k| * Real.sqrt (HS Z r k k)) := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
              have hjk : |HS Z r j k| ≤ Real.sqrt (HS Z r j j) * Real.sqrt (HS Z r k k) := by
                rw [← Real.sqrt_mul (psd_diag_nonneg (hHS_psd Z r) j), ← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (psd_entry_sq_le (hHS_psd Z r) j k)
              calc blockVec S x j * HS Z r j k * blockVec S x k ≤ |blockVec S x j * HS Z r j k * blockVec S x k| := le_abs_self _
                _ = |blockVec S x j| * |HS Z r j k| * |blockVec S x k| := by rw [abs_mul, abs_mul]
                _ ≤ |blockVec S x j| * (Real.sqrt (HS Z r j j) * Real.sqrt (HS Z r k k)) * |blockVec S x k| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjk (abs_nonneg _)) (abs_nonneg _)
                _ = _ := by ring
          _ = (∑ j : Fin d, |blockVec S x j| * Real.sqrt (HS Z r j j)) ^ 2 := by
              rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
          _ ≤ (∑ j : Fin d, (|blockVec S x j|) ^ 2) * (∑ j : Fin d, (Real.sqrt (HS Z r j j)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = euclidNormSq (blockVec S x) * (HS Z r).trace := by
              simp_rw [sq_abs, Real.sq_sqrt (psd_diag_nonneg (hHS_psd Z r) _)]; rfl
          _ = (HS Z r).trace * euclidNormSq (blockVec S x) := mul_comm _ _
      calc dot (blockVec S x) ((HS Z r).mulVec (blockVec S x))
          ≤ 1 * euclidNormSq (blockVec S x) := le_trans h1 (mul_le_mul_of_nonneg_right (htrHS_le1 Z r) (euclidNormSq_nonneg _))
        _ = blockNormSq S x := by rw [one_mul, blockNormSq_eq_euclidNormSq_blockVec]
        _ ≤ euclidNormSq x := blockNormSq_le_euclidNormSq S x
    have hsqrt_le : Real.sqrt (dot (blockVec B x) ((HS Z r).mulVec (blockVec B x)) *
        dot (blockVec A x) ((HS Z r).mulVec (blockVec A x))) ≤ euclidNormSq x := by
      have hnnB : 0 ≤ dot (blockVec B x) ((HS Z r).mulVec (blockVec B x)) := by
        simpa [dot, dotProduct, star_trivial] using (hHS_psd Z r).dotProduct_mulVec_nonneg (blockVec B x)
      have hnnA : 0 ≤ dot (blockVec A x) ((HS Z r).mulVec (blockVec A x)) := by
        simpa [dot, dotProduct, star_trivial] using (hHS_psd Z r).dotProduct_mulVec_nonneg (blockVec A x)
      calc _ ≤ Real.sqrt (euclidNormSq x * euclidNormSq x) :=
            Real.sqrt_le_sqrt (mul_le_mul (hq_le B) (hq_le A) hnnA (euclidNormSq_nonneg x))
        _ = euclidNormSq x := Real.sqrt_mul_self (euclidNormSq_nonneg x)
    exact mul_le_mul hw_le2 hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
  have hint_nsq : Integrable (fun x : Vec d => euclidNormSq x) (stdGaussian d) :=
    integrable_finset_sum' Finset.univ fun k _ => stdGaussian_integrable_sq k
  have hΦ_meas : Measurable Φ_good :=
    measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
      (wS q.1.1 q.2 + τ) * Real.sqrt (dot (blockVec B q.1.2) ((HS q.1.1 q.2).mulVec (blockVec B q.1.2)) *
        dot (blockVec A q.1.2) ((HS q.1.1 q.2).mulVec (blockVec A q.1.2)))) (ν := ρ_R) hΦ_inner_meas
  have hΦ_int : Integrable Φ_good (μ0.prod (stdGaussian d)) := by
    refine ((hint_nsq.comp_snd μ0).const_mul 2).mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    calc |∫ r, (wS p.1 r + τ) * _ ∂ρ_R|
        ≤ ∫ r, |(wS p.1 r + τ) * _| ∂ρ_R := abs_integral_le_integral_abs
      _ ≤ ∫ _r, 2 * euclidNormSq p.2 ∂ρ_R := integral_mono
          (Integrable.of_bound (measurable_snd_fix hΦ_inner_meas p).aestronglyMeasurable (2 * euclidNormSq p.2)
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hΦ_inner_le p.1 p.2 r)).abs
          (integrable_const _) (fun r => hΦ_inner_le p.1 p.2 r)
      _ = 2 * euclidNormSq p.2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  -- Bound ∫ Φ_good ∂(μ0 × stdGaussian d) ≤ √((qA + τ) * (qB + τ))
  have hΦ_int_le : (∫ p, Φ_good p ∂(μ0.prod (stdGaussian d))) ≤ Real.sqrt ((qA + τ) * (qB + τ)) := by
    rw [integral_prod _ hΦ_int]
    have hinner_Z : ∀ Z, (∫ x, Φ_good (Z, x) ∂(stdGaussian d)) ≤
        ∫ r, (wS Z r + τ) * Real.sqrt (blockTrace A (HS Z r) * blockTrace B (HS Z r)) ∂ρ_R := fun Z => by
      have hint_xr : Integrable (fun q : Vec d × R =>
          (wS Z q.2 + τ) * Real.sqrt (dot (blockVec B q.1) ((HS Z q.2).mulVec (blockVec B q.1)) *
            dot (blockVec A q.1) ((HS Z q.2).mulVec (blockVec A q.1)))) ((stdGaussian d).prod ρ_R) := by
        have hm : Measurable (fun q : Vec d × R =>
            (wS Z q.2 + τ) * Real.sqrt (dot (blockVec B q.1) ((HS Z q.2).mulVec (blockVec B q.1)) *
              dot (blockVec A q.1) ((HS Z q.2).mulVec (blockVec A q.1)))) :=
          measurable_fix_fst_of_3 hΦ_inner_meas Z
        exact ((hint_nsq.comp_fst ρ_R).const_mul 2).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hΦ_inner_le Z q.1 q.2)
      rw [show (∫ x, Φ_good (Z, x) ∂(stdGaussian d)) = ∫ x, ∫ r, (wS Z r + τ) *
            Real.sqrt (dot (blockVec B x) ((HS Z r).mulVec (blockVec B x)) *
              dot (blockVec A x) ((HS Z r).mulVec (blockVec A x))) ∂ρ_R ∂(stdGaussian d) from rfl,
          integral_integral_swap hint_xr]
      refine integral_mono ?_ ?_ (fun r => ?_)
      · exact hint_xr.swap.integral_prod_left
      · have hm : Measurable (fun r => (wS Z r + τ) * Real.sqrt (blockTrace A (HS Z r) * blockTrace B (HS Z r))) :=
          ((measurable_snd_fix hwS_meas Z).add measurable_const).mul (Real.continuous_sqrt.measurable.comp
            ((Finset.measurable_sum A fun a _ => measurable_snd_fix (hHS_meas a a) Z).mul
              (Finset.measurable_sum B fun b _ => measurable_snd_fix (hHS_meas b b) Z)))
        refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun r => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)]) (Real.sqrt_nonneg _))]
        have h1 : blockTrace A (HS Z r) * blockTrace B (HS Z r) ≤ 1 :=
          mul_le_one₀ (le_trans (blockTrace_le_trace A (hHS_psd Z r)) (htrHS_le1 Z r))
            (blockTrace_nonneg B (hHS_psd Z r)) (le_trans (blockTrace_le_trace B (hHS_psd Z r)) (htrHS_le1 Z r))
        calc (wS Z r + τ) * Real.sqrt (blockTrace A (HS Z r) * blockTrace B (HS Z r))
            ≤ 2 * Real.sqrt 1 := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2])
              (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by norm_num)
          _ = 2 := by simp
      · rw [integral_const_mul, mul_comm (blockTrace A (HS Z r))]
        exact mul_le_mul_of_nonneg_left (stdGaussian_sqrt_disjoint_blockQuadForm_le hdisj (hHS_psd Z r))
          (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)])
    have hm_AB : Measurable (fun q : (Fin n → Vec d) × R =>
        (wS q.1 q.2 + τ) * Real.sqrt (blockTrace A (HS q.1 q.2) * blockTrace B (HS q.1 q.2))) :=
      (hwS_meas.add measurable_const).mul (Real.continuous_sqrt.measurable.comp
        ((Finset.measurable_sum A fun a _ => hHS_meas a a).mul (Finset.measurable_sum B fun b _ => hHS_meas b b)))
    have hint_AB : Integrable (fun q : (Fin n → Vec d) × R =>
        (wS q.1 q.2 + τ) * Real.sqrt (blockTrace A (HS q.1 q.2) * blockTrace B (HS q.1 q.2))) (μ0.prod ρ_R) := by
      refine Integrable.of_bound hm_AB.aestronglyMeasurable 2 (ae_of_all _ fun q => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2)]) (Real.sqrt_nonneg _))]
      have h1 : blockTrace A (HS q.1 q.2) * blockTrace B (HS q.1 q.2) ≤ 1 :=
        mul_le_one₀ (le_trans (blockTrace_le_trace A (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
          (blockTrace_nonneg B (hHS_psd q.1 q.2)) (le_trans (blockTrace_le_trace B (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
      calc _ ≤ 2 * Real.sqrt 1 := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2])
            (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by norm_num)
        _ = 2 := by simp
    have hstep1 : (∫ Z, ∫ x, Φ_good (Z, x) ∂(stdGaussian d) ∂μ0) ≤
        ∫ q : (Fin n → Vec d) × R, (wS q.1 q.2 + τ) * Real.sqrt (blockTrace A (HS q.1 q.2) * blockTrace B (HS q.1 q.2)) ∂(μ0.prod ρ_R) := by
      rw [integral_prod _ hint_AB]
      exact integral_mono hΦ_int.integral_prod_left hint_AB.integral_prod_left hinner_Z
    -- Apply integral_sqrt_mul_le on μ0.prod ρ_R to fA := wS * blockTrace A HS + τ and fB := wS * blockTrace B HS + τ!
    let fA : (Fin n → Vec d) × R → ℝ := fun q => wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ
    let fB : (Fin n → Vec d) × R → ℝ := fun q => wS q.1 q.2 * blockTrace B (HS q.1 q.2) + τ
    have hfA_int : Integrable fA (μ0.prod ρ_R) := by
      have hm : Measurable fA := (hwS_meas.mul (Finset.measurable_sum A fun a _ => hHS_meas a a)).add measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun q => ?_)
      rw [Real.norm_of_nonneg (by nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2), blockTrace_nonneg A (hHS_psd q.1 q.2)])]
      have h1 : wS q.1 q.2 * blockTrace A (HS q.1 q.2) ≤ wS q.1 q.2 :=
        mul_le_of_le_one_right (powWeight_nonneg L _) (le_trans (blockTrace_le_trace A (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
      linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2]
    have hfB_int : Integrable fB (μ0.prod ρ_R) := by
      have hm : Measurable fB := (hwS_meas.mul (Finset.measurable_sum B fun b _ => hHS_meas b b)).add measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun q => ?_)
      rw [Real.norm_of_nonneg (by nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2), blockTrace_nonneg B (hHS_psd q.1 q.2)])]
      have h1 : wS q.1 q.2 * blockTrace B (HS q.1 q.2) ≤ wS q.1 q.2 :=
        mul_le_of_le_one_right (powWeight_nonneg L _) (le_trans (blockTrace_le_trace B (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
      linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2]
    have hpt_le : ∀ q : (Fin n → Vec d) × R,
        (wS q.1 q.2 + τ) * Real.sqrt (blockTrace A (HS q.1 q.2) * blockTrace B (HS q.1 q.2)) ≤
        Real.sqrt (fA q * fB q) := fun q => by
      have hnn_w : 0 ≤ wS q.1 q.2 + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2)]
      rw [← Real.sqrt_sq hnn_w, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (wS q.1 q.2 + τ) * blockTrace A (HS q.1 q.2) ≤ fA q := by
        dsimp only [fA]; nlinarith [le_trans (blockTrace_le_trace A (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2)]
      have h2 : (wS q.1 q.2 + τ) * blockTrace B (HS q.1 q.2) ≤ fB q := by
        dsimp only [fB]; nlinarith [le_trans (blockTrace_le_trace B (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2)]
      calc (wS q.1 q.2 + τ) ^ 2 * (blockTrace A (HS q.1 q.2) * blockTrace B (HS q.1 q.2))
          = ((wS q.1 q.2 + τ) * blockTrace A (HS q.1 q.2)) * ((wS q.1 q.2 + τ) * blockTrace B (HS q.1 q.2)) := by ring
        _ ≤ fA q * fB q := mul_le_mul h1 h2
            (mul_nonneg hnn_w (blockTrace_nonneg B (hHS_psd q.1 q.2)))
            (by dsimp only [fA]; nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2), blockTrace_nonneg A (hHS_psd q.1 q.2)])
    have hIfA : (∫ q, fA q ∂(μ0.prod ρ_R)) = qA + τ := by
      have hwA_int : Integrable (fun q : (Fin n → Vec d) × R => wS q.1 q.2 * blockTrace A (HS q.1 q.2)) (μ0.prod ρ_R) := by
        have hm : Measurable (fun q : (Fin n → Vec d) × R => wS q.1 q.2 * blockTrace A (HS q.1 q.2)) :=
          hwS_meas.mul (Finset.measurable_sum A fun a _ => hHS_meas a a)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg A (hHS_psd q.1 q.2)))]
        exact mul_le_one₀ (hwS_le1 q.1 q.2) (blockTrace_nonneg A (hHS_psd q.1 q.2))
          (le_trans (blockTrace_le_trace A (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
      dsimp only [fA]; rw [integral_add hwA_int (integrable_const τ), integral_prod _ hwA_int,
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hIfB : (∫ q, fB q ∂(μ0.prod ρ_R)) = qB + τ := by
      have hwB_int : Integrable (fun q : (Fin n → Vec d) × R => wS q.1 q.2 * blockTrace B (HS q.1 q.2)) (μ0.prod ρ_R) := by
        have hm : Measurable (fun q : (Fin n → Vec d) × R => wS q.1 q.2 * blockTrace B (HS q.1 q.2)) :=
          hwS_meas.mul (Finset.measurable_sum B fun b _ => hHS_meas b b)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg B (hHS_psd q.1 q.2)))]
        exact mul_le_one₀ (hwS_le1 q.1 q.2) (blockTrace_nonneg B (hHS_psd q.1 q.2))
          (le_trans (blockTrace_le_trace B (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
      dsimp only [fB]; rw [integral_add hwB_int (integrable_const τ), integral_prod _ hwB_int,
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hqA_nn : 0 ≤ qA := integral_nonneg fun Z => integral_nonneg fun r =>
      mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg A (hHS_psd Z r))
    have hqB_nn : 0 ≤ qB := integral_nonneg fun Z => integral_nonneg fun r =>
      mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg B (hHS_psd Z r))
    have hsqrt_int : Integrable (fun q => Real.sqrt (fA q * fB q)) (μ0.prod ρ_R) := by
      have hm : Measurable (fun q => Real.sqrt (fA q * fB q)) :=
        Real.continuous_sqrt.measurable.comp
          (((hwS_meas.mul (Finset.measurable_sum A fun a _ => hHS_meas a a)).add measurable_const).mul
            ((hwS_meas.mul (Finset.measurable_sum B fun b _ => hHS_meas b b)).add measurable_const))
      refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun q => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : fA q ≤ 2 := by
        dsimp only [fA]
        have := mul_le_of_le_one_right (powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2))
          (le_trans (blockTrace_le_trace A (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
        linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2]
      have h2 : fB q ≤ 2 := by
        dsimp only [fB]
        have := mul_le_of_le_one_right (powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2))
          (le_trans (blockTrace_le_trace B (hHS_psd q.1 q.2)) (htrHS_le1 q.1 q.2))
        linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2]
      have hnnB : 0 ≤ fB q := by dsimp only [fB]; nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2), blockTrace_nonneg B (hHS_psd q.1 q.2)]
      calc Real.sqrt (fA q * fB q) ≤ Real.sqrt (2 * 2) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 hnnB (by norm_num))
        _ = 2 := Real.sqrt_mul_self (by norm_num)
    have hcs := integral_sqrt_mul_le (ν := μ0.prod ρ_R) hfA_int hfB_int
      (fun q => by dsimp only [fA]; nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2), blockTrace_nonneg A (hHS_psd q.1 q.2)])
      (fun q => by dsimp only [fB]; nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2), blockTrace_nonneg B (hHS_psd q.1 q.2)])
      hsqrt_int.aestronglyMeasurable
      (by rw [hIfA]; linarith) (by rw [hIfB]; linarith)
    rw [hIfA, hIfB] at hcs
    exact le_trans hstep1 (le_trans (integral_mono hint_AB hsqrt_int hpt_le) hcs)
  -- Step 4: Bound each sample i : Fin n by replacement
  have hper_i : ∀ i : Fin n,
      (∫ Z, dot (blockVec B (Z i)) ((Kbar Z).mulVec (blockVec A (Z i))) ∂μ0) ≤
        12 * r_exp * ε * Real.sqrt ((qA + τ) * (qB + τ)) +
        2 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * bad_prob := by
    intro i
    have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
    have hμ0_eq : μ0 = Measure.pi (fun _ : Fin n => stdGaussian d) := gaussianSampleMeasure_zero_one n d
    have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) :=
      measurable_pi_iff.mpr fun j => by
        by_cases hji : j = i
        · subst hji
          have : (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 j p.2 j) = fun p => p.2 :=
            funext fun p => Function.update_self j p.2 p.1
          rw [this]; exact measurable_snd
        · have : (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2 j) = fun p => p.1 j :=
            funext fun p => Function.update_of_ne hji p.2 p.1
          rw [this]; exact (measurable_pi_apply j).comp measurable_fst
    have hm_ba_prod : ∀ b a, Measurable (fun p : (Fin n → Vec d) × Vec d => p.1 i b * p.1 i a) := fun b a =>
      Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => p.1 i b) (g := fun p : (Fin n → Vec d) × Vec d => p.1 i a)
        ((measurable_pi_apply b).comp ((measurable_pi_apply i).comp measurable_fst))
        ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_fst))
    -- Independence of Z i from Kbar (update Z i x) and E[Z i b * Z i a] = 0 for b ∈ B, a ∈ A (disjoint!)
    have hzero_upd : (∫ p : (Fin n → Vec d) × Vec d,
        dot (blockVec B (p.1 i)) ((Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) ∂(μ0.prod (stdGaussian d))) = 0 := by
      have hterm_zero : ∀ b ∈ B, ∀ a ∈ A,
          (∫ p : (Fin n → Vec d) × Vec d, Kbar (Function.update p.1 i p.2) b a * (p.1 i b * p.1 i a) ∂(μ0.prod (stdGaussian d))) = 0 := by
        intro b hb a ha
        have hba : b ≠ a := fun heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
        have hm_g : Measurable (fun q : (Fin n → Vec d) × Vec d => Kbar q.1 b a * (q.2 b * q.2 a)) :=
          Measurable.mul (f := fun q : (Fin n → Vec d) × Vec d => Kbar q.1 b a)
            (g := fun q : (Fin n → Vec d) × Vec d => q.2 b * q.2 a)
            ((hKbar_meas b a).comp measurable_fst)
            (Measurable.mul (f := fun q : (Fin n → Vec d) × Vec d => q.2 b)
              (g := fun q : (Fin n → Vec d) × Vec d => q.2 a)
              ((measurable_pi_apply b).comp measurable_snd) ((measurable_pi_apply a).comp measurable_snd))
        have hmap_sw := integral_map (μ := μ0.prod (stdGaussian d))
          (f := fun q : (Fin n → Vec d) × Vec d => Kbar q.1 b a * (q.2 b * q.2 a))
          hmp_sw.measurable.aemeasurable hm_g.aestronglyMeasurable
        rw [hmp_sw.map_eq] at hmap_sw
        rw [← hmap_sw, integral_prod_mul (f := fun Z : Fin n → Vec d => Kbar Z b a) (g := fun x : Vec d => x b * x a)]
        have hzero_ab : (∫ x : Vec d, x b * x a ∂(stdGaussian d)) = 0 := by
          simpa [hba] using stdGaussian_cov b a
        rw [hzero_ab, mul_zero]
      have hint_term : ∀ b ∈ B, ∀ a ∈ A,
          Integrable (fun p : (Fin n → Vec d) × Vec d => Kbar (Function.update p.1 i p.2) b a * (p.1 i b * p.1 i a))
            (μ0.prod (stdGaussian d)) := fun b _ a _ =>
        ((hint_prod_coord i b a).comp_fst (stdGaussian d)).abs.mono'
          (Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => Kbar (Function.update p.1 i p.2) b a)
            (g := fun p : (Fin n → Vec d) × Vec d => p.1 i b * p.1 i a)
            ((hKbar_meas b a).comp hm_upd) (hm_ba_prod b a)).aestronglyMeasurable
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hKbar_bdd _ b a))
      have heq : ∀ p : (Fin n → Vec d) × Vec d,
          dot (blockVec B (p.1 i)) ((Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) =
          ∑ a ∈ A, ∑ b ∈ B, Kbar (Function.update p.1 i p.2) b a * (p.1 i b * p.1 i a) := fun p =>
        dot_blockVec_mulVec_blockVec A B _ _ _
      simp_rw [heq]
      rw [integral_finset_sum' A (fun a ha => integrable_finset_sum' B (fun b hb => hint_term b hb a ha))]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [integral_finset_sum' B (fun b hb => hint_term b hb a ha)]
      exact Finset.sum_eq_zero fun b hb => hterm_zero b hb a ha
    have hprod_eq : (∫ Z, dot (blockVec B (Z i)) ((Kbar Z).mulVec (blockVec A (Z i))) ∂μ0) =
        ∫ p : (Fin n → Vec d) × Vec d,
          dot (blockVec B (p.1 i)) ((Kbar p.1 - Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i)))
            ∂(μ0.prod (stdGaussian d)) := by
      have hint1 : Integrable (fun p : (Fin n → Vec d) × Vec d =>
          dot (blockVec B (p.1 i)) ((Kbar p.1).mulVec (blockVec A (p.1 i)))) (μ0.prod (stdGaussian d)) := by
        have heq : ∀ p : (Fin n → Vec d) × Vec d,
            dot (blockVec B (p.1 i)) ((Kbar p.1).mulVec (blockVec A (p.1 i))) =
            ∑ a ∈ A, ∑ b ∈ B, Kbar p.1 b a * (p.1 i b * p.1 i a) := fun p =>
          dot_blockVec_mulVec_blockVec A B _ _ _
        simp_rw [heq]
        exact integrable_finset_sum' A fun a _ => integrable_finset_sum' B fun b _ =>
          ((hint_prod_coord i b a).comp_fst (stdGaussian d)).abs.mono'
            (Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => Kbar p.1 b a)
              (g := fun p : (Fin n → Vec d) × Vec d => p.1 i b * p.1 i a)
              ((hKbar_meas b a).comp measurable_fst) (hm_ba_prod b a)).aestronglyMeasurable
            (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hKbar_bdd _ b a))
      have hint2 : Integrable (fun p : (Fin n → Vec d) × Vec d =>
          dot (blockVec B (p.1 i)) ((Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i)))) (μ0.prod (stdGaussian d)) := by
        have heq : ∀ p : (Fin n → Vec d) × Vec d,
            dot (blockVec B (p.1 i)) ((Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) =
            ∑ a ∈ A, ∑ b ∈ B, Kbar (Function.update p.1 i p.2) b a * (p.1 i b * p.1 i a) := fun p =>
          dot_blockVec_mulVec_blockVec A B _ _ _
        simp_rw [heq]
        exact integrable_finset_sum' A fun a _ => integrable_finset_sum' B fun b _ =>
          ((hint_prod_coord i b a).comp_fst (stdGaussian d)).abs.mono'
            (Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => Kbar (Function.update p.1 i p.2) b a)
              (g := fun p : (Fin n → Vec d) × Vec d => p.1 i b * p.1 i a)
              ((hKbar_meas b a).comp hm_upd) (hm_ba_prod b a)).aestronglyMeasurable
            (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hKbar_bdd _ b a))
      have hsub : ∀ p : (Fin n → Vec d) × Vec d,
          dot (blockVec B (p.1 i)) ((Kbar p.1 - Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) =
          dot (blockVec B (p.1 i)) ((Kbar p.1).mulVec (blockVec A (p.1 i))) -
          dot (blockVec B (p.1 i)) ((Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) := fun p => by
        rw [Matrix.sub_mulVec, dot_sub_right]
      simp_rw [hsub]
      rw [integral_sub hint1 hint2, hzero_upd, sub_zero, integral_prod _ hint1]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      dsimp only; rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    rw [hprod_eq]
    -- Pointwise bound on each pair p = (Z, x) by splitting r into G and Gᶜ
    have hpt_pair : ∀ p : (Fin n → Vec d) × Vec d,
        dot (blockVec B (p.1 i)) ((Kbar p.1 - Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) ≤
        12 * r_exp * ε * Φ_good (Function.update p.1 i p.2, p.1 i) +
          2 * Real.sqrt (blockNormSq B (p.1 i) * blockNormSq A (p.1 i)) * bad_prob := by
      intro p
      set Z := p.1; set x := p.2; set Z' := Function.update Z i x
      have hnb : Neighboring (affineDataset Tmat μ Z) (affineDataset Tmat μ Z') :=
        ⟨i, fun j hji => by simp [affineDataset, Z', Function.update_of_ne hji]⟩
      have hKbar_diff : dot (blockVec B (Z i)) ((Kbar Z - Kbar Z').mulVec (blockVec A (Z i))) =
          ∫ r, dot (blockVec B (Z i)) ((K Z r - K Z' r).mulVec (blockVec A (Z i))) ∂ρ_R := by
        have hint_Kr : ∀ b a, Integrable (fun r => (K Z r b a - K Z' r b a) * (blockVec B (Z i) b * blockVec A (Z i) a)) ρ_R := fun b a =>
          Integrable.of_bound
            (((measurable_snd_fix (hK_meas b a) Z).sub (measurable_snd_fix (hK_meas b a) Z')).mul measurable_const).aestronglyMeasurable
            (2 * |blockVec B (Z i) b * blockVec A (Z i) a|)
            (ae_of_all _ fun r => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (le_trans (abs_sub _ _) (by linarith [hK_bdd Z r b a, hK_bdd Z' r b a])) (abs_nonneg _))
        have h1 : ∀ b a, (Kbar Z b a - Kbar Z' b a) * (blockVec B (Z i) b * blockVec A (Z i) a) =
            ∫ r, (K Z r b a - K Z' r b a) * (blockVec B (Z i) b * blockVec A (Z i) a) ∂ρ_R := fun b a => by
          dsimp only [Kbar]
          have hia : Integrable (fun r => K Z r b a) ρ_R := Integrable.of_bound (measurable_snd_fix (hK_meas b a) Z).aestronglyMeasurable 1
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hK_bdd Z r b a)
          have hib : Integrable (fun r => K Z' r b a) ρ_R := Integrable.of_bound (measurable_snd_fix (hK_meas b a) Z').aestronglyMeasurable 1
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hK_bdd Z' r b a)
          rw [← integral_sub hia hib, ← integral_mul_const]
        have hrewL : dot (blockVec B (Z i)) ((Kbar Z - Kbar Z').mulVec (blockVec A (Z i))) =
            ∑ b : Fin d, ∑ a : Fin d, (Kbar Z b a - Kbar Z' b a) * (blockVec B (Z i) b * blockVec A (Z i) a) := by
          simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        have hrewR : ∀ r, dot (blockVec B (Z i)) ((K Z r - K Z' r).mulVec (blockVec A (Z i))) =
            ∑ b : Fin d, ∑ a : Fin d, (K Z r b a - K Z' r b a) * (blockVec B (Z i) b * blockVec A (Z i) a) := fun r => by
          simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hrewL]
        simp_rw [h1, hrewR, ← integral_finset_sum' Finset.univ (fun a _ => hint_Kr _ a)]
        rw [← integral_finset_sum' Finset.univ (fun b _ => integrable_finset_sum' Finset.univ (fun a _ => hint_Kr b a))]
      rw [hKbar_diff]
      set S_G := G (affineDataset Tmat μ Z) (affineDataset Tmat μ Z')
      have hSG_m : MeasurableSet S_G := hG_meas _ _
      have hm_diff : Measurable (fun r => dot (blockVec B (Z i)) ((K Z r - K Z' r).mulVec (blockVec A (Z i)))) := by
        simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply]
        exact Finset.measurable_sum Finset.univ fun b _ => measurable_const.mul
          (Finset.measurable_sum Finset.univ fun a _ =>
            ((measurable_snd_fix (hK_meas b a) Z).sub (measurable_snd_fix (hK_meas b a) Z')).mul measurable_const)
      have hint_diff : Integrable (fun r => dot (blockVec B (Z i)) ((K Z r - K Z' r).mulVec (blockVec A (Z i)))) ρ_R :=
        Integrable.of_bound hm_diff.aestronglyMeasurable (2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i)))
          (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hbad_pt Z Z' r (Z i))
      have hint_good : Integrable (fun r => 12 * r_exp * ε * ((wS Z' r + τ) *
          Real.sqrt (dot (blockVec B (Z i)) ((HS Z' r).mulVec (blockVec B (Z i))) *
            dot (blockVec A (Z i)) ((HS Z' r).mulVec (blockVec A (Z i)))))) ρ_R :=
        (Integrable.of_bound (measurable_snd_fix hΦ_inner_meas (Z', Z i)).aestronglyMeasurable
          (2 * euclidNormSq (Z i)) (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hΦ_inner_le Z' (Z i) r)).const_mul _
      have hint_bad : Integrable (Set.indicator S_Gᶜ (fun _ : R => 2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i)))) ρ_R :=
        (integrable_const _).indicator hSG_m.compl
      calc ∫ r, dot (blockVec B (Z i)) ((K Z r - K Z' r).mulVec (blockVec A (Z i))) ∂ρ_R
          ≤ ∫ r, (12 * r_exp * ε * ((wS Z' r + τ) *
              Real.sqrt (dot (blockVec B (Z i)) ((HS Z' r).mulVec (blockVec B (Z i))) *
                dot (blockVec A (Z i)) ((HS Z' r).mulVec (blockVec A (Z i))))) +
              Set.indicator S_Gᶜ (fun _ => 2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i))) r) ∂ρ_R := by
            refine integral_mono hint_diff (hint_good.add hint_bad) fun r => ?_
            by_cases hr : r ∈ S_G
            · have h1 := le_trans (le_abs_self _) (hgood_pt Z Z' r (Z i) hnb hr)
              have h2 : Set.indicator S_Gᶜ (fun _ => 2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i))) r = 0 :=
                Set.indicator_of_notMem (not_not.mpr hr) _
              rw [h2, add_zero]; linarith
            · have h1 := le_trans (le_abs_self _) (hbad_pt Z Z' r (Z i))
              have h2 : Set.indicator S_Gᶜ (fun _ => 2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i))) r =
                  2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i)) := Set.indicator_of_mem hr _
              have hnn : 0 ≤ 12 * r_exp * ε * ((wS Z' r + τ) *
                  Real.sqrt (dot (blockVec B (Z i)) ((HS Z' r).mulVec (blockVec B (Z i))) *
                    dot (blockVec A (Z i)) ((HS Z' r).mulVec (blockVec A (Z i))))) :=
                mul_nonneg (by positivity) (mul_nonneg (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]) (Real.sqrt_nonneg _))
              rw [h2]; linarith
        _ = 12 * r_exp * ε * Φ_good (Z', Z i) +
            2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i)) * ρ_R.real S_Gᶜ := by
            rw [integral_add hint_good hint_bad, integral_const_mul, integral_indicator_const _ hSG_m.compl, smul_eq_mul, mul_comm (ρ_R.real S_Gᶜ)]
        _ ≤ 12 * r_exp * ε * Φ_good (Z', Z i) +
            2 * Real.sqrt (blockNormSq B (Z i) * blockNormSq A (Z i)) * bad_prob :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hG_bad _ _ hnb) (mul_nonneg two_pos.le (Real.sqrt_nonneg _)))
    -- Integrate hpt_pair over (μ0.prod (stdGaussian d))
    have hint_lhs_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        dot (blockVec B (p.1 i)) ((Kbar p.1 - Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))))
        (μ0.prod (stdGaussian d)) := by
      have heq : ∀ p : (Fin n → Vec d) × Vec d,
          dot (blockVec B (p.1 i)) ((Kbar p.1 - Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) =
          ∑ a ∈ A, ∑ b ∈ B, (Kbar p.1 b a - Kbar (Function.update p.1 i p.2) b a) * (p.1 i b * p.1 i a) := fun p =>
        dot_blockVec_mulVec_blockVec A B _ _ _
      simp_rw [heq]
      exact integrable_finset_sum' A fun a _ => integrable_finset_sum' B fun b _ =>
        (((hint_prod_coord i b a).comp_fst (stdGaussian d)).abs.const_mul 2).mono'
          (Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => Kbar p.1 b a - Kbar (Function.update p.1 i p.2) b a)
            (g := fun p : (Fin n → Vec d) × Vec d => p.1 i b * p.1 i a)
            (((hKbar_meas b a).comp measurable_fst).sub ((hKbar_meas b a).comp hm_upd)) (hm_ba_prod b a)).aestronglyMeasurable
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (le_trans (abs_sub _ _) (by linarith [hKbar_bdd p.1 b a, hKbar_bdd (Function.update p.1 i p.2) b a])) (abs_nonneg _))
    have hint_rhs1 : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        12 * r_exp * ε * Φ_good (Function.update p.1 i p.2, p.1 i)) (μ0.prod (stdGaussian d)) :=
      (hmp_sw.integrable_comp_of_integrable hΦ_int).const_mul _
    have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i) (μ0.prod (stdGaussian d)) (stdGaussian d) := by
      have h1 : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      exact h1.comp MeasureTheory.measurePreserving_fst
    have hbad_x_int : Integrable (fun x : Vec d => Real.sqrt (blockNormSq B x * blockNormSq A x)) (stdGaussian d) := by
      have hm : Measurable (fun x : Vec d => Real.sqrt (blockNormSq B x * blockNormSq A x)) :=
        Real.continuous_sqrt.measurable.comp
          ((Finset.measurable_sum B fun b _ => (measurable_pi_apply b).pow_const 2).mul
            (Finset.measurable_sum A fun a _ => (measurable_pi_apply a).pow_const 2))
      refine hint_nsq.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (blockNormSq B x * blockNormSq A x)
          ≤ Real.sqrt (euclidNormSq x * euclidNormSq x) :=
            Real.sqrt_le_sqrt (mul_le_mul (blockNormSq_le_euclidNormSq B x) (blockNormSq_le_euclidNormSq A x)
              (blockNormSq_nonneg A x) (euclidNormSq_nonneg x))
        _ = euclidNormSq x := Real.sqrt_mul_self (euclidNormSq_nonneg x)
    have hint_rhs2 : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        2 * Real.sqrt (blockNormSq B (p.1 i) * blockNormSq A (p.1 i)) * bad_prob) (μ0.prod (stdGaussian d)) :=
      ((hmp_i.integrable_comp_of_integrable hbad_x_int).const_mul 2).mul_const bad_prob
    have hbad_int_le : (∫ p : (Fin n → Vec d) × Vec d, Real.sqrt (blockNormSq B (p.1 i) * blockNormSq A (p.1 i)) ∂(μ0.prod (stdGaussian d))) ≤
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
      have hmap_i := integral_map (μ := μ0.prod (stdGaussian d))
        (f := fun x : Vec d => Real.sqrt (blockNormSq B x * blockNormSq A x))
        hmp_i.measurable.aemeasurable (by rw [hmp_i.map_eq]; exact hbad_x_int.aestronglyMeasurable)
      rw [hmp_i.map_eq] at hmap_i
      rw [← hmap_i]
      have h1 := stdGaussian_sqrt_disjoint_blockQuadForm_le hdisj Matrix.PosSemidef.one
      have htrA : blockTrace A (1 : Mat d) = (A.card : ℝ) := by
        unfold blockTrace; simp [Matrix.one_apply]
      have htrB : blockTrace B (1 : Mat d) = (B.card : ℝ) := by
        unfold blockTrace; simp [Matrix.one_apply]
      rw [htrA, htrB, mul_comm (B.card : ℝ)] at h1
      simpa [Matrix.one_mulVec, dot_self, blockNormSq_eq_euclidNormSq_blockVec] using h1
    have hsw_Φ : (∫ p : (Fin n → Vec d) × Vec d, Φ_good (Function.update p.1 i p.2, p.1 i) ∂(μ0.prod (stdGaussian d))) =
        ∫ p, Φ_good p ∂(μ0.prod (stdGaussian d)) := by
      have hmap_sw := integral_map (μ := μ0.prod (stdGaussian d)) (f := Φ_good)
        hmp_sw.measurable.aemeasurable hΦ_meas.aestronglyMeasurable
      rw [hmp_sw.map_eq] at hmap_sw
      exact hmap_sw.symm
    calc ∫ p, dot (blockVec B (p.1 i)) ((Kbar p.1 - Kbar (Function.update p.1 i p.2)).mulVec (blockVec A (p.1 i))) ∂(μ0.prod (stdGaussian d))
        ≤ ∫ p, (12 * r_exp * ε * Φ_good (Function.update p.1 i p.2, p.1 i) +
            2 * Real.sqrt (blockNormSq B (p.1 i) * blockNormSq A (p.1 i)) * bad_prob) ∂(μ0.prod (stdGaussian d)) :=
          integral_mono hint_lhs_p (hint_rhs1.add hint_rhs2) hpt_pair
      _ = 12 * r_exp * ε * (∫ p, Φ_good p ∂(μ0.prod (stdGaussian d))) +
          2 * bad_prob * (∫ p, Real.sqrt (blockNormSq B (p.1 i) * blockNormSq A (p.1 i)) ∂(μ0.prod (stdGaussian d))) := by
          rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, hsw_Φ, integral_mul_const, integral_const_mul]; ring
      _ ≤ 12 * r_exp * ε * Real.sqrt ((qA + τ) * (qB + τ)) +
          2 * bad_prob * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hΦ_int_le (by positivity))
            (mul_le_mul_of_nonneg_left hbad_int_le (by positivity))
      _ = 12 * r_exp * ε * Real.sqrt ((qA + τ) * (qB + τ)) +
          2 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * bad_prob := by ring
  calc ∑ i : Fin n, ∫ Z, dot (blockVec B (Z i)) ((Kbar Z).mulVec (blockVec A (Z i))) ∂μ0
      ≤ ∑ _i : Fin n, (12 * r_exp * ε * Real.sqrt ((qA + τ) * (qB + τ)) +
          2 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * bad_prob) :=
        Finset.sum_le_sum fun i _ => hper_i i
    _ = (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((qA + τ) * (qB + τ)) +
          2 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * bad_prob) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 3. Block Translation Derivative Helper -/

/-- Derivative of `s ↦ α * (u_a - s) / √(c + (u_a - s)²)` on `ℝ` for `c > 0`, `α > 0`. -/
private lemma hasDerivAt_block_trans_coord {α c ua : ℝ} (hα : 0 < α) (hc : 0 < c) (t : ℝ) :
    let f : ℝ → ℝ := fun s => α * (ua - s) / Real.sqrt (c + (ua - s) ^ 2)
    let f' : ℝ → ℝ := fun s =>
      -(α / Real.sqrt (c + (ua - s) ^ 2) * (1 - (ua - s) ^ 2 / (c + (ua - s) ^ 2)))
    HasDerivAt f (f' t) t ∧ |f' t| ≤ α / Real.sqrt c := by
  intro f f'
  have hden_pos : 0 < c + (ua - t) ^ 2 := by nlinarith [sq_nonneg (ua - t)]
  have hsq_pos : 0 < Real.sqrt (c + (ua - t) ^ 2) := Real.sqrt_pos.mpr hden_pos
  have h1 : HasDerivAt (fun s => ua - s) (-1) t := by
    have h := (hasDerivAt_const t ua).sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun s => ua - s) (0 - 1) t := h
    simpa using h2
  have hnum : HasDerivAt (fun s => α * (ua - s)) (-α) t := by
    simpa using h1.const_mul α
  have hinside : HasDerivAt (fun s => c + (ua - s) ^ 2) (-2 * (ua - t)) t := by
    have hsq := h1.pow 2
    convert (hasDerivAt_const t c).add hsq using 1; ring
  have hden : HasDerivAt (fun s => Real.sqrt (c + (ua - s) ^ 2))
      ((-2 * (ua - t)) / (2 * Real.sqrt (c + (ua - t) ^ 2))) t :=
    hinside.sqrt hden_pos.ne'
  have hdiv := hnum.div hden hsq_pos.ne'
  refine ⟨?_, ?_⟩
  · convert hdiv using 1
    dsimp only [f']
    have hsq2 : Real.sqrt (c + (ua - t) ^ 2) ^ 2 = c + (ua - t) ^ 2 := Real.sq_sqrt hden_pos.le
    field_simp [hsq_pos.ne', hden_pos.ne']
    nlinarith [hsq2]
  · dsimp only [f']
    have hfrac_le : (ua - t) ^ 2 / (c + (ua - t) ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    have hfrac_nn : 0 ≤ (ua - t) ^ 2 / (c + (ua - t) ^ 2) := div_nonneg (sq_nonneg _) hden_pos.le
    rw [abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hα.le hsq_pos.le) (by linarith))]
    have hsq_ge : Real.sqrt c ≤ Real.sqrt (c + (ua - t) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ua - t)])
    calc α / Real.sqrt (c + (ua - t) ^ 2) * (1 - (ua - t) ^ 2 / (c + (ua - t) ^ 2))
        ≤ α / Real.sqrt (c + (ua - t) ^ 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hα.le hsq_pos.le)
      _ = α / Real.sqrt (c + (ua - t) ^ 2) := mul_one _
      _ ≤ α / Real.sqrt c := div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr hc) hsq_ge


/-! ### 4. Block Translation & Shear Stein Inequalities (Extracted for Modularity) -/

private noncomputable def ukC {n d : ℕ} {R : Type*} (V_fn : (Fin n → Vec d) → R → Mat d)
    (T : LTIdx d → ℝ) (D : Fin n → Vec d) (r : R) : Mat d :=
  (unitLTMat T)⁻¹ * V_fn D r * Matrix.transpose (unitLTMat T)⁻¹

private noncomputable def ukH {n d : ℕ} {R : Type*} (α : ℝ) (V_fn : (Fin n → Vec d) → R → Mat d)
    (T : LTIdx d → ℝ) (D : Fin n → Vec d) (r : R) : Mat d :=
  (α ^ 2 + (ukC V_fn T D r).trace)⁻¹ • ukC V_fn T D r

private lemma measurable_ukC_entry {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hV_meas : ∀ j l : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j l))
    (j l : Fin d) :
    Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => ukC V_fn q.1.1.2 q.1.2 q.2 j l) := by
  unfold ukC; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun s _ =>
    (Finset.measurable_sum Finset.univ fun t _ =>
      ((measurable_unitLTMat_inv_entry j t).comp ((measurable_snd.comp measurable_fst).comp measurable_fst)).mul
        ((hV_meas t s).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      ((measurable_unitLTMat_inv_entry l s).comp ((measurable_snd.comp measurable_fst).comp measurable_fst))

private lemma measurable_ukH_entry {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (α : ℝ) (V_fn : (Fin n → Vec d) → R → Mat d)
    (hV_meas : ∀ j l : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j l))
    (j l : Fin d) :
    Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => ukH α V_fn q.1.1.2 q.1.2 q.2 j l) := by
  unfold ukH; simp only [Matrix.smul_apply, smul_eq_mul]
  exact ((measurable_const.add (Finset.measurable_sum Finset.univ fun s _ => measurable_ukC_entry V_fn hV_meas s s)).inv).mul
    (measurable_ukC_entry V_fn hV_meas j l)

private lemma measurable_ukH_entry_aff {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (α : ℝ) (V_fn : (Fin n → Vec d) → R → Mat d)
    (hV_meas : ∀ j l : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j l))
    (j l : Fin d) :
    Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      ukH α V_fn q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 j l) := by
  have haff : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      ((q.1.1, affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2), q.2)) :=
    ((measurable_affineDataset_unitLTMat n d).comp measurable_fst).prodMk measurable_snd
  simpa [Function.comp_def] using (measurable_ukH_entry α V_fn hV_meas j l).comp haff

private lemma measurable_ukH_entry_aff_p {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (α : ℝ) (V_fn : (Fin n → Vec d) → R → Mat d)
    (hV_meas : ∀ j l : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j l))
    (p : Vec d × (LTIdx d → ℝ)) (j l : Fin d) :
    Measurable (fun q : (Fin n → Vec d) × R =>
      ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2 j l) :=
  measurable_fix_fst_of_3 (measurable_ukH_entry_aff α V_fn hV_meas j l) p

private lemma measurable_ukQpt {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (α L : ℝ) (S : Finset (Fin d)) (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ) (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hV_meas : ∀ j l : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j l)) :
    Measurable (fun p : Vec d × (LTIdx d → ℝ) =>
      ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
        blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂(gaussianSampleMeasure n d 0 1)) := by
  haveI : IsProbabilityMeasure (gaussianSampleMeasure n d 0 1) := by
    rw [gaussianSampleMeasure_zero_one]; infer_instance
  have haff : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      ((q.1.1, affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2), q.2)) :=
    ((measurable_affineDataset_unitLTMat n d).comp measurable_fst).prodMk measurable_snd
  have hm_w : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2)) :=
    ((measurable_powWeight L).comp (hp_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).comp haff
  have hm_tr : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      blockTrace S (ukH α V_fn q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2)) := by
    unfold blockTrace
    exact Finset.measurable_sum S fun a _ => measurable_ukH_entry_aff α V_fn hV_meas a a
  have hm1 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
        blockTrace S (ukH α V_fn q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2)) :=
    hm_w.mul hm_tr
  have hm2 := measurable_integral_prod_right
    (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
        blockTrace S (ukH α V_fn q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2)) (ν := ρ_R) hm1
  exact measurable_integral_prod_right
    (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
      ∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) *
        blockTrace S (ukH α V_fn q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) ∂ρ_R)
    (ν := gaussianSampleMeasure n d 0 1) hm2

private lemma ukQpt_range {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {α L : ℝ} (hα_pos : 0 < α) (hL : 640 ≤ L) (S : Finset (Fin d))
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ) (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hV_meas : ∀ j l : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j l))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (p : Vec d × (LTIdx d → ℝ)) :
    let qS := ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂(gaussianSampleMeasure n d 0 1)
    0 ≤ qS ∧ qS ≤ 1 := by
  intro qS
  haveI : IsProbabilityMeasure (gaussianSampleMeasure n d 0 1) := by
    rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hC_psd : ∀ D r, (ukC V_fn p.2 D r).PosSemidef := fun D r => by
    unfold ukC; have h1 := (hV_psd D r).mul_mul_conjTranspose_same (unitLTMat p.2)⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hH_psd : ∀ D r, (ukH α V_fn p.2 D r).PosSemidef := fun D r =>
    (hC_psd D r).smul (inv_nonneg.mpr (by linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hC_psd D r)]))
  have htrH_le1 : ∀ D r, (ukH α V_fn p.2 D r).trace ≤ 1 := fun D r => by
    unfold ukH; rw [Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div, div_le_one (by linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hC_psd D r)])]
    linarith [sq_pos_of_pos hα_pos]
  refine ⟨integral_nonneg fun Z => integral_nonneg fun r => mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg S (hH_psd _ _)), ?_⟩
  have hpt : ∀ Z r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ≤ 1 := fun Z r =>
    mul_le_one₀ (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2,
        Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < L) (-4 : ℝ)])
      (blockTrace_nonneg S (hH_psd _ _)) (le_trans (blockTrace_le_trace S (hH_psd _ _)) (htrH_le1 _ _))
  have haff_p : Measurable (fun q : (Fin n → Vec d) × R => ((p, affineDataset (unitLTMat p.2) p.1 q.1), q.2)) :=
    measurable_fix_fst_of_3 (((measurable_affineDataset_unitLTMat n d).comp measurable_fst).prodMk measurable_snd) p
  have hm_wp : Measurable (fun q : (Fin n → Vec d) × R =>
      powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) :=
    ((measurable_powWeight L).comp (hp_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).comp haff_p
  have hm_trp : Measurable (fun q : (Fin n → Vec d) × R =>
      blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) := by
    unfold blockTrace; exact Finset.measurable_sum S fun a _ => measurable_ukH_entry_aff_p α V_fn hV_meas p a a
  have hm1 : Measurable (fun q : (Fin n → Vec d) × R =>
      powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2) *
        blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) := hm_wp.mul hm_trp
  have hmZ := measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R =>
      powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2) *
        blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) (ν := ρ_R) hm1
  have hZ_le1 : ∀ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace S (ukH α V_fn p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R) ≤ 1 := fun Z => by
    calc _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound (measurable_snd_fix hm1 Z).aestronglyMeasurable 1
          (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg S (hH_psd _ _)))]; exact hpt Z r))
          (integrable_const 1) (fun r => hpt Z r)
      _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  calc qS ≤ ∫ _Z, (1 : ℝ) ∂(gaussianSampleMeasure n d 0 1) := integral_mono (Integrable.of_bound hmZ.aestronglyMeasurable 1
        (ae_of_all _ fun Z => by rw [Real.norm_of_nonneg (integral_nonneg fun r => mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg S (hH_psd _ _)))]; exact hZ_le1 Z))
        (integrable_const 1) hZ_le1
    _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

set_option maxHeartbeats 1600000 in
private lemma unknown_cov_trans_ineq {n d m : ℕ} [NeZero d] {R : Type*} [MeasurableSpace R]
    (A0 : Finset (Fin d)) (hA0_card : A0.card = m) (hm_ge4 : 4 ≤ m)
    {α ε L tL bad_prob M : ℝ} (hα_pos : 0 < α) (hε_pos : 0 < ε) (hε_hi : ε ≤ 1)
    (hL : 640 ≤ L) (htL_pos : 0 < tL) (hη_K : 64 * ε * tL / (500 * L) ≤ 1 / 4) (hbad_nn : 0 ≤ bad_prob) (hM_ge1 : 1 ≤ M)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_sens : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      (p_fn D r ≤ Real.exp (2 * ε) * p_fn D' r ∧ p_fn D' r ≤ Real.exp (2 * ε) * p_fn D r) ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ (160 * ε / L) * dot v ((V_fn D' r).mulVec v)) ∧
      (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ (64 * ε * tL / L) * Real.sqrt (dot v ((V_fn D' r).mulVec v))))
    (hacc : ∀ (μ : Vec d) (T : Mat d), IsUnit T.det → (2 / 3 : ℝ) ≤
      ∫ D, ∫ r, p_fn D r *
        L_law.real {x : Vec d | euclidNorm (T⁻¹.mulVec (b_fn D r - μ) +
          (CFC.sqrt (T⁻¹ * V_fn D r * Matrix.transpose T⁻¹)).mulVec x) ≤ α}
        ∂ρ_R ∂(gaussianSampleMeasure n d μ T)) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let C_mat : (LTIdx d → ℝ) → (Fin n → Vec d) → R → Mat d := fun T D r =>
      (unitLTMat T)⁻¹ * V_fn D r * Matrix.transpose (unitLTMat T)⁻¹
    let H_mat : (LTIdx d → ℝ) → (Fin n → Vec d) → R → Mat d := fun T D r =>
      (α ^ 2 + (C_mat T D r).trace)⁻¹ • C_mat T D r
    let QA0 : ℝ := ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace A0 (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0 ∂(priorM d M)
    (m : ℝ) / 100000 ≤
      (n : ℝ) * (778 * α * ε * (32 * Real.log L / L + (tL / L) * Real.sqrt (QA0 + L ^ (-4 : ℝ))) +
        4 * α * Real.sqrt (m : ℝ) * bad_prob) + (m : ℝ) * α * (d : ℝ) / M := by
  intro μ0 C_mat H_mat QA0
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hM_pos : 0 < M := by linarith
  set r_exp : ℝ := 32 * Real.log L / L
  set τ : ℝ := L ^ (-4 : ℝ)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos (-4 : ℝ)
  have : IsProbabilityMeasure μ0 := by dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have : IsProbabilityMeasure (priorM d M) := isProbabilityMeasure_priorM (d := d) hM_pos
  have hC_psd : ∀ T D r, (C_mat T D r).PosSemidef := fun T D r => by
    dsimp only [C_mat]; have h1 := (hV_psd D r).mul_mul_conjTranspose_same (unitLTMat T)⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hH_psd : ∀ T D r, (H_mat T D r).PosSemidef := fun T D r =>
    (hC_psd T D r).smul (inv_nonneg.mpr (by linarith [hα2, psd_trace_nonneg (hC_psd T D r)]))
  have htrH_le1 : ∀ T D r, (H_mat T D r).trace ≤ 1 := fun T D r => by
    dsimp only [H_mat]; rw [Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div, div_le_one (by linarith [hα2, psd_trace_nonneg (hC_psd T D r)])]; linarith
  have hm_aff_joint := measurable_affineDataset_unitLTMat n d
  have haff_all : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      ((q.1.1, affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2), q.2)) :=
    (hm_aff_joint.comp measurable_fst).prodMk measurable_snd
  have haff_p : ∀ p : Vec d × (LTIdx d → ℝ),
      Measurable (fun q : (Fin n → Vec d) × R => ((p, affineDataset (unitLTMat p.2) p.1 q.1), q.2)) :=
    fun p => measurable_fix_fst_of_3 haff_all p
  have hC_meas_3 : ∀ j l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => C_mat q.1.1.2 q.1.2 q.2 j l) := fun j l => by
    dsimp only [C_mat]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun s _ =>
      (Finset.measurable_sum Finset.univ fun t _ =>
        ((measurable_unitLTMat_inv_entry j t).comp ((measurable_snd.comp measurable_fst).comp measurable_fst)).mul
          ((hV_meas t s).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        ((measurable_unitLTMat_inv_entry l s).comp ((measurable_snd.comp measurable_fst).comp measurable_fst))
  have hH_meas_3 : ∀ j l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => H_mat q.1.1.2 q.1.2 q.2 j l) := fun j l => by
    dsimp only [H_mat]; simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_const.add (Finset.measurable_sum Finset.univ fun s _ => hC_meas_3 s s)).inv).mul (hC_meas_3 j l)
  have hw_meas_3 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => powWeight L (p_fn q.1.2 q.2)) :=
    (measurable_powWeight L).comp (hp_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let qA0_pt : Vec d × (LTIdx d → ℝ) → ℝ := fun p =>
    ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace A0 (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0
  have hqA0_meas : Measurable qA0_pt :=
    measurable_ukQpt α L A0 ρ_R p_fn V_fn hp_meas hV_meas
  have hqA0_range : ∀ p, 0 ≤ qA0_pt p ∧ qA0_pt p ≤ 1 := fun p =>
    ukQpt_range hα_pos hL A0 ρ_R p_fn V_fn hp_meas hV_meas hp_range hV_psd p
  have hQA0_range : 0 ≤ QA0 ∧ QA0 ≤ 1 := ⟨integral_nonneg fun p => (hqA0_range p).1, by
    calc QA0 ≤ ∫ _p, (1 : ℝ) ∂(priorM d M) := integral_mono (Integrable.of_bound hqA0_meas.aestronglyMeasurable 1
          (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hqA0_range p).1]; exact (hqA0_range p).2))
          (integrable_const 1) (fun p => (hqA0_range p).2)
      _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]⟩
  let u_fn : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → R → Vec d := fun μ T D r =>
    (unitLTMat T)⁻¹.mulVec (b_fn D r - μ)
  let B0 : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → R → ℝ := fun μ T D r =>
    Real.sqrt (α ^ 2 + (500 : ℝ) ^ 2 * (C_mat T D r).trace + blockNormSq A0 (u_fn μ T D r))
  have hB0_pos : ∀ μ T D r, 0 < B0 μ T D r := fun μ T D r =>
    Real.sqrt_pos.mpr (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T D r)), blockNormSq_nonneg A0 (u_fn μ T D r)])
  have hB0_sq : ∀ μ T D r, (B0 μ T D r) ^ 2 = α ^ 2 + (500 : ℝ) ^ 2 * (C_mat T D r).trace + blockNormSq A0 (u_fn μ T D r) := fun μ T D r =>
    Real.sq_sqrt (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T D r)), blockNormSq_nonneg A0 (u_fn μ T D r)])
  have hu_meas_3 : ∀ l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => u_fn q.1.1.1 q.1.1.2 q.1.2 q.2 l) := fun l => by
    dsimp only [u_fn]; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact Finset.measurable_sum Finset.univ fun s _ =>
      ((measurable_unitLTMat_inv_entry l s).comp ((measurable_snd.comp measurable_fst).comp measurable_fst)).mul
        (((hb_meas s).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
          ((measurable_pi_apply s).comp ((measurable_fst.comp measurable_fst).comp measurable_fst)))
  have hB0_meas_3 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => B0 q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.add (measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ => hC_meas_3 s s))).add
        (Finset.measurable_sum A0 fun a _ => (hu_meas_3 a).pow_const 2))
  -- Per-coordinate translation Stein inequality for a ∈ A0
  have hcoord_trans : ∀ a ∈ A0,
      (∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R ∂μ0 ∂(priorM d M)) ≤
      (∫ p, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
          u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
          B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(priorM d M)) +
        α * (d : ℝ) / M := by
    intro a ha
    let g : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ := fun μ T D =>
      ∫ r, powWeight L (p_fn D r) * α * u_fn μ T D r a / B0 μ T D r ∂ρ_R
    let g' : ℝ → Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ := fun t μ T D =>
      ∫ r, -(powWeight L (p_fn D r) *
        (α / B0 (μ + t • (unitLTMat T).mulVec (stdBasis a)) T D r *
          (1 - (u_fn (μ + t • (unitLTMat T).mulVec (stdBasis a)) T D r a) ^ 2 /
            (B0 (μ + t • (unitLTMat T).mulVec (stdBasis a)) T D r) ^ 2))) ∂ρ_R
    have hg_joint : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 q.2) :=
      measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn q.1.2 q.2) * α * u_fn q.1.1.1 q.1.1.2 q.1.2 q.2 a / B0 q.1.1.1 q.1.1.2 q.1.2 q.2)
        (ν := ρ_R) (((hw_meas_3.mul measurable_const).mul (hu_meas_3 a)).div hB0_meas_3)
    have hg_pt_le : ∀ μ T D r, |powWeight L (p_fn D r) * α * u_fn μ T D r a / B0 μ T D r| ≤ α := fun μ T D r => by
      rw [abs_div, abs_of_pos (hB0_pos μ T D r), abs_mul, abs_mul, abs_of_nonneg (powWeight_nonneg L _), abs_of_pos hα_pos]
      have hu_le : |u_fn μ T D r a| ≤ B0 μ T D r := by
        rw [← Real.sqrt_sq_eq_abs]; dsimp only [B0]
        exact Real.sqrt_le_sqrt (by
          have h1 : (u_fn μ T D r a) ^ 2 ≤ blockNormSq A0 (u_fn μ T D r) :=
            Finset.single_le_sum (fun k _ => sq_nonneg _) ha
          linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T D r))])
      rw [div_le_iff₀ (hB0_pos μ T D r)]
      have hw1 : powWeight L (p_fn D r) ≤ 1 := by linarith [powWeight_add_tau_le_one hL (hp_range D r).2]
      have hwu : powWeight L (p_fn D r) * |u_fn μ T D r a| ≤ 1 * B0 μ T D r :=
        mul_le_mul hw1 hu_le (abs_nonneg _) zero_le_one
      nlinarith [hα_pos]
    have hg_bdd : ∀ μ T D, |g μ T D| ≤ α := fun μ T D => by
      calc |∫ r, powWeight L (p_fn D r) * α * u_fn μ T D r a / B0 μ T D r ∂ρ_R|
          ≤ ∫ r, |powWeight L (p_fn D r) * α * u_fn μ T D r a / B0 μ T D r| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, α ∂ρ_R := integral_mono (Integrable.of_bound
            (measurable_snd_fix (((hw_meas_3.mul measurable_const).mul (hu_meas_3 a)).div hB0_meas_3) ((μ, T), D)).aestronglyMeasurable α
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hg_pt_le μ T D r)).abs (integrable_const α) (fun r => hg_pt_le μ T D r)
        _ = α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hm_shift : ∀ t : ℝ, Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
        ((q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a), q.1.1.2), q.1.2)) := fun t => by
      have hm_μ : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) :=
        measurable_pi_iff.mpr fun l => by
          have heq : (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
              (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) l) =
              fun q => q.1.1.1 l + t * unitLTMat q.1.1.2 l a := by
            ext q; simp [Matrix.mulVec, dotProduct, stdBasis]
          rw [heq]
          exact ((measurable_pi_apply l).comp ((measurable_fst.comp measurable_fst).comp measurable_fst)).add
            (measurable_const.mul ((measurable_unitLTMat_entry l a).comp ((measurable_snd.comp measurable_fst).comp measurable_fst)))
      exact (hm_μ.prodMk ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)
    have hg'_joint : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
        Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g' t q.1.1 q.1.2 q.2) := fun t _ => by
      have hm_in : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          -(powWeight L (p_fn q.1.2 q.2) *
            (α / B0 (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) q.1.1.2 q.1.2 q.2 *
              (1 - (u_fn (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) q.1.1.2 q.1.2 q.2 a) ^ 2 /
                (B0 (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) q.1.1.2 q.1.2 q.2) ^ 2)))) :=
        (hw_meas_3.mul ((measurable_const.div (hB0_meas_3.comp ((hm_shift t).prodMk measurable_snd))).mul
          (measurable_const.sub ((((hu_meas_3 a).comp ((hm_shift t).prodMk measurable_snd)).pow_const 2).div
            ((hB0_meas_3.comp ((hm_shift t).prodMk measurable_snd)).pow_const 2))))).neg
      exact measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          -(powWeight L (p_fn q.1.2 q.2) *
            (α / B0 (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) q.1.1.2 q.1.2 q.2 *
              (1 - (u_fn (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) q.1.1.2 q.1.2 q.2 a) ^ 2 /
                (B0 (q.1.1.1 + t • (unitLTMat q.1.1.2).mulVec (stdBasis a)) q.1.1.2 q.1.2 q.2) ^ 2))))
        (ν := ρ_R) hm_in
    have hg_diff_bdd : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
        HasDerivAt (fun s => g (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D) (g' t μ T D) t ∧
        |g' t μ T D| ≤ 1 := by
      intro μ T D t _
      have hu_shift : ∀ (s : ℝ) r, u_fn (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r =
          u_fn μ T D r - s • stdBasis a := fun s r => by
        dsimp only [u_fn]
        have h1 : b_fn D r - (μ + s • (unitLTMat T).mulVec (stdBasis a)) =
            (b_fn D r - μ) - s • (unitLTMat T).mulVec (stdBasis a) := by
          ext l; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, unitLTMat_inv_mul, Matrix.one_mulVec]
      have hB0_shift : ∀ s r, B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r =
          Real.sqrt ((α ^ 2 + (500 : ℝ) ^ 2 * (C_mat T D r).trace +
            ∑ k ∈ A0.erase a, (u_fn μ T D r k) ^ 2) + (u_fn μ T D r a - s) ^ 2) := fun s r => by
        dsimp only [B0]; congr 1
        have hbn : blockNormSq A0 (u_fn (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r) =
            (∑ k ∈ A0.erase a, (u_fn μ T D r k) ^ 2) + (u_fn μ T D r a - s) ^ 2 := by
          unfold blockNormSq
          rw [← Finset.add_sum_erase _ _ ha, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hka : k ≠ a := (Finset.mem_erase.mp hk).1
            rw [hu_shift s r]; simp [stdBasis, hka]
          · rw [hu_shift s r]; simp [stdBasis]
        rw [hbn]; ring
      have hpt_d : ∀ r (s : ℝ),
          HasDerivAt (fun s' => powWeight L (p_fn D r) * α * u_fn (μ + s' • (unitLTMat T).mulVec (stdBasis a)) T D r a /
              B0 (μ + s' • (unitLTMat T).mulVec (stdBasis a)) T D r)
            (-(powWeight L (p_fn D r) *
              (α / B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r *
                (1 - (u_fn (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r a) ^ 2 /
                  (B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r) ^ 2)))) s ∧
          |-(powWeight L (p_fn D r) *
              (α / B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r *
                (1 - (u_fn (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r a) ^ 2 /
                  (B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r) ^ 2)))| ≤ 1 := by
        intro r s
        set c_r := α ^ 2 + (500 : ℝ) ^ 2 * (C_mat T D r).trace + ∑ k ∈ A0.erase a, (u_fn μ T D r k) ^ 2
        have hc_ge : α ^ 2 ≤ c_r := by
          dsimp only [c_r]
          linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T D r)),
            Finset.sum_nonneg (s := A0.erase a) (fun k _ => sq_nonneg (u_fn μ T D r k))]
        have hc_pos : 0 < c_r := lt_of_lt_of_le hα2 hc_ge
        have hd1 := hasDerivAt_block_trans_coord hα_pos hc_pos (ua := u_fn μ T D r a) s
        have hf_eq : (fun s' => powWeight L (p_fn D r) * α * u_fn (μ + s' • (unitLTMat T).mulVec (stdBasis a)) T D r a /
              B0 (μ + s' • (unitLTMat T).mulVec (stdBasis a)) T D r) =
            fun s' => powWeight L (p_fn D r) * (α * (u_fn μ T D r a - s') / Real.sqrt (c_r + (u_fn μ T D r a - s') ^ 2)) := by
          ext s'; rw [hB0_shift s' r, hu_shift s' r]; simp [stdBasis]; ring
        have hder_eq : -(powWeight L (p_fn D r) *
              (α / B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r *
                (1 - (u_fn (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r a) ^ 2 /
                  (B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r) ^ 2))) =
            powWeight L (p_fn D r) *
              (-(α / Real.sqrt (c_r + (u_fn μ T D r a - s) ^ 2) *
                (1 - (u_fn μ T D r a - s) ^ 2 / (c_r + (u_fn μ T D r a - s) ^ 2)))) := by
          rw [hB0_shift s r, hu_shift s r]; simp only [Pi.sub_apply, Pi.smul_apply, stdBasis, if_true, smul_eq_mul, mul_one]
          rw [Real.sq_sqrt (by linarith [sq_nonneg (u_fn μ T D r a - s)])]; ring
        refine ⟨?_, ?_⟩
        · rw [hf_eq, hder_eq]; exact hd1.1.const_mul _
        · rw [hder_eq, abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
          have h1 : α / Real.sqrt c_r ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr hc_pos), ← Real.sqrt_sq hα_pos.le]
            exact Real.sqrt_le_sqrt hc_ge
          calc powWeight L (p_fn D r) * |_| ≤ 1 * 1 :=
                mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range D r).2]) (le_trans hd1.2 h1) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      have hF'_meas : ∀ s : ℝ, Measurable (fun r => -(powWeight L (p_fn D r) *
          (α / B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r *
            (1 - (u_fn (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r a) ^ 2 /
              (B0 (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D r) ^ 2)))) := fun s =>
        ((measurable_snd_fix hw_meas_3 ((μ, T), D)).mul
          ((measurable_const.div (measurable_snd_fix hB0_meas_3 ((μ + s • (unitLTMat T).mulVec (stdBasis a), T), D))).mul
            (measurable_const.sub (((measurable_snd_fix (hu_meas_3 a) ((μ + s • (unitLTMat T).mulVec (stdBasis a), T), D)).pow_const 2).div
              ((measurable_snd_fix hB0_meas_3 ((μ + s • (unitLTMat T).mulVec (stdBasis a), T), D)).pow_const 2))))).neg
      refine ⟨?_, ?_⟩
      · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ_R) (Metric.ball_mem_nhds t zero_lt_one)
          (Filter.Eventually.of_forall fun s =>
            (measurable_snd_fix (((hw_meas_3.mul measurable_const).mul (hu_meas_3 a)).div hB0_meas_3)
              ((μ + s • (unitLTMat T).mulVec (stdBasis a), T), D)).aestronglyMeasurable)
          (Integrable.of_bound
            (measurable_snd_fix (((hw_meas_3.mul measurable_const).mul (hu_meas_3 a)).div hB0_meas_3)
              ((μ + t • (unitLTMat T).mulVec (stdBasis a), T), D)).aestronglyMeasurable α
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hg_pt_le _ T D r))
          (hF'_meas t).aestronglyMeasurable
          (ae_of_all _ fun r s _ => by rw [Real.norm_eq_abs]; exact (hpt_d r s).2)
          (integrable_const 1)
          (ae_of_all _ fun r s _ => (hpt_d r s).1)).2
      · calc |g' t μ T D| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound (hF'_meas t).aestronglyMeasurable 1
              (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact (hpt_d r t).2)).abs (integrable_const 1) (fun r => (hpt_d r t).2)
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hst := priorM_translation_stein (n := n) (d := d) a hM_ge1 hα_pos.le zero_le_one
      hg_joint hg_bdd hg'_joint (fun μ T D t ht => (hg_diff_bdd μ T D t ht).1) (fun μ T D t ht => (hg_diff_bdd μ T D t ht).2)
    have hlhs_congr : (∫ p, ∫ Z, -(g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)) ∂μ0 ∂(priorM d M)) =
        ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R ∂μ0 ∂(priorM d M) := by
      refine integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun Z => ?_))
      dsimp only [g']; rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp only [zero_smul, add_zero, neg_neg]
    dsimp only [μ0] at hlhs_congr hst ⊢
    rwa [hlhs_congr] at hst
  -- Per-(μ, T) LHS lower bound via trace_control_unmixed + reverse_markov_prob: ≥ m / 100000
  have hlhs_per_p : ∀ p : Vec d × (LTIdx d → ℝ),
      (m : ℝ) / 100000 ≤
      ∑ a ∈ A0, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
        (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
          (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
            (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R ∂μ0 := by
    intro p
    set μ := p.1; set T := p.2; set Tmat := unitLTMat T
    have hdet : IsUnit Tmat.det := by rw [det_unitLTMat]; exact isUnit_one
    have hacc_p := hacc μ Tmat hdet
    -- Change variables D = affineDataset Tmat μ Z via gaussianSample_affine_map
    have hm_aff : Measurable (affineDataset (n := n) Tmat μ) :=
      measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
    let P_acc : (Fin n → Vec d) × R → ℝ := fun q =>
      p_fn (affineDataset Tmat μ q.1) q.2 *
        L_law.real {x : Vec d | euclidNorm (u_fn μ T (affineDataset Tmat μ q.1) q.2 +
          (CFC.sqrt (C_mat T (affineDataset Tmat μ q.1) q.2)).mulVec x) ≤ α}
    have hP_acc_range : ∀ q, 0 ≤ P_acc q ∧ P_acc q ≤ 1 := fun q => by
      dsimp only [P_acc]
      have hpr1 : L_law.real {x : Vec d | euclidNorm (u_fn μ T (affineDataset Tmat μ q.1) q.2 +
          (CFC.sqrt (C_mat T (affineDataset Tmat μ q.1) q.2)).mulVec x) ≤ α} ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
      exact ⟨mul_nonneg (hp_range _ _).1 measureReal_nonneg, mul_le_one₀ (hp_range _ _).2 measureReal_nonneg hpr1⟩
    -- Sum over a ∈ A0 inside the integral
    have hint_a_r : ∀ a ∈ A0, ∀ Z, Integrable (fun r => powWeight L (p_fn (affineDataset Tmat μ Z) r) *
        (α / B0 μ T (affineDataset Tmat μ Z) r *
          (1 - (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 /
            (B0 μ T (affineDataset Tmat μ Z) r) ^ 2))) ρ_R := fun a ha Z => by
      have hm : Measurable (fun r => powWeight L (p_fn (affineDataset Tmat μ Z) r) *
          (α / B0 μ T (affineDataset Tmat μ Z) r *
            (1 - (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 /
              (B0 μ T (affineDataset Tmat μ Z) r) ^ 2))) := by
        have hdiv : Measurable (fun r => (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 /
            (B0 μ T (affineDataset Tmat μ Z) r) ^ 2) :=
          ((measurable_snd_fix (hu_meas_3 a) ((μ, T), affineDataset Tmat μ Z)).pow_const 2).div
            ((measurable_snd_fix hB0_meas_3 ((μ, T), affineDataset Tmat μ Z)).pow_const 2)
        exact (measurable_snd_fix hw_meas_3 ((μ, T), affineDataset Tmat μ Z)).mul
          ((measurable_const.div (measurable_snd_fix hB0_meas_3 ((μ, T), affineDataset Tmat μ Z))).mul
            (measurable_const.sub hdiv))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun r => ?_)
      have hB_ge : α ≤ B0 μ T (affineDataset Tmat μ Z) r := by
        rw [← Real.sqrt_sq hα_pos.le]; dsimp only [B0]
        exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r)), blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ Z) r)])
      have hfrac_le : (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 / (B0 μ T (affineDataset Tmat μ Z) r) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
        have h1 : (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 ≤ blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) :=
          Finset.single_le_sum (fun k _ => sq_nonneg _) ha
        linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r))]
      rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (mul_nonneg (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) (by linarith)))]
      calc _ ≤ 1 * (1 * 1) := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2])
            (mul_le_mul ((div_le_one (hB0_pos _ _ _ _)).mpr hB_ge) (by linarith [div_nonneg (sq_nonneg (u_fn μ T (affineDataset Tmat μ Z) r a)) (sq_nonneg (B0 μ T (affineDataset Tmat μ Z) r))])
              (by linarith) zero_le_one)
            (mul_nonneg (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) (by linarith)) zero_le_one
        _ = 1 := by ring
    have hsum_in : (∑ a ∈ A0, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset Tmat μ Z) r) *
          (α / B0 μ T (affineDataset Tmat μ Z) r *
            (1 - (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 /
              (B0 μ T (affineDataset Tmat μ Z) r) ^ 2)) ∂ρ_R ∂μ0) =
        ∫ q : (Fin n → Vec d) × R, powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
          (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
          ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
            (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2) ∂(μ0.prod ρ_R) := by
      have hint_a_Z : ∀ a ∈ A0, Integrable (fun Z => ∫ r, powWeight L (p_fn (affineDataset Tmat μ Z) r) *
          (α / B0 μ T (affineDataset Tmat μ Z) r *
            (1 - (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 /
              (B0 μ T (affineDataset Tmat μ Z) r) ^ 2)) ∂ρ_R) μ0 := fun a ha => by
        have hm1 : Measurable (fun q : (Fin n → Vec d) × R => powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
            (α / B0 μ T (affineDataset Tmat μ q.1) q.2 *
              (1 - (u_fn μ T (affineDataset Tmat μ q.1) q.2 a) ^ 2 /
                (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2))) := by
          have hdiv : Measurable (fun q : (Fin n → Vec d) × R =>
              (u_fn μ T (affineDataset Tmat μ q.1) q.2 a) ^ 2 /
                (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2) :=
            (((hu_meas_3 a).comp (haff_p (μ, T))).pow_const 2).div
              ((hB0_meas_3.comp (haff_p (μ, T))).pow_const 2)
          exact (hw_meas_3.comp (haff_p (μ, T))).mul
            ((measurable_const.div (hB0_meas_3.comp (haff_p (μ, T)))).mul
              (measurable_const.sub hdiv))
        have hmZ := measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
              (α / B0 μ T (affineDataset Tmat μ q.1) q.2 *
                (1 - (u_fn μ T (affineDataset Tmat μ q.1) q.2 a) ^ 2 /
                  (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2))) (ν := ρ_R) hm1
        refine Integrable.of_bound hmZ.aestronglyMeasurable 1 (ae_of_all _ fun Z => ?_)
        have hB_ge : ∀ r, α ≤ B0 μ T (affineDataset Tmat μ Z) r := fun r => by
          rw [← Real.sqrt_sq hα_pos.le]; dsimp only [B0]
          exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r)), blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ Z) r)])
        have hfrac_le : ∀ r, (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 / (B0 μ T (affineDataset Tmat μ Z) r) ^ 2 ≤ 1 := fun r => by
          rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
          have h1 : (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 ≤ blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) :=
            Finset.single_le_sum (fun k _ => sq_nonneg _) ha
          linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r))]
        rw [Real.norm_of_nonneg (integral_nonneg fun r => mul_nonneg (powWeight_nonneg L _) (mul_nonneg (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) (by linarith [hfrac_le r])))]
        calc _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (hint_a_r a ha Z) (integrable_const 1) fun r => by
              calc _ ≤ 1 * (1 * 1) := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2])
                    (mul_le_mul ((div_le_one (hB0_pos _ _ _ _)).mpr (hB_ge r)) (by linarith [div_nonneg (sq_nonneg (u_fn μ T (affineDataset Tmat μ Z) r a)) (sq_nonneg (B0 μ T (affineDataset Tmat μ Z) r))])
                      (by linarith [hfrac_le r]) zero_le_one)
                    (mul_nonneg (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) (by linarith [hfrac_le r])) zero_le_one
                _ = 1 := by ring
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hint_prod : Integrable (fun q : (Fin n → Vec d) × R =>
          powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
            (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
            ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
              (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2)) (μ0.prod ρ_R) := by
        have hm : Measurable (fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
              (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
              ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
                (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2)) :=
          ((hw_meas_3.comp (haff_p (μ, T))).mul
            (measurable_const.div (hB0_meas_3.comp (haff_p (μ, T))))).mul
            (measurable_const.sub ((Finset.measurable_sum A0 fun a _ =>
              ((hu_meas_3 a).comp (haff_p (μ, T))).pow_const 2).div
              ((hB0_meas_3.comp (haff_p (μ, T))).pow_const 2)))
        refine Integrable.of_bound hm.aestronglyMeasurable (m : ℝ) (ae_of_all _ fun q => ?_)
        have hB_ge : α ≤ B0 μ T (affineDataset Tmat μ q.1) q.2 := by
          rw [← Real.sqrt_sq hα_pos.le]; dsimp only [B0]
          exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ q.1) q.2)), blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2)])
        have hfrac_le : blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) / (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
          linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ q.1) q.2))]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (powWeight_nonneg L _) (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le)) (by linarith))]
        calc _ ≤ (1 * 1) * (m : ℝ) := mul_le_mul
              (mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2]) ((div_le_one (hB0_pos _ _ _ _)).mpr hB_ge)
                (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) zero_le_one)
              (by linarith [div_nonneg (blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2)) (sq_nonneg (B0 μ T (affineDataset Tmat μ q.1) q.2))])
              (by linarith) (by norm_num)
          _ = (m : ℝ) := by ring
      rw [← integral_finset_sum' A0 hint_a_Z, integral_prod _ hint_prod]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      dsimp only
      rw [← integral_finset_sum' A0 (fun a ha => hint_a_r a ha Z)]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only
      have h1 : (∑ a ∈ A0, powWeight L (p_fn (affineDataset Tmat μ Z) r) *
          (α / B0 μ T (affineDataset Tmat μ Z) r *
            (1 - (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 / (B0 μ T (affineDataset Tmat μ Z) r) ^ 2))) =
          powWeight L (p_fn (affineDataset Tmat μ Z) r) * (α / B0 μ T (affineDataset Tmat μ Z) r) *
            (∑ a ∈ A0, (1 - (u_fn μ T (affineDataset Tmat μ Z) r a) ^ 2 / (B0 μ T (affineDataset Tmat μ Z) r) ^ 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hA0_card, ← Finset.sum_div]
      rfl
    rw [hsum_in]
    -- Lower bound integrand pointwise by (m / 20000) * (P_acc q - 7/12) / (5/12) — NO measurability of {P_acc ≥ 7/12} needed!!
    -- WAIT: P_acc q ≤ 1, so (P_acc q - 7/12) / (5/12) ≤ 1 when P_acc q ≥ 7/12, and ≤ 0 when P_acc q < 7/12!
    -- So for EVERY q : (Fin n → Vec d) × R:
    --   integrand q ≥ (m / 20000) * ((P_acc q - 7/12) / (5/12))!
    -- Integrating both sides over μ0 × ρ_R gives:
    --   LHS ≥ (m / 20000) * ((2/3 - 7/12) / (5/12)) = (m / 20000) * (1/5) = m / 100000!!
    have hpt_lb : ∀ q : (Fin n → Vec d) × R,
        ((m : ℝ) / 20000) * ((P_acc q - 7 / 12) / (5 / 12)) ≤
        powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
          (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
          ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
            (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2) := by
      intro q
      have hfrac_le : blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
          (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
        linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ q.1) q.2))]
      have hm_ge4r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      have hrhs_nn : 0 ≤ powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
          (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
          ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
            (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2) :=
        mul_nonneg (mul_nonneg (powWeight_nonneg L _) (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le)) (by linarith)
      by_cases hP : (7 / 12 : ℝ) ≤ P_acc q
      · have htc := trace_control_unmixed hL_nd hL_iso hL_sym hL_lc
          (hp_range (affineDataset Tmat μ q.1) q.2) hα_pos (u_fn μ T (affineDataset Tmat μ q.1) q.2) (hC_psd T (affineDataset Tmat μ q.1) q.2) hP
        have hw_half : (1 / 2 : ℝ) ≤ powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) :=
          powWeight_ge_half hL (by linarith [htc.1])
        have hB_le : B0 μ T (affineDataset Tmat μ q.1) q.2 ≤ 4000 * α := by
          have hbn : blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) ≤ α ^ 2 := by
            have h1 := blockNormSq_le_euclidNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2)
            have h2 : euclidNormSq (u_fn μ T (affineDataset Tmat μ q.1) q.2) ≤ α ^ 2 := by
              rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg _) htc.2.1 2
            exact le_trans h1 h2
          dsimp only [B0]
          calc Real.sqrt (α ^ 2 + (500 : ℝ) ^ 2 * (C_mat T (affineDataset Tmat μ q.1) q.2).trace +
                  blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2))
              ≤ Real.sqrt ((4000 * α) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [htc.2.2])
            _ = 4000 * α := Real.sqrt_sq (by positivity)
        have hαB : (1 / 4000 : ℝ) ≤ α / B0 μ T (affineDataset Tmat μ q.1) q.2 := by
          rw [div_le_div_iff₀ (by norm_num) (hB0_pos _ _ _ _)]; linarith
        have hfac_le1 : (P_acc q - 7 / 12) / (5 / 12) ≤ 1 := by
          rw [div_le_one (by norm_num)]; linarith [(hP_acc_range q).2]
        calc ((m : ℝ) / 20000) * ((P_acc q - 7 / 12) / (5 / 12))
            ≤ (m : ℝ) / 20000 := mul_le_of_le_one_right (by positivity) hfac_le1
          _ ≤ (1 / 2) * (1 / 4000) * ((m : ℝ) - 1) := by linarith
          _ ≤ powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
              (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
              ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
                (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2) := by
            refine mul_le_mul (mul_le_mul hw_half hαB (by norm_num) (powWeight_nonneg L _))
              (by linarith) (by linarith) (mul_nonneg (powWeight_nonneg L _) (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le))
      · push Not at hP
        have hneg : ((m : ℝ) / 20000) * ((P_acc q - 7 / 12) / (5 / 12)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        linarith
    -- Integrate hpt_lb over μ0 × ρ_R (using hacc_p via gaussianSample_affine_map!)
    -- Actually, even simpler: integrate over r first, then Z, using `integral_mono`? Wait: we only need
    -- `∫ Z, ∫ r, P_acc (Z, r) ∂ρ_R ∂μ0 ≥ 2/3`! Let's check measurability of P_acc or just use `hacc_p` directly!
    have hacc_Z : (2 / 3 : ℝ) ≤ ∫ Z, ∫ r, P_acc (Z, r) ∂ρ_R ∂μ0 := by
      -- By gaussianSample_affine_map: gaussianSampleMeasure n d μ Tmat = Measure.map (affineDataset Tmat μ) μ0!
      have hmap_eq : gaussianSampleMeasure n d μ Tmat = Measure.map (affineDataset Tmat μ) μ0 :=
        (gaussianSample_affine_map Tmat μ).symm
      rw [hmap_eq] at hacc_p
      -- Wait: to apply integral_map, we need AEStronglyMeasurable of `D ↦ ∫ r, ... ∂ρ_R`.
      -- Notice `D ↦ ∫ r, P(D, r) ∂ρ_R` is in `[0, 1]`; wait: is `L_law.real {x | ‖u + √C x‖ ≤ α}` measurable in `(D, r)`?
      -- Let's check! `L_law.real {x | ‖u + √C x‖ ≤ α} = ∫ x, indicator {‖u + √C x‖ ≤ α} 1 ∂L_law`, which is measurable by
      -- `measurable_integral_prod_right` if `CFC.sqrt` is measurable — wait: `CFC.sqrt` is continuous on PSD matrices!
      -- Even simpler: by `integral_map_of_stronglyMeasurable`? No, `hacc_p` ALREADY integrates `f` wrt `Measure.map (affineDataset Tmat μ) μ0`!
      -- If `f` is NOT AEStronglyMeasurable, `∫ D, f D ∂(Measure.map ...)` is 0 < 2/3, contradiction!
      -- YES!! `by_contra` / `MeasureTheory.integral_undef` gives `AEStronglyMeasurable` FOR FREE from `2/3 ≤ ∫ ...`!!
      let fD : (Fin n → Vec d) → ℝ := fun D =>
        ∫ r, p_fn D r * L_law.real {x : Vec d | euclidNorm (Tmat⁻¹.mulVec (b_fn D r - μ) +
          (CFC.sqrt (Tmat⁻¹ * V_fn D r * Matrix.transpose Tmat⁻¹)).mulVec x) ≤ α} ∂ρ_R
      have hfD_int : Integrable fD (Measure.map (affineDataset Tmat μ) μ0) := by
        by_contra hni
        have h0 : (∫ D, fD D ∂(Measure.map (affineDataset Tmat μ) μ0)) = 0 := integral_undef hni
        linarith
      have hmap_int := integral_map hm_aff.aemeasurable hfD_int.aestronglyMeasurable
      rw [← hmap_int]; exact hacc_p
    -- Now for each Z, `∫ r, ((m/20000) * ((P_acc (Z, r) - 7/12) / (5/12))) ∂ρ_R ≤ ∫ r, integrand (Z, r) ∂ρ_R`
    have hper_Z : ∀ Z,
        ((m : ℝ) / 20000) * (((∫ r, P_acc (Z, r) ∂ρ_R) - 7 / 12) / (5 / 12)) ≤
        ∫ r, powWeight L (p_fn (affineDataset Tmat μ Z) r) *
          (α / B0 μ T (affineDataset Tmat μ Z) r) *
          ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) /
            (B0 μ T (affineDataset Tmat μ Z) r) ^ 2) ∂ρ_R := by
      intro Z
      have hint_rhs_r : Integrable (fun r => powWeight L (p_fn (affineDataset Tmat μ Z) r) *
          (α / B0 μ T (affineDataset Tmat μ Z) r) *
          ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) /
            (B0 μ T (affineDataset Tmat μ Z) r) ^ 2)) ρ_R := by
        have hm : Measurable (fun r => powWeight L (p_fn (affineDataset Tmat μ Z) r) *
            (α / B0 μ T (affineDataset Tmat μ Z) r) *
            ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) /
              (B0 μ T (affineDataset Tmat μ Z) r) ^ 2)) :=
          ((measurable_snd_fix hw_meas_3 ((μ, T), affineDataset Tmat μ Z)).mul
            (measurable_const.div (measurable_snd_fix hB0_meas_3 ((μ, T), affineDataset Tmat μ Z)))).mul
            (measurable_const.sub ((Finset.measurable_sum A0 fun a _ =>
              (measurable_snd_fix (hu_meas_3 a) ((μ, T), affineDataset Tmat μ Z)).pow_const 2).div
              ((measurable_snd_fix hB0_meas_3 ((μ, T), affineDataset Tmat μ Z)).pow_const 2)))
        refine Integrable.of_bound hm.aestronglyMeasurable (m : ℝ) (ae_of_all _ fun r => ?_)
        have hB_ge : α ≤ B0 μ T (affineDataset Tmat μ Z) r := by
          rw [← Real.sqrt_sq hα_pos.le]; dsimp only [B0]
          exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r)), blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ Z) r)])
        have hfrac_le : blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) / (B0 μ T (affineDataset Tmat μ Z) r) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
          linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r))]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (powWeight_nonneg L _) (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le)) (by linarith))]
        calc _ ≤ (1 * 1) * (m : ℝ) := mul_le_mul
              (mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2]) ((div_le_one (hB0_pos _ _ _ _)).mpr hB_ge)
                (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) zero_le_one)
              (by linarith [div_nonneg (blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ Z) r)) (sq_nonneg (B0 μ T (affineDataset Tmat μ Z) r))])
              (by linarith) (by norm_num)
          _ = (m : ℝ) := by ring
      by_cases hP_int : Integrable (fun r => P_acc (Z, r)) ρ_R
      · have hint_lhs_r : Integrable (fun r => ((m : ℝ) / 20000) * ((P_acc (Z, r) - 7 / 12) / (5 / 12))) ρ_R :=
          ((hP_int.sub (integrable_const _)).div_const _).const_mul _
        have h1 := integral_mono hint_lhs_r hint_rhs_r (fun r => hpt_lb (Z, r))
        rw [integral_const_mul, integral_div, integral_sub hP_int (integrable_const _),
            integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1
        exact h1
      · rw [integral_undef hP_int]
        have hneg : ((m : ℝ) / 20000) * ((0 - 7 / 12) / (5 / 12)) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hnn : 0 ≤ ∫ r, powWeight L (p_fn (affineDataset Tmat μ Z) r) *
            (α / B0 μ T (affineDataset Tmat μ Z) r) *
            ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) /
              (B0 μ T (affineDataset Tmat μ Z) r) ^ 2) ∂ρ_R :=
          integral_nonneg fun r => by
            have hfrac_le : blockNormSq A0 (u_fn μ T (affineDataset Tmat μ Z) r) / (B0 μ T (affineDataset Tmat μ Z) r) ^ 2 ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
              linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ Z) r))]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            exact mul_nonneg (mul_nonneg (powWeight_nonneg L _) (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le)) (by linarith)
        linarith
    -- Integrate hper_Z over μ0!
    have hint_P_Z : Integrable (fun Z => ∫ r, P_acc (Z, r) ∂ρ_R) μ0 := by
      by_contra hni; have h0 := integral_undef hni; linarith
    have hint_prod : Integrable (fun q : (Fin n → Vec d) × R =>
        powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
          (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
          ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
            (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2)) (μ0.prod ρ_R) := by
      have hm : Measurable (fun q : (Fin n → Vec d) × R =>
          powWeight L (p_fn (affineDataset Tmat μ q.1) q.2) *
            (α / B0 μ T (affineDataset Tmat μ q.1) q.2) *
            ((m : ℝ) - blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) /
              (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2)) :=
        ((hw_meas_3.comp (haff_p (μ, T))).mul
          (measurable_const.div (hB0_meas_3.comp (haff_p (μ, T))))).mul
          (measurable_const.sub ((Finset.measurable_sum A0 fun a _ =>
            ((hu_meas_3 a).comp (haff_p (μ, T))).pow_const 2).div
            ((hB0_meas_3.comp (haff_p (μ, T))).pow_const 2)))
      refine Integrable.of_bound hm.aestronglyMeasurable (m : ℝ) (ae_of_all _ fun q => ?_)
      have hB_ge : α ≤ B0 μ T (affineDataset Tmat μ q.1) q.2 := by
        rw [← Real.sqrt_sq hα_pos.le]; dsimp only [B0]
        exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ q.1) q.2)), blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2)])
      have hfrac_le : blockNormSq A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2) / (B0 μ T (affineDataset Tmat μ q.1) q.2) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
        linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd T (affineDataset Tmat μ q.1) q.2))]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (powWeight_nonneg L _) (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le)) (by linarith))]
      calc _ ≤ (1 * 1) * (m : ℝ) := mul_le_mul
            (mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ q.1) q.2).2]) ((div_le_one (hB0_pos _ _ _ _)).mpr hB_ge)
              (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) zero_le_one)
            (by linarith [div_nonneg (blockNormSq_nonneg A0 (u_fn μ T (affineDataset Tmat μ q.1) q.2)) (sq_nonneg (B0 μ T (affineDataset Tmat μ q.1) q.2))])
            (by linarith) (by norm_num)
        _ = (m : ℝ) := by ring
    rw [integral_prod _ hint_prod]
    have hmono := integral_mono (((hint_P_Z.sub (integrable_const _)).div_const _).const_mul _)
      hint_prod.integral_prod_left hper_Z
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_const_mul, integral_div, integral_sub hint_P_Z (integrable_const _),
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
    calc (m : ℝ) / 100000 = ((m : ℝ) / 20000) * ((2 / 3 - 7 / 12) / (5 / 12)) := by ring
      _ ≤ ((m : ℝ) / 20000) * (((∫ Z, ∫ r, P_acc (Z, r) ∂ρ_R ∂μ0) - 7 / 12) / (5 / 12)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by norm_num)) (by positivity)
      _ ≤ _ := hmono
  -- Combine hcoord_trans, hlhs_per_p, and fixed_p_block_trans_rhs_le!
  have htrans_combined : (m : ℝ) / 100000 ≤
      (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (QA0 + τ)) +
        4 * α * Real.sqrt (m : ℝ) * bad_prob) + (m : ℝ) * α * (d : ℝ) / M := by
    have hsum_st : (∑ a ∈ A0, ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R ∂μ0 ∂(priorM d M)) ≤
        (∑ a ∈ A0, ∫ p, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
          u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
          B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(priorM d M)) +
        (m : ℝ) * α * (d : ℝ) / M := by
      have h1 := Finset.sum_le_sum fun a ha => hcoord_trans a ha
      rw [Finset.sum_add_distrib, Finset.sum_const, hA0_card, nsmul_eq_mul] at h1
      simpa [mul_div_assoc, mul_assoc] using h1
    -- Swap ∑ a ∈ A0 inside ∫ p on both sides
    have hint_L_p : ∀ a ∈ A0, Integrable (fun p : Vec d × (LTIdx d → ℝ) =>
        ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R ∂μ0) (priorM d M) := fun a ha => by
      have hm1 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
            (α / B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 *
              (1 - (u_fn q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a) ^ 2 /
                (B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) ^ 2))) := by
        have hdiv : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
            (u_fn q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a) ^ 2 /
              (B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) ^ 2) :=
          (((hu_meas_3 a).comp haff_all).pow_const 2).div ((hB0_meas_3.comp haff_all).pow_const 2)
        exact (hw_meas_3.comp haff_all).mul
          ((measurable_const.div (hB0_meas_3.comp haff_all)).mul (measurable_const.sub hdiv))
      have hm2 := measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
            (α / B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 *
              (1 - (u_fn q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a) ^ 2 /
                (B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) ^ 2))) (ν := ρ_R) hm1
      have hm3 := measurable_integral_prod_right
        (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
          ∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) *
            (α / B0 q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r *
              (1 - (u_fn q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r a) ^ 2 /
                (B0 q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) ^ 2)) ∂ρ_R) (ν := μ0) hm2
      refine Integrable.of_bound hm3.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
      have hpt : ∀ Z r, 0 ≤ powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∧
          powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ≤ 1 := fun Z r => by
        have hB_ge : α ≤ B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r := by
          rw [← Real.sqrt_sq hα_pos.le]; dsimp only [B0]
          exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r)), blockNormSq_nonneg A0 (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r)])
        have hfrac_le : (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 / (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (hB0_pos _ _ _ _)), hB0_sq]
          have h1 : (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 ≤ blockNormSq A0 (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) :=
            Finset.single_le_sum (fun k _ => sq_nonneg _) ha
          linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r))]
        refine ⟨mul_nonneg (powWeight_nonneg L _) (mul_nonneg (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) (by linarith)), ?_⟩
        calc _ ≤ 1 * (1 * 1) := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2])
              (mul_le_mul ((div_le_one (hB0_pos _ _ _ _)).mpr hB_ge) (by linarith [div_nonneg (sq_nonneg (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a)) (sq_nonneg (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r))])
                (by linarith) zero_le_one)
              (mul_nonneg (div_nonneg hα_pos.le (hB0_pos _ _ _ _).le) (by linarith)) zero_le_one
          _ = 1 := by ring
      rw [Real.norm_of_nonneg (integral_nonneg fun Z => integral_nonneg fun r => (hpt Z r).1)]
      have hZ_le1 : ∀ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
            (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
              (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R) ≤ 1 := fun Z => by
        calc _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
              (measurable_snd_fix hm1 (p, Z)).aestronglyMeasurable 1 (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hpt Z r).1]; exact (hpt Z r).2))
              (integrable_const 1) (fun r => (hpt Z r).2)
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      calc _ ≤ ∫ _Z, (1 : ℝ) ∂μ0 := integral_mono (Integrable.of_bound
            (measurable_snd_fix hm2 p).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
              rw [Real.norm_of_nonneg (integral_nonneg fun r => (hpt Z r).1)]; exact hZ_le1 Z))
            (integrable_const 1) hZ_le1
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hint_R_p : ∀ a ∈ A0, Integrable (fun p : Vec d × (LTIdx d → ℝ) =>
        ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
          u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
          B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) (priorM d M) := fun a ha => by
      have hm1 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) * α *
            u_fn q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a /
            B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) := by
        have hw_a : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2)) := by
          simpa [Function.comp_def] using hw_meas_3.comp haff_all
        have hu_a : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
            u_fn q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a) := by
          simpa [Function.comp_def] using (hu_meas_3 a).comp haff_all
        have hB_a : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
            B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) := by
          simpa [Function.comp_def] using hB0_meas_3.comp haff_all
        exact ((hw_a.mul measurable_const).mul hu_a).div hB_a
      have hm2 := measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) * α *
            u_fn q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a /
            B0 q.1.1.1 q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) (ν := ρ_R) hm1
      have hm_sc : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i a) :=
        Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)
      have hm3 := measurable_integral_prod_right
        (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
          (∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) * α *
            u_fn q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r a /
            B0 q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r ∂ρ_R) * (∑ i : Fin n, q.2 i a)) (ν := μ0)
        (Measurable.mul (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
          ∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) * α *
            u_fn q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r a /
            B0 q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r ∂ρ_R)
          (g := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i a) hm2 hm_sc)
      have hint_Z_sc : Integrable (fun Z : Fin n → Vec d => α * |∑ i : Fin n, Z i a|) μ0 := by
        have h1 : Integrable (fun Z : Fin n → Vec d => ∑ i : Fin n, |Z i a|) μ0 :=
          integrable_finset_sum' Finset.univ fun i _ => by
            have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
              dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
              exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
            exact (hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)).abs
        refine (h1.const_mul α).mono' (measurable_const.mul (continuous_abs.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp (measurable_pi_apply i)))).aestronglyMeasurable
          (ae_of_all _ fun Z => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα_pos.le)
      refine Integrable.of_bound hm3.aestronglyMeasurable (∫ Z, α * |∑ i : Fin n, Z i a| ∂μ0) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      have hbar_le : ∀ Z, |∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
          u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
          B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r ∂ρ_R| ≤ α := fun Z => by
        have hpt : ∀ r, |powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
            u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
            B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r| ≤ α := fun r => by
          rw [abs_div, abs_of_pos (hB0_pos _ _ _ _), abs_mul, abs_mul, abs_of_nonneg (powWeight_nonneg L _), abs_of_pos hα_pos, div_le_iff₀ (hB0_pos _ _ _ _)]
          have hu_le : |u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a| ≤ B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r := by
            rw [← Real.sqrt_sq_eq_abs]; dsimp only [B0]
            exact Real.sqrt_le_sqrt (by
              have h1 : (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 ≤ blockNormSq A0 (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) :=
                Finset.single_le_sum (fun k _ => sq_nonneg _) ha
              linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hC_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r))])
          have hw1 : powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) ≤ 1 := by
            linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]
          calc powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
                |u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a|
              ≤ 1 * α * B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r :=
                mul_le_mul (mul_le_mul_of_nonneg_right hw1 hα_pos.le) hu_le (abs_nonneg _) (by positivity)
            _ = α * B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r := by ring
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, α ∂ρ_R := integral_mono (Integrable.of_bound (measurable_snd_fix hm1 (p, Z)).aestronglyMeasurable α
              (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hpt r)).abs (integrable_const α) hpt
          _ = α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      calc |∫ Z, _ ∂μ0| ≤ ∫ Z, |_| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ Z, α * |∑ i : Fin n, Z i a| ∂μ0 := integral_mono
            (hint_Z_sc.mono' ((measurable_snd_fix hm2 p).mul (Finset.measurable_sum Finset.univ fun i _ =>
              (measurable_pi_apply a).comp (measurable_pi_apply i))).aestronglyMeasurable
              (ae_of_all _ fun Z => by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hbar_le Z) (abs_nonneg _))).abs
            hint_Z_sc (fun Z => by dsimp only [Pi.mul_apply]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbar_le Z) (abs_nonneg _))
    have hL_ge : (m : ℝ) / 100000 ≤ ∑ a ∈ A0, ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
        (α / B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r *
          (1 - (u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a) ^ 2 /
            (B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ^ 2)) ∂ρ_R ∂μ0 ∂(priorM d M) := by
      rw [← integral_finset_sum' A0 hint_L_p]
      calc (m : ℝ) / 100000 = ∫ _p, ((m : ℝ) / 100000) ∂(priorM d M) := by
            rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        _ ≤ _ := integral_mono (integrable_const _) (integrable_finset_sum' A0 hint_L_p) hlhs_per_p
    have hR_le : (∑ a ∈ A0, ∫ p, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
          u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
          B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(priorM d M)) ≤
        (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (QA0 + τ)) +
          4 * α * Real.sqrt (m : ℝ) * bad_prob) := by
      rw [← integral_finset_sum' A0 hint_R_p]
      have hper_p : ∀ p : Vec d × (LTIdx d → ℝ),
          (∑ a ∈ A0, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * α *
            u_fn p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a /
            B0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) ≤
          (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA0_pt p + τ)) +
            4 * α * Real.sqrt (m : ℝ) * bad_prob) := fun p => by
        have hG_sens' : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
            0 < max (powWeight L (p_fn D r)) (powWeight L (p_fn D' r)) →
            0 < p_fn D r ∧ 0 < p_fn D' r ∧ |Real.log (p_fn D r / p_fn D' r)| ≤ 2 * ε ∧
            (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ (160 * ε / L) * dot v ((V_fn D' r).mulVec v)) ∧
            (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ (64 * ε * tL / L) * Real.sqrt (dot v ((V_fn D' r).mulVec v))) := by
          intro D D' r hnb hrG hmaxw
          have hmaxp : Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) := by
            rcases lt_max_iff.mp hmaxw with h1 | h1
            · exact lt_max_of_lt_left ((powWeight_pos_iff hL).mp h1)
            · exact lt_max_of_lt_right ((powWeight_pos_iff hL).mp h1)
          obtain ⟨⟨h1, h2⟩, hV, hb⟩ := hG_sens D D' hnb r hrG hmaxp
          have hmax_pos : 0 < max (p_fn D r) (p_fn D' r) := lt_trans (Real.exp_pos _) hmaxp
          have hp_pos : 0 < p_fn D r := by
            rcases lt_max_iff.mp hmax_pos with h | h
            · exact h
            · by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * ε)).le hle]
          have hp'_pos : 0 < p_fn D' r := by
            rcases lt_max_iff.mp hmax_pos with h | h
            · by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * ε)).le hle]
            · exact h
          have hlog : |Real.log (p_fn D r / p_fn D' r)| ≤ 2 * ε := by
            rw [abs_le]; constructor
            · rw [Real.log_div hp_pos.ne' hp'_pos.ne']
              have h3 : Real.log (p_fn D' r / p_fn D r) ≤ 2 * ε := by
                rw [Real.log_le_iff_le_exp (div_pos hp'_pos hp_pos), div_le_iff₀ hp_pos]; exact h2
              rw [Real.log_div hp'_pos.ne' hp_pos.ne'] at h3; linarith
            · rw [Real.log_le_iff_le_exp (div_pos hp_pos hp'_pos), div_le_iff₀ hp'_pos]; exact h1
          exact ⟨hp_pos, hp'_pos, hlog, hV, hb⟩
        have h1 := fixed_p_block_trans_rhs_le hL hα_pos hε_pos hε_hi htL_pos hη_K hbad_nn
          ρ_R p_fn b_fn V_fn hp_meas hb_meas hV_meas hp_range hV_psd G hG_meas hG_bad hG_sens' p.1 p.2 A0
        simpa only [hA0_card] using h1
      have hτ1 : τ ≤ 1 := by
        dsimp only [τ]; rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
      have hsqrt_int : Integrable (fun p : Vec d × (LTIdx d → ℝ) => Real.sqrt (qA0_pt p + τ)) (priorM d M) := by
        refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp ((hqA0_meas).add measurable_const)).aestronglyMeasurable 2
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (qA0_pt p + τ) ≤ Real.sqrt (2 * 2) := Real.sqrt_le_sqrt (by linarith [(hqA0_range p).2])
          _ = 2 := Real.sqrt_mul_self (by norm_num)
      have hI_eq : (∫ p, (qA0_pt p + τ) ∂(priorM d M)) = QA0 + τ := by
        rw [integral_add (Integrable.of_bound (hqA0_meas).aestronglyMeasurable 1 (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (hqA0_range p).1]; exact (hqA0_range p).2))
          (integrable_const τ), integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hqA0_add_meas : Measurable (fun p : Vec d × (LTIdx d → ℝ) => qA0_pt p + τ) :=
        hqA0_meas.add measurable_const
      have hjen := integral_sqrt_le (ν := priorM d M)
        (Integrable.of_bound hqA0_add_meas.aestronglyMeasurable 2
          (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (by linarith [(hqA0_range p).1])]; linarith [(hqA0_range p).2]))
        (fun p => by linarith [(hqA0_range p).1])
        hsqrt_int.aestronglyMeasurable
        (by rw [hI_eq]; linarith [(hQA0_range).1])
      rw [hI_eq] at hjen
      have hrhs_int : Integrable (fun p => (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA0_pt p + τ)) +
          4 * α * Real.sqrt (m : ℝ) * bad_prob)) (priorM d M) :=
        (((hsqrt_int.const_mul ((n : ℝ) * (778 * α * ε * (tL / L)))).add
          (integrable_const ((n : ℝ) * (778 * α * ε * r_exp + 4 * α * Real.sqrt (m : ℝ) * bad_prob)))).congr
          (ae_of_all _ fun p => by dsimp only [Pi.add_apply]; ring))
      have hmono := integral_mono (integrable_finset_sum' A0 hint_R_p) hrhs_int hper_p
      have hrew : (∫ p, (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA0_pt p + τ)) +
            4 * α * Real.sqrt (m : ℝ) * bad_prob) ∂(priorM d M)) =
          (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * (∫ p, Real.sqrt (qA0_pt p + τ) ∂(priorM d M))) +
            4 * α * Real.sqrt (m : ℝ) * bad_prob) := by
        have h1 : (fun p => (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA0_pt p + τ)) +
            4 * α * Real.sqrt (m : ℝ) * bad_prob)) =
            fun p => ((n : ℝ) * (778 * α * ε * (tL / L))) * Real.sqrt (qA0_pt p + τ) +
              ((n : ℝ) * (778 * α * ε * r_exp + 4 * α * Real.sqrt (m : ℝ) * bad_prob)) := by ext p; ring
        rw [h1, integral_add (hsqrt_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
      rw [hrew] at hmono
      have hstep := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl r_exp) (mul_le_mul_of_nonneg_left hjen (div_nonneg htL_pos.le hL_pos.le)))
          (by positivity : (0 : ℝ) ≤ 778 * α * ε)) (le_refl (4 * α * Real.sqrt (m : ℝ) * bad_prob))) (Nat.cast_nonneg n)
      exact le_trans hmono hstep
    linarith
  exact htrans_combined

set_option maxHeartbeats 1600000 in
private lemma unknown_cov_shear_ineq {n d m : ℕ} {R : Type*} [MeasurableSpace R]
    (Aj Aj1 : Finset (Fin d)) (hAj_card : Aj.card = m) (hAj1_card : Aj1.card = m) (hm_ge4 : 4 ≤ m)
    (hord : ∀ a ∈ Aj, ∀ b ∈ Aj1, a < b)
    {α ε L bad_prob M : ℝ} (hα_pos : 0 < α) (hε_pos : 0 < ε) (hε_hi : ε ≤ 1)
    (hL : 640 ≤ L) (hbad_nn : 0 ≤ bad_prob) (hM_ge1 : 1 ≤ M)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_p : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      p_fn D r ≤ Real.exp (2 * ε) * p_fn D' r ∧ p_fn D' r ≤ Real.exp (2 * ε) * p_fn D r)
    (hG_V : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      ∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ (160 * ε / L) * dot v ((V_fn D' r).mulVec v)) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let C_mat : (LTIdx d → ℝ) → (Fin n → Vec d) → R → Mat d := fun T D r =>
      (unitLTMat T)⁻¹ * V_fn D r * Matrix.transpose (unitLTMat T)⁻¹
    let H_mat : (LTIdx d → ℝ) → (Fin n → Vec d) → R → Mat d := fun T D r =>
      (α ^ 2 + (C_mat T D r).trace)⁻¹ • C_mat T D r
    let QAj : ℝ := ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0 ∂(priorM d M)
    let QAj1 : ℝ := ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace Aj1 (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0 ∂(priorM d M)
    ((m : ℝ) / 2) * QAj ≤
      (n : ℝ) * (12 * (32 * Real.log L / L) * ε * Real.sqrt ((QAj + L ^ (-4 : ℝ)) * (QAj1 + L ^ (-4 : ℝ))) +
        2 * (m : ℝ) * bad_prob) + (m : ℝ) * (m : ℝ) * (d : ℝ) / M := by
  intro μ0 C_mat H_mat QAj QAj1
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hM_pos : 0 < M := by linarith
  set r_exp : ℝ := 32 * Real.log L / L
  set τ : ℝ := L ^ (-4 : ℝ)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos (-4 : ℝ)
  have hdisj_j : Disjoint Aj Aj1 := Finset.disjoint_left.mpr fun a ha1 ha2 => (lt_irrefl a) (hord a ha1 a ha2)
  have : IsProbabilityMeasure μ0 := by dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have : IsProbabilityMeasure (priorM d M) := isProbabilityMeasure_priorM (d := d) hM_pos
  have hC_psd : ∀ T D r, (C_mat T D r).PosSemidef := fun T D r => by
    dsimp only [C_mat]; have h1 := (hV_psd D r).mul_mul_conjTranspose_same (unitLTMat T)⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hH_psd : ∀ T D r, (H_mat T D r).PosSemidef := fun T D r =>
    (hC_psd T D r).smul (inv_nonneg.mpr (by linarith [hα2, psd_trace_nonneg (hC_psd T D r)]))
  have htrH_le1 : ∀ T D r, (H_mat T D r).trace ≤ 1 := fun T D r => by
    dsimp only [H_mat]; rw [Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div, div_le_one (by linarith [hα2, psd_trace_nonneg (hC_psd T D r)])]; linarith
  have hm_aff_joint := measurable_affineDataset_unitLTMat n d
  have haff_all : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      ((q.1.1, affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2), q.2)) :=
    (hm_aff_joint.comp measurable_fst).prodMk measurable_snd
  have haff_p : ∀ p : Vec d × (LTIdx d → ℝ),
      Measurable (fun q : (Fin n → Vec d) × R => ((p, affineDataset (unitLTMat p.2) p.1 q.1), q.2)) :=
    fun p => measurable_fix_fst_of_3 haff_all p
  have hC_meas_3 : ∀ j l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => C_mat q.1.1.2 q.1.2 q.2 j l) := fun j l => by
    dsimp only [C_mat]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun s _ =>
      (Finset.measurable_sum Finset.univ fun t _ =>
        ((measurable_unitLTMat_inv_entry j t).comp ((measurable_snd.comp measurable_fst).comp measurable_fst)).mul
          ((hV_meas t s).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        ((measurable_unitLTMat_inv_entry l s).comp ((measurable_snd.comp measurable_fst).comp measurable_fst))
  have hH_meas_3 : ∀ j l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => H_mat q.1.1.2 q.1.2 q.2 j l) := fun j l => by
    dsimp only [H_mat]; simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_const.add (Finset.measurable_sum Finset.univ fun s _ => hC_meas_3 s s)).inv).mul (hC_meas_3 j l)
  have hw_meas_3 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => powWeight L (p_fn q.1.2 q.2)) :=
    (measurable_powWeight L).comp (hp_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hqS_props : ∀ S : Finset (Fin d),
      let qS : Vec d × (LTIdx d → ℝ) → ℝ := fun p =>
        ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          blockTrace S (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0
      Measurable qS ∧ (∀ p, 0 ≤ qS p ∧ qS p ≤ 1) ∧ (0 ≤ ∫ p, qS p ∂(priorM d M) ∧ (∫ p, qS p ∂(priorM d M)) ≤ 1) := fun S => by
    intro qS
    have hqm : Measurable qS := measurable_ukQpt α L S ρ_R p_fn V_fn hp_meas hV_meas
    have hqr : ∀ p, 0 ≤ qS p ∧ qS p ≤ 1 := fun p => ukQpt_range hα_pos hL S ρ_R p_fn V_fn hp_meas hV_meas hp_range hV_psd p
    refine ⟨hqm, hqr, integral_nonneg fun p => (hqr p).1, ?_⟩
    calc (∫ p, qS p ∂(priorM d M)) ≤ ∫ _p, (1 : ℝ) ∂(priorM d M) := integral_mono (Integrable.of_bound hqm.aestronglyMeasurable 1
          (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hqr p).1]; exact (hqr p).2))
          (integrable_const 1) (fun p => (hqr p).2)
      _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  let qAj_pt : Vec d × (LTIdx d → ℝ) → ℝ := fun p =>
    ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0
  let qAj1_pt : Vec d × (LTIdx d → ℝ) → ℝ := fun p =>
    ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace Aj1 (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0
  have hqAj_meas : Measurable qAj_pt := (hqS_props Aj).1
  have hqAj1_meas : Measurable qAj1_pt := (hqS_props Aj1).1
  have hqAj_range : ∀ p, 0 ≤ qAj_pt p ∧ qAj_pt p ≤ 1 := (hqS_props Aj).2.1
  have hqAj1_range : ∀ p, 0 ≤ qAj1_pt p ∧ qAj1_pt p ≤ 1 := (hqS_props Aj1).2.1
  have hQAj_range : 0 ≤ QAj ∧ QAj ≤ 1 := (hqS_props Aj).2.2
  have hQAj1_range : 0 ≤ QAj1 ∧ QAj1 ≤ 1 := (hqS_props Aj1).2.2
  have hG_sens : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      (p_fn D r ≤ Real.exp (2 * ε) * p_fn D' r ∧ p_fn D' r ≤ Real.exp (2 * ε) * p_fn D r) ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ (160 * ε / L) * dot v ((V_fn D' r).mulVec v)) :=
    fun D D' hnb r hrG hp => ⟨hG_p D D' hnb r hrG hp, hG_V D D' hnb r hrG hp⟩
  -- Per-(a, b) shear Stein inequality for a ∈ Aj, b ∈ Aj1 (so a < b!)
  have hpair_shear : ∀ a ∈ Aj, ∀ b ∈ Aj1,
      (∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 ∂(priorM d M)) ≤
      (∫ p, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0 ∂(priorM d M)) +
        (d : ℝ) / M := by
    intro a ha b hb
    have hab : a < b := hord a ha b hb
    have hba : b ≠ a := hab.ne'
    let g : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ := fun _ T D =>
      ∫ r, powWeight L (p_fn D r) * H_mat T D r b a ∂ρ_R
    let g' : ℝ → Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ := fun t _ T D =>
      ∫ r, powWeight L (p_fn D r) *
        (let C := C_mat T D r
         let den := α ^ 2 + C.trace - 2 * t * C b a + t ^ 2 * C a a
         ((-C a a) * den - (C b a - t * C a a) * (-2 * C b a + 2 * t * C a a)) / den ^ 2) ∂ρ_R
    have hg_joint : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 q.2) :=
      measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn q.1.2 q.2) * H_mat q.1.1.2 q.1.2 q.2 b a)
        (ν := ρ_R) (hw_meas_3.mul (hH_meas_3 b a))
    have hg_pt_le : ∀ T D r, |powWeight L (p_fn D r) * H_mat T D r b a| ≤ 1 := fun T D r => by
      rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
      exact mul_le_one₀ (by linarith [powWeight_add_tau_le_one hL (hp_range D r).2]) (abs_nonneg _)
        (psd_entry_abs_le_one_of_trace_le_one (hH_psd T D r) (htrH_le1 T D r) b a)
    have hg_bdd : ∀ μ T D, |g μ T D| ≤ 1 := fun _ T D => by
      calc |∫ r, powWeight L (p_fn D r) * H_mat T D r b a ∂ρ_R|
          ≤ ∫ r, |powWeight L (p_fn D r) * H_mat T D r b a| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
            (measurable_snd_fix (hw_meas_3.mul (hH_meas_3 b a)) ((0, T), D)).aestronglyMeasurable 1
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hg_pt_le T D r)).abs (integrable_const 1) (fun r => hg_pt_le T D r)
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hg'_joint : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ),
        Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g' t q.1.1 q.1.2 q.2) := fun t _ => by
      have hm_tr : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => (C_mat q.1.1.2 q.1.2 q.2).trace) :=
        Finset.measurable_sum Finset.univ fun s _ => hC_meas_3 s s
      have hm_den : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          α ^ 2 + (C_mat q.1.1.2 q.1.2 q.2).trace - 2 * t * C_mat q.1.1.2 q.1.2 q.2 b a + t ^ 2 * C_mat q.1.1.2 q.1.2 q.2 a a) :=
        (((measurable_const.add hm_tr).sub (measurable_const.mul (hC_meas_3 b a))).add (measurable_const.mul (hC_meas_3 a a)))
      have hm_in : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn q.1.2 q.2) *
            (((-C_mat q.1.1.2 q.1.2 q.2 a a) *
              (α ^ 2 + (C_mat q.1.1.2 q.1.2 q.2).trace - 2 * t * C_mat q.1.1.2 q.1.2 q.2 b a + t ^ 2 * C_mat q.1.1.2 q.1.2 q.2 a a) -
              (C_mat q.1.1.2 q.1.2 q.2 b a - t * C_mat q.1.1.2 q.1.2 q.2 a a) *
              (-2 * C_mat q.1.1.2 q.1.2 q.2 b a + 2 * t * C_mat q.1.1.2 q.1.2 q.2 a a)) /
              (α ^ 2 + (C_mat q.1.1.2 q.1.2 q.2).trace - 2 * t * C_mat q.1.1.2 q.1.2 q.2 b a + t ^ 2 * C_mat q.1.1.2 q.1.2 q.2 a a) ^ 2)) :=
        hw_meas_3.mul ((((hC_meas_3 a a).neg.mul hm_den).sub
          (((hC_meas_3 b a).sub (measurable_const.mul (hC_meas_3 a a))).mul
            ((measurable_const.mul (hC_meas_3 b a)).add (measurable_const.mul (hC_meas_3 a a))))).div (hm_den.pow_const 2))
      exact measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn q.1.2 q.2) *
            (((-C_mat q.1.1.2 q.1.2 q.2 a a) *
              (α ^ 2 + (C_mat q.1.1.2 q.1.2 q.2).trace - 2 * t * C_mat q.1.1.2 q.1.2 q.2 b a + t ^ 2 * C_mat q.1.1.2 q.1.2 q.2 a a) -
              (C_mat q.1.1.2 q.1.2 q.2 b a - t * C_mat q.1.1.2 q.1.2 q.2 a a) *
              (-2 * C_mat q.1.1.2 q.1.2 q.2 b a + 2 * t * C_mat q.1.1.2 q.1.2 q.2 a a)) /
              (α ^ 2 + (C_mat q.1.1.2 q.1.2 q.2).trace - 2 * t * C_mat q.1.1.2 q.1.2 q.2 b a + t ^ 2 * C_mat q.1.1.2 q.1.2 q.2 a a) ^ 2))
        (ν := ρ_R) hm_in
    have hg_diff_bdd : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ),
        HasDerivAt (fun s => g μ (shearLT T b a s) D) (g' t μ T D) t ∧ |g' t μ T D| ≤ 8 := by
      intro μ T D t ht
      have hC_sh : ∀ s r, C_mat (shearLT T b a s) D r =
          elemDefMatInv b a s * C_mat T D r * Matrix.transpose (elemDefMatInv b a s) := fun s r => by
        dsimp only [C_mat]
        rw [unitLTMat_inv_mul_elemDefMatInv T hab s, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      have hpt_d : ∀ r, ∀ s ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ),
          HasDerivAt (fun s' => powWeight L (p_fn D r) * H_mat (shearLT T b a s') D r b a)
            (powWeight L (p_fn D r) *
              (let C := C_mat T D r
               let den := α ^ 2 + C.trace - 2 * s * C b a + s ^ 2 * C a a
               ((-C a a) * den - (C b a - s * C a a) * (-2 * C b a + 2 * s * C a a)) / den ^ 2)) s ∧
          |powWeight L (p_fn D r) *
              (let C := C_mat T D r
               let den := α ^ 2 + C.trace - 2 * s * C b a + s ^ 2 * C a a
               ((-C a a) * den - (C b a - s * C a a) * (-2 * C b a + 2 * s * C a a)) / den ^ 2)| ≤ 8 := fun r s hs => by
        have hd1 := (hasDerivAt_H_alpha_shear_uniform (hC_psd T D r) hα_pos hba).1 s hs
        have hf_eq : (fun s' => powWeight L (p_fn D r) * H_mat (shearLT T b a s') D r b a) =
            fun s' => powWeight L (p_fn D r) *
              ((elemDefMatInv b a s' * C_mat T D r * Matrix.transpose (elemDefMatInv b a s')) b a /
                (α ^ 2 + (elemDefMatInv b a s' * C_mat T D r * Matrix.transpose (elemDefMatInv b a s')).trace)) := by
          ext s'; dsimp only [H_mat]; simp only [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div, hC_sh s' r]
        refine ⟨?_, ?_⟩
        · rw [hf_eq]; exact hd1.1.const_mul _
        · rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
          calc powWeight L (p_fn D r) * |_| ≤ 1 * 8 :=
                mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range D r).2]) hd1.2 (abs_nonneg _) zero_le_one
            _ = 8 := one_mul 8
      have hm_der_r : Measurable (fun r => powWeight L (p_fn D r) *
          (let C := C_mat T D r
           let den := α ^ 2 + C.trace - 2 * t * C b a + t ^ 2 * C a a
           ((-C a a) * den - (C b a - t * C a a) * (-2 * C b a + 2 * t * C a a)) / den ^ 2)) := by
        have hm_C : ∀ j l, Measurable (fun r => C_mat T D r j l) := fun j l =>
          measurable_snd_fix (hC_meas_3 j l) ((μ, T), D)
        have hm_tr : Measurable (fun r => (C_mat T D r).trace) :=
          Finset.measurable_sum Finset.univ fun s _ => hm_C s s
        have hm_den : Measurable (fun r => α ^ 2 + (C_mat T D r).trace - 2 * t * C_mat T D r b a + t ^ 2 * C_mat T D r a a) :=
          (((measurable_const.add hm_tr).sub (measurable_const.mul (hm_C b a))).add (measurable_const.mul (hm_C a a)))
        exact (measurable_snd_fix hw_meas_3 ((μ, T), D)).mul
          ((((hm_C a a).neg.mul hm_den).sub
            (((hm_C b a).sub (measurable_const.mul (hm_C a a))).mul
              ((measurable_const.mul (hm_C b a)).add (measurable_const.mul (hm_C a a))))).div (hm_den.pow_const 2))
      refine ⟨?_, ?_⟩
      · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ_R) (Metric.isOpen_ball.mem_nhds ht)
          (Filter.Eventually.of_forall fun s =>
            (measurable_snd_fix (hw_meas_3.mul (hH_meas_3 b a)) ((μ, shearLT T b a s), D)).aestronglyMeasurable)
          (Integrable.of_bound (measurable_snd_fix (hw_meas_3.mul (hH_meas_3 b a)) ((μ, shearLT T b a t), D)).aestronglyMeasurable 1
            (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hg_pt_le (shearLT T b a t) D r))
          hm_der_r.aestronglyMeasurable
          (ae_of_all _ fun r s hs => by rw [Real.norm_eq_abs]; exact (hpt_d r s hs).2)
          (integrable_const 8)
          (ae_of_all _ fun r s hs => (hpt_d r s hs).1)).2
      · calc |g' t μ T D| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (8 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound hm_der_r.aestronglyMeasurable 8
              (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact (hpt_d r t ht).2)).abs (integrable_const 8) (fun r => (hpt_d r t ht).2)
          _ = 8 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hst := priorM_shear_stein (n := n) (d := d) hab hM_ge1 zero_le_one (by norm_num : (0 : ℝ) ≤ 8)
      hg_joint hg_bdd hg'_joint (fun μ T D t ht => (hg_diff_bdd μ T D t ht).1) (fun μ T D t ht => (hg_diff_bdd μ T D t ht).2)
    have hlhs_congr : (∫ p, ∫ Z, -(g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)) ∂μ0 ∂(priorM d M)) =
        ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 ∂(priorM d M) := by
      refine integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun Z => ?_))
      dsimp only [g']; rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      have h0 := (hasDerivAt_H_alpha_shear_uniform (hC_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) hα_pos hba).2
      dsimp only at h0 ⊢
      rw [h0]; simp only [H_mat, Matrix.smul_apply, smul_eq_mul]; ring
    dsimp only [μ0] at hlhs_congr hst ⊢
    rw [hlhs_congr, one_mul] at hst
    exact hst
  -- Sum hpair_shear over a ∈ Aj, b ∈ Aj1!
  have hsum_st : (∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
        (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
          2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 ∂(priorM d M)) ≤
      (∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ p, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
        H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0 ∂(priorM d M)) +
      (m : ℝ) * (m : ℝ) * (d : ℝ) / M := by
    have h1 := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair_shear a ha b hb
    simp only [Finset.sum_add_distrib, Finset.sum_const, hAj_card, hAj1_card, nsmul_eq_mul] at h1
    have h2 : (m : ℝ) * ((m : ℝ) * ((d : ℝ) / M)) = (m : ℝ) * (m : ℝ) * (d : ℝ) / M := by ring
    linarith
  -- Lower bound LHS ≥ (m / 2) * Q j
  have hL_ge : ((m : ℝ) / 2) * QAj ≤
      ∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
        (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
          2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 ∂(priorM d M) := by
    have hint_ab_p : ∀ a ∈ Aj, ∀ b ∈ Aj1, Integrable (fun p : Vec d × (LTIdx d → ℝ) =>
        ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0) (priorM d M) := fun a _ b _ => by
      have hm1 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
            (H_mat q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a a -
              2 * (H_mat q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 b a) ^ 2)) :=
        (hw_meas_3.comp haff_all).mul
          (((hH_meas_3 a a).comp haff_all).sub
            (measurable_const.mul (((hH_meas_3 b a).comp haff_all).pow_const 2)))
      have hm2 := measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
            (H_mat q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 a a -
              2 * (H_mat q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 b a) ^ 2)) (ν := ρ_R) hm1
      have hm3 := measurable_integral_prod_right
        (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
          ∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) *
            (H_mat q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r a a -
              2 * (H_mat q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r b a) ^ 2) ∂ρ_R) (ν := μ0) hm2
      have hpt : ∀ (p : Vec d × (LTIdx d → ℝ)) Z r, |powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2)| ≤ 3 := fun p Z r => by
        rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
        have haa : 0 ≤ H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a ∧
            H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a ≤ 1 :=
          ⟨psd_diag_nonneg (hH_psd _ _ _) a, psd_diag_le_one_of_trace_le_one (hH_psd _ _ _) (htrH_le1 _ _ _) a⟩
        have hba2 : (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2 ≤ 1 := by
          have h1 := psd_entry_abs_le_one_of_trace_le_one (hH_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) (htrH_le1 _ _ _) b a
          rw [← sq_abs]; nlinarith [abs_nonneg (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a)]
        have hdiff : |H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a)]
        calc _ ≤ 1 * 3 := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]) hdiff (abs_nonneg _) zero_le_one
          _ = 3 := one_mul 3
      refine Integrable.of_bound hm3.aestronglyMeasurable 3 (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      have hZ_le3 : ∀ Z, |∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R| ≤ 3 := fun Z => by
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (3 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound (measurable_snd_fix hm1 (p, Z)).aestronglyMeasurable 3
              (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hpt p Z r)).abs (integrable_const 3) (fun r => hpt p Z r)
          _ = 3 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      calc |∫ Z, _ ∂μ0| ≤ ∫ Z, |_| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ _Z, (3 : ℝ) ∂μ0 := integral_mono (Integrable.of_bound (measurable_snd_fix hm2 p).aestronglyMeasurable 3
            (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hZ_le3 Z)).abs (integrable_const 3) hZ_le3
        _ = 3 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    -- Swap ∑ a ∈ Aj, ∑ b ∈ Aj1 inside ∫ p, ∫ Z, ∫ r!
    have hswap_L : (∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ p, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 ∂(priorM d M)) =
        ∫ p, ∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 ∂(priorM d M) := by
      rw [Finset.sum_congr rfl fun a ha => (integral_finset_sum' Aj1 (fun b hb => hint_ab_p a ha b hb)).symm]
      rw [← integral_finset_sum' Aj (fun a ha => integrable_finset_sum' Aj1 (fun b hb => hint_ab_p a ha b hb))]
    rw [hswap_L]
    have hper_p_L : ∀ p : Vec d × (LTIdx d → ℝ),
        ((m : ℝ) / 2) * qAj_pt p ≤
        ∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 := fun p => by
      have hpt_sum : ∀ Z r, ((m : ℝ) / 2) * (powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r)) ≤
          ∑ a ∈ Aj, ∑ b ∈ Aj1, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
              2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) := fun Z r => by
        set H := H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r
        have hH : H.PosSemidef := hH_psd _ _ _
        have htr1 : H.trace ≤ 1 := htrH_le1 _ _ _
        have hsum_b : ∀ a ∈ Aj, ∑ b ∈ Aj1, (H b a) ^ 2 ≤ H a a := fun a _ => by
          calc ∑ b ∈ Aj1, (H b a) ^ 2 ≤ ∑ b ∈ Aj1, H b b * H a a :=
                Finset.sum_le_sum fun b _ => psd_entry_sq_le hH b a
            _ = blockTrace Aj1 H * H a a := by rw [← Finset.sum_mul]; rfl
            _ ≤ 1 * H a a := mul_le_mul_of_nonneg_right (le_trans (blockTrace_le_trace Aj1 hH) htr1) (psd_diag_nonneg hH a)
            _ = H a a := one_mul _
        have hsum_inner : ((m : ℝ) / 2) * blockTrace Aj H ≤ ∑ a ∈ Aj, ∑ b ∈ Aj1, (H a a - 2 * (H b a) ^ 2) := by
          have h1 : ∀ a ∈ Aj, ((m : ℝ) / 2) * H a a ≤ ∑ b ∈ Aj1, (H a a - 2 * (H b a) ^ 2) := fun a ha => by
            rw [Finset.sum_sub_distrib, Finset.sum_const, hAj1_card, nsmul_eq_mul, ← Finset.mul_sum]
            have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
            nlinarith [hsum_b a ha, psd_diag_nonneg hH a]
          rw [blockTrace, Finset.mul_sum]
          exact Finset.sum_le_sum h1
        have hrew : (∑ a ∈ Aj, ∑ b ∈ Aj1, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * (H a a - 2 * (H b a) ^ 2)) =
            powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) * ∑ a ∈ Aj, ∑ b ∈ Aj1, (H a a - 2 * (H b a) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        rw [hrew]
        have h2 := mul_le_mul_of_nonneg_left hsum_inner (powWeight_nonneg L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r))
        linarith
      -- Swap ∑ a, ∑ b inside ∫ Z, ∫ r!
      have hint_ab_r : ∀ a ∈ Aj, ∀ b ∈ Aj1, ∀ Z, Integrable (fun r =>
          powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
              2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2)) ρ_R := fun a _ b _ Z => by
        have hm : Measurable (fun r => powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
              2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2)) :=
          (measurable_snd_fix hw_meas_3 ((p.1, p.2), affineDataset (unitLTMat p.2) p.1 Z)).mul
            ((measurable_snd_fix (hH_meas_3 a a) ((p.1, p.2), affineDataset (unitLTMat p.2) p.1 Z)).sub
              (measurable_const.mul ((measurable_snd_fix (hH_meas_3 b a) ((p.1, p.2), affineDataset (unitLTMat p.2) p.1 Z)).pow_const 2)))
        refine Integrable.of_bound hm.aestronglyMeasurable 3 (ae_of_all _ fun r => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
        have haa : 0 ≤ H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a ∧
            H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a ≤ 1 :=
          ⟨psd_diag_nonneg (hH_psd _ _ _) a, psd_diag_le_one_of_trace_le_one (hH_psd _ _ _) (htrH_le1 _ _ _) a⟩
        have hba2 : (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2 ≤ 1 := by
          have h1 := psd_entry_abs_le_one_of_trace_le_one (hH_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) (htrH_le1 _ _ _) b a
          rw [← sq_abs]; nlinarith [abs_nonneg (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a)]
        have hdiff : |H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
            2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a)]
        calc _ ≤ 1 * 3 := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]) hdiff (abs_nonneg _) zero_le_one
          _ = 3 := one_mul 3
      have hint_ab_Z : ∀ a ∈ Aj, ∀ b ∈ Aj1, Integrable (fun Z => ∫ r,
          powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
              2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R) μ0 := fun a ha b hb => by
        have hm1 : Measurable (fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2) *
              (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2 a a -
                2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2 b a) ^ 2)) :=
          (hw_meas_3.comp (haff_p p)).mul
            (((hH_meas_3 a a).comp (haff_p p)).sub
              (measurable_const.mul (((hH_meas_3 b a).comp (haff_p p)).pow_const 2)))
        have hm2 := measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2) *
              (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2 a a -
                2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2 b a) ^ 2)) (ν := ρ_R) hm1
        refine Integrable.of_bound hm2.aestronglyMeasurable 3 (ae_of_all _ fun Z => ?_)
        rw [Real.norm_eq_abs]
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (3 : ℝ) ∂ρ_R := integral_mono (hint_ab_r a ha b hb Z).abs (integrable_const 3) fun r => by
              have haa : 0 ≤ H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a ∧
                  H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a ≤ 1 :=
                ⟨psd_diag_nonneg (hH_psd _ _ _) a, psd_diag_le_one_of_trace_le_one (hH_psd _ _ _) (htrH_le1 _ _ _) a⟩
              have hba2 : (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2 ≤ 1 := by
                have h1 := psd_entry_abs_le_one_of_trace_le_one (hH_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) (htrH_le1 _ _ _) b a
                rw [← sq_abs]; nlinarith [abs_nonneg (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a)]
              have hdiff : |H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
                  2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2| ≤ 3 := by
                rw [abs_le]; constructor <;> linarith [sq_nonneg (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a)]
              rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
              calc _ ≤ 1 * 3 := mul_le_mul (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]) hdiff (abs_nonneg _) zero_le_one
                _ = 3 := one_mul 3
          _ = 3 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hswap_Z : (∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
              2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0) =
          ∫ Z, ∫ r, ∑ a ∈ Aj, ∑ b ∈ Aj1, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r a a -
              2 * (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a) ^ 2) ∂ρ_R ∂μ0 := by
        rw [Finset.sum_congr rfl fun a ha => (integral_finset_sum' Aj1 (fun b hb => hint_ab_Z a ha b hb)).symm]
        rw [← integral_finset_sum' Aj (fun a ha => integrable_finset_sum' Aj1 (fun b hb => hint_ab_Z a ha b hb))]
        refine integral_congr_ae (ae_of_all _ fun Z => ?_)
        dsimp only
        rw [Finset.sum_congr rfl fun a ha => (integral_finset_sum' Aj1 (fun b hb => hint_ab_r a ha b hb Z)).symm]
        rw [← integral_finset_sum' Aj (fun a ha => integrable_finset_sum' Aj1 (fun b hb => hint_ab_r a ha b hb Z))]
      rw [hswap_Z]
      dsimp only [qAj_pt]
      rw [← integral_const_mul]
      refine integral_mono ?_ ?_ (fun Z => ?_)
      · have hm_wp : Measurable (fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) := hw_meas_3.comp (haff_p p)
        have hm_trp : Measurable (fun q : (Fin n → Vec d) × R =>
            blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) := by
          unfold blockTrace; exact Finset.measurable_sum Aj fun a _ => measurable_ukH_entry_aff_p α V_fn hV_meas p a a
        have hm1 : Measurable (fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2) *
              blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) := hm_wp.mul hm_trp
        have hmZ := measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 q.1) q.2) *
              blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 q.1) q.2)) (ν := ρ_R) hm1
        refine (Integrable.of_bound hmZ.aestronglyMeasurable 1 (ae_of_all _ fun Z => ?_)).const_mul _
        rw [Real.norm_of_nonneg (integral_nonneg fun r => mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg Aj (hH_psd _ _ _)))]
        calc _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound (measurable_snd_fix hm1 Z).aestronglyMeasurable 1
              (ae_of_all _ fun r => by
                rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg Aj (hH_psd _ _ _)))]
                exact mul_le_one₀ (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]) (blockTrace_nonneg Aj (hH_psd _ _ _))
                  (le_trans (blockTrace_le_trace Aj (hH_psd _ _ _)) (htrH_le1 _ _ _))))
              (integrable_const 1) (fun r => mul_le_one₀ (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2])
                (blockTrace_nonneg Aj (hH_psd _ _ _)) (le_trans (blockTrace_le_trace Aj (hH_psd _ _ _)) (htrH_le1 _ _ _)))
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      · exact (integrable_finset_sum' Aj fun a ha => integrable_finset_sum' Aj1 fun b hb => hint_ab_Z a ha b hb).congr
          (ae_of_all _ fun Z => by
            dsimp only
            rw [Finset.sum_congr rfl fun a ha => (integral_finset_sum' Aj1 (fun b hb => hint_ab_r a ha b hb Z)).symm]
            rw [← integral_finset_sum' Aj (fun a ha => integrable_finset_sum' Aj1 (fun b hb => hint_ab_r a ha b hb Z))])
      · rw [← integral_const_mul]
        refine integral_mono ?_ (integrable_finset_sum' Aj fun a ha => integrable_finset_sum' Aj1 fun b hb => hint_ab_r a ha b hb Z)
          (fun r => hpt_sum Z r)
        have hm : Measurable (fun r => powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            blockTrace Aj (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r)) :=
          (measurable_snd_fix hw_meas_3 ((p.1, p.2), affineDataset (unitLTMat p.2) p.1 Z)).mul
            (Finset.measurable_sum Aj fun a _ => measurable_snd_fix (hH_meas_3 a a) ((p.1, p.2), affineDataset (unitLTMat p.2) p.1 Z))
        exact (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg Aj (hH_psd _ _ _)))]
          exact mul_le_one₀ (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]) (blockTrace_nonneg Aj (hH_psd _ _ _))
            (le_trans (blockTrace_le_trace Aj (hH_psd _ _ _)) (htrH_le1 _ _ _)))).const_mul _
    dsimp only [QAj]; rw [← integral_const_mul]
    exact integral_mono ((Integrable.of_bound (hqAj_meas).aestronglyMeasurable 1 (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (hqAj_range p).1]; exact (hqAj_range p).2)).const_mul _)
      (integrable_finset_sum' Aj fun a ha => integrable_finset_sum' Aj1 fun b hb => hint_ab_p a ha b hb) hper_p_L
  -- Upper bound RHS ≤ n * (12 * r_exp * ε * √((Q j + τ) * (Q (j+1) + τ)) + 2 * m * bad_prob)
  have hR_le : (∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ p, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0 ∂(priorM d M)) ≤
      (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((QAj + τ) * (QAj1 + τ)) + 2 * (m : ℝ) * bad_prob) := by
    have hint_ab_Rp : ∀ a ∈ Aj, ∀ b ∈ Aj1, Integrable (fun p : Vec d × (LTIdx d → ℝ) =>
        ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) (priorM d M) := fun a _ b _ => by
      have hm1 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
            H_mat q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 b a) := by
        have hw_a : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
            powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2)) := by
          simpa [Function.comp_def] using hw_meas_3.comp haff_all
        exact hw_a.mul (measurable_ukH_entry_aff α V_fn hV_meas b a)
      have hm2 := measurable_integral_prod_right
        (f := fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
          powWeight L (p_fn (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2) *
            H_mat q.1.1.2 (affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2) q.2 b a) (ν := ρ_R) hm1
      have hm_sc : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i b * q.2 i a) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          Measurable.mul (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => q.2 i b)
            (g := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => q.2 i a)
            ((measurable_pi_apply b).comp ((measurable_pi_apply i).comp measurable_snd))
            ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd))
      have hm3 := measurable_integral_prod_right
        (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
          (∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) *
            H_mat q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r b a ∂ρ_R) * (∑ i : Fin n, q.2 i b * q.2 i a)) (ν := μ0)
        (Measurable.mul (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
          ∫ r, powWeight L (p_fn (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r) *
            H_mat q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) r b a ∂ρ_R)
          (g := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i b * q.2 i a) hm2 hm_sc)
      have hint_sc : Integrable (fun Z : Fin n → Vec d => |∑ i : Fin n, Z i b * Z i a|) μ0 := by
        have h1 : Integrable (fun Z : Fin n → Vec d => ∑ i : Fin n, ((Z i b) ^ 2 + (Z i a) ^ 2)) μ0 :=
          integrable_finset_sum' Finset.univ fun i _ => by
            have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
              dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
              exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
            exact (hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_sq b)).add
              (hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_sq a))
        refine h1.mono' (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply b).comp (measurable_pi_apply i)).mul ((measurable_pi_apply a).comp (measurable_pi_apply i)))).aestronglyMeasurable
          (ae_of_all _ fun Z => by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            nlinarith [sq_nonneg (|Z i b| - |Z i a|), sq_abs (Z i b), sq_abs (Z i a), abs_mul (Z i b) (Z i a)])
      refine Integrable.of_bound hm3.aestronglyMeasurable (∫ Z, |∑ i : Fin n, Z i b * Z i a| ∂μ0) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      have hbar_le1 : ∀ Z, |∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a ∂ρ_R| ≤ 1 := fun Z => by
        have hpt : ∀ r, |powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
            H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a| ≤ 1 := fun r => by
          rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _)]
          have hH1 : |H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a| ≤ 1 :=
            psd_entry_abs_le_one_of_trace_le_one (hH_psd p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) (htrH_le1 _ _ _) b a
          exact mul_le_one₀ (by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset (unitLTMat p.2) p.1 Z) r).2]) (abs_nonneg _) hH1
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound (measurable_snd_fix hm1 (p, Z)).aestronglyMeasurable 1
              (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hpt r)).abs (integrable_const 1) hpt
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hsc_meas : Measurable (fun Z : Fin n → Vec d => ∑ i : Fin n, Z i b * Z i a) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          Measurable.mul (f := fun Z : Fin n → Vec d => Z i b) (g := fun Z : Fin n → Vec d => Z i a)
            ((measurable_pi_apply b).comp (measurable_pi_apply i))
            ((measurable_pi_apply a).comp (measurable_pi_apply i))
      calc |∫ Z, _ ∂μ0| ≤ ∫ Z, |_| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ Z, |∑ i : Fin n, Z i b * Z i a| ∂μ0 := integral_mono
            (hint_sc.mono' ((measurable_snd_fix hm2 p).mul hsc_meas).aestronglyMeasurable
              (ae_of_all _ fun Z => by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hbar_le1 Z))).abs
            hint_sc (fun Z => by dsimp only [Pi.mul_apply]; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hbar_le1 Z))
    rw [Finset.sum_congr rfl fun a ha => (integral_finset_sum' Aj1 (fun b hb => hint_ab_Rp a ha b hb)).symm]
    rw [← integral_finset_sum' Aj (fun a ha => integrable_finset_sum' Aj1 (fun b hb => hint_ab_Rp a ha b hb))]
    have hper_p_R : ∀ p : Vec d × (LTIdx d → ℝ),
        (∑ a ∈ Aj, ∑ b ∈ Aj1, ∫ Z, (∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
          H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r b a ∂ρ_R) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) ≤
        (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ)) + 2 * (m : ℝ) * bad_prob) := fun p => by
      have h1 := fixed_p_block_shear_rhs_le Aj Aj1 hdisj_j hα_pos hε_pos hε_hi hL hbad_nn
        ρ_R p_fn V_fn hp_meas hV_meas hp_range hV_psd G hG_meas hG_bad
        (fun D D' hnb r hrG hp => (hG_sens D D' hnb r hrG hp).1)
        (fun D D' hnb r hrG hp => (hG_sens D D' hnb r hrG hp).2) p.1 p.2
      have hcard_sq : Real.sqrt ((Aj.card : ℝ) * (Aj1.card : ℝ)) = (m : ℝ) := by
        rw [hAj_card, hAj1_card, Real.sqrt_mul_self (Nat.cast_nonneg m)]
      rwa [hcard_sq] at h1
    have hτ1 : τ ≤ 1 := by
      dsimp only [τ]; rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
    have hfq1 : Integrable (fun p => qAj_pt p + τ) (priorM d M) :=
      Integrable.of_bound ((hqAj_meas).add measurable_const).aestronglyMeasurable 2
        (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (by linarith [(hqAj_range p).1])]; linarith [(hqAj_range p).2])
    have hfq2 : Integrable (fun p => qAj1_pt p + τ) (priorM d M) :=
      Integrable.of_bound ((hqAj1_meas).add measurable_const).aestronglyMeasurable 2
        (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (by linarith [(hqAj1_range p).1])]; linarith [(hqAj1_range p).2])
    have hI1 : (∫ p, (qAj_pt p + τ) ∂(priorM d M)) = QAj + τ := by
      rw [integral_add (Integrable.of_bound (hqAj_meas).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hqAj_range p).1]; exact (hqAj_range p).2))
        (integrable_const τ), integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hI2 : (∫ p, (qAj1_pt p + τ) ∂(priorM d M)) = QAj1 + τ := by
      rw [integral_add (Integrable.of_bound (hqAj1_meas).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hqAj1_range p).1]; exact (hqAj1_range p).2))
        (integrable_const τ), integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hsqrt_int : Integrable (fun p => Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ))) (priorM d M) := by
      refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp
        (((hqAj_meas).add measurable_const).mul ((hqAj1_meas).add measurable_const))).aestronglyMeasurable 2
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ))
          ≤ Real.sqrt (2 * 2) := Real.sqrt_le_sqrt (mul_le_mul (by linarith [(hqAj_range p).2])
            (by linarith [(hqAj1_range p).2]) (by linarith [(hqAj1_range p).1]) (by norm_num))
        _ = 2 := Real.sqrt_mul_self (by norm_num)
    have hcs := integral_sqrt_mul_le (ν := priorM d M) hfq1 hfq2
      (fun p => by linarith [(hqAj_range p).1])
      (fun p => by linarith [(hqAj1_range p).1])
      hsqrt_int.aestronglyMeasurable
      (by rw [hI1]; linarith [(hQAj_range).1])
      (by rw [hI2]; linarith [(hQAj1_range).1])
    rw [hI1, hI2] at hcs
    have hrhs_int : Integrable (fun p => (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ)) +
        2 * (m : ℝ) * bad_prob)) (priorM d M) :=
      (((hsqrt_int.const_mul ((n : ℝ) * (12 * r_exp * ε))).add
        (integrable_const ((n : ℝ) * (2 * (m : ℝ) * bad_prob)))).congr (ae_of_all _ fun p => by dsimp only [Pi.add_apply]; ring))
    have hmono := integral_mono (integrable_finset_sum' Aj fun a ha => integrable_finset_sum' Aj1 fun b hb => hint_ab_Rp a ha b hb)
      hrhs_int hper_p_R
    have hrew : (∫ p, (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ)) +
          2 * (m : ℝ) * bad_prob) ∂(priorM d M)) =
        (n : ℝ) * (12 * r_exp * ε * (∫ p, Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ)) ∂(priorM d M)) +
          2 * (m : ℝ) * bad_prob) := by
      have h1 : (fun p => (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ)) +
          2 * (m : ℝ) * bad_prob)) =
          fun p => ((n : ℝ) * (12 * r_exp * ε)) * Real.sqrt ((qAj_pt p + τ) * (qAj1_pt p + τ)) +
            ((n : ℝ) * (2 * (m : ℝ) * bad_prob)) := by ext p; ring
      rw [h1, integral_add (hsqrt_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
    rw [hrew] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hcs
      (mul_nonneg (mul_nonneg (by norm_num) (powWeight_exp_bounds hL).1.le) hε_pos.le)) le_rfl) (Nat.cast_nonneg n))
  linarith

/-! ### 4. Theorem 2, Part (b) (`thm:nonequivariant`, Unknown Covariance, eq. (14)) -/

set_option maxHeartbeats 3200000 in
/-- **Theorem 2, Part (b) (`thm:nonequivariant`, unknown covariance `Σ ≻ 0`, eq. (14))**:
For `0 < α ≤ 1`, `L ≥ 640`, `e^{-L/16} ≤ ε ≤ 1`, `d ≥ 4 ⌈4 log L⌉`, and either `d ≤ e^{L/8}`
or constant seed `R`, any public-seed `(ε, e^{-L})`-DP log-concave perturbation mechanism with
`S ≡ 1` (no equivariance assumption) achieving `(2/3, α)`-Mahalanobis accuracy for all
`(μ, Σ = T Tᵀ)` with `Σ ≻ 0` must satisfy
`n ≥ c * d * L / (ε * (log L)²)` with explicit universal constant `c = 1 / 1000000000000`. -/
theorem thm_nonequivariant_unknown_cov {n d : ℕ} [NeZero d] {R : Type*} [MeasurableSpace R]
    {α ε L tL : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hL : 640 ≤ L) (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    (hd_lo : 4 * Nat.ceil (4 * Real.log L) ≤ d)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (hseed_or_dim : (d : ℝ) ≤ Real.exp (L / 8) ∨ ∃ r₀ : R, ρ_R = Measure.dirac r₀)
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    (hrad : 2 ≤ d → ∀ u : ℝ, 12 * Real.sqrt (d : ℝ) ≤ u →
      L_law.real {x : Vec d | u < euclidNorm x} ≤
        4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))))
    (hcap : 2 ≤ d → ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2))
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (κ_mech : (Fin n → Vec d) → ProbabilityTheory.Kernel R (ReleaseOut d))
    [∀ D, ProbabilityTheory.IsMarkovKernel (κ_mech D)]
    (hκ_eq : ∀ D r, κ_mech D r = releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) (Measure.dirac 1) L_law)
    (hκ_joint : ∀ E : Set (ReleaseOut d), MeasurableSet E →
      Measurable (fun q : (Fin n → Vec d) × R => κ_mech q.1 q.2 E))
    (hDP : IsDP ε (Real.exp (-L)) (jointReleaseMeasure ρ_R κ_mech))
    (hacc : ∀ (μ : Vec d) (T : Mat d), IsUnit T.det → (2 / 3 : ℝ) ≤
      ∫ D, ∫ r, p_fn D r *
        L_law.real {x : Vec d | euclidNorm (T⁻¹.mulVec (b_fn D r - μ) +
          (CFC.sqrt (T⁻¹ * V_fn D r * Matrix.transpose T⁻¹)).mulVec x) ≤ α}
        ∂ρ_R ∂(gaussianSampleMeasure n d μ T)) :
    let c : ℝ := 1 / 1000000000000
    c * ((d : ℝ) * L / (ε * (Real.log L) ^ 2)) ≤ (n : ℝ) := by
  intro c
  classical
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hlogL_gt6 : (6 : ℝ) < Real.log L := by
    rw [Real.lt_log_iff_exp_lt hL_pos]
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 6 = Real.exp ((6 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 6 := Real.exp_nat_mul 1 6
      _ < (2.72 : ℝ) ^ 6 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < L := by linarith
  have hlogL_pos : 0 < Real.log L := by linarith
  -- Block parameters k = ⌈4 log L⌉ ≥ 24, m = d / k ≥ 4
  set k : ℕ := Nat.ceil (4 * Real.log L)
  have hk_ge24 : 24 ≤ k := by
    have h1 : (24 : ℝ) < 4 * Real.log L := by linarith
    exact_mod_cast le_trans h1.le (Nat.le_ceil _)
  have hk_pos : 0 < k := by omega
  have hk_le_5log : (k : ℝ) ≤ 5 * Real.log L := by
    have h1 : (k : ℝ) < 4 * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  set m : ℕ := d / k
  have hm_ge4 : 4 ≤ m := by
    dsimp only [m]; exact Nat.le_div_iff_mul_le hk_pos |>.mpr (by omega)
  have hm_pos : 0 < m := by omega
  have hkm_le_d : k * m ≤ d := Nat.mul_div_le d k
  have hd_ge1 : 1 ≤ d := by omega
  have hm_real_ge : (d : ℝ) / (2 * (k : ℝ)) ≤ (m : ℝ) := by
    have h1 : d < (m + 1) * k := by
      have h2 := Nat.div_add_mod d k
      have h3 := Nat.mod_lt d hk_pos
      dsimp only [m] at *; nlinarith
    have h1r : (d : ℝ) < ((m : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h1
    have h2r : ((m : ℝ) + 1) ≤ 2 * (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk_pos]
  set r_exp : ℝ := 32 * Real.log L / L
  set τ : ℝ := L ^ (-4 : ℝ)
  have hr_pos : 0 < r_exp := (powWeight_exp_bounds hL).1
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos (-4 : ℝ)
  -- Suppose for contradiction that n * r_exp * ε ≤ (1 / 10^9) * m
  by_contra hcontra
  push Not at hcontra
  have hsmall : (n : ℝ) * r_exp * ε ≤ (1 / 1000000000 : ℝ) * (m : ℝ) := by
    have h1 : (1 / 1000000000 : ℝ) * (m : ℝ) / (r_exp * ε) ≥ c * ((d : ℝ) * L / (ε * (Real.log L) ^ 2)) := by
      dsimp only [c, r_exp]
      have h2 : (m : ℝ) ≥ (d : ℝ) / (10 * Real.log L) := by
        calc (d : ℝ) / (10 * Real.log L) ≤ (d : ℝ) / (2 * (k : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) (by linarith)
          _ ≤ (m : ℝ) := hm_real_ge
      have h3 : (1 / 1000000000 : ℝ) * (m : ℝ) / (32 * Real.log L / L * ε) =
          (m : ℝ) * L / (32000000000 * Real.log L * ε) := by
        field_simp [hL_pos.ne', hlogL_pos.ne', hε_pos.ne']; ring
      rw [h3]
      have h4 : (d : ℝ) / (10 * Real.log L) * L / (32000000000 * Real.log L * ε) =
          (1 / 320000000000 : ℝ) * ((d : ℝ) * L / (ε * (Real.log L) ^ 2)) := by
        field_simp [hlogL_pos.ne', hε_pos.ne']; ring
      calc (1 / 1000000000000 : ℝ) * ((d : ℝ) * L / (ε * (Real.log L) ^ 2))
          ≤ (1 / 320000000000 : ℝ) * ((d : ℝ) * L / (ε * (Real.log L) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (d : ℝ) / (10 * Real.log L) * L / (32000000000 * Real.log L * ε) := h4.symm
        _ ≤ (m : ℝ) * L / (32000000000 * Real.log L * ε) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hL_pos.le) (by positivity)
    have h2 : (n : ℝ) < (1 / 1000000000 : ℝ) * (m : ℝ) / (r_exp * ε) := lt_of_lt_of_le hcontra h1
    have h3 := (lt_div_iff₀ (mul_pos hr_pos hε_pos)).mp h2
    linarith [show (n : ℝ) * (r_exp * ε) = (n : ℝ) * r_exp * ε by ring]
  -- Universal quantile bound: tL ≤ 18 * L
  have hquant := universal_quantile_bound (by linarith) hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq hrad hcap
  have htL_le_18L : tL ≤ 18 * L := by
    have h1 : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg L]
    have h2 : L / Real.sqrt (d : ℝ) ≤ L := by
      have hd1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd_ge1)
      exact div_le_self hL_pos.le hd1
    linarith [hquant.1, max_le h1 h2]
  -- Good-seed reduction
  have hgs := good_seed_reduction (by linarith : (0 : ℝ) ≤ L) ρ_R κ_mech hκ_joint hDP
  let G : (Fin n → Vec d) → (Fin n → Vec d) → Set R := fun D D' =>
    goodSeeds ε L (fun D r => κ_mech D r) D D'
  have hG_meas : ∀ D D', MeasurableSet (G D D') := fun D D' => by
    have hcomp : Measurable (fun r : R => (D, (D', r))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact hcomp hgs.1
  let bad_prob : ℝ := if (d : ℝ) ≤ Real.exp (L / 8) then 2 * Real.exp (-L / 2) else 0
  have hbad_nn : 0 ≤ bad_prob := by dsimp only [bad_prob]; split_ifs <;> positivity
  have hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob := by
    intro D D' hnb; dsimp only [bad_prob]; split_ifs with hdim
    · exact hgs.2.1 D D' hnb
    · rcases hseed_or_dim with hdim' | ⟨r₀, hr₀⟩
      · exact absurd hdim' hdim
      · have hmem := hgs.2.2 r₀ hr₀ D D' hnb
        rw [hr₀, Measure.real_def, Measure.dirac_apply' _ (hG_meas D D').compl,
            Set.indicator_of_notMem (show r₀ ∉ (G D D')ᶜ from not_not.mpr hmem), ENNReal.toReal_zero]
  -- Good-seed sensitivities via tail_cancel_unmixed
  have hG_sens : ∀ D D', Neighboring D D' → ∀ r ∈ G D D',
      Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) →
      (p_fn D r ≤ Real.exp (2 * ε) * p_fn D' r ∧ p_fn D' r ≤ Real.exp (2 * ε) * p_fn D r) ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ (160 * ε / L) * dot v ((V_fn D' r).mulVec v)) ∧
      (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ (64 * ε * tL / L) * Real.sqrt (dot v ((V_fn D' r).mulVec v))) := by
    intro D D' _ r hrG hmaxp
    have hgood : TwoSidedIndist ε (Real.exp (-L / 2))
        (releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) (Measure.dirac 1) L_law)
        (releaseMeasure (p_fn D' r) (b_fn D' r) (V_fn D' r) (Measure.dirac 1) L_law) := by
      rw [← hκ_eq D r, ← hκ_eq D' r]; exact hrG
    obtain ⟨hp_pos, hp'_pos, hlog, hind_prod⟩ := good_seed_conditional_passing_indist
      (by linarith) hε_lo hε_hi (hp_range D r) (hp_range D' r) hmaxp (Measure.dirac 1) L_law hgood
    have hmap_dirac : ∀ (b : Vec d) (V : Mat d),
        Measure.map (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) ((Measure.dirac (1 : ℝ)).prod L_law) =
        Measure.map (fun x : Vec d => b + (CFC.sqrt V).mulVec x) L_law := by
      intro b V
      have hm1 : Measurable (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) :=
        measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
      have hm2 : Measurable (fun x : Vec d => b + (CFC.sqrt V).mulVec x) :=
        measurable_const.add (measurable_mulVec _)
      ext E hE
      rw [Measure.map_apply hm1 hE, Measure.map_apply hm2 hE,
          Measure.prod_apply (hm1 hE), lintegral_dirac]
      simp [Set.preimage]
    rw [hmap_dirac, hmap_dirac] at hind_prod
    have htc := tail_cancel_unmixed (by linarith) hε_lo hε_hi hL_nd hL_iso hL_sym hL_lc
      htL_pos htL_eq (hV_psd D r) (hV_psd D' r) hind_prod
    have hp_ratio : p_fn D r ≤ Real.exp (2 * ε) * p_fn D' r ∧ p_fn D' r ≤ Real.exp (2 * ε) * p_fn D r := by
      have h1 : p_fn D r / p_fn D' r ≤ Real.exp (2 * ε) := by
        rw [← Real.exp_log (div_pos hp_pos hp'_pos)]
        exact Real.exp_le_exp.mpr (abs_le.mp hlog).2
      have h2 : p_fn D' r / p_fn D r ≤ Real.exp (2 * ε) := by
        rw [← Real.exp_log (div_pos hp'_pos hp_pos), Real.log_div hp'_pos.ne' hp_pos.ne']
        have hlog' := (abs_le.mp hlog).1
        rw [Real.log_div hp_pos.ne' hp'_pos.ne'] at hlog'
        exact Real.exp_le_exp.mpr (by linarith)
      exact ⟨(div_le_iff₀ hp'_pos).mp h1, (div_le_iff₀ hp_pos).mp h2⟩
    exact ⟨hp_ratio, fun v => (htc v).1, fun v => (htc v).2.1⟩
  -- Tiny bad-seed bound: n * m * bad_prob ≤ (1 / 1000000) * m * L⁻²
  have hbad_tiny : (n : ℝ) * (m : ℝ) * bad_prob ≤ (1 / 1000000 : ℝ) * (m : ℝ) * L ^ (-2 : ℝ) := by
    dsimp only [bad_prob]; split_ifs with hdim
    · -- n ≤ m * L / (32 * log L * ε) ≤ d * L * exp(L/16) ≤ exp(L/8) * L * exp(L/16)
      have hn_le : (n : ℝ) ≤ (d : ℝ) * L * Real.exp (L / 16) := by
        have h1 : (n : ℝ) * (r_exp * ε) ≤ (m : ℝ) := by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
        have h2 : (n : ℝ) ≤ (m : ℝ) / (r_exp * ε) := (le_div_iff₀ (mul_pos hr_pos hε_pos)).mpr h1
        have hm_le_d : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d k
        have h3 : (1 : ℝ) / (r_exp * ε) ≤ L * Real.exp (L / 16) := by
          dsimp only [r_exp]
          rw [div_le_iff₀ (by positivity)]
          have hexp_inv : 1 ≤ ε * Real.exp (L / 16) := by
            have := mul_le_mul_of_nonneg_right hε_lo (Real.exp_pos (L / 16)).le
            rwa [← Real.exp_add, show -L / 16 + L / 16 = 0 by ring, Real.exp_zero] at this
          have h32 : (1 : ℝ) ≤ 32 * Real.log L := by linarith
          calc (1 : ℝ) ≤ 32 * Real.log L * (ε * Real.exp (L / 16)) := by nlinarith
            _ = L * Real.exp (L / 16) * (32 * Real.log L / L * ε) := by field_simp [hL_pos.ne']
        calc (n : ℝ) ≤ (m : ℝ) * (1 / (r_exp * ε)) := by rw [mul_one_div]; exact h2
          _ ≤ (d : ℝ) * (L * Real.exp (L / 16)) := mul_le_mul hm_le_d h3 (by positivity) (Nat.cast_nonneg d)
          _ = (d : ℝ) * L * Real.exp (L / 16) := by ring
      -- Need: 2 * d * L * exp(L/16) * exp(-L/2) ≤ 10⁻⁶ * L⁻², i.e., 2 * L³ * exp(-5L/16) ≤ 10⁻⁶
      have hL3 : 2 * L ^ 3 * Real.exp (-5 * L / 16) ≤ 1 / 1000000 := by
        have hL_ge : (1 : ℝ) ≤ L / 64 := by linarith
        -- exp(5L/16) ≥ (5L/16)^4 / 24 ≥ L^4 / 400 ≥ 640 * L^3 / 400... wait: use exp(x) ≥ x^4 / 24!
        -- Better: exp(5L/16) = exp(L/4) * exp(L/16), with exp(L/4) ≥ exp(160) > 10^10 and exp(L/16) ≥ (L/16)^3 / 6!
        have hexp_pow3 : ∀ x : ℝ, 0 ≤ x → x ^ 3 / 6 ≤ Real.exp x := fun x hx => by
          have h1 := Real.sum_le_exp_of_nonneg hx 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
          norm_num at h1; nlinarith [sq_nonneg x]
        have hexp_pow4 : ∀ x : ℝ, 0 ≤ x → x ^ 4 / 24 ≤ Real.exp x := fun x hx => by
          have h1 := Real.sum_le_exp_of_nonneg hx 5
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
          norm_num at h1; nlinarith [sq_nonneg x, pow_nonneg hx 3]
        have h1 : (5 * L / 16) ^ 4 / 24 ≤ Real.exp (5 * L / 16) := hexp_pow4 (5 * L / 16) (by positivity)
        have h2 : Real.exp (5 * L / 16) = Real.exp (L / 4) * Real.exp (L / 16) := by
          rw [← Real.exp_add]; congr 1; ring
        -- exp(L/4) ≥ exp(160) ≥ (160)^4 / 24 > 2 * 10^7, and exp(L/16) ≥ (L/16)^3 / 6 = L^3 / 24576
        have h3 : (160 : ℝ) ^ 4 / 24 ≤ Real.exp (L / 4) :=
          le_trans (hexp_pow4 160 (by norm_num)) (Real.exp_le_exp.mpr (by linarith))
        have h4 : (L / 16) ^ 3 / 6 ≤ Real.exp (L / 16) := hexp_pow3 (L / 16) (by positivity)
        -- Wait: (160^4 / 24) / 24576 = 27306666 / 24576 ≈ 1111, not quite 2 * 10^6!
        -- Use exp(L/8) ≥ (80)^4 / 24 > 1.7 * 10^6 AND exp(L/8) ≥ 1000!
        have h5 : Real.exp (5 * L / 16) = Real.exp (L / 8) * Real.exp (L / 8) * Real.exp (L / 16) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h6 : (80 : ℝ) ^ 4 / 24 ≤ Real.exp (L / 8) :=
          le_trans (hexp_pow4 80 (by norm_num)) (Real.exp_le_exp.mpr (by linarith))
        have hprod : 2 * 1000000 * L ^ 3 ≤ Real.exp (5 * L / 16) := by
          rw [h5]
          have h7 : ((80 : ℝ) ^ 4 / 24) * ((80 : ℝ) ^ 4 / 24) * ((L / 16) ^ 3 / 6) ≤
              Real.exp (L / 8) * Real.exp (L / 8) * Real.exp (L / 16) :=
            mul_le_mul (mul_le_mul h6 h6 (by positivity) (Real.exp_pos _).le) h4 (by positivity) (by positivity)
          have h8 : 2 * 1000000 * L ^ 3 ≤ ((80 : ℝ) ^ 4 / 24) * ((80 : ℝ) ^ 4 / 24) * ((L / 16) ^ 3 / 6) := by
            have : 0 ≤ L ^ 3 := by positivity
            nlinarith
          exact le_trans h8 h7
        have hinv : Real.exp (-5 * L / 16) = (Real.exp (5 * L / 16))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hL_neg2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
      rw [hL_neg2]
      have hstep : (n : ℝ) * (2 * Real.exp (-L / 2)) ≤ (1 / 1000000 : ℝ) * (L ^ 2)⁻¹ := by
        have h1 : (n : ℝ) * (2 * Real.exp (-L / 2)) ≤ 2 * L * Real.exp (-5 * L / 16) := by
          calc (n : ℝ) * (2 * Real.exp (-L / 2))
              ≤ ((d : ℝ) * L * Real.exp (L / 16)) * (2 * Real.exp (-L / 2)) :=
                mul_le_mul_of_nonneg_right hn_le (by positivity)
            _ ≤ (Real.exp (L / 8) * L * Real.exp (L / 16)) * (2 * Real.exp (-L / 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdim hL_pos.le) (Real.exp_pos _).le) (by positivity)
            _ = 2 * L * (Real.exp (L / 8) * Real.exp (L / 16) * Real.exp (-L / 2)) := by ring
            _ = 2 * L * Real.exp (-5 * L / 16) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        have h2 : 2 * L * Real.exp (-5 * L / 16) ≤ (1 / 1000000 : ℝ) * (L ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hL_pos)]
          linarith [show 2 * L * Real.exp (-5 * L / 16) * L ^ 2 = 2 * L ^ 3 * Real.exp (-5 * L / 16) by ring]
        exact le_trans h1 h2
      calc (n : ℝ) * (m : ℝ) * (2 * Real.exp (-L / 2))
          = (m : ℝ) * ((n : ℝ) * (2 * Real.exp (-L / 2))) := by ring
        _ ≤ (m : ℝ) * ((1 / 1000000 : ℝ) * (L ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg m)
        _ = (1 / 1000000 : ℝ) * (m : ℝ) * (L ^ 2)⁻¹ := by ring
    · simp only [mul_zero]; positivity
  -- Choose a SINGLE finite box parameter M large enough that boundary terms ≤ 10⁻⁶ * m * L⁻²!
  let M : ℝ := max 2 (10000000 * (d : ℝ) ^ 2 * L ^ 2)
  have hM_ge1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_bd : (m : ℝ) * (m : ℝ) * (d : ℝ) / M ≤ (1 / 1000000 : ℝ) * (m : ℝ) * L ^ (-2 : ℝ) := by
    have hL_neg2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    rw [hL_neg2, div_le_iff₀ hM_pos]
    have hm_le_d : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d k
    have hM_ge : 10000000 * (d : ℝ) ^ 2 * L ^ 2 ≤ M := le_max_right _ _
    have h1 : (1 / 1000000 : ℝ) * (m : ℝ) * (L ^ 2)⁻¹ * (10000000 * (d : ℝ) ^ 2 * L ^ 2) =
        10 * (m : ℝ) * (d : ℝ) ^ 2 := by field_simp [hL_pos.ne']; ring
    have h2 : (m : ℝ) * (m : ℝ) * (d : ℝ) ≤ 10 * (m : ℝ) * (d : ℝ) ^ 2 := by
      have hmd : (m : ℝ) * (m : ℝ) ≤ (m : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hm_le_d (Nat.cast_nonneg m)
      nlinarith [mul_le_mul_of_nonneg_right hmd (Nat.cast_nonneg (α := ℝ) d), mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (d : ℝ))]
    calc (m : ℝ) * (m : ℝ) * (d : ℝ) ≤ 10 * (m : ℝ) * (d : ℝ) ^ 2 := h2
      _ = (1 / 1000000 : ℝ) * (m : ℝ) * (L ^ 2)⁻¹ * (10000000 * (d : ℝ) ^ 2 * L ^ 2) := h1.symm
      _ ≤ (1 / 1000000 : ℝ) * (m : ℝ) * (L ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left hM_ge (by positivity)
  -- Consecutive disjoint blocks A j of size m
  let A : Fin k → Finset (Fin d) := fun j =>
    Finset.univ.filter fun i : Fin d => j.val * m ≤ i.val ∧ i.val < (j.val + 1) * m
  have hA_card : ∀ j : Fin k, (A j).card = m := fun j => by
    have hjm : (j.val + 1) * m = j.val * m + m := by ring
    have hbij : (A j).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val - j.val * m) ?_ ?_ ?_
      · intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; omega
      · intro i1 hi1 i2 hi2 heq
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        have hlt : j.val * m + r < d := by
          have hj : j.val + 1 ≤ k := j.isLt
          have h1 : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          omega
        refine ⟨⟨j.val * m + r, hlt⟩, ?_, by simp⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rwa [Finset.card_range] at hbij
  have hA_lt : ∀ {j1 j2 : Fin k}, j1.val < j2.val → ∀ a ∈ A j1, ∀ b ∈ A j2, a < b := by
    intro j1 j2 hj a ha b hb
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h1 : (j1.val + 1) * m ≤ j2.val * m := Nat.mul_le_mul_right m hj
    exact Fin.lt_def.mpr (by omega)
  have hA_disj : ∀ {j1 j2 : Fin k}, j1.val < j2.val → Disjoint (A j1) (A j2) := fun hj =>
    Finset.disjoint_left.mpr fun a ha1 ha2 => (lt_irrefl a) (hA_lt hj a ha1 a ha2)
  -- Setup priorM d M and μ0
  let μ0 := gaussianSampleMeasure n d 0 1
  haveI : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  haveI : IsProbabilityMeasure (priorM d M) := isProbabilityMeasure_priorM (d := d) hM_pos
  -- Define CS, HS, wS parameterized by p = (μ, T)
  let C_mat : (LTIdx d → ℝ) → (Fin n → Vec d) → R → Mat d := fun T D r =>
    (unitLTMat T)⁻¹ * V_fn D r * Matrix.transpose (unitLTMat T)⁻¹
  let H_mat : (LTIdx d → ℝ) → (Fin n → Vec d) → R → Mat d := fun T D r =>
    (α ^ 2 + (C_mat T D r).trace)⁻¹ • C_mat T D r
  have hC_psd : ∀ T D r, (C_mat T D r).PosSemidef := fun T D r => by
    dsimp only [C_mat]
    have h1 := (hV_psd D r).mul_mul_conjTranspose_same (unitLTMat T)⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hH_psd : ∀ T D r, (H_mat T D r).PosSemidef := fun T D r =>
    (hC_psd T D r).smul (inv_nonneg.mpr (by linarith [hα2, psd_trace_nonneg (hC_psd T D r)]))
  have htrH_le1 : ∀ T D r, (H_mat T D r).trace ≤ 1 := fun T D r => by
    dsimp only [H_mat]
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div, div_le_one (by linarith [hα2, psd_trace_nonneg (hC_psd T D r)])]
    linarith
  have hm_aff_joint := measurable_affineDataset_unitLTMat n d
  have haff_all : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R =>
      ((q.1.1, affineDataset (unitLTMat q.1.1.2) q.1.1.1 q.1.2), q.2)) :=
    (hm_aff_joint.comp measurable_fst).prodMk measurable_snd
  have haff_p : ∀ p : Vec d × (LTIdx d → ℝ),
      Measurable (fun q : (Fin n → Vec d) × R => ((p, affineDataset (unitLTMat p.2) p.1 q.1), q.2)) :=
    fun p => measurable_fix_fst_of_3 haff_all p
  have hC_meas_3 : ∀ j l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => C_mat q.1.1.2 q.1.2 q.2 j l) := fun j l => by
    dsimp only [C_mat]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun s _ =>
      (Finset.measurable_sum Finset.univ fun t _ =>
        ((measurable_unitLTMat_inv_entry j t).comp ((measurable_snd.comp measurable_fst).comp measurable_fst)).mul
          ((hV_meas t s).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        ((measurable_unitLTMat_inv_entry l s).comp ((measurable_snd.comp measurable_fst).comp measurable_fst))
  have hH_meas_3 : ∀ j l : Fin d,
      Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => H_mat q.1.1.2 q.1.2 q.2 j l) := fun j l => by
    dsimp only [H_mat]; simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_const.add (Finset.measurable_sum Finset.univ fun s _ => hC_meas_3 s s)).inv).mul (hC_meas_3 j l)
  have hw_meas_3 : Measurable (fun q : ((Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d)) × R => powWeight L (p_fn q.1.2 q.2)) :=
    (measurable_powWeight L).comp (hp_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  -- Define block energies Q j := ∫ p, ∫ Z, ∫ r, w * blockTrace (A j) H ∂ρ_R ∂μ0 ∂(priorM d M)
  let q_pt : Fin k → Vec d × (LTIdx d → ℝ) → ℝ := fun j p =>
    ∫ Z, ∫ r, powWeight L (p_fn (affineDataset (unitLTMat p.2) p.1 Z) r) *
      blockTrace (A j) (H_mat p.2 (affineDataset (unitLTMat p.2) p.1 Z) r) ∂ρ_R ∂μ0
  let Q : Fin k → ℝ := fun j => ∫ p, q_pt j p ∂(priorM d M)
  have hq_pt_meas : ∀ j, Measurable (q_pt j) := fun j =>
    measurable_ukQpt α L (A j) ρ_R p_fn V_fn hp_meas hV_meas
  have hq_pt_range : ∀ j p, 0 ≤ q_pt j p ∧ q_pt j p ≤ 1 := fun j p =>
    ukQpt_range hα_pos hL (A j) ρ_R p_fn V_fn hp_meas hV_meas hp_range hV_psd p
  have hQ_range : ∀ j, 0 ≤ Q j ∧ Q j ≤ 1 := fun j => by
    refine ⟨integral_nonneg fun p => (hq_pt_range j p).1, ?_⟩
    calc Q j ≤ ∫ _p, (1 : ℝ) ∂(priorM d M) := integral_mono
          (Integrable.of_bound (hq_pt_meas j).aestronglyMeasurable 1 (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (hq_pt_range j p).1]; exact (hq_pt_range j p).2))
          (integrable_const 1) (fun p => (hq_pt_range j p).2)
      _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  -- ==========================================================================
  -- STEP A (Base case): Translation score on block A 0 forces Q 0 ≥ L⁻²!
  -- ==========================================================================
  have hQ0_ge : L ^ (-2 : ℝ) ≤ Q ⟨0, hk_pos⟩ := by
    have hη_K : 64 * ε * tL / (500 * L) ≤ 1 / 4 := by
      have hd96 : (96 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 96 ≤ d)
      have hsqd : (97 / 10 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 97 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hsqL : (97 / 10 : ℝ) ≤ Real.sqrt L := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 97 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have h1 : Real.sqrt L ≤ L / (97 / 10 : ℝ) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg L]
      have h2 : L / Real.sqrt (d : ℝ) ≤ L / (97 / 10 : ℝ) :=
        div_le_div_of_nonneg_left hL_pos.le (by norm_num) hsqd
      have htL_bd : tL ≤ 18 * (L / (97 / 10 : ℝ)) := le_trans hquant.1 (mul_le_mul_of_nonneg_left (max_le h1 h2) (by norm_num))
      rw [div_le_iff₀ (by positivity)]
      nlinarith [htL_pos, hε_pos, hε_hi, hL_pos]
    have htrans_combined : (m : ℝ) / 100000 ≤
        (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ)) +
          4 * α * Real.sqrt (m : ℝ) * bad_prob) + (m : ℝ) * α * (d : ℝ) / M :=
      unknown_cov_trans_ineq (A ⟨0, hk_pos⟩) (hA_card ⟨0, hk_pos⟩) hm_ge4
        hα_pos hε_pos hε_hi hL htL_pos hη_K hbad_nn hM_ge1 ρ_R L_law hL_nd hL_iso hL_sym hL_lc
        p_fn b_fn V_fn hp_meas hb_meas hV_meas hp_range hV_psd G hG_meas hG_bad hG_sens hacc
    -- Deduce Q 0 ≥ L⁻² by contradiction!
    by_contra hQ0_lt
    push Not at hQ0_lt
    have hL_neg2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    have hτ_le : τ ≤ L ^ (-2 : ℝ) := by
      dsimp only [τ]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsqrt_Q0 : Real.sqrt (Q ⟨0, hk_pos⟩ + τ) ≤ 2 / L := by
      have h1 : Q ⟨0, hk_pos⟩ + τ ≤ (2 / L) ^ 2 := by
        rw [div_pow, show (2 : ℝ) ^ 2 / L ^ 2 = 4 * (L ^ 2)⁻¹ by ring]
        rw [hL_neg2] at hQ0_lt hτ_le
        linarith
      calc Real.sqrt (Q ⟨0, hk_pos⟩ + τ) ≤ Real.sqrt ((2 / L) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 / L := Real.sqrt_sq (by positivity)
    -- Bound each term on RHS of htrans_combined:
    have ht1 : (n : ℝ) * (778 * α * ε * r_exp) ≤ (m : ℝ) / 1000000 := by
      have h1 : (n : ℝ) * (778 * α * ε * r_exp) ≤ 778 * ((n : ℝ) * r_exp * ε) := by
        have hnn : 0 ≤ (n : ℝ) * r_exp * ε := by positivity
        nlinarith [hα_le]
      linarith
    have ht2 : (n : ℝ) * (778 * α * ε * ((tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ))) ≤ (m : ℝ) / 1000000 := by
      have htL_div : tL / L ≤ 18 := (div_le_iff₀ hL_pos).mpr htL_le_18L
      have h1 : (tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ) ≤ 36 / L := by
        calc (tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ) ≤ 18 * (2 / L) :=
              mul_le_mul htL_div hsqrt_Q0 (Real.sqrt_nonneg _) (by norm_num)
          _ = 36 / L := by ring
      have h36 : 36 / L ≤ r_exp := by
        dsimp only [r_exp]; exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
      have h2 : (n : ℝ) * (778 * α * ε * ((tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ))) ≤ (n : ℝ) * (778 * α * ε * r_exp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans h1 h36) (by positivity)) (Nat.cast_nonneg n)
      linarith
    have ht3 : (n : ℝ) * (4 * α * Real.sqrt (m : ℝ) * bad_prob) ≤ (m : ℝ) / 1000000 := by
      have hsqrt_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m), Real.sqrt_nonneg (m : ℝ)]
      have hL2_le : L ^ (-2 : ℝ) ≤ 1 / 4 := by
        rw [hL_neg2, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num)]; nlinarith
      calc (n : ℝ) * (4 * α * Real.sqrt (m : ℝ) * bad_prob)
          ≤ 4 * ((n : ℝ) * (m : ℝ) * bad_prob) := by
            have h1 : 4 * α * Real.sqrt (m : ℝ) * bad_prob ≤ 4 * (m : ℝ) * bad_prob := by
              have h2 : α * Real.sqrt (m : ℝ) ≤ 1 * (m : ℝ) :=
                mul_le_mul hα_le hsqrt_m (Real.sqrt_nonneg _) zero_le_one
              nlinarith
            have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
            linarith
        _ ≤ 4 * ((1 / 1000000 : ℝ) * (m : ℝ) * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hbad_tiny (by norm_num)
        _ ≤ 4 * ((1 / 1000000 : ℝ) * (m : ℝ) * (1 / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2_le (by positivity)) (by norm_num)
        _ = (m : ℝ) / 1000000 := by ring
    have ht4 : (m : ℝ) * α * (d : ℝ) / M ≤ (m : ℝ) / 1000000 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have h1 : (m : ℝ) * α * (d : ℝ) / M ≤ (m : ℝ) * (m : ℝ) * (d : ℝ) / M := by
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        have hα_le_m : α ≤ (m : ℝ) := le_trans hα_le hm1
        have hma : (m : ℝ) * α ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hα_le_m (Nat.cast_nonneg m)
        exact mul_le_mul_of_nonneg_right hma (Nat.cast_nonneg d)
      have hL2_le1 : L ^ (-2 : ℝ) ≤ 1 := by
        rw [hL_neg2]; exact inv_le_one_of_one_le₀ (by nlinarith)
      calc (m : ℝ) * α * (d : ℝ) / M ≤ (m : ℝ) * (m : ℝ) * (d : ℝ) / M := h1
        _ ≤ (1 / 1000000 : ℝ) * (m : ℝ) * L ^ (-2 : ℝ) := hM_bd
        _ ≤ (1 / 1000000 : ℝ) * (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hL2_le1 (by positivity)
        _ = (m : ℝ) / 1000000 := by ring
    have hm_posr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    linarith [show (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ)) +
        4 * α * Real.sqrt (m : ℝ) * bad_prob) =
      (n : ℝ) * (778 * α * ε * r_exp) +
      (n : ℝ) * (778 * α * ε * ((tL / L) * Real.sqrt (Q ⟨0, hk_pos⟩ + τ))) +
      (n : ℝ) * (4 * α * Real.sqrt (m : ℝ) * bad_prob) by ring]
  -- ==========================================================================
  -- STEP B (Inductive step): Shear score on (A j, A (j+1)) forces Q (j+1) > 2 Q j!
  -- ==========================================================================
  have hQ_step : ∀ (j : ℕ) (hj : j + 1 < k),
      L ^ (-2 : ℝ) ≤ Q ⟨j, by omega⟩ → 2 * Q ⟨j, by omega⟩ ≤ Q ⟨j + 1, hj⟩ := by
    intro j hj hQj_ge
    have hcomb : ((m : ℝ) / 2) * Q ⟨j, by omega⟩ ≤
        (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ)) + 2 * (m : ℝ) * bad_prob) +
        (m : ℝ) * (m : ℝ) * (d : ℝ) / M :=
      unknown_cov_shear_ineq (A ⟨j, by omega⟩) (A ⟨j + 1, hj⟩) (hA_card ⟨j, by omega⟩) (hA_card ⟨j + 1, hj⟩) hm_ge4
        (hA_lt (show (⟨j, by omega⟩ : Fin k).val < (⟨j + 1, hj⟩ : Fin k).val by simp))
        hα_pos hε_pos hε_hi hL hbad_nn hM_ge1 ρ_R p_fn V_fn hp_meas hV_meas hp_range hV_psd G hG_meas hG_bad
        (fun D D' hnb r hrG hp => (hG_sens D D' hnb r hrG hp).1)
        (fun D D' hnb r hrG hp => (hG_sens D D' hnb r hrG hp).2.1)
    by_contra hlt
    push Not at hlt
    have hτ_le_Qj : τ ≤ Q ⟨j, by omega⟩ :=
      le_trans (by dsimp only [τ]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hQj_ge
    have hQj_pos : 0 < Q ⟨j, by omega⟩ := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos (-2 : ℝ)) hQj_ge
    have hsqrt_le : Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ)) ≤ 3 * Q ⟨j, by omega⟩ := by
      calc Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ))
          ≤ Real.sqrt ((2 * Q ⟨j, by omega⟩) * (3 * Q ⟨j, by omega⟩)) :=
            Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by linarith [(hQ_range ⟨j + 1, hj⟩).1]) (by linarith))
        _ ≤ Real.sqrt ((3 * Q ⟨j, by omega⟩) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 3 * Q ⟨j, by omega⟩ := Real.sqrt_sq (by linarith)
    have ht1 : (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ))) ≤
        ((m : ℝ) / 8) * Q ⟨j, by omega⟩ := by
      calc (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ)))
          ≤ (n : ℝ) * (12 * r_exp * ε * (3 * Q ⟨j, by omega⟩)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (Nat.cast_nonneg n)
        _ = 36 * ((n : ℝ) * r_exp * ε) * Q ⟨j, by omega⟩ := by ring
        _ ≤ 36 * ((1 / 1000000000 : ℝ) * (m : ℝ)) * Q ⟨j, by omega⟩ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) hQj_pos.le
        _ ≤ ((m : ℝ) / 8) * Q ⟨j, by omega⟩ := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have ht2 : (n : ℝ) * (2 * (m : ℝ) * bad_prob) ≤ ((m : ℝ) / 8) * Q ⟨j, by omega⟩ := by
      calc (n : ℝ) * (2 * (m : ℝ) * bad_prob) = 2 * ((n : ℝ) * (m : ℝ) * bad_prob) := by ring
        _ ≤ 2 * ((1 / 1000000 : ℝ) * (m : ℝ) * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hbad_tiny (by norm_num)
        _ ≤ 2 * ((1 / 1000000 : ℝ) * (m : ℝ) * Q ⟨j, by omega⟩) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQj_ge (by positivity)) (by norm_num)
        _ ≤ ((m : ℝ) / 8) * Q ⟨j, by omega⟩ := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have ht3 : (m : ℝ) * (m : ℝ) * (d : ℝ) / M ≤ ((m : ℝ) / 8) * Q ⟨j, by omega⟩ := by
      calc (m : ℝ) * (m : ℝ) * (d : ℝ) / M ≤ (1 / 1000000 : ℝ) * (m : ℝ) * L ^ (-2 : ℝ) := hM_bd
        _ ≤ (1 / 1000000 : ℝ) * (m : ℝ) * Q ⟨j, by omega⟩ := mul_le_mul_of_nonneg_left hQj_ge (by positivity)
        _ ≤ ((m : ℝ) / 8) * Q ⟨j, by omega⟩ := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hm_posr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith [show (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ)) + 2 * (m : ℝ) * bad_prob) =
      (n : ℝ) * (12 * r_exp * ε * Real.sqrt ((Q ⟨j, by omega⟩ + τ) * (Q ⟨j + 1, hj⟩ + τ))) + (n : ℝ) * (2 * (m : ℝ) * bad_prob) by ring]
  -- ==========================================================================
  -- STEP C (Block chaining contradiction): Q (k-1) ≥ 2^(k-1) * L⁻² > 1 ≥ Q (k-1)!
  -- ==========================================================================
  have hQ_ind : ∀ (j : ℕ) (hj : j < k), (2 : ℝ) ^ j * L ^ (-2 : ℝ) ≤ Q ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; simpa using hQ0_ge
    | succ j ih =>
      intro hj
      have hj0 : j < k := by omega
      have h1 := ih hj0
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hQj_ge : L ^ (-2 : ℝ) ≤ Q ⟨j, hj0⟩ :=
        le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hL_pos (-2 : ℝ)).le hge1) h1
      have hstep := hQ_step j hj hQj_ge
      calc (2 : ℝ) ^ (j + 1) * L ^ (-2 : ℝ) = 2 * ((2 : ℝ) ^ j * L ^ (-2 : ℝ)) := by ring
        _ ≤ 2 * Q ⟨j, hj0⟩ := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ Q ⟨j + 1, hj⟩ := hstep
  have hlast := hQ_ind (k - 1) (by omega)
  have hle1 := (hQ_range ⟨k - 1, by omega⟩).2
  -- Show 1 < 2^(k-1) * L⁻², i.e., L² < 2^(k-1) (since k ≥ 4 log L and 4 log 2 > 2.77)!
  have hgt1 : 1 < (2 : ℝ) ^ (k - 1) * L ^ (-2 : ℝ) := by
    have hL_neg2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    rw [hL_neg2, ← div_eq_mul_inv, one_lt_div (sq_pos_of_pos hL_pos)]
    -- Need L² < 2^(k-1). Equivalently 2 log L < (k - 1) * log 2.
    -- Since log 2 > 0.69 (exp(0.69) < 2) and k ≥ 4 log L:
    -- (k - 1) * log 2 ≥ (4 log L - 1) * 0.69 = 2.76 log L - 0.69 > 2 log L (since 0.76 * 6 > 4.5 > 0.69)!
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h1 := Real.exp_bound (x := (0.69 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2; linarith
    have hk_ge : 4 * Real.log L ≤ (k : ℝ) := Nat.le_ceil _
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog_lt : Real.log (L ^ 2) < Real.log ((2 : ℝ) ^ (k - 1)) := by
      rw [Real.log_pow, Real.log_pow, hk1_cast]
      norm_num
      nlinarith
    exact (Real.log_lt_log_iff (sq_pos_of_pos hL_pos) (by positivity)).mp hlog_lt
  linarith

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
