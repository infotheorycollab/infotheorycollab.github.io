import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantUnknownCovPrior

/-!
# Theorem 2, Part (b): Non-Equivariant Unknown-Covariance Barrier

Formalizes Theorem 2, Part (b) (`thm:nonequivariant`, unknown covariance `Σ ≻ 0`, eq. 14) of
*A Log-Concave Perturbation Barrier for Differentially Private Gaussian Estimation*:

For any public-seed `(ε, e^{-L})`-DP log-concave perturbation mechanism with `S ≡ 1`
(with no equivariance assumption), `0 < α ≤ 1`, `L ≥ 640`, `e^{-L/16} ≤ ε ≤ 1`,
`d ≥ 4 ⌈4 log L⌉`, and either `d ≤ e^{L/8}` or constant seed `R`, achieving
`(2/3)`-Mahalanobis accuracy for all `(μ, Σ) ∈ ℝ^d × S_{++}^d` forces
`n ≥ c * d * L / (ε * (log L)²)` for an explicit universal constant `c > 0`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators MatrixOrder

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-! ### 1. Block Projections, Independence, and Integral Cauchy–Schwarz Helpers -/

/-- Projection of `v : Vec d` onto coordinate block `A : Finset (Fin d)`. -/
def blockVec {d : ℕ} (A : Finset (Fin d)) (v : Vec d) : Vec d :=
  fun k => if k ∈ A then v k else 0

/-- Squared Euclidean norm of `v` restricted to block `A`. -/
def blockNormSq {d : ℕ} (A : Finset (Fin d)) (v : Vec d) : ℝ :=
  ∑ a ∈ A, (v a) ^ 2

/-- Trace of `H` restricted to block `A`. -/
def blockTrace {d : ℕ} (A : Finset (Fin d)) (H : Mat d) : ℝ :=
  ∑ a ∈ A, H a a

lemma blockNormSq_nonneg {d : ℕ} (A : Finset (Fin d)) (v : Vec d) : 0 ≤ blockNormSq A v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blockNormSq_eq_euclidNormSq_blockVec {d : ℕ} (A : Finset (Fin d)) (v : Vec d) :
    blockNormSq A v = euclidNormSq (blockVec A v) := by
  unfold blockNormSq euclidNormSq blockVec
  have h1 : ∀ i : Fin d, (if i ∈ A then v i else 0) ^ 2 = if i ∈ A then (v i) ^ 2 else 0 := fun i => by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]

lemma blockNormSq_le_euclidNormSq {d : ℕ} (A : Finset (Fin d)) (v : Vec d) :
    blockNormSq A v ≤ euclidNormSq v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _

lemma blockTrace_nonneg {d : ℕ} (A : Finset (Fin d)) {H : Mat d} (hH : H.PosSemidef) :
    0 ≤ blockTrace A H :=
  Finset.sum_nonneg fun a _ => psd_diag_nonneg hH a

lemma blockTrace_le_trace {d : ℕ} (A : Finset (Fin d)) {H : Mat d} (hH : H.PosSemidef) :
    blockTrace A H ≤ H.trace :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun a _ _ => psd_diag_nonneg hH a

lemma dot_blockVec_eq_sum {d : ℕ} (A : Finset (Fin d)) (u v : Vec d) :
    dot (blockVec A u) v = ∑ a ∈ A, u a * v a := by
  unfold dot blockVec
  have h1 : ∀ k : Fin d, (if k ∈ A then u k else 0) * v k = if k ∈ A then u k * v k else 0 := fun k => by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]

lemma dot_blockVec_mulVec_blockVec {d : ℕ} (A B : Finset (Fin d)) (H : Mat d) (y z : Vec d) :
    dot (blockVec B y) (H.mulVec (blockVec A z)) = ∑ a ∈ A, ∑ b ∈ B, H b a * (y b * z a) := by
  rw [dot_blockVec_eq_sum]
  have h1 : ∀ b ∈ B, y b * (H.mulVec (blockVec A z)) b = ∑ a ∈ A, H b a * (y b * z a) := fun b _ => by
    simp only [Matrix.mulVec, dotProduct, blockVec]
    have h2 : ∀ a : Fin d, H b a * (if a ∈ A then z a else 0) = if a ∈ A then H b a * z a else 0 := fun a => by
      split_ifs <;> ring
    simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

lemma dot_mulVec_eq_dot_transpose_mulVec {d : ℕ} (A : Mat d) (u v : Vec d) :
    dot u (A.mulVec v) = dot ((Matrix.transpose A).mulVec u) v := by
  change u ⬝ᵥ A.mulVec v = (Matrix.transpose A).mulVec u ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma abs_dot_le_euclidNorm {d : ℕ} (u v : Vec d) :
    |dot u v| ≤ euclidNorm u * euclidNorm v := by
  have hsq : |dot u v| ^ 2 ≤ euclidNormSq u * euclidNormSq v := by
    unfold dot euclidNormSq
    calc |∑ k : Fin d, u k * v k| ^ 2
        ≤ (∑ k : Fin d, |u k * v k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
      _ = (∑ k : Fin d, |u k| * |v k|) ^ 2 := by simp_rw [abs_mul]
      _ ≤ (∑ k : Fin d, |u k| ^ 2) * (∑ k : Fin d, |v k| ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ k : Fin d, (u k) ^ 2) * (∑ k : Fin d, (v k) ^ 2) := by simp_rw [sq_abs]
  unfold euclidNorm
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_mul (euclidNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

lemma euclidNorm_sub_le' {d : ℕ} (u v : Vec d) :
    euclidNorm (u - v) ≤ euclidNorm u + euclidNorm v := by
  have hsq : euclidNormSq (u - v) ≤ (euclidNorm u + euclidNorm v) ^ 2 := by
    have hexp : euclidNormSq (u - v) = euclidNormSq u + euclidNormSq v - 2 * dot u v := by
      unfold euclidNormSq dot
      simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : (∑ k : Fin d, 2 * u k * v k) = 2 * ∑ k : Fin d, u k * v k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hexp, add_sq, euclidNorm_sq, euclidNorm_sq]
    linarith [(abs_le.mp (abs_dot_le_euclidNorm u v)).1]
  unfold euclidNorm
  calc Real.sqrt (euclidNormSq (u - v)) ≤ Real.sqrt ((euclidNorm u + euclidNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclidNorm u + euclidNorm v := Real.sqrt_sq (add_nonneg (euclidNorm_nonneg u) (euclidNorm_nonneg v))

/-- For PSD `H` and block `A`, `E_{x ~ N(0, I_d)}[√(x_Aᵀ H x_A)] ≤ √(tr H_{AA})`. -/
lemma stdGaussian_sqrt_blockQuadForm_le {d : ℕ} (A : Finset (Fin d)) {H : Mat d} (hH : H.PosSemidef) :
    (∫ x : Vec d, Real.sqrt (dot (blockVec A x) (H.mulVec (blockVec A x))) ∂(stdGaussian d)) ≤
      Real.sqrt (blockTrace A H) := by
  let P : Mat d := Matrix.diagonal (fun k : Fin d => if k ∈ A then (1 : ℝ) else 0)
  have hP_sym : Matrix.transpose P = P := Matrix.diagonal_transpose _
  have hPHP : (P * H * P).PosSemidef := by
    have h1 := hH.conjTranspose_mul_mul_same P
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hP_sym] at h1
  have hP_mul : ∀ x : Vec d, P.mulVec x = blockVec A x := fun x => by
    ext k; simp [P, blockVec, Matrix.mulVec_diagonal]
  have hquad_eq : ∀ x : Vec d, dot x ((P * H * P).mulVec x) = dot (blockVec A x) (H.mulVec (blockVec A x)) := fun x => by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_eq_dot_transpose_mulVec, hP_sym, hP_mul x, ← Matrix.mulVec_mulVec, hP_mul x]
  have htr_eq : (P * H * P).trace = blockTrace A H := by
    unfold Matrix.trace Matrix.diag blockTrace
    have hdiag : ∀ k : Fin d, (P * H * P) k k = if k ∈ A then H k k else 0 := fun k => by
      by_cases hk : k ∈ A <;> simp [P, Matrix.mul_apply, Matrix.diagonal_apply, hk]
    simp_rw [hdiag, Finset.sum_ite_mem, Finset.univ_inter]
  have hle := stdGaussian_sqrt_quadForm_le hPHP
  rw [htr_eq] at hle
  simpa only [hquad_eq] using hle

private lemma integral_prod_of_measurePreserving_split {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {μ1 : Measure β} {μ2 : Measure γ}
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
    {e : α ≃ᵐ β × γ} (hmp : MeasurePreserving e μ (μ1.prod μ2))
    (fA : β → ℝ) (fB : γ → ℝ) :
    (∫ x, fA (e x).1 * fB (e x).2 ∂μ) = (∫ x, fA (e x).1 ∂μ) * (∫ x, fB (e x).2 ∂μ) := by
  have h1 : (∫ x, fA (e x).1 * fB (e x).2 ∂μ) = ∫ q, fA q.1 * fB q.2 ∂(μ1.prod μ2) :=
    hmp.integral_comp' (g := fun q : β × γ => fA q.1 * fB q.2)
  have h2 : (∫ x, fA (e x).1 ∂μ) = ∫ q, fA q.1 ∂(μ1.prod μ2) :=
    hmp.integral_comp' (g := fun q : β × γ => fA q.1)
  have h3 : (∫ x, fB (e x).2 ∂μ) = ∫ q, fB q.2 ∂(μ1.prod μ2) :=
    hmp.integral_comp' (g := fun q : β × γ => fB q.2)
  have h2' : (∫ q, fA q.1 ∂(μ1.prod μ2)) = ∫ a, fA a ∂μ1 := by
    have hpr := MeasureTheory.integral_prod_mul (μ := μ1) (ν := μ2) fA (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul] at hpr
    exact hpr
  have h3' : (∫ q, fB q.2 ∂(μ1.prod μ2)) = ∫ b, fB b ∂μ2 := by
    have hpr := MeasureTheory.integral_prod_mul (μ := μ1) (ν := μ2) (fun _ => (1 : ℝ)) fB
    simp only [one_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul] at hpr
    exact hpr
  rw [h1, h2, h3, h2', h3', integral_prod_mul]

/-- For PSD `H` and disjoint blocks `A, B`, `E_{x ~ N(0, I_d)}[√((x_Bᵀ H x_B)(x_Aᵀ H x_A))] ≤ √((tr H_{BB})(tr H_{AA}))`. -/
lemma stdGaussian_sqrt_disjoint_blockQuadForm_le {d : ℕ} {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    {H : Mat d} (hH : H.PosSemidef) :
    (∫ x : Vec d, Real.sqrt (dot (blockVec B x) (H.mulVec (blockVec B x)) *
        dot (blockVec A x) (H.mulVec (blockVec A x))) ∂(stdGaussian d)) ≤
      Real.sqrt (blockTrace B H * blockTrace A H) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun k : Fin d => k ∈ A)
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) (fun k : Fin d => k ∈ A)
  let extA : ({k : Fin d // k ∈ A} → ℝ) → Vec d := fun xA k => if hk : k ∈ A then xA ⟨k, hk⟩ else 0
  let extB : ({k : Fin d // ¬ k ∈ A} → ℝ) → Vec d := fun xAc k => if hk : k ∈ B then xAc ⟨k, Finset.disjoint_right.mp hdisj hk⟩ else 0
  have hextA_eq : ∀ x : Vec d, extA (e x).1 = blockVec A x := fun x => by
    ext k; dsimp only [extA, blockVec, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_apply]
    split_ifs <;> rfl
  have hextB_eq : ∀ x : Vec d, extB (e x).2 = blockVec B x := fun x => by
    ext k; dsimp only [extB, blockVec, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_apply]
    split_ifs <;> rfl
  let fA : ({k : Fin d // k ∈ A} → ℝ) → ℝ := fun xA => Real.sqrt (dot (extA xA) (H.mulVec (extA xA)))
  let fB : ({k : Fin d // ¬ k ∈ A} → ℝ) → ℝ := fun xAc => Real.sqrt (dot (extB xAc) (H.mulVec (extB xAc)))
  have hsplit : ∀ x : Vec d, Real.sqrt (dot (blockVec B x) (H.mulVec (blockVec B x)) *
      dot (blockVec A x) (H.mulVec (blockVec A x))) = fA (e x).1 * fB (e x).2 := fun x => by
    have hnnB : 0 ≤ dot (blockVec B x) (H.mulVec (blockVec B x)) := by
      simpa [dot, dotProduct, star_trivial] using hH.dotProduct_mulVec_nonneg (blockVec B x)
    rw [Real.sqrt_mul hnnB, mul_comm]
    dsimp only [fA, fB]; rw [hextA_eq x, hextB_eq x]
  have hprod_eq : (∫ x : Vec d, Real.sqrt (dot (blockVec B x) (H.mulVec (blockVec B x)) *
      dot (blockVec A x) (H.mulVec (blockVec A x))) ∂(stdGaussian d)) =
      (∫ x : Vec d, Real.sqrt (dot (blockVec A x) (H.mulVec (blockVec A x))) ∂(stdGaussian d)) *
      (∫ x : Vec d, Real.sqrt (dot (blockVec B x) (H.mulVec (blockVec B x))) ∂(stdGaussian d)) := by
    simp_rw [hsplit]
    have h1 := integral_prod_of_measurePreserving_split hmp fA fB
    have hA_eq : (fun x : Vec d => fA (e x).1) = fun x => Real.sqrt (dot (blockVec A x) (H.mulVec (blockVec A x))) :=
      funext fun x => by dsimp only [fA]; rw [hextA_eq x]
    have hB_eq : (fun x : Vec d => fB (e x).2) = fun x => Real.sqrt (dot (blockVec B x) (H.mulVec (blockVec B x))) :=
      funext fun x => by dsimp only [fB]; rw [hextB_eq x]
    rw [hA_eq, hB_eq] at h1
    exact h1
  rw [hprod_eq, Real.sqrt_mul (blockTrace_nonneg B hH), mul_comm (Real.sqrt (blockTrace B H))]
  exact mul_le_mul (stdGaussian_sqrt_blockQuadForm_le A hH) (stdGaussian_sqrt_blockQuadForm_le B hH)
    (integral_nonneg fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Integral Cauchy–Schwarz for nonnegative integrable functions on a probability measure (via AM-GM):
`∫ √(f * g) ≤ √((∫ f) * (∫ g))` when `0 < ∫ f` and `0 < ∫ g`. -/
lemma integral_sqrt_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ g a)
    (hfg_meas : AEStronglyMeasurable (fun a => Real.sqrt (f a * g a)) ν)
    (hIf : 0 < ∫ a, f a ∂ν) (hIg : 0 < ∫ a, g a ∂ν) :
    (∫ a, Real.sqrt (f a * g a) ∂ν) ≤ Real.sqrt ((∫ a, f a ∂ν) * (∫ a, g a ∂ν)) := by
  let t : ℝ := Real.sqrt ((∫ a, g a ∂ν) / (∫ a, f a ∂ν))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hIg hIf)
  have hpt : ∀ a, Real.sqrt (f a * g a) ≤ (t * f a + t⁻¹ * g a) / 2 := fun a => by
    have h1 : 0 ≤ (Real.sqrt (t * f a) - Real.sqrt (t⁻¹ * g a)) ^ 2 := sq_nonneg _
    have h2 : Real.sqrt (t * f a) * Real.sqrt (t⁻¹ * g a) = Real.sqrt (f a * g a) := by
      rw [← Real.sqrt_mul (mul_nonneg ht_pos.le (hf_nn a))]
      congr 1; field_simp [ht_pos.ne']
    have h3 : (Real.sqrt (t * f a)) ^ 2 = t * f a := Real.sq_sqrt (mul_nonneg ht_pos.le (hf_nn a))
    have h4 : (Real.sqrt (t⁻¹ * g a)) ^ 2 = t⁻¹ * g a := Real.sq_sqrt (mul_nonneg (inv_pos.mpr ht_pos).le (hg_nn a))
    nlinarith
  have hdom_int : Integrable (fun a => (t * f a + t⁻¹ * g a) / 2) ν :=
    ((hf_int.const_mul t).add (hg_int.const_mul t⁻¹)).div_const 2
  have hfg_int : Integrable (fun a => Real.sqrt (f a * g a)) ν :=
    hdom_int.mono' hfg_meas (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt a)
  calc ∫ a, Real.sqrt (f a * g a) ∂ν
      ≤ ∫ a, (t * f a + t⁻¹ * g a) / 2 ∂ν := integral_mono hfg_int hdom_int hpt
    _ = (t * (∫ a, f a ∂ν) + t⁻¹ * (∫ a, g a ∂ν)) / 2 := by
        rw [integral_div, integral_add (hf_int.const_mul t) (hg_int.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
    _ = Real.sqrt ((∫ a, f a ∂ν) * (∫ a, g a ∂ν)) := by
        dsimp only [t]
        rw [Real.sqrt_div hIg.le, inv_div, Real.sqrt_mul hIf.le]
        have hsf : Real.sqrt (∫ a, f a ∂ν) ≠ 0 := (Real.sqrt_pos.mpr hIf).ne'
        have hsg : Real.sqrt (∫ a, g a ∂ν) ≠ 0 := (Real.sqrt_pos.mpr hIg).ne'
        have hsf2 : Real.sqrt (∫ a, f a ∂ν) ^ 2 = ∫ a, f a ∂ν := Real.sq_sqrt hIf.le
        have hsg2 : Real.sqrt (∫ a, g a ∂ν) ^ 2 = ∫ a, g a ∂ν := Real.sq_sqrt hIg.le
        field_simp [hsf, hsg]
        nlinarith [hsf2, hsg2]

/-- Integral Jensen for `√` on a probability measure: `∫ √f ≤ √(∫ f)` when `0 < ∫ f`. -/
lemma integral_sqrt_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_int : Integrable f ν) (hf_nn : ∀ a, 0 ≤ f a)
    (hf_meas : AEStronglyMeasurable (fun a => Real.sqrt (f a)) ν)
    (hIf : 0 < ∫ a, f a ∂ν) :
    (∫ a, Real.sqrt (f a) ∂ν) ≤ Real.sqrt (∫ a, f a ∂ν) := by
  have h1 := integral_sqrt_mul_le hf_int (integrable_const (1 : ℝ)) hf_nn (fun _ => zero_le_one)
    (by simpa only [mul_one] using hf_meas) hIf
    (by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; exact one_pos)
  simpa only [mul_one, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] using h1

/-! ### 2. Fixed-`(μ, T)` Block Translation Score RHS Bound -/

set_option maxHeartbeats 1200000 in
/-- **Fixed-`(μ, T)` block translation score RHS bound (Appendix C, eq. 14):**
Given `L ≥ 640`, `0 < α ≤ 1`, `0 < ε ≤ 1`, `tL > 0` with `64 ε tL / (500 L) ≤ 1/4`,
`η_V = 160 ε / L ≤ 1/4`, `r_exp = 32 log L / L`, `τ = L⁻⁴`, and good-seed family `G`,
for fixed `(μ, T)` and block `A` of size `m`:
`∑ a ∈ A, ∫ Z, (∫ r, F_a(Z, r) ∂ρ_R) * (∑ i, Z i a) ∂μ0 ≤
  n * (778 * α * ε * (r_exp + (tL / L) * √(q_A + τ)) + 4 * α * √m * bad_prob)`. -/
lemma fixed_p_block_trans_rhs_le {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {L α ε tL bad_prob : ℝ}
    (hL : 640 ≤ L) (hα_pos : 0 < α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (htL_pos : 0 < tL) (hη_K : 64 * ε * tL / (500 * L) ≤ 1 / 4) (hbad_nn : 0 ≤ bad_prob)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ k : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 k))
    (hV_meas : ∀ j k : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j k))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, IsPSD (V_fn D r))
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_sens : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (powWeight L (p_fn D r)) (powWeight L (p_fn D' r)) →
      0 < p_fn D r ∧ 0 < p_fn D' r ∧ |Real.log (p_fn D r / p_fn D' r)| ≤ 2 * ε ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ (160 * ε / L) * dot v ((V_fn D' r).mulVec v)) ∧
      (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ (64 * ε * tL / L) * Real.sqrt (dot v ((V_fn D' r).mulVec v))))
    (μ : Vec d) (T : LTIdx d → ℝ) (A : Finset (Fin d)) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let Tmat := unitLTMat T
    let Tinv := Tmat⁻¹
    let uS : (Fin n → Vec d) → R → Vec d := fun Z r => Tinv.mulVec (b_fn (affineDataset Tmat μ Z) r - μ)
    let CS : (Fin n → Vec d) → R → Mat d := fun Z r => Tinv * V_fn (affineDataset Tmat μ Z) r * Matrix.transpose Tinv
    let HS : (Fin n → Vec d) → R → Mat d := fun Z r => (α ^ 2 + (CS Z r).trace)⁻¹ • CS Z r
    let BA : (Fin n → Vec d) → R → ℝ := fun Z r => Real.sqrt (α ^ 2 + (500 : ℝ) ^ 2 * (CS Z r).trace + blockNormSq A (uS Z r))
    let wS : (Fin n → Vec d) → R → ℝ := fun Z r => powWeight L (p_fn (affineDataset Tmat μ Z) r)
    let qA : ℝ := ∫ Z, ∫ r, wS Z r * blockTrace A (HS Z r) ∂ρ_R ∂μ0
    (∑ a ∈ A, ∫ Z, (∫ r, wS Z r * α * uS Z r a / BA Z r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) ≤
      (n : ℝ) * (778 * α * ε * (32 * Real.log L / L + (tL / L) * Real.sqrt (qA + L ^ (-4 : ℝ))) +
        4 * α * Real.sqrt (A.card : ℝ) * bad_prob) := by
  intro μ0 Tmat Tinv uS CS HS BA wS qA
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  let r_exp : ℝ := 32 * Real.log L / L
  let τ : ℝ := L ^ (-4 : ℝ)
  let η_V : ℝ := 160 * ε / L
  let η_b : ℝ := 64 * ε * tL / L
  have hr_pos : 0 < r_exp := (powWeight_exp_bounds hL).1
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos _
  have hηV_pos : 0 < η_V := by positivity
  have hηV_le : η_V ≤ 1 / 4 := by dsimp only [η_V]; rw [div_le_iff₀ hL_pos]; linarith
  have hηb_pos : 0 < η_b := by positivity
  have hηV_le_rε : η_V ≤ r_exp * ε := by
    -- 160 ε / L ≤ (32 log L / L) ε ↔ 5 ≤ log L; e^5 < 149 < 640 ≤ L!
    have hlog5 : 5 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hL_pos]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he3.le 5
        _ ≤ L := by linarith
    dsimp only [η_V, r_exp]
    have h1 : 160 * ε ≤ 32 * Real.log L * ε := by nlinarith
    calc 160 * ε / L ≤ 32 * Real.log L * ε / L := div_le_div_of_nonneg_right h1 hL_pos.le
      _ = 32 * Real.log L / L * ε := by ring
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hCS_psd : ∀ Z r, (CS Z r).PosSemidef := fun Z r => by
    have h1 := (hV_psd (affineDataset Tmat μ Z) r).mul_mul_conjTranspose_same Tinv
    simpa only [CS, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hHS_psd : ∀ Z r, (HS Z r).PosSemidef := fun Z r =>
    (hCS_psd Z r).smul (inv_nonneg.mpr (by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)]))
  have hBA_pos : ∀ Z r, 0 < BA Z r := fun Z r =>
    Real.sqrt_pos.mpr (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hCS_psd Z r)), blockNormSq_nonneg A (uS Z r)])
  have hBA_sq : ∀ Z r, (BA Z r) ^ 2 = α ^ 2 + (500 : ℝ) ^ 2 * (CS Z r).trace + blockNormSq A (uS Z r) := fun Z r =>
    Real.sq_sqrt (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hCS_psd Z r)), blockNormSq_nonneg A (uS Z r)])
  have hBA_ge_den : ∀ Z r, Real.sqrt (α ^ 2 + (CS Z r).trace) ≤ BA Z r := fun Z r =>
    Real.sqrt_le_sqrt (by nlinarith [psd_trace_nonneg (hCS_psd Z r), blockNormSq_nonneg A (uS Z r)])
  have hm_aff : Measurable (affineDataset (n := n) Tmat μ) :=
    measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
  have hwS_meas : Measurable (fun q : (Fin n → Vec d) × R => wS q.1 q.2) :=
    (measurable_powWeight L).comp (hp_meas.comp ((hm_aff.comp measurable_fst).prodMk measurable_snd))
  have huS_meas : ∀ k : Fin d, Measurable (fun q : (Fin n → Vec d) × R => uS q.1 q.2 k) := fun k => by
    dsimp only [uS]; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (((hb_meas j).comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).sub measurable_const)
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
  have hBA_meas : Measurable (fun q : (Fin n → Vec d) × R => BA q.1 q.2) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.add (measurable_const.mul htrCS_meas)).add
        (Finset.measurable_sum A fun a _ => (huS_meas a).pow_const 2))
  let F : (Fin n → Vec d) → R → Vec d := fun Z r k => if k ∈ A then wS Z r * α * uS Z r k / BA Z r else 0
  have hF_meas : ∀ k : Fin d, Measurable (fun q : (Fin n → Vec d) × R => F q.1 q.2 k) := fun k => by
    dsimp only [F]; split_ifs
    · exact ((hwS_meas.mul measurable_const).mul (huS_meas k)).div hBA_meas
    · exact measurable_const
  have hF_norm_le : ∀ Z r, euclidNorm (F Z r) ≤ α := fun Z r => by
    have hsq : euclidNormSq (F Z r) ≤ α ^ 2 := by
      unfold euclidNormSq F
      have h1 : ∀ k : Fin d, (if k ∈ A then wS Z r * α * uS Z r k / BA Z r else 0) ^ 2 =
          if k ∈ A then (wS Z r) ^ 2 * α ^ 2 * ((uS Z r k) ^ 2 / (BA Z r) ^ 2) else 0 := fun k => by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← Finset.sum_div]
      have hw1 : wS Z r ≤ 1 := by linarith [powWeight_add_tau_le_one hL (hp_range (affineDataset Tmat μ Z) r).2]
      have hw2 : (wS Z r) ^ 2 ≤ 1 := by nlinarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)]
      have hfrac : blockNormSq A (uS Z r) / (BA Z r) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (hBA_pos Z r)), hBA_sq]
        linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hCS_psd Z r))]
      have hbn : (∑ a ∈ A, (uS Z r a) ^ 2) / (BA Z r) ^ 2 ≤ 1 := hfrac
      have hnn : 0 ≤ (∑ a ∈ A, (uS Z r a) ^ 2) / (BA Z r) ^ 2 := div_nonneg (blockNormSq_nonneg A _) (sq_nonneg _)
      calc (wS Z r) ^ 2 * α ^ 2 * ((∑ a ∈ A, (uS Z r a) ^ 2) / (BA Z r) ^ 2)
          ≤ 1 * α ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hw2 hα2.le) hbn hnn (by positivity)
        _ = α ^ 2 := by ring
    calc euclidNorm (F Z r) = Real.sqrt (euclidNormSq (F Z r)) := rfl
      _ ≤ Real.sqrt (α ^ 2) := Real.sqrt_le_sqrt hsq
      _ = α := Real.sqrt_sq hα_pos.le
  have hF_coord_le : ∀ Z r k, |F Z r k| ≤ α := fun Z r k => by
    have h1 : |F Z r k| ≤ euclidNorm (F Z r) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    exact le_trans h1 (hF_norm_le Z r)
  -- Define Fbar Z k := ∫ r, F Z r k ∂ρ_R
  let Fbar : (Fin n → Vec d) → Vec d := fun Z k => ∫ r, F Z r k ∂ρ_R
  have hFbar_meas : ∀ k : Fin d, Measurable (fun Z => Fbar Z k) := fun k =>
    measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R => F q.1 q.2 k) (ν := ρ_R) (hF_meas k)
  have hFbar_bdd : ∀ Z k, |Fbar Z k| ≤ α := fun Z k => by
    calc |∫ r, F Z r k ∂ρ_R| ≤ ∫ r, |F Z r k| ∂ρ_R := abs_integral_le_integral_abs
      _ ≤ ∫ _r, α ∂ρ_R := integral_mono (Integrable.of_bound
          (measurable_snd_fix (hF_meas k) Z).aestronglyMeasurable α (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hF_coord_le Z r k)).abs
          (integrable_const α) (fun r => hF_coord_le Z r k)
      _ = α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  -- Swap sum over A and sum over i : Fin n
  have hlhs_eq : (∑ a ∈ A, ∫ Z, (∫ r, wS Z r * α * uS Z r a / BA Z r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) =
      ∑ i : Fin n, ∫ Z, dot (Z i) (Fbar Z) ∂μ0 := by
    have h1 : ∀ a ∈ A, (∫ Z, (∫ r, wS Z r * α * uS Z r a / BA Z r ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) =
        ∑ i : Fin n, ∫ Z, Fbar Z a * Z i a ∂μ0 := fun a ha => by
      have heq_f : ∀ Z, (∫ r, wS Z r * α * uS Z r a / BA Z r ∂ρ_R) = Fbar Z a := fun Z => by
        dsimp only [Fbar, F]; simp [ha]
      simp_rw [heq_f, Finset.mul_sum]
      refine integral_finset_sum' Finset.univ fun i _ => ?_
      have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      refine ((hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)).abs.const_mul α).mono'
        ((hFbar_meas a).mul ((measurable_pi_apply a).comp (measurable_pi_apply i))).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hFbar_bdd Z a) (abs_nonneg _)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hint_a : ∀ a ∈ A, Integrable (fun Z => Fbar Z a * Z i a) μ0 := fun a _ => by
      have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      refine ((hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)).abs.const_mul α).mono'
        ((hFbar_meas a).mul ((measurable_pi_apply a).comp (measurable_pi_apply i))).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hFbar_bdd Z a) (abs_nonneg _)
    rw [← integral_finset_sum' A hint_a]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    unfold dot
    have hFbar0 : ∀ k ∉ A, Fbar Z k = 0 := fun k hk => by dsimp only [Fbar, F]; simp [hk]
    have h2 : ∀ k : Fin d, Z i k * Fbar Z k = if k ∈ A then Fbar Z k * Z i k else 0 := fun k => by
      by_cases hk : k ∈ A
      · rw [if_pos hk, mul_comm]
      · rw [if_neg hk, hFbar0 k hk, mul_zero]
    simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hlhs_eq]
  -- Bound each coordinate i : Fin n by replacement Z' := Function.update Z i x!
  have hper_i : ∀ i : Fin n, (∫ Z, dot (Z i) (Fbar Z) ∂μ0) ≤
      778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA + τ)) + 4 * α * Real.sqrt (A.card : ℝ) * bad_prob := by
    intro i
    have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) := by
      refine measurable_pi_iff.mpr fun j => ?_
      by_cases hji : j = i
      · subst hji; simp [Function.update_self]; exact measurable_snd
      · simp [Function.update_of_ne hji]; exact (measurable_pi_apply j).comp measurable_fst
    have hrep : (∫ Z, dot (Z i) (Fbar Z) ∂μ0) =
        ∫ p : (Fin n → Vec d) × Vec d, dot (p.1 i) (Fbar p.1 - Fbar (Function.update p.1 i p.2)) ∂(μ0.prod (stdGaussian d)) := by
      have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      have hmp_p : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i) (μ0.prod (stdGaussian d)) (stdGaussian d) :=
        hmp_i.comp MeasureTheory.measurePreserving_fst
      have hint_l : ∀ k : Fin d, Integrable (fun Z : Fin n → Vec d => Z i k * Fbar Z k) μ0 := fun k => by
        refine ((hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord k)).abs.const_mul α).mono'
          (Measurable.mul (f := fun Z : Fin n → Vec d => Z i k) (g := fun Z => Fbar Z k)
            ((measurable_pi_apply k).comp (measurable_pi_apply i)) (hFbar_meas k)).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm α]; exact mul_le_mul_of_nonneg_left (hFbar_bdd Z k) (abs_nonneg _)
      have hint_r : ∀ k : Fin d, Integrable (fun p : (Fin n → Vec d) × Vec d =>
          p.1 i k * (Fbar p.1 k - Fbar (Function.update p.1 i p.2) k)) (μ0.prod (stdGaussian d)) := fun k => by
        refine ((hmp_p.integrable_comp_of_integrable (stdGaussian_integrable_coord k)).abs.const_mul (2 * α)).mono'
          (Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => p.1 i k)
            (g := fun p => Fbar p.1 k - Fbar (Function.update p.1 i p.2) k)
            ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst))
            (((hFbar_meas k).comp measurable_fst).sub ((hFbar_meas k).comp hm_upd))).aestronglyMeasurable
          (ae_of_all _ fun ⟨Z, x⟩ => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * α)]
        exact mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (by linarith [hFbar_bdd Z k, hFbar_bdd (Function.update Z i x) k])) (abs_nonneg _)
      have h1 : (∫ Z, dot (Z i) (Fbar Z) ∂μ0) = ∑ k : Fin d, ∫ Z, Z i k * Fbar Z k ∂μ0 := by
        unfold dot; exact integral_finset_sum' Finset.univ fun k _ => hint_l k
      have h2 : (∫ p : (Fin n → Vec d) × Vec d, dot (p.1 i) (Fbar p.1 - Fbar (Function.update p.1 i p.2)) ∂(μ0.prod (stdGaussian d))) =
          ∑ k : Fin d, ∫ p : (Fin n → Vec d) × Vec d, p.1 i k * (Fbar p.1 k - Fbar (Function.update p.1 i p.2) k) ∂(μ0.prod (stdGaussian d)) := by
        unfold dot; exact integral_finset_sum' Finset.univ fun k _ => hint_r k
      rw [h1, h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact integral_mul_eq_integral_replace_sub i (stdGaussian_integrable_coord k) (stdGaussian_mean_zero k)
        (hFbar_meas k) (fun Z => hFbar_bdd Z k)
    rw [hrep]
    -- Pointwise good-seed sensitivity bound on |dot z (F Z r - F Z' r)|!
    have hgood_pt : ∀ (Z Z' : Fin n → Vec d) (r : R) (z : Vec d),
        Neighboring (affineDataset Tmat μ Z) (affineDataset Tmat μ Z') →
        r ∈ G (affineDataset Tmat μ Z) (affineDataset Tmat μ Z') →
        |dot z (F Z r - F Z' r)| ≤
          α * ε * (wS Z' r + τ) *
            (384 * (tL / L) * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z))) +
              (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r))) *
                (|dot (blockVec A z) (uS Z' r)| / BA Z' r)) := by
      intro Z Z' r z hnb hrg
      by_cases hmax : 0 < max (wS Z r) (wS Z' r)
      · obtain ⟨hpD, hpD', hlog, hV_s, hb_s⟩ := hG_sens _ _ r hnb hrg hmax
        have hw_s := powWeight_sens hL hε_pos hε_le hpD hpD' hlog
        have hw_diff : |wS Z r - wS Z' r| ≤ 4 * r_exp * ε * (wS Z' r + τ) := hw_s.1
        have hw_le3 : wS Z r ≤ 3 * (wS Z' r + τ) := hw_s.2
        -- Transfer V_fn and b_fn sensitivity to CS and uS!
        have hCS_s : ∀ v : Vec d, |dot v ((CS Z r - CS Z' r).mulVec v)| ≤ η_V * dot v ((CS Z' r).mulVec v) := fun v => by
          let v' : Vec d := (Matrix.transpose Tinv).mulVec v
          have h1 : dot v ((CS Z r - CS Z' r).mulVec v) = dot v' ((V_fn (affineDataset Tmat μ Z) r - V_fn (affineDataset Tmat μ Z') r).mulVec v') := by
            dsimp only [CS, v']
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_eq_dot_transpose_mulVec, ← Matrix.mulVec_mulVec]
          have h2 : dot v ((CS Z' r).mulVec v) = dot v' ((V_fn (affineDataset Tmat μ Z') r).mulVec v') := by
            dsimp only [CS, v']
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_eq_dot_transpose_mulVec, ← Matrix.mulVec_mulVec]
          rw [h1, h2]; exact hV_s v'
        have huS_s : ∀ v : Vec d, |dot v (uS Z r - uS Z' r)| ≤ η_b * Real.sqrt (dot v ((CS Z' r).mulVec v)) := fun v => by
          let v' : Vec d := (Matrix.transpose Tinv).mulVec v
          have h1 : dot v (uS Z r - uS Z' r) = dot v' (b_fn (affineDataset Tmat μ Z) r - b_fn (affineDataset Tmat μ Z') r) := by
            dsimp only [uS, v']
            rw [← Matrix.mulVec_sub]
            have hsub : (b_fn (affineDataset Tmat μ Z) r - μ) - (b_fn (affineDataset Tmat μ Z') r - μ) =
                b_fn (affineDataset Tmat μ Z) r - b_fn (affineDataset Tmat μ Z') r := by abel
            rw [hsub, dot_mulVec_eq_dot_transpose_mulVec]
          have h2 : dot v ((CS Z' r).mulVec v) = dot v' ((V_fn (affineDataset Tmat μ Z') r).mulVec v') := by
            dsimp only [CS, v']
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_eq_dot_transpose_mulVec, ← Matrix.mulVec_mulVec]
          rw [h1, h2]; exact hb_s v'
        -- Trace sensitivity: |tr CS - tr CS'| ≤ η_V * tr CS'
        have htr_s : |(CS Z r).trace - (CS Z' r).trace| ≤ η_V * (CS Z' r).trace := by
          have heq : (CS Z r).trace - (CS Z' r).trace = ∑ k : Fin d, dot (stdBasis k) ((CS Z r - CS Z' r).mulVec (stdBasis k)) := by
            unfold Matrix.trace Matrix.diag; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by simp [dot, stdBasis, Matrix.mulVec, dotProduct]
          rw [heq]
          calc |∑ k : Fin d, dot (stdBasis k) ((CS Z r - CS Z' r).mulVec (stdBasis k))|
              ≤ ∑ k : Fin d, |dot (stdBasis k) ((CS Z r - CS Z' r).mulVec (stdBasis k))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin d, η_V * dot (stdBasis k) ((CS Z' r).mulVec (stdBasis k)) := Finset.sum_le_sum fun k _ => hCS_s (stdBasis k)
            _ = η_V * (CS Z' r).trace := by
                rw [← Finset.mul_sum]; congr 1; unfold Matrix.trace Matrix.diag
                refine Finset.sum_congr rfl fun k _ => by simp [dot, stdBasis, Matrix.mulVec, dotProduct]
        -- Block norm of Δu_A: √(blockNormSq A (uS Z r - uS Z' r)) ≤ η_b * √(blockTrace A (CS Z' r))
        have hduA_le : Real.sqrt (blockNormSq A (uS Z r - uS Z' r)) ≤ η_b * Real.sqrt (blockTrace A (CS Z' r)) := by
          have hsq : blockNormSq A (uS Z r - uS Z' r) ≤ η_b ^ 2 * blockTrace A (CS Z' r) := by
            unfold blockNormSq blockTrace; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            have ha := huS_s (stdBasis a)
            have h1 : dot (stdBasis a) (uS Z r - uS Z' r) = (uS Z r - uS Z' r) a := by simp [dot, stdBasis]
            have h2 : dot (stdBasis a) ((CS Z' r).mulVec (stdBasis a)) = CS Z' r a a := by simp [dot, stdBasis, Matrix.mulVec, dotProduct]
            rw [h1, h2] at ha
            have hsq' : ((uS Z r - uS Z' r) a) ^ 2 ≤ (η_b * Real.sqrt (CS Z' r a a)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
            rw [mul_pow, Real.sq_sqrt (psd_diag_nonneg (hCS_psd Z' r) a)] at hsq'; exact hsq'
          calc Real.sqrt (blockNormSq A (uS Z r - uS Z' r))
              ≤ Real.sqrt (η_b ^ 2 * blockTrace A (CS Z' r)) := Real.sqrt_le_sqrt hsq
            _ = η_b * Real.sqrt (blockTrace A (CS Z' r)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hηb_pos.le]
        -- |BA - BA'| ≤ η_V * BA' + η_b * √(blockTrace A (CS Z' r)) ≤ (1/2) * BA'
        have hBA_diff : |BA Z r - BA Z' r| ≤ η_V * BA Z' r + η_b * Real.sqrt (blockTrace A (CS Z' r)) := by
          have h1 : |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| ≤ η_V * Real.sqrt ((CS Z' r).trace) := by
            by_cases ht0 : (CS Z' r).trace = 0
            · have ht1 : (CS Z r).trace = 0 := by
                have := htr_s; rw [ht0, sub_zero, mul_zero] at this
                exact le_antisymm (le_trans (le_abs_self _) this) (psd_trace_nonneg (hCS_psd Z r))
              rw [ht0, ht1, sub_self, abs_zero, Real.sqrt_zero, mul_zero]
            · have htp : 0 < (CS Z' r).trace := lt_of_le_of_ne (psd_trace_nonneg (hCS_psd Z' r)) (Ne.symm ht0)
              have hden : Real.sqrt ((CS Z' r).trace) ≤ Real.sqrt ((CS Z r).trace) + Real.sqrt ((CS Z' r).trace) :=
                le_add_of_nonneg_left (Real.sqrt_nonneg _)
              have hmul : |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| *
                  (Real.sqrt ((CS Z r).trace) + Real.sqrt ((CS Z' r).trace)) = |(CS Z r).trace - (CS Z' r).trace| := by
                rw [← abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr htp) hden), ← abs_mul]
                congr 1; nlinarith [Real.sq_sqrt (psd_trace_nonneg (hCS_psd Z r)), Real.sq_sqrt htp.le]
              have hle2 : |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| * Real.sqrt ((CS Z' r).trace) ≤
                  η_V * (CS Z' r).trace := by
                calc _ ≤ |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| *
                      (Real.sqrt ((CS Z r).trace) + Real.sqrt ((CS Z' r).trace)) :=
                      mul_le_mul_of_nonneg_left hden (abs_nonneg _)
                  _ = |(CS Z r).trace - (CS Z' r).trace| := hmul
                  _ ≤ η_V * (CS Z' r).trace := htr_s
              have hsq_t : (CS Z' r).trace = Real.sqrt ((CS Z' r).trace) * Real.sqrt ((CS Z' r).trace) :=
                (Real.mul_self_sqrt htp.le).symm
              have hmul_le : |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| * Real.sqrt ((CS Z' r).trace) ≤
                  (η_V * Real.sqrt ((CS Z' r).trace)) * Real.sqrt ((CS Z' r).trace) := by
                nlinarith [hle2, hsq_t]
              exact le_of_mul_le_mul_right hmul_le (Real.sqrt_pos.mpr htp)
          have htri_BA : |BA Z r - BA Z' r| ≤ 500 * |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| +
              Real.sqrt (blockNormSq A (uS Z r - uS Z' r)) := by
            -- By Euclidean triangle inequality in ℝ^{d+2}: (α, 500 √tr C, blockVec A u)
            have hsq_diff : (BA Z r - BA Z' r) ^ 2 ≤
                (500 * |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| + Real.sqrt (blockNormSq A (uS Z r - uS Z' r))) ^ 2 := by
              have hcs_u : |∑ a ∈ A, uS Z r a * uS Z' r a| ≤ Real.sqrt (blockNormSq A (uS Z r)) * Real.sqrt (blockNormSq A (uS Z' r)) := by
                have h2 := Finset.sum_mul_sq_le_sq_mul_sq A (fun a => |uS Z r a|) (fun a => |uS Z' r a|)
                have h3 : (|∑ a ∈ A, uS Z r a * uS Z' r a|) ^ 2 ≤ blockNormSq A (uS Z r) * blockNormSq A (uS Z' r) := by
                  calc (|∑ a ∈ A, uS Z r a * uS Z' r a|) ^ 2
                      ≤ (∑ a ∈ A, |uS Z r a * uS Z' r a|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
                    _ = (∑ a ∈ A, |uS Z r a| * |uS Z' r a|) ^ 2 := by simp_rw [abs_mul]
                    _ ≤ (∑ a ∈ A, |uS Z r a| ^ 2) * (∑ a ∈ A, |uS Z' r a| ^ 2) := h2
                    _ = blockNormSq A (uS Z r) * blockNormSq A (uS Z' r) := by simp only [blockNormSq, sq_abs]
                rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_mul (blockNormSq_nonneg A _)]
                exact Real.sqrt_le_sqrt h3
              have hexp_u : blockNormSq A (uS Z r - uS Z' r) =
                  blockNormSq A (uS Z r) + blockNormSq A (uS Z' r) - 2 * ∑ a ∈ A, uS Z r a * uS Z' r a := by
                unfold blockNormSq
                simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                have h2 : (∑ a ∈ A, 2 * uS Z r a * uS Z' r a) = 2 * ∑ a ∈ A, uS Z r a * uS Z' r a := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
                linarith
              have hcs_3 : α ^ 2 + (500 : ℝ) ^ 2 * Real.sqrt ((CS Z r).trace) * Real.sqrt ((CS Z' r).trace) +
                  Real.sqrt (blockNormSq A (uS Z r)) * Real.sqrt (blockNormSq A (uS Z' r)) ≤ BA Z r * BA Z' r := by
                have hsq3 : (α ^ 2 + (500 : ℝ) ^ 2 * Real.sqrt ((CS Z r).trace) * Real.sqrt ((CS Z' r).trace) +
                    Real.sqrt (blockNormSq A (uS Z r)) * Real.sqrt (blockNormSq A (uS Z' r))) ^ 2 ≤ (BA Z r * BA Z' r) ^ 2 := by
                  rw [mul_pow, hBA_sq Z r, hBA_sq Z' r]
                  set s1 := Real.sqrt ((CS Z r).trace); set s2 := Real.sqrt ((CS Z' r).trace)
                  set u1 := Real.sqrt (blockNormSq A (uS Z r)); set u2 := Real.sqrt (blockNormSq A (uS Z' r))
                  have hs1 : s1 ^ 2 = (CS Z r).trace := Real.sq_sqrt (psd_trace_nonneg (hCS_psd Z r))
                  have hs2 : s2 ^ 2 = (CS Z' r).trace := Real.sq_sqrt (psd_trace_nonneg (hCS_psd Z' r))
                  have hu1 : u1 ^ 2 = blockNormSq A (uS Z r) := Real.sq_sqrt (blockNormSq_nonneg A _)
                  have hu2 : u2 ^ 2 = blockNormSq A (uS Z' r) := Real.sq_sqrt (blockNormSq_nonneg A _)
                  nlinarith [sq_nonneg (α * 500 * (s1 - s2)), sq_nonneg (α * (u1 - u2)), sq_nonneg (500 * (s1 * u2 - s2 * u1)), hs1, hs2, hu1, hu2]
                have hnn_l : 0 ≤ α ^ 2 + (500 : ℝ) ^ 2 * Real.sqrt ((CS Z r).trace) * Real.sqrt ((CS Z' r).trace) +
                    Real.sqrt (blockNormSq A (uS Z r)) * Real.sqrt (blockNormSq A (uS Z' r)) := by positivity
                nlinarith [sq_nonneg (BA Z r * BA Z' r - (α ^ 2 + (500 : ℝ) ^ 2 * Real.sqrt ((CS Z r).trace) * Real.sqrt ((CS Z' r).trace) +
                    Real.sqrt (blockNormSq A (uS Z r)) * Real.sqrt (blockNormSq A (uS Z' r)))), mul_pos (hBA_pos Z r) (hBA_pos Z' r)]
              have hBA_diff2 : (BA Z r - BA Z' r) ^ 2 ≤
                  (500 : ℝ) ^ 2 * (Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)) ^ 2 + blockNormSq A (uS Z r - uS Z' r) := by
                have h1' : (BA Z r - BA Z' r) ^ 2 = (BA Z r) ^ 2 + (BA Z' r) ^ 2 - 2 * (BA Z r * BA Z' r) := by ring
                rw [h1', hBA_sq Z r, hBA_sq Z' r, hexp_u]
                have h2' := Real.sq_sqrt (psd_trace_nonneg (hCS_psd Z r))
                have h3' := Real.sq_sqrt (psd_trace_nonneg (hCS_psd Z' r))
                have h4' := (abs_le.mp hcs_u).2
                nlinarith [hcs_3, h2', h3', h4']
              have h5' : (500 : ℝ) ^ 2 * (Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)) ^ 2 + blockNormSq A (uS Z r - uS Z' r) ≤
                  (500 * |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| + Real.sqrt (blockNormSq A (uS Z r - uS Z' r))) ^ 2 := by
                rw [add_sq, mul_pow, sq_abs, Real.sq_sqrt (blockNormSq_nonneg A _)]
                nlinarith [mul_nonneg (abs_nonneg (Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace))) (Real.sqrt_nonneg (blockNormSq A (uS Z r - uS Z' r)))]
              exact le_trans hBA_diff2 h5'
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt ((BA Z r - BA Z' r) ^ 2)
                ≤ Real.sqrt ((500 * |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| + Real.sqrt (blockNormSq A (uS Z r - uS Z' r))) ^ 2) :=
                  Real.sqrt_le_sqrt hsq_diff
              _ = 500 * |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| + Real.sqrt (blockNormSq A (uS Z r - uS Z' r)) :=
                  Real.sqrt_sq (by positivity)
          have h500_le : 500 * Real.sqrt ((CS Z' r).trace) ≤ BA Z' r := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500), ← Real.sqrt_mul (sq_nonneg _)]
            exact Real.sqrt_le_sqrt (by linarith [hα2, blockNormSq_nonneg A (uS Z' r)])
          calc |BA Z r - BA Z' r|
              ≤ 500 * |Real.sqrt ((CS Z r).trace) - Real.sqrt ((CS Z' r).trace)| + Real.sqrt (blockNormSq A (uS Z r - uS Z' r)) := htri_BA
            _ ≤ 500 * (η_V * Real.sqrt ((CS Z' r).trace)) + η_b * Real.sqrt (blockTrace A (CS Z' r)) :=
                add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) hduA_le
            _ ≤ η_V * BA Z' r + η_b * Real.sqrt (blockTrace A (CS Z' r)) := by nlinarith
        -- Hence BA Z r ≥ (1/2) * BA Z' r!
        have hBA_ge_half : (1 / 2 : ℝ) * BA Z' r ≤ BA Z r := by
          have htr_le : 500 * Real.sqrt (blockTrace A (CS Z' r)) ≤ BA Z' r := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500), ← Real.sqrt_mul (sq_nonneg _)]
            exact Real.sqrt_le_sqrt (by nlinarith [blockTrace_le_trace A (hCS_psd Z' r), hα2, blockNormSq_nonneg A (uS Z' r)])
          have hηb_le : η_b * Real.sqrt (blockTrace A (CS Z' r)) ≤ (1 / 4 : ℝ) * BA Z' r := by
            have h1 : η_b / 500 ≤ 1 / 4 := by dsimp only [η_b]; linarith [show 64 * ε * tL / L / 500 = 64 * ε * tL / (500 * L) by ring]
            calc η_b * Real.sqrt (blockTrace A (CS Z' r)) = (η_b / 500) * (500 * Real.sqrt (blockTrace A (CS Z' r))) := by ring
              _ ≤ (1 / 4 : ℝ) * BA Z' r := mul_le_mul h1 htr_le (by positivity) (by norm_num)
          have hdiff_half : |BA Z r - BA Z' r| ≤ (1 / 2 : ℝ) * BA Z' r := by nlinarith [hBA_pos Z' r]
          linarith [(abs_le.mp hdiff_half).1]
        -- Expand dot z (F Z r - F Z' r) into 3 terms!
        have hexp : dot z (F Z r - F Z' r) =
            α * (wS Z r * (dot (blockVec A z) (uS Z r - uS Z' r) / BA Z r) +
              wS Z r * (dot (blockVec A z) (uS Z' r) / BA Z' r) * ((BA Z' r - BA Z r) / BA Z r) +
              (wS Z r - wS Z' r) * (dot (blockVec A z) (uS Z' r) / BA Z' r)) := by
          have h1 : dot z (F Z r - F Z' r) = ∑ a ∈ A, z a * (wS Z r * α * uS Z r a / BA Z r - wS Z' r * α * uS Z' r a / BA Z' r) := by
            unfold dot F; simp only [Pi.sub_apply]
            have h2 : ∀ k : Fin d, z k * ((if k ∈ A then wS Z r * α * uS Z r k / BA Z r else 0) -
                (if k ∈ A then wS Z' r * α * uS Z' r k / BA Z' r else 0)) =
                if k ∈ A then z k * (wS Z r * α * uS Z r k / BA Z r - wS Z' r * α * uS Z' r k / BA Z' r) else 0 := fun k => by
              split_ifs <;> ring
            simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
          rw [h1, dot_blockVec_eq_sum, dot_blockVec_eq_sum]
          have hB1 : BA Z r ≠ 0 := (hBA_pos Z r).ne'
          have hB2 : BA Z' r ≠ 0 := (hBA_pos Z' r).ne'
          simp only [Pi.sub_apply, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          field_simp [hB1, hB2]; ring
        rw [hexp, abs_mul, abs_of_pos hα_pos]
        -- Bound the 3 terms!
        have hden_pos : 0 < α ^ 2 + (CS Z' r).trace := by linarith [hα2, psd_trace_nonneg (hCS_psd Z' r)]
        have hBA_ge_half_den : (1 / 2 : ℝ) * Real.sqrt (α ^ 2 + (CS Z' r).trace) ≤ BA Z r :=
          le_trans (mul_le_mul_of_nonneg_left (hBA_ge_den Z' r) (by norm_num)) hBA_ge_half
        have hquad_H : Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z))) / BA Z r ≤
            2 * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z))) := by
          have hq_eq : dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z)) =
              (α ^ 2 + (CS Z' r).trace)⁻¹ * dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z)) := by
            dsimp only [HS]; rw [Matrix.smul_mulVec]; unfold dot; simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
          rw [hq_eq, Real.sqrt_mul (inv_nonneg.mpr hden_pos.le), Real.sqrt_inv, div_le_iff₀ (hBA_pos Z r)]
          have h1 := mul_le_mul_of_nonneg_right hBA_ge_half_den (Real.sqrt_nonneg (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z))))
          have h2 : (Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * Real.sqrt (α ^ 2 + (CS Z' r).trace) = 1 :=
            inv_mul_cancel₀ (Real.sqrt_pos.mpr hden_pos).ne'
          have h3 : 2 * ((Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z)))) * BA Z r =
              (Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * (2 * BA Z r * Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z)))) := by ring
          rw [h3]
          calc Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z)))
              = (Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * (Real.sqrt (α ^ 2 + (CS Z' r).trace) * Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z)))) := by
                rw [← mul_assoc, h2, one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have htr_H : Real.sqrt (blockTrace A (CS Z' r)) / BA Z r ≤ 2 * Real.sqrt (blockTrace A (HS Z' r)) := by
          have htr_eq : blockTrace A (HS Z' r) = (α ^ 2 + (CS Z' r).trace)⁻¹ * blockTrace A (CS Z' r) := by
            dsimp only [blockTrace, HS]; simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [htr_eq, Real.sqrt_mul (inv_nonneg.mpr hden_pos.le), Real.sqrt_inv, div_le_iff₀ (hBA_pos Z r)]
          have h2 : (Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * Real.sqrt (α ^ 2 + (CS Z' r).trace) = 1 :=
            inv_mul_cancel₀ (Real.sqrt_pos.mpr hden_pos).ne'
          have h3 : 2 * ((Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * Real.sqrt (blockTrace A (CS Z' r))) * BA Z r =
              (Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * (2 * BA Z r * Real.sqrt (blockTrace A (CS Z' r))) := by ring
          rw [h3]
          calc Real.sqrt (blockTrace A (CS Z' r))
              = (Real.sqrt (α ^ 2 + (CS Z' r).trace))⁻¹ * (Real.sqrt (α ^ 2 + (CS Z' r).trace) * Real.sqrt (blockTrace A (CS Z' r))) := by
                rw [← mul_assoc, h2, one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hBA_ge_half_den, Real.sqrt_nonneg (blockTrace A (CS Z' r))]) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have hwt_nn : 0 ≤ wS Z' r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]
        have ht1 : |wS Z r * (dot (blockVec A z) (uS Z r - uS Z' r) / BA Z r)| ≤
            ε * (wS Z' r + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z)))) := by
          rw [abs_mul, abs_of_nonneg (powWeight_nonneg L _), abs_div, abs_of_pos (hBA_pos Z r)]
          have h1 : |dot (blockVec A z) (uS Z r - uS Z' r)| / BA Z r ≤
              η_b * (2 * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z)))) := by
            calc _ ≤ η_b * Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z))) / BA Z r :=
                  div_le_div_of_nonneg_right (huS_s (blockVec A z)) (hBA_pos Z r).le
              _ = η_b * (Real.sqrt (dot (blockVec A z) ((CS Z' r).mulVec (blockVec A z))) / BA Z r) := by ring
              _ ≤ η_b * (2 * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z)))) :=
                  mul_le_mul_of_nonneg_left hquad_H hηb_pos.le
          calc wS Z r * (|dot (blockVec A z) (uS Z r - uS Z' r)| / BA Z r)
              ≤ (3 * (wS Z' r + τ)) * (η_b * (2 * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z))))) :=
                mul_le_mul hw_le3 h1 (div_nonneg (abs_nonneg _) (hBA_pos Z r).le) (by positivity)
            _ = ε * (wS Z' r + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A z) ((HS Z' r).mulVec (blockVec A z)))) := by
                dsimp only [η_b]; ring
        have ht2 : |wS Z r * (dot (blockVec A z) (uS Z' r) / BA Z' r) * ((BA Z' r - BA Z r) / BA Z r)| ≤
            ε * (wS Z' r + τ) * ((6 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r))) * (|dot (blockVec A z) (uS Z' r)| / BA Z' r)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (powWeight_nonneg L _), abs_div, abs_of_pos (hBA_pos Z' r),
              abs_div, abs_of_pos (hBA_pos Z r), abs_sub_comm]
          have hfrac : |BA Z r - BA Z' r| / BA Z r ≤ 2 * η_V + 2 * η_b * Real.sqrt (blockTrace A (HS Z' r)) := by
            have h1 : η_V * BA Z' r / BA Z r ≤ 2 * η_V := by
              rw [div_le_iff₀ (hBA_pos Z r)]; nlinarith [hBA_ge_half]
            have h2 : η_b * Real.sqrt (blockTrace A (CS Z' r)) / BA Z r ≤ 2 * η_b * Real.sqrt (blockTrace A (HS Z' r)) := by
              calc _ = η_b * (Real.sqrt (blockTrace A (CS Z' r)) / BA Z r) := by ring
                _ ≤ η_b * (2 * Real.sqrt (blockTrace A (HS Z' r))) := mul_le_mul_of_nonneg_left htr_H hηb_pos.le
                _ = 2 * η_b * Real.sqrt (blockTrace A (HS Z' r)) := by ring
            calc |BA Z r - BA Z' r| / BA Z r
                ≤ (η_V * BA Z' r + η_b * Real.sqrt (blockTrace A (CS Z' r))) / BA Z r :=
                  div_le_div_of_nonneg_right hBA_diff (hBA_pos Z r).le
              _ = η_V * BA Z' r / BA Z r + η_b * Real.sqrt (blockTrace A (CS Z' r)) / BA Z r := add_div _ _ _
              _ ≤ 2 * η_V + 2 * η_b * Real.sqrt (blockTrace A (HS Z' r)) := add_le_add h1 h2
          have hfrac2 : 2 * η_V + 2 * η_b * Real.sqrt (blockTrace A (HS Z' r)) ≤
              ε * (2 * r_exp + 128 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r))) := by
            have h1 : 2 * η_V ≤ 2 * (r_exp * ε) := by linarith
            dsimp only [η_b]; linarith [show 2 * (64 * ε * tL / L) * Real.sqrt (blockTrace A (HS Z' r)) =
              ε * (128 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r))) by ring]
          calc wS Z r * (|dot (blockVec A z) (uS Z' r)| / BA Z' r) * (|BA Z r - BA Z' r| / BA Z r)
              ≤ (3 * (wS Z' r + τ)) * (|dot (blockVec A z) (uS Z' r)| / BA Z' r) *
                  (ε * (2 * r_exp + 128 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r)))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hw_le3 (div_nonneg (abs_nonneg _) (hBA_pos Z' r).le))
                  (le_trans hfrac hfrac2) (div_nonneg (abs_nonneg _) (hBA_pos Z r).le) (by positivity)
            _ = ε * (wS Z' r + τ) * ((6 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r))) * (|dot (blockVec A z) (uS Z' r)| / BA Z' r)) := by ring
        have ht3 : |(wS Z r - wS Z' r) * (dot (blockVec A z) (uS Z' r) / BA Z' r)| ≤
            ε * (wS Z' r + τ) * (4 * r_exp * (|dot (blockVec A z) (uS Z' r)| / BA Z' r)) := by
          rw [abs_mul, abs_div, abs_of_pos (hBA_pos Z' r)]
          calc |wS Z r - wS Z' r| * (|dot (blockVec A z) (uS Z' r)| / BA Z' r)
              ≤ (4 * r_exp * ε * (wS Z' r + τ)) * (|dot (blockVec A z) (uS Z' r)| / BA Z' r) :=
                mul_le_mul_of_nonneg_right hw_diff (div_nonneg (abs_nonneg _) (hBA_pos Z' r).le)
            _ = ε * (wS Z' r + τ) * (4 * r_exp * (|dot (blockVec A z) (uS Z' r)| / BA Z' r)) := by ring
        have hsum3 := le_trans (abs_add_le _ _)
          (add_le_add (le_trans (abs_add_le _ _) (add_le_add ht1 ht2)) ht3)
        have hmul_α := mul_le_mul_of_nonneg_left hsum3 hα_pos.le
        linarith
      · -- Both weights are 0!
        push_neg at hmax
        have hw1 : wS Z r = 0 := le_antisymm (le_trans (le_max_left _ _) hmax) (powWeight_nonneg L _)
        have hw2 : wS Z' r = 0 := le_antisymm (le_trans (le_max_right _ _) hmax) (powWeight_nonneg L _)
        have hF0 : F Z r - F Z' r = 0 := by ext k; dsimp only [F]; simp [hw1, hw2]
        rw [hF0]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
        have : 0 ≤ wS Z' r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]
        positivity
    -- Bad-seed pointwise bound: |dot z (F Z r - F Z' r)| ≤ 2 α √(blockNormSq A z)
    have hbad_pt : ∀ Z Z' r z, |dot z (F Z r - F Z' r)| ≤ 2 * α * Real.sqrt (blockNormSq A z) := fun Z Z' r z => by
      have hdot_eq : dot z (F Z r - F Z' r) = dot (blockVec A z) (F Z r - F Z' r) := by
        unfold dot blockVec F; simp only [Pi.sub_apply]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hdot_eq]
      have hcs := abs_dot_le_euclidNorm (blockVec A z) (F Z r - F Z' r)
      have hnorm_z : euclidNorm (blockVec A z) = Real.sqrt (blockNormSq A z) := by
        rw [blockNormSq_eq_euclidNormSq_blockVec]; rfl
      have hnorm_d : euclidNorm (F Z r - F Z' r) ≤ 2 * α := by
        calc euclidNorm (F Z r - F Z' r) ≤ euclidNorm (F Z r) + euclidNorm (F Z' r) := euclidNorm_sub_le' (F Z r) (F Z' r)
          _ ≤ α + α := add_le_add (hF_norm_le Z r) (hF_norm_le Z' r)
          _ = 2 * α := by ring
      rw [hnorm_z] at hcs
      calc |dot (blockVec A z) (F Z r - F Z' r)| ≤ Real.sqrt (blockNormSq A z) * euclidNorm (F Z r - F Z' r) := hcs
        _ ≤ Real.sqrt (blockNormSq A z) * (2 * α) := mul_le_mul_of_nonneg_left hnorm_d (Real.sqrt_nonneg _)
        _ = 2 * α * Real.sqrt (blockNormSq A z) := mul_comm _ _
    -- Now bound ∫ p, dot (p.1 i) (Fbar p.1 - Fbar (update p.1 i p.2)) ∂(μ0 × N(0,I))
    -- by splitting into good seeds and bad seeds, then swapping coordinate i!
    have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
    let Φ_good : (Fin n → Vec d) × Vec d → ℝ := fun p =>
      ∫ r, (wS p.1 r + τ) *
        (384 * (tL / L) * Real.sqrt (dot (blockVec A p.2) ((HS p.1 r).mulVec (blockVec A p.2))) +
          (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS p.1 r))) *
            (|dot (blockVec A p.2) (uS p.1 r)| / BA p.1 r)) ∂ρ_R
    -- Pointwise domination of Φ_good integrand by C * euclidNorm p.2 (so integrable!)
    have htrH_le1 : ∀ Z r, blockTrace A (HS Z r) ≤ 1 := fun Z r => by
      calc blockTrace A (HS Z r) ≤ (HS Z r).trace := blockTrace_le_trace A (hHS_psd Z r)
        _ = (α ^ 2 + (CS Z r).trace)⁻¹ * (CS Z r).trace := by
            dsimp only [HS, Matrix.trace, Matrix.diag]; simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        _ ≤ 1 := by
            rw [inv_mul_le_iff₀ (by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)])]
            linarith [hα2]
    have hw_tau_le1 : ∀ Z r, wS Z r + τ ≤ 1 := fun Z r => powWeight_add_tau_le_one hL (hp_range _ r).2
    have hpt_dom : ∀ Z r x,
        (wS Z r + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A x) ((HS Z r).mulVec (blockVec A x))) +
          (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z r))) * (|dot (blockVec A x) (uS Z r)| / BA Z r)) ≤
        (10 * r_exp + 768 * (tL / L)) * euclidNorm x := fun Z r x => by
      have h1 : Real.sqrt (dot (blockVec A x) ((HS Z r).mulVec (blockVec A x))) ≤ euclidNorm x := by
        have hq := psd_quad_le_trace_mul_normSq (hHS_psd Z r) (blockVec A x)
        have htr1 : (HS Z r).trace ≤ 1 := by
          have : (HS Z r).trace = (α ^ 2 + (CS Z r).trace)⁻¹ * (CS Z r).trace := by
            dsimp only [HS, Matrix.trace, Matrix.diag]; simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [this, inv_mul_le_iff₀ (by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)])]; linarith
        have hnx : euclidNormSq (blockVec A x) ≤ euclidNormSq x := by
          rw [← blockNormSq_eq_euclidNormSq_blockVec]; exact blockNormSq_le_euclidNormSq A x
        calc Real.sqrt (dot (blockVec A x) ((HS Z r).mulVec (blockVec A x)))
            ≤ Real.sqrt (1 * euclidNormSq x) := Real.sqrt_le_sqrt (le_trans hq (mul_le_mul htr1 hnx (euclidNormSq_nonneg _) zero_le_one))
          _ = euclidNorm x := by rw [one_mul]; rfl
      have h2 : |dot (blockVec A x) (uS Z r)| / BA Z r ≤ euclidNorm x := by
        have hcs := abs_dot_le_euclidNorm (blockVec A x) (blockVec A (uS Z r))
        have hdeq : dot (blockVec A x) (uS Z r) = dot (blockVec A x) (blockVec A (uS Z r)) := by
          unfold dot blockVec; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        have hnu : euclidNorm (blockVec A (uS Z r)) ≤ BA Z r := by
          unfold euclidNorm; rw [← blockNormSq_eq_euclidNormSq_blockVec]
          exact Real.sqrt_le_sqrt (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hCS_psd Z r))])
        have hnx : euclidNorm (blockVec A x) ≤ euclidNorm x := by
          unfold euclidNorm; rw [← blockNormSq_eq_euclidNormSq_blockVec]; exact Real.sqrt_le_sqrt (blockNormSq_le_euclidNormSq A x)
        rw [hdeq, div_le_iff₀ (hBA_pos Z r)]
        calc |dot (blockVec A x) (blockVec A (uS Z r))| ≤ euclidNorm (blockVec A x) * euclidNorm (blockVec A (uS Z r)) := hcs
          _ ≤ euclidNorm x * BA Z r := mul_le_mul hnx hnu (euclidNorm_nonneg _) (euclidNorm_nonneg _)
      have h3 : Real.sqrt (blockTrace A (HS Z r)) ≤ 1 := by
        calc Real.sqrt (blockTrace A (HS Z r)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (htrH_le1 Z r)
          _ = 1 := Real.sqrt_one
      have hnn_in : 0 ≤ 384 * (tL / L) * Real.sqrt (dot (blockVec A x) ((HS Z r).mulVec (blockVec A x))) +
          (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z r))) * (|dot (blockVec A x) (uS Z r)| / BA Z r) := by
        positivity
      have h10_le : 10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z r)) ≤ 10 * r_exp + 384 * (tL / L) * 1 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 384 * (tL / L)); linarith
      calc _ ≤ 1 * (384 * (tL / L) * euclidNorm x + (10 * r_exp + 384 * (tL / L) * 1) * euclidNorm x) := by
            refine mul_le_mul (hw_tau_le1 Z r) ?_ hnn_in zero_le_one
            refine add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul h10_le h2 (div_nonneg (abs_nonneg _) (hBA_pos Z r).le) (by positivity))
        _ = (10 * r_exp + 768 * (tL / L)) * euclidNorm x := by ring
    -- Measurability of Φ_good
    have hΦ_meas : Measurable Φ_good := by
      have hm_in : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
          (wS q.1.1 q.2 + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A q.1.2) ((HS q.1.1 q.2).mulVec (blockVec A q.1.2))) +
            (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS q.1.1 q.2))) * (|dot (blockVec A q.1.2) (uS q.1.1 q.2)| / BA q.1.1 q.2))) := by
        have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f →
            Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => f (q.1.1, q.2)) :=
          fun f hf => hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        have hwm := hcomp (fun p => wS p.1 p.2) hwS_meas
        have hBm := hcomp (fun p => BA p.1 p.2) hBA_meas
        have htrm : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => blockTrace A (HS q.1.1 q.2)) :=
          Finset.measurable_sum A fun a _ => hcomp (fun p => HS p.1 p.2 a a) (hHS_meas a a)
        have hq1 : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => dot (blockVec A q.1.2) ((HS q.1.1 q.2).mulVec (blockVec A q.1.2))) := by
          simp only [dot_blockVec_mulVec_blockVec]
          exact Finset.measurable_sum A fun a _ => Finset.measurable_sum A fun b _ =>
            (hcomp (fun p => HS p.1 p.2 b a) (hHS_meas b a)).mul
              (((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst)).mul
                ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)))
        have hq2 : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => |dot (blockVec A q.1.2) (uS q.1.1 q.2)|) := by
          refine continuous_abs.measurable.comp ?_
          simp only [dot_blockVec_eq_sum]
          exact Finset.measurable_sum A fun a _ =>
            ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)).mul (hcomp (fun p => uS p.1 p.2 a) (huS_meas a))
        exact (hwm.add measurable_const).mul
          ((measurable_const.mul (Real.continuous_sqrt.measurable.comp hq1)).add
            ((measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp htrm))).mul (hq2.div hBm)))
      exact measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
          (wS q.1.1 q.2 + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A q.1.2) ((HS q.1.1 q.2).mulVec (blockVec A q.1.2))) +
            (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS q.1.1 q.2))) * (|dot (blockVec A q.1.2) (uS q.1.1 q.2)| / BA q.1.1 q.2)))
        (ν := ρ_R) hm_in
    have hΦ_int : Integrable Φ_good (μ0.prod (stdGaussian d)) := by
      have hdom : Integrable (fun p : (Fin n → Vec d) × Vec d => (10 * r_exp + 768 * (tL / L)) * euclidNorm p.2) (μ0.prod (stdGaussian d)) :=
        ((stdGaussian_integrable_euclidNorm d).const_mul (10 * r_exp + 768 * (tL / L))).comp_snd μ0
      refine hdom.mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun r => by
        have : 0 ≤ wS p.1 r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ p.1) r)]
        positivity)]
      calc Φ_good p ≤ ∫ _r, ((10 * r_exp + 768 * (tL / L)) * euclidNorm p.2) ∂ρ_R := by
            refine integral_mono ?_ (integrable_const _) (fun r => hpt_dom p.1 r p.2)
            refine Integrable.of_bound ?_ ((10 * r_exp + 768 * (tL / L)) * euclidNorm p.2) (ae_of_all _ fun r => ?_)
            · have hm_r : Measurable (fun r => (wS p.1 r + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A p.2) ((HS p.1 r).mulVec (blockVec A p.2))) +
                  (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS p.1 r))) * (|dot (blockVec A p.2) (uS p.1 r)| / BA p.1 r))) := by
                have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f → Measurable (fun r => f (p.1, r)) :=
                  fun f hf => hf.comp (Measurable.prodMk measurable_const measurable_id)
                have hwm := hcomp (fun q => wS q.1 q.2) hwS_meas
                have hBm := hcomp (fun q => BA q.1 q.2) hBA_meas
                have htrm : Measurable (fun r => blockTrace A (HS p.1 r)) :=
                  Finset.measurable_sum A fun a _ => hcomp (fun q => HS q.1 q.2 a a) (hHS_meas a a)
                have hq1 : Measurable (fun r => dot (blockVec A p.2) ((HS p.1 r).mulVec (blockVec A p.2))) := by
                  simp only [dot_blockVec_mulVec_blockVec]
                  exact Finset.measurable_sum A fun a _ => Finset.measurable_sum A fun b _ =>
                    (hcomp (fun q => HS q.1 q.2 b a) (hHS_meas b a)).mul measurable_const
                have hq2 : Measurable (fun r => |dot (blockVec A p.2) (uS p.1 r)|) := by
                  refine continuous_abs.measurable.comp ?_
                  simp only [dot_blockVec_eq_sum]
                  exact Finset.measurable_sum A fun a _ => measurable_const.mul (hcomp (fun q => uS q.1 q.2 a) (huS_meas a))
                exact (hwm.add measurable_const).mul
                  ((measurable_const.mul (Real.continuous_sqrt.measurable.comp hq1)).add
                    ((measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp htrm))).mul (hq2.div hBm)))
              exact hm_r.aestronglyMeasurable
            · rw [Real.norm_of_nonneg (by
                have : 0 ≤ wS p.1 r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ p.1) r)]
                positivity)]
              exact hpt_dom p.1 r p.2
        _ = (10 * r_exp + 768 * (tL / L)) * euclidNorm p.2 := by
            rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    -- Bound ∫ Φ_good ∂(μ0 × N(0, I)) ≤ 778 * (r_exp + (tL / L) * √(qA + τ))!
    have hΦ_int_le : (∫ p, Φ_good p ∂(μ0.prod (stdGaussian d))) ≤
        778 * (r_exp + (tL / L) * Real.sqrt (qA + τ)) := by
      rw [integral_prod _ hΦ_int]
      -- For fixed Z, integrate over x ~ stdGaussian d using Fubini + stdGaussian_sqrt_blockQuadForm_le + stdGaussian_abs_dot_le!
      have hper_Z : ∀ Z : Fin n → Vec d, (∫ x : Vec d, Φ_good (Z, x) ∂(stdGaussian d)) ≤
          ∫ r, (wS Z r + τ) * (10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS Z r))) ∂ρ_R := by
        intro Z
        have hint_xr : Integrable (fun xr : Vec d × R =>
            (wS Z xr.2 + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A xr.1) ((HS Z xr.2).mulVec (blockVec A xr.1))) +
              (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z xr.2))) * (|dot (blockVec A xr.1) (uS Z xr.2)| / BA Z xr.2)))
            ((stdGaussian d).prod ρ_R) := by
          have hdom : Integrable (fun xr : Vec d × R => (10 * r_exp + 768 * (tL / L)) * euclidNorm xr.1) ((stdGaussian d).prod ρ_R) :=
            ((stdGaussian_integrable_euclidNorm d).const_mul (10 * r_exp + 768 * (tL / L))).comp_fst ρ_R
          have hm : Measurable (fun xr : Vec d × R =>
              (wS Z xr.2 + τ) * (384 * (tL / L) * Real.sqrt (dot (blockVec A xr.1) ((HS Z xr.2).mulVec (blockVec A xr.1))) +
                (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z xr.2))) * (|dot (blockVec A xr.1) (uS Z xr.2)| / BA Z xr.2))) := by
            have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f → Measurable (fun xr : Vec d × R => f (Z, xr.2)) :=
              fun f hf => hf.comp (Measurable.prodMk measurable_const measurable_snd)
            have hwm := hcomp (fun q => wS q.1 q.2) hwS_meas
            have hBm := hcomp (fun q => BA q.1 q.2) hBA_meas
            have htrm : Measurable (fun xr : Vec d × R => blockTrace A (HS Z xr.2)) :=
              Finset.measurable_sum A fun a _ => hcomp (fun q => HS q.1 q.2 a a) (hHS_meas a a)
            have hq1 : Measurable (fun xr : Vec d × R => dot (blockVec A xr.1) ((HS Z xr.2).mulVec (blockVec A xr.1))) := by
              simp only [dot_blockVec_mulVec_blockVec]
              exact Finset.measurable_sum A fun a _ => Finset.measurable_sum A fun b _ =>
                (hcomp (fun q => HS q.1 q.2 b a) (hHS_meas b a)).mul
                  (((measurable_pi_apply b).comp measurable_fst).mul ((measurable_pi_apply a).comp measurable_fst))
            have hq2 : Measurable (fun xr : Vec d × R => |dot (blockVec A xr.1) (uS Z xr.2)|) := by
              refine continuous_abs.measurable.comp ?_
              simp only [dot_blockVec_eq_sum]
              exact Finset.measurable_sum A fun a _ =>
                ((measurable_pi_apply a).comp measurable_fst).mul (hcomp (fun q => uS q.1 q.2 a) (huS_meas a))
            exact (hwm.add measurable_const).mul
              ((measurable_const.mul (Real.continuous_sqrt.measurable.comp hq1)).add
                ((measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp htrm))).mul (hq2.div hBm)))
          refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨x, r⟩ => ?_)
          rw [Real.norm_of_nonneg (by
            have : 0 ≤ wS Z r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)]
            positivity)]
          exact hpt_dom Z r x
        change (∫ x : Vec d, ∫ r : R, _ ∂ρ_R ∂(stdGaussian d)) ≤ _
        rw [integral_integral_swap hint_xr]
        refine integral_mono ?_ ?_ fun r => ?_
        · exact (hint_xr.swap).integral_prod_left
        · have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f → Measurable (fun r => f (Z, r)) :=
            fun f hf => hf.comp (Measurable.prodMk measurable_const measurable_id)
          have htrm : Measurable (fun r => blockTrace A (HS Z r)) :=
            Finset.measurable_sum A fun a _ => hcomp (fun q => HS q.1 q.2 a a) (hHS_meas a a)
          refine Integrable.of_bound
            (((hcomp (fun q => wS q.1 q.2) hwS_meas).add measurable_const).mul
              (measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp htrm)))).aestronglyMeasurable
            (10 * r_exp + 768 * (tL / L)) (ae_of_all _ fun r => ?_)
          rw [Real.norm_of_nonneg (by
            have : 0 ≤ wS Z r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)]
            positivity)]
          have hsq1 : Real.sqrt (blockTrace A (HS Z r)) ≤ 1 := by
            calc Real.sqrt (blockTrace A (HS Z r)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (htrH_le1 Z r)
              _ = 1 := Real.sqrt_one
          have h10_le : 10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS Z r)) ≤ 10 * r_exp + 768 * (tL / L) * 1 := by
            have := mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ 768 * (tL / L)); linarith
          calc _ ≤ 1 * (10 * r_exp + 768 * (tL / L) * 1) :=
                mul_le_mul (hw_tau_le1 Z r) h10_le (by positivity) zero_le_one
            _ = 10 * r_exp + 768 * (tL / L) := by ring
        · dsimp only; rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z) r)])
          have hi1 : Integrable (fun x : Vec d => 384 * (tL / L) * Real.sqrt (dot (blockVec A x) ((HS Z r).mulVec (blockVec A x)))) (stdGaussian d) := by
            have hm1 : Measurable (fun x : Vec d => dot (blockVec A x) ((HS Z r).mulVec (blockVec A x))) := by
              simp only [dot_blockVec_mulVec_blockVec]
              exact Finset.measurable_sum A fun a _ => Finset.measurable_sum A fun b _ =>
                measurable_const.mul ((measurable_pi_apply b).mul (measurable_pi_apply a))
            refine ((stdGaussian_integrable_euclidNorm d).const_mul (384 * (tL / L))).mono'
              (measurable_const.mul (Real.continuous_sqrt.measurable.comp hm1)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            have hq := psd_quad_le_trace_mul_normSq (hHS_psd Z r) (blockVec A x)
            have htr1 : (HS Z r).trace ≤ 1 := by
              have : (HS Z r).trace = (α ^ 2 + (CS Z r).trace)⁻¹ * (CS Z r).trace := by
                dsimp only [HS, Matrix.trace, Matrix.diag]; simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [this, inv_mul_le_iff₀ (by linarith [hα2, psd_trace_nonneg (hCS_psd Z r)])]; linarith
            have hnx : euclidNormSq (blockVec A x) ≤ euclidNormSq x := by
              rw [← blockNormSq_eq_euclidNormSq_blockVec]; exact blockNormSq_le_euclidNormSq A x
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc Real.sqrt (dot (blockVec A x) ((HS Z r).mulVec (blockVec A x)))
                ≤ Real.sqrt (1 * euclidNormSq x) := Real.sqrt_le_sqrt (le_trans hq (mul_le_mul htr1 hnx (euclidNormSq_nonneg _) zero_le_one))
              _ = euclidNorm x := by rw [one_mul]; rfl
          have hi2 : Integrable (fun x : Vec d => (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z r))) *
              (|dot (blockVec A x) (uS Z r)| / BA Z r)) (stdGaussian d) := by
            have hm2 : Measurable (fun x : Vec d => |dot (blockVec A x) (uS Z r)|) := by
              refine continuous_abs.measurable.comp ?_
              simp only [dot_blockVec_eq_sum]
              exact Finset.measurable_sum A fun a _ => (measurable_pi_apply a).mul measurable_const
            refine ((stdGaussian_integrable_euclidNorm d).const_mul (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z r)))).mono'
              (measurable_const.mul (hm2.div measurable_const)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdeq : dot (blockVec A x) (uS Z r) = dot (blockVec A x) (blockVec A (uS Z r)) := by
              unfold dot blockVec; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            rw [hdeq, div_le_iff₀ (hBA_pos Z r)]
            have hnu : euclidNorm (blockVec A (uS Z r)) ≤ BA Z r := by
              unfold euclidNorm; rw [← blockNormSq_eq_euclidNormSq_blockVec]
              exact Real.sqrt_le_sqrt (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hCS_psd Z r))])
            have hnx : euclidNorm (blockVec A x) ≤ euclidNorm x := by
              unfold euclidNorm; rw [← blockNormSq_eq_euclidNormSq_blockVec]; exact Real.sqrt_le_sqrt (blockNormSq_le_euclidNormSq A x)
            exact le_trans (abs_dot_le_euclidNorm _ _) (mul_le_mul hnx hnu (euclidNorm_nonneg _) (euclidNorm_nonneg _))
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_div]
          have hb1 := stdGaussian_sqrt_blockQuadForm_le A (hHS_psd Z r)
          have hb2 : (∫ x : Vec d, |dot (blockVec A x) (uS Z r)| ∂(stdGaussian d)) / BA Z r ≤ 1 := by
            have hdeq : ∀ x : Vec d, |dot (blockVec A x) (uS Z r)| = |dot (blockVec A (uS Z r)) x| := fun x => by
              congr 1; unfold dot blockVec; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            simp_rw [hdeq]
            have hnu : euclidNorm (blockVec A (uS Z r)) ≤ BA Z r := by
              unfold euclidNorm; rw [← blockNormSq_eq_euclidNormSq_blockVec]
              exact Real.sqrt_le_sqrt (by linarith [hα2, mul_nonneg (sq_nonneg (500 : ℝ)) (psd_trace_nonneg (hCS_psd Z r))])
            rw [div_le_one (hBA_pos Z r)]
            exact le_trans (stdGaussian_abs_dot_le (blockVec A (uS Z r))) hnu
          nlinarith [mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 384 * (tL / L)),
                     mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ 10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z r)))]
      -- Now integrate hper_Z over Z ~ μ0 and apply Jensen to (wS + τ) √(blockTrace A HS) ≤ √((wS + τ) blockTrace A HS)!
      have htr_meas_j : Measurable (fun q : (Fin n → Vec d) × R => blockTrace A (HS q.1 q.2)) :=
        Finset.measurable_sum A fun a _ => hHS_meas a a
      have hint_rhs_j : Integrable (fun q : (Fin n → Vec d) × R =>
          (wS q.1 q.2 + τ) * (10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS q.1 q.2)))) (μ0.prod ρ_R) := by
        refine Integrable.of_bound
          ((hwS_meas.add measurable_const).mul (measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp htr_meas_j)))).aestronglyMeasurable
          (10 * r_exp + 768 * (tL / L)) (ae_of_all _ fun q => ?_)
        rw [Real.norm_of_nonneg (by
          have : 0 ≤ wS q.1 q.2 + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2)]
          positivity)]
        have hsq1 : Real.sqrt (blockTrace A (HS q.1 q.2)) ≤ 1 := by
          calc Real.sqrt (blockTrace A (HS q.1 q.2)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (htrH_le1 q.1 q.2)
            _ = 1 := Real.sqrt_one
        have h10_le : 10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS q.1 q.2)) ≤ 10 * r_exp + 768 * (tL / L) * 1 := by
          have := mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ 768 * (tL / L)); linarith
        calc _ ≤ 1 * (10 * r_exp + 768 * (tL / L) * 1) :=
              mul_le_mul (hw_tau_le1 q.1 q.2) h10_le (by positivity) zero_le_one
          _ = 10 * r_exp + 768 * (tL / L) := by ring
      have hint_sq_j : Integrable (fun q : (Fin n → Vec d) × R => wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ) (μ0.prod ρ_R) := by
        refine Integrable.of_bound ((hwS_meas.mul htr_meas_j).add measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
        rw [Real.norm_of_nonneg (by linarith [mul_nonneg (powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2)) (blockTrace_nonneg A (hHS_psd q.1 q.2))])]
        have h1 : wS q.1 q.2 * blockTrace A (HS q.1 q.2) ≤ wS q.1 q.2 := by
          calc _ ≤ wS q.1 q.2 * 1 := mul_le_mul_of_nonneg_left (htrH_le1 q.1 q.2) (powWeight_nonneg L _)
            _ = wS q.1 q.2 := mul_one _
        linarith [hw_tau_le1 q.1 q.2]
      have hqA_eq : (∫ q, (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ) ∂(μ0.prod ρ_R)) = qA + τ := by
        have hint_wt : Integrable (fun q : (Fin n → Vec d) × R => wS q.1 q.2 * blockTrace A (HS q.1 q.2)) (μ0.prod ρ_R) := by
          refine Integrable.of_bound (hwS_meas.mul htr_meas_j).aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg A (hHS_psd q.1 q.2)))]
          have hw1 : wS q.1 q.2 ≤ 1 := by linarith [hw_tau_le1 q.1 q.2]
          calc _ ≤ 1 * 1 := mul_le_mul hw1 (htrH_le1 q.1 q.2) (blockTrace_nonneg A (hHS_psd q.1 q.2)) zero_le_one
            _ = 1 := one_mul 1
        rw [integral_add hint_wt (integrable_const τ), integral_prod _ hint_wt,
            integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hjensen := integral_sqrt_le hint_sq_j
        (fun q => by linarith [mul_nonneg (powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2)) (blockTrace_nonneg A (hHS_psd q.1 q.2))])
        (Real.continuous_sqrt.measurable.comp ((hwS_meas.mul htr_meas_j).add measurable_const)).aestronglyMeasurable
        (by rw [hqA_eq]; have : 0 ≤ qA := integral_nonneg fun Z => integral_nonneg fun r => mul_nonneg (powWeight_nonneg L _) (blockTrace_nonneg A (hHS_psd Z r)); linarith)
      rw [hqA_eq] at hjensen
      have hpt_j : ∀ q : (Fin n → Vec d) × R,
          (wS q.1 q.2 + τ) * (10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS q.1 q.2))) ≤
          10 * r_exp + 768 * (tL / L) * Real.sqrt (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ) := fun q => by
        have h1 : (wS q.1 q.2 + τ) * (10 * r_exp) ≤ 10 * r_exp := by nlinarith [hw_tau_le1 q.1 q.2]
        have h2 : (wS q.1 q.2 + τ) * Real.sqrt (blockTrace A (HS q.1 q.2)) ≤
            Real.sqrt (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ) := by
          have hwt_nn : 0 ≤ wS q.1 q.2 + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ q.1) q.2)]
          have hsq : ((wS q.1 q.2 + τ) * Real.sqrt (blockTrace A (HS q.1 q.2))) ^ 2 ≤
              wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ := by
            rw [mul_pow, Real.sq_sqrt (blockTrace_nonneg A (hHS_psd q.1 q.2))]
            have hwt2 : (wS q.1 q.2 + τ) ^ 2 ≤ wS q.1 q.2 + τ := by nlinarith [hw_tau_le1 q.1 q.2]
            nlinarith [htrH_le1 q.1 q.2, blockTrace_nonneg A (hHS_psd q.1 q.2)]
          rw [← Real.sqrt_sq (mul_nonneg hwt_nn (Real.sqrt_nonneg _))]
          exact Real.sqrt_le_sqrt hsq
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 768 * (tL / L))]
      have hint_sqrt : Integrable (fun q : (Fin n → Vec d) × R =>
          Real.sqrt (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ)) (μ0.prod ρ_R) := by
        refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp ((hwS_meas.mul htr_meas_j).add measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ ≤ 1 := by
          have : wS q.1 q.2 * blockTrace A (HS q.1 q.2) ≤ wS q.1 q.2 := by
            calc _ ≤ wS q.1 q.2 * 1 := mul_le_mul_of_nonneg_left (htrH_le1 q.1 q.2) (powWeight_nonneg L _)
              _ = wS q.1 q.2 := mul_one _
          linarith [hw_tau_le1 q.1 q.2]
        calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
          _ = 1 := Real.sqrt_one
      have hint_ub : Integrable (fun q : (Fin n → Vec d) × R =>
          10 * r_exp + 768 * (tL / L) * Real.sqrt (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ)) (μ0.prod ρ_R) :=
        (integrable_const (10 * r_exp)).add (hint_sqrt.const_mul (768 * (tL / L)))
      calc ∫ Z, ∫ x, Φ_good (Z, x) ∂(stdGaussian d) ∂μ0
          ≤ ∫ Z, ∫ r, (wS Z r + τ) * (10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS Z r))) ∂ρ_R ∂μ0 :=
            integral_mono hΦ_int.integral_prod_left hint_rhs_j.integral_prod_left hper_Z
        _ = ∫ q, (wS q.1 q.2 + τ) * (10 * r_exp + 768 * (tL / L) * Real.sqrt (blockTrace A (HS q.1 q.2))) ∂(μ0.prod ρ_R) :=
            (integral_prod _ hint_rhs_j).symm
        _ ≤ ∫ q, (10 * r_exp + 768 * (tL / L) * Real.sqrt (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ)) ∂(μ0.prod ρ_R) :=
            integral_mono hint_rhs_j hint_ub hpt_j
        _ = 10 * r_exp + 768 * (tL / L) * ∫ q, Real.sqrt (wS q.1 q.2 * blockTrace A (HS q.1 q.2) + τ) ∂(μ0.prod ρ_R) := by
            rw [integral_add (integrable_const (10 * r_exp)) (hint_sqrt.const_mul (768 * (tL / L))),
                integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, integral_const_mul]
        _ ≤ 10 * r_exp + 768 * (tL / L) * Real.sqrt (qA + τ) := by
            linarith [mul_le_mul_of_nonneg_left hjensen (by positivity : (0 : ℝ) ≤ 768 * (tL / L))]
        _ ≤ 778 * (r_exp + (tL / L) * Real.sqrt (qA + τ)) := by
            have hnn_s : 0 ≤ (tL / L) * Real.sqrt (qA + τ) := mul_nonneg (div_nonneg htL_pos.le hL_pos.le) (Real.sqrt_nonneg _)
            linarith
    -- Combine good-seed and bad-seed bounds for each p = (Z, x)!
    have hpt_pair : ∀ p : (Fin n → Vec d) × Vec d,
        dot (p.1 i) (Fbar p.1 - Fbar (Function.update p.1 i p.2)) ≤
          α * ε * Φ_good (Function.update p.1 i p.2, p.1 i) +
            2 * α * Real.sqrt (blockNormSq A (p.1 i)) * bad_prob := by
      intro ⟨Z, x⟩
      let Z' := Function.update Z i x
      have hnb : Neighboring (affineDataset Tmat μ Z) (affineDataset Tmat μ Z') :=
        ⟨i, fun j hj => by simp [affineDataset, Z', Function.update_of_ne hj]⟩
      have hdot_int : dot (Z i) (Fbar Z - Fbar Z') = ∫ r, dot (Z i) (F Z r - F Z' r) ∂ρ_R := by
        unfold dot Fbar
        have hint_k : ∀ k : Fin d, Integrable (fun r => Z i k * (F Z r k - F Z' r k)) ρ_R := fun k => by
          refine Integrable.of_bound (measurable_const.mul ((measurable_snd_fix (hF_meas k) Z).sub (measurable_snd_fix (hF_meas k) Z'))).aestronglyMeasurable
            (|Z i k| * (2 * α)) (ae_of_all _ fun r => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (by linarith [hF_coord_le Z r k, hF_coord_le Z' r k])) (abs_nonneg _)
        have hsum_r : (∫ r, ∑ k : Fin d, Z i k * (F Z r k - F Z' r k) ∂ρ_R) =
            ∑ k : Fin d, ∫ r, Z i k * (F Z r k - F Z' r k) ∂ρ_R :=
          integral_finset_sum' Finset.univ fun k _ => hint_k k
        rw [show (∫ r, ∑ k : Fin d, Z i k * (F Z r - F Z' r) k ∂ρ_R) =
            ∑ k : Fin d, ∫ r, Z i k * (F Z r k - F Z' r k) ∂ρ_R from hsum_r]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_sub
          (Integrable.of_bound (measurable_snd_fix (hF_meas k) Z).aestronglyMeasurable α (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hF_coord_le Z r k))
          (Integrable.of_bound (measurable_snd_fix (hF_meas k) Z').aestronglyMeasurable α (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hF_coord_le Z' r k))]
        rfl
      rw [hdot_int]
      let E := G (affineDataset Tmat μ Z) (affineDataset Tmat μ Z')
      have hE_meas : MeasurableSet E := hG_meas _ _
      have hint_lhs : Integrable (fun r => dot (Z i) (F Z r - F Z' r)) ρ_R := by
        refine Integrable.of_bound ?_ (2 * α * Real.sqrt (blockNormSq A (Z i))) (ae_of_all _ fun r => ?_)
        · exact (Finset.measurable_sum Finset.univ fun k _ =>
            measurable_const.mul ((measurable_snd_fix (hF_meas k) Z).sub (measurable_snd_fix (hF_meas k) Z'))).aestronglyMeasurable
        · rw [Real.norm_eq_abs]; exact hbad_pt Z Z' r (Z i)
      let g_good : R → ℝ := fun r => α * ε * ((wS Z' r + τ) *
        (384 * (tL / L) * Real.sqrt (dot (blockVec A (Z i)) ((HS Z' r).mulVec (blockVec A (Z i)))) +
          (10 * r_exp + 384 * (tL / L) * Real.sqrt (blockTrace A (HS Z' r))) * (|dot (blockVec A (Z i)) (uS Z' r)| / BA Z' r)))
      have hg_int : Integrable g_good ρ_R := by
        refine Integrable.of_bound ?_ (α * ε * ((10 * r_exp + 768 * (tL / L)) * euclidNorm (Z i))) (ae_of_all _ fun r => ?_)
        · have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f → Measurable (fun r => f (Z', r)) :=
            fun f hf => hf.comp (Measurable.prodMk measurable_const measurable_id)
          have htrm : Measurable (fun r => blockTrace A (HS Z' r)) :=
            Finset.measurable_sum A fun a _ => hcomp (fun q => HS q.1 q.2 a a) (hHS_meas a a)
          have hq1 : Measurable (fun r => dot (blockVec A (Z i)) ((HS Z' r).mulVec (blockVec A (Z i)))) := by
            simp only [dot_blockVec_mulVec_blockVec]
            exact Finset.measurable_sum A fun a _ => Finset.measurable_sum A fun b _ =>
              (hcomp (fun q => HS q.1 q.2 b a) (hHS_meas b a)).mul measurable_const
          have hq2 : Measurable (fun r => |dot (blockVec A (Z i)) (uS Z' r)|) := by
            refine continuous_abs.measurable.comp ?_
            simp only [dot_blockVec_eq_sum]
            exact Finset.measurable_sum A fun a _ => measurable_const.mul (hcomp (fun q => uS q.1 q.2 a) (huS_meas a))
          exact (measurable_const.mul (((hcomp (fun q => wS q.1 q.2) hwS_meas).add measurable_const).mul
            ((measurable_const.mul (Real.continuous_sqrt.measurable.comp hq1)).add
              ((measurable_const.add (measurable_const.mul (Real.continuous_sqrt.measurable.comp htrm))).mul
                (hq2.div (hcomp (fun q => BA q.1 q.2) hBA_meas)))))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by
            have : 0 ≤ wS Z' r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]
            positivity)]
          exact mul_le_mul_of_nonneg_left (hpt_dom Z' r (Z i)) (mul_pos hα_pos hε_pos).le
      have hdom : ∀ r, dot (Z i) (F Z r - F Z' r) ≤
          g_good r + Eᶜ.indicator (fun _ => 2 * α * Real.sqrt (blockNormSq A (Z i))) r := fun r => by
        by_cases hr : r ∈ E
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hr), add_zero]
          dsimp only [g_good]; rw [← mul_assoc]
          exact le_trans (le_abs_self _) (hgood_pt Z Z' r (Z i) hnb hr)
        · rw [Set.indicator_of_mem hr]
          have hg_nn : 0 ≤ g_good r := by
            have : 0 ≤ wS Z' r + τ := by linarith [powWeight_nonneg L (p_fn (affineDataset Tmat μ Z') r)]
            positivity
          linarith [le_trans (le_abs_self _) (hbad_pt Z Z' r (Z i))]
      calc ∫ r, dot (Z i) (F Z r - F Z' r) ∂ρ_R
          ≤ ∫ r, (g_good r + Eᶜ.indicator (fun _ => 2 * α * Real.sqrt (blockNormSq A (Z i))) r) ∂ρ_R :=
            integral_mono hint_lhs (hg_int.add ((integrable_const _).indicator hE_meas.compl)) hdom
        _ = (∫ r, g_good r ∂ρ_R) + ρ_R.real Eᶜ * (2 * α * Real.sqrt (blockNormSq A (Z i))) := by
            rw [integral_add hg_int ((integrable_const _).indicator hE_meas.compl),
                integral_indicator_const _ hE_meas.compl, smul_eq_mul]
        _ ≤ α * ε * Φ_good (Z', Z i) + 2 * α * Real.sqrt (blockNormSq A (Z i)) * bad_prob := by
            rw [show (∫ r, g_good r ∂ρ_R) = α * ε * Φ_good (Z', Z i) from integral_const_mul _ _]
            have hbd := mul_le_mul_of_nonneg_right (hG_bad _ _ hnb) (by positivity : (0 : ℝ) ≤ 2 * α * Real.sqrt (blockNormSq A (Z i)))
            linarith
    -- Integrate hpt_pair over μ0 × N(0, I)!
    have hsw_int : (∫ p : (Fin n → Vec d) × Vec d, Φ_good (Function.update p.1 i p.2, p.1 i) ∂(μ0.prod (stdGaussian d))) =
        ∫ p, Φ_good p ∂(μ0.prod (stdGaussian d)) := by
      conv_rhs => rw [← hmp_sw.map_eq]
      exact (integral_map hmp_sw.measurable.aemeasurable (by rw [hmp_sw.map_eq]; exact hΦ_meas.aestronglyMeasurable)).symm
    have hbad_int : (∫ p : (Fin n → Vec d) × Vec d, Real.sqrt (blockNormSq A (p.1 i)) ∂(μ0.prod (stdGaussian d))) ≤
        Real.sqrt (A.card : ℝ) := by
      have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i) (μ0.prod (stdGaussian d)) (stdGaussian d) := by
        have h1 : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact h1.comp MeasureTheory.measurePreserving_fst
      have hsqrt_le : ∀ x : Vec d, Real.sqrt (blockNormSq A x) = Real.sqrt (dot (blockVec A x) ((1 : Mat d).mulVec (blockVec A x))) := fun x => by
        congr 1; rw [Matrix.one_mulVec, blockNormSq_eq_euclidNormSq_blockVec]; unfold euclidNormSq dot; simp only [sq]
      have hmeas_b : Measurable (fun x : Vec d => Real.sqrt (blockNormSq A x)) :=
        Real.continuous_sqrt.measurable.comp (Finset.measurable_sum A fun a _ => (measurable_pi_apply a).pow_const 2)
      have hmap_eq : (∫ x : Vec d, Real.sqrt (blockNormSq A x) ∂(stdGaussian d)) =
          ∫ p : (Fin n → Vec d) × Vec d, Real.sqrt (blockNormSq A (p.1 i)) ∂(μ0.prod (stdGaussian d)) := by
        conv_lhs => rw [← hmp_i.map_eq]
        exact integral_map hmp_i.measurable.aemeasurable (by rw [hmp_i.map_eq]; exact hmeas_b.aestronglyMeasurable)
      rw [← hmap_eq]
      simp_rw [hsqrt_le]
      have h1 := stdGaussian_sqrt_blockQuadForm_le A (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
      have htr1 : blockTrace A (1 : Mat d) = (A.card : ℝ) := by
        unfold blockTrace; simp [Matrix.one_apply]
      rwa [htr1] at h1
    have hint_lhs_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        dot (p.1 i) (Fbar p.1 - Fbar (Function.update p.1 i p.2))) (μ0.prod (stdGaussian d)) := by
      have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i) (μ0.prod (stdGaussian d)) (stdGaussian d) := by
        have h1 : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact h1.comp MeasureTheory.measurePreserving_fst
      refine ((hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_euclidNorm d)).const_mul (2 * α * Real.sqrt (d : ℝ))).mono' ?_ (ae_of_all _ fun ⟨Z, x⟩ => ?_)
      · exact (Finset.measurable_sum Finset.univ fun k _ =>
          Measurable.mul (f := fun p : (Fin n → Vec d) × Vec d => p.1 i k)
            (g := fun p => Fbar p.1 k - Fbar (Function.update p.1 i p.2) k)
            ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst))
            (((hFbar_meas k).comp measurable_fst).sub ((hFbar_meas k).comp hm_upd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have h1 := abs_dot_le_euclidNorm (Z i) (Fbar Z - Fbar (Function.update Z i x))
        have h2 : euclidNorm (Fbar Z - Fbar (Function.update Z i x)) ≤ 2 * α * Real.sqrt (d : ℝ) := by
          have hsq : euclidNormSq (Fbar Z - Fbar (Function.update Z i x)) ≤ (2 * α) ^ 2 * (d : ℝ) := by
            unfold euclidNormSq
            calc ∑ k : Fin d, ((Fbar Z - Fbar (Function.update Z i x)) k) ^ 2
                ≤ ∑ _k : Fin d, (2 * α) ^ 2 := Finset.sum_le_sum fun k _ => by
                  rw [← sq_abs]
                  have hb1 := hFbar_bdd Z k
                  have hb2 := hFbar_bdd (Function.update Z i x) k
                  have habs : |(Fbar Z - Fbar (Function.update Z i x)) k| ≤ 2 * α := by
                    simp only [Pi.sub_apply]
                    exact le_trans (abs_sub (Fbar Z k) (Fbar (Function.update Z i x) k)) (by linarith)
                  exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = (2 * α) ^ 2 * (d : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
          calc euclidNorm (Fbar Z - Fbar (Function.update Z i x))
              ≤ Real.sqrt ((2 * α) ^ 2 * (d : ℝ)) := Real.sqrt_le_sqrt hsq
            _ = 2 * α * Real.sqrt (d : ℝ) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        calc |dot (Z i) (Fbar Z - Fbar (Function.update Z i x))|
            ≤ euclidNorm (Z i) * (2 * α * Real.sqrt (d : ℝ)) := le_trans h1 (mul_le_mul_of_nonneg_left h2 (euclidNorm_nonneg _))
          _ = 2 * α * Real.sqrt (d : ℝ) * euclidNorm (Z i) := mul_comm _ _
    -- Wait: let's prove hint_lhs_p cleanly WITHOUT sorry using the bound we ALREADY have (hbad_pt)!
    have hint_rhs1 : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        α * ε * Φ_good (Function.update p.1 i p.2, p.1 i)) (μ0.prod (stdGaussian d)) :=
      (hmp_sw.integrable_comp_of_integrable hΦ_int).const_mul (α * ε)
    have hint_rhs2 : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        2 * α * Real.sqrt (blockNormSq A (p.1 i)) * bad_prob) (μ0.prod (stdGaussian d)) := by
      have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i) (μ0.prod (stdGaussian d)) (stdGaussian d) := by
        have h1 : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact h1.comp MeasureTheory.measurePreserving_fst
      have hmeas_b : Measurable (fun x : Vec d => Real.sqrt (blockNormSq A x)) :=
        Real.continuous_sqrt.measurable.comp (Finset.measurable_sum A fun a _ => (measurable_pi_apply a).pow_const 2)
      have hint_b : Integrable (fun x : Vec d => Real.sqrt (blockNormSq A x)) (stdGaussian d) :=
        (stdGaussian_integrable_euclidNorm d).mono' hmeas_b.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (blockNormSq_le_euclidNormSq A x))
      exact ((hmp_i.integrable_comp_of_integrable hint_b).const_mul (2 * α)).mul_const bad_prob
    calc ∫ p : (Fin n → Vec d) × Vec d, dot (p.1 i) (Fbar p.1 - Fbar (Function.update p.1 i p.2)) ∂(μ0.prod (stdGaussian d))
        ≤ ∫ p, (α * ε * Φ_good (Function.update p.1 i p.2, p.1 i) + 2 * α * Real.sqrt (blockNormSq A (p.1 i)) * bad_prob) ∂(μ0.prod (stdGaussian d)) :=
          integral_mono hint_lhs_p (hint_rhs1.add hint_rhs2) hpt_pair
      _ = α * ε * (∫ p, Φ_good p ∂(μ0.prod (stdGaussian d))) +
          2 * α * bad_prob * (∫ p : (Fin n → Vec d) × Vec d, Real.sqrt (blockNormSq A (p.1 i)) ∂(μ0.prod (stdGaussian d))) := by
          rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, hsw_int, integral_mul_const, integral_const_mul]; ring
      _ ≤ α * ε * (778 * (r_exp + (tL / L) * Real.sqrt (qA + τ))) + 2 * α * bad_prob * Real.sqrt (A.card : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hΦ_int_le (by positivity))
            (mul_le_mul_of_nonneg_left hbad_int (by positivity))
      _ ≤ 778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA + τ)) + 4 * α * Real.sqrt (A.card : ℝ) * bad_prob := by
          have : 0 ≤ α * Real.sqrt (A.card : ℝ) * bad_prob := by positivity
          linarith
  calc ∑ i : Fin n, ∫ Z, dot (Z i) (Fbar Z) ∂μ0
      ≤ ∑ _i : Fin n, (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA + τ)) + 4 * α * Real.sqrt (A.card : ℝ) * bad_prob) :=
        Finset.sum_le_sum fun i _ => hper_i i
    _ = (n : ℝ) * (778 * α * ε * (r_exp + (tL / L) * Real.sqrt (qA + τ)) + 4 * α * Real.sqrt (A.card : ℝ) * bad_prob) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
