import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianMoments
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.PaleyZygmund
import Mathlib.MeasureTheory.Integral.Prod

/-! Second and fourth moments of the Gaussian bilinear form `a^T J Y`, and the resulting
Paley--Zygmund lower bound used in Theorem 1(2). -/

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The dot product `c · a`. -/
abbrev dot {ι : Type*} [Fintype ι] (c a : ι → ℝ) : ℝ := ∑ i, c i * a i

theorem measurable_dot {ι : Type*} [Fintype ι] (c : ι → ℝ) : Measurable (dot c) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

theorem integrable_dot_pow {ι : Type*} [Fintype ι] (c : ι → ℝ) (k : ℕ) :
    Integrable (fun a => dot c a ^ k) (gaussOn ι) := by
  have h := integrable_pow_gaussianReal ((∑ i, c i ^ 2).toNNReal) k
  rw [← gaussOn_map_dot c] at h
  exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable
    (measurable_dot c).aemeasurable).1 h

theorem integral_dot_pow {ι : Type*} [Fintype ι] (c : ι → ℝ) (k : ℕ) :
    ∫ a, dot c a ^ k ∂(gaussOn ι) = ∫ x, x ^ k ∂(gaussianReal 0 (∑ i, c i ^ 2).toNNReal) := by
  rw [← gaussOn_map_dot c, integral_map (measurable_dot c).aemeasurable
    (continuous_pow k).aestronglyMeasurable]

theorem integral_dot_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ a, dot c a ^ 2 ∂(gaussOn ι) = ∑ i, c i ^ 2 := by
  rw [integral_dot_pow, gaussianReal_moment_two,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]

theorem integral_dot_four {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ a, dot c a ^ 4 ∂(gaussOn ι) = 3 * (∑ i, c i ^ 2) ^ 2 := by
  rw [integral_dot_pow, gaussianReal_moment_four,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-! ### The bilinear form -/

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The column vector `J^T a`. -/
def colVec (J : ι → Fin d → ℝ) (a : ι → ℝ) : Fin d → ℝ := fun b => ∑ α, J α b * a α

theorem colVec_eq (J : ι → Fin d → ℝ) (a : ι → ℝ) (b : Fin d) :
    colVec J a b = dot (fun α => J α b) a := rfl

/-- `Q(a) = ‖J^T a‖²`. -/
def quadQ (J : ι → Fin d → ℝ) (a : ι → ℝ) : ℝ := ∑ b, colVec J a b ^ 2

/-- Squared Frobenius norm of `J`. -/
def frobSq (J : ι → Fin d → ℝ) : ℝ := ∑ α, ∑ b, J α b ^ 2

/-- Squared norm of column `b` of `J`. -/
def colSq (J : ι → Fin d → ℝ) (b : Fin d) : ℝ := ∑ α, J α b ^ 2

theorem colSq_nonneg (J : ι → Fin d → ℝ) (b : Fin d) : 0 ≤ colSq J b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_colSq (J : ι → Fin d → ℝ) : ∑ b, colSq J b = frobSq J := by
  unfold colSq frobSq; exact Finset.sum_comm

theorem frobSq_nonneg (J : ι → Fin d → ℝ) : 0 ≤ frobSq J := by
  rw [← sum_colSq]; exact Finset.sum_nonneg fun b _ => colSq_nonneg J b

theorem measurable_colVec (J : ι → Fin d → ℝ) (b : Fin d) :
    Measurable fun a => colVec J a b := measurable_dot _

theorem measurable_quadQ (J : ι → Fin d → ℝ) : Measurable (quadQ J) := by
  unfold quadQ
  exact Finset.measurable_sum _ fun b _ => (measurable_colVec J b).pow_const 2

theorem integrable_colVec_pow (J : ι → Fin d → ℝ) (b : Fin d) (k : ℕ) :
    Integrable (fun a => colVec J a b ^ k) (gaussOn ι) :=
  integrable_dot_pow _ k

theorem integrable_quadQ (J : ι → Fin d → ℝ) : Integrable (quadQ J) (gaussOn ι) := by
  unfold quadQ
  exact integrable_finsetSum _ fun b _ => integrable_colVec_pow J b 2

theorem integral_quadQ (J : ι → Fin d → ℝ) : ∫ a, quadQ J a ∂(gaussOn ι) = frobSq J := by
  unfold quadQ
  rw [integral_finsetSum _ fun b _ => integrable_colVec_pow J b 2, ← sum_colSq]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [colVec_eq]
  rw [integral_dot_sq]; rfl

theorem colVec_zero_of_colSq (J : ι → Fin d → ℝ) (b : Fin d) (h : colSq J b = 0) (a : ι → ℝ) :
    colVec J a b = 0 := by
  have hJ : ∀ α, J α b = 0 := by
    intro α
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => sq_nonneg (J α b))).1 h α
      (Finset.mem_univ α)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simp [colVec, hJ]

/-- The dominating function used for `E Q² ≤ 3 (E Q)²`. -/
private def gB (J : ι → Fin d → ℝ) (b b' : Fin d) (a : ι → ℝ) : ℝ :=
  if 0 < colSq J b ∧ 0 < colSq J b' then
    (colSq J b' ^ 2 * colVec J a b ^ 4 + colSq J b ^ 2 * colVec J a b' ^ 4) /
      (2 * colSq J b * colSq J b')
  else 0

private theorem integrable_gB (J : ι → Fin d → ℝ) (b b' : Fin d) :
    Integrable (gB J b b') (gaussOn ι) := by
  unfold gB
  split_ifs
  · exact (((integrable_colVec_pow J b 4).const_mul _).add
      ((integrable_colVec_pow J b' 4).const_mul _)).div_const _
  · exact integrable_const 0

private theorem integral_gB (J : ι → Fin d → ℝ) (b b' : Fin d) :
    ∫ a, gB J b b' a ∂(gaussOn ι) = 3 * colSq J b * colSq J b' := by
  unfold gB
  split_ifs with h
  · rw [integral_div, integral_add ((integrable_colVec_pow J b 4).const_mul _)
      ((integrable_colVec_pow J b' 4).const_mul _), integral_const_mul, integral_const_mul]
    simp_rw [colVec_eq]
    rw [integral_dot_four, integral_dot_four]
    have h1 := h.1.ne'; have h2 := h.2.ne'
    simp only [colSq] at h1 h2 ⊢
    field_simp
    ring
  · simp only [integral_zero]
    rcases not_and_or.1 h with h' | h'
    · have : colSq J b = 0 := le_antisymm (not_lt.1 h') (colSq_nonneg J b)
      rw [this]; ring
    · have : colSq J b' = 0 := le_antisymm (not_lt.1 h') (colSq_nonneg J b')
      rw [this]; ring

private theorem pair_le_gB (J : ι → Fin d → ℝ) (b b' : Fin d) (a : ι → ℝ) :
    colVec J a b ^ 2 * colVec J a b' ^ 2 ≤ gB J b b' a := by
  unfold gB
  split_ifs with h
  · rw [le_div_iff₀ (by have := h.1; have := h.2; positivity)]
    nlinarith [sq_nonneg (colSq J b' * colVec J a b ^ 2 - colSq J b * colVec J a b' ^ 2)]
  · rcases not_and_or.1 h with h' | h'
    · rw [colVec_zero_of_colSq J b (le_antisymm (not_lt.1 h') (colSq_nonneg J b))]; simp
    · rw [colVec_zero_of_colSq J b' (le_antisymm (not_lt.1 h') (colSq_nonneg J b'))]; simp

theorem quadQ_sq_eq (J : ι → Fin d → ℝ) (a : ι → ℝ) :
    quadQ J a ^ 2 = ∑ b, ∑ b', colVec J a b ^ 2 * colVec J a b' ^ 2 := by
  unfold quadQ; rw [sq, Finset.sum_mul_sum]

theorem integrable_quadQ_sq (J : ι → Fin d → ℝ) :
    Integrable (fun a => quadQ J a ^ 2) (gaussOn ι) := by
  refine Integrable.mono' (g := fun a => ∑ b, ∑ b', gB J b b' a)
    (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => integrable_gB J b b')
    ((measurable_quadQ J).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), quadQ_sq_eq]
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => pair_le_gB J b b' a

theorem integral_quadQ_sq_le (J : ι → Fin d → ℝ) :
    ∫ a, quadQ J a ^ 2 ∂(gaussOn ι) ≤ 3 * frobSq J ^ 2 := by
  calc ∫ a, quadQ J a ^ 2 ∂(gaussOn ι) ≤ ∫ a, (∑ b, ∑ b', gB J b b' a) ∂(gaussOn ι) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => sq_nonneg _)
          (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ =>
            integrable_gB J b b')
        refine Filter.Eventually.of_forall fun a => ?_
        show quadQ J a ^ 2 ≤ ∑ b, ∑ b', gB J b b' a
        rw [quadQ_sq_eq]
        exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => pair_le_gB J b b' a
    _ = ∑ b, ∑ b', 3 * colSq J b * colSq J b' := by
        rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ =>
          integrable_gB J b b']
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun b' _ => integrable_gB J b b']
        exact Finset.sum_congr rfl fun b' _ => integral_gB J b b'
    _ = 3 * frobSq J ^ 2 := by
        rw [← sum_colSq, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b' _ => by ring

/-! ### Joint moments of `W(a, Y) = (J^T a) · Y` -/

/-- `W(a, y) = (J^T a) · y`. -/
def bilW (J : ι → Fin d → ℝ) (p : (ι → ℝ) × (Fin d → ℝ)) : ℝ := dot (colVec J p.1) p.2

theorem measurable_bilW (J : ι → Fin d → ℝ) : Measurable (bilW J) := by
  unfold bilW dot
  exact Finset.measurable_sum _ fun b _ =>
    ((measurable_colVec J b).comp measurable_fst).mul ((measurable_pi_apply b).comp measurable_snd)

/-- The joint law of `(a, Y)`. -/
def jointAY (ι : Type*) [Fintype ι] (d : ℕ) : Measure ((ι → ℝ) × (Fin d → ℝ)) :=
  (gaussOn ι).prod (gaussVec d)

instance : IsProbabilityMeasure (jointAY ι d) := by unfold jointAY; infer_instance

private def ySq (y : Fin d → ℝ) : ℝ := ∑ b, y b ^ 2

private theorem bilW_sq_le (J : ι → Fin d → ℝ) (p : (ι → ℝ) × (Fin d → ℝ)) :
    bilW J p ^ 2 ≤ quadQ J p.1 * ySq p.2 := by
  unfold bilW dot quadQ ySq
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem integrable_coord_pow (b : Fin d) (m : ℕ) :
    Integrable (fun y : Fin d → ℝ => y b ^ m) (gaussVec d) := by
  have := integrable_dot_pow (ι := Fin d) (Pi.single b 1) m
  rw [gaussVec_eq_gaussOn]
  simpa [dot, Pi.single_apply] using this

private theorem integrable_ySq : Integrable (fun y : Fin d → ℝ => ySq y) (gaussVec d) := by
  unfold ySq
  exact integrable_finsetSum _ fun b _ => integrable_coord_pow b 2

private theorem ySq_sq_le (y : Fin d → ℝ) : ySq y ^ 2 ≤ (d : ℝ) * ∑ b, y b ^ 4 := by
  unfold ySq
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun b => y b ^ 2)
  have h4 : ∀ b, (y b ^ 2) ^ 2 = y b ^ 4 := fun b => by ring
  simpa [h4] using h

private theorem integrable_ySq_sq : Integrable (fun y : Fin d → ℝ => ySq y ^ 2) (gaussVec d) := by
  have hg : Integrable (fun y : Fin d → ℝ => (d : ℝ) * ∑ b, y b ^ 4) (gaussVec d) :=
    (integrable_finsetSum _ fun b _ => integrable_coord_pow b 4).const_mul _
  refine Integrable.mono' hg ?_ (Filter.Eventually.of_forall fun y => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold ySq
    exact (Finset.measurable_sum _ fun b _ => (measurable_pi_apply b).pow_const 2).pow_const 2
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ySq_sq_le y

theorem integrable_bilW_sq (J : ι → Fin d → ℝ) :
    Integrable (fun p => bilW J p ^ 2) (jointAY ι d) := by
  refine Integrable.mono' ((integrable_quadQ J).mul_prod integrable_ySq)
    ((measurable_bilW J).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact bilW_sq_le J p

theorem integrable_bilW_four (J : ι → Fin d → ℝ) :
    Integrable (fun p => (bilW J p ^ 2) ^ 2) (jointAY ι d) := by
  refine Integrable.mono' ((integrable_quadQ_sq J).mul_prod integrable_ySq_sq)
    (((measurable_bilW J).pow_const 2).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) (bilW_sq_le J p) 2

theorem integral_bilW_sq (J : ι → Fin d → ℝ) :
    ∫ p, bilW J p ^ 2 ∂(jointAY ι d) = frobSq J := by
  rw [jointAY, integral_prod _ (integrable_bilW_sq J)]
  simp_rw [bilW, gaussVec_eq_gaussOn, integral_dot_sq]
  exact integral_quadQ J

theorem integral_bilW_four_le (J : ι → Fin d → ℝ) :
    ∫ p, (bilW J p ^ 2) ^ 2 ∂(jointAY ι d) ≤ 9 * frobSq J ^ 2 := by
  rw [jointAY, integral_prod _ (integrable_bilW_four J)]
  have h : ∀ a : ι → ℝ, ∫ y, (bilW J (a, y) ^ 2) ^ 2 ∂(gaussVec d) = 3 * quadQ J a ^ 2 := by
    intro a
    simp_rw [← pow_mul, bilW, gaussVec_eq_gaussOn]
    rw [integral_dot_four]; rfl
  simp_rw [h]
  rw [integral_const_mul]
  linarith [integral_quadQ_sq_le J]

/-- Paley--Zygmund for `W²`: if `J ≠ 0` then `P(θ²‖J‖² < W²) ≥ (1-θ²)²/9`. -/
theorem bilW_anticoncentration (J : ι → Fin d → ℝ) (hJ : 0 < frobSq J) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (1 - θ ^ 2) ^ 2 / 9 ≤ (jointAY ι d).real {p | θ ^ 2 * frobSq J < bilW J p ^ 2} := by
  have hpz := paley_zygmund (μ := jointAY ι d) (V := fun p => bilW J p ^ 2)
    (fun p => sq_nonneg _) ((measurable_bilW J).pow_const 2) (integrable_bilW_sq J)
    (integrable_bilW_four J) (t := θ ^ 2 * frobSq J) (by positivity)
    (by
      rw [integral_bilW_sq]
      have : θ ^ 2 < 1 := by nlinarith
      nlinarith)
  rw [integral_bilW_sq] at hpz
  have h4 := integral_bilW_four_le J
  set P := (jointAY ι d).real {p | θ ^ 2 * frobSq J < bilW J p ^ 2}
  have hP0 : 0 ≤ P := measureReal_nonneg
  have key : ((1 - θ ^ 2) * frobSq J) ^ 2 ≤ 9 * frobSq J ^ 2 * P := by
    calc ((1 - θ ^ 2) * frobSq J) ^ 2 = (frobSq J - θ ^ 2 * frobSq J) ^ 2 := by ring
      _ ≤ _ := hpz
      _ ≤ 9 * frobSq J ^ 2 * P := mul_le_mul_of_nonneg_right h4 hP0
  rw [div_le_iff₀ (by norm_num)]
  have hs2 : 0 < frobSq J ^ 2 := by positivity
  nlinarith

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
