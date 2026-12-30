import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Spectral
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.TensorOp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Tensor form of the gadget contraction and the diagonal likelihood expansion. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mean_gadgetKernel_row (s : GadgetInput ι) : mean (fun t => gadgetKernel s t) = 0 := by
  simp [mean, gadgetKernel_rows]

theorem mean_gadgetKernel_col (t : GadgetInput ι) : mean (fun s => gadgetKernel s t) = 0 := by
  simp [mean, gadgetKernel_columns]

/-- Under independent uniform inputs the gadget bit is balanced. -/
theorem gadgetBit_balanced (z : ZMod 2) :
    mean (fun s : GadgetInput ι => mean (fun t => if gadgetBit s t = z then (1 : ℝ) else 0)) =
      1 / 2 := by
  have h (s : GadgetInput ι) :
      mean (fun t => if gadgetBit s t = z then (1 : ℝ) else 0) = 1 / 2 := by
    have hc : (Fintype.card (GadgetInput ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [mean, gadget_fiber_half]
    field_simp
  simp only [h, mean_const]

/-- The gadget norm `λ = 2^{-q/2}`. -/
def gadgetNorm (ι : Type*) [Fintype ι] : ℝ := (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)

theorem gadgetNorm_pos : 0 < gadgetNorm ι := Real.rpow_pos_of_pos two_pos _

theorem gadgetNorm_sq : gadgetNorm ι ^ 2 = (Fintype.card (Word ι) : ℝ)⁻¹ := by
  rw [gadgetNorm, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have h : -(Fintype.card ι : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(Fintype.card ι : ℝ) := by
    push_cast
    ring
  rw [h, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  simp [Word]

/-- The operator acting as the gadget average on the coordinates in `S` and as the identity
elsewhere. -/
def gadgetTensor (S : Finset n) (F : (n → GadgetInput ι) → ℝ) : (n → GadgetInput ι) → ℝ :=
  tensorOp (fun i => if i ∈ S then gadgetKernel else idKernel) F

/-- Kernel of the projection onto functions of the form `sign(a) φ(u)`. -/
def maskProj (s t : GadgetInput ι) : ℝ :=
  if s.1 = t.1 then (Fintype.card (Word ι) : ℝ) * (bitSign s.2 * bitSign t.2) else 0

theorem gadgetKernel_eq (s t : GadgetInput ι) :
    gadgetKernel s t = walsh s.1 t.1 * bitSign s.2 * bitSign t.2 := by
  simp only [gadgetKernel, gadgetBit, walsh, dotProduct, bitSign_add]

theorem bitSign_mul_self (b : ZMod 2) : bitSign b * bitSign b = 1 := by
  rcases bit_cases b with rfl | rfl <;> norm_num [bitSign]

theorem card_gadgetInput_cast :
    (Fintype.card (GadgetInput ι) : ℝ) = 2 * (Fintype.card (Word ι) : ℝ) := by
  simp [GadgetInput, Fintype.card_prod, mul_comm]

theorem card_word_ne : (Fintype.card (Word ι) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem kComp_gadget (s t : GadgetInput ι) :
    kComp gadgetKernel gadgetKernel s t = (Fintype.card (Word ι) : ℝ)⁻¹ * maskProj s t := by
  have hN := card_word_ne (ι := ι)
  have h : (∑ c : GadgetInput ι, gadgetKernel s c * gadgetKernel c t) =
      2 * (bitSign s.2 * bitSign t.2) * ∑ w, walsh w s.1 * walsh w t.1 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sum_binary_field]
    simp only [gadgetKernel_eq, bitSign_zero, bitSign_one, walsh_comm s.1 w]
    ring
  simp only [kComp, mean, h, walsh_orthogonal, card_gadgetInput_cast, maskProj]
  split_ifs
  · field_simp
  · simp

theorem kComp_maskProj : kComp (maskProj (ι := ι)) maskProj = maskProj := by
  funext s t
  have hN := card_word_ne (ι := ι)
  have h : (∑ c : GadgetInput ι, maskProj s c * maskProj c t) =
      2 * (Fintype.card (Word ι) : ℝ) * maskProj s t := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s.1]
    · rw [sum_binary_field]
      simp only [maskProj, ↓reduceIte, bitSign_zero, bitSign_one]
      split_ifs <;> ring
    · intro w _ hw
      simp [maskProj, Ne.symm hw]
    · simp
  simp only [kComp, mean, h, card_gadgetInput_cast]
  field_simp

theorem maskProj_symm (s t : GadgetInput ι) : maskProj s t = maskProj t s := by
  simp only [maskProj, eq_comm (a := s.1), mul_comm (bitSign s.2)]

private def maskTensor (S : Finset n) (F : (n → GadgetInput ι) → ℝ) :
    (n → GadgetInput ι) → ℝ :=
  tensorOp (fun i => if i ∈ S then maskProj else idKernel) F

private theorem gadgetTensor_adjoint (S : Finset n) (F G : (n → GadgetInput ι) → ℝ) :
    l2Inner (gadgetTensor S F) G = l2Inner F (gadgetTensor S G) := by
  unfold gadgetTensor
  rw [tensorOp_adjoint]
  congr 2
  funext i a b
  split_ifs
  · exact gadgetKernel_symm b a
  · exact idKernel_symm b a

private theorem maskTensor_adjoint (S : Finset n) (F G : (n → GadgetInput ι) → ℝ) :
    l2Inner (maskTensor S F) G = l2Inner F (maskTensor S G) := by
  unfold maskTensor
  rw [tensorOp_adjoint]
  congr 2
  funext i a b
  split_ifs
  · exact maskProj_symm b a
  · exact idKernel_symm b a

private theorem maskTensor_idem (S : Finset n) (F : (n → GadgetInput ι) → ℝ) :
    maskTensor S (maskTensor S F) = maskTensor S F := by
  unfold maskTensor
  rw [tensorOp_comp]
  congr 1
  funext i
  split_ifs
  · exact kComp_maskProj
  · exact kComp_id_left _

private theorem gadgetTensor_sq (S : Finset n) (F : (n → GadgetInput ι) → ℝ) :
    gadgetTensor S (gadgetTensor S F) =
      fun u => ((Fintype.card (Word ι) : ℝ)⁻¹) ^ S.card * maskTensor S F u := by
  unfold gadgetTensor maskTensor
  rw [tensorOp_comp]
  funext u
  simp only [tensorOp, ← mean_mul_left]
  congr 1
  funext w
  rw [← mul_assoc]
  congr 1
  have h (i : n) : kComp (if i ∈ S then gadgetKernel else idKernel)
      (if i ∈ S then gadgetKernel else idKernel) (u i) (w i) =
      (if i ∈ S then (Fintype.card (Word ι) : ℝ)⁻¹ else 1) *
        (if i ∈ S then maskProj else idKernel) (u i) (w i) := by
    split_ifs
    · exact kComp_gadget _ _
    · rw [kComp_id_left, one_mul]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

private theorem normSq_maskTensor_le (S : Finset n) (F : (n → GadgetInput ι) → ℝ) :
    l2Inner F (maskTensor S F) ≤ normSq F := by
  have h1 : l2Inner F (maskTensor S F) = normSq (maskTensor S F) := by
    unfold normSq
    rw [maskTensor_adjoint, maskTensor_idem]
  have h2 : normSq (fun u => F u - maskTensor S F u) =
      normSq F - 2 * l2Inner F (maskTensor S F) + normSq (maskTensor S F) := by
    simp only [normSq, l2Inner, ← mean_mul_left, ← mean_sub, ← mean_add]
    congr 1
    funext u
    ring
  have h3 := normSq_nonneg (fun u => F u - maskTensor S F u)
  linarith

theorem normSq_gadgetTensor_le (S : Finset n) (F : (n → GadgetInput ι) → ℝ) :
    normSq (gadgetTensor S F) ≤ (gadgetNorm ι ^ S.card) ^ 2 * normSq F := by
  have h : normSq (gadgetTensor S F) =
      (gadgetNorm ι ^ S.card) ^ 2 * l2Inner F (maskTensor S F) := by
    unfold normSq
    rw [gadgetTensor_adjoint, gadgetTensor_sq, l2Inner_smul_right, ← gadgetNorm_sq,
      pow_right_comm]
  rw [h]
  exact mul_le_mul_of_nonneg_left (normSq_maskTensor_le S F) (by positivity)

/-- Lemma 1(b), upper bound: the tensor operator contracts by `λ^{|S|}`. -/
theorem gadgetTensor_contraction (S : Finset n) (F : (n → GadgetInput ι) → ℝ) :
    l2Norm (gadgetTensor S F) ≤ gadgetNorm ι ^ S.card * l2Norm F := by
  have hp : 0 ≤ gadgetNorm ι ^ S.card := (pow_pos gadgetNorm_pos _).le
  unfold l2Norm
  rw [← Real.sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (normSq_gadgetTensor_le S F)

/-- Lemma 1(b), sharpness: the bound `λ^{|S|}` is attained by a nonzero function. -/
theorem gadgetTensor_contraction_attained (S : Finset n) :
    ∃ F : (n → GadgetInput ι) → ℝ, 0 < l2Norm F ∧
      l2Norm (gadgetTensor S F) = gadgetNorm ι ^ S.card * l2Norm F := by
  obtain ⟨h, hpos, heq⟩ := gadgetAverage_contraction_attained (ι := ι)
  have hc : (0 : ℝ) < Fintype.card (GadgetInput ι) := Nat.cast_pos.mpr Fintype.card_pos
  let φ : n → GadgetInput ι → ℝ := fun i => if i ∈ S then h else fun _ => 1
  have hφ : normSq (fun u : n → GadgetInput ι => ∏ i, φ i (u i)) =
      (mean fun s => h s ^ 2) ^ S.card := by
    simp only [normSq, l2Inner, ← Finset.prod_mul_distrib]
    rw [mean_pi (fun i s => φ i s * φ i s)]
    have hi (i : n) : mean (fun s => φ i s * φ i s) =
        if i ∈ S then mean (fun s => h s ^ 2) else 1 := by
      simp only [φ]
      split_ifs
      · simp only [pow_two]
      · simp only [mul_one, mean_const]
    simp only [hi, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hm : 0 < mean (fun s => h s ^ 2) := div_pos hpos hc
  have havg : mean (fun s => gadgetAverage h s ^ 2) =
      gadgetNorm ι ^ 2 * mean (fun s => h s ^ 2) := by
    rw [gadgetNorm_sq]
    simp only [mean, heq]
    ring
  have hT : normSq (gadgetTensor S (fun u : n → GadgetInput ι => ∏ i, φ i (u i))) =
      (gadgetNorm ι ^ 2 * mean (fun s => h s ^ 2)) ^ S.card := by
    unfold gadgetTensor
    rw [tensorOp_prod]
    simp only [normSq, l2Inner, ← Finset.prod_mul_distrib]
    rw [mean_pi (fun i s =>
      mean (fun c => (if i ∈ S then gadgetKernel else idKernel) s c * φ i c) *
        mean (fun c => (if i ∈ S then gadgetKernel else idKernel) s c * φ i c))]
    have hi (i : n) : mean (fun s =>
        mean (fun c => (if i ∈ S then gadgetKernel else idKernel) s c * φ i c) *
          mean (fun c => (if i ∈ S then gadgetKernel else idKernel) s c * φ i c)) =
        if i ∈ S then gadgetNorm ι ^ 2 * mean (fun s => h s ^ 2) else 1 := by
      simp only [φ]
      split_ifs
      · rw [← havg]
        simp only [pow_two]
        rfl
      · have h1 (s : GadgetInput ι) : mean (fun c => idKernel s c) = 1 := by
          simpa using mean_idKernel_mul s (fun _ => (1 : ℝ))
        simp only [mul_one, h1, mean_const]
    simp only [hi, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  refine ⟨fun u => ∏ i, φ i (u i), ?_, ?_⟩
  · unfold l2Norm
    rw [hφ]
    exact Real.sqrt_pos.mpr (pow_pos hm _)
  · have hp : 0 ≤ gadgetNorm ι ^ S.card := (pow_pos gadgetNorm_pos _).le
    unfold l2Norm
    rw [hT, hφ, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]

/-- Expectation under the null law of two independent uniform tables. -/
def nullMean {Ω : Type*} [Fintype Ω] (φ : (n → Ω) → (n → Ω) → ℝ) : ℝ :=
  mean (fun U => mean (fun W => φ U W))

theorem nullMean_mul {Ω : Type*} [Fintype Ω] (F G : (n → Ω) → ℝ) :
    nullMean (fun U W => F U * G W) = mean F * mean G := by
  simp only [nullMean, mean_mul_left, mean_mul_right]

/-- Only the diagonal Efron--Stein pair on `S` sees the gadget product on `S`. -/
theorem nullMean_gadget_prod (S : Finset n) (F G : (n → GadgetInput ι) → ℝ) :
    nullMean (fun U W => F U * G W * ∏ i ∈ S, gadgetKernel (U i) (W i)) =
      l2Inner (esComp S F) (gadgetTensor S (esComp S G)) := by
  rw [esComp_adjoint]
  unfold gadgetTensor esComp
  rw [tensorOp_comp, tensorOp_comp]
  have hk (i : n) : kComp (kComp (esKernel S i)
      (if i ∈ S then gadgetKernel else idKernel)) (esKernel S i) =
      if i ∈ S then gadgetKernel (ι := ι) else avgKernel := by
    unfold esKernel
    split_ifs
    · rw [kComp_diff_left]
      simp only [mean_gadgetKernel_col, sub_zero]
      rw [kComp_diff_right]
      simp only [mean_gadgetKernel_row, sub_zero]
    · rw [kComp_id_right, kComp_avg_avg]
  simp only [hk, l2Inner, nullMean, tensorOp, ← mean_mul_left]
  congr 1
  funext U
  congr 1
  funext W
  have hp : (∏ i, (if i ∈ S then gadgetKernel else avgKernel) (U i) (W i)) =
      ∏ i ∈ S, gadgetKernel (U i) (W i) := by
    have h (i : n) : (if i ∈ S then gadgetKernel else avgKernel) (U i) (W i) =
        if i ∈ S then gadgetKernel (U i) (W i) else 1 := by
      unfold avgKernel
      split_ifs <;> rfl
    simp only [h, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hp]
  ring

/-- Lemma 1(c): the diagonal likelihood expansion. -/
theorem likelihood_expansion (V : Finset n) (z : ZMod 2) (F G : (n → GadgetInput ι) → ℝ)
    (hF : mean F = 1) (hG : mean G = 1) :
    nullMean (fun U W => F U * G W * plantedLikelihood V U W z) - 1 =
      ∑ S ∈ V.powerset.erase ∅, bitSign z ^ S.card *
        l2Inner (esComp S F) (gadgetTensor S (esComp S G)) := by
  have h1 : nullMean (fun U W => F U * G W * plantedLikelihood V U W z) =
      ∑ S ∈ V.powerset, bitSign z ^ S.card *
        l2Inner (esComp S F) (gadgetTensor S (esComp S G)) := by
    simp only [← nullMean_gadget_prod]
    simp only [nullMean, plantedLikelihood_expand, Finset.mul_sum, mean_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [← mean_mul_left]
    congr 1
    funext U
    congr 1
    funext W
    ring
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset V)]
  have h0 : l2Inner (esComp ∅ F) (gadgetTensor ∅ (esComp ∅ G)) = 1 := by
    rw [← nullMean_gadget_prod]
    simp only [Finset.prod_empty, mul_one, nullMean_mul, hF, hG]
  rw [h0]
  simp

/-- Lemma 1(c), magnitude of each summand. -/
theorem likelihood_term_bound (S : Finset n) (F G : (n → GadgetInput ι) → ℝ) :
    |l2Inner (esComp S F) (gadgetTensor S (esComp S G))| ≤
      gadgetNorm ι ^ S.card * (l2Norm (esComp S F) * l2Norm (esComp S G)) := by
  refine (abs_l2Inner_le _ _).trans ?_
  calc _ ≤ l2Norm (esComp S F) * (gadgetNorm ι ^ S.card * l2Norm (esComp S G)) :=
        mul_le_mul_of_nonneg_left (gadgetTensor_contraction S _) (l2Norm_nonneg _)
    _ = _ := by ring

/-- The bound on the planted correction used in the non-hit estimate. -/
theorem likelihood_abs_bound (V : Finset n) (z : ZMod 2) (F G : (n → GadgetInput ι) → ℝ)
    (hF : mean F = 1) (hG : mean G = 1) :
    |nullMean (fun U W => F U * G W * plantedLikelihood V U W z) - 1| ≤
      ∑ S ∈ V.powerset.erase ∅,
        gadgetNorm ι ^ S.card * (l2Norm (esComp S F) * l2Norm (esComp S G)) := by
  rw [likelihood_expansion V z F G hF hG]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul, abs_pow]
  have hz : |bitSign z| = 1 := by rcases bit_cases z with rfl | rfl <;> norm_num [bitSign]
  rw [hz, one_pow, one_mul]
  exact likelihood_term_bound S F G

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
