import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.SignedScan
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianMoments
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.DyadicWeights
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Lemma 2: Rectangular shift covariance, Hypergeometric overlap MGF, tensor moment bounds
`b_j ≤ C_b M j w_j` (with `C_b = 4 * 6^{1/4} * e^{-3/4} < 3`), and tensor contraction RMS. -/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-! ### Parameters and constants -/

/-- Logarithmic sparsity parameter `A = ln(p / k^2)`. -/
def paramA (p k : ℕ) : ℝ := Real.log ((p : ℝ) / (k : ℝ) ^ 2)

/-- Effective SNR parameter `m = k^2 / (n λ^2)`. -/
def paramSmallM (n k : ℕ) (lam : ℝ) : ℝ := (k : ℝ) ^ 2 / ((n : ℝ) * lam ^ 2)

/-- Fundamental perturbation scale `M = (m A^3)^{-1/4} = (n λ^2 / (k^2 A^3))^{1/4}`. -/
def paramM (n p k : ℕ) (lam : ℝ) : ℝ :=
  ((n : ℝ) * lam ^ 2 / ((k : ℝ) ^ 2 * (paramA p k) ^ 3)) ^ (1 / 4 : ℝ)

/-- Explicit tensor-moment constant `C_b = 4 · 6^{1/4} · e^{-3/4} < 3`. -/
def Cb : ℝ := 4 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ))

theorem paramA_pos {p k : ℕ} (hk : 1 ≤ k) (hkp : k ^ 2 < p) : 0 < paramA p k := by
  unfold paramA
  apply Real.log_pos
  rw [one_lt_div (by positivity)]
  exact_mod_cast hkp

theorem paramM_pos {n p k : ℕ} {lam : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkp : k ^ 2 < p)
    (hlam : 0 < lam) : 0 < paramM n p k lam := by
  unfold paramM
  have hA := paramA_pos hk hkp
  exact rpow_pos_of_pos (by positivity) _

theorem paramM_eq_inv_quarter {n p k : ℕ} {lam : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkp : k ^ 2 < p)
    (hlam : 0 < lam) :
    paramM n p k lam = (paramSmallM n k lam * (paramA p k) ^ 3) ^ (-(1 / 4 : ℝ)) := by
  have hA := paramA_pos hk hkp
  have hpos : 0 < paramSmallM n k lam * (paramA p k) ^ 3 := by unfold paramSmallM; positivity
  rw [rpow_neg hpos.le, ← inv_rpow hpos.le]
  unfold paramM paramSmallM
  congr 1
  field_simp

theorem Cb_pos : 0 < Cb := by
  unfold Cb
  positivity

theorem Cb_lt_296 : Cb < 2.96 := by
  have hexp3 : (20.06 : ℝ) < Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 10
    have hsum : (20.06 : ℝ) < ∑ i ∈ Finset.range 10, (3 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hpow : Cb ^ 4 < (2.96 : ℝ) ^ 4 := by
    have h6 : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 6 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have he : (Real.exp (-(3 / 4 : ℝ))) ^ 4 = (Real.exp 3)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have : ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -3 := by norm_num
      rw [this, Real.exp_neg]
    calc Cb ^ 4 = 4 ^ 4 * ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (Real.exp (-(3 / 4 : ℝ))) ^ 4 := by
            unfold Cb; ring
      _ = 1536 * (Real.exp 3)⁻¹ := by rw [h6, he]; norm_num
      _ < (2.96 : ℝ) ^ 4 := by
            rw [mul_inv_lt_iff₀ (Real.exp_pos 3)]
            nlinarith
  by_contra h
  push_neg at h
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.96) h 4
  linarith

theorem Cb_lt_three : Cb < 3 := lt_trans Cb_lt_296 (by norm_num)

/-! ### Uniform spike measure and rectangular shift -/

theorem spikeIndex_nonempty {p k : ℕ} (hkp : k ≤ p) : Nonempty (SpikeIndex p k) := by
  have hcard : 0 < Fintype.card (SpikeIndex p k) := by
    rw [spikeIndex_card]
    exact Nat.mul_pos (pow_pos (by norm_num) k) (Nat.choose_pos hkp)
  exact Fintype.card_pos_iff.mp hcard

/-- Uniform probability measure on `SpikeIndex p k`. -/
def uniformSpike (p k : ℕ) (_hkp : k ≤ p) : Measure (SpikeIndex p k) :=
  ((Fintype.card (SpikeIndex p k) : ℝ≥0∞)⁻¹) • Measure.count

instance (p k : ℕ) (hkp : k ≤ p) : IsProbabilityMeasure (uniformSpike p k hkp) := by
  constructor
  unfold uniformSpike
  have hpos : 0 < Fintype.card (SpikeIndex p k) := by
    rw [spikeIndex_card]
    exact Nat.mul_pos (pow_pos (by norm_num) k) (Nat.choose_pos hkp)
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)

theorem integral_uniformSpike {p k : ℕ} (hkp : k ≤ p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : SpikeIndex p k → E) :
    ∫ v, f v ∂(uniformSpike p k hkp) =
      ((Fintype.card (SpikeIndex p k) : ℝ)⁻¹) • ∑ v : SpikeIndex p k, f v := by
  unfold uniformSpike
  rw [integral_smul_measure, integral_fintype Integrable.of_finite]
  simp only [Measure.real, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun v _ => by simp

/-- Joint prior law of `(g, v) ~ N(0, I_n) ⊗ π_{p, k}`. -/
def shiftLaw (n p k : ℕ) (hkp : k ≤ p) : Measure ((Fin n → ℝ) × SpikeIndex p k) :=
  (gaussVec n).prod (uniformSpike p k hkp)

instance (n p k : ℕ) (hkp : k ≤ p) : IsProbabilityMeasure (shiftLaw n p k hkp) := by
  unfold shiftLaw; infer_instance

/-- The rank-one Gaussian shift `S = √λ · g vᵀ` flattened to `Fin n × Fin p → ℝ`. -/
def shiftMat {n p k : ℕ} (lam : ℝ) (g : Fin n → ℝ) (v : SpikeIndex p k) : Fin n × Fin p → ℝ :=
  fun ia => Real.sqrt lam * g ia.1 * spikeVector v ia.2

/-! ### Part 1: Isotropic shift covariance -/

private theorem gaussReal_std_mean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
  simp

private theorem gaussReal_std_sq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [gaussReal_std_mean] using h

private theorem gaussVec_cov (n : ℕ) (i i' : Fin n) :
    ∫ g : Fin n → ℝ, g i * g i' ∂(gaussVec n) = if i = i' then 1 else 0 := by
  have hint : ∀ k : Fin n, Integrable (fun x : ℝ => x) (gaussianReal 0 1) := fun _ =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte, ← sq]
    have hmap : (gaussVec n).map (fun g : Fin n → ℝ => g i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
    have heq : ∫ g : Fin n → ℝ, (g i) ^ 2 ∂(gaussVec n) =
        ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hmap]
      exact (integral_map (μ := gaussVec n) (φ := fun g : Fin n → ℝ => g i)
        (f := fun x : ℝ => x ^ 2)
        (continuous_apply i).measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    exact heq.trans gaussReal_std_sq
  · simp only [h, ↓reduceIte]
    have hind : IndepFun (fun g : Fin n → ℝ => g i) (fun g : Fin n → ℝ => g i') (gaussVec n) :=
      (iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ x => x)
        (fun _ => measurable_id.aemeasurable)).indepFun h
    have hi : Integrable (fun g : Fin n → ℝ => g i) (gaussVec n) :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).integrable_comp_of_integrable
        (hint i)
    have hi' : Integrable (fun g : Fin n → ℝ => g i') (gaussVec n) :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i').integrable_comp_of_integrable
        (hint i')
    rw [hind.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable hi'.aestronglyMeasurable]
    have h0 : ∫ g : Fin n → ℝ, g i ∂(gaussVec n) = 0 := by
      have hmap : (gaussVec n).map (fun g : Fin n → ℝ => g i) = gaussianReal 0 1 :=
        (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
      have heq : ∫ g : Fin n → ℝ, g i ∂(gaussVec n) =
          ∫ x : ℝ, x ∂(gaussianReal 0 1) := by
        rw [← hmap]
        exact (integral_map (μ := gaussVec n) (φ := fun g : Fin n → ℝ => g i)
          (f := fun x : ℝ => x)
          (continuous_apply i).measurable.aemeasurable
          continuous_id.aestronglyMeasurable).symm
      exact heq.trans gaussReal_std_mean
    rw [h0, zero_mul]

private theorem spikeVector_cov {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (a a' : Fin p) :
    ∫ v, spikeVector v a * spikeVector v a' ∂(uniformSpike p k hkp) =
      if a = a' then (p : ℝ)⁻¹ else 0 := by
  rw [integral_uniformSpike hkp, smul_eq_mul]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
  have hppos : (0 : ℝ) < p := by exact_mod_cast ((zero_lt_one.trans_le hk).trans_le hkp)
  by_cases haa' : a = a'
  · subst haa'
    simp only [↓reduceIte]
    have hsq : ∀ v : SpikeIndex p k,
        spikeVector v a * spikeVector v a = if a ∈ v.1.val then (k : ℝ)⁻¹ else 0 := by
      intro v
      by_cases ha : a ∈ v.1.val
      · simp only [spikeVector, PiLp.toLp_apply, dite_eq_left ha, ite_eq_left ha]
        have hsqrt : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
        have h1 : ∀ b : Bool,
            ((if b = true then (-1 : ℝ) else 1) / Real.sqrt k) *
              ((if b = true then (-1 : ℝ) else 1) / Real.sqrt k) = (k : ℝ)⁻¹ := fun b => by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            rw [div_mul_div_comm, hsqrt] <;> norm_num
        exact h1 _
      · simp [spikeVector, ha]
    simp_rw [hsq]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ S : ↥(spikeSupports p k),
        ∑ σ : Fin k → Bool, (if a ∈ S.val then (k : ℝ)⁻¹ else 0) =
          if a ∈ S.val then (2 : ℝ) ^ k * (k : ℝ)⁻¹ else 0 := by
      intro S
      split_ifs <;> simp [Fintype.card_pi]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter (fun S : ↥(spikeSupports p k) => a ∈ S.val)).card =
        (p - 1).choose (k - 1) := by
      have h1 : (Finset.univ.filter (fun S : ↥(spikeSupports p k) => a ∈ S.val)).card =
          ((spikeSupports p k).filter (fun S : Finset (Fin p) => a ∈ S)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Finset.sum_coe_sort (spikeSupports p k) (fun S => if a ∈ S then 1 else 0)
      rw [h1]
      have hbij : ((spikeSupports p k).filter (fun S : Finset (Fin p) => a ∈ S)).card =
          ((Finset.univ.erase a).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun S _ => S.erase a) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, spikeSupports, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hS ⊢
          refine ⟨Finset.erase_subset_erase a (Finset.subset_univ S), ?_⟩
          rw [Finset.card_erase_of_mem hS.2, hS.1]
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
        · intro T hT
          simp only [Finset.mem_powersetCard] at hT
          have haT : a ∉ T := fun h => (Finset.notMem_erase a Finset.univ) (hT.1 h)
          refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
          simp only [Finset.mem_filter, spikeSupports, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, Finset.mem_insert, true_or, and_true]
          rw [Finset.card_insert_of_notMem haT, hT.2, Nat.sub_add_cancel hk]
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin]
    rw [hcnt, spikeIndex_card]
    have hchoose : p * (p - 1).choose (k - 1) = k * p.choose k := by
      have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel (hk.trans hkp), Nat.sub_add_cancel hk] at this
      linarith
    have hchooseR : (p : ℝ) * ((p - 1).choose (k - 1) : ℝ) = (k : ℝ) * (p.choose k : ℝ) := by
      exact_mod_cast hchoose
    have hpc : (p.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkp).ne'
    push_cast
    field_simp [hpc, hkpos.ne', hppos.ne']
    linarith
  · simp only [haa', ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hzero : ∀ S : ↥(spikeSupports p k),
        ∑ σ : Fin k → Bool, spikeVector (S, σ) a * spikeVector (S, σ) a' = 0 := by
      intro S
      by_cases ha : a ∈ S.val
      · by_cases ha' : a' ∈ S.val
        · let eS : ↥S.val ≃ Fin k := Fintype.equivFinOfCardEq
            (by rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp S.property).2)
          let idxA : Fin k := eS ⟨a, ha⟩
          let flip : (Fin k → Bool) → (Fin k → Bool) :=
            fun σ j => if j = idxA then !σ j else σ j
          have hinv : Function.Involutive flip := by
            intro σ; ext j; dsimp only [flip]; split_ifs <;> simp
          have hneg : ∀ σ : Fin k → Bool,
              spikeVector (S, flip σ) a * spikeVector (S, flip σ) a' =
                -(spikeVector (S, σ) a * spikeVector (S, σ) a') := by
            intro σ
            have hne : eS ⟨a', ha'⟩ ≠ idxA := by
              intro heq
              exact haa' (congrArg Subtype.val (eS.injective heq)).symm
            simp only [spikeVector, PiLp.toLp_apply, dite_eq_left ha, dite_eq_left ha']
            change (if flip σ idxA then (-1 : ℝ) else 1) / Real.sqrt k *
                ((if flip σ (eS ⟨a', ha'⟩) then (-1 : ℝ) else 1) / Real.sqrt k) =
              -((if σ idxA then (-1 : ℝ) else 1) / Real.sqrt k *
                ((if σ (eS ⟨a', ha'⟩) then (-1 : ℝ) else 1) / Real.sqrt k))
            simp only [flip, ↓reduceIte, ite_eq_right hne]
            cases σ idxA <;> simp <;> ring
          have hsum : ∑ σ : Fin k → Bool, spikeVector (S, σ) a * spikeVector (S, σ) a' =
              ∑ σ : Fin k → Bool, spikeVector (S, flip σ) a * spikeVector (S, flip σ) a' := by
            exact (Equiv.sum_comp hinv.toPerm _).symm
          simp_rw [hneg, Finset.sum_neg_distrib] at hsum
          linarith
        · exact Finset.sum_eq_zero fun σ _ => by simp [spikeVector, ha']
      · exact Finset.sum_eq_zero fun σ _ => by simp [spikeVector, ha]
    simp [hzero]

/-- Lemma 2(1a): `Cov(S) = (λ/p) I_{np}`. -/
theorem shift_cov {n p k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hkp : k ≤ p) (hlam : 0 ≤ lam)
    (ia ia' : Fin n × Fin p) :
    ∫ gv, shiftMat lam gv.1 gv.2 ia * shiftMat lam gv.1 gv.2 ia' ∂(shiftLaw n p k hkp) =
      if ia = ia' then lam / p else 0 := by
  unfold shiftLaw shiftMat
  have hfactor : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
      (Real.sqrt lam * gv.1 ia.1 * spikeVector gv.2 ia.2) *
        (Real.sqrt lam * gv.1 ia'.1 * spikeVector gv.2 ia'.2) =
      lam * ((gv.1 ia.1 * gv.1 ia'.1) * (spikeVector gv.2 ia.2 * spikeVector gv.2 ia'.2)) := by
    intro gv
    have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
    calc _ = (Real.sqrt lam * Real.sqrt lam) *
              ((gv.1 ia.1 * gv.1 ia'.1) * (spikeVector gv.2 ia.2 * spikeVector gv.2 ia'.2)) := by ring
      _ = _ := by rw [hsq]
  simp_rw [hfactor]
  rw [integral_const_mul,
    integral_prod_mul (f := fun g : Fin n → ℝ => g ia.1 * g ia'.1)
      (g := fun v : SpikeIndex p k => spikeVector v ia.2 * spikeVector v ia'.2),
    gaussVec_cov, spikeVector_cov hk hkp]
  rcases ia with ⟨i, a⟩
  rcases ia' with ⟨i', a'⟩
  by_cases hi : i = i' <;> by_cases ha : a = a' <;> simp [hi, ha, div_eq_mul_inv]

/-- A linear map `P : (α → ℝ) →ₗ[ℝ] (β → ℝ)` is a Euclidean contraction if `‖P x‖₂² ≤ ‖x‖₂²`. -/
def IsLinearContraction {α β : Type*} [Fintype α] [Fintype β]
    (P : (α → ℝ) →ₗ[ℝ] (β → ℝ)) : Prop :=
  ∀ x : α → ℝ, ∑ b : β, (P x b) ^ 2 ≤ ∑ a : α, (x a) ^ 2

private theorem adjoint_sq_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {P : (α → ℝ) →ₗ[ℝ] (β → ℝ)} (hP : IsLinearContraction P) (u : β → ℝ) :
    ∑ a : α, (∑ b : β, u b * P (Pi.single a 1) b) ^ 2 ≤ ∑ b : β, (u b) ^ 2 := by
  set c : α → ℝ := fun a => ∑ b : β, u b * P (Pi.single a 1) b
  have hcc : ∑ a : α, (c a) ^ 2 = ∑ b : β, u b * P c b := by
    have hPc : ∀ b : β, P c b = ∑ a : α, c a * P (Pi.single a 1) b := by
      intro b
      have hc : c = ∑ a : α, c a • Pi.single a (1 : ℝ) := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hc]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hPc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, mul_comm (c a)]
    change (∑ b : β, u b * P (Pi.single a 1) b) * c a = ∑ x : β, u x * (c a * P (Pi.single a 1) x)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hcs : (∑ b : β, u b * P c b) ^ 2 ≤ (∑ b : β, (u b) ^ 2) * (∑ b : β, (P c b) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (P c)
  have hle : (∑ a : α, (c a) ^ 2) ^ 2 ≤ (∑ b : β, (u b) ^ 2) * (∑ a : α, (c a) ^ 2) := by
    calc (∑ a : α, (c a) ^ 2) ^ 2 = (∑ b : β, u b * P c b) ^ 2 := by rw [hcc]
      _ ≤ (∑ b : β, (u b) ^ 2) * (∑ b : β, (P c b) ^ 2) := hcs
      _ ≤ (∑ b : β, (u b) ^ 2) * (∑ a : α, (c a) ^ 2) :=
          mul_le_mul_of_nonneg_left (hP c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases h0 : ∑ a : α, (c a) ^ 2 = 0
  · rw [h0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hpos : 0 < ∑ a : α, (c a) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    nlinarith

private theorem integrable_gaussVec_mul (n : ℕ) (i i' : Fin n) :
    Integrable (fun g : Fin n → ℝ => g i * g i') (gaussVec n) := by
  have hmem : ∀ k : Fin n, MemLp (fun g : Fin n → ℝ => g k) 2 (gaussVec n) := by
    intro k
    have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)).comp_measurePreserving hmp
  exact (hmem i).integrable_mul (hmem i')

/-- Lemma 2(1b): `Cov(P S) ⪯ (λ/p) I_N` for every linear contraction `P`. -/
theorem shift_cov_contraction {n p k N : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hkp : k ≤ p) (hlam : 0 ≤ lam)
    (P : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (hP : IsLinearContraction P) (u : Fin N → ℝ) :
    ∫ gv, (∑ b : Fin N, u b * P (shiftMat lam gv.1 gv.2) b) ^ 2 ∂(shiftLaw n p k hkp) ≤
      (lam / p) * ∑ b : Fin N, (u b) ^ 2 := by
  classical
  set c : Fin n × Fin p → ℝ := fun ia => ∑ b : Fin N, u b * P (Pi.single ia 1) b
  have hlin : ∀ x : Fin n × Fin p → ℝ,
      ∑ b : Fin N, u b * P x b = ∑ ia : Fin n × Fin p, c ia * x ia := by
    intro x
    have hx : x = ∑ ia : Fin n × Fin p, x ia • Pi.single ia (1 : ℝ) := by
      ext ia'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs =>
      arg 2; ext b; rw [hx, map_sum, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hlin]
  have hsq : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
      (∑ ia, c ia * shiftMat lam gv.1 gv.2 ia) ^ 2 =
        ∑ ia, ∑ ia', (c ia * c ia') * (shiftMat lam gv.1 gv.2 ia * shiftMat lam gv.1 gv.2 ia') := by
    intro gv
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ia' _ => by ring
  simp_rw [hsq]
  have hint : ∀ ia ia' : Fin n × Fin p,
      Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        (c ia * c ia') * (shiftMat lam gv.1 gv.2 ia * shiftMat lam gv.1 gv.2 ia'))
        (shiftLaw n p k hkp) := by
    intro ia ia'
    refine Integrable.const_mul ?_ _
    have hfactor : (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        shiftMat lam gv.1 gv.2 ia * shiftMat lam gv.1 gv.2 ia') =
        fun gv => (lam * (gv.1 ia.1 * gv.1 ia'.1)) * (spikeVector gv.2 ia.2 * spikeVector gv.2 ia'.2) := by
      ext gv; unfold shiftMat
      have hsq' : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
      calc _ = (Real.sqrt lam * Real.sqrt lam) *
                (gv.1 ia.1 * gv.1 ia'.1) * (spikeVector gv.2 ia.2 * spikeVector gv.2 ia'.2) := by ring
        _ = _ := by rw [hsq']
    rw [hfactor]
    have hfin : Integrable (fun v : SpikeIndex p k => spikeVector v ia.2 * spikeVector v ia'.2)
        (uniformSpike p k hkp) := Integrable.of_finite
    exact ((integrable_gaussVec_mul n ia.1 ia'.1).const_mul lam).mul_prod hfin
  rw [integral_finsetSum _ (fun ia _ => integrable_finsetSum _ (fun ia' _ => hint ia ia'))]
  have hterm : ∀ ia : Fin n × Fin p,
      ∫ gv, ∑ ia', (c ia * c ia') * (shiftMat lam gv.1 gv.2 ia * shiftMat lam gv.1 gv.2 ia')
        ∂(shiftLaw n p k hkp) = (lam / p) * (c ia) ^ 2 := by
    intro ia
    rw [integral_finsetSum _ (fun ia' _ => hint ia ia')]
    simp_rw [integral_const_mul, shift_cov hk hkp hlam, mul_ite, mul_zero, Finset.sum_ite_eq]
    simp; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (adjoint_sq_le hP u) (by positivity)

/-! ### Gaussian Stein identity and `E[(g · g')^{2j}] ≤ (6 n j)^j` -/

private theorem integrable_poly_gaussianReal (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) (m : ℝ≥0)
  by_cases hm : m = 0
  · subst hm; simp
  · have h1 : Integrable (fun x : ℝ => ‖x‖ ^ m) (gaussianReal 0 1) := by
      have := hmem.integrable_norm_rpow (by exact_mod_cast hm) ENNReal.coe_ne_top
      simpa [Real.rpow_natCast] using this
    exact h1.mono' (measurable_id.pow_const m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [Real.norm_eq_abs, abs_pow])

private theorem integrable_mul_gaussianPDFReal_iff {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun x => f x * gaussianPDFReal 0 1 x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _),
    smul_eq_mul, mul_comm]

private theorem integral_gaussianReal_std_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal 0 1) =
      ∫ x, f x * gaussianPDFReal 0 1 x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  congr 1; ext x; rw [smul_eq_mul, mul_comm]

/-- Stein's identity for a polynomial-growth `C^1` function against `N(0, 1)`:
`∫ x * P(x) dN(0,1) = ∫ P'(x) dN(0,1)`, proved here for `P(x) = x^m * (x^2 + c)^j`. -/
private theorem gaussian_stein_pow_sq_add (c : ℝ) (m j : ℕ) :
    ∫ x : ℝ, x * (x ^ m * (x ^ 2 + c) ^ j) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, ((m : ℝ) * x ^ (m - 1) * (x ^ 2 + c) ^ j +
        2 * (j : ℝ) * x ^ (m + 1) * (x ^ 2 + c) ^ (j - 1)) ∂(gaussianReal 0 1) := by
  let P : ℝ → ℝ := fun x => x ^ m * (x ^ 2 + c) ^ j
  let P' : ℝ → ℝ := fun x =>
    (m : ℝ) * x ^ (m - 1) * (x ^ 2 + c) ^ j +
      2 * (j : ℝ) * x ^ (m + 1) * (x ^ 2 + c) ^ (j - 1)
  have hderivP : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + c) ^ j)
        ((j : ℝ) * (x ^ 2 + c) ^ (j - 1) * (2 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const c
      exact (hasDerivAt_pow j (x ^ 2 + c)).comp x ha
    convert h1.mul h2 using 1
    simp only [P']
    ring
  have hderivG : ∀ x : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    intro x
    unfold gaussianPDFReal
    have h1 : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
      have ha : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        convert ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ) using 1
        ring
      convert ha using 1
      ext t; simp
    have h2 := h1.exp.const_mul ((Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹)
    convert h2 using 1
    ring
  have hF : ∀ x : ℝ, HasDerivAt (fun t => P t * gaussianPDFReal 0 1 t)
      ((P' x - x * P x) * gaussianPDFReal 0 1 x) x := by
    intro x
    convert (hderivP x).mul (hderivG x) using 1
    ring
  -- `P(x) * gaussianPDFReal 0 1 x → 0` as `x → ±∞`
  have htend_top : Tendsto (fun x => P x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, 1 ≤ x → |P x| ≤ (1 + |c|) ^ j * x ^ (m + 2 * j) := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith
      have h1 : |x ^ 2 + c| ≤ (1 + |c|) * x ^ 2 := by
        have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
        calc |x ^ 2 + c| ≤ |x ^ 2| + |c| := abs_add_le _ _
          _ = x ^ 2 + |c| := by rw [abs_of_nonneg (sq_nonneg x)]
          _ ≤ x ^ 2 + |c| * x ^ 2 := by nlinarith [abs_nonneg c]
          _ = (1 + |c|) * x ^ 2 := by ring
      calc |P x| = |x| ^ m * |x ^ 2 + c| ^ j := by simp [P, abs_mul, abs_pow]
        _ ≤ x ^ m * ((1 + |c|) * x ^ 2) ^ j := by
              rw [abs_of_nonneg hx0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 j) (pow_nonneg hx0 m)
        _ = (1 + |c|) ^ j * x ^ (m + 2 * j) := by rw [mul_pow, ← pow_mul, pow_add]; ring
    have hlim : Tendsto (fun x : ℝ => (1 + |c|) ^ j * (Real.sqrt (2 * Real.pi))⁻¹ *
        (x ^ (m + 2 * j) * Real.exp (-(x ^ 2 / 2)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (m + 2 * j) * Real.exp (-x)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 2 * j)
      have hsq : Tendsto (fun x : ℝ => x ^ (m + 2 * j) * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      simpa using hsq.const_mul ((1 + |c|) ^ j * (Real.sqrt (2 * Real.pi))⁻¹)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    rw [hpdf]
    calc |P x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        ≤ ((1 + |c|) ^ j * x ^ (m + 2 * j)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right (hbound x hx) (by positivity)
      _ = _ := by ring
  have htend_bot : Tendsto (fun x => P x * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
    have hneg : ∀ x : ℝ, |P (-x) * gaussianPDFReal 0 1 (-x)| = |P x * gaussianPDFReal 0 1 x| := by
      intro x
      have hpdf : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
        unfold gaussianPDFReal; simp
      rw [hpdf, abs_mul, abs_mul]
      congr 1
      simp [P, abs_mul, abs_pow]
    have h0 : Tendsto (fun x => |P (-x) * gaussianPDFReal 0 1 (-x)|) atBot (𝓝 0) := by
      have := (htend_top.abs).comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using this
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs, hneg] using h0
  -- Integrability of `(P' x - x * P x) * gaussianPDFReal 0 1 x`
  have hint_pow : ∀ a b : ℕ, Integrable (fun x : ℝ => x ^ a * (x ^ 2 + c) ^ b) (gaussianReal 0 1) := by
    intro a b
    have hexp : ∀ x : ℝ, x ^ a * (x ^ 2 + c) ^ b =
        ∑ r ∈ Finset.range (b + 1), ((b.choose r : ℝ) * c ^ (b - r)) * x ^ (a + 2 * r) := by
      intro x
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_mul, pow_add]; ring
    simp_rw [hexp]
    exact integrable_finsetSum _ fun r _ => (integrable_poly_gaussianReal _).const_mul _
  have hint1 : Integrable (fun x => x * P x) (gaussianReal 0 1) := by
    have : (fun x => x * P x) = fun x => x ^ (m + 1) * (x ^ 2 + c) ^ j := by
      ext x; simp only [P, pow_succ]; ring
    rw [this]; exact hint_pow (m + 1) j
  have hint2 : Integrable P' (gaussianReal 0 1) := by
    have hP' : P' = (fun x => (m : ℝ) * (x ^ (m - 1) * (x ^ 2 + c) ^ j)) +
        (fun x => (2 * (j : ℝ)) * (x ^ (m + 1) * (x ^ 2 + c) ^ (j - 1))) := by
      ext x; simp only [P', Pi.add_apply]; ring
    rw [hP']
    exact ((hint_pow (m - 1) j).const_mul (m : ℝ)).add
      ((hint_pow (m + 1) (j - 1)).const_mul (2 * (j : ℝ)))
  have hint_diff : Integrable (fun x => (P' x - x * P x) * gaussianPDFReal 0 1 x) :=
    integrable_mul_gaussianPDFReal_iff.mp (hint2.sub hint1)
  have hzero := integral_of_hasDerivAt_of_tendsto hF hint_diff htend_bot htend_top
  rw [sub_self] at hzero
  rw [integral_gaussianReal_std_eq, integral_gaussianReal_std_eq]
  have h1 : Integrable (fun x => P' x * gaussianPDFReal 0 1 x) :=
    integrable_mul_gaussianPDFReal_iff.mp hint2
  have h2 : Integrable (fun x => (x * P x) * gaussianPDFReal 0 1 x) :=
    integrable_mul_gaussianPDFReal_iff.mp hint1
  have hsub : ∫ x, (P' x - x * P x) * gaussianPDFReal 0 1 x =
      (∫ x, P' x * gaussianPDFReal 0 1 x) - ∫ x, (x * P x) * gaussianPDFReal 0 1 x := by
    simp_rw [sub_mul]; exact integral_sub h1 h2
  linarith

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := hfg a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h4 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul h2 h4 h3 (h1.trans h2)

private theorem integrable_sum_sm {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_sm {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_sm s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem continuous_sum_sm {ι : Type*} {α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Even moments of `N(0, 1)`: `∫ x^(2j) dN(0,1) ≤ (2j)^j`. -/
private theorem gaussianReal_std_even_moment_le (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) ∂(gaussianReal 0 1) ≤ (2 * (j : ℝ)) ^ j := by
  have hexact : ∀ k : ℕ, ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) =
      ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstein := gaussian_stein_pow_sq_add 0 (2 * k + 1) 0
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero,
        Nat.add_sub_cancel] at hstein
      have hpow : (fun x : ℝ => x * x ^ (2 * k + 1)) = fun x => x ^ (2 * (k + 1)) := by
        ext x; ring
      have hconst : (fun x : ℝ => ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k) +
          2 * 0 * x ^ (2 * k + 1 + 1) * (x ^ 2) ^ (0 - 1)) =
          fun x => ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k) := by ext x; ring
      rw [hpow, hconst] at hstein
      rw [hstein, integral_const_mul, ih, Finset.prod_range_succ, mul_comm]
      push_cast; ring
  rw [hexact j]
  calc ∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)
      ≤ ∏ _i ∈ Finset.range j, (2 * (j : ℝ)) := by
        refine prod_le_prod_nonneg _ _ _ (fun i _ => by positivity) (fun i hi => ?_)
        have hi' : i + 1 ≤ j := Finset.mem_range.mp hi
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi'
        linarith
    _ = (2 * (j : ℝ)) ^ j := by simp

/-- Even moments of `N(0, v)`: `∫ x^(2j) dN(0, v) ≤ (2j)^j * v^j`. -/
theorem gaussianReal_even_moment_le (v : ℝ≥0) (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) ∂(gaussianReal 0 v) ≤ (2 * (j : ℝ)) ^ j * (v : ℝ) ^ j := by
  have hlaw : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => Real.sqrt (v : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  rw [hlaw, integral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ x : ℝ, (Real.sqrt (v : ℝ) * x) ^ (2 * j) = (v : ℝ) ^ j * x ^ (2 * j) := fun x => by
    rw [mul_pow, pow_mul, Real.sq_sqrt v.coe_nonneg]
  simp_rw [hpt]
  rw [integral_const_mul, mul_comm ((v : ℝ) ^ j)]
  exact mul_le_mul_of_nonneg_right (gaussianReal_std_even_moment_le j) (by positivity)

private theorem integrable_sq_sum_pow (n j : ℕ) :
    Integrable (fun g : Fin n → ℝ => (∑ i : Fin n, g i ^ 2) ^ j) (gaussVec n) := by
  induction j with
  | zero => simp
  | succ j _ =>
    have hle : ∀ g : Fin n → ℝ,
        (∑ i : Fin n, g i ^ 2) ^ (j + 1) ≤
          (n : ℝ) ^ j * ∑ i : Fin n, (g i ^ 2) ^ (j + 1) := by
      intro g
      by_cases hn : n = 0
      · subst hn; simp
      · have hconv := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin n))
          (fun i => g i ^ 2)
          (show (1 : ℝ) ≤ (j + 1 : ℕ) by exact_mod_cast Nat.succ_pos j)
        have habs : ∀ i : Fin n, |g i ^ 2| = g i ^ 2 := fun i => abs_of_nonneg (sq_nonneg (g i))
        simp_rw [habs] at hconv
        simp only [Real.rpow_natCast, Finset.card_univ, Fintype.card_fin] at hconv
        have hexp : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℕ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast] at hconv
        exact hconv
    have hint_rhs : Integrable (fun g : Fin n → ℝ =>
        (n : ℝ) ^ j * ∑ i : Fin n, (g i ^ 2) ^ (j + 1)) (gaussVec n) := by
      refine Integrable.const_mul (integrable_sum_sm Finset.univ
        (fun i (g : Fin n → ℝ) => (g i ^ 2) ^ (j + 1)) fun i _ => ?_) _
      have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
      have hpow : (fun g : Fin n → ℝ => (g i ^ 2) ^ (j + 1)) =
          (fun x : ℝ => x ^ (2 * (j + 1))) ∘ (fun g => g i) := by
        ext g; simp [← pow_mul]
      rw [hpow]
      exact hmp.integrable_comp_of_integrable (integrable_poly_gaussianReal _)
    have hmeas : AEStronglyMeasurable (fun g : Fin n → ℝ => (∑ i : Fin n, g i ^ 2) ^ (j + 1))
        (gaussVec n) :=
      ((continuous_sum_sm _ _ fun i _ => (continuous_apply i).pow 2).pow (j + 1)).aestronglyMeasurable
    exact hint_rhs.mono' hmeas (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)]
      exact hle g)

/-- Exact chi-square moments `E[‖g‖^{2j}] = ∏_{i=0}^{j-1} (n + 2i)`. -/
theorem gaussVec_norm_pow_integral (n j : ℕ) :
    ∫ g : Fin n → ℝ, (∑ i : Fin n, g i ^ 2) ^ j ∂(gaussVec n) =
      ∏ i ∈ Finset.range j, ((n : ℝ) + 2 * (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : ∀ g : Fin n → ℝ,
        (∑ i : Fin n, g i ^ 2) ^ (j + 1) =
          ∑ i : Fin n, g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ j := by
      intro g; rw [pow_succ', Finset.sum_mul]
    simp_rw [hsplit]
    have hint_i : ∀ i : Fin n,
        Integrable (fun g : Fin n → ℝ => g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ j) (gaussVec n) := by
      intro i
      have hmeas : AEStronglyMeasurable (fun g : Fin n → ℝ => g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ j)
          (gaussVec n) :=
        (((continuous_apply i).pow 2).mul
          ((continuous_sum_sm _ _ fun m _ => (continuous_apply m).pow 2).pow j)).aestronglyMeasurable
      refine (integrable_sq_sum_pow n (j + 1)).mono' hmeas
        (Filter.Eventually.of_forall fun g => ?_)
      have hnn : 0 ≤ g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ j :=
        mul_nonneg (sq_nonneg _) (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ j
          ≤ (∑ m : Fin n, g m ^ 2) * (∑ m : Fin n, g m ^ 2) ^ j :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun m _ => sq_nonneg (g m)) (Finset.mem_univ i))
              (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        _ = (∑ m : Fin n, g m ^ 2) ^ (j + 1) := (pow_succ' _ j).symm
    rw [integral_sum_sm _ _ (fun i _ => hint_i i)]
    -- Apply Stein's identity on coordinate `i` via `measurePreserving_piFinSuccAbove`
    have hcoord : ∀ i : Fin n,
        ∫ g : Fin n → ℝ, g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ j ∂(gaussVec n) =
          (∫ g : Fin n → ℝ, (∑ m : Fin n, g m ^ 2) ^ j ∂(gaussVec n)) +
          2 * (j : ℝ) * ∫ g : Fin n → ℝ, g i ^ 2 * (∑ m : Fin n, g m ^ 2) ^ (j - 1) ∂(gaussVec n) := by
      intro i
      cases n with
      | zero => exact Fin.elim0 i
      | succ n' =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) i
        have hmp : MeasurePreserving e (gaussVec (n' + 1))
            ((gaussianReal 0 1).prod (gaussVec n')) := by
          simpa [gaussVec, e] using
            measurePreserving_piFinSuccAbove (fun _ : Fin (n' + 1) => gaussianReal 0 1) i
        let hfun : ℝ × (Fin n' → ℝ) → ℝ := fun p =>
          p.1 ^ 2 * (p.1 ^ 2 + ∑ m : Fin n', p.2 m ^ 2) ^ j
        have heq_sum : ∀ p : ℝ × (Fin n' → ℝ),
            ∑ m : Fin (n' + 1), (e.symm p m) ^ 2 = p.1 ^ 2 + ∑ m : Fin n', p.2 m ^ 2 := by
          intro p
          rw [Fin.sum_univ_succAbove _ i]
          simp [e]
        have h1 : ∫ g : Fin (n' + 1) → ℝ, g i ^ 2 * (∑ m, g m ^ 2) ^ j ∂(gaussVec (n' + 1)) =
            ∫ p : ℝ × (Fin n' → ℝ), hfun p ∂((gaussianReal 0 1).prod (gaussVec n')) := by
          rw [← hmp.integral_comp' (g := hfun)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          have hg := heq_sum (e g)
          simp only [MeasurableEquiv.symm_apply_apply] at hg
          have he1 : (e g).1 = g i := by simp [e]
          simp only [hfun, hg, he1]
        have hint_hfun : Integrable hfun ((gaussianReal 0 1).prod (gaussVec n')) := by
          rw [← hmp.integrable_comp_emb e.measurableEmbedding]
          convert hint_i i using 1
          ext g
          have hg := heq_sum (e g)
          simp only [MeasurableEquiv.symm_apply_apply] at hg
          have he1 : (e g).1 = g i := by simp [e]
          simp only [Function.comp_apply, hfun, hg, he1]
        rw [h1, integral_prod_symm _ hint_hfun]
        have hinner : ∀ y : Fin n' → ℝ,
            ∫ x : ℝ, hfun (x, y) ∂(gaussianReal 0 1) =
              ∫ x : ℝ, ((x ^ 2 + ∑ m, y m ^ 2) ^ j +
                2 * (j : ℝ) * x ^ 2 * (x ^ 2 + ∑ m, y m ^ 2) ^ (j - 1)) ∂(gaussianReal 0 1) := by
          intro y
          have hs := gaussian_stein_pow_sq_add (∑ m, y m ^ 2) 1 j
          simpa [hfun, sq, pow_one, mul_assoc] using hs
        simp_rw [hinner]
        have hintA : Integrable (fun p : ℝ × (Fin n' → ℝ) =>
            (p.1 ^ 2 + ∑ m, p.2 m ^ 2) ^ j) ((gaussianReal 0 1).prod (gaussVec n')) := by
          rw [← hmp.integrable_comp_emb e.measurableEmbedding]
          convert integrable_sq_sum_pow (n' + 1) j using 1
          ext g
          have hg := heq_sum (e g)
          simp only [MeasurableEquiv.symm_apply_apply] at hg
          simp [hg]
        have hintB : Integrable (fun p : ℝ × (Fin n' → ℝ) =>
            2 * (j : ℝ) * p.1 ^ 2 * (p.1 ^ 2 + ∑ m, p.2 m ^ 2) ^ (j - 1))
            ((gaussianReal 0 1).prod (gaussVec n')) := by
          rw [← hmp.integrable_comp_emb e.measurableEmbedding]
          have hb : Integrable (fun g : Fin (n' + 1) → ℝ =>
              g i ^ 2 * (∑ m, g m ^ 2) ^ (j - 1)) (gaussVec (n' + 1)) := by
            have hmeasB : AEStronglyMeasurable (fun g : Fin (n' + 1) → ℝ =>
                g i ^ 2 * (∑ m, g m ^ 2) ^ (j - 1)) (gaussVec (n' + 1)) :=
              (((continuous_apply i).pow 2).mul
                ((continuous_sum_sm _ _ fun m _ => (continuous_apply m).pow 2).pow (j - 1))).aestronglyMeasurable
            refine (integrable_sq_sum_pow (n' + 1) (j - 1 + 1)).mono' hmeasB
              (Filter.Eventually.of_forall fun g => ?_)
            have hnn : 0 ≤ g i ^ 2 * (∑ m, g m ^ 2) ^ (j - 1) :=
              mul_nonneg (sq_nonneg _) (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            calc g i ^ 2 * (∑ m, g m ^ 2) ^ (j - 1)
                ≤ (∑ m, g m ^ 2) * (∑ m, g m ^ 2) ^ (j - 1) :=
                  mul_le_mul_of_nonneg_right
                    (Finset.single_le_sum (fun m _ => sq_nonneg (g m)) (Finset.mem_univ i))
                    (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
              _ = (∑ m, g m ^ 2) ^ (j - 1 + 1) := (pow_succ' _ _).symm
          convert hb.const_mul (2 * (j : ℝ)) using 1
          ext g
          have hg := heq_sum (e g)
          simp only [MeasurableEquiv.symm_apply_apply] at hg
          have he1 : (e g).1 = g i := by simp [e]
          simp only [Function.comp_apply, hg, he1]; ring
        have hadd_prod : ∫ y : Fin n' → ℝ, ∫ x : ℝ,
            ((x ^ 2 + ∑ m, y m ^ 2) ^ j +
              2 * (j : ℝ) * x ^ 2 * (x ^ 2 + ∑ m, y m ^ 2) ^ (j - 1)) ∂(gaussianReal 0 1) ∂(gaussVec n') =
            ∫ p : ℝ × (Fin n' → ℝ),
              ((p.1 ^ 2 + ∑ m, p.2 m ^ 2) ^ j +
                2 * (j : ℝ) * p.1 ^ 2 * (p.1 ^ 2 + ∑ m, p.2 m ^ 2) ^ (j - 1))
              ∂((gaussianReal 0 1).prod (gaussVec n')) :=
          (integral_prod_symm _ (hintA.add hintB)).symm
        rw [hadd_prod, integral_add hintA hintB]
        congr 1
        · rw [← hmp.integral_comp' (g := fun p => (p.1 ^ 2 + ∑ m, p.2 m ^ 2) ^ j)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          have hg := heq_sum (e g); simp only [MeasurableEquiv.symm_apply_apply] at hg; simp [hg]
        · rw [← hmp.integral_comp' (g := fun p => 2 * (j : ℝ) * p.1 ^ 2 * (p.1 ^ 2 + ∑ m, p.2 m ^ 2) ^ (j - 1))]
          have : (fun g : Fin (n' + 1) → ℝ =>
              2 * (j : ℝ) * (e g).1 ^ 2 * ((e g).1 ^ 2 + ∑ m, (e g).2 m ^ 2) ^ (j - 1)) =
              fun g => (2 * (j : ℝ)) * (g i ^ 2 * (∑ m, g m ^ 2) ^ (j - 1)) := by
            ext g
            have hg := heq_sum (e g); simp only [MeasurableEquiv.symm_apply_apply] at hg
            have he1 : (e g).1 = g i := by simp [e]
            simp only [hg, he1]; ring
          rw [this, integral_const_mul]
    simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    cases j with
    | zero =>
      simp [Finset.prod_range_succ]
    | succ j' =>
      have hint_prev : ∀ i : Fin n,
          Integrable (fun g : Fin n → ℝ => g i ^ 2 * (∑ m, g m ^ 2) ^ j') (gaussVec n) := by
        intro i
        have hmeas : AEStronglyMeasurable (fun g : Fin n → ℝ => g i ^ 2 * (∑ m, g m ^ 2) ^ j')
            (gaussVec n) :=
          (((continuous_apply i).pow 2).mul
            ((continuous_sum_sm _ _ fun m _ => (continuous_apply m).pow 2).pow j')).aestronglyMeasurable
        refine (integrable_sq_sum_pow n (j' + 1)).mono' hmeas
          (Filter.Eventually.of_forall fun g => ?_)
        have hnn : 0 ≤ g i ^ 2 * (∑ m, g m ^ 2) ^ j' :=
          mul_nonneg (sq_nonneg _) (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc g i ^ 2 * (∑ m, g m ^ 2) ^ j'
            ≤ (∑ m, g m ^ 2) * (∑ m, g m ^ 2) ^ j' :=
              mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun m _ => sq_nonneg (g m)) (Finset.mem_univ i))
                (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
          _ = (∑ m, g m ^ 2) ^ (j' + 1) := (pow_succ' _ _).symm
      simp only [Nat.add_sub_cancel]
      rw [← integral_sum_sm _ _ (fun i _ => hint_prev i)]
      have hcomb : (fun g : Fin n → ℝ => ∑ i : Fin n, g i ^ 2 * (∑ m, g m ^ 2) ^ j') =
          fun g => (∑ m : Fin n, g m ^ 2) ^ (j' + 1) := by
        ext g; rw [pow_succ', Finset.sum_mul]
      rw [hcomb, ih]
      conv_rhs => rw [Finset.prod_range_succ]
      push_cast; ring

/-- Gaussian inner-product moment: `E[(g · g')^{2j}] ≤ (6 n j)^j` for `1 ≤ j ≤ n`. -/
theorem gaussVec_dot_moment_le {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (∑ i : Fin n, p.1 i * p.2 i) ^ (2 * j)
      ∂((gaussVec n).prod (gaussVec n)) ≤ (6 * (n : ℝ) * (j : ℝ)) ^ j := by
  have hint : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (∑ i : Fin n, p.1 i * p.2 i) ^ (2 * j)) ((gaussVec n).prod (gaussVec n)) := by
    have hcs : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        (∑ i : Fin n, p.1 i * p.2 i) ^ (2 * j) ≤
          (∑ i : Fin n, p.1 i ^ 2) ^ j * (∑ i : Fin n, p.2 i ^ 2) ^ j := by
      intro p
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.1 p.2) j
    have hmeas : AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (∑ i : Fin n, p.1 i * p.2 i) ^ (2 * j)) ((gaussVec n).prod (gaussVec n)) :=
      ((continuous_sum_sm _ _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply i).comp continuous_snd)).pow (2 * j)).aestronglyMeasurable
    exact ((integrable_sq_sum_pow n j).mul_prod (integrable_sq_sum_pow n j)).mono' hmeas
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
        exact hcs p)
  rw [integral_prod _ hint]
  have hinner : ∀ g : Fin n → ℝ,
      ∫ g' : Fin n → ℝ, (∑ i : Fin n, g i * g' i) ^ (2 * j) ∂(gaussVec n) ≤
        (2 * (j : ℝ)) ^ j * (∑ i : Fin n, g i ^ 2) ^ j := by
    intro g
    have hmap := gaussOn_map_dot g
    change (gaussVec n).map (fun g' => ∑ i, g i * g' i) = _ at hmap
    have hmeas_dot : AEMeasurable (fun g' : Fin n → ℝ => ∑ i, g i * g' i) (gaussVec n) :=
      (continuous_sum_sm _ _ fun i _ => continuous_const.mul (continuous_apply i)).measurable.aemeasurable
    have heq : ∫ g' : Fin n → ℝ, (∑ i : Fin n, g i * g' i) ^ (2 * j) ∂(gaussVec n) =
        ∫ x : ℝ, x ^ (2 * j) ∂(gaussianReal 0 (∑ i, g i ^ 2).toNNReal) := by
      rw [← hmap, integral_map hmeas_dot (by fun_prop)]
    rw [heq]
    have hle := gaussianReal_even_moment_le (∑ i, g i ^ 2).toNNReal j
    rwa [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle
  calc ∫ g, ∫ g', (∑ i, g i * g' i) ^ (2 * j) ∂(gaussVec n) ∂(gaussVec n)
      ≤ ∫ g, (2 * (j : ℝ)) ^ j * (∑ i, g i ^ 2) ^ j ∂(gaussVec n) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun g =>
          integral_nonneg fun g' => by rw [pow_mul]; positivity)
          ((integrable_sq_sum_pow n j).const_mul _) (Filter.Eventually.of_forall hinner)
    _ = (2 * (j : ℝ)) ^ j * ∏ i ∈ Finset.range j, ((n : ℝ) + 2 * (i : ℝ)) := by
        rw [integral_const_mul, gaussVec_norm_pow_integral]
    _ ≤ (2 * (j : ℝ)) ^ j * (3 * (n : ℝ)) ^ j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∏ i ∈ Finset.range j, ((n : ℝ) + 2 * (i : ℝ))
            ≤ ∏ _i ∈ Finset.range j, (3 * (n : ℝ)) := by
              refine prod_le_prod_nonneg _ _ _ (fun _ _ => by positivity) (fun i hi => ?_)
              have hi' : i < n := (Finset.mem_range.mp hi).trans_le hjn
              have : (i : ℝ) ≤ n := by exact_mod_cast hi'.le
              linarith
          _ = (3 * (n : ℝ)) ^ j := by simp
    _ = (6 * (n : ℝ) * (j : ℝ)) ^ j := by rw [← mul_pow]; congr 1; ring

/-! ### Exact Hypergeometric overlap MGF `E[exp(A T)] ≤ e` -/

/-- Support overlap `T = |supp(v) ∩ supp(v')|`. -/
def overlapCard {p k : ℕ} (v v' : SpikeIndex p k) : ℕ :=
  (v.1.val ∩ v'.1.val).card

theorem spikeVector_dot_le_overlap {p k : ℕ} (hk : 1 ≤ k) (v v' : SpikeIndex p k) :
    |∑ a : Fin p, spikeVector v a * spikeVector v' a| ≤ (overlapCard v v' : ℝ) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
  calc |∑ a : Fin p, spikeVector v a * spikeVector v' a|
      ≤ ∑ a : Fin p, |spikeVector v a * spikeVector v' a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin p, if a ∈ v.1.val ∩ v'.1.val then (k : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h1 : a ∈ v.1.val <;> by_cases h2 : a ∈ v'.1.val
        · simp only [Finset.mem_inter, h1, h2, and_self, ↓reduceIte, ↓reduceDIte,
            spikeVector, PiLp.toLp_apply, abs_mul]
          have h1s : ∀ b : Bool, |(if b = true then (-1 : ℝ) else 1) / Real.sqrt k| = (Real.sqrt k)⁻¹ :=
            fun b => by cases b <;> simp [abs_div, abs_of_pos (Real.sqrt_pos.mpr hkpos)]
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
          rw [h1s, h1s, ← mul_inv, hsq]
        · simp [Finset.mem_inter, h1, h2, spikeVector]
        · simp [Finset.mem_inter, h1, h2, spikeVector]
        · simp [Finset.mem_inter, h1, h2, spikeVector]
    _ = (overlapCard v v' : ℝ) / k := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          div_eq_mul_inv, overlapCard]

/-- Exact binomial moment of the Hypergeometric overlap `T`:
`E[C(T, ℓ)] = C(k, ℓ)^2 / C(p, ℓ)` for `ℓ ≤ k`. -/
theorem overlap_choose_expectation {p k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkp : k ≤ p) :
    ∫ vv : SpikeIndex p k × SpikeIndex p k, ((overlapCard vv.1 vv.2).choose ℓ : ℝ)
      ∂((uniformSpike p k hkp).prod (uniformSpike p k hkp)) =
      ((k.choose ℓ : ℝ) ^ 2) / (p.choose ℓ : ℝ) := by
  have hsum : ∑ S₁ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      ∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ((S₁ ∩ S₂).card.choose ℓ) =
      p.choose ℓ * ((p - ℓ).choose (k - ℓ)) ^ 2 := by
    have h1 : ∀ S₁ S₂ : Finset (Fin p),
        (S₁ ∩ S₂).card.choose ℓ =
          ∑ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ,
            if L ⊆ S₁ ∧ L ⊆ S₂ then 1 else 0 := by
      intro S₁ S₂
      rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
      congr 1; ext L
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and,
        Finset.subset_inter_iff]
      tauto
    simp_rw [h1]
    have hswap : ∑ S₁ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
          ∑ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ,
            (if L ⊆ S₁ ∧ L ⊆ S₂ then 1 else 0) =
        ∑ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ,
          (∑ S₁ ∈ (Finset.univ : Finset (Fin p)).powersetCard k, if L ⊆ S₁ then 1 else 0) *
          (∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k, if L ⊆ S₂ then 1 else 0) := by
      trans ∑ S₁ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
          ∑ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ,
            ∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
              (if L ⊆ S₁ ∧ L ⊆ S₂ then 1 else 0)
      · exact Finset.sum_congr rfl fun S₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ _ => by
          by_cases h1 : L ⊆ S₁ <;> by_cases h2 : L ⊆ S₂ <;> simp [h1, h2]
    rw [hswap]
    have hcnt : ∀ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ,
        ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard k, (if L ⊆ S then 1 else 0) =
          (p - ℓ).choose (k - ℓ) := by
      intro L hL
      have hLcard : L.card = ℓ := (Finset.mem_powersetCard.mp hL).2
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : (((Finset.univ : Finset (Fin p)).powersetCard k).filter (fun S => L ⊆ S)).card =
          ((Finset.univ \ L).powersetCard (k - ℓ)).card := by
        refine Finset.card_bij (fun S _ => S \ L) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hS ⊢
          refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Subset.refl L), ?_⟩
          rw [Finset.card_sdiff_of_subset hS.2, hS.1, hLcard]
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
        · intro T hT
          simp only [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T L :=
            Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hT.1 hx)).2
          refine ⟨T ∪ L, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.subset_union_right, and_true]
          rw [Finset.card_union_of_disjoint hdisj, hT.2, hLcard, Nat.sub_add_cancel hℓk]
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ L),
        Finset.card_fin, hLcard]
    calc ∑ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ,
          (∑ S₁ ∈ (Finset.univ : Finset (Fin p)).powersetCard k, if L ⊆ S₁ then 1 else 0) *
          (∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k, if L ⊆ S₂ then 1 else 0)
        = ∑ L ∈ (Finset.univ : Finset (Fin p)).powersetCard ℓ, ((p - ℓ).choose (k - ℓ)) ^ 2 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [hcnt L hL, sq]
      _ = p.choose ℓ * ((p - ℓ).choose (k - ℓ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
  rw [integral_prod _ (Integrable.of_finite)]
  have hinner_int : ∀ v : SpikeIndex p k,
      ∫ v' : SpikeIndex p k, ((overlapCard v v').choose ℓ : ℝ) ∂(uniformSpike p k hkp) =
        ((Fintype.card (SpikeIndex p k) : ℝ)⁻¹) *
          ∑ v' : SpikeIndex p k, ((overlapCard v v').choose ℓ : ℝ) := by
    intro v; rw [integral_uniformSpike hkp, smul_eq_mul]
  simp_rw [hinner_int]
  rw [integral_uniformSpike hkp, smul_eq_mul]
  have hcard := spikeIndex_card p k
  rw [← Finset.mul_sum]
  have hsum_spike : ∑ v : SpikeIndex p k, ∑ v' : SpikeIndex p k,
      ((overlapCard v v').choose ℓ : ℝ) =
      (2 : ℝ) ^ (2 * k) * (p.choose ℓ * ((p - ℓ).choose (k - ℓ)) ^ 2 : ℕ) := by
    rw [← hsum]
    push_cast
    rw [Fintype.sum_prod_type]
    have hinner : ∀ S₁ : ↥(spikeSupports p k),
        ∑ σ₁ : Fin k → Bool, ∑ v' : SpikeIndex p k, ((overlapCard (S₁, σ₁) v').choose ℓ : ℝ) =
          (2 : ℝ) ^ k * ((2 : ℝ) ^ k *
            ∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
              ((S₁.val ∩ S₂).card.choose ℓ : ℝ)) := by
      intro S₁
      simp only [overlapCard, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum]
      congr 1
      exact Finset.sum_coe_sort (spikeSupports p k) (fun S₂ => ((S₁.val ∩ S₂).card.choose ℓ : ℝ))
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort (spikeSupports p k)
      (fun S₁ => ∑ S₂ ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ((S₁ ∩ S₂).card.choose ℓ : ℝ))]
    have h2pow : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [two_mul, pow_add]
    rw [h2pow]
    unfold spikeSupports
    ring
  rw [hsum_spike, hcard]
  have hpc : (p.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkp).ne'
  have hpℓ : (p.choose ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hℓk.trans hkp)).ne'
  have hmul : (p.choose ℓ : ℝ) * ((p - ℓ).choose (k - ℓ) : ℝ) =
      (p.choose k : ℝ) * (k.choose ℓ : ℝ) := by
    have hnat : p.choose k * k.choose ℓ = p.choose ℓ * (p - ℓ).choose (k - ℓ) := by
      have := Nat.choose_mul (n := p) (k := k) (s := ℓ) hℓk
      linarith
    exact_mod_cast hnat.symm
  push_cast
  have hpow2 : ((2 : ℝ) ^ (2 * k)) = ((2 : ℝ) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow2]
  field_simp [hpc, hpℓ]
  have hsq : ((p.choose ℓ : ℝ) * ((p - ℓ).choose (k - ℓ) : ℝ)) ^ 2 =
      ((p.choose k : ℝ) * (k.choose ℓ : ℝ)) ^ 2 := by rw [hmul]
  nlinarith [hsq]

/-- Exact Hypergeometric overlap MGF bound: `E[exp(A T)] ≤ e` for `1 ≤ k < √p`. -/
theorem overlap_mgf_le_exp_one {p k : ℕ} (hk : 1 ≤ k) (hkp : k ^ 2 < p) :
    ∫ vv : SpikeIndex p k × SpikeIndex p k, Real.exp (paramA p k * (overlapCard vv.1 vv.2 : ℝ))
      ∂((uniformSpike p k (le_trans (Nat.le_self_pow (by norm_num) k) hkp.le)).prod
        (uniformSpike p k (le_trans (Nat.le_self_pow (by norm_num) k) hkp.le))) ≤
      Real.exp 1 := by
  have hkp' : k ≤ p := le_trans (Nat.le_self_pow (by norm_num) k) hkp.le
  set A := paramA p k
  have hA : 0 < A := paramA_pos hk hkp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
  have hppos : (0 : ℝ) < p := by exact_mod_cast ((zero_lt_one.trans_le hk).trans_le hkp')
  have hexpA : Real.exp A = (p : ℝ) / (k : ℝ) ^ 2 := Real.exp_log (by positivity)
  have hexpNegA : Real.exp (-A) = (k : ℝ) ^ 2 / (p : ℝ) := by
    rw [Real.exp_neg, hexpA, inv_div]
  -- Expand `exp(A * T) = (1 + (exp A - 1))^T = ∑_{ℓ=0}^k C(T, ℓ) (exp A - 1)^ℓ`
  have hexpand : ∀ vv : SpikeIndex p k × SpikeIndex p k,
      Real.exp (A * (overlapCard vv.1 vv.2 : ℝ)) =
        ∑ ℓ ∈ Finset.range (k + 1),
          (Real.exp A - 1) ^ ℓ * ((overlapCard vv.1 vv.2).choose ℓ : ℝ) := by
    intro vv
    set T := overlapCard vv.1 vv.2
    have hTk : T ≤ k := by
      have : (vv.1.1.val ∩ vv.2.1.val).card ≤ vv.1.1.val.card :=
        Finset.card_le_card Finset.inter_subset_left
      rwa [(Finset.mem_powersetCard.mp vv.1.1.property).2] at this
    rw [mul_comm, Real.exp_nat_mul]
    have h1 : Real.exp A = (Real.exp A - 1) + 1 := by ring
    conv_lhs => rw [h1, add_pow]
    have hsub := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hTk))
      (f := fun ℓ => (Real.exp A - 1) ^ ℓ * (1 : ℝ) ^ (T - ℓ) * (T.choose ℓ : ℝ))
      (fun ℓ _ hℓ => by
        have hTlt : T < ℓ := by rw [Finset.mem_range] at hℓ; omega
        simp [Nat.choose_eq_zero_of_lt hTlt])
    simp only [one_pow, mul_one] at hsub ⊢
    exact hsub
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hterm : ∀ ℓ ∈ Finset.range (k + 1),
      ∫ vv : SpikeIndex p k × SpikeIndex p k,
        (Real.exp A - 1) ^ ℓ * ((overlapCard vv.1 vv.2).choose ℓ : ℝ)
        ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp')) ≤
        (1 - Real.exp (-A)) ^ ℓ / (ℓ.factorial : ℝ) := by
    intro ℓ hℓ
    have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rw [integral_const_mul, overlap_choose_expectation hℓk hkp']
    -- Bound `C(k, ℓ)^2 / C(p, ℓ) ≤ (k^2 / p)^ℓ / ℓ!`
    have hratio : ((k.choose ℓ : ℝ) ^ 2) / (p.choose ℓ : ℝ) ≤
        ((k : ℝ) ^ 2 / (p : ℝ)) ^ ℓ / (ℓ.factorial : ℝ) := by
      have hdesc : ∀ (m : ℕ), ℓ ≤ m →
          (m.choose ℓ : ℝ) * (ℓ.factorial : ℝ) = ∏ r ∈ Finset.range ℓ, ((m : ℝ) - r) := by
        intro m hm
        have hnat := Nat.descFactorial_eq_factorial_mul_choose m ℓ
        rw [Nat.descFactorial_eq_prod_range] at hnat
        have hcast : ((∏ r ∈ Finset.range ℓ, (m - r) : ℕ) : ℝ) =
            (ℓ.factorial : ℝ) * (m.choose ℓ : ℝ) := by exact_mod_cast hnat
        rw [mul_comm, ← hcast, Nat.cast_prod]
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Nat.cast_sub ((Finset.mem_range.mp hr).le.trans hm)]
      have hprod_le : ∏ r ∈ Finset.range ℓ, ((k : ℝ) - r) ^ 2 / ((p : ℝ) - r) ≤
          ((k : ℝ) ^ 2 / (p : ℝ)) ^ ℓ := by
        calc ∏ r ∈ Finset.range ℓ, ((k : ℝ) - r) ^ 2 / ((p : ℝ) - r)
            ≤ ∏ _r ∈ Finset.range ℓ, ((k : ℝ) ^ 2 / (p : ℝ)) := by
              refine prod_le_prod_nonneg _ _ _ (fun r hr => ?_) (fun r hr => ?_)
              · have hrp : r < p := (Finset.mem_range.mp hr).trans_le (hℓk.trans hkp')
                have : (r : ℝ) < p := by exact_mod_cast hrp
                exact div_nonneg (sq_nonneg _) (by linarith)
              · have hrk : r < k := (Finset.mem_range.mp hr).trans_le hℓk
                have hrp : r < p := hrk.trans_le hkp'
                have hpr : 0 < (p : ℝ) - r := by
                  have : (r : ℝ) < p := by exact_mod_cast hrp
                  linarith
                rw [div_le_div_iff₀ hpr hppos]
                have hk2p : (k : ℝ) ^ 2 < p := by exact_mod_cast hkp
                have h2kr : (2 : ℝ) ≤ 2 * (k : ℝ) - r := by
                  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
                  have h2 : (r : ℝ) + 1 ≤ k := by exact_mod_cast hrk
                  linarith
                have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                have hkp2 : (k : ℝ) ^ 2 ≤ (2 * (k : ℝ) - r) * p := by nlinarith
                nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hkp2)]
          _ = ((k : ℝ) ^ 2 / (p : ℝ)) ^ ℓ := by rw [Finset.prod_const, Finset.card_range]
      have hfac0 : (ℓ.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos ℓ).ne'
      have hpℓ0 : (p.choose ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hℓk.trans hkp')).ne'
      have hden0 : ∏ r ∈ Finset.range ℓ, ((p : ℝ) - r) ≠ 0 := by
        rw [← hdesc p (hℓk.trans hkp')]; exact mul_ne_zero hpℓ0 hfac0
      have heq_prod : ((k.choose ℓ : ℝ) ^ 2) / (p.choose ℓ : ℝ) =
          (∏ r ∈ Finset.range ℓ, ((k : ℝ) - r) ^ 2 / ((p : ℝ) - r)) / (ℓ.factorial : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_pow, ← hdesc k hℓk, ← hdesc p (hℓk.trans hkp')]
        field_simp [hfac0, hpℓ0]
      rw [heq_prod]
      exact div_le_div_of_nonneg_right hprod_le (by positivity)
    have hnonneg : 0 ≤ (Real.exp A - 1) ^ ℓ := by
      have : 1 ≤ Real.exp A := Real.one_le_exp hA.le
      exact pow_nonneg (by linarith) ℓ
    calc (Real.exp A - 1) ^ ℓ * (((k.choose ℓ : ℝ) ^ 2) / (p.choose ℓ : ℝ))
        ≤ (Real.exp A - 1) ^ ℓ * (((k : ℝ) ^ 2 / (p : ℝ)) ^ ℓ / (ℓ.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hnonneg
      _ = (1 - Real.exp (-A)) ^ ℓ / (ℓ.factorial : ℝ) := by
          rw [← hexpNegA, ← mul_div_assoc, ← mul_pow]
          congr 2
          rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ∑ ℓ ∈ Finset.range (k + 1),
        ∫ vv : SpikeIndex p k × SpikeIndex p k,
          (Real.exp A - 1) ^ ℓ * ((overlapCard vv.1 vv.2).choose ℓ : ℝ)
          ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp'))
      ≤ ∑ ℓ ∈ Finset.range (k + 1), (1 - Real.exp (-A)) ^ ℓ / (ℓ.factorial : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ Real.exp (1 - Real.exp (-A)) := by
        have h1 : 0 ≤ 1 - Real.exp (-A) := by
          have : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        exact Real.sum_le_exp_of_nonneg h1 (k + 1)
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-A)])

/-! ### Part 2: Tensor moment norm `b_j ≤ C_b M j w_j` -/

/-- Frobenius norm of the `2j`-th moment tensor `E[X^{⊗ 2j}]`, raised to `1/(2j)`:
`b_j(X) = (∑_{α : Fin (2j) → Fin N} (E[∏_m X(α m)])^2)^{1/(4j)}`. -/
def momentTensorNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (X : Ω → (Fin N → ℝ)) (j : ℕ) : ℝ :=
  (∑ α : Fin (2 * j) → Fin N, (∫ ω, ∏ m : Fin (2 * j), X ω (α m) ∂μ) ^ 2) ^
    (1 / (4 * (j : ℝ)))

theorem momentTensorNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (X : Ω → (Fin N → ℝ)) (j : ℕ) : 0 ≤ momentTensorNorm μ X j :=
  rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _

/-- A Euclidean contraction `P` induces a Frobenius contraction `P^{⊗ m}` on `m`-tensors. -/
private theorem tensor_contraction_frob_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {P : (α → ℝ) →ₗ[ℝ] (β → ℝ)} (hP : IsLinearContraction P) :
    ∀ (m : ℕ) (T : (Fin m → α) → ℝ),
      ∑ b : Fin m → β, (∑ a : Fin m → α, (∏ i : Fin m, P (Pi.single (a i) 1) (b i)) * T a) ^ 2 ≤
        ∑ a : Fin m → α, (T a) ^ 2
  | 0, T => by
    simp [Fintype.sum_unique]
  | m + 1, T => by
    let eβ : (Fin (m + 1) → β) ≃ (Fin m → β) × β :=
      { toFun := fun b => (Fin.init b, b (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun b => by ext i; simp [Fin.snoc_init_self]
        right_inv := fun p => by ext <;> simp }
    let eα : (Fin (m + 1) → α) ≃ (Fin m → α) × α :=
      { toFun := fun a => (Fin.init a, a (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun a => by ext i; simp [Fin.snoc_init_self]
        right_inv := fun p => by ext <;> simp }
    rw [← eβ.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ b_init : Fin m → β,
        ∑ b_last : β, (∑ a : Fin (m + 1) → α,
          (∏ i : Fin (m + 1), P (Pi.single (a i) 1) (eβ.symm (b_init, b_last) i)) * T a) ^ 2 ≤
        ∑ a_last : α, (∑ a_init : Fin m → α,
          (∏ i : Fin m, P (Pi.single (a_init i) 1) (b_init i)) *
            T (eα.symm (a_init, a_last))) ^ 2 := by
      intro b_init
      let x : α → ℝ := fun a_last =>
        ∑ a_init : Fin m → α,
          (∏ i : Fin m, P (Pi.single (a_init i) 1) (b_init i)) * T (eα.symm (a_init, a_last))
      have hPx : ∀ b_last : β,
          ∑ a : Fin (m + 1) → α,
            (∏ i : Fin (m + 1), P (Pi.single (a i) 1) (eβ.symm (b_init, b_last) i)) * T a =
          P x b_last := by
        intro b_last
        have hx : x = ∑ a_last : α, x a_last • Pi.single a_last (1 : ℝ) := by
          ext a'; simp [Finset.sum_apply, Pi.single_apply]
        rw [← eα.symm.sum_comp, Fintype.sum_prod_type_right]
        conv_rhs => rw [hx, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a_last _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a_init _ => ?_
        rw [Fin.prod_univ_castSucc]
        simp only [eα, eβ, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simp_rw [hPx]
      exact hP x
    calc ∑ b_init : Fin m → β, ∑ b_last : β,
          (∑ a : Fin (m + 1) → α,
            (∏ i : Fin (m + 1), P (Pi.single (a i) 1) (eβ.symm (b_init, b_last) i)) * T a) ^ 2
        ≤ ∑ b_init : Fin m → β, ∑ a_last : α,
            (∑ a_init : Fin m → α,
              (∏ i : Fin m, P (Pi.single (a_init i) 1) (b_init i)) *
                T (eα.symm (a_init, a_last))) ^ 2 :=
          Finset.sum_le_sum fun b_init _ => hinner b_init
      _ = ∑ a_last : α, ∑ b_init : Fin m → β,
            (∑ a_init : Fin m → α,
              (∏ i : Fin m, P (Pi.single (a_init i) 1) (b_init i)) *
                T (eα.symm (a_init, a_last))) ^ 2 := Finset.sum_comm
      _ ≤ ∑ a_last : α, ∑ a_init : Fin m → α, (T (eα.symm (a_init, a_last))) ^ 2 :=
          Finset.sum_le_sum fun a_last _ =>
            tensor_contraction_frob_le hP m (fun a_init => T (eα.symm (a_init, a_last)))
      _ = ∑ a : Fin (m + 1) → α, (T a) ^ 2 := by
          exact (Fintype.sum_prod_type_right (fun p => (T (eα.symm p)) ^ 2)).symm.trans
            (eα.symm.sum_comp (fun a => (T a) ^ 2))

private theorem integrable_prod_shiftMat {n p k : ℕ} (hkp : k ≤ p) (lam : ℝ) (m : ℕ)
    (a : Fin m → Fin n × Fin p) :
    Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      ∏ r : Fin m, shiftMat lam gv.1 gv.2 (a r)) (shiftLaw n p k hkp) := by
  have hfac : (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      ∏ r : Fin m, shiftMat lam gv.1 gv.2 (a r)) =
      fun gv => ((Real.sqrt lam) ^ m * ∏ r : Fin m, gv.1 (a r).1) *
        (∏ r : Fin m, spikeVector gv.2 (a r).2) := by
    ext gv; unfold shiftMat
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hfac]
  have hfin : Integrable (fun v : SpikeIndex p k => ∏ r : Fin m, spikeVector v (a r).2)
      (uniformSpike p k hkp) := Integrable.of_finite
  have hgauss_int : Integrable (fun g : Fin n → ℝ => ∏ r : Fin m, g (a r).1) (gaussVec n) := by
    have hle : ∀ g : Fin n → ℝ,
        |∏ r : Fin m, g (a r).1| ≤ (1 + ∑ i : Fin n, g i ^ 2) ^ m := by
      intro g
      rw [Finset.abs_prod]
      calc ∏ r : Fin m, |g (a r).1|
          ≤ ∏ _r : Fin m, (1 + ∑ i : Fin n, g i ^ 2) := by
            refine prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) (fun r _ => ?_)
            have h1 : |g (a r).1| ≤ 1 + g (a r).1 ^ 2 := by
              have hsq : |g (a r).1| ^ 2 = g (a r).1 ^ 2 := sq_abs _
              nlinarith [sq_nonneg (|g (a r).1| - 1)]
            have h2 : g (a r).1 ^ 2 ≤ ∑ i : Fin n, g i ^ 2 :=
              Finset.single_le_sum (fun i _ => sq_nonneg (g i)) (Finset.mem_univ _)
            linarith
        _ = (1 + ∑ i : Fin n, g i ^ 2) ^ m := by simp
    have hint_rhs : Integrable (fun g : Fin n → ℝ => (1 + ∑ i : Fin n, g i ^ 2) ^ m) (gaussVec n) := by
      have hexp : ∀ g : Fin n → ℝ, (1 + ∑ i : Fin n, g i ^ 2) ^ m =
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * (∑ i : Fin n, g i ^ 2) ^ r := by
        intro g
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
      simp_rw [hexp]
      exact integrable_sum_sm (Finset.range (m + 1))
        (fun r (g : Fin n → ℝ) => (m.choose r : ℝ) * (∑ i : Fin n, g i ^ 2) ^ r)
        fun r _ => (integrable_sq_sum_pow n r).const_mul _
    have hmeas : AEStronglyMeasurable (fun g : Fin n → ℝ => ∏ r : Fin m, g (a r).1) (gaussVec n) := by
      have hcont : ∀ (s : Finset (Fin m)), Continuous (fun g : Fin n → ℝ => ∏ r ∈ s, g (a r).1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert r s hr ih =>
          simp_rw [Finset.prod_insert hr]
          exact (continuous_apply (a r).1).mul ih
      exact (hcont Finset.univ).aestronglyMeasurable
    exact hint_rhs.mono' hmeas (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]; exact hle g)
  exact (hgauss_int.const_mul ((Real.sqrt lam) ^ m)).mul_prod hfin

/-- Pointwise bound `t^{2j} ≤ (4j / (e A))^{2j} exp(A t - A/2)` for `t ≥ 1, A > 0, j ≥ 1`. -/
private theorem pow_le_exp_shift {A t : ℝ} {j : ℕ} (hA : 0 < A) (ht : 1 ≤ t) (hj : 1 ≤ j) :
    t ^ (2 * j) ≤ (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) * Real.exp (A * t - A / 2) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (zero_lt_one.trans_le hj)
  have hx : A * t / (4 * (j : ℝ)) ≤ Real.exp (A * t / (4 * (j : ℝ)) - 1) := by
    have := Real.add_one_le_exp (A * t / (4 * (j : ℝ)) - 1)
    linarith
  have h1 : (A * t / (4 * (j : ℝ))) ^ (2 * j) ≤
      (Real.exp (A * t / (4 * (j : ℝ)) - 1)) ^ (2 * j) :=
    pow_le_pow_left₀ (by positivity) hx (2 * j)
  rw [← Real.exp_nat_mul] at h1
  have hexp_eq : ((2 * j : ℕ) : ℝ) * (A * t / (4 * (j : ℝ)) - 1) = A * t / 2 - 2 * (j : ℝ) := by
    push_cast; field_simp [hjpos.ne']; ring
  rw [hexp_eq, Real.exp_sub] at h1
  have h2 : t ^ (2 * j) ≤ (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) * Real.exp (A * t / 2) := by
    have hcoeff : (4 * (j : ℝ) / A) ^ (2 * j) * (A * t / (4 * (j : ℝ))) ^ (2 * j) = t ^ (2 * j) := by
      rw [← mul_pow]; congr 1; field_simp [hA.ne', hjpos.ne']
    rw [← hcoeff]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4 * (j : ℝ) / A) ^ (2 * j))
    refine hmul.trans_eq ?_
    have he1 : Real.exp (2 * (j : ℝ)) = (Real.exp 1) ^ (2 * j) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [he1]
    have hE2j : (Real.exp 1) ^ (2 * j) ≠ 0 := by positivity
    rw [div_pow, div_pow, mul_pow]
    field_simp [hA.ne', hE2j]
    ring
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))

/-- Auxiliary inequality `u^{1/4} e^{-u/8} ≤ 2 e^{-1/2} min(u^{-1}, u)^{1/4}` for `u > 0`. -/
private theorem weight_exp_absorb {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 4 : ℝ) * Real.exp (-(u / 8)) ≤
      2 * Real.exp (-(1 / 2 : ℝ)) * (min u⁻¹ u) ^ (1 / 4 : ℝ) := by
  by_cases h1 : u < 1
  · have hmin : min u⁻¹ u = u := min_eq_right (by
      have := (one_lt_inv₀ hu).mpr h1; linarith)
    rw [hmin]
    have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_d9; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 : (1 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact he
    have h3 : Real.exp (-(u / 8)) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) :=
      (Real.exp_le_one_iff.mpr (by linarith)).trans h2
    calc u ^ (1 / 4 : ℝ) * Real.exp (-(u / 8))
        ≤ u ^ (1 / 4 : ℝ) * (2 * Real.exp (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (rpow_nonneg hu.le _)
      _ = 2 * Real.exp (-(1 / 2 : ℝ)) * u ^ (1 / 4 : ℝ) := by ring
  · push Not at h1
    have hmin : min u⁻¹ u = u⁻¹ := min_eq_left (by
      have := inv_le_one_of_one_le₀ h1; linarith)
    rw [hmin, inv_rpow hu.le]
    have hkey : u ^ (1 / 2 : ℝ) * Real.exp (-(u / 8)) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
      have hlin : u / 4 ≤ Real.exp (u / 4 - 1) := by
        have := Real.add_one_le_exp (u / 4 - 1); linarith
      have hsqrt : (u / 4) ^ (1 / 2 : ℝ) ≤ (Real.exp (u / 4 - 1)) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow (by positivity) hlin (by norm_num)
      rw [div_rpow hu.le (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num,
        ← Real.exp_mul] at hsqrt
      have hmul := mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos (-(u / 8))).le
      rw [← Real.exp_add] at hmul
      have hexp : (u / 4 - 1) * (1 / 2 : ℝ) + -(u / 8) = -(1 / 2 : ℝ) := by ring
      rw [hexp, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hmul
      linarith
    have hu14 : 0 < u ^ (1 / 4 : ℝ) := rpow_pos_of_pos hu _
    rw [← div_eq_mul_inv, le_div_iff₀ hu14]
    calc u ^ (1 / 4 : ℝ) * Real.exp (-(u / 8)) * u ^ (1 / 4 : ℝ)
        = (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * Real.exp (-(u / 8)) := by ring
      _ = u ^ (1 / 2 : ℝ) * Real.exp (-(u / 8)) := by
          rw [← rpow_add hu]; norm_num
      _ ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := hkey

set_option maxHeartbeats 600000 in
/-- Lemma 2(2): `b_j ≤ C_b M j w_j < 3 M j w_j` for `1 ≤ j ≤ n` and any linear contraction `P`. -/
theorem shift_momentTensorNorm_le {n p k N j : ℕ} {lam : ℝ}
    (hk : 1 ≤ k) (hkp : k ^ 2 < p) (hlam : 0 < lam) (hj : 1 ≤ j) (hjn : j ≤ n)
    (P : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (hP : IsLinearContraction P) :
    momentTensorNorm (shiftLaw n p k (le_trans (Nat.le_self_pow (by norm_num) k) hkp.le))
      (fun gv => P (shiftMat lam gv.1 gv.2)) j ≤
      Cb * paramM n p k lam * (j : ℝ) * dyadW (paramA p k) (j : ℝ) := by
  classical
  have hkp' : k ≤ p := le_trans (Nat.le_self_pow (by norm_num) k) hkp.le
  set μ := shiftLaw n p k hkp'
  set A := paramA p k
  set M := paramM n p k lam
  have hA : 0 < A := paramA_pos hk hkp
  have hn : 1 ≤ n := hj.trans hjn
  have hM : 0 < M := paramM_pos hn hk hkp hlam
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (zero_lt_one.trans_le hj)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  -- Step 1: Contraction bound `‖E[(P S)^{⊗ 2j}]‖_F^2 ≤ ‖E[S^{⊗ 2j}]‖_F^2`
  have hcontr : ∑ b : Fin (2 * j) → Fin N,
        (∫ gv, ∏ m : Fin (2 * j), P (shiftMat lam gv.1 gv.2) (b m) ∂μ) ^ 2 ≤
      ∑ a : Fin (2 * j) → Fin n × Fin p,
        (∫ gv, ∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m) ∂μ) ^ 2 := by
    let T : (Fin (2 * j) → Fin n × Fin p) → ℝ :=
      fun a => ∫ gv, ∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m) ∂μ
    have hlin : ∀ b : Fin (2 * j) → Fin N,
        ∫ gv, ∏ m : Fin (2 * j), P (shiftMat lam gv.1 gv.2) (b m) ∂μ =
          ∑ a : Fin (2 * j) → Fin n × Fin p,
            (∏ m : Fin (2 * j), P (Pi.single (a m) 1) (b m)) * T a := by
      intro b
      have hpt : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
          ∏ m : Fin (2 * j), P (shiftMat lam gv.1 gv.2) (b m) =
            ∑ a : Fin (2 * j) → Fin n × Fin p,
              (∏ m : Fin (2 * j), P (Pi.single (a m) 1) (b m)) *
                (∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m)) := by
        intro gv
        have hcoord : ∀ m : Fin (2 * j),
            P (shiftMat lam gv.1 gv.2) (b m) =
              ∑ ia : Fin n × Fin p, P (Pi.single ia 1) (b m) * shiftMat lam gv.1 gv.2 ia := by
          intro m
          have hx : shiftMat lam gv.1 gv.2 =
              ∑ ia : Fin n × Fin p, shiftMat lam gv.1 gv.2 ia • Pi.single ia (1 : ℝ) := by
            ext ia'; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hx, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun ia _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        simp_rw [hcoord, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.prod_mul_distrib]
      simp_rw [hpt]
      rw [integral_finsetSum _ (fun a _ => (integrable_prod_shiftMat hkp' lam (2 * j) a).const_mul _)]
      refine Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    simp_rw [hlin]
    exact tensor_contraction_frob_le hP (2 * j) T
  -- Step 2: Independent-copy identity `‖E[S^{⊗ 2j}]‖_F^2 = λ^{2j} E[(g·g')^{2j}] E[(v·v')^{2j}]`
  have hindep : ∑ a : Fin (2 * j) → Fin n × Fin p,
        (∫ gv, ∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m) ∂μ) ^ 2 =
      lam ^ (2 * j) *
        (∫ gg : (Fin n → ℝ) × (Fin n → ℝ),
          (∑ i : Fin n, gg.1 i * gg.2 i) ^ (2 * j) ∂((gaussVec n).prod (gaussVec n))) *
        (∫ vv : SpikeIndex p k × SpikeIndex p k,
          (∑ c : Fin p, spikeVector vv.1 c * spikeVector vv.2 c) ^ (2 * j)
          ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp'))) := by
    have hsq : ∀ a : Fin (2 * j) → Fin n × Fin p,
        (∫ gv, ∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m) ∂μ) ^ 2 =
          ∫ q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k),
            ∏ m : Fin (2 * j),
              (shiftMat lam q.1.1 q.1.2 (a m) * shiftMat lam q.2.1 q.2.2 (a m))
            ∂(μ.prod μ) := by
      intro a
      rw [sq, ← integral_prod_mul (f := fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        ∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m))
        (g := fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        ∏ m : Fin (2 * j), shiftMat lam gv.1 gv.2 (a m))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      exact (Finset.prod_mul_distrib).symm
    simp_rw [hsq]
    rw [← integral_sum_sm (Finset.univ : Finset (Fin (2 * j) → Fin n × Fin p))
      (fun a (q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k)) =>
        ∏ m : Fin (2 * j), (shiftMat lam q.1.1 q.1.2 (a m) * shiftMat lam q.2.1 q.2.2 (a m)))
      (fun a _ => by
        have := (integrable_prod_shiftMat hkp' lam (2 * j) a).mul_prod
          (integrable_prod_shiftMat hkp' lam (2 * j) a)
        simpa only [Finset.prod_mul_distrib] using this)]
    have hsum_prod : ∀ q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k),
        ∑ a : Fin (2 * j) → Fin n × Fin p,
          ∏ m : Fin (2 * j), (shiftMat lam q.1.1 q.1.2 (a m) * shiftMat lam q.2.1 q.2.2 (a m)) =
        lam ^ (2 * j) * (∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j) *
          (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j) := by
      intro q
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * j)) (ia : Fin n × Fin p) =>
        shiftMat lam q.1.1 q.1.2 ia * shiftMat lam q.2.1 q.2.2 ia),
        Finset.prod_const, Finset.card_fin]
      have hdot : ∑ ia : Fin n × Fin p, shiftMat lam q.1.1 q.1.2 ia * shiftMat lam q.2.1 q.2.2 ia =
          lam * (∑ i : Fin n, q.1.1 i * q.2.1 i) *
            (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) := by
        unfold shiftMat
        rw [Fintype.sum_prod_type, Finset.mul_sum (a := lam), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsq' : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
        calc _ = (Real.sqrt lam * Real.sqrt lam) * (q.1.1 i * q.2.1 i) *
                  (spikeVector q.1.2 c * spikeVector q.2.2 c) := by ring
          _ = _ := by rw [hsq']
      rw [hdot, mul_pow, mul_pow]
    simp_rw [hsum_prod, mul_assoc]
    rw [integral_const_mul]
    congr 1
    -- Factor the product integral over `((g₁, v₁), (g₂, v₂))` via Fubini
    have hint_g : Integrable (fun gg : (Fin n → ℝ) × (Fin n → ℝ) =>
        (∑ i : Fin n, gg.1 i * gg.2 i) ^ (2 * j)) ((gaussVec n).prod (gaussVec n)) := by
      have hcs : ∀ gg : (Fin n → ℝ) × (Fin n → ℝ),
          (∑ i : Fin n, gg.1 i * gg.2 i) ^ (2 * j) ≤
            (∑ i : Fin n, gg.1 i ^ 2) ^ j * (∑ i : Fin n, gg.2 i ^ 2) ^ j := by
        intro gg
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (sq_nonneg _) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) j
      have hmeas : AEStronglyMeasurable (fun gg : (Fin n → ℝ) × (Fin n → ℝ) =>
          (∑ i : Fin n, gg.1 i * gg.2 i) ^ (2 * j)) ((gaussVec n).prod (gaussVec n)) :=
        ((continuous_sum_sm _ _ fun i _ =>
          ((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply i).comp continuous_snd)).pow (2 * j)).aestronglyMeasurable
      exact ((integrable_sq_sum_pow n j).mul_prod (integrable_sq_sum_pow n j)).mono' hmeas
        (Filter.Eventually.of_forall fun gg => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
          exact hcs gg)
    have hint_all : Integrable (fun q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k) =>
        (∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j) *
        (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j)) (μ.prod μ) := by
      have hbd : ∀ q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k),
          |(∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j) *
            (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j)| ≤
          ((∑ i : Fin n, q.1.1 i ^ 2) ^ j * (1 : ℝ)) * ((∑ i : Fin n, q.2.1 i ^ 2) ^ j * (1 : ℝ)) := by
        intro q
        have hv : |∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c| ≤ 1 := by
          have h1 := spikeVector_dot_le_overlap hk q.1.2 q.2.2
          have h2 : (overlapCard q.1.2 q.2.2 : ℝ) ≤ k := by
            have : (q.1.2.1.val ∩ q.2.2.1.val).card ≤ q.1.2.1.val.card :=
              Finset.card_le_card Finset.inter_subset_left
            rw [(Finset.mem_powersetCard.mp q.1.2.1.property).2] at this
            exact_mod_cast this
          exact h1.trans (div_le_one_of_le₀ h2 hkpos.le)
        have hv2j : (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j) ≤ 1 := by
          rw [pow_mul, ← sq_abs, ← pow_mul]
          exact pow_le_one₀ (abs_nonneg _) hv
        have hcs : (∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j) ≤
            (∑ i : Fin n, q.1.1 i ^ 2) ^ j * (∑ i : Fin n, q.2.1 i ^ 2) ^ j := by
          rw [pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (sq_nonneg _) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) j
        have hnn1 : 0 ≤ (∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j) := by rw [pow_mul]; positivity
        have hnn2 : 0 ≤ (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j) := by
          rw [pow_mul]; positivity
        rw [abs_of_nonneg (mul_nonneg hnn1 hnn2), mul_one, mul_one]
        exact (mul_le_of_le_one_right hnn1 hv2j).trans hcs
      have hmeas_all : AEStronglyMeasurable
          (fun q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k) =>
            (∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j) *
            (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j)) (μ.prod μ) := by
        refine Measurable.aestronglyMeasurable ?_
        have hm1 : Measurable (fun q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k) =>
            (∑ i : Fin n, q.1.1 i * q.2.1 i) ^ (2 * j)) :=
          (Finset.measurable_sum _ fun i _ =>
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).mul
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).pow_const (2 * j)
        have hm2 : Measurable (fun q : ((Fin n → ℝ) × SpikeIndex p k) × ((Fin n → ℝ) × SpikeIndex p k) =>
            (∑ c : Fin p, spikeVector q.1.2 c * spikeVector q.2.2 c) ^ (2 * j)) :=
          (Finset.measurable_sum _ fun c _ =>
            ((measurable_of_countable (fun v : SpikeIndex p k => spikeVector v c)).comp
              (measurable_snd.comp measurable_fst)).mul
            ((measurable_of_countable (fun v : SpikeIndex p k => spikeVector v c)).comp
              (measurable_snd.comp measurable_snd))).pow_const (2 * j)
        exact hm1.mul hm2
      have hdom : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
          (∑ i : Fin n, gv.1 i ^ 2) ^ j * (1 : ℝ)) μ :=
        (integrable_sq_sum_pow n j).mul_prod (Integrable.of_finite : Integrable (fun _ : SpikeIndex p k => (1 : ℝ)) _)
      exact (hdom.mul_prod hdom).mono' hmeas_all (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact hbd q)
    rw [integral_prod _ hint_all]
    have hinner_eq : ∀ gv1 : (Fin n → ℝ) × SpikeIndex p k,
        ∫ gv2 : (Fin n → ℝ) × SpikeIndex p k,
          (∑ i : Fin n, gv1.1 i * gv2.1 i) ^ (2 * j) *
          (∑ c : Fin p, spikeVector gv1.2 c * spikeVector gv2.2 c) ^ (2 * j) ∂μ =
        (∫ g2 : Fin n → ℝ, (∑ i : Fin n, gv1.1 i * g2 i) ^ (2 * j) ∂(gaussVec n)) *
        (∫ v2 : SpikeIndex p k, (∑ c : Fin p, spikeVector gv1.2 c * spikeVector v2 c) ^ (2 * j)
          ∂(uniformSpike p k hkp')) := fun gv1 => by
      dsimp only [μ, shiftLaw]
      exact integral_prod_mul (μ := gaussVec n) (ν := uniformSpike p k hkp')
        (fun g2 : Fin n → ℝ => (∑ i : Fin n, gv1.1 i * g2 i) ^ (2 * j))
        (fun v2 : SpikeIndex p k => (∑ c : Fin p, spikeVector gv1.2 c * spikeVector v2 c) ^ (2 * j))
    simp_rw [hinner_eq]
    dsimp only [μ, shiftLaw]
    rw [integral_prod_mul (μ := gaussVec n) (ν := uniformSpike p k hkp')
      (fun g1 : Fin n → ℝ => ∫ g2 : Fin n → ℝ, (∑ i : Fin n, g1 i * g2 i) ^ (2 * j) ∂(gaussVec n))
      (fun v1 : SpikeIndex p k => ∫ v2 : SpikeIndex p k,
        (∑ c : Fin p, spikeVector v1 c * spikeVector v2 c) ^ (2 * j) ∂(uniformSpike p k hkp'))]
    rw [integral_prod _ hint_g, integral_prod _ (Integrable.of_finite)]
  -- Step 3: Bound the sparse factor `E[(v · v')^{2j}]`
  have hsparse : ∫ vv : SpikeIndex p k × SpikeIndex p k,
        (∑ c : Fin p, spikeVector vv.1 c * spikeVector vv.2 c) ^ (2 * j)
        ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp')) ≤
      Real.exp 1 * (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
        Real.exp (-(A / 2)) := by
    have hpt : ∀ vv : SpikeIndex p k × SpikeIndex p k,
        (∑ c : Fin p, spikeVector vv.1 c * spikeVector vv.2 c) ^ (2 * j) ≤
          (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
            Real.exp (-(A / 2)) * Real.exp (A * (overlapCard vv.1 vv.2 : ℝ)) := by
      intro vv
      have hdot := spikeVector_dot_le_overlap hk vv.1 vv.2
      have h1 : (∑ c : Fin p, spikeVector vv.1 c * spikeVector vv.2 c) ^ (2 * j) ≤
          ((overlapCard vv.1 vv.2 : ℝ) / k) ^ (2 * j) := by
        rw [pow_mul, ← sq_abs, ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) hdot (2 * j)
      by_cases hT : overlapCard vv.1 vv.2 = 0
      · rw [hT, Nat.cast_zero, zero_div, zero_pow (by omega)] at h1
        exact h1.trans (by positivity)
      · have hT1 : (1 : ℝ) ≤ (overlapCard vv.1 vv.2 : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
        have hpow := pow_le_exp_shift hA hT1 hj
        rw [div_eq_mul_inv, mul_pow, mul_comm _ ((k : ℝ)⁻¹ ^ (2 * j))] at h1
        calc _ ≤ (k : ℝ)⁻¹ ^ (2 * j) * (overlapCard vv.1 vv.2 : ℝ) ^ (2 * j) := h1
          _ ≤ (k : ℝ)⁻¹ ^ (2 * j) *
                ((4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
                  Real.exp (A * (overlapCard vv.1 vv.2 : ℝ) - A / 2)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by
              rw [sub_eq_add_neg, Real.exp_add]; ring
    calc _ ≤ ∫ vv : SpikeIndex p k × SpikeIndex p k,
              (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
                Real.exp (-(A / 2)) * Real.exp (A * (overlapCard vv.1 vv.2 : ℝ))
              ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp')) :=
            integral_mono (Integrable.of_finite) (Integrable.of_finite) hpt
      _ = (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
            Real.exp (-(A / 2)) *
            ∫ vv, Real.exp (A * (overlapCard vv.1 vv.2 : ℝ))
              ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp')) := integral_const_mul _ _
      _ ≤ (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
            Real.exp (-(A / 2)) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (overlap_mgf_le_exp_one hk hkp) (by positivity)
      _ = _ := by ring
  -- Step 4: Combine everything and take the `1/(4j)`-th power
  have hgauss := gaussVec_dot_moment_le hj hjn
  have hbound_4j : ∑ b : Fin (2 * j) → Fin N,
        (∫ gv, ∏ m : Fin (2 * j), P (shiftMat lam gv.1 gv.2) (b m) ∂μ) ^ 2 ≤
      lam ^ (2 * j) * (6 * (n : ℝ) * (j : ℝ)) ^ j *
        (Real.exp 1 * (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
          Real.exp (-(A / 2))) := by
    refine hcontr.trans ?_
    rw [hindep]
    have hnn1 : 0 ≤ ∫ gg : (Fin n → ℝ) × (Fin n → ℝ),
        (∑ i : Fin n, gg.1 i * gg.2 i) ^ (2 * j) ∂((gaussVec n).prod (gaussVec n)) :=
      integral_nonneg fun _ => by rw [pow_mul]; positivity
    have hnn2 : 0 ≤ ∫ vv : SpikeIndex p k × SpikeIndex p k,
        (∑ c : Fin p, spikeVector vv.1 c * spikeVector vv.2 c) ^ (2 * j)
        ∂((uniformSpike p k hkp').prod (uniformSpike p k hkp')) :=
      integral_nonneg fun _ => by rw [pow_mul]; positivity
    have h1 := mul_le_mul_of_nonneg_left hgauss (by positivity : 0 ≤ lam ^ (2 * j))
    exact mul_le_mul h1 hsparse hnn2 (by positivity)
  -- Raise to `1/(4j)`
  unfold momentTensorNorm
  set e4j : ℝ := 1 / (4 * (j : ℝ))
  have he4j : 0 < e4j := by positivity
  have hstep1 := rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hbound_4j he4j.le
  -- Simplify RHS^{1/(4j)}
  have hbase_eq :
      lam ^ (2 * j) * (6 * (n : ℝ) * (j : ℝ)) ^ j *
        (Real.exp 1 * (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
          Real.exp (-(A / 2))) =
      ((2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ) *
        (A / (j : ℝ)) ^ (1 / 4 : ℝ) * Real.exp (-(A / (8 * (j : ℝ))))) ^ (4 * j)) *
        Real.exp (1 - (j : ℝ)) := by
    have hM4 : M ^ 4 = (n : ℝ) * lam ^ 2 / ((k : ℝ) ^ 2 * A ^ 3) := by
      unfold M paramM
      rw [← rpow_natCast, ← rpow_mul (by positivity)]
      norm_num; rfl
    have h6_4 : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 6 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hAj4 : ((A / (j : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = A / (j : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul (by positivity)]
      norm_num
    have hpow4 : (2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ) *
        (A / (j : ℝ)) ^ (1 / 4 : ℝ) * Real.exp (-(A / (8 * (j : ℝ))))) ^ 4 =
        16 * 6 * Real.exp (-1) * ((n : ℝ) * lam ^ 2 / ((k : ℝ) ^ 2 * A ^ 3)) *
          (j : ℝ) ^ 4 * (A / (j : ℝ)) * Real.exp (-(A / (2 * (j : ℝ)))) := by
      have he1 : (Real.exp (-(1 / 4 : ℝ))) ^ 4 = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]; push_cast; norm_num
      have he2 : (Real.exp (-(A / (8 * (j : ℝ))))) ^ 4 = Real.exp (-(A / (2 * (j : ℝ)))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc _ = 2 ^ 4 * ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (Real.exp (-(1 / 4 : ℝ))) ^ 4 *
                M ^ 4 * (j : ℝ) ^ 4 * ((A / (j : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 *
                (Real.exp (-(A / (8 * (j : ℝ))))) ^ 4 := by ring
        _ = _ := by rw [h6_4, he1, hM4, hAj4, he2]; norm_num
    conv_rhs => rw [pow_mul, hpow4]
    have heA : (Real.exp (-(A / (2 * (j : ℝ))))) ^ j = Real.exp (-(A / 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hjpos.ne']
    have he1j : (Real.exp (-1)) ^ j * Real.exp (1 - (j : ℝ)) = Real.exp 1 * (Real.exp 1)⁻¹ ^ (2 * j) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg,
        ← Real.exp_add]
      congr 1; push_cast; ring
    simp only [mul_pow, div_pow, heA]
    have hE2j : (Real.exp 1) ^ (2 * j) ≠ 0 := by positivity
    rw [show (16 : ℝ) ^ j * (6 : ℝ) ^ j * (Real.exp (-1)) ^ j *
        ((n : ℝ) ^ j * (lam ^ 2) ^ j / ((k ^ 2) ^ j * (A ^ 3) ^ j)) *
        ((j : ℝ) ^ 4) ^ j * ((A : ℝ) ^ j / (j : ℝ) ^ j) * Real.exp (-(A / 2)) *
        Real.exp (1 - (j : ℝ)) =
        ((Real.exp (-1)) ^ j * Real.exp (1 - (j : ℝ))) *
          ((16 : ℝ) ^ j * (6 : ℝ) ^ j * (n : ℝ) ^ j * (lam ^ 2) ^ j / ((k ^ 2) ^ j * (A ^ 3) ^ j) *
            ((j : ℝ) ^ 4) ^ j * ((A : ℝ) ^ j / (j : ℝ) ^ j) * Real.exp (-(A / 2))) by ring]
    rw [he1j]
    have h4 : (4 : ℝ) ^ (2 * j) = 16 ^ j := by rw [pow_mul]; norm_num
    have hlam2 : (lam ^ 2) ^ j = lam ^ (2 * j) := by rw [← pow_mul]
    have hk2 : ((k : ℝ) ^ 2) ^ j = (k : ℝ) ^ (2 * j) := by rw [← pow_mul]
    have hA3 : A ^ (3 * j) = A ^ j * A ^ (2 * j) := by rw [← pow_add]; congr 1; omega
    have hj4 : ((j : ℝ) ^ 4) ^ j = (j : ℝ) ^ j * (j : ℝ) ^ j * (j : ℝ) ^ (2 * j) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [h4, hlam2, hk2, ← pow_mul A 3 j, hA3, hj4, inv_pow, inv_pow]
    field_simp [hA.ne', hkpos.ne', hjpos.ne', hE2j]
  have hle_rhs : (lam ^ (2 * j) * (6 * (n : ℝ) * (j : ℝ)) ^ j *
      (Real.exp 1 * (k : ℝ)⁻¹ ^ (2 * j) * (4 * (j : ℝ) / (Real.exp 1 * A)) ^ (2 * j) *
        Real.exp (-(A / 2)))) ^ e4j ≤
      2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ) *
        (A / (j : ℝ)) ^ (1 / 4 : ℝ) * Real.exp (-(A / (8 * (j : ℝ)))) := by
    rw [hbase_eq]
    have hexp_le : Real.exp (1 - (j : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    set X := 2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ) *
      (A / (j : ℝ)) ^ (1 / 4 : ℝ) * Real.exp (-(A / (8 * (j : ℝ))))
    have hX : 0 ≤ X := by positivity
    calc (X ^ (4 * j) * Real.exp (1 - (j : ℝ))) ^ e4j
        ≤ (X ^ (4 * j) * 1) ^ e4j :=
          rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hexp_le (by positivity)) he4j.le
      _ = X := by
          rw [mul_one, ← rpow_natCast, ← rpow_mul hX]
          have : ((4 * j : ℕ) : ℝ) * e4j = 1 := by
            unfold e4j; push_cast; field_simp [hjpos.ne']
          rw [this, rpow_one]
  refine hstep1.trans (hle_rhs.trans ?_)
  have hw := weight_exp_absorb (u := A / (j : ℝ)) (div_pos hA hjpos)
  have hmin_eq : min (A / (j : ℝ))⁻¹ (A / (j : ℝ)) = min ((j : ℝ) / A) (A / (j : ℝ)) := by
    rw [inv_div]
  rw [hmin_eq] at hw
  have hCb : 2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * (2 * Real.exp (-(1 / 2 : ℝ))) = Cb := by
    unfold Cb
    have he : Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(3 / 4 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    calc _ = 4 * (6 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [he]
  calc 2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ) *
        (A / (j : ℝ)) ^ (1 / 4 : ℝ) * Real.exp (-(A / (8 * (j : ℝ))))
      = (2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ)) *
          ((A / (j : ℝ)) ^ (1 / 4 : ℝ) * Real.exp (-(A / (j : ℝ) / 8))) := by
        rw [show -(A / (8 * (j : ℝ))) = -(A / (j : ℝ) / 8) by ring]; ring
    _ ≤ (2 * (6 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * M * (j : ℝ)) *
          (2 * Real.exp (-(1 / 2 : ℝ)) * dyadW A (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = Cb * M * (j : ℝ) * dyadW A (j : ℝ) := by
        rw [← hCb]; ring

/-! ### Part 3: Tensor contraction RMS bound -/

/-- Lemma 2(3): For every deterministic tensor `B : (Fin j → Fin N) → (ι → ℝ)`,
`(E[‖B[X^{⊗ j}]‖₂²])^{1/2} ≤ b_j^j ‖B‖_F`. -/
theorem tensor_contraction_rms_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N j : ℕ} {ι : Type*} [Fintype ι] (hj : 1 ≤ j)
    (X : Ω → (Fin N → ℝ))
    (hint : ∀ a b : Fin j → Fin N,
      Integrable (fun ω => (∏ m : Fin j, X ω (a m)) * (∏ m : Fin j, X ω (b m))) μ)
    (B : (Fin j → Fin N) → (ι → ℝ)) :
    Real.sqrt (∫ ω, ∑ α : ι, (∑ a : Fin j → Fin N, B a α * ∏ m : Fin j, X ω (a m)) ^ 2 ∂μ) ≤
      (momentTensorNorm μ X j) ^ j *
        Real.sqrt (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2) := by
  let M : (Fin j → Fin N) × (Fin j → Fin N) → ℝ :=
    fun p => ∫ ω, (∏ m : Fin j, X ω (p.1 m)) * (∏ m : Fin j, X ω (p.2 m)) ∂μ
  let G : (Fin j → Fin N) × (Fin j → Fin N) → ℝ :=
    fun p => ∑ α : ι, B p.1 α * B p.2 α
  -- Expand the integral as `∑_{a, b} M(a, b) G(a, b)`
  have hexp : ∫ ω, ∑ α : ι, (∑ a : Fin j → Fin N, B a α * ∏ m : Fin j, X ω (a m)) ^ 2 ∂μ =
      ∑ p : (Fin j → Fin N) × (Fin j → Fin N), M p * G p := by
    have hpt : ∀ ω, ∑ α : ι, (∑ a : Fin j → Fin N, B a α * ∏ m : Fin j, X ω (a m)) ^ 2 =
        ∑ p : (Fin j → Fin N) × (Fin j → Fin N),
          G p * ((∏ m : Fin j, X ω (p.1 m)) * (∏ m : Fin j, X ω (p.2 m))) := by
      intro ω
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∑ a : Fin j → Fin N, ∑ α : ι, ∑ b : Fin j → Fin N,
          B a α * (∏ m, X ω (a m)) * (B b α * (∏ m, X ω (b m))) =
          ∑ a : Fin j → Fin N, ∑ b : Fin j → Fin N,
            G (a, b) * ((∏ m, X ω (a m)) * (∏ m, X ω (b m))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [G, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hswap]
      exact (Fintype.sum_prod_type (fun p : (Fin j → Fin N) × (Fin j → Fin N) =>
        G p * ((∏ m, X ω (p.1 m)) * ∏ m, X ω (p.2 m)))).symm
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun p _ => (hint p.1 p.2).const_mul _)]
    refine Finset.sum_congr rfl fun p _ => by rw [integral_const_mul, mul_comm]
  -- Reindex `∑ p, M p ^ 2` to `Fin (2 * j) → Fin N`
  have hMsq : ∑ p : (Fin j → Fin N) × (Fin j → Fin N), (M p) ^ 2 =
      ∑ γ : Fin (2 * j) → Fin N, (∫ ω, ∏ m : Fin (2 * j), X ω (γ m) ∂μ) ^ 2 := by
    let e : (Fin j → Fin N) × (Fin j → Fin N) ≃ (Fin (2 * j) → Fin N) :=
      (Equiv.sumArrowEquivProdArrow (Fin j) (Fin j) (Fin N)).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega))) (Equiv.refl (Fin N)))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have heq : ∏ m : Fin (2 * j), X ω (e p m) =
        ∏ s : Fin j ⊕ Fin j, X ω (Sum.elim p.1 p.2 s) := by
      have hbij := Fintype.prod_equiv (finSumFinEquiv.trans (finCongr (by omega : j + j = 2 * j)))
        (fun s => X ω (Sum.elim p.1 p.2 s)) (fun m => X ω (e p m))
        (fun s => by
          change X ω (Sum.elim p.1 p.2 s) =
            X ω (Sum.elim p.1 p.2 ((finSumFinEquiv.trans (finCongr (by omega : j + j = 2 * j))).symm
              ((finSumFinEquiv.trans (finCongr (by omega : j + j = 2 * j))) s)))
          rw [Equiv.symm_apply_apply])
      exact hbij.symm
    change (∏ m : Fin j, X ω (p.1 m)) * (∏ m : Fin j, X ω (p.2 m)) = ∏ m : Fin (2 * j), X ω (e p m)
    rw [heq, Fintype.prod_sum_type]
    rfl
  -- Bound `∑ p, G p ^ 2 ≤ (∑ a, ∑ α, B a α ^ 2)^2` via Cauchy-Schwarz
  have hGsq : ∑ p : (Fin j → Fin N) × (Fin j → Fin N), (G p) ^ 2 ≤
      (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2) ^ 2 := by
    calc ∑ p : (Fin j → Fin N) × (Fin j → Fin N), (G p) ^ 2
        ≤ ∑ p : (Fin j → Fin N) × (Fin j → Fin N),
            (∑ α : ι, (B p.1 α) ^ 2) * (∑ α : ι, (B p.2 α) ^ 2) :=
          Finset.sum_le_sum fun p _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B p.1) (B p.2)
      _ = (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2) ^ 2 := by
          rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Finset.mul_sum Finset.univ (fun b => ∑ α : ι, (B b α) ^ 2) (∑ α : ι, (B a α) ^ 2)).symm
  -- Apply Cauchy-Schwarz to `∑ p, M p * G p`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ M G
  have hnn_int : 0 ≤ ∑ p : (Fin j → Fin N) × (Fin j → Fin N), M p * G p := by
    rw [← hexp]
    exact integral_nonneg fun ω => Finset.sum_nonneg fun α _ => sq_nonneg _
  have hMpow : Real.sqrt (Real.sqrt (∑ γ : Fin (2 * j) → Fin N,
      (∫ ω, ∏ m : Fin (2 * j), X ω (γ m) ∂μ) ^ 2)) = (momentTensorNorm μ X j) ^ j := by
    unfold momentTensorNorm
    set S := ∑ γ : Fin (2 * j) → Fin N, (∫ ω, ∏ m : Fin (2 * j), X ω (γ m) ∂μ) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul hS, ← rpow_natCast, ← rpow_mul hS]
    congr 1
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hj).ne'
    field_simp [hj0]; norm_num
  rw [hexp]
  have h1 : (∑ p, M p * G p) ≤
      Real.sqrt (∑ p, (M p) ^ 2) * (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2) := by
    have hsq1 : (∑ p, M p * G p) ^ 2 ≤
        (Real.sqrt (∑ p, (M p) ^ 2) * (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hGsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact le_of_sq_le_sq hsq1 (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc Real.sqrt (∑ p, M p * G p)
      ≤ Real.sqrt (Real.sqrt (∑ p, (M p) ^ 2) *
          (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (Real.sqrt (∑ p, (M p) ^ 2)) *
          Real.sqrt (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2) :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
    _ = (momentTensorNorm μ X j) ^ j *
          Real.sqrt (∑ a : Fin j → Fin N, ∑ α : ι, (B a α) ^ 2) := by
        rw [hMsq, hMpow]

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
