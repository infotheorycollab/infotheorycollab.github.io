import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.GoodSeed
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TailCancel
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.RadialTail
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TraceControl
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.MatrixCalculusAndBayes
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem 1: Affine-Equivariant Log-Concave Perturbation Barrier (`thm:equivariant`)

Formalizes Theorem 1 (both Part 1 for `S ≡ 1` and Part 2 for random `S ∈ [0, 1]` with
`κ`-doubling):
1. Step 1: Bayes sampling lower bound `n ≥ 0.32 d / α²` (`d ≥ 2`).
2. Step 2: Full `𝔤𝔩_d(ℝ)` covariance score for `q_+ = E[w 1_{V ≠ 0}]`.
3. Step 3: Deterministic-release translation score for `q_0 = E[w 1_{V = 0, ‖b‖₂ ≤ α}]`,
   yielding `n ≥ c κ d L / ε`.
4. Step 4: Translation score for `n ≥ c κ d (L / T_L) / (α ε)` (splitting on `η_b ≤ 1/4`
   vs `η_b > 1/4`), combined with Lemma 3 (`universal_quantile_bound`) to yield
   `n ≥ c (d / α² + κ d (L / T_L) / (α ε) + κ d L / ε)
      ≥ (c / 18) (d / α² + κ d min(√L, √d) / (α ε) + κ d L / ε)`.
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder ENNReal
open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-! ### 1. Linear-Log Pass Weight `w = (1 + 8 log p / L)_+` -/

/-- Linear-log pass weight `w(L, p) = max(0, 1 + 8 log p / L)` for `p > 0`, and `0` for `p ≤ 0`. -/
noncomputable def passWeight (L p : ℝ) : ℝ :=
  if 0 < p then max 0 (1 + 8 * Real.log p / L) else 0

lemma passWeight_nonneg (L p : ℝ) : 0 ≤ passWeight L p := by
  unfold passWeight; split_ifs
  · exact le_max_left 0 _
  · exact le_rfl

lemma passWeight_le_one {L p : ℝ} (hL : 0 < L) (hp1 : p ≤ 1) : passWeight L p ≤ 1 := by
  unfold passWeight; split_ifs with hp
  · refine max_le zero_le_one ?_
    have hlog : Real.log p ≤ 0 := Real.log_nonpos hp.le hp1
    have hdiv : 8 * Real.log p / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
    linarith
  · exact zero_le_one

lemma passWeight_pos_iff {L p : ℝ} (hL : 0 < L) :
    0 < passWeight L p ↔ Real.exp (-L / 8) < p := by
  unfold passWeight
  constructor
  · intro h
    by_cases hp : 0 < p
    · rw [if_pos hp] at h
      have h1 : 0 < 1 + 8 * Real.log p / L := by
        rcases lt_max_iff.mp h with h0 | h1
        · exact absurd h0 (lt_irrefl 0)
        · exact h1
      have h2 : -L / 8 < Real.log p := by
        have := (lt_div_iff₀ hL).mp (by linarith : -1 < 8 * Real.log p / L)
        linarith
      calc Real.exp (-L / 8) < Real.exp (Real.log p) := Real.exp_lt_exp.mpr h2
        _ = p := Real.exp_log hp
    · rw [if_neg hp] at h; exact absurd h (lt_irrefl 0)
  · intro h
    have hp : 0 < p := lt_trans (Real.exp_pos _) h
    rw [if_pos hp]
    refine lt_max_of_lt_right ?_
    have hlog : -L / 8 < Real.log p := by
      rw [← Real.log_exp (-L / 8)]
      exact Real.log_lt_log (Real.exp_pos _) h
    have : -1 < 8 * Real.log p / L := by
      rw [lt_div_iff₀ hL]; linarith
    linarith

lemma passWeight_ge_half_of_gt_third {L p : ℝ} (hL : 64 ≤ L) (hp : (1 / 3 : ℝ) < p) :
    (1 / 2 : ℝ) ≤ passWeight L p := by
  have hp_pos : 0 < p := by linarith
  have hL_pos : 0 < L := by linarith
  unfold passWeight; rw [if_pos hp_pos]
  refine le_max_of_le_right ?_
  have hlog3 : Real.log 3 < 2 := by
    have h3 : (3 : ℝ) < Real.exp 2 := by
      have he := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h3
  have hlogp : -2 < Real.log p := by
    have h1 : Real.log (1 / 3 : ℝ) < Real.log p := Real.log_lt_log (by norm_num) hp
    rw [one_div, Real.log_inv] at h1
    linarith
  have hdiv : -1 / 2 ≤ 8 * Real.log p / L := by
    rw [le_div_iff₀ hL_pos]; nlinarith
  linarith

lemma passWeight_lip {L p p' ε : ℝ} (hL : 0 < L) (hp : 0 < p) (hp' : 0 < p')
    (hlog : |Real.log (p / p')| ≤ 2 * ε) :
    |passWeight L p - passWeight L p'| ≤ 16 * ε / L := by
  unfold passWeight; rw [if_pos hp, if_pos hp']
  have h1 : |max (0 : ℝ) (1 + 8 * Real.log p / L) - max (0 : ℝ) (1 + 8 * Real.log p' / L)| ≤
      |(1 + 8 * Real.log p / L) - (1 + 8 * Real.log p' / L)| := by
    set x := 1 + 8 * Real.log p / L
    set y := 1 + 8 * Real.log p' / L
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [max_eq_right, max_eq_left, hx, hy, sub_self, abs_zero, abs_nonneg]
    · exact le_rfl
    · rw [sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
  have h2 : (1 + 8 * Real.log p / L) - (1 + 8 * Real.log p' / L) =
      (8 / L) * Real.log (p / p') := by
    rw [Real.log_div hp.ne' hp'.ne']; ring
  calc |max (0 : ℝ) (1 + 8 * Real.log p / L) - max (0 : ℝ) (1 + 8 * Real.log p' / L)|
      ≤ |(8 / L) * Real.log (p / p')| := by rwa [← h2]
    _ = (8 / L) * |Real.log (p / p')| := by rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ (8 / L) * (2 * ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 16 * ε / L := by ring

lemma measurable_passWeight (L : ℝ) : Measurable (passWeight L) := by
  unfold passWeight
  have h1 : Measurable (fun p : ℝ => 1 + 8 * Real.log p / L) :=
    measurable_const.add ((measurable_const.mul Real.measurable_log).div_const L)
  have h2 : Measurable (fun p : ℝ => max (0 : ℝ) (1 + 8 * Real.log p / L)) :=
    (continuous_const.max continuous_id).measurable.comp h1
  exact Measurable.ite (measurableSet_Ioi (a := (0 : ℝ))) h2 measurable_const

/-! ### 2. Standard Gaussian Moments & Independent-Copy Replacement -/

lemma measurable_integral_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (fun a => ∫ b, f (a, b) ∂ν) :=
  (StronglyMeasurable.integral_prod_right (f := fun a b => f (a, b)) hf.stronglyMeasurable).measurable

lemma psd_quad_le_trace_mul_normSq {d : ℕ} {M : Mat d} (hM : M.PosSemidef) (v : Vec d) :
    dot v (M.mulVec v) ≤ M.trace * euclidNormSq v := by
  have h1 : dot v (M.mulVec v) ≤ (∑ j : Fin d, |v j| * Real.sqrt (M j j)) ^ 2 := by
    have hexp : (∑ j : Fin d, |v j| * Real.sqrt (M j j)) ^ 2 =
        ∑ j : Fin d, ∑ a : Fin d, (|v j| * Real.sqrt (M j j)) * (|v a| * Real.sqrt (M a a)) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hexp]
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    have hsq := psd_entry_sq_le hM j a
    have habs : |M j a| ≤ Real.sqrt (M j j) * Real.sqrt (M a a) := by
      rw [← Real.sqrt_mul (psd_diag_nonneg hM j)]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hsq)
    calc v j * (M j a * v a) ≤ |v j * (M j a * v a)| := le_abs_self _
      _ = |v j| * (|M j a| * |v a|) := by rw [abs_mul, abs_mul]
      _ ≤ |v j| * ((Real.sqrt (M j j) * Real.sqrt (M a a)) * |v a|) := by
          gcongr
      _ = |v j| * Real.sqrt (M j j) * (|v a| * Real.sqrt (M a a)) := by ring
  have hcs : (∑ j : Fin d, |v j| * Real.sqrt (M j j)) ^ 2 ≤
      (∑ j : Fin d, |v j| ^ 2) * (∑ j : Fin d, (Real.sqrt (M j j)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |v j|) (fun j => Real.sqrt (M j j))
  have hsq1 : ∑ j : Fin d, |v j| ^ 2 = euclidNormSq v := by
    unfold euclidNormSq; exact Finset.sum_congr rfl fun j _ => sq_abs (v j)
  have hsq2 : ∑ j : Fin d, (Real.sqrt (M j j)) ^ 2 = M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (psd_diag_nonneg hM j)
  rw [hsq1, hsq2, mul_comm] at hcs
  exact le_trans h1 hcs

lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma stdGaussian_mean_zero {d : ℕ} (a : Fin d) :
    ∫ x : Vec d, x a ∂(stdGaussian d) = 0 := by
  have hmp : MeasurePreserving (fun x : Vec d => x a) (stdGaussian d) (ProbabilityTheory.gaussianReal 0 1) := by
    unfold stdGaussian
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) a
  have h : (∫ t : ℝ, t ∂(ProbabilityTheory.gaussianReal 0 1)) = ∫ x : Vec d, x a ∂(stdGaussian d) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply a).aemeasurable
          (by rw [hmp.map_eq]; exact (measurable_id : Measurable (fun t : ℝ => t)).aestronglyMeasurable)]
  have h0 : ∫ t : ℝ, t ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
    simpa using ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  exact h.symm.trans h0

lemma stdGaussian_sq_integral {d : ℕ} (a : Fin d) :
    ∫ x : Vec d, (x a) ^ 2 ∂(stdGaussian d) = 1 := by
  have hmp : MeasurePreserving (fun x : Vec d => x a) (stdGaussian d) (ProbabilityTheory.gaussianReal 0 1) := by
    unfold stdGaussian
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) a
  have h : (∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) = ∫ x : Vec d, (x a) ^ 2 ∂(stdGaussian d) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply a).aemeasurable
          (by rw [hmp.map_eq]; exact ((measurable_id : Measurable (fun t : ℝ => t)).pow_const 2).aestronglyMeasurable)]
  have h1 : ∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)] at hv
    simp only [ProbabilityTheory.integral_id_gaussianReal, sub_zero, NNReal.coe_one, id_eq] at hv
    exact hv
  exact h.symm.trans h1

lemma stdGaussian_integrable_coord {d : ℕ} (a : Fin d) :
    Integrable (fun x : Vec d => x a) (stdGaussian d) := by
  have hmp : MeasurePreserving (fun x : Vec d => x a) (stdGaussian d) (ProbabilityTheory.gaussianReal 0 1) := by
    unfold stdGaussian
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) a
  have hint : Integrable (fun t : ℝ => t) (ProbabilityTheory.gaussianReal 0 1) := by
    have h1 := integrable_exp_mul_sq_gaussianReal (c := 1 / 4) (by norm_num)
    refine h1.mono' (measurable_id : Measurable (fun t : ℝ => t)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    have hexp : (1 / 4 : ℝ) * t ^ 2 + 1 ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) := Real.add_one_le_exp _
    have habs : |t| ≤ 1 + (1 / 4 : ℝ) * t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 2)]
    linarith
  have hmap := hmp.map_eq
  rw [← hmap] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable (measurable_pi_apply a).aemeasurable).mp hint

lemma stdGaussian_integrable_sq {d : ℕ} (a : Fin d) :
    Integrable (fun x : Vec d => (x a) ^ 2) (stdGaussian d) := by
  have hmp : MeasurePreserving (fun x : Vec d => x a) (stdGaussian d) (ProbabilityTheory.gaussianReal 0 1) := by
    unfold stdGaussian
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) a
  have hint : Integrable (fun t : ℝ => t ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
    have h1 := (integrable_exp_mul_sq_gaussianReal (c := 1 / 4) (by norm_num)).const_mul 4
    refine h1.mono' ((measurable_id : Measurable (fun t : ℝ => t)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    have hexp : (1 / 4 : ℝ) * t ^ 2 + 1 ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) := Real.add_one_le_exp _
    linarith
  have hmap := hmp.map_eq
  rw [← hmap] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable (measurable_pi_apply a).aemeasurable).mp hint

lemma stdGaussian_integrable_mul {d : ℕ} (j a : Fin d) :
    Integrable (fun x : Vec d => x j * x a) (stdGaussian d) := by
  have hdom : Integrable (fun x : Vec d => ((x j) ^ 2 + (x a) ^ 2) / 2) (stdGaussian d) :=
    ((stdGaussian_integrable_sq j).add (stdGaussian_integrable_sq a)).div_const 2
  refine hdom.mono' (((measurable_pi_apply j).mul (measurable_pi_apply a)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (x j), sq_abs (x a), sq_nonneg (|x j| - |x a|)]

lemma stdGaussian_cov {d : ℕ} (j a : Fin d) :
    ∫ x : Vec d, x j * x a ∂(stdGaussian d) = if j = a then 1 else 0 := by
  by_cases hja : j = a
  · subst hja; simp only [ite_true, ← sq]; exact stdGaussian_sq_integral j
  · simp only [hja, ite_false]
    -- Under stdGaussian d, negate coordinate j: measure-preserving map flipping x j ↦ -x j
    have hmp_neg : MeasurePreserving (fun t : ℝ => -t) (ProbabilityTheory.gaussianReal 0 1)
        (ProbabilityTheory.gaussianReal 0 1) := by
      refine ⟨measurable_neg, ?_⟩
      have h := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
      simpa using h
    let flip : Vec d → Vec d := fun x i => if i = j then -x i else x i
    have hflip_meas : Measurable flip :=
      measurable_pi_iff.mpr fun i => by
        dsimp only [flip]; split_ifs
        · exact (measurable_pi_apply i).neg
        · exact measurable_pi_apply i
    have hmp_flip : MeasurePreserving flip (stdGaussian d) (stdGaussian d) := by
      refine ⟨hflip_meas, ?_⟩
      unfold stdGaussian
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hflip_meas (MeasurableSet.univ_pi hs)]
      have hpre : flip ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i : Fin d => if i = j then (fun t : ℝ => -t) ⁻¹' s i else s i) := by
        ext x; simp only [mem_preimage, mem_pi, mem_univ, forall_const, flip]
        refine forall_congr' fun i => ?_
        split_ifs <;> rfl
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs
      · rw [← Measure.map_apply measurable_neg (hs i), hmp_neg.map_eq]
      · rfl
    have hneg : ∫ x : Vec d, x j * x a ∂(stdGaussian d) =
        -(∫ x : Vec d, x j * x a ∂(stdGaussian d)) := by
      have h1 : (∫ x : Vec d, x j * x a ∂(stdGaussian d)) = ∫ x : Vec d, flip x j * flip x a ∂(stdGaussian d) := by
        conv_lhs => rw [← hmp_flip.map_eq]
        exact integral_map hflip_meas.aemeasurable
          (by rw [hmp_flip.map_eq]; exact ((measurable_pi_apply j).mul (measurable_pi_apply a)).aestronglyMeasurable)
      have h2 : (fun x : Vec d => flip x j * flip x a) = fun x : Vec d => -(x j * x a) := by
        ext x; simp [flip, Ne.symm hja]
      exact h1.trans (by rw [h2, integral_neg])
    linarith

lemma stdGaussian_euclidNormSq_integral (d : ℕ) :
    ∫ x : Vec d, euclidNormSq x ∂(stdGaussian d) = (d : ℝ) := by
  unfold euclidNormSq
  rw [integral_finset_sum' _ fun j _ => stdGaussian_integrable_sq j]
  simp [stdGaussian_sq_integral]

lemma stdGaussian_integrable_euclidNorm (d : ℕ) :
    Integrable (fun x : Vec d => euclidNorm x) (stdGaussian d) := by
  have hdom : Integrable (fun x : Vec d => (1 : ℝ) + euclidNormSq x) (stdGaussian d) :=
    (integrable_const (1 : ℝ)).add (integrable_finset_sum' _ fun j _ => stdGaussian_integrable_sq j)
  have hm : Measurable (fun x : Vec d => euclidNorm x) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2)
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (euclidNorm_nonneg x)]
  nlinarith [euclidNorm_nonneg x, euclidNorm_sq x]

lemma stdGaussian_euclidNorm_integral_le (d : ℕ) :
    ∫ x : Vec d, euclidNorm x ∂(stdGaussian d) ≤ Real.sqrt (d : ℝ) := by
  have hnn : 0 ≤ ∫ x : Vec d, euclidNorm x ∂(stdGaussian d) :=
    integral_nonneg fun x => euclidNorm_nonneg x
  -- Cauchy-Schwarz: (∫ ‖x‖)² ≤ (∫ 1) * (∫ ‖x‖²) = d via 0 ≤ ∫ (‖x‖ - t)²
  have hsq : (∫ x : Vec d, euclidNorm x ∂(stdGaussian d)) ^ 2 ≤ (d : ℝ) := by
    set m : ℝ := ∫ x : Vec d, euclidNorm x ∂(stdGaussian d)
    have h0 : 0 ≤ ∫ x : Vec d, (euclidNorm x - m) ^ 2 ∂(stdGaussian d) :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x : Vec d => (euclidNorm x - m) ^ 2) =
        fun x => euclidNormSq x - 2 * m * euclidNorm x + m ^ 2 := by
      ext x; rw [← euclidNorm_sq x]; ring
    rw [hexp] at h0
    have hint1 : Integrable (fun x : Vec d => euclidNormSq x) (stdGaussian d) :=
      integrable_finset_sum' _ fun j _ => stdGaussian_integrable_sq j
    have hint2 : Integrable (fun x : Vec d => 2 * m * euclidNorm x) (stdGaussian d) :=
      (stdGaussian_integrable_euclidNorm d).const_mul (2 * m)
    have hint12 : Integrable (fun x : Vec d => euclidNormSq x - 2 * m * euclidNorm x) (stdGaussian d) :=
      hint1.sub hint2
    rw [integral_add hint12 (integrable_const _),
        integral_sub hint1 hint2, integral_const_mul, integral_const,
        stdGaussian_euclidNormSq_integral, Measure.real_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul] at h0
    change 0 ≤ (d : ℝ) - 2 * m * m + m ^ 2 at h0
    nlinarith
  have hsqrt_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

lemma stdGaussian_quadForm_integral {d : ℕ} (M : Mat d) :
    ∫ x : Vec d, dot x (M.mulVec x) ∂(stdGaussian d) = M.trace := by
  have hrew : (fun x : Vec d => dot x (M.mulVec x)) =
      fun x => ∑ j : Fin d, ∑ a : Fin d, M j a * (x j * x a) := by
    ext x
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hrew, integral_finset_sum' _ fun j _ => integrable_finset_sum' _ fun a _ =>
        (stdGaussian_integrable_mul j a).const_mul (M j a)]
  trans ∑ j : Fin d, M j j
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum' _ fun a _ => (stdGaussian_integrable_mul j a).const_mul (M j a)]
    simp_rw [integral_const_mul, stdGaussian_cov]
    simp
  · rfl

lemma stdGaussian_sqrt_quadForm_le {d : ℕ} {M : Mat d} (hM : M.PosSemidef) :
    ∫ x : Vec d, Real.sqrt (dot x (M.mulVec x)) ∂(stdGaussian d) ≤ Real.sqrt M.trace := by
  have hnn : 0 ≤ ∫ x : Vec d, Real.sqrt (dot x (M.mulVec x)) ∂(stdGaussian d) :=
    integral_nonneg fun x => Real.sqrt_nonneg _
  have hint_q : Integrable (fun x : Vec d => dot x (M.mulVec x)) (stdGaussian d) := by
    have hrew : (fun x : Vec d => dot x (M.mulVec x)) =
        fun x => ∑ j : Fin d, ∑ a : Fin d, M j a * (x j * x a) := by
      ext x; simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hrew]
    exact integrable_finset_sum' _ fun j _ => integrable_finset_sum' _ fun a _ =>
      (stdGaussian_integrable_mul j a).const_mul (M j a)
  have hint_s : Integrable (fun x : Vec d => Real.sqrt (dot x (M.mulVec x))) (stdGaussian d) := by
    have hdom : Integrable (fun x : Vec d => 1 + dot x (M.mulVec x)) (stdGaussian d) :=
      (integrable_const 1).add hint_q
    have hm : Measurable (fun x : Vec d => Real.sqrt (dot x (M.mulVec x))) := by
      refine Real.continuous_sqrt.measurable.comp ?_
      refine Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul ?_
      exact (measurable_pi_apply j).comp (measurable_mulVec M)
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hq_nn : 0 ≤ dot x (M.mulVec x) := psd_quadForm_nonneg hM x
    nlinarith [Real.sqrt_nonneg (dot x (M.mulVec x)), Real.sq_sqrt hq_nn]
  have hsq : (∫ x : Vec d, Real.sqrt (dot x (M.mulVec x)) ∂(stdGaussian d)) ^ 2 ≤ M.trace := by
    set m : ℝ := ∫ x : Vec d, Real.sqrt (dot x (M.mulVec x)) ∂(stdGaussian d)
    have h0 : 0 ≤ ∫ x : Vec d, (Real.sqrt (dot x (M.mulVec x)) - m) ^ 2 ∂(stdGaussian d) :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x : Vec d => (Real.sqrt (dot x (M.mulVec x)) - m) ^ 2) =
        fun x => dot x (M.mulVec x) - 2 * m * Real.sqrt (dot x (M.mulVec x)) + m ^ 2 := by
      ext x; rw [sub_sq, Real.sq_sqrt (psd_quadForm_nonneg hM x)]; ring
    rw [hexp] at h0
    have hint12 : Integrable (fun x : Vec d => dot x (M.mulVec x) - 2 * m * Real.sqrt (dot x (M.mulVec x))) (stdGaussian d) :=
      hint_q.sub (hint_s.const_mul (2 * m))
    rw [integral_add hint12 (integrable_const _),
        integral_sub hint_q (hint_s.const_mul (2 * m)), integral_const_mul, integral_const,
        stdGaussian_quadForm_integral, Measure.real_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul] at h0
    change 0 ≤ M.trace - 2 * m * m + m ^ 2 at h0
    nlinarith
  have hsqrt_sq : (Real.sqrt M.trace) ^ 2 = M.trace := Real.sq_sqrt (psd_trace_nonneg hM)
  nlinarith [Real.sqrt_nonneg M.trace]

lemma stdGaussian_abs_dot_le {d : ℕ} (u : Vec d) :
    ∫ x : Vec d, |dot u x| ∂(stdGaussian d) ≤ euclidNorm u := by
  have hM : (Matrix.of fun i j : Fin d => u i * u j).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
      have h : ∑ i : Fin d, v i * ∑ j : Fin d, u i * u j * v j = (dot u v) ^ 2 := by
        rw [sq, dot, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h]; exact sq_nonneg _
  have hrew : (fun x : Vec d => |dot u x|) =
      fun x => Real.sqrt (dot x ((Matrix.of fun i j : Fin d => u i * u j).mulVec x)) := by
    ext x
    have hq : dot x ((Matrix.of fun i j : Fin d => u i * u j).mulVec x) = (dot u x) ^ 2 := by
      simp only [dot, Matrix.mulVec, dotProduct, Matrix.of_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Real.sqrt_sq_eq_abs]
  have htr : (Matrix.of fun i j : Fin d => u i * u j).trace = euclidNormSq u := by
    simp [Matrix.trace, euclidNormSq, sq]
  rw [hrew, euclidNorm, ← htr]
  exact stdGaussian_sqrt_quadForm_le hM

/-! ### 3. Independent-Copy Replacement on `gaussianSampleMeasure n d 0 1` -/

lemma gaussianMeasure_zero_one (d : ℕ) : gaussianMeasure (0 : Vec d) 1 = stdGaussian d := by
  unfold gaussianMeasure
  have : (fun z : Vec d => (0 : Vec d) + (1 : Mat d).mulVec z) = id := by
    ext z i; simp [Matrix.one_mulVec]
  rw [this, Measure.map_id]

lemma gaussianSampleMeasure_zero_one (n d : ℕ) :
    gaussianSampleMeasure n d 0 1 = Measure.pi (fun _ : Fin n => stdGaussian d) := by
  unfold gaussianSampleMeasure; simp_rw [gaussianMeasure_zero_one]

/-- Swapping entry `i` of `D` with an independent draw `x'` preserves
`(gaussianSampleMeasure n d 0 1).prod (stdGaussian d)`. -/
lemma measurePreserving_swap_coord {n d : ℕ} (i : Fin n) :
    MeasurePreserving
      (fun p : (Fin n → Vec d) × Vec d => (Function.update p.1 i p.2, p.1 i))
      ((gaussianSampleMeasure n d 0 1).prod (stdGaussian d))
      ((gaussianSampleMeasure n d 0 1).prod (stdGaussian d)) := by
  rw [gaussianSampleMeasure_zero_one]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Vec d) i
  let μ_rest : Measure (Fin m → Vec d) := Measure.pi (fun _ : Fin m => stdGaussian d)
  let μ0 : Measure (Fin (m + 1) → Vec d) := Measure.pi (fun _ : Fin (m + 1) => stdGaussian d)
  have hmp_e : MeasurePreserving e μ0 ((stdGaussian d).prod μ_rest) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGaussian d) i
  -- Factor swap through e × id: ((x_i, x_rest), x') ↦ ((x', x_rest), x_i)
  let Φ : (Vec d × (Fin m → Vec d)) × Vec d → (Vec d × (Fin m → Vec d)) × Vec d :=
    fun q => ((q.2, q.1.2), q.1.1)
  have hmp_Φ : MeasurePreserving Φ (((stdGaussian d).prod μ_rest).prod (stdGaussian d))
      (((stdGaussian d).prod μ_rest).prod (stdGaussian d)) := by
    refine ⟨by fun_prop, ?_⟩
    symm
    refine Measure.prod_eq (μ := (stdGaussian d).prod μ_rest) (ν := stdGaussian d) fun S T hS hT => ?_
    rw [Measure.map_apply (by fun_prop) (hS.prod hT)]
    -- Use lintegral / prod_apply
    have hpre : Φ ⁻¹' (S ×ˢ T) =
        {q : (Vec d × (Fin m → Vec d)) × Vec d | q.1.1 ∈ T ∧ (q.2, q.1.2) ∈ S} := by
      ext ⟨⟨a, b⟩, c⟩; simp [Φ, and_comm]
    rw [hpre, Measure.prod_apply (by
      exact (measurableSet_preimage (measurable_fst.comp measurable_fst) hT).inter
        (measurableSet_preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hS))]
    have hsec : ∀ ab : Vec d × (Fin m → Vec d),
        (stdGaussian d) (Prod.mk ab ⁻¹' {q | q.1.1 ∈ T ∧ (q.2, q.1.2) ∈ S}) =
        T.indicator (fun _ => (stdGaussian d) {c : Vec d | (c, ab.2) ∈ S}) ab.1 := by
      intro ⟨a, b⟩
      by_cases ha : a ∈ T
      · rw [Set.indicator_of_mem ha]; congr 1; ext c; simp [ha]
      · rw [Set.indicator_of_notMem ha]; simp [ha]
    simp_rw [hsec]
    rw [lintegral_prod _ (by
      have hm_s : Measurable (fun b : Fin m → Vec d => (stdGaussian d) {c : Vec d | (c, b) ∈ S}) := by
        have hrew : (fun b : Fin m → Vec d => (stdGaussian d) {c : Vec d | (c, b) ∈ S}) =
            fun b => ∫⁻ c : Vec d, S.indicator (1 : Vec d × (Fin m → Vec d) → ℝ≥0∞) (c, b) ∂(stdGaussian d) := by
          ext b
          have hs_b : MeasurableSet {c : Vec d | (c, b) ∈ S} :=
            hS.preimage (measurable_id.prodMk measurable_const)
          rw [← lintegral_indicator_one hs_b]
          refine lintegral_congr fun c => ?_
          by_cases hc : (c, b) ∈ S <;> simp [hc]
        rw [hrew]
        exact Measurable.lintegral_prod_left' (measurable_const.indicator hS)
      have heq : (fun x : Vec d × (Fin m → Vec d) => T.indicator (fun _ => (stdGaussian d) {c : Vec d | (c, x.2) ∈ S}) x.1) =
          (Prod.fst ⁻¹' T).indicator (fun x => (stdGaussian d) {c : Vec d | (c, x.2) ∈ S}) := by
        ext ⟨a, b⟩; by_cases ha : a ∈ T <;> simp [ha]
      rw [heq]
      exact ((hm_s.comp measurable_snd).indicator (measurableSet_preimage measurable_fst hT)).aemeasurable)]
    have hinner : ∀ a : Vec d,
        (∫⁻ b : Fin m → Vec d, T.indicator (fun _ => (stdGaussian d) {c : Vec d | (c, b) ∈ S}) a ∂μ_rest) =
        T.indicator (fun _ => ((stdGaussian d).prod μ_rest) S) a := by
      intro a
      by_cases ha : a ∈ T
      · rw [Set.indicator_of_mem ha]
        simp_rw [Set.indicator_of_mem ha]
        rw [Measure.prod_apply_symm hS]; rfl
      · rw [Set.indicator_of_notMem ha]
        simp_rw [Set.indicator_of_notMem ha, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator_const hT, mul_comm]
  have hcomp : (fun p : (Fin (m + 1) → Vec d) × Vec d => (Function.update p.1 i p.2, p.1 i)) =
      (e.symm.prodCongr (MeasurableEquiv.refl (Vec d))) ∘ Φ ∘ (e.prodCongr (MeasurableEquiv.refl (Vec d))) := by
    funext ⟨D, x'⟩
    apply Prod.ext
    · funext k
      change Function.update D i x' k = e.symm (x', (e D).2) k
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        exact (Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => Vec d) k x' (e D).2).symm
      · rw [Function.update_of_ne hki]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have h1 : e.symm (x', (e D).2) (i.succAbove j) = (e D).2 j :=
          Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => Vec d) i x' (e D).2 j
        rw [h1]; rfl
    · rfl
  rw [hcomp]
  exact ((hmp_e.symm.prod (MeasurePreserving.id _)).comp hmp_Φ).comp (hmp_e.prod (MeasurePreserving.id _))

/-- Zero-mean decoupling for independent-copy replacement:
if `φ : Vec d → ℝ` is integrable with `∫ x, φ x ∂(stdGaussian d) = 0`, and
`h : (Fin n → Vec d) → ℝ` is bounded measurable, then
`∫ D, φ (D i) * h D ∂μ0 = ∫ p, φ (p.1 i) * (h p.1 - h (Function.update p.1 i p.2)) ∂(μ0.prod (stdGaussian d))`. -/
lemma integral_mul_eq_integral_replace_sub {n d : ℕ} (i : Fin n)
    {φ : Vec d → ℝ} (hφ_int : Integrable φ (stdGaussian d)) (hφ_zero : ∫ x, φ x ∂(stdGaussian d) = 0)
    {h : (Fin n → Vec d) → ℝ} {B : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ D, |h D| ≤ B) :
    (∫ D, φ (D i) * h D ∂(gaussianSampleMeasure n d 0 1)) =
    ∫ p : (Fin n → Vec d) × Vec d, φ (p.1 i) * (h p.1 - h (Function.update p.1 i p.2))
      ∂((gaussianSampleMeasure n d 0 1).prod (stdGaussian d)) := by
  let μ0 := gaussianSampleMeasure n d 0 1
  haveI : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hh_bdd 0)
  have hφi_int : Integrable (fun D : Fin n → Vec d => φ (D i)) μ0 := by
    have hmp : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
      dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
    exact hmp.integrable_comp_of_integrable hφ_int
  have hint1 : Integrable (fun p : (Fin n → Vec d) × Vec d => φ (p.1 i) * h p.1) (μ0.prod (stdGaussian d)) := by
    have h1 : Integrable (fun D : Fin n → Vec d => φ (D i) * h D) μ0 := by
      refine (hφi_int.norm.const_mul B).mono' (hφi_int.aestronglyMeasurable.mul hh_meas.aestronglyMeasurable)
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hh_bdd D) (abs_nonneg _)
    exact h1.comp_fst (stdGaussian d)
  have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
  have hint2 : Integrable (fun p : (Fin n → Vec d) × Vec d => φ (p.1 i) * h (Function.update p.1 i p.2))
      (μ0.prod (stdGaussian d)) := by
    have hbase : Integrable (fun p : (Fin n → Vec d) × Vec d => φ p.2 * h p.1) (μ0.prod (stdGaussian d)) := by
      have hh_int : Integrable h μ0 :=
        Integrable.of_bound hh_meas.aestronglyMeasurable B (ae_of_all _ fun D => hh_bdd D)
      have hmul := hh_int.mul_prod hφ_int
      convert hmul using 1; ext p; ring
    exact hmp_sw.integrable_comp_of_integrable hbase
  have hzero : (∫ p : (Fin n → Vec d) × Vec d, φ (p.1 i) * h (Function.update p.1 i p.2)
      ∂(μ0.prod (stdGaussian d))) = 0 := by
    have hbase_aesm : AEStronglyMeasurable (fun p : (Fin n → Vec d) × Vec d => φ p.2 * h p.1)
        (μ0.prod (stdGaussian d)) :=
      (hφ_int.aestronglyMeasurable.comp_snd).mul (hh_meas.aestronglyMeasurable.comp_fst)
    have h1 := integral_map hmp_sw.measurable.aemeasurable (by rwa [hmp_sw.map_eq])
    rw [hmp_sw.map_eq] at h1
    change (∫ p : (Fin n → Vec d) × Vec d, φ (p.1 i) * h (Function.update p.1 i p.2)
      ∂(μ0.prod (stdGaussian d))) = _
    rw [← h1]
    have hprod : (∫ p : (Fin n → Vec d) × Vec d, φ p.2 * h p.1 ∂(μ0.prod (stdGaussian d))) =
        (∫ D : Fin n → Vec d, h D ∂μ0) * (∫ x : Vec d, φ x ∂(stdGaussian d)) := by
      have hswap : (fun p : (Fin n → Vec d) × Vec d => φ p.2 * h p.1) = fun p => h p.1 * φ p.2 := by
        ext p; ring
      rw [hswap]
      exact MeasureTheory.integral_prod_mul h φ
    rw [hprod, hφ_zero, mul_zero]
  have hfirst : (∫ p : (Fin n → Vec d) × Vec d, φ (p.1 i) * h p.1 ∂(μ0.prod (stdGaussian d))) =
      ∫ D : Fin n → Vec d, φ (D i) * h D ∂μ0 := by
    rw [integral_prod _ hint1]
    simp [integral_const]
  have hsub : (fun p : (Fin n → Vec d) × Vec d => φ (p.1 i) * (h p.1 - h (Function.update p.1 i p.2))) =
      fun p => φ (p.1 i) * h p.1 - φ (p.1 i) * h (Function.update p.1 i p.2) := by
    ext p; ring
  rw [hsub, integral_sub hint1 hint2, hfirst, hzero, sub_zero]

/-! ### 4. Equivariant Stein Identity Helpers (Translation, Shear, Diagonal) -/

/-- General dominated-convergence differentiation identity for a constant-expectation path
`t ↦ ∫ D, g t D ∂μ_t = const` where `μ_t = μ0.withDensity (ofReal ∘ dens t)`:
if `g t D` is uniformly bounded by `B`, `∂_t g t D` is uniformly bounded by `B'` on `|t| < δ`,
`dens t D` is dominated by `K * exp((1/4) ∑ ‖D_i‖₂²)` on `|t| < δ` with `dens 0 D = 1`,
and `t ↦ ∫ D, g 0 D ∂μ_t` has derivative `S0` at `0`, then `∫ D, (-g' 0 D) ∂μ0 = S0`. -/
lemma equivariant_stein_of_const_expectation {n d : ℕ}
    {μt : ℝ → Measure (Fin n → Vec d)}
    {dens : ℝ → (Fin n → Vec d) → ℝ}
    {g g' : ℝ → (Fin n → Vec d) → ℝ}
    {δ B B' K S0 : ℝ} (hδ : 0 < δ)
    (hμ_wd : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      μt t = (gaussianSampleMeasure n d 0 1).withDensity (fun D => ENNReal.ofReal (dens t D)))
    (hdens_pos : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ D, 0 < dens t D)
    (hdens_meas : ∀ t ∈ Metric.ball (0 : ℝ) δ, Measurable (dens t))
    (hdens_0 : ∀ D, dens 0 D = 1)
    (hdens_cont : ∀ D, Filter.Tendsto (fun t => dens t D) (nhds 0) (nhds 1))
    (hdens_dom : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ D,
      dens t D ≤ K * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i)))
    (hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) δ, Measurable (g t))
    (hg0_bdd : ∀ D, |g 0 D| ≤ B)
    (hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s => g s D) (g' t D) t)
    (hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) δ, |g' t D| ≤ B')
    (hconst : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∫ D, g t D ∂(μt t) = ∫ D, g 0 D ∂(gaussianSampleMeasure n d 0 1))
    (hstein : HasDerivAt (fun t => ∫ D, g 0 D ∂(μt t)) S0 0) :
    (∫ D, -(g' 0 D) ∂(gaussianSampleMeasure n d 0 1)) = S0 := by
  let μ0 := gaussianSampleMeasure n d 0 1
  haveI : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hg0_bdd 0)
  have hB'_nn : 0 ≤ B' := le_trans (abs_nonneg _) (hg'_bdd 0 0 (Metric.mem_ball_self hδ))
  have hK_nn : 0 ≤ K := by
    have h1 := hdens_dom 0 (Metric.mem_ball_self hδ) 0
    rw [hdens_0 0] at h1
    have hexp : 0 < Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq ((0 : Fin n → Vec d) i)) :=
      Real.exp_pos _
    nlinarith
  -- Mean Value Theorem bound: |g t D - g 0 D| ≤ B' * |t| on ball 0 δ
  have hmvt : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) δ, |g t D - g 0 D| ≤ B' * |t| := by
    intro D t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => g s D) (f' := fun s => g' s D) (s := Metric.ball (0 : ℝ) δ) (C := B')
      (fun s hs => (hg_diff D s hs).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hg'_bdd D s hs)
      (convex_ball 0 δ) (Metric.mem_ball_self hδ) ht
    simpa [Real.norm_eq_abs, sub_zero] using h
  -- Rewrite ∫ g t ∂μt t = ∫ g t * dens t ∂μ0
  have hint_wd : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ h : (Fin n → Vec d) → ℝ,
      (∫ D, h D ∂(μt t)) = ∫ D, h D * dens t D ∂μ0 := by
    intro t ht h
    dsimp only [μ0]
    have hm_oe : Measurable (fun D : Fin n → Vec d => ENNReal.ofReal (dens t D)) :=
      ENNReal.measurable_ofReal.comp (hdens_meas t ht)
    rw [hμ_wd t ht, integral_withDensity_eq_integral_toReal_smul hm_oe
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hdens_pos t ht D).le, mul_comm]
  have hdiff_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 →
      t⁻¹ * ((∫ D, g 0 D ∂(μt t)) - (∫ D, g 0 D ∂μ0)) +
        (∫ D, ((g t D - g 0 D) / t) * dens t D ∂μ0) = 0 := by
    intro t ht ht0
    have hint_g0 : Integrable (fun D => g 0 D * dens t D) μ0 := by
      refine (integrable_exp_quarter_sample.const_mul (B * K)).mono'
        (((hg_meas 0 (Metric.mem_ball_self hδ)).mul (hdens_meas t ht)).aestronglyMeasurable)
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hdens_pos t ht D)]
      calc |g 0 D| * dens t D
          ≤ B * (K * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))) :=
            mul_le_mul (hg0_bdd D) (hdens_dom t ht D) (hdens_pos t ht D).le hB_nn
        _ = (B * K) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i)) := by ring
    have hint_gt : Integrable (fun D => g t D * dens t D) μ0 := by
      refine (integrable_exp_quarter_sample.const_mul ((B + B' * δ) * K)).mono'
        (((hg_meas t ht).mul (hdens_meas t ht)).aestronglyMeasurable)
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hdens_pos t ht D)]
      have ht_lt : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hgt_le : |g t D| ≤ B + B' * δ := by
        have h1 : |g t D| ≤ |g t D - g 0 D| + |g 0 D| := by
          have := abs_sub_le (g t D) (g 0 D) 0; simpa using this
        have h2 := hmvt D t ht
        nlinarith [hg0_bdd D]
      calc |g t D| * dens t D
          ≤ (B + B' * δ) * (K * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))) :=
            mul_le_mul hgt_le (hdens_dom t ht D) (hdens_pos t ht D).le (by positivity)
        _ = ((B + B' * δ) * K) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i)) := by ring
    have hsub : (∫ D, ((g t D - g 0 D) / t) * dens t D ∂μ0) =
        t⁻¹ * ((∫ D, g t D ∂(μt t)) - (∫ D, g 0 D ∂(μt t))) := by
      rw [hint_wd t ht (g t), hint_wd t ht (g 0), ← integral_sub hint_gt hint_g0, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      field_simp [ht0]
    rw [hsub, hconst t ht]
    ring
  -- Pass to the limit along nhdsWithin 0 {0}ᶜ
  haveI : (nhdsWithin (0 : ℝ) ({0}ᶜ)).NeBot := by
    rw [nhdsWithin_neBot]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨ε / 2, hball ?_, ?_⟩
    · simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
    · simp only [mem_compl_iff, mem_singleton_iff]; linarith
  have htend1 : Filter.Tendsto (fun t : ℝ => t⁻¹ * ((∫ D, g 0 D ∂(μt t)) - (∫ D, g 0 D ∂μ0)))
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds S0) := by
    have h0 : μt 0 = μ0 := by
      rw [hμ_wd 0 (Metric.mem_ball_self hδ)]
      have : (fun D => ENNReal.ofReal (dens 0 D)) = 1 := by ext D; simp [hdens_0 D]
      rw [this, withDensity_one]
    have hsl := hstein.tendsto_slope_zero
    rw [h0] at hsl
    refine hsl.congr fun t => ?_
    simp [slope_def_field, div_eq_inv_mul]
  have htend2 : Filter.Tendsto (fun t : ℝ => ∫ D, ((g t D - g 0 D) / t) * dens t D ∂μ0)
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (∫ D, g' 0 D ∂μ0)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun D => (B' * K) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))) ?_ ?_ ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)] with t ht
      exact ((((hg_meas t ht).sub (hg_meas 0 (Metric.mem_ball_self hδ))).div_const t).mul (hdens_meas t ht)).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with t ht ht0
      refine ae_of_all _ fun D => ?_
      have ht0' : t ≠ 0 := ht0
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hdens_pos t ht D)]
      have hq : |g t D - g 0 D| / |t| ≤ B' := by
        rw [div_le_iff₀ (abs_pos.mpr ht0')]; exact hmvt D t ht
      calc |g t D - g 0 D| / |t| * dens t D
          ≤ B' * (K * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))) :=
            mul_le_mul hq (hdens_dom t ht D) (hdens_pos t ht D).le hB'_nn
        _ = (B' * K) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i)) := by ring
    · exact integrable_exp_quarter_sample.const_mul (B' * K)
    · refine ae_of_all _ fun D => ?_
      have h1 : Filter.Tendsto (fun t : ℝ => (g t D - g 0 D) / t)
          (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (g' 0 D)) := by
        have hsl := (hg_diff D 0 (Metric.mem_ball_self hδ)).tendsto_slope_zero
        refine hsl.congr fun t => ?_
        simp [slope_def_field, div_eq_inv_mul]
      have h2 : Filter.Tendsto (fun t : ℝ => dens t D) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds 1) :=
        (hdens_cont D).mono_left nhdsWithin_le_nhds
      simpa [mul_one] using h1.mul h2
  have hsum_tend : Filter.Tendsto
      (fun t : ℝ => t⁻¹ * ((∫ D, g 0 D ∂(μt t)) - (∫ D, g 0 D ∂μ0)) +
        (∫ D, ((g t D - g 0 D) / t) * dens t D ∂μ0))
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (S0 + ∫ D, g' 0 D ∂μ0)) :=
    htend1.add htend2
  have hsum_zero : Filter.Tendsto
      (fun t : ℝ => t⁻¹ * ((∫ D, g 0 D ∂(μt t)) - (∫ D, g 0 D ∂μ0)) +
        (∫ D, ((g t D - g 0 D) / t) * dens t D ∂μ0))
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with t ht ht0
    exact (hdiff_eq t ht ht0).symm
  have heq0 : S0 + ∫ D, g' 0 D ∂μ0 = 0 := tendsto_nhds_unique hsum_tend hsum_zero
  rw [integral_neg]
  linarith

/-- Equivariant Stein translation score identity along `stdBasis a`:
if `g t D` has uniformly bounded derivative `g' t D` on `|t| < 1/16`, `|g 0 D| ≤ B`, and
`∫ D, g t D ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)` is constant on `|t| < 1/16`, then
`∫ D, -(g' 0 D) ∂μ0 = ∫ D, g 0 D * (∑ i, D i a) ∂μ0`. -/
lemma equivariant_stein_translation {n d : ℕ} (a : Fin d)
    {g g' : ℝ → (Fin n → Vec d) → ℝ} {B B' : ℝ}
    (hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), Measurable (g t))
    (hg0_bdd : ∀ D, |g 0 D| ≤ B)
    (hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt (fun s => g s D) (g' t D) t)
    (hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |g' t D| ≤ B')
    (hconst : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
      ∫ D, g t D ∂(gaussianSampleMeasure n d (t • stdBasis a) 1) =
      ∫ D, g 0 D ∂(gaussianSampleMeasure n d 0 1)) :
    (∫ D, -(g' 0 D) ∂(gaussianSampleMeasure n d 0 1)) =
    ∫ D, g 0 D * (∑ i : Fin n, D i a) ∂(gaussianSampleMeasure n d 0 1) := by
  have hnorm_e : euclidNormSq (stdBasis a) = 1 := by
    unfold euclidNormSq stdBasis; simp
  have hdot_e : ∀ x : Vec d, dot (stdBasis a) x = x a := fun x => by
    unfold dot stdBasis; simp
  have hstein := gaussian_stein_translation (hg_meas 0 (Metric.mem_ball_self (by norm_num))) hg0_bdd (stdBasis a)
  simp_rw [hdot_e] at hstein
  refine equivariant_stein_of_const_expectation (δ := 1 / 16) (B := B) (B' := B')
    (dens := fun t D => Real.exp (t * (∑ i : Fin n, D i a) - (n : ℝ) * t ^ 2 / 2))
    (K := Real.exp ((n : ℝ) / 8)) (by norm_num)
    (fun t _ => by
      rw [gaussianSampleMeasure_one_withDensity (t • stdBasis a)]
      congr 1; ext D; congr 2
      have h1 : ∑ i : Fin n, dot (t • stdBasis a) (D i) = t * ∑ i : Fin n, D i a := by
        simp_rw [dot_smul_left, hdot_e, ← Finset.mul_sum]
      have h2 : euclidNormSq (t • stdBasis a) = t ^ 2 := by
        unfold euclidNormSq; simp [mul_pow, ← Finset.mul_sum, show ∑ i : Fin d, (stdBasis a i) ^ 2 = 1 by exact hnorm_e]
      rw [h1, h2])
    (fun _ _ _ => Real.exp_pos _)
    (fun t _ => by fun_prop)
    (fun D => by simp)
    (fun D => by
      have hc : Continuous (fun t : ℝ => Real.exp (t * (∑ i : Fin n, D i a) - (n : ℝ) * t ^ 2 / 2)) := by fun_prop
      simpa using hc.tendsto 0)
    (fun t ht D => by
      have ht_abs : |t| < 1 / 16 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (n : ℝ) * t ^ 2 / 2 := by positivity
      have hsum : t * (∑ i : Fin n, D i a) ≤ (n : ℝ) / 8 + (1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i) := by
        calc t * (∑ i : Fin n, D i a)
            ≤ |t| * ∑ i : Fin n, |D i a| := by
              calc t * (∑ i : Fin n, D i a) ≤ |t * ∑ i : Fin n, D i a| := le_abs_self _
                _ = |t| * |∑ i : Fin n, D i a| := abs_mul _ _
                _ ≤ |t| * ∑ i : Fin n, |D i a| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ (1 / 16 : ℝ) * ∑ i : Fin n, (1 + (D i a) ^ 2) := by
              refine mul_le_mul ht_abs.le ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
              refine Finset.sum_le_sum fun i _ => ?_
              nlinarith [sq_abs (D i a), sq_nonneg (|D i a| - 1)]
          _ ≤ (1 / 16 : ℝ) * ∑ i : Fin n, (1 + euclidNormSq (D i)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
              unfold euclidNormSq
              linarith [Finset.single_le_sum (f := fun j => (D i j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)]
          _ = (n : ℝ) / 16 + (1 / 16 : ℝ) * ∑ i : Fin n, euclidNormSq (D i) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
          _ ≤ (n : ℝ) / 8 + (1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i) := by
              have hq : 0 ≤ ∑ i : Fin n, euclidNormSq (D i) := Finset.sum_nonneg fun _ _ => euclidNormSq_nonneg _
              linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith)
    hg_meas hg0_bdd hg_diff hg'_bdd hconst hstein

/-- Equivariant Stein off-diagonal shear score identity (`b ≠ a`). -/
lemma equivariant_stein_shear {n d : ℕ} {b a : Fin d} (hba : b ≠ a)
    {g g' : ℝ → (Fin n → Vec d) → ℝ} {B B' : ℝ}
    (hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), Measurable (g t))
    (hg0_bdd : ∀ D, |g 0 D| ≤ B)
    (hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), HasDerivAt (fun s => g s D) (g' t D) t)
    (hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), |g' t D| ≤ B')
    (hconst : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ),
      ∫ D, g t D ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t)) =
      ∫ D, g 0 D ∂(gaussianSampleMeasure n d 0 1)) :
    (∫ D, -(g' 0 D) ∂(gaussianSampleMeasure n d 0 1)) =
    ∫ D, g 0 D * (∑ i : Fin n, D i b * D i a) ∂(gaussianSampleMeasure n d 0 1) := by
  have hstein := gaussian_stein_shear hba (hg_meas 0 (Metric.mem_ball_self (by norm_num))) hg0_bdd
  refine equivariant_stein_of_const_expectation (δ := 1 / 8) (B := B) (B' := B') (K := 1) (by norm_num)
    (fun t _ => gaussianSampleMeasure_shear_withDensity hba t)
    (fun _ _ _ => Real.exp_pos _)
    (fun t _ => by fun_prop)
    (fun D => by simp)
    (fun D => by
      have hc : Continuous (fun t : ℝ => Real.exp (t * (∑ i : Fin n, D i b * D i a) - (t ^ 2 / 2) * (∑ i : Fin n, (D i a) ^ 2))) := by
        fun_prop
      simpa using hc.tendsto 0)
    (fun t ht D => by
      have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      rw [one_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (t ^ 2 / 2) * ∑ i : Fin n, (D i a) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hS : t * (∑ i : Fin n, D i b * D i a) ≤ (1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i) := by
        calc t * (∑ i : Fin n, D i b * D i a)
            ≤ |t| * ∑ i : Fin n, |D i b * D i a| := by
              calc t * (∑ i : Fin n, D i b * D i a) ≤ |t * ∑ i : Fin n, D i b * D i a| := le_abs_self _
                _ = |t| * |∑ i : Fin n, D i b * D i a| := abs_mul _ _
                _ ≤ |t| * ∑ i : Fin n, |D i b * D i a| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ (1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i) := by
              refine mul_le_mul (by linarith) ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
              refine Finset.sum_le_sum fun i _ => ?_
              have hpair : |D i b * D i a| ≤ (D i b) ^ 2 + (D i a) ^ 2 := by
                rw [abs_mul]; nlinarith [sq_abs (D i b), sq_abs (D i a), sq_nonneg (|D i b| - |D i a|)]
              have hsub : (D i b) ^ 2 + (D i a) ^ 2 ≤ euclidNormSq (D i) := by
                have hp : (D i b) ^ 2 + (D i a) ^ 2 = ∑ j ∈ ({b, a} : Finset (Fin d)), (D i j) ^ 2 :=
                  (Finset.sum_pair (f := fun j => (D i j) ^ 2) hba).symm
                rw [hp]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
              linarith
      linarith)
    hg_meas hg0_bdd hg_diff hg'_bdd hconst hstein

/-- Equivariant Stein diagonal score identity (`b = a`). -/
lemma equivariant_stein_diag {n d : ℕ} (a : Fin d)
    {g g' : ℝ → (Fin n → Vec d) → ℝ} {B B' : ℝ}
    (hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), Measurable (g t))
    (hg0_bdd : ∀ D, |g 0 D| ≤ B)
    (hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), HasDerivAt (fun s => g s D) (g' t D) t)
    (hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), |g' t D| ≤ B')
    (hconst : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ),
      ∫ D, g t D ∂(gaussianSampleMeasure n d 0 (elemDefMat a a t)) =
      ∫ D, g 0 D ∂(gaussianSampleMeasure n d 0 1)) :
    (∫ D, -(g' 0 D) ∂(gaussianSampleMeasure n d 0 1)) =
    ∫ D, g 0 D * (∑ i : Fin n, ((D i a) ^ 2 - 1)) ∂(gaussianSampleMeasure n d 0 1) := by
  have hstein := gaussian_stein_diag a (hg_meas 0 (Metric.mem_ball_self (by norm_num))) hg0_bdd
  refine equivariant_stein_of_const_expectation (δ := 1 / 8) (B := B) (B' := B')
    (K := (8 / 7 : ℝ) ^ n) (by norm_num)
    (fun t ht => by
      have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
      exact gaussianSampleMeasure_diag_withDensity a ht_pos)
    (fun t ht _ => by
      have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
      exact mul_pos (pow_pos (inv_pos.mpr ht_pos) n) (Real.exp_pos _))
    (fun t _ => by fun_prop)
    (fun D => by simp)
    (fun D => by
      have hc : ContinuousAt (fun t : ℝ => ((1 + t)⁻¹) ^ n *
          Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * ∑ i : Fin n, (D i a) ^ 2)) 0 := by
        have h10 : (1 : ℝ) + 0 ≠ 0 := by norm_num
        refine ContinuousAt.mul (ContinuousAt.pow (ContinuousAt.inv₀ (continuous_const.add continuous_id).continuousAt h10) n) ?_
        refine Real.continuous_exp.continuousAt.comp ?_
        exact (((ContinuousAt.pow (ContinuousAt.inv₀ (continuous_const.add continuous_id).continuousAt h10) 2).sub continuousAt_const).neg.div_const 2).mul continuousAt_const
      simpa using hc.tendsto)
    (fun t ht D => by
      have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_lo : 7 / 8 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
      have ht_hi : 1 + t < 9 / 8 := by linarith [(abs_lt.mp ht_abs).2]
      have ht_pos : 0 < 1 + t := by linarith
      have hinv_le : (1 + t)⁻¹ ≤ 8 / 7 := by rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith
      have hinv_ge : 8 / 9 ≤ (1 + t)⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht_pos]; linarith
      have hpow : ((1 + t)⁻¹) ^ n ≤ (8 / 7 : ℝ) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) hinv_le n
      have hcoeff : -(((1 + t)⁻¹) ^ 2 - 1) / 2 ≤ 1 / 4 := by
        have : (8 / 9 : ℝ) ^ 2 ≤ ((1 + t)⁻¹) ^ 2 := by nlinarith
        linarith
      have hR_le : ∑ i : Fin n, (D i a) ^ 2 ≤ ∑ i : Fin n, euclidNormSq (D i) :=
        Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hR_nn : 0 ≤ ∑ i : Fin n, (D i a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * ∑ i : Fin n, (D i a) ^ 2) ≤
          Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity))
    hg_meas hg0_bdd hg_diff hg'_bdd hconst hstein

/-! ### 5. Affine Pushforward & Uniform Derivative Bounds for Test Functions -/

lemma gaussianSample_affine_map {n d : ℕ} (A : Mat d) (a : Vec d) :
    Measure.map (affineDataset A a) (gaussianSampleMeasure n d 0 1) =
    gaussianSampleMeasure n d a A := by
  rw [gaussianSampleMeasure_zero_one]
  unfold gaussianSampleMeasure
  have hm_aff : Measurable (affineDataset (n := n) A a) :=
    measurable_pi_iff.mpr fun i => ((measurable_mulVec A).comp (measurable_pi_apply i)).add measurable_const
  haveI : ∀ _ : Fin n, IsProbabilityMeasure (gaussianMeasure a A) := fun _ =>
    ⟨by unfold gaussianMeasure
        have hm : Measurable (fun z : Vec d => a + A.mulVec z) := measurable_const.add (measurable_mulVec A)
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm_aff (MeasurableSet.univ_pi hs)]
  have hpre : affineDataset (n := n) A a ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin n => (fun z : Vec d => a + A.mulVec z) ⁻¹' s i) := by
    ext D; simp only [mem_preimage, mem_pi, mem_univ, forall_const, affineDataset, add_comm]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold gaussianMeasure
  have hm_z : Measurable (fun z : Vec d => a + A.mulVec z) := measurable_const.add (measurable_mulVec A)
  rw [Measure.map_apply hm_z (hs i)]

/-- Derivative and uniform bound for `t ↦ (b a - t) / √(c₀ + ‖b - t e_a‖₂²)` (`c₀ > 0`). -/
lemma hasDerivAt_normVec_coord {d : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (b : Vec d) (a : Fin d) (t : ℝ) :
    let den : ℝ → ℝ := fun s => c₀ + euclidNormSq (b - s • stdBasis a)
    HasDerivAt (fun s : ℝ => (b a - s) / Real.sqrt (den s))
      (-(1 / Real.sqrt (den t) * (1 - (b a - t) ^ 2 / den t))) t ∧
    |(b a - t) / Real.sqrt (den t)| ≤ 1 ∧
    |-(1 / Real.sqrt (den t) * (1 - (b a - t) ^ 2 / den t))| ≤ 1 / Real.sqrt c₀ := by
  intro den
  have hden_pos : ∀ s : ℝ, 0 < den s := fun s => by
    dsimp only [den]; linarith [euclidNormSq_nonneg (b - s • stdBasis a)]
  have hden_ge : ∀ s : ℝ, c₀ ≤ den s := fun s => by
    dsimp only [den]; linarith [euclidNormSq_nonneg (b - s • stdBasis a)]
  have hden_eq : ∀ s : ℝ, den s = c₀ + (∑ j ∈ Finset.univ.erase a, (b j) ^ 2) + (b a - s) ^ 2 := by
    intro s
    dsimp only [den, euclidNormSq]
    rw [← Finset.add_sum_erase Finset.univ (fun j => ((b - s • stdBasis a) j) ^ 2) (Finset.mem_univ a)]
    have ha : ((b - s • stdBasis a) a) ^ 2 = (b a - s) ^ 2 := by simp [stdBasis]
    have hrest : ∑ j ∈ Finset.univ.erase a, ((b - s • stdBasis a) j) ^ 2 =
        ∑ j ∈ Finset.univ.erase a, (b j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [stdBasis, Finset.ne_of_mem_erase hj]
    rw [ha, hrest]; ring
  have hden_deriv : HasDerivAt den (-2 * (b a - t)) t := by
    have hrew : den = fun s => c₀ + (∑ j ∈ Finset.univ.erase a, (b j) ^ 2) + (b a - s) ^ 2 := funext hden_eq
    rw [hrew]
    have hsub : HasDerivAt (fun s : ℝ => b a - s) (-1) t :=
      (hasDerivAt_id t).const_sub (b a)
    have hsq := hsub.pow 2
    convert (hasDerivAt_const t (c₀ + ∑ j ∈ Finset.univ.erase a, (b j) ^ 2)).add hsq using 1
    ring
  have hsqrt_deriv : HasDerivAt (fun s => Real.sqrt (den s)) (-(b a - t) / Real.sqrt (den t)) t := by
    have h := hden_deriv.sqrt (hden_pos t).ne'
    convert h using 1; field_simp [(Real.sqrt_pos.mpr (hden_pos t)).ne']
  have hnum_deriv : HasDerivAt (fun s : ℝ => b a - s) (-1) t :=
    (hasDerivAt_id t).const_sub (b a)
  have hquot := hnum_deriv.div hsqrt_deriv (Real.sqrt_pos.mpr (hden_pos t)).ne'
  have hderiv : HasDerivAt (fun s : ℝ => (b a - s) / Real.sqrt (den s))
      (-(1 / Real.sqrt (den t) * (1 - (b a - t) ^ 2 / den t))) t := by
    convert hquot using 1
    have hsq : Real.sqrt (den t) ^ 2 = den t := Real.sq_sqrt (hden_pos t).le
    have hne1 : Real.sqrt (den t) ≠ 0 := (Real.sqrt_pos.mpr (hden_pos t)).ne'
    have hne2 : den t ≠ 0 := (hden_pos t).ne'
    field_simp [hne1, hne2]
    rw [hsq]; ring
  have hsq_le : (b a - t) ^ 2 ≤ den t := by
    rw [hden_eq t]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase a) fun j _ => sq_nonneg (b j)]
  have hval_bdd : |(b a - t) / Real.sqrt (den t)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hden_pos t)), div_le_one (Real.sqrt_pos.mpr (hden_pos t))]
    have : |b a - t| ^ 2 ≤ (Real.sqrt (den t)) ^ 2 := by rw [sq_abs, Real.sq_sqrt (hden_pos t).le]; exact hsq_le
    nlinarith [abs_nonneg (b a - t), Real.sqrt_nonneg (den t)]
  have hder_bdd : |-(1 / Real.sqrt (den t) * (1 - (b a - t) ^ 2 / den t))| ≤ 1 / Real.sqrt c₀ := by
    have hfrac_le : (b a - t) ^ 2 / den t ≤ 1 := (div_le_one (hden_pos t)).mpr hsq_le
    have hfrac_nn : 0 ≤ (b a - t) ^ 2 / den t := div_nonneg (sq_nonneg _) (hden_pos t).le
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    calc 1 / Real.sqrt (den t) * (1 - (b a - t) ^ 2 / den t)
        ≤ 1 / Real.sqrt (den t) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / Real.sqrt (den t) := mul_one _
      _ ≤ 1 / Real.sqrt c₀ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hc₀) (Real.sqrt_le_sqrt (hden_ge t))
  exact ⟨hderiv, hval_bdd, hder_bdd⟩

/-- Uniform bound on `t ↦ H(t)_{ja} = (A_t⁻¹ V A_t⁻¹ᵀ)_{ja} / tr(A_t⁻¹ V A_t⁻¹ᵀ)` and its derivative
for PSD `V ≠ 0` on `|t| < 1/8` (Appendix A.1). -/
lemma hasDerivAt_H_uniform {d : ℕ} {V : Mat d} (hV : V.PosSemidef) (hV_ne : V ≠ 0)
    (j a : Fin d) {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ)) :
    ∃ dH : ℝ,
      HasDerivAt
        (fun s : ℝ =>
          let Vs := elemDefMatInv j a s * V * (elemDefMatInv j a s)ᵀ
          Vs j a / Vs.trace) dH t ∧
      |let Vt := elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ; Vt j a / Vt.trace| ≤ 1 ∧
      |dH| ≤ 512 := by
  have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have htr_pos : 0 < V.trace :=
    lt_of_le_of_ne (psd_trace_nonneg hV) (Ne.symm (mt (psd_trace_eq_zero_iff hV).mp hV_ne))
  have hV_sym : Vᵀ = V := hV.isHermitian.eq
  let c : ℝ → ℝ := fun s => s / (1 + if j = a then s else 0)
  let E : Mat d := elemMat j a
  have hden_pos : ∀ s : ℝ, |s| < 1 / 8 → 7 / 8 < 1 + if j = a then s else 0 := fun s hs => by
    split_ifs <;> linarith [(abs_lt.mp hs).1]
  have hc_abs : |c t| ≤ 1 / 7 := by
    dsimp only [c]
    have hd : 7 / 8 < 1 + if j = a then t else 0 := hden_pos t ht_abs
    have hd_pos : 0 < 1 + if j = a then t else 0 := by linarith
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    linarith
  have hc_deriv : ∃ dc : ℝ, HasDerivAt c dc t ∧ |dc| ≤ 2 := by
    by_cases hja : j = a
    · refine ⟨1 / (1 + t) ^ 2, ?_, ?_⟩
      · have hrew : c = (id : ℝ → ℝ) / (fun s : ℝ => 1 + s) := by ext s; simp [c, hja]
        rw [hrew]
        have hd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
        have hpos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
        have h := (hasDerivAt_id t).div hd hpos.ne'
        convert h using 1; field_simp [hpos.ne']; simp only [id_eq]; ring
      · have hlo : 7 / 8 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
        rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        nlinarith
    · refine ⟨1, ?_, by norm_num⟩
      have hrew : c = fun s => s := by ext s; simp [c, hja]
      rw [hrew]; exact hasDerivAt_id t
  obtain ⟨dc, hdc, hdc_bdd⟩ := hc_deriv
  -- Expand Vs = V - c s • (E * V + V * Eᵀ) + (c s)^2 • (E * V * Eᵀ)
  have hVs_eq : ∀ s : ℝ, elemDefMatInv j a s * V * (elemDefMatInv j a s)ᵀ =
      V - c s • (E * V + V * Eᵀ) + (c s) ^ 2 • (E * V * Eᵀ) := by
    intro s; unfold elemDefMatInv
    change (1 - c s • E) * V * (1 - c s • E)ᵀ = _
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
               Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
               Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    ext r s'; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEV : ∀ r s : Fin d, (E * V) r s = if r = j then V a s else 0 := fun r s => by
    simp only [Matrix.mul_apply, E, elemMat, Matrix.of_apply]
    by_cases hr : r = j; subst hr; simp; simp [hr]
  have hVEt : ∀ r s : Fin d, (V * Eᵀ) r s = if s = j then V r a else 0 := fun r s => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, elemMat, Matrix.of_apply]
    by_cases hs : s = j; subst hs; simp; simp [hs]
  have hEVEt : ∀ r s : Fin d, (E * V * Eᵀ) r s = if r = j ∧ s = j then V a a else 0 := fun r s => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hEV, E, elemMat, Matrix.of_apply]
    by_cases hr : r = j <;> by_cases hs : s = j
    · subst hr; subst hs; simp
    · simp [hr, hs]
    · simp [hr, hs]
    · simp [hr, hs]
  -- Entrywise bound |V r s| ≤ V.trace
  have hV_entry : ∀ r s : Fin d, |V r s| ≤ V.trace := fun r s => by
    have hsq := psd_entry_sq_le hV r s
    have hr_le : V r r ≤ V.trace := Finset.single_le_sum (fun i _ => psd_diag_nonneg hV i) (Finset.mem_univ r)
    have hs_le : V s s ≤ V.trace := Finset.single_le_sum (fun i _ => psd_diag_nonneg hV i) (Finset.mem_univ s)
    have hr_nn := psd_diag_nonneg hV r
    have hs_nn := psd_diag_nonneg hV s
    have h1 : |V r s| ^ 2 ≤ V.trace ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (V r s), htr_pos]
  -- Trace lower bound: Vt.trace ≥ (1 / 2) * V.trace
  have hVt_tr_ge : (1 / 2 : ℝ) * V.trace ≤ (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).trace := by
    rw [hVs_eq t]
    have htr_exp : (V - c t • (E * V + V * Eᵀ) + (c t) ^ 2 • (E * V * Eᵀ)).trace =
        V.trace - 2 * c t * V j a + (c t) ^ 2 * V a a := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                 smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                 hEV, hVEt, hEVEt, Finset.sum_ite_eq', Finset.mem_univ, ite_true, and_self]
      have hsym : V a j = V j a := by
        have := congrFun (congrFun hV_sym j) a; simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    rw [htr_exp]
    have hja := hV_entry j a
    have haa := psd_diag_nonneg hV a
    have h2 : |2 * c t * V j a| ≤ (2 / 7 : ℝ) * V.trace := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have := mul_le_mul hc_abs hja (abs_nonneg _) (by norm_num)
      linarith
    have h3 : -(2 / 7 : ℝ) * V.trace ≤ 2 * c t * V j a ∧ 2 * c t * V j a ≤ (2 / 7 : ℝ) * V.trace := by
      have := abs_le.mp h2; exact ⟨by linarith, by linarith⟩
    nlinarith [mul_nonneg (sq_nonneg (c t)) haa]
  have hVt_tr_pos : 0 < (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).trace := by linarith
  -- PSD of Vt gives |Vt j a| ≤ Vt.trace, hence |Vt j a / Vt.trace| ≤ 1
  have hVt_psd : (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).PosSemidef := by
    have h1 := hV.mul_mul_conjTranspose_same (elemDefMatInv j a t)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hval_bdd : |(elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ) j a /
      (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).trace| ≤ 1 := by
    rw [abs_div, abs_of_pos hVt_tr_pos, div_le_one hVt_tr_pos]
    set Vt := elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ
    have hsq := psd_entry_sq_le hVt_psd j a
    have hj_le : Vt j j ≤ Vt.trace := Finset.single_le_sum (fun i _ => psd_diag_nonneg hVt_psd i) (Finset.mem_univ j)
    have ha_le : Vt a a ≤ Vt.trace := Finset.single_le_sum (fun i _ => psd_diag_nonneg hVt_psd i) (Finset.mem_univ a)
    have h1 : |Vt j a| ^ 2 ≤ Vt.trace ^ 2 := by rw [sq_abs]; nlinarith [psd_diag_nonneg hVt_psd j, psd_diag_nonneg hVt_psd a]
    nlinarith [abs_nonneg (Vt j a), hVt_tr_pos]
  -- Derivatives of numerator and trace at t
  set dnum : ℝ := -dc * (E * V + V * Eᵀ) j a + 2 * c t * dc * (E * V * Eᵀ) j a
  set dtr : ℝ := -2 * dc * V j a + 2 * c t * dc * V a a
  have hnum_deriv : HasDerivAt (fun s : ℝ => (elemDefMatInv j a s * V * (elemDefMatInv j a s)ᵀ) j a) dnum t := by
    have hrew : (fun s : ℝ => (elemDefMatInv j a s * V * (elemDefMatInv j a s)ᵀ) j a) =
        fun s => V j a - c s * (E * V + V * Eᵀ) j a + (c s) ^ 2 * (E * V * Eᵀ) j a := by
      ext s; rw [hVs_eq s]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrew]
    have h1 := hdc.mul_const ((E * V + V * Eᵀ) j a)
    have h2 := (hdc.pow 2).mul_const ((E * V * Eᵀ) j a)
    convert ((hasDerivAt_const t (V j a)).sub h1).add h2 using 1; dsimp only [dnum]; ring
  have htr_deriv : HasDerivAt (fun s : ℝ => (elemDefMatInv j a s * V * (elemDefMatInv j a s)ᵀ).trace) dtr t := by
    have hrew : (fun s : ℝ => (elemDefMatInv j a s * V * (elemDefMatInv j a s)ᵀ).trace) =
        fun s => V.trace - 2 * c s * V j a + (c s) ^ 2 * V a a := by
      ext s; rw [hVs_eq s]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                 smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                 hEV, hVEt, hEVEt, Finset.sum_ite_eq', Finset.mem_univ, ite_true, and_self]
      have hsym : V a j = V j a := by
        have := congrFun (congrFun hV_sym j) a; simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    rw [hrew]
    have h1 := (hdc.const_mul 2).mul_const (V j a)
    have h2 := (hdc.pow 2).mul_const (V a a)
    have h1' : HasDerivAt (fun s => 2 * c s * V j a) (2 * dc * V j a) t := by
      convert h1 using 1
    convert ((hasDerivAt_const t V.trace).sub h1').add h2 using 1; dsimp only [dtr]; ring
  have hquot := hnum_deriv.div htr_deriv hVt_tr_pos.ne'
  refine ⟨(dnum * (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).trace -
      (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ) j a * dtr) /
      ((elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).trace) ^ 2, hquot, hval_bdd, ?_⟩
  -- Bound |dnum| ≤ 8 * V.trace and |dtr| ≤ 8 * V.trace
  have hdnum_bdd : |dnum| ≤ 8 * V.trace := by
    dsimp only [dnum]
    have h1 : |(E * V + V * Eᵀ) j a| ≤ 2 * V.trace := by
      simp only [Matrix.add_apply, hEV, hVEt, ite_true]
      have h2 : |(if a = j then V j a else 0)| ≤ V.trace := by
        split_ifs
        · exact hV_entry j a
        · rw [abs_zero]; exact htr_pos.le
      calc |V a a + if a = j then V j a else 0| ≤ |V a a| + |if a = j then V j a else 0| := abs_add_le _ _
        _ ≤ V.trace + V.trace := add_le_add (hV_entry a a) h2
        _ = 2 * V.trace := by ring
    have h2 : |(E * V * Eᵀ) j a| ≤ V.trace := by
      rw [hEVEt]; split_ifs
      · exact hV_entry a a
      · rw [abs_zero]; exact htr_pos.le
    calc |-dc * (E * V + V * Eᵀ) j a + 2 * c t * dc * (E * V * Eᵀ) j a|
        ≤ |-dc * (E * V + V * Eᵀ) j a| + |2 * c t * dc * (E * V * Eᵀ) j a| := abs_add_le _ _
      _ = |dc| * |(E * V + V * Eᵀ) j a| + 2 * |c t| * |dc| * |(E * V * Eᵀ) j a| := by
          simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ 2 * (2 * V.trace) + 2 * (1 / 7) * 2 * V.trace := by
          have ha1 := mul_le_mul hdc_bdd h1 (abs_nonneg _) (by norm_num)
          have ha2 : 2 * |c t| * |dc| ≤ 2 * (1 / 7) * 2 := by
            have := mul_le_mul hc_abs hdc_bdd (abs_nonneg _) (by norm_num); linarith
          have ha3 := mul_le_mul ha2 h2 (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 8 * V.trace := by linarith
  have hdtr_bdd : |dtr| ≤ 8 * V.trace := by
    dsimp only [dtr]
    calc |-2 * dc * V j a + 2 * c t * dc * V a a|
        ≤ |-2 * dc * V j a| + |2 * c t * dc * V a a| := abs_add_le _ _
      _ = 2 * |dc| * |V j a| + 2 * |c t| * |dc| * |V a a| := by
          simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ 2 * 2 * V.trace + 2 * (1 / 7) * 2 * V.trace := by
          have ha1 : 2 * |dc| * |V j a| ≤ 2 * 2 * V.trace := by
            have := mul_le_mul hdc_bdd (hV_entry j a) (abs_nonneg _) (by norm_num); linarith
          have ha2 : 2 * |c t| * |dc| ≤ 2 * (1 / 7) * 2 := by
            have := mul_le_mul hc_abs hdc_bdd (abs_nonneg _) (by norm_num); linarith
          have ha3 := mul_le_mul ha2 (hV_entry a a) (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 8 * V.trace := by linarith
  set Vt := elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ
  have hnum_le_tr : |Vt j a| ≤ Vt.trace := by
    have := (div_le_one hVt_tr_pos).mp (by rwa [abs_div, abs_of_pos hVt_tr_pos] at hval_bdd)
    exact this
  rw [abs_div, abs_of_pos (sq_pos_of_pos hVt_tr_pos), div_le_iff₀ (sq_pos_of_pos hVt_tr_pos)]
  calc |dnum * Vt.trace - Vt j a * dtr|
      ≤ |dnum * Vt.trace| + |Vt j a * dtr| := by simpa using abs_sub_le (dnum * Vt.trace) 0 (Vt j a * dtr)
    _ = |dnum| * Vt.trace + |Vt j a| * |dtr| := by rw [abs_mul, abs_mul, abs_of_pos hVt_tr_pos]
    _ ≤ (8 * V.trace) * Vt.trace + Vt.trace * (8 * V.trace) :=
        add_le_add (mul_le_mul_of_nonneg_right hdnum_bdd hVt_tr_pos.le)
          (mul_le_mul hnum_le_tr hdtr_bdd (abs_nonneg _) hVt_tr_pos.le)
    _ = 16 * V.trace * Vt.trace := by ring
    _ ≤ 32 * Vt.trace ^ 2 := by nlinarith [hVt_tr_ge, hVt_tr_pos]
    _ ≤ 512 * Vt.trace ^ 2 := by nlinarith [sq_nonneg Vt.trace]

/-! ### 6. Steps 2, 3, and 4 of Theorem 1 (`thm:equivariant`) -/

/-- Helper: differentiating a seed-averaged test function `t ↦ ∫ r, Φ t r ∂ρ_R` under `ρ_R`
with uniform derivative bound `|Φ' t r| ≤ B'` on `t ∈ ball 0 δ`. -/
lemma hasDerivAt_seed_integral {R : Type*} [MeasurableSpace R]
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    {Φ Φ' : ℝ → R → ℝ} {δ B B' : ℝ} (hδ : 0 < δ)
    (hΦ_meas : ∀ t ∈ Metric.ball (0 : ℝ) δ, Measurable (Φ t))
    (hΦ_bdd : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ r, |Φ t r| ≤ B)
    (hΦ'_meas : ∀ t ∈ Metric.ball (0 : ℝ) δ, Measurable (Φ' t))
    (hΦ_diff : ∀ r, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s => Φ s r) (Φ' t r) t)
    (hΦ'_bdd : ∀ r, ∀ t ∈ Metric.ball (0 : ℝ) δ, |Φ' t r| ≤ B')
    {t₀ : ℝ} (ht₀ : t₀ ∈ Metric.ball (0 : ℝ) δ) :
    HasDerivAt (fun s => ∫ r, Φ s r ∂ρ_R) (∫ r, Φ' t₀ r ∂ρ_R) t₀ ∧
    |∫ r, Φ' t₀ r ∂ρ_R| ≤ B' := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hΦ_bdd 0 (Metric.mem_ball_self hδ) (by
    have hne : Nonempty R := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have h0 : ρ_R Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty]
      rw [measure_univ] at h0; exact one_ne_zero h0
    exact Classical.arbitrary R))
  have hB'_nn : 0 ≤ B' := le_trans (abs_nonneg _) (hΦ'_bdd (by
    have hne : Nonempty R := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have h0 : ρ_R Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty]
      rw [measure_univ] at h0; exact one_ne_zero h0
    exact Classical.arbitrary R) 0 (Metric.mem_ball_self hδ))
  have hmem : Metric.ball (0 : ℝ) δ ∈ nhds t₀ := Metric.isOpen_ball.mem_nhds ht₀
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ_R) (F := Φ) (F' := Φ')
    (bound := fun _ => B') hmem
    (Filter.eventually_of_mem hmem fun s hs => (hΦ_meas s hs).aestronglyMeasurable)
    (Integrable.of_bound (hΦ_meas t₀ ht₀).aestronglyMeasurable B (ae_of_all _ fun r => hΦ_bdd t₀ ht₀ r))
    (hΦ'_meas t₀ ht₀).aestronglyMeasurable
    (ae_of_all _ fun r s hs => by rw [Real.norm_eq_abs]; exact hΦ'_bdd r s hs)
    (integrable_const B')
    (ae_of_all _ fun r s hs => hΦ_diff r s hs)).2
  refine ⟨hres, ?_⟩
  calc |∫ r, Φ' t₀ r ∂ρ_R| ≤ ∫ r, |Φ' t₀ r| ∂ρ_R := abs_integral_le_integral_abs
    _ ≤ ∫ _r, B' ∂ρ_R :=
        integral_mono ((Integrable.of_bound (hΦ'_meas t₀ ht₀).aestronglyMeasurable B'
          (ae_of_all _ fun r => hΦ'_bdd r t₀ ht₀)).abs) (integrable_const B') (fun r => hΦ'_bdd r t₀ ht₀)
    _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

set_option maxHeartbeats 800000 in
/-- **Theorem 1, Step 2 (`𝔤𝔩_d(ℝ)` covariance score, eq. 14)**:
`(d - 1) q_+ ≤ n (8 η_V + bad_prob * (d + 1))`. -/
lemma equivariant_step2_cov_score {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {L ε η_V bad_prob : ℝ}
    (hd : 2 ≤ d) (hL : 64 ≤ L) (hη_V_pos : 0 < η_V) (hη_V_le : η_V ≤ 1 / 4)
    (h16_le : 16 * ε / L ≤ η_V) (hbad_nn : 0 ≤ bad_prob)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (hp_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      p_fn (affineDataset A a D) r = p_fn D r)
    (hV_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      V_fn (affineDataset A a D) r = A * V_fn D r * Aᵀ)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_sens : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
      |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ η_V * dot v ((V_fn D' r).mulVec v)) ∧
      (∀ v : Vec d, dot v ((V_fn D r).mulVec v) = 0 ↔ dot v ((V_fn D' r).mulVec v) = 0)) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let q_plus : ℝ := ∫ D, ∫ r, passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0) ∂ρ_R ∂μ0
    ((d : ℝ) - 1) * q_plus ≤ (n : ℝ) * (8 * η_V + bad_prob * ((d : ℝ) + 1)) := by
  intro μ0 q_plus
  classical
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hL_pos : 0 < L := by linarith
  -- Normalized covariance H(D, r) = (tr V)⁻¹ • V if V ≠ 0 else 0, and K = w • H
  let w : (Fin n → Vec d) → R → ℝ := fun D r => passWeight L (p_fn D r)
  let H : (Fin n → Vec d) → R → Mat d := fun D r =>
    if (V_fn D r).trace = 0 then 0 else ((V_fn D r).trace)⁻¹ • V_fn D r
  let K : (Fin n → Vec d) → R → Mat d := fun D r => w D r • H D r
  have hw_nn : ∀ D r, 0 ≤ w D r := fun D r => passWeight_nonneg L (p_fn D r)
  have hw_le1 : ∀ D r, w D r ≤ 1 := fun D r => passWeight_le_one hL_pos (hp_range D r).2
  have hV_tr_zero_iff : ∀ D r, (V_fn D r).trace = 0 ↔ V_fn D r = 0 := fun D r =>
    psd_trace_eq_zero_iff (hV_psd D r)
  have hH_psd : ∀ D r, (H D r).PosSemidef := fun D r => by
    dsimp only [H]; split_ifs with h0
    · exact Matrix.PosSemidef.zero
    · exact (hV_psd D r).smul (inv_nonneg.mpr (psd_trace_nonneg (hV_psd D r)))
  have hH_tr : ∀ D r, (H D r).trace = if V_fn D r ≠ 0 then 1 else 0 := fun D r => by
    dsimp only [H]; split_ifs with h0 hne hne
    · exact absurd ((hV_tr_zero_iff D r).mp h0) hne
    · simp
    · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]
    · push_neg at hne; exact absurd ((hV_tr_zero_iff D r).mpr hne) h0
  have hH_entry_bdd : ∀ D r j a, |H D r j a| ≤ 1 := fun D r j a => by
    have hpsd := hH_psd D r
    have htr_le : (H D r).trace ≤ 1 := by rw [hH_tr D r]; split_ifs <;> norm_num
    have hsq := psd_entry_sq_le hpsd j a
    have hj_le : H D r j j ≤ (H D r).trace := Finset.single_le_sum (fun i _ => psd_diag_nonneg hpsd i) (Finset.mem_univ j)
    have ha_le : H D r a a ≤ (H D r).trace := Finset.single_le_sum (fun i _ => psd_diag_nonneg hpsd i) (Finset.mem_univ a)
    have h1 : |H D r j a| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [psd_diag_nonneg hpsd j, psd_diag_nonneg hpsd a]
    nlinarith [abs_nonneg (H D r j a)]
  have hK_entry_bdd : ∀ D r j a, |K D r j a| ≤ 1 := fun D r j a => by
    dsimp only [K]; rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hw_nn D r)]
    calc w D r * |H D r j a| ≤ 1 * 1 := mul_le_mul (hw_le1 D r) (hH_entry_bdd D r j a) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => w q.1 q.2) :=
    (measurable_passWeight L).comp hp_meas
  have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
    Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
  have hH_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => H q.1 q.2 j a) := fun j a => by
    have hrew : (fun q : (Fin n → Vec d) × R => H q.1 q.2 j a) =
        fun q => if (V_fn q.1 q.2).trace = 0 then 0 else ((V_fn q.1 q.2).trace)⁻¹ * V_fn q.1 q.2 j a := by
      ext q; dsimp only [H]; split_ifs <;> simp
    rw [hrew]
    exact Measurable.ite (measurableSet_eq_fun htr_meas measurable_const) measurable_const
      (htr_meas.inv.mul (hV_meas j a))
  have hK_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => K q.1 q.2 j a) := fun j a =>
    hw_meas.mul (hH_meas j a)
  -- For each (j, a), derive the score identity:
  -- ∫ D, ∫ r, w * (H_aa + δ_{j=a} H_jj - 2 H_ja^2) ∂ρ_R ∂μ0
  -- = ∑ i, ∫ p, (p.1 i j * p.1 i a - δ_{j=a}) * (∫ r, (K(p.1, r) - K(update p.1 i p.2, r)) j a ∂ρ_R) ∂(μ0.prod stdGaussian)
  have hpair_id : ∀ j a : Fin d,
      (∫ D, ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R ∂μ0) =
      ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
        (p.1 i j * p.1 i a - if j = a then 1 else 0) *
          (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)) := by
    intro j a
    let Φ : ℝ → (Fin n → Vec d) → R → ℝ := fun t D r =>
      if (V_fn D r).trace = 0 then 0
      else w D r * ((elemDefMatInv j a t * V_fn D r * (elemDefMatInv j a t)ᵀ) j a /
        (elemDefMatInv j a t * V_fn D r * (elemDefMatInv j a t)ᵀ).trace)
    let g : ℝ → (Fin n → Vec d) → ℝ := fun t D => ∫ r, Φ t D r ∂ρ_R
    -- Pick the pointwise derivative Φ' on ball 0 (1/8) using Classical.choose from hasDerivAt_H_uniform
    let dH_fn : ℝ → (Fin n → Vec d) → R → ℝ := fun t D r =>
      if ht : t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ) then
        if h0 : (V_fn D r).trace = 0 then 0
        else w D r * (hasDerivAt_H_uniform (hV_psd D r) (mt (hV_tr_zero_iff D r).mpr h0) j a ht).choose
      else 0
    have hΦ_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ),
        Measurable (fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) := by
      intro t _
      have hM_meas : ∀ r' s' : Fin d, Measurable (fun q : (Fin n → Vec d) × R =>
          (elemDefMatInv j a t * V_fn q.1 q.2 * (elemDefMatInv j a t)ᵀ) r' s') := fun r' s' => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum Finset.univ fun k _ =>
          (Finset.measurable_sum Finset.univ fun l _ => measurable_const.mul (hV_meas l k)).mul measurable_const
      have htrM : Measurable (fun q : (Fin n → Vec d) × R =>
          (elemDefMatInv j a t * V_fn q.1 q.2 * (elemDefMatInv j a t)ᵀ).trace) :=
        Finset.measurable_sum Finset.univ fun i _ => hM_meas i i
      exact Measurable.ite (measurableSet_eq_fun htr_meas measurable_const) measurable_const
        (hw_meas.mul ((hM_meas j a).div htrM))
    have hΦ_bdd : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), ∀ D r, |Φ t D r| ≤ 1 := by
      intro t ht D r; dsimp only [Φ]; split_ifs with h0
      · simp
      · have hspec := (hasDerivAt_H_uniform (hV_psd D r) (mt (hV_tr_zero_iff D r).mpr h0) j a ht).choose_spec
        rw [abs_mul, abs_of_nonneg (hw_nn D r)]
        calc w D r * |_ / _| ≤ 1 * 1 := mul_le_mul (hw_le1 D r) hspec.2.1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hΦ_diff : ∀ D r, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ),
        HasDerivAt (fun s => Φ s D r) (dH_fn t D r) t := by
      intro D r t ht
      by_cases h0 : (V_fn D r).trace = 0
      · have hrew : (fun s => Φ s D r) = fun _ => 0 := by ext s; simp [Φ, h0]
        rw [hrew]; simp only [dH_fn, dif_pos ht, dif_pos h0]; exact hasDerivAt_const t (0 : ℝ)
      · have hrew : (fun s => Φ s D r) = fun s => w D r *
            ((elemDefMatInv j a s * V_fn D r * (elemDefMatInv j a s)ᵀ) j a /
              (elemDefMatInv j a s * V_fn D r * (elemDefMatInv j a s)ᵀ).trace) := by
          ext s; simp [Φ, h0]
        rw [hrew]; simp only [dH_fn, dif_pos ht, dif_neg h0]
        exact ((hasDerivAt_H_uniform (hV_psd D r) (mt (hV_tr_zero_iff D r).mpr h0) j a ht).choose_spec.1).const_mul (w D r)
    have hdH_bdd : ∀ D r, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), |dH_fn t D r| ≤ 512 := by
      intro D r t ht; simp only [dH_fn, dif_pos ht]; split_ifs with h0
      · norm_num
      · have hspec := (hasDerivAt_H_uniform (hV_psd D r) (mt (hV_tr_zero_iff D r).mpr h0) j a ht).choose_spec
        rw [abs_mul, abs_of_nonneg (hw_nn D r)]
        calc w D r * |_| ≤ 1 * 512 := mul_le_mul (hw_le1 D r) hspec.2.2 (abs_nonneg _) zero_le_one
          _ = 512 := one_mul 512
    -- Measurability of dH_fn t D · via limit of difference quotients (since HasDerivAt holds!)
    have hdH_meas : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), Measurable (fun r => dH_fn t D r) := by
      intro D t ht
      let rad : ℝ := (1 / 8 : ℝ) - |t|
      have hrad : 0 < rad := by
        have : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        dsimp only [rad]; linarith
      let seq : ℕ → R → ℝ := fun k r => (Φ (t + rad / ((k : ℝ) + 2)) D r - Φ t D r) / (rad / ((k : ℝ) + 2))
      have hseq_meas : ∀ k : ℕ, Measurable (seq k) := fun k => by
        have htk : t + rad / ((k : ℝ) + 2) ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ) := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          have h1 : |t + rad / ((k : ℝ) + 2)| ≤ |t| + |rad / ((k : ℝ) + 2)| := abs_add_le _ _
          have h2 : |rad / ((k : ℝ) + 2)| = rad / ((k : ℝ) + 2) := abs_of_pos (div_pos hrad (by positivity))
          have h3 : rad / ((k : ℝ) + 2) < rad := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          dsimp only [rad] at h3 ⊢; linarith
        exact (((hΦ_meas _ htk).comp (Measurable.prodMk measurable_const measurable_id)).sub
          ((hΦ_meas t ht).comp (Measurable.prodMk measurable_const measurable_id))).div_const _
      have hlim : ∀ r, Filter.Tendsto (fun k => seq k r) Filter.atTop (nhds (dH_fn t D r)) := fun r => by
        have hder := (hΦ_diff D r t ht).tendsto_slope_zero_right
        have hstep : Filter.Tendsto (fun k : ℕ => rad / ((k : ℝ) + 2)) Filter.atTop (nhdsWithin 0 (Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall fun k =>
            div_pos hrad (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) < 2))⟩
          have h1 : Filter.Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
          have h2 : Filter.Tendsto (fun k : ℕ => rad * (1 / (((k + 1 : ℕ) : ℝ) + 1))) Filter.atTop (nhds (rad * 0)) :=
            h1.const_mul rad
          rw [mul_zero] at h2
          exact h2.congr fun k => by push_cast; ring
        refine (hder.comp hstep).congr fun k => ?_
        simp [seq, div_eq_inv_mul]
      exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr hlim)
    -- Value of dH_fn 0 D r via deriv_H_at_zero!
    have hdH_zero : ∀ D r, -(dH_fn 0 D r) =
        w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) := by
      intro D r
      by_cases h0 : (V_fn D r).trace = 0
      · simp [dH_fn, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8), h0, H]
      · have hd1 := hΦ_diff D r 0 (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
        have hd2 : HasDerivAt (fun s => Φ s D r)
            (w D r * (-(H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2))) 0 := by
          have hrew : (fun s => Φ s D r) = fun s => w D r *
              ((elemDefMatInv j a s * V_fn D r * (elemDefMatInv j a s)ᵀ) j a /
                (elemDefMatInv j a s * V_fn D r * (elemDefMatInv j a s)ᵀ).trace) := by
            ext s; simp [Φ, h0]
          rw [hrew]
          have hder := deriv_H_at_zero (hV_psd D r) (mt (hV_tr_zero_iff D r).mpr h0) j a
          have hHeq : H D r = (V_fn D r).trace⁻¹ • V_fn D r := by simp [H, h0]
          rw [← hHeq] at hder
          exact hder.const_mul (w D r)
        have heq := hd1.unique hd2
        linarith
    -- Value of g 0 D = ∫ r, K D r j a ∂ρ_R
    have hg0_eq : ∀ D, g 0 D = ∫ r, K D r j a ∂ρ_R := fun D => by
      dsimp only [g]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only [Φ, K, H]
      split_ifs with h0
      · simp
      · have hinv0 : elemDefMatInv j a 0 = 1 := by simp [elemDefMatInv]
        rw [hinv0, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply,
            Matrix.smul_apply, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]
    -- Constant expectation of g t under gaussianSampleMeasure n d 0 (elemDefMat j a t)
    have hconst : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ),
        ∫ D, g t D ∂(gaussianSampleMeasure n d 0 (elemDefMat j a t)) = ∫ D, g 0 D ∂μ0 := by
      intro t ht
      have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hdet_ne : (elemDefMat j a t).det ≠ 0 := by
        rw [det_elemDefMat]; split_ifs <;> linarith [(abs_lt.mp ht_abs).1]
      have hunit : IsUnit (elemDefMat j a t).det := isUnit_iff_ne_zero.mpr hdet_ne
      have hmul_inv : elemDefMatInv j a t * elemDefMat j a t = 1 :=
        elemDefMatInv_mul j a (by split_ifs <;> linarith [(abs_lt.mp ht_abs).1])
      have hg_meas_t : Measurable (g t) :=
        measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) (hΦ_meas t ht)
      rw [← gaussianSample_affine_map (elemDefMat j a t) 0]
      have hm_aff : Measurable (affineDataset (n := n) (elemDefMat j a t) 0) :=
        measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
      rw [integral_map hm_aff.aemeasurable hg_meas_t.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      dsimp only [g]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only [Φ]
      have hV_eq := hV_eqv (elemDefMat j a t) 0 D r hunit
      have hp_eq := hp_eqv (elemDefMat j a t) 0 D r hunit
      have hconj : elemDefMatInv j a t * V_fn (affineDataset (elemDefMat j a t) 0 D) r * (elemDefMatInv j a t)ᵀ =
          V_fn D r := by
        rw [hV_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul, Matrix.mul_assoc,
            ← Matrix.transpose_mul, hmul_inv, Matrix.transpose_one, Matrix.mul_one]
      have htr_iff : (V_fn (affineDataset (elemDefMat j a t) 0 D) r).trace = 0 ↔ (V_fn D r).trace = 0 := by
        rw [hV_tr_zero_iff, hV_tr_zero_iff]
        constructor
        · intro h0; rw [← hconj, h0, Matrix.mul_zero, Matrix.zero_mul]
        · intro h0; rw [hV_eq, h0, Matrix.mul_zero, Matrix.zero_mul]
      have hw_eq : w (affineDataset (elemDefMat j a t) 0 D) r = w D r := by dsimp only [w]; rw [hp_eq]
      have hinv0 : elemDefMatInv j a 0 = 1 := by simp [elemDefMatInv]
      by_cases h0 : (V_fn D r).trace = 0
      · rw [if_pos (htr_iff.mpr h0), if_pos h0]
      · rw [if_neg (mt htr_iff.mp h0), if_neg h0, hconj, hw_eq, hinv0, Matrix.one_mul,
            Matrix.transpose_one, Matrix.mul_one]
    -- Apply equivariant_stein_shear / equivariant_stein_diag!
    have hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), Measurable (g t) := fun t ht =>
      measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) (hΦ_meas t ht)
    have hg0_bdd : ∀ D, |g 0 D| ≤ 1 := fun D => by
      calc |g 0 D| ≤ ∫ r, |Φ 0 D r| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R :=
            integral_mono (Integrable.of_bound ((hΦ_meas 0 (Metric.mem_ball_self (by norm_num))).comp
              (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable 1
              (ae_of_all _ fun r => hΦ_bdd 0 (Metric.mem_ball_self (by norm_num)) D r)).abs
              (integrable_const 1) (fun r => hΦ_bdd 0 (Metric.mem_ball_self (by norm_num)) D r)
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ),
        HasDerivAt (fun s => g s D) (∫ r, dH_fn t D r ∂ρ_R) t := fun D t ht =>
      (hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 8)
        (fun s hs => (hΦ_meas s hs).comp (Measurable.prodMk measurable_const measurable_id))
        (fun s hs r => hΦ_bdd s hs D r)
        (fun s hs => hdH_meas D s hs)
        (fun r s hs => hΦ_diff D r s hs)
        (fun r s hs => hdH_bdd D r s hs) ht).1
    have hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8 : ℝ), |∫ r, dH_fn t D r ∂ρ_R| ≤ 512 := fun D t ht =>
      (hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 8)
        (fun s hs => (hΦ_meas s hs).comp (Measurable.prodMk measurable_const measurable_id))
        (fun s hs r => hΦ_bdd s hs D r)
        (fun s hs => hdH_meas D s hs)
        (fun r s hs => hΦ_diff D r s hs)
        (fun r s hs => hdH_bdd D r s hs) ht).2
    have hstein : (∫ D, -(∫ r, dH_fn 0 D r ∂ρ_R) ∂μ0) =
        ∫ D, g 0 D * (∑ i : Fin n, (D i j * D i a - if j = a then 1 else 0)) ∂μ0 := by
      let g' : ℝ → (Fin n → Vec d) → ℝ := fun t D => ∫ r, dH_fn t D r ∂ρ_R
      change (∫ D, -g' 0 D ∂μ0) = _
      by_cases hja : j = a
      · subst hja
        simpa [sq] using equivariant_stein_diag (g := g) (g' := g') j hg_meas hg0_bdd hg_diff hg'_bdd hconst
      · simp only [hja, ite_false, sub_zero]
        exact equivariant_stein_shear (g := g) (g' := g') hja hg_meas hg0_bdd hg_diff hg'_bdd hconst
    have hlhs : (∫ D, ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R ∂μ0) =
        ∫ D, -(∫ r, dH_fn 0 D r ∂ρ_R) ∂μ0 := by
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      dsimp only; rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun r => (hdH_zero D r).symm)
    have hφ_int : Integrable (fun x : Vec d => x j * x a - if j = a then 1 else 0) (stdGaussian d) :=
      (stdGaussian_integrable_mul j a).sub (integrable_const _)
    have hφ_zero : ∫ x : Vec d, (x j * x a - if j = a then 1 else 0) ∂(stdGaussian d) = 0 := by
      rw [integral_sub (stdGaussian_integrable_mul j a) (integrable_const _), stdGaussian_cov,
          integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
    have hrhs_sum : (∫ D, g 0 D * (∑ i : Fin n, (D i j * D i a - if j = a then 1 else 0)) ∂μ0) =
        ∑ i : Fin n, ∫ D, (D i j * D i a - if j = a then 1 else 0) * g 0 D ∂μ0 := by
      have hrew : (fun D : Fin n → Vec d => g 0 D * (∑ i : Fin n, (D i j * D i a - if j = a then 1 else 0))) =
          fun D => ∑ i : Fin n, (D i j * D i a - if j = a then 1 else 0) * g 0 D := by
        ext D; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hrew]
      refine integral_finset_sum' Finset.univ fun i _ => ?_
      have hmp_i : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      have hφi : Integrable (fun D : Fin n → Vec d => D i j * D i a - if j = a then 1 else 0) μ0 :=
        hmp_i.integrable_comp_of_integrable hφ_int
      refine hφi.norm.mono' (hφi.aestronglyMeasurable.mul (hg_meas 0 (Metric.mem_ball_self (by norm_num))).aestronglyMeasurable)
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |D i j * D i a - if j = a then 1 else 0| * |g 0 D|
          ≤ |D i j * D i a - if j = a then 1 else 0| * 1 := mul_le_mul_of_nonneg_left (hg0_bdd D) (abs_nonneg _)
        _ = ‖D i j * D i a - if j = a then 1 else 0‖ := by rw [mul_one, Real.norm_eq_abs]
    rw [hlhs, hstein, hrhs_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_eq_integral_replace_sub i hφ_int hφ_zero (hg_meas 0 (Metric.mem_ball_self (by norm_num))) hg0_bdd]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; congr 1
    rw [hg0_eq p.1, hg0_eq (Function.update p.1 i p.2)]
    have hint_K : ∀ D : Fin n → Vec d, Integrable (fun r => K D r j a) ρ_R := fun D =>
      Integrable.of_bound ((hK_meas j a).comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun r => hK_entry_bdd D r j a)
    exact (integral_sub (hint_K p.1) (hint_K (Function.update p.1 i p.2))).symm
  -- Sum hpair_id over all (j, a) ∈ Fin d × Fin d!
  -- LHS ≥ (d - 1) * q_plus
  have hlhs_ge : ((d : ℝ) - 1) * q_plus ≤
      ∑ j : Fin d, ∑ a : Fin d,
        ∫ D, ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R ∂μ0 := by
    have hpt_sum : ∀ D r,
        ((d : ℝ) - 1) * (w D r * (if V_fn D r ≠ 0 then (1 : ℝ) else 0)) ≤
        ∑ j : Fin d, ∑ a : Fin d, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) := by
      intro D r
      have halg : ∑ j : Fin d, ∑ a : Fin d, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) =
          w D r * (((d : ℝ) + 1) * (H D r).trace - 2 * ∑ j : Fin d, ∑ a : Fin d, (H D r j a) ^ 2) := by
        simp_rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ _j : Fin d, ∑ a : Fin d, H D r a a = (d : ℝ) * (H D r).trace := by
          simp [Matrix.trace, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ j : Fin d, ∑ a : Fin d, (if j = a then H D r j j else 0) = (H D r).trace := by
          simp [Matrix.trace]
        rw [h1, h2]; ring
      rw [halg]
      have hfrob : ∑ j : Fin d, ∑ a : Fin d, (H D r j a) ^ 2 ≤ (H D r).trace := by
        rw [Finset.sum_comm]
        exact psd_frob_sq_le_trace (hH_psd D r) (by rw [hH_tr D r]; split_ifs <;> norm_num)
      have htr_eq := hH_tr D r
      have hinner : ((d : ℝ) - 1) * (H D r).trace ≤
          ((d : ℝ) + 1) * (H D r).trace - 2 * ∑ j : Fin d, ∑ a : Fin d, (H D r j a) ^ 2 := by linarith
      rw [htr_eq] at hinner
      have hmul := mul_le_mul_of_nonneg_left hinner (hw_nn D r)
      calc ((d : ℝ) - 1) * (w D r * if V_fn D r ≠ 0 then (1 : ℝ) else 0)
          = w D r * (((d : ℝ) - 1) * if V_fn D r ≠ 0 then (1 : ℝ) else 0) := by ring
        _ ≤ w D r * (((d : ℝ) + 1) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0) - 2 * ∑ j : Fin d, ∑ a : Fin d, (H D r j a) ^ 2) := hmul
        _ = w D r * (((d : ℝ) + 1) * (H D r).trace - 2 * ∑ j : Fin d, ∑ a : Fin d, (H D r j a) ^ 2) := by rw [htr_eq]
    have hint_inner : ∀ (j a : Fin d) (D : Fin n → Vec d),
        Integrable (fun r => w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2)) ρ_R := by
      intro j a D
      have hm : Measurable (fun r => w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2)) := by
        have hm_w := hw_meas.comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
        have hm_aa := (hH_meas a a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
        have hm_jj := (hH_meas j j).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
        have hm_ja := (hH_meas j a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
        by_cases hja : j = a
        · simp only [if_pos hja]; exact hm_w.mul ((hm_aa.add hm_jj).sub (measurable_const.mul (hm_ja.pow_const 2)))
        · simp only [if_neg hja, add_zero]; exact hm_w.mul (hm_aa.sub (measurable_const.mul (hm_ja.pow_const 2)))
      refine Integrable.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn D r)]
      have h1 : |H D r a a| ≤ 1 := hH_entry_bdd D r a a
      have h2 : |(if j = a then H D r j j else 0)| ≤ 1 := by split_ifs; exact hH_entry_bdd D r j j; norm_num
      have h3 : (H D r j a) ^ 2 ≤ 1 := by
        have := hH_entry_bdd D r j a; rw [← sq_abs]; nlinarith [abs_nonneg (H D r j a)]
      have h4 : |H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2, sq_nonneg (H D r j a)]
      calc w D r * |_| ≤ 1 * 4 := mul_le_mul (hw_le1 D r) h4 (abs_nonneg _) zero_le_one
        _ = 4 := one_mul 4
    have hint_outer : ∀ j a : Fin d,
        Integrable (fun D => ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R) μ0 := by
      intro j a
      have hm_joint : Measurable (fun q : (Fin n → Vec d) × R =>
          w q.1 q.2 * (H q.1 q.2 a a + (if j = a then H q.1 q.2 j j else 0) - 2 * (H q.1 q.2 j a) ^ 2)) := by
        by_cases hja : j = a
        · simp only [if_pos hja]; exact hw_meas.mul (((hH_meas a a).add (hH_meas j j)).sub (measurable_const.mul ((hH_meas j a).pow_const 2)))
        · simp only [if_neg hja, add_zero]; exact hw_meas.mul ((hH_meas a a).sub (measurable_const.mul ((hH_meas j a).pow_const 2)))
      refine Integrable.of_bound (measurable_integral_prod_right hm_joint).aestronglyMeasurable 4 (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (4 : ℝ) ∂ρ_R := integral_mono (hint_inner j a D).abs (integrable_const 4) fun r => by
            have h1 : |H D r a a| ≤ 1 := hH_entry_bdd D r a a
            have h2 : |(if j = a then H D r j j else 0)| ≤ 1 := by split_ifs; exact hH_entry_bdd D r j j; norm_num
            have h3 : (H D r j a) ^ 2 ≤ 1 := by
              have := hH_entry_bdd D r j a; rw [← sq_abs]; nlinarith [abs_nonneg (H D r j a)]
            rw [abs_mul, abs_of_nonneg (hw_nn D r)]
            have h4 : |H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2| ≤ 4 := by
              rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2, sq_nonneg (H D r j a)]
            calc w D r * |_| ≤ 1 * 4 := mul_le_mul (hw_le1 D r) h4 (abs_nonneg _) zero_le_one
              _ = 4 := one_mul 4
        _ = 4 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hq_int_r : ∀ D, Integrable (fun r => passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0)) ρ_R := by
      intro D
      have hrew : (fun r => passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0)) =
          fun r => w D r * (if (V_fn D r).trace = 0 then (0 : ℝ) else 1) := by
        ext r; by_cases h0 : (V_fn D r).trace = 0
        · rw [if_pos h0, if_neg (not_not.mpr ((hV_tr_zero_iff D r).mp h0))]
        · rw [if_neg h0, if_pos (mt (hV_tr_zero_iff D r).mpr h0)]
      have hm_r : Measurable (fun r => passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0)) := by
        rw [hrew]
        exact (hw_meas.comp (Measurable.prodMk measurable_const measurable_id)).mul
          (Measurable.ite (measurableSet_eq_fun (htr_meas.comp (Measurable.prodMk measurable_const measurable_id)) measurable_const)
            measurable_const measurable_const)
      refine Integrable.of_bound hm_r.aestronglyMeasurable 1 (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn D r)]; split_ifs <;> simp [hw_le1 D r]
    have hq_int : Integrable (fun D => ∫ r, passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0) ∂ρ_R) μ0 := by
      have hm_j : Measurable (fun q : (Fin n → Vec d) × R =>
          passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) := by
        have hrew : (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) =
            fun q => w q.1 q.2 * (if (V_fn q.1 q.2).trace = 0 then (0 : ℝ) else 1) := by
          ext q; by_cases h0 : (V_fn q.1 q.2).trace = 0
          · rw [if_pos h0, if_neg (not_not.mpr ((hV_tr_zero_iff q.1 q.2).mp h0))]
          · rw [if_neg h0, if_pos (mt (hV_tr_zero_iff q.1 q.2).mpr h0)]
        rw [hrew]
        exact hw_meas.mul (Measurable.ite (measurableSet_eq_fun htr_meas measurable_const) measurable_const measurable_const)
      refine Integrable.of_bound (measurable_integral_prod_right hm_j).aestronglyMeasurable 1 (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (hq_int_r D).abs (integrable_const 1) fun r => by
            rw [abs_mul, abs_of_nonneg (hw_nn D r)]; split_ifs <;> simp [hw_le1 D r]
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    calc ((d : ℝ) - 1) * q_plus
        = ∫ D, ((d : ℝ) - 1) * ∫ r, passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0) ∂ρ_R ∂μ0 := by
            rw [← integral_const_mul]
      _ ≤ ∫ D, ∑ j : Fin d, ∑ a : Fin d,
            ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R ∂μ0 := by
            refine integral_mono (hq_int.const_mul _)
              (integrable_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ => hint_outer j a)
              fun D => ?_
            rw [← integral_const_mul]
            have hsum_r : (∑ j : Fin d, ∑ a : Fin d,
                ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R) =
                ∫ r, ∑ j : Fin d, ∑ a : Fin d,
                  w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R := by
              rw [integral_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ => hint_inner j a D]
              refine Finset.sum_congr rfl fun j _ =>
                (integral_finset_sum' Finset.univ fun a _ => hint_inner j a D).symm
            rw [hsum_r]
            exact integral_mono ((hq_int_r D).const_mul _)
              (integrable_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ => hint_inner j a D)
              (hpt_sum D)
      _ = ∑ j : Fin d, ∑ a : Fin d,
            ∫ D, ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R ∂μ0 := by
            rw [integral_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ => hint_outer j a]
            refine Finset.sum_congr rfl fun j _ =>
              integral_finset_sum' Finset.univ fun a _ => hint_outer j a
  -- RHS ≤ n * (8 * η_V + bad_prob * (d + 1))
  have hrhs_le : (∑ j : Fin d, ∑ a : Fin d, ∑ i : Fin n,
      ∫ p : (Fin n → Vec d) × Vec d,
        (p.1 i j * p.1 i a - if j = a then 1 else 0) *
          (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d))) ≤
      (n : ℝ) * (8 * η_V + bad_prob * ((d : ℝ) + 1)) := by
    -- Swap sums so ∑ i is outermost!
    have hswap : (∑ j : Fin d, ∑ a : Fin d, ∑ i : Fin n,
        ∫ p : (Fin n → Vec d) × Vec d,
          (p.1 i j * p.1 i a - if j = a then 1 else 0) *
            (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d))) =
        ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
          ∫ r, (dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
                (K p.1 r - K (Function.update p.1 i p.2) r).trace) ∂ρ_R
          ∂(μ0.prod (stdGaussian d)) := by
      have hcomm1 : ∀ j : Fin d,
          (∑ a : Fin d, ∑ i : Fin n,
            ∫ p : (Fin n → Vec d) × Vec d,
              (p.1 i j * p.1 i a - if j = a then 1 else 0) *
                (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
              ∂(μ0.prod (stdGaussian d))) =
          ∑ i : Fin n, ∑ a : Fin d,
            ∫ p : (Fin n → Vec d) × Vec d,
              (p.1 i j * p.1 i a - if j = a then 1 else 0) *
                (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
              ∂(μ0.prod (stdGaussian d)) := fun _ => Finset.sum_comm
      simp_rw [hcomm1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hint_term : ∀ j a : Fin d,
          Integrable (fun p : (Fin n → Vec d) × Vec d =>
            (p.1 i j * p.1 i a - if j = a then 1 else 0) *
              (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R))
            (μ0.prod (stdGaussian d)) := by
        intro j a
        have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i)
            (μ0.prod (stdGaussian d)) (stdGaussian d) := by
          have h1 : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
            dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
            exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
          exact h1.comp MeasureTheory.measurePreserving_fst
        have hφ_int_p : Integrable (fun p : (Fin n → Vec d) × Vec d => p.1 i j * p.1 i a - if j = a then 1 else 0)
            (μ0.prod (stdGaussian d)) := by
          have h1 : Integrable (fun x : Vec d => x j * x a - if j = a then 1 else 0) (stdGaussian d) :=
            (stdGaussian_integrable_mul j a).sub (integrable_const _)
          rw [← hmp_i.map_eq] at h1
          exact (integrable_map_measure h1.aestronglyMeasurable hmp_i.measurable.aemeasurable).mp h1
        have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) := by
          refine measurable_pi_iff.mpr fun k => ?_
          by_cases hki : k = i
          · subst hki; simp [Function.update_self]; exact measurable_snd
          · simp [Function.update_of_ne hki]; exact (measurable_pi_apply k).comp measurable_fst
        have hm_diff : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
            K q.1.1 q.2 j a - K (Function.update q.1.1 i q.1.2) q.2 j a) :=
          ((hK_meas j a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            ((hK_meas j a).comp ((hm_upd.comp measurable_fst).prodMk measurable_snd))
        refine (hφ_int_p.norm.const_mul 2).mono'
          (hφ_int_p.aestronglyMeasurable.mul (measurable_integral_prod_right hm_diff).aestronglyMeasurable)
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm 2]
        have hdiff_bdd : |∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R| ≤ 2 := by
          calc |∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R|
              ≤ ∫ r, |K p.1 r j a - K (Function.update p.1 i p.2) r j a| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (2 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
                (hm_diff.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable 2
                (ae_of_all _ fun r => by
                  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]
                  have htri := abs_sub_le (K p.1 r j a) 0 (K (Function.update p.1 i p.2) r j a)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith [hK_entry_bdd p.1 r j a, hK_entry_bdd (Function.update p.1 i p.2) r j a])).abs
                (integrable_const 2) (fun r => by
                  have htri := abs_sub_le (K p.1 r j a) 0 (K (Function.update p.1 i p.2) r j a)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith [hK_entry_bdd p.1 r j a, hK_entry_bdd (Function.update p.1 i p.2) r j a])
            _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        exact mul_le_mul_of_nonneg_left hdiff_bdd (abs_nonneg _)
      have hsum_j : (∑ j : Fin d, ∑ a : Fin d,
          ∫ p : (Fin n → Vec d) × Vec d,
            (p.1 i j * p.1 i a - if j = a then 1 else 0) *
              (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
            ∂(μ0.prod (stdGaussian d))) =
          ∑ j : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
            ∑ a : Fin d, (p.1 i j * p.1 i a - if j = a then 1 else 0) *
              (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
            ∂(μ0.prod (stdGaussian d)) :=
        Finset.sum_congr rfl fun j _ => (integral_finset_sum' Finset.univ fun a _ => hint_term j a).symm
      rw [hsum_j, ← integral_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ => hint_term j a]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have hint_r : ∀ j a : Fin d, Integrable (fun r => (p.1 i j * p.1 i a - if j = a then 1 else 0) *
          (K p.1 r j a - K (Function.update p.1 i p.2) r j a)) ρ_R := fun j a =>
        (Integrable.of_bound (((hK_meas j a).comp (Measurable.prodMk (measurable_const (a := p.1)) measurable_id)).sub
          ((hK_meas j a).comp (Measurable.prodMk (measurable_const (a := Function.update p.1 i p.2)) measurable_id))).aestronglyMeasurable 2
          (ae_of_all _ fun r => by
            simp only [Pi.sub_apply, Function.comp_apply, id_eq, Real.norm_eq_abs]
            have htri := abs_sub_le (K p.1 r j a) 0 (K (Function.update p.1 i p.2) r j a)
            simp only [sub_zero, zero_sub, abs_neg] at htri
            linarith [hK_entry_bdd p.1 r j a, hK_entry_bdd (Function.update p.1 i p.2) r j a])).const_mul _
      have h1 : (∑ j : Fin d, ∑ a : Fin d, (p.1 i j * p.1 i a - if j = a then 1 else 0) *
          (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)) =
          ∫ r, ∑ j : Fin d, ∑ a : Fin d, (p.1 i j * p.1 i a - if j = a then 1 else 0) *
            (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R := by
        rw [integral_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ => hint_r j a]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum' Finset.univ fun a _ => hint_r j a]
        refine Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
      dsimp only; rw [h1]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      have hrew : ∑ j : Fin d, ∑ a : Fin d, (p.1 i j * p.1 i a - if j = a then 1 else 0) *
          (K p.1 r j a - K (Function.update p.1 i p.2) r j a) =
          dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
            (K p.1 r - K (Function.update p.1 i p.2) r).trace := by
        simp only [sub_mul, Finset.sum_sub_distrib, dot, Matrix.mulVec, dotProduct, Matrix.sub_apply,
                   Matrix.trace, Matrix.diag_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
                   Finset.mem_univ, ite_true]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      exact hrew
    rw [hswap]
    -- Bound each sample i by 8 * η_V + bad_prob * (d + 1)!
    have hper_i : ∀ i : Fin n,
        (∫ p : (Fin n → Vec d) × Vec d,
          ∫ r, (dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
                (K p.1 r - K (Function.update p.1 i p.2) r).trace) ∂ρ_R
          ∂(μ0.prod (stdGaussian d))) ≤
        8 * η_V + bad_prob * ((d : ℝ) + 1) := by
      intro i
      -- Pointwise bound on good vs bad seeds for fixed (p, r):
      have hpt : ∀ (p : (Fin n → Vec d) × Vec d) (r : R),
          dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
            (K p.1 r - K (Function.update p.1 i p.2) r).trace ≤
          4 * η_V * (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
            (H (Function.update p.1 i p.2) r).trace) +
          (G p.1 (Function.update p.1 i p.2))ᶜ.indicator (fun _ => euclidNormSq (p.1 i) + 1) r := by
        intro ⟨D, x'⟩ r
        set D' := Function.update D i x'
        have hnb : Neighboring D D' := ⟨i, fun j hj => (Function.update_of_ne hj x' D).symm⟩
        by_cases hr : r ∈ G D D'
        · rw [Set.indicator_of_notMem (by simp [hr]), add_zero]
          -- Good seed: show |vᵀ (K - K') v| ≤ 4 η_V vᵀ H' v for all v!
          have hK_diff : ∀ v : Vec d, |dot v ((K D r - K D' r).mulVec v)| ≤ 4 * η_V * dot v ((H D' r).mulVec v) := by
            intro v
            by_cases hmax : 0 < max (w D r) (w D' r)
            · obtain ⟨hw_lip, hV_sens, hV_null⟩ := hG_sens D D' r hnb hr hmax
              by_cases htr' : (V_fn D' r).trace = 0
              · have hV'0 : V_fn D' r = 0 := (hV_tr_zero_iff D' r).mp htr'
                have hV0 : V_fn D r = 0 := by
                  rw [← hV_tr_zero_iff]
                  refine Finset.sum_eq_zero fun k _ => ?_
                  have h0' : dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)) = 0 := by simp [hV'0, dot]
                  have h0 := (hV_null (stdBasis k)).mpr h0'
                  simpa [dot, stdBasis, Matrix.mulVec, dotProduct] using h0
                simp [K, H, htr', (hV_tr_zero_iff D r).mpr hV0, dot]
              · have htr'_pos : 0 < (V_fn D' r).trace :=
                  lt_of_le_of_ne (psd_trace_nonneg (hV_psd D' r)) (Ne.symm htr')
                -- |tr V - tr V'| ≤ η_V * tr V'
                have htr_diff : |(V_fn D r).trace - (V_fn D' r).trace| ≤ η_V * (V_fn D' r).trace := by
                  have hsum_eq : (V_fn D r).trace - (V_fn D' r).trace =
                      ∑ k : Fin d, dot (stdBasis k) ((V_fn D r - V_fn D' r).mulVec (stdBasis k)) := by
                    simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
                  rw [hsum_eq]
                  calc |∑ k : Fin d, dot (stdBasis k) ((V_fn D r - V_fn D' r).mulVec (stdBasis k))|
                      ≤ ∑ k : Fin d, |dot (stdBasis k) ((V_fn D r - V_fn D' r).mulVec (stdBasis k))| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ k : Fin d, η_V * dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)) :=
                        Finset.sum_le_sum fun k _ => hV_sens (stdBasis k)
                    _ = η_V * (V_fn D' r).trace := by
                        rw [← Finset.mul_sum]; congr 1
                        simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
                have htr_ge : (3 / 4 : ℝ) * (V_fn D' r).trace ≤ (V_fn D r).trace := by
                  have := (abs_le.mp htr_diff).1; nlinarith
                have htr_pos : 0 < (V_fn D r).trace := by linarith
                -- |vᵀ (H - H') v| ≤ (8/3) η_V vᵀ H' v
                have hH_diff : |dot v ((H D r - H D' r).mulVec v)| ≤ (8 / 3 : ℝ) * η_V * dot v ((H D' r).mulVec v) := by
                  have hHeq : dot v ((H D r - H D' r).mulVec v) =
                      dot v ((V_fn D r - V_fn D' r).mulVec v) / (V_fn D r).trace +
                      dot v ((H D' r).mulVec v) * (((V_fn D' r).trace - (V_fn D r).trace) / (V_fn D r).trace) := by
                    have h1 : H D r = (V_fn D r).trace⁻¹ • V_fn D r := by simp [H, htr_pos.ne']
                    have h2 : H D' r = (V_fn D' r).trace⁻¹ • V_fn D' r := by simp [H, htr'_pos.ne']
                    rw [h1, h2, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
                        dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right]
                    field_simp [htr_pos.ne', htr'_pos.ne']; ring
                  rw [hHeq]
                  have hH'_nn : 0 ≤ dot v ((H D' r).mulVec v) := psd_quadForm_nonneg (hH_psd D' r) v
                  have hV'_eq : dot v ((V_fn D' r).mulVec v) = (V_fn D' r).trace * dot v ((H D' r).mulVec v) := by
                    have h2 : H D' r = (V_fn D' r).trace⁻¹ • V_fn D' r := by simp [H, htr'_pos.ne']
                    rw [h2, Matrix.smul_mulVec, dot_smul_right]; field_simp [htr'_pos.ne']
                  have ht1 : |dot v ((V_fn D r - V_fn D' r).mulVec v) / (V_fn D r).trace| ≤
                      (4 / 3 : ℝ) * η_V * dot v ((H D' r).mulVec v) := by
                    rw [abs_div, abs_of_pos htr_pos, div_le_iff₀ htr_pos]
                    have h1 := hV_sens v; rw [hV'_eq] at h1
                    nlinarith [mul_nonneg hη_V_pos.le hH'_nn]
                  have ht2 : |dot v ((H D' r).mulVec v) * (((V_fn D' r).trace - (V_fn D r).trace) / (V_fn D r).trace)| ≤
                      (4 / 3 : ℝ) * η_V * dot v ((H D' r).mulVec v) := by
                    rw [abs_mul, abs_of_nonneg hH'_nn, abs_div, abs_of_pos htr_pos, abs_sub_comm]
                    have hdiv : |(V_fn D r).trace - (V_fn D' r).trace| / (V_fn D r).trace ≤ (4 / 3 : ℝ) * η_V := by
                      rw [div_le_iff₀ htr_pos]; nlinarith
                    have := mul_le_mul_of_nonneg_left hdiv hH'_nn
                    linarith
                  have htri := abs_add_le
                    (dot v ((V_fn D r - V_fn D' r).mulVec v) / (V_fn D r).trace)
                    (dot v ((H D' r).mulVec v) * (((V_fn D' r).trace - (V_fn D r).trace) / (V_fn D r).trace))
                  linarith
                -- K - K' = w (H - H') + (w - w') H'
                have hK_eq : dot v ((K D r - K D' r).mulVec v) =
                    w D r * dot v ((H D r - H D' r).mulVec v) + (w D r - w D' r) * dot v ((H D' r).mulVec v) := by
                  dsimp only [K]
                  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dot_sub_right, dot_smul_right]; ring
                rw [hK_eq]
                have hH'_nn : 0 ≤ dot v ((H D' r).mulVec v) := psd_quadForm_nonneg (hH_psd D' r) v
                have htri := abs_add_le (w D r * dot v ((H D r - H D' r).mulVec v))
                  ((w D r - w D' r) * dot v ((H D' r).mulVec v))
                rw [abs_mul, abs_of_nonneg (hw_nn D r), abs_mul, abs_of_nonneg hH'_nn] at htri
                have h1 : w D r * |dot v ((H D r - H D' r).mulVec v)| ≤ (8 / 3 : ℝ) * η_V * dot v ((H D' r).mulVec v) := by
                  calc w D r * |dot v ((H D r - H D' r).mulVec v)|
                      ≤ 1 * ((8 / 3 : ℝ) * η_V * dot v ((H D' r).mulVec v)) :=
                        mul_le_mul (hw_le1 D r) hH_diff (abs_nonneg _) zero_le_one
                    _ = (8 / 3 : ℝ) * η_V * dot v ((H D' r).mulVec v) := one_mul _
                have h2 : |w D r - w D' r| * dot v ((H D' r).mulVec v) ≤ η_V * dot v ((H D' r).mulVec v) :=
                  mul_le_mul_of_nonneg_right (le_trans hw_lip h16_le) hH'_nn
                nlinarith [hH'_nn, hη_V_pos]
            · push_neg at hmax
              have hw0 : w D r = 0 := le_antisymm (le_trans (le_max_left _ _) hmax) (hw_nn D r)
              have hw'0 : w D' r = 0 := le_antisymm (le_trans (le_max_right _ _) hmax) (hw_nn D' r)
              simp only [K, hw0, hw'0, zero_smul, sub_zero, Matrix.zero_mulVec, dot, Pi.zero_apply,
                         mul_zero, Finset.sum_const_zero, abs_zero]
              exact mul_nonneg (by positivity) (psd_quadForm_nonneg (hH_psd D' r) v)
          -- Apply hK_diff to v = D i and v = stdBasis k
          have h1 := (abs_le.mp (hK_diff (D i))).2
          have h2 : -((K D r - K D' r).trace) ≤ 4 * η_V * (H D' r).trace := by
            have htr_eq : (K D r - K D' r).trace =
                ∑ k : Fin d, dot (stdBasis k) ((K D r - K D' r).mulVec (stdBasis k)) := by
              simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
            have hH'_tr : (H D' r).trace =
                ∑ k : Fin d, dot (stdBasis k) ((H D' r).mulVec (stdBasis k)) := by
              simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
            rw [htr_eq, hH'_tr, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun k _ => ?_
            linarith [(abs_le.mp (hK_diff (stdBasis k))).1]
          linarith
        · -- Bad seed: -K' ⪯ K - K' ⪯ K implies X_iᵀ (K - K') X_i - tr(K - K') ≤ ‖X_i‖₂² + 1
          rw [Set.indicator_of_mem (by simp [hr])]
          have hK_psd : (K D r).PosSemidef := (hH_psd D r).smul (hw_nn D r)
          have hK'_psd : (K D' r).PosSemidef := (hH_psd D' r).smul (hw_nn D' r)
          have hK_tr : (K D r).trace ≤ 1 := by
            dsimp only [K]; rw [Matrix.trace_smul, smul_eq_mul, hH_tr D r]
            split_ifs <;> linarith [hw_le1 D r]
          have hK'_tr : (K D' r).trace ≤ 1 := by
            dsimp only [K]; rw [Matrix.trace_smul, smul_eq_mul, hH_tr D' r]
            split_ifs <;> linarith [hw_le1 D' r]
          have hq_le : dot (D i) ((K D r).mulVec (D i)) ≤ euclidNormSq (D i) := by
            have h1 := psd_quad_le_trace_mul_normSq hK_psd (D i)
            nlinarith [euclidNormSq_nonneg (D i)]
          have hq'_nn : 0 ≤ dot (D i) ((K D' r).mulVec (D i)) := psd_quadForm_nonneg hK'_psd (D i)
          have htr_nn : 0 ≤ (K D r).trace := psd_trace_nonneg hK_psd
          have hH'_nn : 0 ≤ 4 * η_V * (dot (D i) ((H D' r).mulVec (D i)) + (H D' r).trace) :=
            mul_nonneg (by positivity) (add_nonneg (psd_quadForm_nonneg (hH_psd D' r) (D i)) (psd_trace_nonneg (hH_psd D' r)))
          rw [Matrix.sub_mulVec, dot_sub_right, Matrix.trace_sub]
          linarith
      -- Integrate hpt over r ~ ρ_R and p ~ μ0.prod (stdGaussian d)!
      have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i)
          (μ0.prod (stdGaussian d)) (stdGaussian d) := by
        have h1 : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact h1.comp MeasureTheory.measurePreserving_fst
      have hnorm_int_p : Integrable (fun p : (Fin n → Vec d) × Vec d => euclidNormSq (p.1 i) + 1)
          (μ0.prod (stdGaussian d)) := by
        have h1 : Integrable (fun x : Vec d => euclidNormSq x + 1) (stdGaussian d) :=
          (integrable_finset_sum' Finset.univ fun j _ => stdGaussian_integrable_sq j).add (integrable_const 1)
        rw [← hmp_i.map_eq] at h1
        exact (integrable_map_measure h1.aestronglyMeasurable hmp_i.measurable.aemeasurable).mp h1
      have hnorm_val_p : (∫ p : (Fin n → Vec d) × Vec d, (euclidNormSq (p.1 i) + 1) ∂(μ0.prod (stdGaussian d))) =
          (d : ℝ) + 1 := by
        have h1 : (∫ x : Vec d, (euclidNormSq x + 1) ∂(stdGaussian d)) =
            ∫ p : (Fin n → Vec d) × Vec d, (euclidNormSq (p.1 i) + 1) ∂(μ0.prod (stdGaussian d)) := by
          conv_lhs => rw [← hmp_i.map_eq]
          exact integral_map hmp_i.measurable.aemeasurable
            (by rw [hmp_i.map_eq]
                exact ((integrable_finset_sum' Finset.univ fun j _ => stdGaussian_integrable_sq j).add
                  (integrable_const (1 : ℝ))).aestronglyMeasurable)
        have hint_nsq : Integrable (fun x : Vec d => euclidNormSq x) (stdGaussian d) :=
          integrable_finset_sum' Finset.univ fun j _ => stdGaussian_integrable_sq j
        rw [← h1, integral_add hint_nsq (integrable_const 1),
            stdGaussian_euclidNormSq_integral, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
            smul_eq_mul, one_mul]
      -- For fixed p, integrate hpt over r ~ ρ_R
      have hper_p : ∀ p : (Fin n → Vec d) × Vec d,
          (∫ r, (dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
                (K p.1 r - K (Function.update p.1 i p.2) r).trace) ∂ρ_R) ≤
          4 * η_V * (∫ r, (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
            (H (Function.update p.1 i p.2) r).trace) ∂ρ_R) +
          bad_prob * (euclidNormSq (p.1 i) + 1) := by
        intro p
        set D' := Function.update p.1 i p.2
        have hnb : Neighboring p.1 D' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
        have hint_L : Integrable (fun r => dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i)) - (K p.1 r - K D' r).trace) ρ_R := by
          have hm : Measurable (fun r => dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i)) - (K p.1 r - K D' r).trace) := by
            simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.trace, Matrix.diag_apply]
            refine (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                (((hK_meas j a).comp (Measurable.prodMk measurable_const measurable_id)).sub
                  ((hK_meas j a).comp (Measurable.prodMk measurable_const measurable_id))).mul measurable_const)).sub
              (Finset.measurable_sum Finset.univ fun j _ =>
                ((hK_meas j j).comp (Measurable.prodMk measurable_const measurable_id)).sub
                  ((hK_meas j j).comp (Measurable.prodMk measurable_const measurable_id)))
          refine Integrable.of_bound hm.aestronglyMeasurable
            ((d : ℝ) * (d : ℝ) * (euclidNormSq (p.1 i) + 1) * 2 + 2 * (d : ℝ)) (ae_of_all _ fun r => ?_)
          rw [Real.norm_eq_abs]
          have h1 : |dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i))| ≤ 2 * (euclidNormSq (p.1 i) + 1) * ((d : ℝ) * (d : ℝ)) := by
            simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply]
            calc |∑ j : Fin d, p.1 i j * ∑ a : Fin d, (K p.1 r j a - K D' r j a) * p.1 i a|
                ≤ ∑ j : Fin d, |p.1 i j| * ∑ a : Fin d, |K p.1 r j a - K D' r j a| * |p.1 i a| := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
                  rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun a _ => by rw [abs_mul])) (abs_nonneg _)
              _ ≤ ∑ _j : Fin d, ∑ _a : Fin d, 2 * (euclidNormSq (p.1 i) + 1) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun a _ => ?_
                  have hkd : |K p.1 r j a - K D' r j a| ≤ 2 := by
                    have := abs_sub_le (K p.1 r j a) 0 (K D' r j a); simp at this
                    linarith [hK_entry_bdd p.1 r j a, hK_entry_bdd D' r j a]
                  have hprod : |p.1 i j| * |p.1 i a| ≤ euclidNormSq (p.1 i) + 1 := by
                    have h1 : (p.1 i j) ^ 2 ≤ euclidNormSq (p.1 i) :=
                      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                    have h2 : (p.1 i a) ^ 2 ≤ euclidNormSq (p.1 i) :=
                      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                    nlinarith [sq_abs (p.1 i j), sq_abs (p.1 i a), sq_nonneg (|p.1 i j| - |p.1 i a|)]
                  have hmul : |p.1 i j| * (|K p.1 r j a - K D' r j a| * |p.1 i a|) =
                      |K p.1 r j a - K D' r j a| * (|p.1 i j| * |p.1 i a|) := by ring
                  rw [hmul]
                  exact mul_le_mul hkd hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
              _ = 2 * (euclidNormSq (p.1 i) + 1) * ((d : ℝ) * (d : ℝ)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
          have h2 : |(K p.1 r - K D' r).trace| ≤ 2 * (d : ℝ) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply]
            calc |∑ j : Fin d, (K p.1 r j j - K D' r j j)|
                ≤ ∑ j : Fin d, |K p.1 r j j - K D' r j j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin d, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
                  have := abs_sub_le (K p.1 r j j) 0 (K D' r j j); simp at this
                  linarith [hK_entry_bdd p.1 r j j, hK_entry_bdd D' r j j]
              _ = 2 * (d : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          have htri := abs_sub_le (dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i))) 0 ((K p.1 r - K D' r).trace)
          simp only [sub_zero, zero_sub, abs_neg] at htri
          nlinarith
        have hint_H : Integrable (fun r => dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) ρ_R := by
          have hm : Measurable (fun r => dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) := by
            simp only [dot, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
            exact (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                ((hH_meas j a).comp (Measurable.prodMk measurable_const measurable_id)).mul measurable_const)).add
              (Finset.measurable_sum Finset.univ fun j _ =>
                (hH_meas j j).comp (Measurable.prodMk measurable_const measurable_id))
          refine Integrable.of_bound hm.aestronglyMeasurable (euclidNormSq (p.1 i) + 1) (ae_of_all _ fun r => ?_)
          have hH_tr_le : (H D' r).trace ≤ 1 := by rw [hH_tr D' r]; split_ifs <;> norm_num
          have hq_le : dot (p.1 i) ((H D' r).mulVec (p.1 i)) ≤ euclidNormSq (p.1 i) := by
            have h1 := psd_quad_le_trace_mul_normSq (hH_psd D' r) (p.1 i)
            nlinarith [euclidNormSq_nonneg (p.1 i)]
          rw [Real.norm_of_nonneg (add_nonneg (psd_quadForm_nonneg (hH_psd D' r) (p.1 i)) (psd_trace_nonneg (hH_psd D' r)))]
          linarith
        have hint_ind : Integrable ((G p.1 D')ᶜ.indicator (fun _ => euclidNormSq (p.1 i) + 1)) ρ_R :=
          (integrable_const _).indicator (hG_meas p.1 D').compl
        calc (∫ r, (dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i)) - (K p.1 r - K D' r).trace) ∂ρ_R)
            ≤ ∫ r, (4 * η_V * (dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) +
                (G p.1 D')ᶜ.indicator (fun _ => euclidNormSq (p.1 i) + 1) r) ∂ρ_R :=
              integral_mono hint_L ((hint_H.const_mul _).add hint_ind) (hpt p)
          _ = 4 * η_V * (∫ r, (dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) ∂ρ_R) +
              ρ_R.real (G p.1 D')ᶜ * (euclidNormSq (p.1 i) + 1) := by
              rw [integral_add (hint_H.const_mul _) hint_ind, integral_const_mul,
                  integral_indicator_const _ (hG_meas p.1 D').compl, smul_eq_mul]
          _ ≤ 4 * η_V * (∫ r, (dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) ∂ρ_R) +
              bad_prob * (euclidNormSq (p.1 i) + 1) := by
              linarith [mul_le_mul_of_nonneg_right (hG_bad p.1 D' hnb) (add_nonneg (euclidNormSq_nonneg (p.1 i)) zero_le_one)]
      -- Now integrate hper_p over p ~ μ0.prod (stdGaussian d) and evaluate the H' integral via swap!
      have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
      have hH_swap_le : (∫ p : (Fin n → Vec d) × Vec d,
          ∫ r, (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
            (H (Function.update p.1 i p.2) r).trace) ∂ρ_R ∂(μ0.prod (stdGaussian d))) ≤ 2 := by
        let ψ : (Fin n → Vec d) × Vec d → ℝ := fun p =>
          ∫ r, (dot p.2 ((H p.1 r).mulVec p.2) + (H p.1 r).trace) ∂ρ_R
        have hψ_meas : Measurable ψ := by
          refine measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
            dot q.1.2 ((H q.1.1 q.2).mulVec q.1.2) + (H q.1.1 q.2).trace) ?_
          simp only [dot, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
          exact (Finset.measurable_sum Finset.univ fun j _ =>
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                ((hH_meas j a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
                  ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)))).add
            (Finset.measurable_sum Finset.univ fun j _ =>
              (hH_meas j j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        have hψ_int : Integrable ψ (μ0.prod (stdGaussian d)) := by
          have hdom : Integrable (fun p : (Fin n → Vec d) × Vec d => euclidNormSq p.2 + 1) (μ0.prod (stdGaussian d)) :=
            ((integrable_finset_sum' Finset.univ fun j _ => stdGaussian_integrable_sq j).add (integrable_const 1)).comp_snd μ0
          refine hdom.mono' hψ_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun r =>
            add_nonneg (psd_quadForm_nonneg (hH_psd p.1 r) p.2) (psd_trace_nonneg (hH_psd p.1 r)))]
          calc ψ p ≤ ∫ _r, (euclidNormSq p.2 + 1) ∂ρ_R := by
                refine integral_mono (Integrable.of_bound
                  (by
                    have : Measurable (fun r => dot p.2 ((H p.1 r).mulVec p.2) + (H p.1 r).trace) := by
                      simp only [dot, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
                      exact (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul
                        (Finset.measurable_sum Finset.univ fun a _ =>
                          ((hH_meas j a).comp (Measurable.prodMk measurable_const measurable_id)).mul measurable_const)).add
                        (Finset.measurable_sum Finset.univ fun j _ =>
                          (hH_meas j j).comp (Measurable.prodMk measurable_const measurable_id))
                    exact this.aestronglyMeasurable) (euclidNormSq p.2 + 1) (ae_of_all _ fun r => by
                      have hH_tr_le : (H p.1 r).trace ≤ 1 := by rw [hH_tr p.1 r]; split_ifs <;> norm_num
                      have hq_le : dot p.2 ((H p.1 r).mulVec p.2) ≤ euclidNormSq p.2 := by
                        have h1 := psd_quad_le_trace_mul_normSq (hH_psd p.1 r) p.2
                        nlinarith [euclidNormSq_nonneg p.2]
                      rw [Real.norm_of_nonneg (add_nonneg (psd_quadForm_nonneg (hH_psd p.1 r) p.2) (psd_trace_nonneg (hH_psd p.1 r)))]
                      linarith))
                  (integrable_const _) (fun r => by
                    have hH_tr_le : (H p.1 r).trace ≤ 1 := by rw [hH_tr p.1 r]; split_ifs <;> norm_num
                    have hq_le : dot p.2 ((H p.1 r).mulVec p.2) ≤ euclidNormSq p.2 := by
                      have h1 := psd_quad_le_trace_mul_normSq (hH_psd p.1 r) p.2
                      nlinarith [euclidNormSq_nonneg p.2]
                    linarith)
            _ = euclidNormSq p.2 + 1 := by
                rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have hsw_eq : (∫ p : (Fin n → Vec d) × Vec d,
            ∫ r, (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
              (H (Function.update p.1 i p.2) r).trace) ∂ρ_R ∂(μ0.prod (stdGaussian d))) =
            ∫ p : (Fin n → Vec d) × Vec d, ψ p ∂(μ0.prod (stdGaussian d)) := by
          conv_rhs => rw [← hmp_sw.map_eq]
          exact (integral_map hmp_sw.measurable.aemeasurable (by rw [hmp_sw.map_eq]; exact hψ_meas.aestronglyMeasurable)).symm
        rw [hsw_eq, integral_prod _ hψ_int]
        have hinner_D : ∀ D : Fin n → Vec d, (∫ x : Vec d, ψ (D, x) ∂(stdGaussian d)) ≤ 2 := by
          intro D
          -- Fubini on (stdGaussian d).prod ρ_R!
          have hint_xr : Integrable (fun xr : Vec d × R => dot xr.1 ((H D xr.2).mulVec xr.1) + (H D xr.2).trace)
              ((stdGaussian d).prod ρ_R) := by
            have hdom : Integrable (fun xr : Vec d × R => euclidNormSq xr.1 + 1) ((stdGaussian d).prod ρ_R) :=
              ((integrable_finset_sum' Finset.univ fun j _ => stdGaussian_integrable_sq j).add (integrable_const 1)).comp_fst ρ_R
            have hm : Measurable (fun xr : Vec d × R => dot xr.1 ((H D xr.2).mulVec xr.1) + (H D xr.2).trace) := by
              simp only [dot, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
              exact (Finset.measurable_sum Finset.univ fun j _ =>
                ((measurable_pi_apply j).comp measurable_fst).mul
                  (Finset.measurable_sum Finset.univ fun a _ =>
                    ((hH_meas j a).comp (Measurable.prodMk measurable_const measurable_snd)).mul
                      ((measurable_pi_apply a).comp measurable_fst))).add
                (Finset.measurable_sum Finset.univ fun j _ =>
                  (hH_meas j j).comp (Measurable.prodMk measurable_const measurable_snd))
            refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨x, r⟩ => ?_)
            have hH_tr_le : (H D r).trace ≤ 1 := by rw [hH_tr D r]; split_ifs <;> norm_num
            have hq_le : dot x ((H D r).mulVec x) ≤ euclidNormSq x := by
              have h1 := psd_quad_le_trace_mul_normSq (hH_psd D r) x
              nlinarith [euclidNormSq_nonneg x]
            rw [Real.norm_of_nonneg (add_nonneg (psd_quadForm_nonneg (hH_psd D r) x) (psd_trace_nonneg (hH_psd D r)))]
            linarith
          have hfub := integral_integral_swap (f := fun x r => dot x ((H D r).mulVec x) + (H D r).trace) hint_xr
          change (∫ x : Vec d, ∫ r : R, (dot x ((H D r).mulVec x) + (H D r).trace) ∂ρ_R ∂(stdGaussian d)) ≤ 2
          rw [hfub]
          have hper_r : ∀ r : R, (∫ x : Vec d, (dot x ((H D r).mulVec x) + (H D r).trace) ∂(stdGaussian d)) ≤ 2 := by
            intro r
            have hint_q : Integrable (fun x : Vec d => dot x ((H D r).mulVec x)) (stdGaussian d) := by
              have hrew : (fun x : Vec d => dot x ((H D r).mulVec x)) =
                  fun x => ∑ j : Fin d, ∑ a : Fin d, H D r j a * (x j * x a) := by
                ext x; simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
              rw [hrew]
              exact integrable_finset_sum' Finset.univ fun j _ => integrable_finset_sum' Finset.univ fun a _ =>
                (stdGaussian_integrable_mul j a).const_mul (H D r j a)
            rw [integral_add hint_q (integrable_const _), stdGaussian_quadForm_integral,
                integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
            have htr : (H D r).trace ≤ 1 := by rw [hH_tr D r]; split_ifs <;> norm_num
            linarith
          calc (∫ r : R, ∫ x : Vec d, (dot x ((H D r).mulVec x) + (H D r).trace) ∂(stdGaussian d) ∂ρ_R)
              ≤ ∫ _r : R, (2 : ℝ) ∂ρ_R := integral_mono hint_xr.integral_prod_right (integrable_const 2) hper_r
            _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        calc (∫ D : Fin n → Vec d, ∫ x : Vec d, ψ (D, x) ∂(stdGaussian d) ∂μ0)
            ≤ ∫ _D : Fin n → Vec d, (2 : ℝ) ∂μ0 := integral_mono hψ_int.integral_prod_left (integrable_const 2) hinner_D
          _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hint_lhs_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
          ∫ r, (dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
            (K p.1 r - K (Function.update p.1 i p.2) r).trace) ∂ρ_R) (μ0.prod (stdGaussian d)) := by
        -- Dominated by 2 * (d^2 + d) * (‖p.1 i‖₂² + 1)
        have hdom := hnorm_int_p.const_mul (2 * ((d : ℝ) * (d : ℝ) + (d : ℝ)))
        have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) := by
          refine measurable_pi_iff.mpr fun k => ?_
          by_cases hki : k = i
          · subst hki; simp [Function.update_self]; exact measurable_snd
          · simp [Function.update_of_ne hki]; exact (measurable_pi_apply k).comp measurable_fst
        have hm_f : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
            dot (q.1.1 i) ((K q.1.1 q.2 - K (Function.update q.1.1 i q.1.2) q.2).mulVec (q.1.1 i)) -
              (K q.1.1 q.2 - K (Function.update q.1.1 i q.1.2) q.2).trace) := by
          simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.trace, Matrix.diag_apply]
          refine (Finset.measurable_sum Finset.univ fun j _ =>
            ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                (((hK_meas j a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
                  ((hK_meas j a).comp ((hm_upd.comp measurable_fst).prodMk measurable_snd))).mul
                  ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))))).sub
            (Finset.measurable_sum Finset.univ fun j _ =>
              ((hK_meas j j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
                ((hK_meas j j).comp ((hm_upd.comp measurable_fst).prodMk measurable_snd)))
        refine hdom.mono' (measurable_integral_prod_right hm_f).aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs]
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (2 * ((d : ℝ) * (d : ℝ) + (d : ℝ)) * (euclidNormSq (p.1 i) + 1)) ∂ρ_R := by
              refine integral_mono (Integrable.of_bound
                (hm_f.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
                (2 * ((d : ℝ) * (d : ℝ) + (d : ℝ)) * (euclidNormSq (p.1 i) + 1)) (ae_of_all _ fun r => by
                  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]
                  set D' := Function.update p.1 i p.2
                  have h1 : |dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i))| ≤ 2 * (euclidNormSq (p.1 i) + 1) * ((d : ℝ) * (d : ℝ)) := by
                    simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply]
                    calc |∑ j : Fin d, p.1 i j * ∑ a : Fin d, (K p.1 r j a - K D' r j a) * p.1 i a|
                        ≤ ∑ j : Fin d, |p.1 i j| * ∑ a : Fin d, |K p.1 r j a - K D' r j a| * |p.1 i a| := by
                          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
                          rw [abs_mul]
                          refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
                            (Finset.sum_le_sum fun a _ => by rw [abs_mul])) (abs_nonneg _)
                      _ ≤ ∑ _j : Fin d, ∑ _a : Fin d, 2 * (euclidNormSq (p.1 i) + 1) := by
                          refine Finset.sum_le_sum fun j _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_le_sum fun a _ => ?_
                          have hkd : |K p.1 r j a - K D' r j a| ≤ 2 := by
                            have := abs_sub_le (K p.1 r j a) 0 (K D' r j a); simp at this
                            linarith [hK_entry_bdd p.1 r j a, hK_entry_bdd D' r j a]
                          have hprod : |p.1 i j| * |p.1 i a| ≤ euclidNormSq (p.1 i) + 1 := by
                            have h1 : (p.1 i j) ^ 2 ≤ euclidNormSq (p.1 i) :=
                              Finset.single_le_sum (f := fun k => (p.1 i k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                            have h2 : (p.1 i a) ^ 2 ≤ euclidNormSq (p.1 i) :=
                              Finset.single_le_sum (f := fun k => (p.1 i k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                            nlinarith [sq_abs (p.1 i j), sq_abs (p.1 i a), sq_nonneg (|p.1 i j| - |p.1 i a|)]
                          have hmul : |p.1 i j| * (|K p.1 r j a - K D' r j a| * |p.1 i a|) =
                              |K p.1 r j a - K D' r j a| * (|p.1 i j| * |p.1 i a|) := by ring
                          rw [hmul]
                          exact mul_le_mul hkd hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
                      _ = 2 * (euclidNormSq (p.1 i) + 1) * ((d : ℝ) * (d : ℝ)) := by
                          simp [Finset.sum_const, nsmul_eq_mul]; ring
                  have h2 : |(K p.1 r - K D' r).trace| ≤ 2 * (d : ℝ) := by
                    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply]
                    calc |∑ j : Fin d, (K p.1 r j j - K D' r j j)|
                        ≤ ∑ j : Fin d, |K p.1 r j j - K D' r j j| := Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _j : Fin d, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
                          have := abs_sub_le (K p.1 r j j) 0 (K D' r j j); simp at this
                          linarith [hK_entry_bdd p.1 r j j, hK_entry_bdd D' r j j]
                      _ = 2 * (d : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
                  have htri := abs_sub_le (dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i))) 0 ((K p.1 r - K D' r).trace)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  nlinarith [euclidNormSq_nonneg (p.1 i), Nat.cast_nonneg (α := ℝ) d])).abs
                (integrable_const _) (fun r => by
                  set D' := Function.update p.1 i p.2
                  have h1 : |dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i))| ≤ 2 * (euclidNormSq (p.1 i) + 1) * ((d : ℝ) * (d : ℝ)) := by
                    simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply]
                    calc |∑ j : Fin d, p.1 i j * ∑ a : Fin d, (K p.1 r j a - K D' r j a) * p.1 i a|
                        ≤ ∑ j : Fin d, |p.1 i j| * ∑ a : Fin d, |K p.1 r j a - K D' r j a| * |p.1 i a| := by
                          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
                          rw [abs_mul]
                          refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
                            (Finset.sum_le_sum fun a _ => by rw [abs_mul])) (abs_nonneg _)
                      _ ≤ ∑ _j : Fin d, ∑ _a : Fin d, 2 * (euclidNormSq (p.1 i) + 1) := by
                          refine Finset.sum_le_sum fun j _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_le_sum fun a _ => ?_
                          have hkd : |K p.1 r j a - K D' r j a| ≤ 2 := by
                            have := abs_sub_le (K p.1 r j a) 0 (K D' r j a); simp at this
                            linarith [hK_entry_bdd p.1 r j a, hK_entry_bdd D' r j a]
                          have hprod : |p.1 i j| * |p.1 i a| ≤ euclidNormSq (p.1 i) + 1 := by
                            have h1 : (p.1 i j) ^ 2 ≤ euclidNormSq (p.1 i) :=
                              Finset.single_le_sum (f := fun k => (p.1 i k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                            have h2 : (p.1 i a) ^ 2 ≤ euclidNormSq (p.1 i) :=
                              Finset.single_le_sum (f := fun k => (p.1 i k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
                            nlinarith [sq_abs (p.1 i j), sq_abs (p.1 i a), sq_nonneg (|p.1 i j| - |p.1 i a|)]
                          have hmul : |p.1 i j| * (|K p.1 r j a - K D' r j a| * |p.1 i a|) =
                              |K p.1 r j a - K D' r j a| * (|p.1 i j| * |p.1 i a|) := by ring
                          rw [hmul]
                          exact mul_le_mul hkd hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
                      _ = 2 * (euclidNormSq (p.1 i) + 1) * ((d : ℝ) * (d : ℝ)) := by
                          simp [Finset.sum_const, nsmul_eq_mul]; ring
                  have h2 : |(K p.1 r - K D' r).trace| ≤ 2 * (d : ℝ) := by
                    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply]
                    calc |∑ j : Fin d, (K p.1 r j j - K D' r j j)|
                        ≤ ∑ j : Fin d, |K p.1 r j j - K D' r j j| := Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _j : Fin d, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
                          have := abs_sub_le (K p.1 r j j) 0 (K D' r j j); simp at this
                          linarith [hK_entry_bdd p.1 r j j, hK_entry_bdd D' r j j]
                      _ = 2 * (d : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
                  have htri := abs_sub_le (dot (p.1 i) ((K p.1 r - K D' r).mulVec (p.1 i))) 0 ((K p.1 r - K D' r).trace)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  nlinarith [euclidNormSq_nonneg (p.1 i), Nat.cast_nonneg (α := ℝ) d])
          _ = 2 * ((d : ℝ) * (d : ℝ) + (d : ℝ)) * (euclidNormSq (p.1 i) + 1) := by
              rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hint_H_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
          ∫ r, (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
            (H (Function.update p.1 i p.2) r).trace) ∂ρ_R) (μ0.prod (stdGaussian d)) := by
        let ψ : (Fin n → Vec d) × Vec d → ℝ := fun p =>
          ∫ r, (dot p.2 ((H p.1 r).mulVec p.2) + (H p.1 r).trace) ∂ρ_R
        have hψ_meas : Measurable ψ := by
          refine measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
            dot q.1.2 ((H q.1.1 q.2).mulVec q.1.2) + (H q.1.1 q.2).trace) ?_
          simp only [dot, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
          exact (Finset.measurable_sum Finset.univ fun j _ =>
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                ((hH_meas j a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
                  ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)))).add
            (Finset.measurable_sum Finset.univ fun j _ =>
              (hH_meas j j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        refine hnorm_int_p.mono' (hψ_meas.comp hmp_sw.measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
        set D' := Function.update p.1 i p.2
        rw [Real.norm_of_nonneg (integral_nonneg fun r =>
          add_nonneg (psd_quadForm_nonneg (hH_psd D' r) (p.1 i)) (psd_trace_nonneg (hH_psd D' r)))]
        have hpt_le : ∀ r, dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace ≤ euclidNormSq (p.1 i) + 1 := by
          intro r
          have hH_tr_le : (H D' r).trace ≤ 1 := by rw [hH_tr D' r]; split_ifs <;> norm_num
          have hq_le : dot (p.1 i) ((H D' r).mulVec (p.1 i)) ≤ euclidNormSq (p.1 i) := by
            have h1 := psd_quad_le_trace_mul_normSq (hH_psd D' r) (p.1 i)
            nlinarith [euclidNormSq_nonneg (p.1 i)]
          linarith
        calc (∫ r, (dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) ∂ρ_R)
            ≤ ∫ _r, (euclidNormSq (p.1 i) + 1) ∂ρ_R := by
              refine integral_mono (Integrable.of_bound
                (by
                  have : Measurable (fun r => dot (p.1 i) ((H D' r).mulVec (p.1 i)) + (H D' r).trace) := by
                    simp only [dot, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply]
                    exact (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul
                      (Finset.measurable_sum Finset.univ fun a _ =>
                        ((hH_meas j a).comp (Measurable.prodMk measurable_const measurable_id)).mul measurable_const)).add
                      (Finset.measurable_sum Finset.univ fun j _ =>
                        (hH_meas j j).comp (Measurable.prodMk measurable_const measurable_id))
                  exact this.aestronglyMeasurable) (euclidNormSq (p.1 i) + 1) (ae_of_all _ fun r => by
                    rw [Real.norm_of_nonneg (add_nonneg (psd_quadForm_nonneg (hH_psd D' r) (p.1 i)) (psd_trace_nonneg (hH_psd D' r)))]
                    exact hpt_le r)) (integrable_const _) hpt_le
          _ = euclidNormSq (p.1 i) + 1 := by
              rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      calc (∫ p : (Fin n → Vec d) × Vec d,
              ∫ r, (dot (p.1 i) ((K p.1 r - K (Function.update p.1 i p.2) r).mulVec (p.1 i)) -
                (K p.1 r - K (Function.update p.1 i p.2) r).trace) ∂ρ_R ∂(μ0.prod (stdGaussian d)))
          ≤ ∫ p : (Fin n → Vec d) × Vec d,
              (4 * η_V * (∫ r, (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
                (H (Function.update p.1 i p.2) r).trace) ∂ρ_R) + bad_prob * (euclidNormSq (p.1 i) + 1))
              ∂(μ0.prod (stdGaussian d)) :=
            integral_mono hint_lhs_p ((hint_H_p.const_mul _).add (hnorm_int_p.const_mul _)) hper_p
        _ = 4 * η_V * (∫ p : (Fin n → Vec d) × Vec d,
              ∫ r, (dot (p.1 i) ((H (Function.update p.1 i p.2) r).mulVec (p.1 i)) +
                (H (Function.update p.1 i p.2) r).trace) ∂ρ_R ∂(μ0.prod (stdGaussian d))) +
            bad_prob * ((d : ℝ) + 1) := by
            rw [integral_add (hint_H_p.const_mul _) (hnorm_int_p.const_mul _),
                integral_const_mul, integral_const_mul, hnorm_val_p]
        _ ≤ 8 * η_V + bad_prob * ((d : ℝ) + 1) := by nlinarith [hη_V_pos, hH_swap_le]
    calc ∑ i : Fin n, ∫ p, ∫ r, _ ∂ρ_R ∂(μ0.prod (stdGaussian d))
        ≤ ∑ _i : Fin n, (8 * η_V + bad_prob * ((d : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hper_i i
      _ = (n : ℝ) * (8 * η_V + bad_prob * ((d : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcomb : ∑ j : Fin d, ∑ a : Fin d,
      ∫ D, ∫ r, w D r * (H D r a a + (if j = a then H D r j j else 0) - 2 * (H D r j a) ^ 2) ∂ρ_R ∂μ0 =
      ∑ j : Fin d, ∑ a : Fin d, ∑ i : Fin n,
        ∫ p : (Fin n → Vec d) × Vec d,
          (p.1 i j * p.1 i a - if j = a then 1 else 0) *
            (∫ r, (K p.1 r j a - K (Function.update p.1 i p.2) r j a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => hpair_id j a
  linarith

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
