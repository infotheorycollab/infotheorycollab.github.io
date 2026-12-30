import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TailCancel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemma 4: Universal Trace Control via Anderson--Borell

Formalizes Lemma~\ref{lem:trace-control}:
- Anderson's inequality for centrally symmetric log-concave measures (`anderson_ineq`);
- Borell's log-concavity tail lemma (`borell_lemma`);
- Reverse-Markov high-accuracy event lower bounds (`1/5` at `θ = 7/12`, `1/13` at `θ = 23/36`);
- Center norm bound `‖u‖₂ ≤ α` and universal trace bounds `tr C ≤ 60 α²` (unmixed, `S ≡ 1`)
  and `tr C ≤ 5616 α²` (random scale `S ∈ [0, 1]` with `Pr[S ≥ 1/2] ≥ 3/4`).
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-- **Anderson's inequality** for centrally symmetric log-concave measures:
if `L_law` is spherically symmetric and log-concave, and `K ⊆ ℝᵈ` is measurable, convex,
and centrally symmetric (`x ∈ K → -x ∈ K`), then `L_law(K - x₀) ≤ L_law(K)` for all `x₀`. -/
theorem anderson_ineq {d : ℕ} {L_law : Measure (Vec d)}
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    {K : Set (Vec d)} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (x₀ : Vec d) :
    L_law.real {x : Vec d | x + x₀ ∈ K} ≤ L_law.real K := by
  let A : Set (Vec d) := {x : Vec d | x + x₀ ∈ K}
  let B : Set (Vec d) := {x : Vec d | x - x₀ ∈ K}
  have hA_meas : MeasurableSet A := (measurable_id.add measurable_const) hK_meas
  have hB_meas : MeasurableSet B := (measurable_id.sub measurable_const) hK_meas
  have hmid : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y ∈ K := by
    intro x hx y hy
    have heq : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y =
        (1 / 2 : ℝ) • (x + x₀) + (1 / 2 : ℝ) • (y - x₀) := by
      ext i; simp; ring
    rw [heq]
    exact hK_conv hx hy (by norm_num) (by norm_num) (by norm_num)
  have hlc := hL_lc A B K hA_meas hB_meas hK_meas (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hmid
  -- By central symmetry (U = -1), L_law.real B = L_law.real A
  have hAB : L_law.real B = L_law.real A := by
    have hneg_orth : IsOrthogonal (-1 : Mat d) := by unfold IsOrthogonal; simp
    have hsym := hL_sym (-1) hneg_orth
    rw [Measure.real_def, Measure.real_def]
    conv_lhs => rw [← hsym]
    rw [Measure.map_apply (measurable_mulVec (-1)) hB_meas]
    congr 2; ext x
    simp only [B, A, mem_preimage, mem_setOf_eq, Matrix.neg_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      have h1 := hK_sym _ h
      have h2 : -(-x - x₀) = x + x₀ := by abel
      rwa [h2] at h1
    · intro h
      have h1 := hK_sym _ h
      have h2 : -(x + x₀) = -x - x₀ := by abel
      rwa [h2] at h1
  rw [hAB, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hlc
  have hsq : (L_law.real A) ^ (1 / 2 : ℝ) * (L_law.real A) ^ (1 / 2 : ℝ) = L_law.real A := by
    by_cases h0 : L_law.real A = 0
    · simp [h0]
    · have hpos : 0 < L_law.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      rw [← Real.rpow_add hpos]; norm_num
  linarith

/-- **Borell's log-concavity tail lemma**:
if `L_law` is a log-concave probability measure on `ℝᵈ` and
`K = {x | ‖M x‖₂ ≤ α}` has `p_K = L_law.real K > 1/2`, then for every `t ≥ 1`,
`L_law.real {x | t * α < ‖M x‖₂} ≤ ((1 - p_K) / p_K) ^ ((t + 1) / 2)`. -/
theorem borell_lemma {d : ℕ} {L_law : Measure (Vec d)} [IsProbabilityMeasure L_law]
    (hL_lc : IsLogConcaveMeasure L_law) (M : Mat d) {α : ℝ} (hα : 0 < α)
    (hK_gt : (1 / 2 : ℝ) < L_law.real {x : Vec d | euclidNorm (M.mulVec x) ≤ α}) :
    ∀ t : ℝ, 1 ≤ t →
      L_law.real {x : Vec d | t * α < euclidNorm (M.mulVec x)} ≤
      ((1 - L_law.real {x : Vec d | euclidNorm (M.mulVec x) ≤ α}) /
        L_law.real {x : Vec d | euclidNorm (M.mulVec x) ≤ α}) ^ ((t + 1) / 2) := by
  intro t ht
  set K : Set (Vec d) := {x : Vec d | euclidNorm (M.mulVec x) ≤ α}
  set pK : ℝ := L_law.real K
  have hpK_pos : 0 < pK := by linarith
  have hpK_le1 : pK ≤ 1 := by
    dsimp only [pK]; rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
  have hmeas_norm : Measurable (fun x : Vec d => euclidNorm (M.mulVec x)) :=
    Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).comp (measurable_mulVec M))
  have hK_meas : MeasurableSet K := measurableSet_le hmeas_norm measurable_const
  have hKc_real : L_law.real Kᶜ = 1 - pK := by
    rw [Measure.real_def, prob_compl_eq_one_sub hK_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · -- t = 1: Kᶜ has measure 1 - pK ≤ (1 - pK) / pK
    have heq : {x : Vec d | (1 : ℝ) * α < euclidNorm (M.mulVec x)} = Kᶜ := by
      ext x; simp [K]
    rw [heq, hKc_real, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one]
    exact le_div_self (by linarith) hpK_pos hpK_le1
  · -- t > 1: set lam = (t - 1) / (t + 1) ∈ (0, 1)
    set lam : ℝ := (t - 1) / (t + 1)
    have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1mlam : 1 - lam = 2 / (t + 1) := by
      dsimp only [lam]; field_simp [(show (0 : ℝ) < t + 1 by linarith).ne']; ring
    set Tset : Set (Vec d) := {x : Vec d | t * α < euclidNorm (M.mulVec x)}
    have hT_meas : MeasurableSet Tset := measurableSet_lt measurable_const hmeas_norm
    have hinc : ∀ x ∈ K, ∀ y ∈ Tset, lam • x + (1 - lam) • y ∈ Kᶜ := by
      intro x hx y hy
      simp only [K, Tset, mem_compl_iff, mem_setOf_eq, not_le] at hx hy ⊢
      -- By triangle inequality: ‖M((1-lam)y)‖ ≤ ‖M(lam x + (1-lam)y)‖ + ‖M(-lam x)‖
      have htri := euclidNorm_add_le (M.mulVec (lam • x + (1 - lam) • y)) (M.mulVec (-(lam • x)))
      have hsum : M.mulVec (lam • x + (1 - lam) • y) + M.mulVec (-(lam • x)) =
          (1 - lam) • M.mulVec y := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_neg,
            Matrix.mulVec_smul]
        abel
      rw [hsum, euclidNorm_smul, abs_of_pos (by linarith : 0 < 1 - lam),
          Matrix.mulVec_neg, euclidNorm_neg, Matrix.mulVec_smul, euclidNorm_smul,
          abs_of_pos hlam0] at htri
      have hval : (1 - lam) * (t * α) - lam * α = α := by
        rw [h1mlam]; dsimp only [lam]
        field_simp [(show (0 : ℝ) < t + 1 by linarith).ne']; ring
      nlinarith
    have hlc := hL_lc K Tset Kᶜ hK_meas hT_meas hK_meas.compl hlam0 hlam1 hinc
    rw [hKc_real] at hlc
    -- pK^lam * (L_law.real Tset)^(2/(t+1)) ≤ 1 - pK
    have h1 : (L_law.real Tset) ^ (2 / (t + 1)) ≤ (1 - pK) / pK ^ lam := by
      rw [h1mlam] at hlc
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hpK_pos _)).mpr hlc
    -- Raise both sides to power (t + 1) / 2 > 0
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _) h1
      (show (0 : ℝ) ≤ (t + 1) / 2 by linarith)
    rw [← Real.rpow_mul measureReal_nonneg,
        show (2 / (t + 1)) * ((t + 1) / 2) = 1 by field_simp [(show (0 : ℝ) < t + 1 by linarith).ne'],
        Real.rpow_one] at hpow
    have hrhs_le : ((1 - pK) / pK ^ lam) ^ ((t + 1) / 2) ≤ ((1 - pK) / pK) ^ ((t + 1) / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      refine div_le_div_of_nonneg_left (by linarith) hpK_pos ?_
      -- pK ≤ pK^lam since 0 < pK ≤ 1 and lam < 1
      calc pK = pK ^ (1 : ℝ) := (Real.rpow_one pK).symm
        _ ≤ pK ^ lam := Real.rpow_le_rpow_of_exponent_ge hpK_pos hpK_le1 hlam1.le
    exact le_trans hpow hrhs_le

/-- Helper: integrating an exponential tail `Pr[‖M x‖₂ > t α] ≤ exp(-β (t + 1))` for `t ≥ 1`
yields `tr(M Mᵀ) / α² ≤ 1 + 2 exp(-2 β) (1/β + 1/β²)`. -/
lemma trace_le_of_borell_tail {d : ℕ} {L_law : Measure (Vec d)}
    (hL_iso : IsIsotropic L_law) (M : Mat d) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (htail : ∀ t : ℝ, 1 ≤ t →
      L_law.real {x : Vec d | t * α < euclidNorm (M.mulVec x)} ≤ Real.exp (-β * (t + 1))) :
    (M * Mᵀ).trace / α ^ 2 ≤ 1 + 2 * Real.exp (-2 * β) * (1 / β + 1 / β ^ 2) := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  -- Step 1: tr(M Mᵀ) = ∫ x, ‖M x‖₂² dL_law (by isotropy)
  have htr_eq : (M * Mᵀ).trace = ∫ x : Vec d, euclidNormSq (M.mulVec x) ∂L_law := by
    have hcoord : ∀ i : Fin d,
        Integrable (fun x : Vec d => (M.mulVec x i) ^ 2) L_law ∧
        ∫ x : Vec d, (M.mulVec x i) ^ 2 ∂L_law = (M * Mᵀ) i i := by
      intro i
      have hsq : ∀ x : Vec d, (M.mulVec x i) ^ 2 =
          ∑ k : Fin d, ∑ l : Fin d, (M i k * M i l) * (x k * x l) := by
        intro x
        simp only [sq, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      refine ⟨?_, ?_⟩
      · simp_rw [hsq]
        exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          (hL_iso.2.2 k l).1.const_mul _
      · simp_rw [hsq]
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
              (hL_iso.2.2 k l).1.const_mul _]
        simp_rw [integral_finsetSum _ fun l _ => (hL_iso.2.2 _ l).1.const_mul _,
                 integral_const_mul, (hL_iso.2.2 _ _).2]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
    unfold euclidNormSq
    rw [integral_finsetSum _ fun i _ => (hcoord i).1]
    simp_rw [(hcoord _).2, Matrix.trace, Matrix.diag]
  have hint_sq : Integrable (fun x : Vec d => euclidNormSq (M.mulVec x) / α ^ 2) L_law := by
    have h1 : Integrable (fun x : Vec d => euclidNormSq (M.mulVec x)) L_law := by
      unfold euclidNormSq
      refine integrable_finsetSum _ fun i _ => ?_
      have hsq : ∀ x : Vec d, (M.mulVec x i) ^ 2 =
          ∑ k : Fin d, ∑ l : Fin d, (M i k * M i l) * (x k * x l) := by
        intro x
        simp only [sq, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hsq]
      exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        (hL_iso.2.2 k l).1.const_mul _
    exact h1.div_const _
  -- Step 2: Layer-cake identity via Tonelli on L_law × volume|_Ici 0
  have hlayer : (M * Mᵀ).trace / α ^ 2 =
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume).toReal := by
    rw [htr_eq, ← integral_div]
    -- ∫⁻ x, ofReal(‖M x‖²/α²) dL_law = ∫⁻ t in Ici 0, ofReal(2t) * L_law {t α < ‖M x‖}
    have hpt : ∀ x : Vec d, ENNReal.ofReal (euclidNormSq (M.mulVec x) / α ^ 2) =
        ∫⁻ t in Ici (0 : ℝ), (if t * α < euclidNorm (M.mulVec x) then ENNReal.ofReal (2 * t) else 0) ∂volume := by
      intro x
      set r : ℝ := euclidNorm (M.mulVec x) / α
      have hr_nn : 0 ≤ r := div_nonneg (euclidNorm_nonneg _) hα.le
      have hr2 : r ^ 2 = euclidNormSq (M.mulVec x) / α ^ 2 := by
        dsimp only [r]; rw [div_pow, euclidNorm_sq]
      rw [← hr2]
      have hset : ∀ t : ℝ, t * α < euclidNorm (M.mulVec x) ↔ t < r := fun t => (lt_div_iff₀ hα).symm
      simp_rw [hset]
      have hsub : (∫⁻ t in Ici (0 : ℝ), (if t < r then ENNReal.ofReal (2 * t) else 0) ∂volume) =
          ∫⁻ t in Ico (0 : ℝ) r, ENNReal.ofReal (2 * t) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
        congr 1; ext t
        by_cases h0 : 0 ≤ t <;> by_cases hr' : t < r <;> simp [Set.indicator, h0, hr']
      rw [hsub]
      have hint2t : IntegrableOn (fun t : ℝ => 2 * t) (Ico 0 r) volume :=
        (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint2t
        (ae_restrict_of_forall_mem measurableSet_Ico fun t ht => mul_nonneg two_pos.le (mem_Ico.mp ht).1)]
      congr 1
      rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hr_nn]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := r)
        (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t)
        (fun t _ => by simpa using hasDerivAt_pow 2 t)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 r)
      rw [hftc]; ring
    have htonelli : ∫⁻ x : Vec d, ENNReal.ofReal (euclidNormSq (M.mulVec x) / α ^ 2) ∂L_law =
        ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume := by
      simp_rw [hpt]
      have hmeas_norm : Measurable (fun x : Vec d => euclidNorm (M.mulVec x)) :=
        Real.continuous_sqrt.measurable.comp
          ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).comp (measurable_mulVec M))
      have hmeas_pair : Measurable (fun p : Vec d × ℝ =>
          if p.2 * α < euclidNorm (M.mulVec p.1) then ENNReal.ofReal (2 * p.2) else 0) :=
        Measurable.ite (measurableSet_lt (measurable_snd.mul measurable_const) (hmeas_norm.comp measurable_fst))
          (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)) measurable_const
      rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      have hmt : MeasurableSet {x : Vec d | t * α < euclidNorm (M.mulVec x)} :=
        measurableSet_lt measurable_const hmeas_norm
      have heq : (fun x : Vec d => if t * α < euclidNorm (M.mulVec x) then ENNReal.ofReal (2 * t) else 0) =
          Set.indicator {x : Vec d | t * α < euclidNorm (M.mulVec x)} (fun _ => ENNReal.ofReal (2 * t)) := by
        ext x; by_cases hx : t * α < euclidNorm (M.mulVec x) <;> simp [Set.indicator, hx]
      rw [heq, lintegral_indicator hmt, setLIntegral_const]
    rw [← htonelli, ← ofReal_integral_eq_lintegral_ofReal hint_sq
          (ae_of_all _ fun x => div_nonneg (euclidNormSq_nonneg _) (sq_nonneg α)),
        ENNReal.toReal_ofReal (integral_nonneg fun x => div_nonneg (euclidNormSq_nonneg _) (sq_nonneg α))]
  -- Step 3: Split ∫⁻_{Ici 0} = ∫⁻_{Ico 0 1} + ∫⁻_{Ici 1} and bound each piece
  rw [hlayer]
  have hsplit : (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) =
      (∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) +
      (∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) := by
    rw [← lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun t h1 h2 => not_le.mpr (mem_Ico.mp h1).2 (mem_Ici.mp h2))]
    have hun : Ico (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := by
      ext t; simp only [mem_union, mem_Ico, mem_Ici]; constructor
      · rintro (⟨h0, _⟩ | h1); exact h0; linarith
      · intro h0; by_cases h : t < 1; exact Or.inl ⟨h0, h⟩; exact Or.inr (not_lt.mp h)
    rw [hun]
  -- Piece 1: ∫⁻_{Ico 0 1} ≤ ∫⁻_{Ico 0 1} 2t = 1
  have hp1 : (∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) ≤
      ENNReal.ofReal 1 := by
    calc (∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume)
        ≤ ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal (2 * t) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ico fun t _ => ?_
          exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
      _ = ENNReal.ofReal (∫ t in Ico (0 : ℝ) 1, 2 * t) := by
          have hint2t1 : IntegrableOn (fun t : ℝ => 2 * t) (Ico (0 : ℝ) 1) volume :=
            (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint2t1
            (ae_restrict_of_forall_mem measurableSet_Ico fun t ht => mul_nonneg two_pos.le (mem_Ico.mp ht).1)]
      _ = ENNReal.ofReal 1 := by
          congr 1
          rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le zero_le_one]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
            (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t)
            (fun t _ => by simpa using hasDerivAt_pow 2 t)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
          rw [hftc]; norm_num
  -- Piece 2: ∫⁻_{Ici 1} ≤ ofReal(2 * exp(-2β) * (1/β + 1/β²)) via exact antiderivative
  have hp2 : (∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) ≤
      ENNReal.ofReal (2 * Real.exp (-2 * β) * (1 / β + 1 / β ^ 2)) := by
    have hmono : (∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) ≤
        ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (2 * t * Real.exp (-β * (t + 1))) ∂volume := by
      refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
      have ht1 : 1 ≤ t := mem_Ici.mp ht
      conv_rhs => rw [ENNReal.ofReal_mul (show 0 ≤ 2 * t by linarith)]
      have hsub : L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ≤ ENNReal.ofReal (Real.exp (-β * (t + 1))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top L_law _)]
        exact ENNReal.ofReal_le_ofReal (htail t ht1)
      exact mul_le_mul' le_rfl hsub
    -- Antiderivative F(t) = -(2t/β + 2/β²) * exp(-β(t+1)) has F'(t) = 2t * exp(-β(t+1)) and F(t) → 0 as t → ∞
    let F : ℝ → ℝ := fun t => -(2 * t / β + 2 / β ^ 2) * Real.exp (-β * (t + 1))
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (2 * t * Real.exp (-β * (t + 1))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -(2 * s / β + 2 / β ^ 2)) (-2 / β) t := by
        have ha : HasDerivAt (fun s : ℝ => 2 * s / β) (2 / β) t := by
          have heq : (fun s : ℝ => 2 * s / β) = (fun s : ℝ => (2 / β) * s) := by ext s; ring
          rw [heq]; simpa using (hasDerivAt_id t).const_mul (2 / β)
        convert (ha.add_const (2 / β ^ 2)).neg using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-β * (s + 1))) (-β * Real.exp (-β * (t + 1))) t := by
        have hb : HasDerivAt (fun s : ℝ => -β * (s + 1)) (-β) t := by
          simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (-β)
        simpa [mul_comm] using hb.exp
      convert h1.mul h2 using 1
      field_simp [hβ.ne']; ring
    have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
      -- |F(t)| ≤ (2t/β + 2/β²) * exp(-β t) → 0 since (t * exp(-β t)) → 0
      have h1 : Filter.Tendsto (fun t : ℝ => t * Real.exp (-β * t)) Filter.atTop (nhds 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := this.comp (Filter.tendsto_id.const_mul_atTop hβ)
        have hrew : (fun t : ℝ => t * Real.exp (-β * t)) =
            fun t => β⁻¹ * ((β * t) ^ 1 * Real.exp (-(β * t))) := by
          ext t; field_simp [hβ.ne']
        rw [hrew]
        simpa using hcomp.const_mul β⁻¹
      have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-β * t)) Filter.atTop (nhds 0) := by
        have hrew2 : (fun t : ℝ => Real.exp (-β * t)) = (fun t : ℝ => Real.exp (-(β * t))) := by
          ext t; congr 1; ring
        rw [hrew2]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hβ)
      have hrew : F = fun t => (-2 / β * Real.exp (-β)) * (t * Real.exp (-β * t)) +
          (-2 / β ^ 2 * Real.exp (-β)) * Real.exp (-β * t) := by
        ext t; dsimp only [F]
        have hexp : Real.exp (-β * (t + 1)) = Real.exp (-β) * Real.exp (-β * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hrew]
      simpa using (h1.const_mul (-2 / β * Real.exp (-β))).add (h2.const_mul (-2 / β ^ 2 * Real.exp (-β)))
    have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun t _ => hF_deriv t)
      (fun t ht => mul_nonneg (mul_nonneg two_pos.le (lt_trans zero_lt_one (mem_Ioi.mp ht)).le) (Real.exp_pos _).le)
      hF_tendsto
    have hval : ∫ t in Ici (1 : ℝ), 2 * t * Real.exp (-β * (t + 1)) =
        2 * Real.exp (-2 * β) * (1 / β + 1 / β ^ 2) := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hIoi]
      dsimp only [F]; ring_nf
    have hint_tail : IntegrableOn (fun t : ℝ => 2 * t * Real.exp (-β * (t + 1))) (Ici 1) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
        (fun t _ => hF_deriv t) (fun t ht => by have := mem_Ioi.mp ht; positivity) hF_tendsto
    refine hmono.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
          (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by have := mem_Ici.mp ht; positivity),
        hval]
  have htotal : (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (2 * t) * L_law {x : Vec d | t * α < euclidNorm (M.mulVec x)} ∂volume) ≤
      ENNReal.ofReal (1 + 2 * Real.exp (-2 * β) * (1 / β + 1 / β ^ 2)) := by
    rw [hsplit, ENNReal.ofReal_add zero_le_one (by positivity)]
    exact add_le_add hp1 hp2
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Reverse Markov inequality for a `[0, 1]`-valued random variable `P` with `E[P] ≥ 2/3`. -/
lemma reverse_markov_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : Ω → ℝ} (hP_meas : Measurable P) (hP_nn : ∀ ω, 0 ≤ P ω) (hP_le1 : ∀ ω, P ω ≤ 1)
    (hE : (2 / 3 : ℝ) ≤ ∫ ω, P ω ∂μ) {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1) :
    (2 / 3 - θ) / (1 - θ) ≤ μ.real {ω | θ ≤ P ω} := by
  have hP_int : Integrable P μ :=
    Integrable.of_bound hP_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hP_nn ω)]; exact hP_le1 ω)
  set A : Set Ω := {ω | θ ≤ P ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hP_meas
  have hpt : ∀ ω, P ω ≤ θ + (1 - θ) * Set.indicator A (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω]; linarith [hP_le1 ω]
    · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact le_of_not_ge hω
  have hint_rhs : Integrable (fun ω => θ + (1 - θ) * Set.indicator A (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const θ).add (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (1 - θ))
  have hmono := integral_mono hP_int hint_rhs hpt
  rw [integral_add (integrable_const θ) (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (1 - θ)),
      integral_const, integral_const_mul,
      show (fun _ : Ω => (1 : ℝ)) = (1 : Ω → ℝ) from rfl, integral_indicator_one hA_meas] at hmono
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
  rw [div_le_iff₀ (by linarith)]
  have hμA : μ.real A = (μ A).toReal := rfl
  rw [hμA]; linarith

/-- Helper: orthogonal decomposition + Anderson's inequality for arbitrary (possibly singular)
matrix `M : Mat d`: `L_law.real {x | ‖u + M x‖₂ ≤ α} ≤ L_law.real {x | ‖M x‖₂ ≤ α}`. -/
lemma anderson_ball_shift {d : ℕ} {L_law : Measure (Vec d)} [IsProbabilityMeasure L_law]
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (M : Mat d) (u : Vec d) {α : ℝ} (hα : 0 < α) :
    L_law.real {x : Vec d | euclidNorm (u + M.mulVec x) ≤ α} ≤
    L_law.real {x : Vec d | euclidNorm (M.mulVec x) ≤ α} := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : E ≃ₗ[ℝ] Vec d := EuclideanSpace.equiv (Fin d) ℝ
  let f : E →ₗ[ℝ] E := e.symm.toLinearMap ∘ₗ M.toLin' ∘ₗ e.toLinearMap
  let S : Submodule ℝ E := LinearMap.range f
  haveI : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  obtain ⟨u_par, hu_par_mem, u_perp, hu_perp_orth, hu_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) (e.symm u)
  obtain ⟨x0_E, hx0_eq⟩ := hu_par_mem
  let x₀ : Vec d := e x0_E
  have hMx0 : M.mulVec x₀ = e u_par := by
    have := congrArg e hx0_eq
    simpa [f, x₀, Matrix.toLin'_apply'] using this
  have horth : ∀ x : Vec d, dot (e u_perp) (M.mulVec (x + x₀)) = 0 := by
    intro x
    have hmem : e.symm (M.mulVec (x + x₀)) ∈ S :=
      ⟨e.symm (x + x₀), by simp [f, Matrix.toLin'_apply']⟩
    have hinner : @inner ℝ E _ u_perp (e.symm (M.mulVec (x + x₀))) = 0 :=
      (S.mem_orthogonal' u_perp).1 hu_perp_orth _ hmem
    have hdot_eq : dot (e u_perp) (M.mulVec (x + x₀)) =
        @inner ℝ E _ u_perp (e.symm (M.mulVec (x + x₀))) := by
      rw [dot, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot_eq, hinner]
  have hsub : {x : Vec d | euclidNorm (u + M.mulVec x) ≤ α} ⊆
      {x : Vec d | euclidNorm (M.mulVec (x + x₀)) ≤ α} := by
    intro x hx
    simp only [mem_setOf_eq] at hx ⊢
    have hu_decomp : u + M.mulVec x = e u_perp + M.mulVec (x + x₀) := by
      rw [Matrix.mulVec_add, hMx0]
      have : e u_perp + e u_par = u := by
        rw [← map_add, add_comm, ← hu_eq]; simp
      ext i
      have hi := congrFun this i
      simp only [Pi.add_apply] at hi ⊢
      linarith
    have hpyth : euclidNormSq (u + M.mulVec x) =
        euclidNormSq (e u_perp) + euclidNormSq (M.mulVec (x + x₀)) := by
      rw [hu_decomp, ← dot_self, dot_add_left, dot_add_right, dot_add_right,
          dot_self, dot_self, horth x, dot_comm _ (e u_perp), horth x]
      ring
    have hle_sq : euclidNormSq (M.mulVec (x + x₀)) ≤ euclidNormSq (u + M.mulVec x) := by
      rw [hpyth]; linarith [euclidNormSq_nonneg (e u_perp)]
    exact le_trans (Real.sqrt_le_sqrt hle_sq) hx
  set K : Set (Vec d) := {x : Vec d | euclidNorm (M.mulVec x) ≤ α}
  have hmeas_norm : Measurable (fun x : Vec d => euclidNorm (M.mulVec x)) :=
    Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).comp (measurable_mulVec M))
  have hK_meas : MeasurableSet K := measurableSet_le hmeas_norm measurable_const
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    simp only [K, mem_setOf_eq] at hx hy ⊢
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc euclidNorm (a • M.mulVec x + b • M.mulVec y)
        ≤ euclidNorm (a • M.mulVec x) + euclidNorm (b • M.mulVec y) := euclidNorm_add_le _ _
      _ = a * euclidNorm (M.mulVec x) + b * euclidNorm (M.mulVec y) := by
          rw [euclidNorm_smul, euclidNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * α + b * α := by nlinarith
      _ = α := by rw [← add_mul, hab, one_mul]
  have hK_sym : ∀ x ∈ K, -x ∈ K := by
    intro x hx; simp only [K, mem_setOf_eq, Matrix.mulVec_neg, euclidNorm_neg] at hx ⊢; exact hx
  exact (measureReal_mono hsub).trans (anderson_ineq hL_sym hL_lc hK_meas hK_conv hK_sym x₀)

/-- Helper: if `L_law.real {x | ‖u + M x‖₂ ≤ α} > 1/2`, then `‖u‖₂ ≤ α`. -/
lemma center_norm_le_of_prob_gt_half {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} [IsProbabilityMeasure L_law]
    (hL_nd : IsNonDegenerate L_law) (hL_sym : IsSphericallySymmetric L_law)
    (M : Mat d) (u : Vec d) {α : ℝ} (hα : 0 < α)
    (hprob : (1 / 2 : ℝ) < L_law.real {x : Vec d | euclidNorm (u + M.mulVec x) ≤ α}) :
    euclidNorm u ≤ α := by
  by_contra hgt
  push_neg at hgt
  have hu_pos : 0 < euclidNorm u := lt_trans hα hgt
  set v : Vec d := (euclidNorm u)⁻¹ • u
  have hv_norm : euclidNorm v = 1 := by
    dsimp only [v]
    rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hv_dot_u : dot v u = euclidNorm u := by
    dsimp only [v]
    rw [dot_smul_left, dot_self, ← euclidNorm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
  -- If ‖u + M x‖₂ ≤ α < ‖u‖₂, then dot v (M x) < 0
  set w : Vec d := Mᵀ.mulVec v
  have hsub : {x : Vec d | euclidNorm (u + M.mulVec x) ≤ α} ⊆ {x : Vec d | dot w x < 0} := by
    intro x hx
    simp only [mem_setOf_eq] at hx ⊢
    have hcs := cauchy_schwarz_dot v (u + M.mulVec x)
    rw [hv_norm, one_mul] at hcs
    have hle : dot v (u + M.mulVec x) ≤ α := le_trans (le_abs_self _) (le_trans hcs hx)
    rw [dot_add_right, hv_dot_u, dot_comm v (M.mulVec x), dot_mulVec_transpose, dot_comm] at hle
    dsimp only [w]; linarith
  -- By spherical symmetry, L_law.real {x | dot w x < 0} ≤ 1/2
  have hhalf : L_law.real {x : Vec d | dot w x < 0} ≤ 1 / 2 := by
    by_cases hw : w = 0
    · rw [hw]; simp [dot]
    · have hmeas_dotw : Measurable (fun x : Vec d => dot w x) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      have hsym := map_dot_eq_mul_coord0 hL_sym w
      have hw_pos : 0 < euclidNorm w := lt_of_le_of_ne (euclidNorm_nonneg w)
        (Ne.symm (mt (euclidNorm_eq_zero_iff w).mp hw))
      have h1 : L_law {x : Vec d | dot w x < 0} =
          (Measure.map (fun x : Vec d => dot w x) L_law) (Iio 0) := by
        rw [Measure.map_apply hmeas_dotw measurableSet_Iio]; rfl
      have hmeas_sc : Measurable (fun x : Vec d => euclidNorm w * coord0 x) :=
        measurable_const.mul (measurable_pi_apply _)
      rw [Measure.real_def, h1, hsym, Measure.map_apply hmeas_sc measurableSet_Iio]
      have hpre : (fun x : Vec d => euclidNorm w * coord0 x) ⁻¹' Iio 0 = {x : Vec d | coord0 x < 0} := by
        ext x; simp only [mem_preimage, mem_Iio, mem_setOf_eq]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      rw [hpre]
      have hneg_orth : IsOrthogonal (-1 : Mat d) := by unfold IsOrthogonal; simp
      have hpos_eq : L_law {x : Vec d | coord0 x < 0} = L_law {x : Vec d | 0 < coord0 x} := by
        have hmeas_lt : MeasurableSet {x : Vec d | coord0 x < 0} :=
          measurableSet_lt (measurable_pi_apply _) measurable_const
        conv_lhs => rw [← hL_sym (-1) hneg_orth]
        rw [Measure.map_apply (measurable_mulVec (-1)) hmeas_lt]
        congr 1; ext x; simp [coord0, Matrix.neg_mulVec, Matrix.one_mulVec]
      rw [hpos_eq]
      have hq0 := tailQ_zero inferInstance hL_nd hL_sym
      simpa [tailQ, Measure.real_def] using hq0.le
  have hle := measureReal_mono hsub (measure_ne_top L_law _)
  linarith

/-- Numerical bound: `exp(x) ≤ 1 + x + x²/2 + x³/6 + x⁴/24 + x⁵/60` for `x ∈ [0, 1]`. -/
lemma exp_le_poly5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 5) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h1 := (abs_le.mp h).2
  have h2 : |x| ^ 5 * (6 / (120 * 5)) = x ^ 5 / 100 := by
    rw [abs_of_nonneg hx0]; ring
  linarith [show x ^ 5 / 100 ≤ x ^ 5 / 60 by nlinarith [pow_nonneg hx0 5]]

/-- **Lemma 4, Part 1 (`lem:trace-control`(1), Unmixed `S ≡ 1`)**:
If `P = p * L_law.real {x | ‖u + C^{1/2} x‖₂ ≤ α} ≥ 7/12` with `p ∈ [0, 1]` and `C` PSD,
then `p ≥ 7/12`, `‖u‖₂ ≤ α`, and `tr C ≤ 60 * α²`. Together with `reverse_markov_prob`
at `θ = 7/12` (giving probability `≥ 1/5`), this establishes Lemma 4(1). -/
theorem trace_control_unmixed {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)}
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    {p α : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hα : 0 < α)
    (u : Vec d) {C : Mat d} (hC : C.PosSemidef)
    (hP : (7 / 12 : ℝ) ≤ p * L_law.real {x : Vec d | euclidNorm (u + (CFC.sqrt C).mulVec x) ≤ α}) :
    (7 / 12 : ℝ) ≤ p ∧ euclidNorm u ≤ α ∧ C.trace ≤ 60 * α ^ 2 := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hprob_le1 : L_law.real {x : Vec d | euclidNorm (u + (CFC.sqrt C).mulVec x) ≤ α} ≤ 1 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
  have hprob_nn : 0 ≤ L_law.real {x : Vec d | euclidNorm (u + (CFC.sqrt C).mulVec x) ≤ α} := measureReal_nonneg
  have hp_ge : (7 / 12 : ℝ) ≤ p := by nlinarith [hp.1, hprob_nn]
  have hprob_ge : (7 / 12 : ℝ) ≤ L_law.real {x : Vec d | euclidNorm (u + (CFC.sqrt C).mulVec x) ≤ α} := by
    nlinarith [hp.2, hprob_nn]
  have hu_le : euclidNorm u ≤ α :=
    center_norm_le_of_prob_gt_half hL_nd hL_sym (CFC.sqrt C) u hα (by linarith)
  have hK_ge : (7 / 12 : ℝ) ≤ L_law.real {x : Vec d | euclidNorm ((CFC.sqrt C).mulVec x) ≤ α} :=
    le_trans hprob_ge (anderson_ball_shift hL_sym hL_lc (CFC.sqrt C) u hα)
  -- Apply Borell with β₁ = (1/2) * log(7/5)
  set β₁ : ℝ := (1 / 2) * Real.log (7 / 5)
  have hβ1_pos : 0 < β₁ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have htail : ∀ t : ℝ, 1 ≤ t →
      L_law.real {x : Vec d | t * α < euclidNorm ((CFC.sqrt C).mulVec x)} ≤ Real.exp (-β₁ * (t + 1)) := by
    intro t ht
    have hb := borell_lemma hL_lc (CFC.sqrt C) hα (by linarith) t ht
    have hratio : (1 - L_law.real {x : Vec d | euclidNorm ((CFC.sqrt C).mulVec x) ≤ α}) /
        L_law.real {x : Vec d | euclidNorm ((CFC.sqrt C).mulVec x) ≤ α} ≤ 5 / 7 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hexp_eq : Real.exp (-β₁ * (t + 1)) = (5 / 7 : ℝ) ^ ((t + 1) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      dsimp only [β₁]
      have hlog : Real.log (5 / 7 : ℝ) = -Real.log (7 / 5 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [hlog]; ring
    rw [hexp_eq]
    exact le_trans hb (Real.rpow_le_rpow (by
      have hpK_le1 : L_law.real {x : Vec d | euclidNorm ((CFC.sqrt C).mulVec x) ≤ α} ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
      exact div_nonneg (by linarith) (by linarith)) hratio (by linarith))
  have htr_div := trace_le_of_borell_tail hL_iso (CFC.sqrt C) hα hβ1_pos htail
  have hsqrtC_sq : CFC.sqrt C * (CFC.sqrt C)ᵀ = C := by
    have hnn := Matrix.nonneg_iff_posSemidef.mpr hC
    have hherm : (CFC.sqrt C)ᵀ = CFC.sqrt C :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
    rw [hherm, CFC.sqrt_mul_sqrt_self C hnn]
  rw [hsqrtC_sq] at htr_div
  -- Numerical bound: β₁ ≥ 0.1682 (from exp(0.3364) < 7/5) and exp(-2 β₁) = 5/7
  have hexp2 : Real.exp (-2 * β₁) = 5 / 7 := by
    dsimp only [β₁]
    rw [show -2 * ((1 / 2) * Real.log (7 / 5)) = Real.log (5 / 7) by
          have : Real.log (5 / 7 : ℝ) = -Real.log (7 / 5 : ℝ) := by rw [← Real.log_inv]; norm_num
          linarith,
        Real.exp_log (by norm_num)]
  have hβ1_lo : (0.1682 : ℝ) ≤ β₁ := by
    dsimp only [β₁]
    have hlog_ge : (0.3364 : ℝ) ≤ Real.log (7 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h5 := exp_le_poly5 (show (0 : ℝ) ≤ 0.3364 by norm_num) (show (0.3364 : ℝ) ≤ 1 by norm_num)
      linarith [show (1 : ℝ) + 0.3364 + 0.3364 ^ 2 / 2 + 0.3364 ^ 3 / 6 + 0.3364 ^ 4 / 24 + 0.3364 ^ 5 / 60 ≤ 7 / 5 by norm_num]
    linarith
  have hnum : 1 + 2 * Real.exp (-2 * β₁) * (1 / β₁ + 1 / β₁ ^ 2) ≤ 60 := by
    rw [hexp2]
    have h1 : 1 / β₁ ≤ 1 / (0.1682 : ℝ) := one_div_le_one_div_of_le (by norm_num) hβ1_lo
    have h2 : 1 / β₁ ^ 2 ≤ 1 / (0.1682 : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hβ1_lo 2)
    linarith [show (1 : ℝ) + 2 * (5 / 7) * (1 / 0.1682 + 1 / 0.1682 ^ 2) ≤ 60 by norm_num]
  have htr_le : C.trace ≤ 60 * α ^ 2 := by
    have := le_trans htr_div hnum
    exact (div_le_iff₀ (sq_pos_of_pos hα)).mp this
  exact ⟨hp_ge, hu_le, htr_le⟩

/-- **Lemma 4, Part 2 (`lem:trace-control`(2), Random Scale `S ∈ [0, 1]`)**:
If `S_law` is supported on `[0, 1]` with `S_law.real [1/2, 1] ≥ 3/4`, and
`P = p * (S_law.prod L_law).real {sx | ‖u + sx.1 • (C^{1/2} sx.2)‖₂ ≤ α} ≥ 23/36`,
then `p ≥ 23/36`, `‖u‖₂ ≤ α`, and `tr C ≤ 5616 * α²`. Together with `reverse_markov_prob`
at `θ = 23/36` (giving probability `≥ 1/13`), this establishes Lemma 4(2). -/
theorem trace_control_mixed {d : ℕ} [NeZero d]
    {S_law : Measure ℝ} [IsProbabilityMeasure S_law]
    (hS_supp : S_law (Icc (0 : ℝ) 1)ᶜ = 0)
    (hS_half : (3 / 4 : ℝ) ≤ S_law.real (Icc (1 / 2 : ℝ) 1))
    {L_law : Measure (Vec d)}
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    {p α : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hα : 0 < α)
    (u : Vec d) {C : Mat d} (hC : C.PosSemidef)
    (hP : (23 / 36 : ℝ) ≤ p * (S_law.prod L_law).real
      {sx : ℝ × Vec d | euclidNorm (u + sx.1 • ((CFC.sqrt C).mulVec sx.2)) ≤ α}) :
    (23 / 36 : ℝ) ≤ p ∧ euclidNorm u ≤ α ∧ C.trace ≤ 5616 * α ^ 2 := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hprob_le1 : (S_law.prod L_law).real
      {sx : ℝ × Vec d | euclidNorm (u + sx.1 • ((CFC.sqrt C).mulVec sx.2)) ≤ α} ≤ 1 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
  have hp_ge : (23 / 36 : ℝ) ≤ p := by
    nlinarith [hp.1, measureReal_nonneg (μ := S_law.prod L_law)
      (s := {sx : ℝ × Vec d | euclidNorm (u + sx.1 • ((CFC.sqrt C).mulVec sx.2)) ≤ α})]
  have hprob_ge : (23 / 36 : ℝ) ≤ (S_law.prod L_law).real
      {sx : ℝ × Vec d | euclidNorm (u + sx.1 • ((CFC.sqrt C).mulVec sx.2)) ≤ α} := by
    nlinarith [hp.2, measureReal_nonneg (μ := S_law.prod L_law)
      (s := {sx : ℝ × Vec d | euclidNorm (u + sx.1 • ((CFC.sqrt C).mulVec sx.2)) ≤ α})]
  -- Express (S_law.prod L_law).real E as ∫ s, L_law.real {x | ‖u + s C^{1/2} x‖₂ ≤ α} dS_law
  set E : Set (ℝ × Vec d) := {sx : ℝ × Vec d | euclidNorm (u + sx.1 • ((CFC.sqrt C).mulVec sx.2)) ≤ α}
  have hmeas_E : MeasurableSet E := by
    refine measurableSet_le ?_ measurable_const
    refine Real.continuous_sqrt.measurable.comp ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine ((measurable_pi_apply i).comp ?_).pow_const 2
    exact measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
  have hprod_eq : (S_law.prod L_law).real E =
      (∫⁻ s : ℝ, L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ∂S_law).toReal := by
    rw [Measure.real_def, Measure.prod_apply hmeas_E]; rfl
  -- Step 1: ‖u‖₂ ≤ α (otherwise for every s, section measure ≤ 1/2, contradicting hprob_ge ≥ 23/36)
  have hu_le : euclidNorm u ≤ α := by
    by_contra hgt; push_neg at hgt
    have hsec_le : ∀ s : ℝ, L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ≤
        ENNReal.ofReal (1 / 2) := by
      intro s
      have hreal : L_law.real {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ≤ 1 / 2 := by
        by_contra hgt'
        push_neg at hgt'
        have heq : {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} =
            {x : Vec d | euclidNorm (u + (s • CFC.sqrt C).mulVec x) ≤ α} := by
          ext x; simp [Matrix.smul_mulVec]
        rw [heq] at hgt'
        have := center_norm_le_of_prob_gt_half hL_nd hL_sym (s • CFC.sqrt C) u hα hgt'
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top L_law _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hlint : (∫⁻ s : ℝ, L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ∂S_law) ≤
        ENNReal.ofReal (1 / 2) := by
      calc (∫⁻ s : ℝ, L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ∂S_law)
          ≤ ∫⁻ _s : ℝ, ENNReal.ofReal (1 / 2) ∂S_law := lintegral_mono hsec_le
        _ = ENNReal.ofReal (1 / 2) := by rw [lintegral_const, measure_univ, mul_one]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rw [ENNReal.toReal_ofReal (by norm_num)] at hto
    rw [hprod_eq] at hprob_ge
    linarith
  -- Step 2: Conditional Anderson + monotonicity in s ≥ 1/2 gives μ_Ξ(K_{1/2}) ≥ 14/27
  set K_half : Set (Vec d) := {x : Vec d | euclidNorm (((1 / 2 : ℝ) • CFC.sqrt C).mulVec x) ≤ α}
  have hsec_bound : ∀ s : ℝ,
      L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ≤
      if s ∈ Icc (1 / 2 : ℝ) 1 then L_law K_half else 1 := by
    intro s
    split_ifs with hs
    · have hand : L_law.real {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ≤
          L_law.real {x : Vec d | euclidNorm ((s • CFC.sqrt C).mulVec x) ≤ α} := by
        have heq : {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} =
            {x : Vec d | euclidNorm (u + (s • CFC.sqrt C).mulVec x) ≤ α} := by
          ext x; simp [Matrix.smul_mulVec]
        rw [heq]; exact anderson_ball_shift hL_sym hL_lc (s • CFC.sqrt C) u hα
      have hsub : {x : Vec d | euclidNorm ((s • CFC.sqrt C).mulVec x) ≤ α} ⊆ K_half := by
        intro x hx
        simp only [K_half, mem_setOf_eq, Matrix.smul_mulVec, euclidNorm_smul,
                   abs_of_pos (by linarith [hs.1] : 0 < s), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hx ⊢
        nlinarith [euclidNorm_nonneg ((CFC.sqrt C).mulVec x), hs.1]
      have hreal := le_trans hand (measureReal_mono hsub)
      calc L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α}
          = ENNReal.ofReal (L_law.real {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α}) :=
            (ENNReal.ofReal_toReal (measure_ne_top L_law _)).symm
        _ ≤ ENNReal.ofReal (L_law.real K_half) := ENNReal.ofReal_le_ofReal hreal
        _ = L_law K_half := ENNReal.ofReal_toReal (measure_ne_top L_law _)
    · exact prob_le_one
  have hlint_le : (∫⁻ s : ℝ, L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ∂S_law) ≤
      S_law (Icc (1 / 2 : ℝ) 1)ᶜ + S_law (Icc (1 / 2 : ℝ) 1) * L_law K_half := by
    calc (∫⁻ s : ℝ, L_law {x : Vec d | euclidNorm (u + s • ((CFC.sqrt C).mulVec x)) ≤ α} ∂S_law)
        ≤ ∫⁻ s : ℝ, (if s ∈ Icc (1 / 2 : ℝ) 1 then L_law K_half else 1) ∂S_law :=
          lintegral_mono hsec_bound
      _ = (∫⁻ s : ℝ, Set.indicator (Icc (1 / 2 : ℝ) 1)ᶜ (fun _ => (1 : ENNReal)) s ∂S_law) +
          (∫⁻ s : ℝ, Set.indicator (Icc (1 / 2 : ℝ) 1) (fun _ => L_law K_half) s ∂S_law) := by
          rw [← lintegral_add_left (measurable_const.indicator measurableSet_Icc.compl)]
          refine lintegral_congr fun s => ?_
          by_cases hs : s ∈ Icc (1 / 2 : ℝ) 1
          · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs), zero_add]
          · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (Set.mem_compl hs), add_zero]
      _ = S_law (Icc (1 / 2 : ℝ) 1)ᶜ + S_law (Icc (1 / 2 : ℝ) 1) * L_law K_half := by
          rw [lintegral_indicator measurableSet_Icc.compl, setLIntegral_const, one_mul,
              lintegral_indicator measurableSet_Icc, setLIntegral_const, mul_comm]
  have hreal_bound : (23 / 36 : ℝ) ≤ (1 - S_law.real (Icc (1 / 2 : ℝ) 1)) +
      S_law.real (Icc (1 / 2 : ℝ) 1) * L_law.real K_half := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩) hlint_le
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_mul, prob_compl_eq_one_sub measurableSet_Icc,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hto
    rw [hprod_eq] at hprob_ge
    exact le_trans hprob_ge hto
  have hKhalf_ge : (14 / 27 : ℝ) ≤ L_law.real K_half := by
    have hK_le1 : L_law.real K_half ≤ 1 := by
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
    have hρ_pos : 0 < S_law.real (Icc (1 / 2 : ℝ) 1) := by linarith
    -- 23/36 ≤ 1 - ρ + ρ * pK → ρ * (1 - pK) ≤ 13/36 → (3/4)*(1 - pK) ≤ 13/36 → 1 - pK ≤ 13/27 → pK ≥ 14/27
    nlinarith
  -- Step 3: Apply Borell with M = (1/2) • CFC.sqrt C and β₂ = (1/2) * log(14/13)
  set β₂ : ℝ := (1 / 2) * Real.log (14 / 13)
  have hβ2_pos : 0 < β₂ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have htail : ∀ t : ℝ, 1 ≤ t →
      L_law.real {x : Vec d | t * α < euclidNorm (((1 / 2 : ℝ) • CFC.sqrt C).mulVec x)} ≤
      Real.exp (-β₂ * (t + 1)) := by
    intro t ht
    have hb := borell_lemma hL_lc ((1 / 2 : ℝ) • CFC.sqrt C) hα (by linarith) t ht
    have hratio : (1 - L_law.real K_half) / L_law.real K_half ≤ 13 / 14 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hexp_eq : Real.exp (-β₂ * (t + 1)) = (13 / 14 : ℝ) ^ ((t + 1) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1; dsimp only [β₂]
      have hlog : Real.log (13 / 14 : ℝ) = -Real.log (14 / 13 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [hlog]; ring
    rw [hexp_eq]
    exact le_trans hb (Real.rpow_le_rpow (by
      have hK_le1 : L_law.real K_half ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
      exact div_nonneg (by linarith) (by linarith)) hratio (by linarith))
  have htr_div := trace_le_of_borell_tail hL_iso ((1 / 2 : ℝ) • CFC.sqrt C) hα hβ2_pos htail
  have htr_quarter : (((1 / 2 : ℝ) • CFC.sqrt C) * ((1 / 2 : ℝ) • CFC.sqrt C)ᵀ).trace = (1 / 4 : ℝ) * C.trace := by
    have hnn := Matrix.nonneg_iff_posSemidef.mpr hC
    have hherm : (CFC.sqrt C)ᵀ = CFC.sqrt C :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
    rw [Matrix.transpose_smul, hherm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        CFC.sqrt_mul_sqrt_self C hnn, Matrix.trace_smul, smul_eq_mul]
    norm_num
  rw [htr_quarter] at htr_div
  -- Numerical bound: β₂ ≥ 0.03705 (from exp(0.0741) < 14/13) and exp(-2 β₂) = 13/14
  have hexp2 : Real.exp (-2 * β₂) = 13 / 14 := by
    dsimp only [β₂]
    rw [show -2 * ((1 / 2) * Real.log (14 / 13)) = Real.log (13 / 14) by
          have : Real.log (13 / 14 : ℝ) = -Real.log (14 / 13 : ℝ) := by rw [← Real.log_inv]; norm_num
          linarith,
        Real.exp_log (by norm_num)]
  have hβ2_lo : (0.037053 : ℝ) ≤ β₂ := by
    dsimp only [β₂]
    have hlog_ge : (0.074106 : ℝ) ≤ Real.log (14 / 13) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h5 := exp_le_poly5 (show (0 : ℝ) ≤ 0.074106 by norm_num) (show (0.074106 : ℝ) ≤ 1 by norm_num)
      linarith [show (1 : ℝ) + 0.074106 + 0.074106 ^ 2 / 2 + 0.074106 ^ 3 / 6 + 0.074106 ^ 4 / 24 + 0.074106 ^ 5 / 60 ≤ 14 / 13 by norm_num]
    linarith
  have hnum : 4 * (1 + 2 * Real.exp (-2 * β₂) * (1 / β₂ + 1 / β₂ ^ 2)) ≤ 5616 := by
    rw [hexp2]
    have h1 : 1 / β₂ ≤ 1 / (0.037053 : ℝ) := one_div_le_one_div_of_le (by norm_num) hβ2_lo
    have h2 : 1 / β₂ ^ 2 ≤ 1 / (0.037053 : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hβ2_lo 2)
    linarith [show (4 : ℝ) * (1 + 2 * (13 / 14) * (1 / 0.037053 + 1 / 0.037053 ^ 2)) ≤ 5616 by norm_num]
  have htr_le : C.trace ≤ 5616 * α ^ 2 := by
    have hrew : 1 / 4 * C.trace / α ^ 2 = (1 / 4 : ℝ) * (C.trace / α ^ 2) := by ring
    rw [hrew] at htr_div
    have h1 : C.trace / α ^ 2 ≤ 5616 := by linarith
    exact (div_le_iff₀ (sq_pos_of_pos hα)).mp h1
  exact ⟨hp_ge, hu_le, htr_le⟩

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
