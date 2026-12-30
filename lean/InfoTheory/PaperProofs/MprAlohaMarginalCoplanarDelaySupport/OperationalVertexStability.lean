import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalVertexDrift
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalVertexReachability
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalChainCriteria
import Lean.Util.CollectAxioms

/-! Stability of every strictly scaled scheduler vertex, including zero-rate coordinates. -/

noncomputable section

open MeasureTheory Set Finset Filter
open scoped BigOperators Topology MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem mpr_vertex_iterate_clean_eq {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (U : Finset (Fin N))
    (hAz : ∀ a ∈ A.support, mprVertexLive C U a) (n : ℕ) :
    mprKernelIterate (mprVertexCleanKernel C A U) 0 n =
      mprQueueIterate C A (mprVertexAccess U) (mprVertexAccess_valid U) n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mprKernelIterate, mprQueueIterate, ih]
    apply PMF.ext
    intro Q'
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro Q
    by_cases hQ : Q ∈ (mprQueueIterate C A (mprVertexAccess U) (mprVertexAccess_valid U) n).support
    · rw [mprVertexCleanKernel, mprVertexClean_eq C U Q (mpr_vertex_iterate_live C A U hAz n Q hQ)]
    · have hz : mprQueueIterate C A (mprVertexAccess U) (mprVertexAccess_valid U) n Q = 0 := by
        by_contra hn
        exact hQ ((PMF.mem_support_iff _ _).2 hn)
      rw [hz, zero_mul, zero_mul]

private theorem mpr_vertex_local_drift {N : ℕ} [NeZero N] (C : MprChannel N)
    (hmono : C.InterferenceMonotone) (A : PMF (Fin N → ℕ)) (U : Finset (Fin N)) (η : ℝ)
    (hη : 0 < η) (hη' : η < 1)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 A.toMeasure)
    (hMean : ∀ i, (∫ a, (a i : ℝ) ∂A.toMeasure) = (1 - η) * C.vertex U i)
    (hAz : ∀ a ∈ A.support, mprVertexLive C U a) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ Q : Fin N → ℕ,
      let μ := (mprVertexCleanKernel C A U Q).toMeasure
      let V := fun Q' : Fin N → ℕ => ∑ i, (Q' i : ℝ) ^ 2
      Integrable V μ ∧
        (∫ Q', V Q' ∂μ) - V Q ≤ B - δ * ∑ i, (Q i : ℝ) := by
  let e (i : Fin N) := if C.vertex U i = 0 then (1 : ℝ) else min 1 (η * C.vertex U i)
  let δ := univ.inf' univ_nonempty e
  let B := ∑ i : Fin N, ((∫ a, (a i : ℝ) ^ 2 ∂A.toMeasure) + 1)
  have hB : 0 ≤ B := sum_nonneg fun i _ =>
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hpos (i : Fin N) : 0 < e i := by
    unfold e
    split_ifs with hi
    · exact one_pos
    · exact lt_min one_pos (mul_pos hη (lt_of_le_of_ne (C.vertex_nonneg U i) (fun he => hi he.symm)))
  have hδ : 0 < δ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty e
    change 0 < univ.inf' univ_nonempty e
    rw [hi]
    exact hpos i
  have hδe (i : Fin N) : δ ≤ e i := inf'_le _ (mem_univ i)
  refine ⟨δ, B, hδ, hB, fun Q => ?_⟩
  let X := mprVertexClean C U Q
  let μ := (mprVertexCleanKernel C A U Q).toMeasure
  let f (i : Fin N) (q : Fin N → ℕ) := (q i : ℝ) ^ 2
  have hbound (i : Fin N) :
      Integrable (f i) μ ∧ (∫ q, f i q ∂μ) - f i Q ≤
        ((∫ a, (a i : ℝ) ^ 2 ∂A.toMeasure) + 1) - δ * (Q i : ℝ) := by
    by_cases hi : C.vertex U i = 0
    · have hz : ∀ᵐ q ∂μ, f i q = 0 := by
        filter_upwards [mpr_history_ae_support (mprVertexCleanKernel C A U Q)] with q hq
        simp only [f]
        rw [mpr_vertex_step_live C A U hAz X (mprVertexClean_live C U Q) q hq i hi]
        norm_num
      have hzero : Integrable (fun _ : Fin N → ℕ => (0 : ℝ)) μ := integrable_const 0
      refine ⟨hzero.congr (Filter.EventuallyEq.symm hz), ?_⟩
      rw [integral_congr_ae hz, integral_zero, zero_sub]
      have hd : δ ≤ 1 := by simpa [e, hi] using hδe i
      have hs : δ * (Q i : ℝ) ≤ f i Q := by
        by_cases hQ : Q i = 0
        · simp [hQ, f]
        · have hOne : (1 : ℝ) ≤ (Q i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ
          have hQ₀ : 0 ≤ (Q i : ℝ) := Nat.cast_nonneg _
          exact (mul_le_mul_of_nonneg_right (hd.trans hOne) hQ₀).trans_eq (by simp [f, pow_two])
      have hM : 0 ≤ ∫ a, (a i : ℝ) ^ 2 ∂A.toMeasure := integral_nonneg fun _ => sq_nonneg _
      linarith only [hs, hM]
    · have hiU : i ∈ U := by
        by_contra hn
        exact hi ((C.vertex_eq_marginal U i).trans (C.marginal_eq_zero_of_not_mem hn))
      have hx : X i = Q i := by dsimp [X, mprVertexClean]; rw [if_neg hi]
      have hd : δ ≤ η * C.vertex U i := (hδe i).trans (by simp only [e, if_neg hi, min_le_right])
      obtain ⟨hI, hD⟩ := mpr_vertex_coordinate_drift C hmono A U X i hiU (hArr i)
      change Integrable (f i) μ at hI
      refine ⟨hI, ?_⟩
      rw [hMean i, hx] at hD
      change (∫ q, f i q ∂μ) - f i Q ≤ _ at hD
      have hnonneg := mul_nonneg (Nat.cast_nonneg (Q i)) (C.vertex_nonneg U i)
      have hm : δ * (Q i : ℝ) ≤ (η * C.vertex U i) * (Q i : ℝ) :=
        mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
      nlinarith only [hD, hm, mul_nonneg hη.le hnonneg]
  have hI : Integrable (fun q => ∑ i, f i q) μ :=
    integrable_finsetSum _ fun i _ => (hbound i).1
  refine ⟨hI, ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hbound i).1), ← Finset.sum_sub_distrib]
  simpa only [B, Finset.sum_sub_distrib, Finset.mul_sum] using
    Finset.sum_le_sum fun i _ => (hbound i).2

/-- Every strict scaling of a scheduler vertex is stable in the actual
deterministic-access queue, with only marginal interference monotonicity. -/
theorem mpr_scaled_vertex_stable {N : ℕ} [NeZero N] (C : MprChannel N)
    (hmono : C.InterferenceMonotone) (A : PMF (Fin N → ℕ))
    (hzero : 0 ∈ A.support) (U : Finset (Fin N)) (η : ℝ) (hη : 0 < η) (hη' : η < 1)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 A.toMeasure)
    (hMean : ∀ i, (∫ a, (a i : ℝ) ∂A.toMeasure) = (1 - η) * C.vertex U i)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence) :
    mprStableAt C A (mprVertexAccess U) (mprVertexAccess_valid U) := by
  have hAz (a : Fin N → ℕ) (ha : a ∈ A.support) : mprVertexLive C U a := by
    intro i hi
    exact mpr_arrival_support_zero_of_mean_zero A i ((hArr i).integrable (by norm_num))
      (by rw [hMean i, hi, mul_zero]) a ha
  obtain ⟨δ, B, hδ, hB, hlocal⟩ := mpr_vertex_local_drift C hmono A U η hη hη' hArr hMean hAz
  let K := mprVertexCleanKernel C A U
  let V (Q : Fin N → ℕ) := ∑ i, (Q i : ℝ) ^ 2
  let W (Q : Fin N → ℕ) := ∑ i, (Q i : ℝ)
  let H (Q : Fin N → ℕ) := δ * W Q - B
  have hW Q : 0 ≤ W Q := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hV Q : 0 ≤ V Q := sum_nonneg fun _ _ => sq_nonneg _
  have hcoord (Q : Fin N → ℕ) (i : Fin N) : (Q i : ℝ) ≤ V Q := by
    have hsq : (Q i : ℝ) ≤ (Q i : ℝ) ^ 2 := by
      by_cases hz : Q i = 0
      · simp [hz]
      · have h1 : (1 : ℝ) ≤ (Q i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        simpa only [one_mul, pow_two] using
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Q i))
    exact hsq.trans (Finset.single_le_sum (fun j _ => sq_nonneg (Q j : ℝ)) (mem_univ i))
  have hVUnbounded b : ∃ q, b < V q := by
    obtain ⟨n, hn⟩ := exists_nat_gt b
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin N))
    exact ⟨fun _ => n, hn.trans_le (hcoord _ i)⟩
  have hVW (Q : Fin N → ℕ) : V Q ≤ (W Q) ^ 2 := by
    simp only [W]
    rw [pow_two, Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (Q j)) (mem_univ i)) (Nat.cast_nonneg _)
  let R := ((B+1)/δ) ^ 2
  have hH Q (hq : R < V Q) : 1 ≤ H Q := by
    have hsmall : (B+1)/δ ≤ W Q := by
      by_contra! hn
      have hsq := (sq_lt_sq₀ (hW Q) (div_nonneg (by positivity) hδ.le)).2 hn
      exact (not_lt_of_ge ((hVW Q).trans hsq.le)) hq
    have hmul := (div_le_iff₀ hδ).1 hsmall
    dsimp [H]
    linarith only [hmul, mul_comm δ (W Q)]
  have hI Q : Integrable V (mprKernelIterate K Q 1).toMeasure := by
    simpa only [mprKernelIterate, PMF.pure_bind, K, V] using (hlocal Q).1
  have hd Q : (∫ q, V q ∂(mprKernelIterate K Q 1).toMeasure) - V Q ≤ -H Q := by
    simpa only [mprKernelIterate, PMF.pure_bind, K, V, H, W, neg_sub] using (hlocal Q).2
  obtain ⟨R₀, hR₀, hreturn⟩ := hFoster K V H (fun _ => 1) hV hVUnbounded (fun _ => Nat.one_pos)
    ⟨-B, fun Q => by dsimp [H]; linarith only [mul_nonneg hδ.le (hW Q)]⟩
    ⟨R, 1, one_pos, hH⟩ (fun _ => ⟨1, fun _ _ => le_rfl⟩)
    ⟨R, 1, one_pos, fun Q hQ => by simpa only [Nat.cast_one, one_mul] using hH Q hQ⟩ hI hd
  have hfinite : {q | V q ≤ R₀ + 1}.Finite := by
    let e (q : Fin N → Fin (⌈R₀+1⌉₊+1)) : Fin N → ℕ := fun i => q i
    refine (Set.finite_range e).subset fun q hq => ?_
    have hi (i : Fin N) : q i ≤ ⌈R₀+1⌉₊ := by
      exact_mod_cast ((hcoord q i).trans hq).trans (Nat.le_ceil (R₀+1))
    exact ⟨fun i => ⟨q i, Nat.lt_succ_of_le (hi i)⟩, rfl⟩
  obtain ⟨π, hπ⟩ := hConverge K 0 _ hfinite (hreturn _ (by linarith))
    (mpr_vertex_clean_empty_accessible C hmono A hzero U)
    (mpr_vertex_clean_empty_holding C A hzero U)
  refine ⟨π, fun q => ?_⟩
  simpa only [K, mpr_vertex_iterate_clean_eq C A U hAz] using hπ q

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``mpr_scaled_vertex_stable).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "mpr_scaled_vertex_stable depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
