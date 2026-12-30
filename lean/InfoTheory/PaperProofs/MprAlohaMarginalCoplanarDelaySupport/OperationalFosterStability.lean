import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFluidMean
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalEmptyAccessibility
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalChainCriteria
import Lean.Util.CollectAxioms

/-! Applying the state-dependent Foster principle and countable-chain
convergence to the actual persistent MPR queue kernel. -/

noncomputable section

open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem mprQueueLawFrom_eq_kernel {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (q : Fin N → ℕ) (n : ℕ) :
    mprQueueLawFrom C arrivals p hp q n =
      mprKernelIterate (mprQueueKernel C arrivals p hp) q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mprQueueLawFrom, mprKernelIterate, ih]

private theorem mpr_finite_sublevel {N : ℕ} [NeZero N] (P : MarginalProfile N) (R : ℝ) :
    {q : Fin N → ℕ | P.lyapV (fun i => (q i : ℝ)) ≤ R}.Finite := by
  let embed (q : Fin N → Fin (⌈R⌉₊+1)) : Fin N → ℕ := fun i => q i
  refine (Set.finite_range embed).subset fun q hq => ?_
  have hi (i : Fin N) : q i ≤ ⌈R⌉₊ := by
    have h : (q i : ℝ) ≤ R :=
      (mpr_lyapV_ge_coordinate P _ (fun _ => Nat.cast_nonneg _) i).trans hq
    exact_mod_cast h.trans (Nat.le_ceil R)
  exact ⟨fun i => ⟨q i, Nat.lt_succ_of_le (hi i)⟩, rfl⟩

private theorem mpr_potential_iterate_integrable {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (C : MprChannel N) (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (q : Fin N → ℕ) (L : ℕ) :
    Integrable (fun Q : Fin N → ℕ => P.lyapV (fun i => (Q i : ℝ)))
      (mprKernelIterate (mprQueueKernel C arrivals p hp) q L).toMeasure := by
  let V (Q : Fin N → ℕ) := P.lyapV (fun i => (Q i : ℝ))
  let r := 1 + V q
  have hr : 0 < r := by
    dsimp [r]
    have h := mpr_potential_nonneg P (fun i => (q i : ℝ)) (fun _ => Nat.cast_nonneg _)
    positivity
  have hVle : V q ≤ r := by dsimp [r]; linarith
  obtain ⟨_, _, hsq⟩ := mpr_persistent_scaled_second_moment P C arrivals p hp hArr
    (L / r) (div_nonneg (Nat.cast_nonneg _) hr.le)
  let μ := (mprKernelIterate (mprQueueKernel C arrivals p hp) q L).toMeasure
  have h₂ : Integrable (fun Q => (V Q / r) ^ 2) μ := by
    simpa only [μ, mprQueueLawFrom_eq_kernel] using (hsq q L r hr hVle le_rfl).1
  have hI : Integrable (fun Q => V Q / r) μ := by
    apply ((integrable_const (1 : ℝ)).add h₂).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro Q
    have h0 := div_nonneg (mpr_potential_nonneg P (fun i => (Q i : ℝ))
      (fun _ => Nat.cast_nonneg _)) hr.le
    rw [Real.norm_of_nonneg h0]
    change V Q / r ≤ 1 + (V Q / r) ^ 2
    nlinarith only [sq_nonneg (V Q / r - 1), h0]
  have hf (Q : Fin N → ℕ) : r * (V Q / r) = V Q := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
  simpa only [hf] using hI.const_mul r

/-- The actual all-ones access policy is stable under the strict fluid
condition, using the two separately stated classical Markov-chain results. -/
theorem mpr_persistent_stability_of_foster {N : ℕ} [NeZero N] (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (arrivals : PMF (Fin N → ℕ)) (hzero : 0 ∈ arrivals.support)
    (hArr : ∀ i : Fin N, MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure)
    (hδ : 0 < 1 - (MarginalProfile.ofChannel C hpos hmono).lyapV
      (fun i => ∫ a, (a i : ℝ) ∂arrivals.toMeasure))
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence)
    (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1) :
    mprStableAt C arrivals (fun _ => 1) hp := by
  let P := MarginalProfile.ofChannel C hpos hmono
  let lam (i : Fin N) := ∫ a, (a i : ℝ) ∂arrivals.toMeasure
  let T := 2 / (1 - P.lyapV lam)
  let V (q : Fin N → ℕ) := P.lyapV (fun i => (q i : ℝ))
  let K := mprQueueKernel C arrivals (fun _ => 1) hp
  have hT : 0 < T := div_pos (by norm_num) hδ
  have hv (q : Fin N → ℕ) : 0 ≤ V q := mpr_potential_nonneg P _ fun _ => Nat.cast_nonneg _
  obtain ⟨R, hR, hcontract⟩ := mpr_persistent_expected_contraction C hpos hmono hA hB arrivals hArr hδ
  let R' := max R (1 / T)
  let g (q : Fin N → ℕ) := max 1 ⌊V q * T⌋₊
  let meanAfter (q : Fin N → ℕ) := ∫ Q, V Q ∂(mprKernelIterate K q (g q)).toMeasure
  let H (q : Fin N → ℕ) := if R' < V q then V q / 2 else V q - meanAfter q
  have hbig (q : Fin N → ℕ) (hq : R' < V q) : g q = ⌊V q * T⌋₊ := by
    apply max_eq_right
    apply (Nat.one_le_floor_iff _).2
    have h := (le_max_right R (1 / T)).trans_lt hq
    exact ((div_lt_iff₀ hT).1 h).le
  have hnegative q : meanAfter q - V q ≤ -H q := by
    by_cases hq : R' < V q
    · have hb := hcontract q ((le_max_left R (1/T)).trans_lt hq)
      have hm : meanAfter q ≤ V q / 2 := by
        simpa only [meanAfter, hbig q hq, K, mprQueueLawFrom_eq_kernel] using hb
      simp only [H, if_pos hq]
      linarith only [hm]
    · simp only [H, if_neg hq, neg_sub, le_refl]
  have hbounded : ∃ c, ∀ q, c ≤ H q := by
    obtain ⟨c, hc⟩ := ((mpr_finite_sublevel P R').image H).bddBelow
    refine ⟨min c 0, fun q => ?_⟩
    by_cases hq : R' < V q
    · have hH : 0 ≤ H q := by
        simp only [H, if_pos hq]
        exact div_nonneg (hv q) (by norm_num)
      exact (min_le_right c 0).trans hH
    · exact (min_le_left c 0).trans (hc ⟨q, le_of_not_gt hq, rfl⟩)
  have hVUnbounded (b : ℝ) : ∃ q, b < V q := by
    obtain ⟨n, hn⟩ := exists_nat_gt b
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin N))
    exact ⟨fun _ => n, hn.trans_le (mpr_lyapV_ge_coordinate P _ (fun _ => Nat.cast_nonneg _) i)⟩
  have hlocal (b : ℝ) : ∃ m : ℕ, ∀ q, V q ≤ b → g q ≤ m := by
    refine ⟨max 1 ⌊b*T⌋₊, fun q hq => ?_⟩
    exact max_le_max le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right hq hT.le))
  have heventual : ∃ b c : ℝ, 0 < c ∧ ∀ q, b < V q → c ≤ H q := by
    refine ⟨max R' 2, 1, one_pos, fun q hq => ?_⟩
    simp only [H, if_pos ((le_max_left R' 2).trans_lt hq)]
    have h := (le_max_right R' (2 : ℝ)).trans_lt hq
    linarith only [h]
  have hratio : ∃ b c : ℝ, 0 < c ∧ ∀ q, b < V q → (g q : ℝ) ≤ c * H q := by
    refine ⟨R', 2 * T, by positivity, fun q hq => ?_⟩
    simp only [H, if_pos hq, hbig q hq]
    have hb := Nat.floor_le (mul_nonneg (hv q) hT.le)
    exact hb.trans_eq (by ring)
  obtain ⟨b, hb, hreturn⟩ := hFoster K V H g hv hVUnbounded
    (fun _ => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) hbounded heventual hlocal hratio
    (fun q => mpr_potential_iterate_integrable P C arrivals _ hp hArr q (g q)) hnegative
  obtain ⟨π, hπ⟩ := hConverge K 0 {q | V q ≤ b + 1} (mpr_finite_sublevel P _)
    (hreturn _ (by linarith)) (persistent_empty_accessible C hpos arrivals hzero hp)
    (persistent_empty_self_loop C arrivals hzero hp)
  refine ⟨π, fun y => ?_⟩
  simpa only [K, ← mprQueueLawFrom_eq_kernel, mprQueueLawFrom_zero] using hπ y

open Lean Elab Command in
run_cmd do
  for n in #[``mpr_persistent_stability_of_foster] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
