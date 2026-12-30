import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WindowDual
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Joining

/-!
# Flow-Balance Polytope, Dual Representation of `ρ_k^*`, and `5/k` Convergence
# (Lemma 4 and Theorem 1(a))

This module defines the flow-balance polytope `FlowBalanced k` (`eq:flow_balance`),
proves **Lemma 4 (Dual representation of `ρ_k^*`)** (`lem:duality`) directly via
finite-dimensional Hahn–Banach separation (LP strong duality) and smooth concave
first-order optimality (avoiding any external minimax axiom), and proves
**Theorem 1(a)** (`thm:convergence`): `0 ≤ ρ_k^* - C_TD ≤ 5 / k` for all `k ≥ 2`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-- Helper: continuity of a finite sum of continuous real-valued functions. -/
private lemma continuous_finset_sum_local {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Flow-Balance Polytope `F_k` -/

/-- One-step transition of `(B, X_1^k)` to `(S_1, X_2^k)` under a fresh fair coin:
the probability of landing in window state `σ = (s, x') ∈ Bool × (Fin (k - 1) → Bool)`. -/
noncomputable def flowOut {k : ℕ} (hk : 1 ≤ k)
    (ν : ProbDist (Bool × (Fin k → Bool))) (σ : Bool × (Fin (k - 1) → Bool)) : ℝ :=
  ∑ bx : Bool × (Fin k → Bool),
    if vecTail bx.2 = σ.2 then
      ν.pmf bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                    (if bx.1 = σ.1 then (1 : ℝ) else 0)
                  else (1 / 2 : ℝ))
    else 0

/-- Marginal probability of entering window state `σ = (b, x')` under `ν`:
`Pr_ν((B, X_1^{k-1}) = σ)`. -/
noncomputable def flowIn {k : ℕ}
    (ν : ProbDist (Bool × (Fin k → Bool))) (σ : Bool × (Fin (k - 1) → Bool)) : ℝ :=
  ∑ bx : Bool × (Fin k → Bool),
    if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then ν.pmf bx else 0

/-- Flow-balance condition `(B, X_1^{k-1}) ≃_d (S_1, X_2^k)` (`eq:flow_balance`). -/
def IsFlowBalanced {k : ℕ} (hk : 1 ≤ k) (ν : ProbDist (Bool × (Fin k → Bool))) : Prop :=
  ∀ σ : Bool × (Fin (k - 1) → Bool), flowOut hk ν σ = flowIn ν σ

/-- Linear adjoint identity: `∑ σ, h σ * (flowOut ν σ - flowIn ν σ) = E_ν[(Th)(B, X^k) - h(B, X_1^{k-1})]`. -/
lemma sum_mul_flowDiff {k : ℕ} (hk : 1 ≤ k)
    (ν : ProbDist (Bool × (Fin k → Bool))) (h : Bool × (Fin (k - 1) → Bool) → ℝ) :
    (∑ σ : Bool × (Fin (k - 1) → Bool), h σ * (flowOut hk ν σ - flowIn ν σ)) =
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * (T_op hk h bx.1 bx.2 - h (bx.1, vecInit bx.2)) := by
  have h1 : (∑ σ : Bool × (Fin (k - 1) → Bool), h σ * flowOut hk ν σ) =
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * T_op hk h bx.1 bx.2 := by
    unfold flowOut
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (vecTail bx.2)]
    · simp only [↓reduceIte, Fintype.sum_bool]
      unfold T_op
      by_cases heq : bx.1 = bx.2 ⟨0, by omega⟩
      · rw [if_pos heq, if_pos heq]
        cases hb : bx.1 <;> rw [hb] at heq <;> simp [← heq] <;> ring
      · rw [if_neg heq]
        simp only [if_neg heq]
        ring
    · intro x' _ hne
      apply Finset.sum_eq_zero; intro b _
      simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h2 : (∑ σ : Bool × (Fin (k - 1) → Bool), h σ * flowIn ν σ) =
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * h (bx.1, vecInit bx.2) := by
    unfold flowIn
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [Finset.sum_eq_single (bx.1, vecInit bx.2)]
    · simp [mul_comm]
    · intro σ _ hne
      have hnot : ¬ (bx.1 = σ.1 ∧ vecInit bx.2 = σ.2) := fun ⟨h1, h2⟩ =>
        hne (Prod.ext h1.symm h2.symm)
      simp [hnot]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, ← Finset.sum_sub_distrib]

/-- Point mass at `(false, 0^k)` is flow-balanced, so `F_k` is nonempty. -/
def allZeroBlockDist (k : ℕ) : ProbDist (Bool × (Fin k → Bool)) where
  pmf := fun bx => if bx = (false, fun _ => false) then 1 else 0
  nonneg := fun bx => by split_ifs <;> norm_num
  sum_one := by
    rw [Finset.sum_eq_single (false, fun _ => false)]
    · simp
    · intro bx _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma allZeroBlockDist_flowBalanced {k : ℕ} (hk : 1 ≤ k) :
    IsFlowBalanced hk (allZeroBlockDist k) := by
  intro σ
  unfold flowOut flowIn allZeroBlockDist; dsimp only
  rw [Finset.sum_eq_single (false, fun _ => false)]
  · rw [Finset.sum_eq_single (false, fun _ => false)]
    · have ht : vecTail (fun _ : Fin k => false) = (fun _ => false) := rfl
      have hi : vecInit (fun _ : Fin k => false) = (fun _ => false) := rfl
      rw [ht, hi]
      cases σ.1 <;> by_cases h : (fun _ : Fin (k - 1) => false) = σ.2 <;> simp [h]
    · intro bx _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro bx _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Conditional Entropy and Mismatch Objective on `F_k` -/

/-- Dual objective `H_ν(Y_k | Y_1^{k-1}) - Pr_ν(B ≠ X_1)`. -/
noncomputable def flowObj {k : ℕ} (hk : 1 ≤ k) (ν : ProbDist (Bool × (Fin k → Bool))) : ℝ :=
  (shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit)) -
    ∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0

/-- Weak duality: for every `ν ∈ F_k` and `(ℓ, h)`, `flowObj ν ≤ ρ_k(ℓ, h)`. -/
lemma flowObj_le_rho_k {k : ℕ} (hk : 1 ≤ k)
    (ν : ProbDist (Bool × (Fin k → Bool))) (hν : IsFlowBalanced hk ν)
    (ℓ : CodeLength k hk) (h : Bool × (Fin (k - 1) → Bool) → ℝ) :
    flowObj hk ν ≤ rho_k ℓ h := by
  have h1 : shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit) ≤
      ∑ y : Fin k → Bool, (Q_nu ν).pmf y * ℓ.val y :=
    condEntropy_le_expected_codeLength (Q_nu ν) ℓ
  have hE : (∑ y : Fin k → Bool, (Q_nu ν).pmf y * ℓ.val y) =
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ bx.1 bx.2 := by
    classical
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod gEll channelOutDist
    dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hL : (∑ bx : Bool × (Fin k → Bool),
        ∑ y : Fin k → Bool,
          (∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
            if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
              ν.pmf bxc.1 * (coinDist k).pmf bxc.2
            else 0) * ℓ.val y) =
        ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
          ∑ y : Fin k → Bool,
            (∑ c : Fin k → Bool, if trapdoorOut bx.1 bx.2 c = y then (coinDist k).pmf c else 0) * ℓ.val y := by
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single bx]
      · have : (∑ c : Fin k → Bool,
            if (bx, trapdoorOut bx.1 bx.2 c) = (bx, y) then ν.pmf bx * (coinDist k).pmf c else 0) =
            ν.pmf bx * ∑ c : Fin k → Bool, if trapdoorOut bx.1 bx.2 c = y then (coinDist k).pmf c else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by simp
        rw [this]; ring
      · intro bx' _ hne
        apply Finset.sum_eq_zero; intro c _; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp_rw [← Finset.sum_mul]
    trans (∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
        ∑ y : Fin k → Bool,
          (∑ c : Fin k → Bool, if trapdoorOut bx.1 bx.2 c = y then (coinDist k).pmf c else 0) * ℓ.val y)
    · rw [← hL]
      refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun y _ => by
        congr 1; refine Finset.sum_congr rfl fun bxc _ => by
          by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) <;> simp [h]
    · refine Finset.sum_congr rfl fun bx _ => ?_
      congr 1; refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        by_cases h : trapdoorOut bx.1 bx.2 c = y <;> simp [h]
  have hflow_zero : (∑ bx : Bool × (Fin k → Bool),
      ν.pmf bx * (T_op hk h bx.1 bx.2 - h (bx.1, vecInit bx.2))) = 0 := by
    rw [← sum_mul_flowDiff hk ν h]
    apply Finset.sum_eq_zero; intro σ _
    rw [hν σ, sub_self, mul_zero]
  have hbound : (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ bx.1 bx.2) -
      (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) ≤
      rho_k ℓ h := by
    calc (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ bx.1 bx.2) -
          (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0)
        = (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ bx.1 bx.2) -
          (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) +
          (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * (T_op hk h bx.1 bx.2 - h (bx.1, vecInit bx.2))) := by
            rw [hflow_zero, add_zero]
      _ = ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * rhoBracket ℓ h bx.1 bx.2 := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun bx _ => ?_
            unfold rhoBracket; split_ifs <;> ring
      _ ≤ ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * rho_k ℓ h :=
            Finset.sum_le_sum fun bx _ =>
              mul_le_mul_of_nonneg_left (rhoBracket_le_rho_k ℓ h bx.1 bx.2) (ν.nonneg bx)
      _ = rho_k ℓ h := by rw [← Finset.sum_mul, ν.sum_one, one_mul]
  unfold flowObj
  linarith

/-! ### 3. Fixed-`ℓ` Strong LP Duality via Hahn–Banach Separation -/

/-- For any fixed `ℓ ∈ L_k`, if `E_ν[g_ℓ(B, X^k) - 1[B ≠ X_1]] ≤ M` for all `ν ∈ F_k`,
then `inf_h ρ_k(ℓ, h) ≤ M` (in fact for every `ε > 0`, `∃ h, ρ_k(ℓ, h) ≤ M + ε`). -/
lemma lp_strong_duality_fixed_ell {k : ℕ} (hk : 1 ≤ k) (ℓ : CodeLength k hk) (M : ℝ)
    (hM : ∀ ν : ProbDist (Bool × (Fin k → Bool)), IsFlowBalanced hk ν →
      (∑ bx : Bool × (Fin k → Bool),
        ν.pmf bx * (gEll ℓ bx.1 bx.2 - (if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (1 : ℝ) else 0))) ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ h : Bool × (Fin (k - 1) → Bool) → ℝ, rho_k ℓ h ≤ M + ε := by
  intro ε hε
  -- Work in the finite-dimensional space `E = ℝ × ((Bool × (Fin (k - 1) → Bool)) → ℝ)`.
  let c : Bool × (Fin k → Bool) → ℝ := fun bx =>
    gEll ℓ bx.1 bx.2 - (if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (1 : ℝ) else 0)
  let A : (Bool × (Fin k → Bool) → ℝ) →ₗ[ℝ]
      (ℝ × (Bool × (Fin (k - 1) → Bool) → ℝ)) :=
    { toFun := fun p =>
        (∑ bx, p bx * c bx,
         fun σ =>
          (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = σ.2 then
              p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                        (if bx.1 = σ.1 then (1 : ℝ) else 0)
                      else (1 / 2 : ℝ))
            else 0) -
          (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0))
      map_add' := fun p q => by
        apply Prod.ext
        · simp [add_mul, Finset.sum_add_distrib]
        · funext σ
          simp only [Pi.add_apply, add_mul]
          have h1 : (∑ bx : Bool × (Fin k → Bool),
              if vecTail bx.2 = σ.2 then
                (p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))) +
                (q bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ)))
              else 0) =
              (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) +
              (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  q bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
          have h2 : (∑ bx : Bool × (Fin k → Bool),
              if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx + q bx else 0) =
              (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) +
              (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then q bx else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
          simp only [Prod.snd_add, Pi.add_apply]
          rw [h1, h2]; ring
      map_smul' := fun r p => by
        apply Prod.ext
        · simp [Finset.mul_sum, mul_assoc]
        · funext σ
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h1 : (∑ bx : Bool × (Fin k → Bool),
              if vecTail bx.2 = σ.2 then
                r * p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                  (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
              else 0) =
              r * (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                    (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
          have h2 : (∑ bx : Bool × (Fin k → Bool),
              if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then r * p bx else 0) =
              r * (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
          rw [h1, h2]; ring }
  let Δ : Set (Bool × (Fin k → Bool) → ℝ) :=
    { p | (∀ bx, 0 ≤ p bx) ∧ ∑ bx, p bx = 1 }
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
      intro p ⟨hnn, hsum⟩ bx _
      refine ⟨hnn bx, ?_⟩
      calc p bx ≤ ∑ bx', p bx' := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ bx)
        _ = 1 := hsum
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed { p : Bool × (Fin k → Bool) → ℝ | ∀ bx, 0 ≤ p bx } := by
        have heq : { p : Bool × (Fin k → Bool) → ℝ | ∀ bx, 0 ≤ p bx } =
            ⋂ bx : Bool × (Fin k → Bool), { p | 0 ≤ p bx } := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun bx => isClosed_le continuous_const (continuous_apply bx)
      have h2 : IsClosed { p : Bool × (Fin k → Bool) → ℝ | ∑ bx, p bx = 1 } :=
        isClosed_eq (continuous_finset_sum_local _ fun bx _ => continuous_apply bx) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔ_convex : Convex ℝ Δ := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun bx => add_nonneg (mul_nonneg ha (hp.1 bx)) (mul_nonneg hb (hq.1 bx)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2, mul_one]
    exact hab
  let K : Set (ℝ × (Bool × (Fin (k - 1) → Bool) → ℝ)) := A '' Δ
  have hK_compact : IsCompact K := hΔ_compact.image A.continuous_of_finiteDimensional
  have hK_convex : Convex ℝ K := hΔ_convex.linear_image A
  let C : Set (ℝ × (Bool × (Fin (k - 1) → Bool) → ℝ)) :=
    { z | M + ε ≤ z.1 ∧ z.2 = 0 }
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd continuous_const)
  have hC_convex : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have hsum : a * (M + ε) + b * (M + ε) = M + ε := by rw [← add_mul, hab, one_mul]
      nlinarith
    · simp only [Prod.smul_snd, Prod.snd_add, hx2, hy2, smul_zero, add_zero]
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro z ⟨p, hp, rfl⟩ ⟨hge, hzero⟩
    let ν : ProbDist (Bool × (Fin k → Bool)) := ⟨p, hp.1, hp.2⟩
    have hfb : IsFlowBalanced hk ν := by
      intro σ
      have h0 : (A p).2 σ = 0 := congrFun hzero σ
      exact sub_eq_zero.mp h0
    have hle := hM ν hfb
    have hA1 : (A p).1 = ∑ bx, ν.pmf bx * (gEll ℓ bx.1 bx.2 - if bx.1 ≠ bx.2 ⟨0, by omega⟩ then 1 else 0) := rfl
    linarith
  -- Apply `geometric_hahn_banach_compact_closed`
  obtain ⟨f, u, v, hfu_K, huv, hfv_C⟩ :=
    geometric_hahn_banach_compact_closed hK_convex hK_compact hC_convex hC_closed hdisj
  -- Extract `a = f (1, 0)` and `h σ = f (0, e_σ)`
  let a : ℝ := f (1, 0)
  let h0 : Bool × (Fin (k - 1) → Bool) → ℝ := fun σ => f (0, Pi.single σ 1)
  have hf_decomp : ∀ (r : ℝ) (w : Bool × (Fin (k - 1) → Bool) → ℝ),
      f (r, w) = a * r + ∑ σ, h0 σ * w σ := by
    intro r w
    have hv : (r, w) = r • ((1 : ℝ), (0 : Bool × (Fin (k - 1) → Bool) → ℝ)) +
        ∑ σ, w σ • ((0 : ℝ), Pi.single σ (1 : ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · funext σ
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, mul_zero, zero_add]
        have hsum : (∑ σ' : Bool × (Fin (k - 1) → Bool),
            (w σ' • ((0 : ℝ), (Pi.single (M := fun _ => ℝ) σ' (1 : ℝ))))).2 σ =
            ∑ σ' : Bool × (Fin (k - 1) → Bool), w σ' * (Pi.single (M := fun _ => ℝ) σ' (1 : ℝ) σ) := by
          rw [Prod.snd_sum]
          simp [Finset.sum_apply, Pi.smul_apply]
        rw [hsum, Finset.sum_eq_single σ]
        · simp
        · intro σ' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hv, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [mul_comm r a]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [mul_comm]
  -- Show `a > 0`:
  have ha_nonneg : 0 ≤ a := by
    by_contra hlt
    push_neg at hlt
    -- Choose `r ≥ M + ε` large enough so `a * r ≤ v`
    let r := max (M + ε) ((v - 1) / a)
    have hr : (r, 0) ∈ C := ⟨le_max_left _ _, rfl⟩
    have hgt := hfv_C (r, 0) hr
    rw [hf_decomp r 0] at hgt
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hgt
    have hle : a * r ≤ v - 1 := by
      have h1 : (v - 1) / a ≤ r := le_max_right _ _
      have h2 := mul_le_mul_of_nonpos_left h1 (le_of_lt hlt)
      rw [mul_div_cancel₀ _ (ne_of_lt hlt)] at h2
      exact h2
    linarith
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha_nonneg with ha0 | hpos
    · exfalso
      let p0 := (allZeroBlockDist k).pmf
      have hp0 : p0 ∈ Δ := ⟨(allZeroBlockDist k).nonneg, (allZeroBlockDist k).sum_one⟩
      have hK0 := hfu_K (A p0) ⟨p0, hp0, rfl⟩
      have hC0 := hfv_C (M + ε, 0) ⟨le_rfl, rfl⟩
      have hAp0_snd : (A p0).2 = 0 := by
        funext σ
        exact sub_eq_zero.mpr (allZeroBlockDist_flowBalanced hk σ)
      rw [hf_decomp, hAp0_snd, ← ha0] at hK0
      rw [hf_decomp, ← ha0] at hC0
      simp only [zero_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hK0 hC0
      linarith
    · exact hpos
  -- Set `h = (1 / a) • h0` and evaluate at point masses `δ_{bx} ∈ Δ`!
  refine ⟨fun σ => h0 σ / a, ?_⟩
  unfold rho_k
  rw [Finset.sup'_le_iff]
  rintro ⟨b, x⟩ _
  let δ : Bool × (Fin k → Bool) → ℝ := fun bx' => if bx' = (b, x) then 1 else 0
  have hδ : δ ∈ Δ := by
    refine ⟨fun bx' => by unfold δ; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single (b, x)]
    · simp [δ]
    · intro bx' _ hne; simp [δ, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hK1 := hfu_K (A δ) ⟨δ, hδ, rfl⟩
  have hC1 := hfv_C (M + ε, 0) ⟨le_rfl, rfl⟩
  rw [hf_decomp] at hK1 hC1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hC1
  have hlt : a * (A δ).1 + ∑ σ, h0 σ * (A δ).2 σ < a * (M + ε) := lt_trans (lt_trans hK1 huv) hC1
  -- Compute `(A δ).1 = c (b, x)` and `∑ σ, (h0 σ / a) * (A δ).2 σ = T_op h b x - h (b, vecInit x)`
  let νδ : ProbDist (Bool × (Fin k → Bool)) := ⟨δ, hδ.1, hδ.2⟩
  have h1 : (A δ).1 = c (b, x) := by
    change ∑ bx', δ bx' * c bx' = c (b, x)
    rw [Finset.sum_eq_single (b, x)]
    · simp [δ]
    · intro bx' _ hne; simp [δ, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h2 : ∑ σ, (h0 σ / a) * (A δ).2 σ = T_op hk (fun σ => h0 σ / a) b x - (h0 (b, vecInit x) / a) := by
    have hsum := sum_mul_flowDiff hk νδ (fun σ => h0 σ / a)
    change (∑ σ, (h0 σ / a) * (flowOut hk νδ σ - flowIn νδ σ)) = _
    rw [hsum, Finset.sum_eq_single (b, x)]
    · simp [νδ, δ]
    · intro bx' _ hne; simp [νδ, δ, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hdiv : (A δ).1 + ∑ σ, (h0 σ / a) * (A δ).2 σ < M + ε := by
    have hrew : (∑ σ, (h0 σ / a) * (A δ).2 σ) = (∑ σ, h0 σ * (A δ).2 σ) / a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hrew]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hlt2 := div_lt_div_of_pos_right hlt ha_pos
    rw [add_div, mul_div_cancel_left₀ _ ha_ne, mul_div_cancel_left₀ _ ha_ne] at hlt2
    exact hlt2
  rw [h1, h2] at hdiv
  unfold rhoBracket
  unfold c at hdiv
  linarith

/-! ### 4. Smooth Concave First-Order Optimality (No External Minimax Axiom) -/

/-- Smoothed output distribution `Q_ν^δ = (1 - δ) Q_ν + δ U` on `{0,1}^k`. -/
noncomputable def smoothQ {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool)))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : ProbDist (Fin k → Bool) where
  pmf := fun y => (1 - δ) * (Q_nu ν).pmf y + δ * (ProbDist.uniform : ProbDist (Fin k → Bool)).pmf y
  nonneg := fun y => add_nonneg (mul_nonneg (by linarith) ((Q_nu ν).nonneg y))
    (mul_nonneg hδ0 (ProbDist.uniform.nonneg y))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (Q_nu ν).sum_one, ProbDist.uniform.sum_one]
    ring

lemma smoothQ_pos {k : ℕ} (ν : ProbDist (Bool × (Fin k → Bool)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (y : Fin k → Bool) :
    0 < (smoothQ ν δ (le_of_lt hδ0) hδ1).pmf y := by
  unfold smoothQ ProbDist.uniform; dsimp only
  have h1 : 0 ≤ (1 - δ) * (Q_nu ν).pmf y := mul_nonneg (by linarith) ((Q_nu ν).nonneg y)
  have h2 : 0 < δ * (1 / (Fintype.card (Fin k → Bool) : ℝ)) := by positivity
  linarith

/-- Mixture upper bound on conditional entropy:
`H((1 - δ) Q + δ U | init) ≤ (1 - δ) H(Q | init) + δ + h_2(δ)`. -/
lemma condEntropy_smoothQ_le {k : ℕ} {hk : 1 ≤ k} (ν : ProbDist (Bool × (Fin k → Bool)))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    shannonEntropy (smoothQ ν δ hδ0 hδ1) - shannonEntropy ((smoothQ ν δ hδ0 hδ1).map vecInit) ≤
      (1 - δ) * (shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit)) +
        δ + binaryEntropy δ := by
  -- Realize `smoothQ` as marginal of `(Y^k, Z)` with `Z ~ Bern(δ)`!
  -- Then `H(Y_k | Y^{k-1}) ≤ H(Y_k, Z | Y^{k-1}) = H(Z | Y^{k-1}) + H(Y_k | Y^{k-1}, Z)
  --   ≤ H(Z) + (1 - δ) H_Q(Y_k | Y^{k-1}) + δ H_U(Y_k | Y^{k-1})`.
  -- Even simpler: prove directly from the scalar inequality for each context `y'`!
  -- Wait: for `a_i = (1-δ) p_i + δ u` (`i ∈ {0, 1}`), we want
  -- `H(a_0, a_1) - (1-δ) H(p_0, p_1) - δ H(u, u) ≤ h_2(δ)` summed over contexts!
  -- Using `P3` on `Bool × (Fin (k-1) → Bool) × Bool` (`(Y_k, Y^{k-1}, Z)`) with `condMutualInfo_nonneg` is 100% clean!
  classical
  let P_YZ : ProbDist ((Fin k → Bool) × Bool) :=
    { pmf := fun ⟨y, z⟩ =>
        if z then δ * (ProbDist.uniform : ProbDist (Fin k → Bool)).pmf y
        else (1 - δ) * (Q_nu ν).pmf y
      nonneg := fun ⟨y, z⟩ => by
        cases z
        · exact mul_nonneg (by linarith) ((Q_nu ν).nonneg y)
        · exact mul_nonneg hδ0 (ProbDist.uniform.nonneg y)
      sum_one := by
        rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum,
          (Q_nu ν).sum_one, ProbDist.uniform.sum_one]
        ring }
  -- `H(Y_k | Y^{k-1}) = H(Y) - H(Y^{k-1})`, and `H(Y, Z) - H(Y^{k-1}, Z) = H(Y_k | Y^{k-1}, Z)`.
  -- Note `I(Y_k; Z | Y^{k-1}) = H(Y_k | Y^{k-1}) - H(Y_k | Y^{k-1}, Z) ≤ H(Z | Y^{k-1}) ≤ H(Z) = h_2(δ)`!
  -- Wait: `H(Y) - H(Y^{k-1}) - (H(Y, Z) - H(Y^{k-1}, Z)) = (H(Y) - H(Y, Z)) + (H(Y^{k-1}, Z) - H(Y^{k-1}))`
  -- `= -H(Z | Y) + H(Z | Y^{k-1}) ≤ H(Z | Y^{k-1}) ≤ H(Z)`!!
  -- WHOA! That's 2 lines: `H(Z | Y) ≥ 0` and `H(Z | Y^{k-1}) ≤ H(Z)`!!
  have hZ_cond_Y : 0 ≤ shannonEntropy P_YZ - shannonEntropy P_YZ.fst := by
    have h := condEntropy_nonneg (P_YZ.map Prod.swap)
    unfold condEntropy at h
    rw [shannonEntropy_swap, snd_map_swap] at h
    exact h
  have hZ_cond_init : shannonEntropy (P_YZ.map (fun p => (vecInit p.1, p.2))) -
      shannonEntropy (P_YZ.fst.map vecInit) ≤ shannonEntropy P_YZ.snd := by
    have h := condEntropy_le_shannonEntropy (P_YZ.map (fun p => (p.2, vecInit p.1)))
    unfold condEntropy at h
    have hswap : shannonEntropy (P_YZ.map (fun p => (p.2, vecInit p.1))) =
        shannonEntropy (P_YZ.map (fun p => (vecInit p.1, p.2))) := by
      rw [← shannonEntropy_swap]
      congr 1; rw [map_comp_eq]; rfl
    have hfst_eq : (P_YZ.map (fun p => (p.2, vecInit p.1))).fst = P_YZ.snd := by
      apply probDist_ext; intro z
      unfold ProbDist.fst ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single (vecInit y)]
        · simp
        · intro y' _ hne; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro z' _ hne
        apply Finset.sum_eq_zero; intro y' _; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hsnd_eq : (P_YZ.map (fun p => (p.2, vecInit p.1))).snd = P_YZ.fst.map vecInit := by
      apply probDist_ext; intro y'
      unfold ProbDist.snd ProbDist.fst ProbDist.map; dsimp only
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      have h1 : ∀ y : Fin k → Bool,
          (∑ z : Bool, ∑ z' : Bool, if (z, vecInit y) = (z', y') then P_YZ.pmf (y, z) else 0) =
          if vecInit y = y' then ∑ z : Bool, P_YZ.pmf (y, z) else 0 := by
        intro y
        have hinner : ∀ z : Bool,
            (∑ z' : Bool, if (z, vecInit y) = (z', y') then P_YZ.pmf (y, z) else 0) =
            if vecInit y = y' then P_YZ.pmf (y, z) else 0 := by
          intro z
          rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hne; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        simp_rw [hinner]
        by_cases hy : vecInit y = y' <;> simp [hy]
      have h2 : (∑ y : Fin k → Bool, ∑ z : Bool,
          ∑ z' : Bool, if (z, vecInit y) = (z', y') then P_YZ.pmf (y, z) else 0) =
          ∑ y : Fin k → Bool, if vecInit y = y' then ∑ z : Bool, P_YZ.pmf (y, z) else 0 :=
        Finset.sum_congr rfl fun y _ => h1 y
      trans (∑ y : Fin k → Bool, ∑ z : Bool,
          ∑ z' : Bool, if (z, vecInit y) = (z', y') then P_YZ.pmf (y, z) else 0)
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun z' _ => by by_cases h : (z, vecInit y) = (z', y') <;> simp [h]
      · exact h2.trans (Finset.sum_congr rfl fun y _ => by by_cases hy : vecInit y = y' <;> simp [hy])
    rw [hswap, hfst_eq, hsnd_eq] at h
    exact h
  have hP_fst : P_YZ.fst = smoothQ ν δ hδ0 hδ1 := by
    apply probDist_ext; intro y
    unfold P_YZ ProbDist.fst smoothQ; dsimp only
    rw [Fintype.sum_bool]; simp; ring
  have hP_snd : shannonEntropy P_YZ.snd = binaryEntropy δ := by
    have hpmf : ∀ z : Bool, P_YZ.snd.pmf z = if z then δ else 1 - δ := by
      intro z
      unfold P_YZ ProbDist.snd; dsimp only
      cases z
      · simp [← Finset.mul_sum, (Q_nu ν).sum_one]
      · simp [← Finset.mul_sum, ProbDist.uniform.sum_one]
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool, hpmf true, hpmf false]
    simp
  -- Compute `H(Y, Z) - H(Y^{k-1}, Z) = (1 - δ) * (H(Q_ν) - H(Q_ν.init)) + δ * 1`
  have hcond_Z : shannonEntropy P_YZ - shannonEntropy (P_YZ.map (fun p => (vecInit p.1, p.2))) =
      (1 - δ) * (shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit)) + δ := by
    have hU : shannonEntropy (ProbDist.uniform : ProbDist (Fin k → Bool)) -
        shannonEntropy ((ProbDist.uniform : ProbDist (Fin k → Bool)).map vecInit) = 1 := by
      have h1 : shannonEntropy (ProbDist.uniform : ProbDist (Fin k → Bool)) = (k : ℝ) := by
        unfold shannonEntropy ProbDist.uniform; dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by
          simp [Fintype.card_fun, Fintype.card_bool]
        rw [hcard]
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hpos), one_div, Real.log_inv, Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hlog2, h2k]
      have h2 : (ProbDist.uniform : ProbDist (Fin k → Bool)).map vecInit = ProbDist.uniform := by
        apply probDist_ext; intro y'
        unfold ProbDist.map ProbDist.uniform; dsimp only
        let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
          { toFun := fun p => vecSnoc hk p.1 p.2
            invFun := fun y => (vecInit y, y ⟨k - 1, by omega⟩)
            left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hk a b) (vecSnoc_last hk a b)
            right_inv := fun y => vecSnoc_init hk y }
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single y']
        · simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc, ↓reduceIte,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          rw [hpow]; ring
        · intro y'' _ hne; apply Finset.sum_eq_zero; intro b _; simp [e, vecInit_snoc, hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have h3 : shannonEntropy (ProbDist.uniform : ProbDist (Fin (k - 1) → Bool)) = ((k - 1 : ℕ) : ℝ) := by
        unfold shannonEntropy ProbDist.uniform; dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (Fin (k - 1) → Bool) : ℝ) = (2 : ℝ) ^ (k - 1) := by
          simp [Fintype.card_fun, Fintype.card_bool]
        rw [hcard]
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) := by positivity
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hpos), one_div, Real.log_inv, Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        have h2k : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        field_simp [hlog2, h2k]
      rw [h1, h2, h3]
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
      linarith
    have hscale : ∀ {α : Type} [Fintype α] (c : ℝ) (hc : 0 ≤ c) (P : ProbDist α),
        ∑ a : α, negPLogP (c * P.pmf a) = negPLogP c + c * shannonEntropy P := by
      intro α _ c hc P
      by_cases hc0 : c = 0
      · subst hc0; simp [negPLogP]
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hterm : ∀ a : α, negPLogP (c * P.pmf a) = P.pmf a * negPLogP c + c * negPLogP (P.pmf a) := by
          intro a
          by_cases hp : P.pmf a ≤ 0
          · have hp0 : P.pmf a = 0 := le_antisymm hp (P.nonneg a)
            simp [hp0, negPLogP]
          · have hppos : 0 < P.pmf a := lt_of_not_ge hp
            have hmul : 0 < c * P.pmf a := mul_pos hcpos hppos
            unfold negPLogP
            rw [if_neg (not_le.mpr hmul), if_neg (not_le.mpr hcpos), if_neg (not_le.mpr hppos),
                log2_mul_pos hcpos hppos]
            ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P.sum_one, one_mul]
        rfl
    have hHYZ : shannonEntropy P_YZ =
        binaryEntropy δ + (1 - δ) * shannonEntropy (Q_nu ν) +
          δ * shannonEntropy (ProbDist.uniform : ProbDist (Fin k → Bool)) := by
      unfold shannonEntropy P_YZ; dsimp only
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have h1 := hscale δ hδ0 (ProbDist.uniform : ProbDist (Fin k → Bool))
      have h2 := hscale (1 - δ) (by linarith) (Q_nu ν)
      unfold shannonEntropy at h1 h2
      rw [h1, h2]
      unfold binaryEntropy; ring
    have hHinitZ : shannonEntropy (P_YZ.map (fun p => (vecInit p.1, p.2))) =
        binaryEntropy δ + (1 - δ) * shannonEntropy ((Q_nu ν).map vecInit) +
          δ * shannonEntropy ((ProbDist.uniform : ProbDist (Fin k → Bool)).map vecInit) := by
      have hpmf_init : ∀ (y' : Fin (k - 1) → Bool) (z : Bool),
          (P_YZ.map (fun p => (vecInit p.1, p.2))).pmf (y', z) =
            if z then δ * ((ProbDist.uniform : ProbDist (Fin k → Bool)).map vecInit).pmf y'
            else (1 - δ) * ((Q_nu ν).map vecInit).pmf y' := by
        intro y' z
        unfold ProbDist.map P_YZ; dsimp only
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
        · cases z
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : vecInit y = y' <;> simp [hy]
          · simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : vecInit y = y' <;> simp [hy]
        · intro z' _ hne; apply Finset.sum_eq_zero; intro y _; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      unfold shannonEntropy
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
      simp only [hpmf_init, ↓reduceIte, Bool.false_eq_true]
      have h1 := hscale δ hδ0 ((ProbDist.uniform : ProbDist (Fin k → Bool)).map vecInit)
      have h2 := hscale (1 - δ) (by linarith) ((Q_nu ν).map vecInit)
      unfold shannonEntropy at h1 h2
      rw [h1, h2]
      unfold binaryEntropy; ring
    rw [hHYZ, hHinitZ]
    have : δ * shannonEntropy (ProbDist.uniform : ProbDist (Fin k → Bool)) -
        δ * shannonEntropy ((ProbDist.uniform : ProbDist (Fin k → Bool)).map vecInit) = δ := by
      rw [← mul_sub, hU, mul_one]
    linarith
  rw [hP_fst] at hZ_cond_Y hZ_cond_init
  rw [hP_snd] at hZ_cond_init
  linarith

/-- Derivative of `t ↦ -p(t) log₂ p(t)` along a line `p(t) = a + t * (b - a)` at `t = 0`
when `a > 0`. -/
lemma hasDerivAt_negPLogP_line {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => negPLogP (a + t * (b - a)))
      (-(b - a) * (log2 a + 1 / Real.log 2)) 0 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hline : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (b - a))
    simpa using h1
  have ha0 : a + 0 * (b - a) = a := by ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log (a + t * (b - a))) ((b - a) / a) 0 := by
    have := hline.log (by rw [ha0]; exact ne_of_gt ha)
    simpa [ha0] using this
  have hprod : HasDerivAt (fun t : ℝ => -(a + t * (b - a)) * (Real.log (a + t * (b - a)) / Real.log 2))
      (-(b - a) * (log2 a + 1 / Real.log 2)) 0 := by
    have h1 := hline.neg.mul (hlog.div_const (Real.log 2))
    convert h1 using 1
    simp only [Pi.neg_apply, ha0]
    unfold log2
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp [ha_ne, hlog2]
    ring
  -- Near `t = 0`, `a + t * (b - a) > 0`, so `negPLogP` agrees with `-p * (Real.log p / Real.log 2)`
  have hev : (fun t : ℝ => negPLogP (a + t * (b - a))) =ᶠ[nhds 0]
      (fun t : ℝ => -(a + t * (b - a)) * (Real.log (a + t * (b - a)) / Real.log 2)) := by
    have hcont : ContinuousAt (fun t : ℝ => a + t * (b - a)) 0 := hline.continuousAt
    have hopen : ∀ᶠ t in nhds (0 : ℝ), 0 < a + t * (b - a) :=
      hcont.eventually (Ioi_mem_nhds (by simpa using ha))
    filter_upwards [hopen] with t ht
    unfold negPLogP log2
    rw [if_neg (not_le.mpr ht)]
  exact hprod.congr_of_eventuallyEq hev

private lemma deriv_nonpos_of_max_zero {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt g d 0) (hmax : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ≤ g 0) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hlim := hd.tendsto_slope_zero_right
  have hev := hlim.eventually (Ioi_mem_nhds hpos)
  have hmem : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht_pos, ht_Ioo⟩ := (hev.and hmem).exists
  have h1 : 0 < t⁻¹ * (g t - g 0) := by simpa [smul_eq_mul, zero_add] using ht_pos
  have h2 : 0 < g t - g 0 := by nlinarith [inv_pos.mpr ht_Ioo.1]
  linarith [hmax t ht_Ioo]

set_option maxHeartbeats 1200000 in
/-- Smooth concave first-order optimality: for any `δ ∈ (0, 1/2)`, there exists `ℓ* ∈ L_k`
such that for all `ν ∈ F_k`,
`E_ν[g_{ℓ*}(B, X^k) - 1[B ≠ X_1]] ≤ M + (2 δ + h_2(δ)) / (1 - δ)`,
where `M = sup_{ν ∈ F_k} flowObj ν`. -/
lemma exists_dual_codeLength_smooth {k : ℕ} (hk : 1 ≤ k) (M : ℝ)
    (hM : ∀ ν : ProbDist (Bool × (Fin k → Bool)), IsFlowBalanced hk ν → flowObj hk ν ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ℓ : CodeLength k hk, ∀ ν : ProbDist (Bool × (Fin k → Bool)), IsFlowBalanced hk ν →
      (∑ bx : Bool × (Fin k → Bool),
        ν.pmf bx * (gEll ℓ bx.1 bx.2 - (if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (1 : ℝ) else 0))) ≤
      M + (2 * δ + binaryEntropy δ) / (1 - δ) := by
  classical
  have hδ1' : δ ≤ 1 := by linarith
  -- Compactness of `F_k` as a subset of `Bool × (Fin k → Bool) → ℝ`
  let F_set : Set (Bool × (Fin k → Bool) → ℝ) :=
    { p | (∀ bx, 0 ≤ p bx) ∧ (∑ bx, p bx = 1) ∧
      ∀ σ : Bool × (Fin (k - 1) → Bool),
        (∑ bx : Bool × (Fin k → Bool),
          if vecTail bx.2 = σ.2 then
            p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                      (if bx.1 = σ.1 then (1 : ℝ) else 0)
                    else (1 / 2 : ℝ))
          else 0) =
        (∑ bx : Bool × (Fin k → Bool),
          if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) }
  have hF_compact : IsCompact F_set := by
    have hsub : F_set ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
      intro p ⟨hnn, hsum, _⟩ bx _
      exact ⟨hnn bx, le_trans (Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ bx)) (le_of_eq hsum)⟩
    have hclosed : IsClosed F_set := by
      have h1 : IsClosed { p : Bool × (Fin k → Bool) → ℝ | ∀ bx, 0 ≤ p bx } := by
        have heq : { p : Bool × (Fin k → Bool) → ℝ | ∀ bx, 0 ≤ p bx } =
            ⋂ bx : Bool × (Fin k → Bool), { p | 0 ≤ p bx } := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun bx => isClosed_le continuous_const (continuous_apply bx)
      have h2 : IsClosed { p : Bool × (Fin k → Bool) → ℝ | ∑ bx, p bx = 1 } :=
        isClosed_eq (continuous_finset_sum_local _ fun bx _ => continuous_apply bx) continuous_const
      have h3 : IsClosed { p : Bool × (Fin k → Bool) → ℝ |
          ∀ σ : Bool × (Fin (k - 1) → Bool),
            (∑ bx : Bool × (Fin k → Bool),
              if vecTail bx.2 = σ.2 then
                p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                          (if bx.1 = σ.1 then (1 : ℝ) else 0)
                        else (1 / 2 : ℝ))
              else 0) =
            (∑ bx : Bool × (Fin k → Bool),
              if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) } := by
        have heq : { p : Bool × (Fin k → Bool) → ℝ |
            ∀ σ : Bool × (Fin (k - 1) → Bool),
              (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                            (if bx.1 = σ.1 then (1 : ℝ) else 0)
                          else (1 / 2 : ℝ))
                else 0) =
              (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) } =
            ⋂ σ : Bool × (Fin (k - 1) → Bool), { p |
              (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                            (if bx.1 = σ.1 then (1 : ℝ) else 0)
                          else (1 / 2 : ℝ))
                else 0) =
              (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) } := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun σ =>
          isClosed_eq
            (continuous_finset_sum_local _ fun bx _ => by
              by_cases h : vecTail bx.2 = σ.2
              · simp only [h, ↓reduceIte]; exact (continuous_apply bx).mul continuous_const
              · simp only [h, ↓reduceIte]; exact continuous_const)
            (continuous_finset_sum_local _ fun bx _ => by
              by_cases h : bx.1 = σ.1 ∧ vecInit bx.2 = σ.2
              · simp only [h, ↓reduceIte]; exact continuous_apply bx
              · simp only [h, ↓reduceIte]; exact continuous_const)
      exact h1.inter (h2.inter h3)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hF_nonempty : F_set.Nonempty :=
    ⟨(allZeroBlockDist k).pmf, (allZeroBlockDist k).nonneg, (allZeroBlockDist k).sum_one,
      allZeroBlockDist_flowBalanced hk⟩
  -- Define `f_δ` on `p : Bool × (Fin k → Bool) → ℝ`
  let q_of : (Bool × (Fin k → Bool) → ℝ) → (Fin k → Bool) → ℝ := fun p y =>
    (1 - δ) * (∑ bx : Bool × (Fin k → Bool), p bx * (channelOutDist bx.1 bx.2).pmf y) +
      δ * (ProbDist.uniform : ProbDist (Fin k → Bool)).pmf y
  let qInit_of : (Bool × (Fin k → Bool) → ℝ) → (Fin (k - 1) → Bool) → ℝ := fun p y' =>
    q_of p (vecSnoc hk y' false) + q_of p (vecSnoc hk y' true)
  let f_δ : (Bool × (Fin k → Bool) → ℝ) → ℝ := fun p =>
    (∑ y : Fin k → Bool, negPLogP (q_of p y)) -
    (∑ y' : Fin (k - 1) → Bool, negPLogP (qInit_of p y')) -
    (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p bx else 0)
  have hcont_negPLogP : Continuous negPLogP := by
    -- `negPLogP x = -(Real.mulLog x) / Real.log 2` for `x ≥ 0` and `0` for `x ≤ 0`
    have heq : negPLogP = fun x => if x ≤ 0 then 0 else -(x * Real.log x) / Real.log 2 := by
      funext x; unfold negPLogP log2; split_ifs <;> ring
    rw [heq]
    have hcont_pos : Continuous (fun x : ℝ => -(x * Real.log x) / Real.log 2) :=
      (Real.continuous_mul_log.neg).div_const (Real.log 2)
    exact Continuous.if_le continuous_const hcont_pos continuous_id continuous_const
      (fun x hx => by simp [hx])
  have hf_cont : Continuous f_δ := by
    have hq_cont : ∀ y, Continuous (fun p => q_of p y) := fun y =>
      (continuous_const.mul (continuous_finset_sum_local _ fun bx _ =>
        (continuous_apply bx).mul continuous_const)).add continuous_const
    have hqI_cont : ∀ y', Continuous (fun p => qInit_of p y') := fun y' =>
      (hq_cont _).add (hq_cont _)
    refine ((continuous_finset_sum_local _ fun y _ => hcont_negPLogP.comp (hq_cont y)).sub
      (continuous_finset_sum_local _ fun y' _ => hcont_negPLogP.comp (hqI_cont y'))).sub ?_
    exact continuous_finset_sum_local _ fun bx _ => by
      split_ifs <;> [exact continuous_apply bx; exact continuous_const]
  -- Attain maximum of `f_δ` on compact `F_set`
  obtain ⟨p_star, hp_star_mem, hp_star_max⟩ := hF_compact.exists_isMaxOn hF_nonempty hf_cont.continuousOn
  let ν_star : ProbDist (Bool × (Fin k → Bool)) := ⟨p_star, hp_star_mem.1, hp_star_mem.2.1⟩
  have hν_star_fb : IsFlowBalanced hk ν_star := hp_star_mem.2.2
  -- Verify `q_of ν.pmf = (smoothQ ν δ ...).pmf`
  have hq_eq : ∀ (ν : ProbDist (Bool × (Fin k → Bool))) (y : Fin k → Bool),
      q_of ν.pmf y = (smoothQ ν δ (le_of_lt hδ0) hδ1').pmf y := by
    intro ν y
    unfold q_of smoothQ Q_nu channelJointDistB channelOutDist ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only
    congr 2
    rw [Finset.sum_comm]
    have h1 : (∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
        ∑ bx : Bool × (Fin k → Bool),
          if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
            ν.pmf bxc.1 * (coinDist k).pmf bxc.2
          else 0) =
        ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
          ∑ c : Fin k → Bool, if trapdoorOut bx.1 bx.2 c = y then (coinDist k).pmf c else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single bx]
      · simp
      · intro bx' _ hne; simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    trans (∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
        ∑ c : Fin k → Bool, if trapdoorOut bx.1 bx.2 c = y then (coinDist k).pmf c else 0)
    · refine Finset.sum_congr rfl fun bx _ => ?_
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        by_cases h : trapdoorOut bx.1 bx.2 c = y <;> simp [h]
    · rw [← h1]
      refine Finset.sum_congr rfl fun bxc _ => Finset.sum_congr rfl fun bx _ => by
        by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) <;> simp [h]
  have hqI_eq : ∀ (ν : ProbDist (Bool × (Fin k → Bool))) (y' : Fin (k - 1) → Bool),
      qInit_of ν.pmf y' = ((smoothQ ν δ (le_of_lt hδ0) hδ1').map vecInit).pmf y' := by
    intro ν y'
    unfold qInit_of
    rw [hq_eq, hq_eq]
    let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
      { toFun := fun p => vecSnoc hk p.1 p.2
        invFun := fun y => (vecInit y, y ⟨k - 1, by omega⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hk a b) (vecSnoc_last hk a b)
        right_inv := fun y => vecSnoc_init hk y }
    unfold ProbDist.map; dsimp only
    symm
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_eq_single y']
    · simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc, ↓reduceIte]; ring
    · intro y'' _ hne; apply Finset.sum_eq_zero; intro b _; simp [e, vecInit_snoc, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Define `ℓ* ∈ L_k` from `ν_star`
  have hq_pos : ∀ y : Fin k → Bool, 0 < q_of p_star y := fun y => by
    rw [hq_eq ν_star]; exact smoothQ_pos ν_star hδ0 hδ1' y
  have hqI_pos : ∀ y' : Fin (k - 1) → Bool, 0 < qInit_of p_star y' := fun y' => by
    unfold qInit_of; exact add_pos (hq_pos _) (hq_pos _)
  have hq_le_qI : ∀ y : Fin k → Bool, q_of p_star y ≤ qInit_of p_star (vecInit y) := by
    intro y
    unfold qInit_of
    have hsnoc := vecSnoc_init hk y
    cases hy : y ⟨k - 1, by omega⟩
    · have hp := hq_pos (vecSnoc hk (vecInit y) true)
      rw [hy] at hsnoc
      have heq : q_of p_star y = q_of p_star (vecSnoc hk (vecInit y) false) := congrArg (q_of p_star) hsnoc.symm
      linarith
    · have hp := hq_pos (vecSnoc hk (vecInit y) false)
      rw [hy] at hsnoc
      have heq : q_of p_star y = q_of p_star (vecSnoc hk (vecInit y) true) := congrArg (q_of p_star) hsnoc.symm
      linarith
  let ℓ_star : CodeLength k hk :=
    { val := fun y => -log2 (q_of p_star y / qInit_of p_star (vecInit y))
      nonneg := fun y => by
        have hle : q_of p_star y / qInit_of p_star (vecInit y) ≤ 1 :=
          (div_le_one (hqI_pos _)).mpr (hq_le_qI y)
        have hpos : 0 < q_of p_star y / qInit_of p_star (vecInit y) :=
          div_pos (hq_pos y) (hqI_pos _)
        have hlog : Real.log (q_of p_star y / qInit_of p_star (vecInit y)) ≤ 0 :=
          Real.log_nonpos (le_of_lt hpos) hle
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        have : Real.log (q_of p_star y / qInit_of p_star (vecInit y)) / Real.log 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hlog (le_of_lt hlog2)
        linarith
      kraft := fun y' => by
        simp only [neg_neg, vecInit_snoc]
        have hpow : ∀ x : ℝ, 0 < x → (2 : ℝ) ^ (log2 x) = x := by
          intro x hx
          unfold log2
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
          rw [mul_div_cancel₀ _ hlog2, Real.exp_log hx]
        rw [hpow _ (div_pos (hq_pos _) (hqI_pos _)), hpow _ (div_pos (hq_pos _) (hqI_pos _))]
        rw [← add_div]
        have hne : qInit_of p_star y' ≠ 0 := ne_of_gt (hqI_pos y')
        unfold qInit_of
        rw [div_self hne] }
  refine ⟨ℓ_star, fun ν hν => ?_⟩
  -- For any `ν ∈ F_k`, the line `p(t) = (1 - t) p_star + t ν.pmf` stays in `F_set` for `t ∈ [0, 1]`
  have hp_mem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun bx => p_star bx + t * (ν.pmf bx - p_star bx)) ∈ F_set := by
    intro t ht0 ht1
    have heq : ∀ bx, p_star bx + t * (ν.pmf bx - p_star bx) = (1 - t) * p_star bx + t * ν.pmf bx :=
      fun _ => by ring
    refine ⟨fun bx => by
        dsimp only
        rw [heq bx]
        exact add_nonneg (mul_nonneg (by linarith) (hp_star_mem.1 bx)) (mul_nonneg ht0 (ν.nonneg bx)),
      ?_, ?_⟩
    · simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, hp_star_mem.2.1, ν.sum_one]; ring
    · intro σ
      have h1 := hp_star_mem.2.2 σ
      have h2 := hν σ
      unfold flowOut flowIn at h2
      simp_rw [heq]
      have hL : (∑ bx : Bool × (Fin k → Bool),
          if vecTail bx.2 = σ.2 then
            ((1 - t) * p_star bx + t * ν.pmf bx) *
              (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
          else 0) =
          (1 - t) * (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = σ.2 then
              p_star bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0) +
          t * (∑ bx : Bool × (Fin k → Bool),
            if vecTail bx.2 = σ.2 then
              ν.pmf bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = σ.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      have hR : (∑ bx : Bool × (Fin k → Bool),
          if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then (1 - t) * p_star bx + t * ν.pmf bx else 0) =
          (1 - t) * (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p_star bx else 0) +
          t * (∑ bx : Bool × (Fin k → Bool),
            if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then ν.pmf bx else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      rw [hL, hR, h1, h2]
  -- Compute derivative of `g(t) = f_δ(p_star + t (ν.pmf - p_star))` at `t = 0`
  let g : ℝ → ℝ := fun t => f_δ (fun bx => p_star bx + t * (ν.pmf bx - p_star bx))
  have hq_line : ∀ y t, q_of (fun bx => p_star bx + t * (ν.pmf bx - p_star bx)) y =
      q_of p_star y + t * (q_of ν.pmf y - q_of p_star y) := by
    intro y t
    unfold q_of
    have hsum : (∑ bx : Bool × (Fin k → Bool), (p_star bx + t * (ν.pmf bx - p_star bx)) *
        (channelOutDist bx.1 bx.2).pmf y) =
        (∑ bx : Bool × (Fin k → Bool), p_star bx * (channelOutDist bx.1 bx.2).pmf y) +
        t * ((∑ bx : Bool × (Fin k → Bool), ν.pmf bx * (channelOutDist bx.1 bx.2).pmf y) -
             (∑ bx : Bool × (Fin k → Bool), p_star bx * (channelOutDist bx.1 bx.2).pmf y)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun bx _ => by ring
    rw [hsum]; ring
  have hqI_line : ∀ y' t, qInit_of (fun bx => p_star bx + t * (ν.pmf bx - p_star bx)) y' =
      qInit_of p_star y' + t * (qInit_of ν.pmf y' - qInit_of p_star y') := by
    intro y' t; unfold qInit_of; rw [hq_line, hq_line]; ring
  have hd_g : HasDerivAt g
      ((∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * (log2 (q_of p_star y) + 1 / Real.log 2)) -
       (∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') *
         (log2 (qInit_of p_star y') + 1 / Real.log 2)) -
       (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx - p_star bx else 0)) 0 := by
    have hA : HasDerivAt (fun t => ∑ y : Fin k → Bool, negPLogP (q_of (fun bx => p_star bx + t * (ν.pmf bx - p_star bx)) y))
        (∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * (log2 (q_of p_star y) + 1 / Real.log 2)) 0 := by
      refine HasDerivAt.fun_sum fun y _ => ?_
      simpa only [hq_line] using hasDerivAt_negPLogP_line (b := q_of ν.pmf y) (hq_pos y)
    have hB : HasDerivAt (fun t => ∑ y' : Fin (k - 1) → Bool, negPLogP (qInit_of (fun bx => p_star bx + t * (ν.pmf bx - p_star bx)) y'))
        (∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') *
          (log2 (qInit_of p_star y') + 1 / Real.log 2)) 0 := by
      refine HasDerivAt.fun_sum fun y' _ => ?_
      simpa only [hqI_line] using hasDerivAt_negPLogP_line (b := qInit_of ν.pmf y') (hqI_pos y')
    have hC : HasDerivAt (fun t => ∑ bx : Bool × (Fin k → Bool),
        if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx + t * (ν.pmf bx - p_star bx) else 0)
        (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx - p_star bx else 0) 0 := by
      refine HasDerivAt.fun_sum fun bx _ => ?_
      by_cases hne : bx.1 ≠ bx.2 ⟨0, by omega⟩
      · have heq_ite : (fun t : ℝ => if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx + t * (ν.pmf bx - p_star bx) else 0) =
            (fun t : ℝ => p_star bx + t * (ν.pmf bx - p_star bx)) := by
          funext t; exact if_pos hne
        rw [heq_ite, if_pos hne]
        have hd := (hasDerivAt_const (0 : ℝ) (p_star bx)).fun_add
          ((hasDerivAt_id' (0 : ℝ)).mul_const (ν.pmf bx - p_star bx))
        convert hd using 1; ring
      · have heq_ite : (fun t : ℝ => if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx + t * (ν.pmf bx - p_star bx) else 0) =
            (fun _ : ℝ => (0 : ℝ)) := by
          funext t; exact if_neg hne
        rw [heq_ite, if_neg hne]
        exact hasDerivAt_const 0 0
    exact (hA.sub hB).sub hC
  -- Since `g(t) ≤ g(0)` for all `t ∈ (0, 1)`, the derivative at `0` is `≤ 0`!
  have hd_nonpos :
      (∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * (log2 (q_of p_star y) + 1 / Real.log 2)) -
      (∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') *
        (log2 (qInit_of p_star y') + 1 / Real.log 2)) -
      (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx - p_star bx else 0) ≤ 0 := by
    refine deriv_nonpos_of_max_zero hd_g fun t ht_Ioo => ?_
    have h0 : g 0 = f_δ p_star := by unfold g; simp
    rw [h0]
    exact hp_star_max (hp_mem t (le_of_lt ht_Ioo.1) (le_of_lt ht_Ioo.2))
  -- Simplify the derivative: the `1 / Real.log 2` terms vanish because `∑ q_of = 1`!
  have hp_eq : p_star = ν_star.pmf := rfl
  have hsum_q_diff : (∑ y : Fin k → Bool, (q_of ν.pmf y - q_of p_star y)) = 0 := by
    rw [hp_eq]
    simp_rw [hq_eq]
    rw [Finset.sum_sub_distrib, (smoothQ ν δ (le_of_lt hδ0) hδ1').sum_one,
        (smoothQ ν_star δ (le_of_lt hδ0) hδ1').sum_one, sub_self]
  have hsum_qI_diff : (∑ y' : Fin (k - 1) → Bool, (qInit_of ν.pmf y' - qInit_of p_star y')) = 0 := by
    rw [hp_eq]
    simp_rw [hqI_eq]
    rw [Finset.sum_sub_distrib, ((smoothQ ν δ (le_of_lt hδ0) hδ1').map vecInit).sum_one,
        ((smoothQ ν_star δ (le_of_lt hδ0) hδ1').map vecInit).sum_one, sub_self]
  have hderiv_simp :
      (∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * (log2 (q_of p_star y) + 1 / Real.log 2)) -
      (∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') *
        (log2 (qInit_of p_star y') + 1 / Real.log 2)) =
      (∑ y : Fin k → Bool, q_of ν.pmf y * ℓ_star.val y) -
      (∑ y : Fin k → Bool, q_of p_star y * ℓ_star.val y) := by
    have h1 : (∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * (log2 (q_of p_star y) + 1 / Real.log 2)) =
        ∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * log2 (q_of p_star y) := by
      have : ∀ y, -(q_of ν.pmf y - q_of p_star y) * (log2 (q_of p_star y) + 1 / Real.log 2) =
          -(q_of ν.pmf y - q_of p_star y) * log2 (q_of p_star y) -
          (q_of ν.pmf y - q_of p_star y) * (1 / Real.log 2) := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_q_diff, zero_mul, sub_zero]
    have h2 : (∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') *
          (log2 (qInit_of p_star y') + 1 / Real.log 2)) =
        ∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') * log2 (qInit_of p_star y') := by
      have : ∀ y', -(qInit_of ν.pmf y' - qInit_of p_star y') * (log2 (qInit_of p_star y') + 1 / Real.log 2) =
          -(qInit_of ν.pmf y' - qInit_of p_star y') * log2 (qInit_of p_star y') -
          (qInit_of ν.pmf y' - qInit_of p_star y') * (1 / Real.log 2) := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_qI_diff, zero_mul, sub_zero]
    rw [h1, h2]
    -- Group `∑ y : Fin k → Bool` by `vecInit y`
    let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
      { toFun := fun p => vecSnoc hk p.1 p.2
        invFun := fun y => (vecInit y, y ⟨k - 1, by omega⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hk a b) (vecSnoc_last hk a b)
        right_inv := fun y => vecSnoc_init hk y }
    have hR : (∑ y : Fin k → Bool, q_of ν.pmf y * ℓ_star.val y) -
        (∑ y : Fin k → Bool, q_of p_star y * ℓ_star.val y) =
        ∑ y : Fin k → Bool, (q_of ν.pmf y - q_of p_star y) * ℓ_star.val y := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hR]
    have hℓ_split : ∀ y : Fin k → Bool,
        ℓ_star.val y = -log2 (q_of p_star y) + log2 (qInit_of p_star (vecInit y)) := by
      intro y
      change -log2 (q_of p_star y / qInit_of p_star (vecInit y)) = _
      rw [log2_div_pos (hq_pos y) (hqI_pos _)]; ring
    simp_rw [hℓ_split, mul_add, Finset.sum_add_distrib]
    have hA : (∑ y : Fin k → Bool, -(q_of ν.pmf y - q_of p_star y) * log2 (q_of p_star y)) =
        ∑ y : Fin k → Bool, (q_of ν.pmf y - q_of p_star y) * -log2 (q_of p_star y) := by
      refine Finset.sum_congr rfl fun y _ => by ring
    have hB : -(∑ y' : Fin (k - 1) → Bool, -(qInit_of ν.pmf y' - qInit_of p_star y') * log2 (qInit_of p_star y')) =
        ∑ y : Fin k → Bool, (q_of ν.pmf y - q_of p_star y) * log2 (qInit_of p_star (vecInit y)) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc]
      unfold qInit_of; ring
    linarith
  -- Identify `∑ y, q_of p_star y * ℓ_star.val y = H(smoothQ ν_star) - H((smoothQ ν_star).map vecInit)`
  have hf_star_eq : (∑ y : Fin k → Bool, q_of p_star y * ℓ_star.val y) =
      shannonEntropy (smoothQ ν_star δ (le_of_lt hδ0) hδ1') -
      shannonEntropy ((smoothQ ν_star δ (le_of_lt hδ0) hδ1').map vecInit) := by
    have hℓ_split : ∀ y : Fin k → Bool,
        q_of p_star y * ℓ_star.val y =
          negPLogP (q_of p_star y) + q_of p_star y * log2 (qInit_of p_star (vecInit y)) := by
      intro y
      change q_of p_star y * (-log2 (q_of p_star y / qInit_of p_star (vecInit y))) = _
      rw [log2_div_pos (hq_pos y) (hqI_pos _)]
      unfold negPLogP; rw [if_neg (not_le.mpr (hq_pos y))]; ring
    simp_rw [hℓ_split, Finset.sum_add_distrib]
    have h1 : (∑ y : Fin k → Bool, negPLogP (q_of p_star y)) =
        shannonEntropy (smoothQ ν_star δ (le_of_lt hδ0) hδ1') := by
      unfold shannonEntropy; refine Finset.sum_congr rfl fun y _ => by rw [hq_eq ν_star]
    have h2 : (∑ y : Fin k → Bool, q_of p_star y * log2 (qInit_of p_star (vecInit y))) =
        -shannonEntropy ((smoothQ ν_star δ (le_of_lt hδ0) hδ1').map vecInit) := by
      let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
        { toFun := fun p => vecSnoc hk p.1 p.2
          invFun := fun y => (vecInit y, y ⟨k - 1, by omega⟩)
          left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hk a b) (vecSnoc_last hk a b)
          right_inv := fun y => vecSnoc_init hk y }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      unfold shannonEntropy
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc]
      rw [hp_eq, ← hqI_eq ν_star y', ← hp_eq]
      unfold negPLogP; rw [if_neg (not_le.mpr (hqI_pos y'))]
      unfold qInit_of; ring
    rw [h1, h2]; ring
  -- Combine `hd_nonpos`, `hderiv_simp`, `hf_star_eq`, and `condEntropy_smoothQ_le`!
  rw [hderiv_simp, hf_star_eq] at hd_nonpos
  have hmix := condEntropy_smoothQ_le (hk := hk) ν_star (le_of_lt hδ0) hδ1'
  have hM_star : flowObj hk ν_star ≤ M := hM ν_star hν_star_fb
  have hmis_le1 : (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) ≤ 1 := by
    calc _ ≤ ∑ bx : Bool × (Fin k → Bool), ν.pmf bx :=
          Finset.sum_le_sum fun bx _ => by split_ifs; exact le_rfl; exact ν.nonneg bx
      _ = 1 := ν.sum_one
  have hmis_star_nn : 0 ≤ ∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx else 0 :=
    Finset.sum_nonneg fun bx _ => by split_ifs; exact hp_star_mem.1 bx; exact le_rfl
  -- Expand `∑ y, q_of ν.pmf y * ℓ_star.val y ≥ (1 - δ) * ∑ bx, ν.pmf bx * gEll ℓ_star bx.1 bx.2`
  have hq_lb : (1 - δ) * (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ_star bx.1 bx.2) ≤
      ∑ y : Fin k → Bool, q_of ν.pmf y * ℓ_star.val y := by
    unfold q_of
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hU_nn : 0 ≤ ∑ y : Fin k → Bool,
        δ * (ProbDist.uniform : ProbDist (Fin k → Bool)).pmf y * ℓ_star.val y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (le_of_lt hδ0) (ProbDist.uniform.nonneg y)) (ℓ_star.nonneg y)
    have hrew : (∑ y : Fin k → Bool,
        (1 - δ) * (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * (channelOutDist bx.1 bx.2).pmf y) * ℓ_star.val y) =
        (1 - δ) * (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ_star bx.1 bx.2) := by
      unfold gEll
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bx _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  -- Put everything together!
  have hmis_diff : (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx - p_star bx else 0) =
      (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) -
      (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
  rw [hmis_diff] at hd_nonpos
  unfold flowObj at hM_star
  have h1mδ : 0 < 1 - δ := by linarith
  have hkey : (1 - δ) * (∑ bx : Bool × (Fin k → Bool),
      ν.pmf bx * (gEll ℓ_star bx.1 bx.2 - (if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (1 : ℝ) else 0))) ≤
      (1 - δ) * M + (2 * δ + binaryEntropy δ) := by
    have hsplit : (∑ bx : Bool × (Fin k → Bool),
        ν.pmf bx * (gEll ℓ_star bx.1 bx.2 - (if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (1 : ℝ) else 0))) =
        (∑ bx : Bool × (Fin k → Bool), ν.pmf bx * gEll ℓ_star bx.1 bx.2) -
        (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
    rw [hsplit]
    have hM_mul : (1 - δ) * (shannonEntropy (Q_nu ν_star) - shannonEntropy ((Q_nu ν_star).map vecInit)) -
        (1 - δ) * (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx else 0) ≤
        (1 - δ) * M := by
      have := mul_le_mul_of_nonneg_left hM_star (le_of_lt h1mδ)
      linarith
    have hδ_mis : 0 ≤ δ * (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p_star bx else 0) :=
      mul_nonneg (le_of_lt hδ0) hmis_star_nn
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hkey (le_of_lt h1mδ)
  have hne : 1 - δ ≠ 0 := ne_of_gt h1mδ
  calc _ ≤ ((1 - δ) * M + (2 * δ + binaryEntropy δ)) / (1 - δ) := by
        rwa [mul_div_cancel_left₀ _ hne] at hdiv
    _ = M + (2 * δ + binaryEntropy δ) / (1 - δ) := by field_simp [hne]

/-! ### 5. Lemma 4 (`lem:duality`) and Theorem 1(a) (`thm:convergence`) -/

/-- **Lemma 4 (part 1, `eq:rhok_max`):**
`ρ_k^* = sup_{ν ∈ F_k} [H_ν(Y_k | Y_1^{k-1}) - Pr_ν(B ≠ X_1)]`, and the maximum is attained. -/
theorem lemma_duality_max {k : ℕ} (hk : 2 ≤ k) :
    ∃ ν_opt : ProbDist (Bool × (Fin k → Bool)), IsFlowBalanced (by omega) ν_opt ∧
      rho_k_star k (by omega) = flowObj (by omega) ν_opt ∧
      ∀ ν : ProbDist (Bool × (Fin k → Bool)), IsFlowBalanced (by omega) ν →
        flowObj (by omega) ν ≤ flowObj (by omega) ν_opt := by
  have hk1 : 1 ≤ k := by omega
  -- First show `flowObj` attains its maximum `M` on the compact nonempty set `F_k`
  let F_set : Set (Bool × (Fin k → Bool) → ℝ) :=
    { p | (∀ bx, 0 ≤ p bx) ∧ (∑ bx, p bx = 1) ∧
      ∀ σ : Bool × (Fin (k - 1) → Bool),
        (∑ bx : Bool × (Fin k → Bool),
          if vecTail bx.2 = σ.2 then
            p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                      (if bx.1 = σ.1 then (1 : ℝ) else 0)
                    else (1 / 2 : ℝ))
          else 0) =
        (∑ bx : Bool × (Fin k → Bool),
          if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) }
  have hF_compact : IsCompact F_set := by
    have hsub : F_set ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
      intro p ⟨hnn, hsum, _⟩ bx _
      exact ⟨hnn bx, le_trans (Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ bx)) (le_of_eq hsum)⟩
    have hclosed : IsClosed F_set := by
      have h1 : IsClosed { p : Bool × (Fin k → Bool) → ℝ | ∀ bx, 0 ≤ p bx } := by
        have heq : { p : Bool × (Fin k → Bool) → ℝ | ∀ bx, 0 ≤ p bx } =
            ⋂ bx : Bool × (Fin k → Bool), { p | 0 ≤ p bx } := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun bx => isClosed_le continuous_const (continuous_apply bx)
      have h2 : IsClosed { p : Bool × (Fin k → Bool) → ℝ | ∑ bx, p bx = 1 } :=
        isClosed_eq (continuous_finset_sum_local _ fun bx _ => continuous_apply bx) continuous_const
      have h3 : IsClosed { p : Bool × (Fin k → Bool) → ℝ |
          ∀ σ : Bool × (Fin (k - 1) → Bool),
            (∑ bx : Bool × (Fin k → Bool),
              if vecTail bx.2 = σ.2 then
                p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                          (if bx.1 = σ.1 then (1 : ℝ) else 0)
                        else (1 / 2 : ℝ))
              else 0) =
            (∑ bx : Bool × (Fin k → Bool),
              if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) } := by
        have heq : { p : Bool × (Fin k → Bool) → ℝ |
            ∀ σ : Bool × (Fin (k - 1) → Bool),
              (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                            (if bx.1 = σ.1 then (1 : ℝ) else 0)
                          else (1 / 2 : ℝ))
                else 0) =
              (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) } =
            ⋂ σ : Bool × (Fin (k - 1) → Bool), { p |
              (∑ bx : Bool × (Fin k → Bool),
                if vecTail bx.2 = σ.2 then
                  p bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then
                            (if bx.1 = σ.1 then (1 : ℝ) else 0)
                          else (1 / 2 : ℝ))
                else 0) =
              (∑ bx : Bool × (Fin k → Bool),
                if bx.1 = σ.1 ∧ vecInit bx.2 = σ.2 then p bx else 0) } := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun σ =>
          isClosed_eq
            (continuous_finset_sum_local _ fun bx _ => by
              by_cases h : vecTail bx.2 = σ.2
              · simp only [h, ↓reduceIte]; exact (continuous_apply bx).mul continuous_const
              · simp only [h, ↓reduceIte]; exact continuous_const)
            (continuous_finset_sum_local _ fun bx _ => by
              by_cases h : bx.1 = σ.1 ∧ vecInit bx.2 = σ.2
              · simp only [h, ↓reduceIte]; exact continuous_apply bx
              · simp only [h, ↓reduceIte]; exact continuous_const)
      exact h1.inter (h2.inter h3)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hF_nonempty : F_set.Nonempty :=
    ⟨(allZeroBlockDist k).pmf, (allZeroBlockDist k).nonneg, (allZeroBlockDist k).sum_one,
      allZeroBlockDist_flowBalanced hk1⟩
  let q_of : (Bool × (Fin k → Bool) → ℝ) → (Fin k → Bool) → ℝ := fun p y =>
    ∑ bx : Bool × (Fin k → Bool), p bx * (channelOutDist bx.1 bx.2).pmf y
  let qInit_of : (Bool × (Fin k → Bool) → ℝ) → (Fin (k - 1) → Bool) → ℝ := fun p y' =>
    q_of p (vecSnoc hk1 y' false) + q_of p (vecSnoc hk1 y' true)
  let f0 : (Bool × (Fin k → Bool) → ℝ) → ℝ := fun p =>
    (∑ y : Fin k → Bool, negPLogP (q_of p y)) -
    (∑ y' : Fin (k - 1) → Bool, negPLogP (qInit_of p y')) -
    (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then p bx else 0)
  have hcont_negPLogP : Continuous negPLogP := by
    have heq : negPLogP = fun x => if x ≤ 0 then 0 else -(x * Real.log x) / Real.log 2 := by
      funext x; unfold negPLogP log2; split_ifs <;> ring
    rw [heq]
    exact Continuous.if_le continuous_const ((Real.continuous_mul_log.neg).div_const (Real.log 2))
      continuous_id continuous_const (fun x hx => by simp [hx])
  have hf0_cont : Continuous f0 := by
    have hq_cont : ∀ y, Continuous (fun p => q_of p y) := fun y =>
      continuous_finset_sum_local _ fun bx _ => (continuous_apply bx).mul continuous_const
    refine ((continuous_finset_sum_local _ fun y _ => hcont_negPLogP.comp (hq_cont y)).sub
      (continuous_finset_sum_local _ fun y' _ => hcont_negPLogP.comp ((hq_cont _).add (hq_cont _)))).sub ?_
    exact continuous_finset_sum_local _ fun bx _ => by
      split_ifs <;> [exact continuous_apply bx; exact continuous_const]
  obtain ⟨p_opt, hp_opt_mem, hp_opt_max⟩ := hF_compact.exists_isMaxOn hF_nonempty hf0_cont.continuousOn
  let ν_opt : ProbDist (Bool × (Fin k → Bool)) := ⟨p_opt, hp_opt_mem.1, hp_opt_mem.2.1⟩
  have hν_opt_fb : IsFlowBalanced hk1 ν_opt := hp_opt_mem.2.2
  have hf0_eq : ∀ ν : ProbDist (Bool × (Fin k → Bool)), f0 ν.pmf = flowObj hk1 ν := by
    intro ν
    have hq : ∀ y, q_of ν.pmf y = (Q_nu ν).pmf y := by
      intro y; classical
      unfold q_of Q_nu channelJointDistB channelOutDist ProbDist.snd ProbDist.map ProbDist.prod
      dsimp only
      symm
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single bx]
      · simp
      · intro bx' _ hne; simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hqI : ∀ y', qInit_of ν.pmf y' = ((Q_nu ν).map vecInit).pmf y' := by
      intro y'; classical
      unfold qInit_of; rw [hq, hq]
      let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
        { toFun := fun p => vecSnoc hk1 p.1 p.2
          invFun := fun y => (vecInit y, y ⟨k - 1, by omega⟩)
          left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hk1 a b) (vecSnoc_last hk1 a b)
          right_inv := fun y => vecSnoc_init hk1 y }
      unfold ProbDist.map; dsimp only
      symm
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_eq_single y']
      · simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc, ↓reduceIte]; ring
      · intro y'' _ hne; apply Finset.sum_eq_zero; intro b _; simp [e, vecInit_snoc, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    unfold f0 flowObj shannonEntropy
    simp_rw [hq, hqI]
  have hmax : ∀ ν : ProbDist (Bool × (Fin k → Bool)), IsFlowBalanced hk1 ν →
      flowObj hk1 ν ≤ flowObj hk1 ν_opt := by
    intro ν hν
    rw [← hf0_eq ν, ← hf0_eq ν_opt]
    exact hp_opt_max ⟨ν.nonneg, ν.sum_one, hν⟩
  refine ⟨ν_opt, hν_opt_fb, ?_, hmax⟩
  apply le_antisymm
  · -- Upper bound `rho_k_star ≤ flowObj ν_opt` via `exists_dual_codeLength_smooth` + `lp_strong_duality_fixed_ell`
    apply le_of_forall_pos_le_add
    intro ε hε
    -- Choose `δ ∈ (0, 1/2)` small enough so `(2 * δ + binaryEntropy δ) / (1 - δ) ≤ ε / 2`
    have hcont_err : ContinuousAt (fun δ : ℝ => (2 * δ + binaryEntropy δ) / (1 - δ)) 0 := by
      have hbin : ContinuousAt binaryEntropy 0 := by
        unfold binaryEntropy
        exact hcont_negPLogP.continuousAt.add (hcont_negPLogP.continuousAt.comp (continuous_const.sub continuous_id).continuousAt)
      exact ((continuous_const.mul continuous_id).continuousAt.add hbin).div
        (continuous_const.sub continuous_id).continuousAt (by norm_num)
    have herr0 : ((2 * (0 : ℝ) + binaryEntropy 0) / (1 - 0)) = 0 := by
      simp [binaryEntropy, negPLogP, log2]
    have hev : ∀ᶠ δ in nhds (0 : ℝ), (2 * δ + binaryEntropy δ) / (1 - δ) < ε / 2 :=
      hcont_err.eventually (Iio_mem_nhds (by dsimp only; rw [herr0]; linarith))
    obtain ⟨δ, hδ_err, hδ_Ioo⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    obtain ⟨ℓ, hℓ⟩ := exists_dual_codeLength_smooth hk1 (flowObj hk1 ν_opt) hmax hδ_Ioo.1 hδ_Ioo.2
    obtain ⟨h, hh⟩ := lp_strong_duality_fixed_ell hk1 ℓ
      (flowObj hk1 ν_opt + (2 * δ + binaryEntropy δ) / (1 - δ)) hℓ (ε / 2) (by linarith)
    have hbd : BddBelow { r : ℝ | ∃ (ℓ' : CodeLength k hk1) (h' : Bool × (Fin (k - 1) → Bool) → ℝ),
        r = rho_k ℓ' h' } := by
      refine ⟨0, ?_⟩; rintro r ⟨ℓ', h', rfl⟩; exact rho_k_nonneg ℓ' h'
    have hle : rho_k_star k hk1 ≤ rho_k ℓ h := csInf_le hbd ⟨ℓ, h, rfl⟩
    linarith
  · -- Lower bound `flowObj ν_opt ≤ rho_k_star` via `flowObj_le_rho_k`
    unfold rho_k_star
    apply le_csInf
    · let ℓ₀ : CodeLength k hk1 := ⟨fun _ => 1, fun _ => by norm_num, fun _ => by norm_num⟩
      exact ⟨rho_k ℓ₀ (fun _ => 0), ℓ₀, (fun _ => 0), rfl⟩
    · rintro r ⟨ℓ, h, rfl⟩
      exact flowObj_le_rho_k hk1 ν_opt hν_opt_fb ℓ h

/-- **Lemma 4 (part 2):** Every `ν ∈ F_k` satisfies `Y_1^{k-1} ≃_d Y_2^k`,
`Pr_ν(S_{t-1} ≠ X_t) = Pr_ν(B ≠ X_1)` for all `t`, and `flowObj ν ≤ F(ν) / k`. -/
theorem lemma_duality_flow_le_F {k : ℕ} (hk : 2 ≤ k)
    (ν : ProbDist (Bool × (Fin k → Bool))) (hν : IsFlowBalanced (by omega) ν) :
    (Q_nu ν).map vecInit = (Q_nu ν).map vecTail ∧
    d_nu ν = (k : ℝ) * (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) ∧
    flowObj (by omega) ν ≤ F_block ν / (k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  classical
  -- Step 1: `(B, X_1^{k-1}) ≃_d (S_1, X_2^k)` implies `(Y_1^{k-1}) ≃_d (Y_2^k)` because
  -- `Y_1^{k-1} = trapdoorOut B (vecInit X) (vecInit C)` and `Y_2^k = trapdoorOut S_1 (vecTail X) (vecTail C)`!
  have hY_shift : (Q_nu ν).map vecInit = (Q_nu ν).map vecTail := by
    apply probDist_ext; intro y'
    -- Express both sides in terms of `flowIn ν σ` and `flowOut hk1 ν σ`!
    have hL : ((Q_nu ν).map vecInit).pmf y' =
        ∑ σ : Bool × (Fin (k - 1) → Bool), flowIn ν σ * (channelOutDist σ.1 σ.2).pmf y' := by
      unfold ProbDist.map Q_nu channelJointDistB ProbDist.snd ProbDist.prod flowIn channelOutDist
      dsimp only
      simp_rw [Finset.sum_mul]
      -- Both sides equal `∑ bx, ∑ c : Fin k → Bool, if vecInit (trapdoorOut bx.1 bx.2 c) = y' then ν(bx) * 2^{-k} else 0`
      have hLHS : (∑ y : Fin k → Bool,
          if vecInit y = y' then
            ∑ bx : Bool × (Fin k → Bool),
              ∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
                if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                  ν.pmf bxc.1 * (coinDist k).pmf bxc.2
                else 0
          else 0) =
          ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
            ∑ c : Fin k → Bool, if vecInit (trapdoorOut bx.1 bx.2 c) = y' then (coinDist k).pmf c else 0 := by
        trans (∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
            if vecInit (trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = y' then
              ν.pmf bxc.1 * (coinDist k).pmf bxc.2
            else 0)
        · trans (∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
              ∑ y : Fin k → Bool,
                if vecInit y = y' then
                  ∑ bx : Bool × (Fin k → Bool),
                    if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                      ν.pmf bxc.1 * (coinDist k).pmf bxc.2
                    else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : vecInit y = y'
            · simp only [hy, ↓reduceIte]; rw [Finset.sum_comm]
            · simp [hy]
          · refine Finset.sum_congr rfl fun bxc _ => ?_
            rw [Finset.sum_eq_single (trapdoorOut bxc.1.1 bxc.1.2 bxc.2)]
            · by_cases hy : vecInit (trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = y'
              · simp only [hy, ↓reduceIte]
                rw [Finset.sum_eq_single bxc.1]
                · simp
                · intro bx _ hne; simp [Ne.symm hne]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · simp [hy]
            · intro y _ hne
              by_cases hy : vecInit y = y'
              · simp only [hy, ↓reduceIte]
                apply Finset.sum_eq_zero; intro bx _; simp [Ne.symm hne]
              · simp [hy]
            · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      trans (∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
          ∑ c : Fin k → Bool, if vecInit (trapdoorOut bx.1 bx.2 c) = y' then (coinDist k).pmf c else 0)
      · rw [← hLHS]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases hy : vecInit y = y'
          · simp only [hy, ↓reduceIte]
            refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun bxc _ => by
              by_cases hb : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) <;> simp [hb]
          · simp [hy]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_eq_single (bx.1, vecInit bx.2)]
        · simp only [↓reduceIte]
          congr 1
          have hinit_out : ∀ c : Fin k → Bool,
              vecInit (trapdoorOut bx.1 bx.2 c) = trapdoorOut bx.1 (vecInit bx.2) (vecInit c) := by
            intro c
            have hst : ∀ t : Fin (k - 1 + 1),
                stateAt bx.1 bx.2 c ⟨t.1, by omega⟩ = stateAt bx.1 (vecInit bx.2) (vecInit c) t := by
              intro t
              induction t using Fin.induction with
              | zero => rfl
              | succ i ih =>
                have h1 : (⟨i.succ.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).succ := rfl
                rw [h1, stateAt_succ, stateAt_succ]
                have hcast : (⟨i.1, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
                rw [hcast, ih]; rfl
            funext i
            unfold vecInit trapdoorOut
            have hcast : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le k 1)⟩ : Fin k).castSucc =
                ⟨i.castSucc.1, by omega⟩ := rfl
            rw [hcast, hst i.castSucc]; rfl
          simp_rw [hinit_out]
          let e : (Fin (k - 1) → Bool) × Bool ≃ (Fin k → Bool) :=
            { toFun := fun p => vecSnoc hk1 p.1 p.2
              invFun := fun c => (vecInit c, c ⟨k - 1, by omega⟩)
              left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hk1 a b) (vecSnoc_last hk1 a b)
              right_inv := fun c => vecSnoc_init hk1 c }
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c' _ => ?_
          simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc, coinDist_pmf]
          have hpow : ((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ (k - 1))⁻¹ := by
            have hk_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
              ring
            rw [hk_eq]
            have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
            field_simp [hne]; ring
          by_cases ht : trapdoorOut bx.1 (vecInit bx.2) c' = y' <;> simp [ht, hpow]
        · intro σ _ hne
          have hnot : ¬ (bx.1 = σ.1 ∧ vecInit bx.2 = σ.2) := fun ⟨h1, h2⟩ =>
            hne (Prod.ext h1.symm h2.symm)
          simp [hnot]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    have hR : ((Q_nu ν).map vecTail).pmf y' =
        ∑ σ : Bool × (Fin (k - 1) → Bool), flowOut hk1 ν σ * (channelOutDist σ.1 σ.2).pmf y' := by
      unfold ProbDist.map Q_nu channelJointDistB ProbDist.snd ProbDist.prod flowOut channelOutDist
      dsimp only
      simp_rw [Finset.sum_mul]
      -- Both sides equal `∑ bx, ν(bx) * ∑ c, if vecTail (trapdoorOut bx.1 bx.2 c) = y' then 2^{-k} else 0`
      have hLHS : (∑ y : Fin k → Bool,
          if vecTail y = y' then
            ∑ bx : Bool × (Fin k → Bool),
              ∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
                if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                  ν.pmf bxc.1 * (coinDist k).pmf bxc.2
                else 0
          else 0) =
          ∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
            ∑ c : Fin k → Bool, if vecTail (trapdoorOut bx.1 bx.2 c) = y' then (coinDist k).pmf c else 0 := by
        trans (∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
            if vecTail (trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = y' then
              ν.pmf bxc.1 * (coinDist k).pmf bxc.2
            else 0)
        · trans (∑ bxc : (Bool × (Fin k → Bool)) × (Fin k → Bool),
              ∑ y : Fin k → Bool,
                if vecTail y = y' then
                  ∑ bx : Bool × (Fin k → Bool),
                    if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                      ν.pmf bxc.1 * (coinDist k).pmf bxc.2
                    else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : vecTail y = y'
            · simp only [hy, ↓reduceIte]; rw [Finset.sum_comm]
            · simp [hy]
          · refine Finset.sum_congr rfl fun bxc _ => ?_
            rw [Finset.sum_eq_single (trapdoorOut bxc.1.1 bxc.1.2 bxc.2)]
            · by_cases hy : vecTail (trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = y'
              · simp only [hy, ↓reduceIte]
                rw [Finset.sum_eq_single bxc.1]
                · simp
                · intro bx _ hne; simp [Ne.symm hne]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · simp [hy]
            · intro y _ hne
              by_cases hy : vecTail y = y'
              · simp only [hy, ↓reduceIte]
                apply Finset.sum_eq_zero; intro bx _; simp [Ne.symm hne]
              · simp [hy]
            · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      trans (∑ bx : Bool × (Fin k → Bool), ν.pmf bx *
          ∑ c : Fin k → Bool, if vecTail (trapdoorOut bx.1 bx.2 c) = y' then (coinDist k).pmf c else 0)
      · rw [← hLHS]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases hy : vecTail y = y'
          · simp only [hy, ↓reduceIte]
            refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun bxc _ => by
              by_cases hb : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) <;> simp [hb]
          · simp [hy]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (vecTail bx.2)]
        · simp only [↓reduceIte, Fintype.sum_bool]
          -- Split `c : Fin k → Bool` into `(c 0, vecTail c)`!
          let e : Bool × (Fin (k - 1) → Bool) ≃ (Fin k → Bool) :=
            { toFun := fun ⟨c0, c'⟩ i => if h : i.1 = 0 then c0 else c' ⟨i.1 - 1, by omega⟩
              invFun := fun c => (c ⟨0, by omega⟩, vecTail c)
              left_inv := fun ⟨c0, c'⟩ => by
                apply Prod.ext
                · simp
                · funext i; simp [vecTail]
              right_inv := fun c => by
                funext i
                by_cases h : i.1 = 0
                · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
                · simp only [h, ↓reduceDIte, vecTail]; congr 1; exact Fin.ext (by simp; omega) }
          have htail_out : ∀ c : Fin k → Bool,
              vecTail (trapdoorOut bx.1 bx.2 c) =
                trapdoorOut ((trapdoorStep bx.1 (bx.2 ⟨0, by omega⟩) (c ⟨0, by omega⟩)).2)
                  (vecTail bx.2) (vecTail c) := by
            intro c
            have h1 := trapdoorOut_slice bx.1 bx.2 c 1 (by omega : 1 + (k - 1) ≤ k)
            have hst1 : stateAt bx.1 bx.2 c ⟨1, by omega⟩ =
                (trapdoorStep bx.1 (bx.2 ⟨0, by omega⟩) (c ⟨0, by omega⟩)).2 := by
              have h1eq : (⟨1, by omega⟩ : Fin (k + 1)) = (⟨0, by omega⟩ : Fin k).succ := rfl
              have h0eq : (⟨0, by omega⟩ : Fin k).castSucc = 0 := Fin.ext rfl
              rw [h1eq, stateAt_succ, h0eq, stateAt_zero]
            have hvs : ∀ v : Fin k → Bool, vecSlice v 1 (by omega : 1 + (k - 1) ≤ k) = vecTail v := by
              intro v; funext i; unfold vecSlice vecTail; congr 1; exact Fin.ext (by simp; omega)
            rw [hvs, hvs, hvs, hst1] at h1
            exact h1
          simp_rw [htail_out]
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, coinDist_pmf]
          have hpow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          have hsum_c : ∀ s : Bool,
              (∑ c' : Fin (k - 1) → Bool,
                if trapdoorOut s (vecTail bx.2) c' = y' then (1 / 2 : ℝ) ^ k else 0) =
              (1 / 2 : ℝ) * ∑ c' : Fin (k - 1) → Bool,
                if trapdoorOut s (vecTail bx.2) c' = y' then (1 / 2 : ℝ) ^ (k - 1) else 0 := by
            intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => by
              split_ifs <;> [exact hpow; ring]
          have htail_e : ∀ (c0 : Bool) (c' : Fin (k - 1) → Bool),
              vecTail (fun i : Fin k => if h : i.1 = 0 then c0 else c' ⟨i.1 - 1, by omega⟩) = c' := by
            intro c0 c'; funext i; simp [vecTail]
          simp only [↓reduceDIte]
          simp_rw [htail_e, hsum_c]
          cases hb : bx.1 <;> cases hx0 : bx.2 ⟨0, by omega⟩ <;>
            (simp only [trapdoorStep, ProbDist.map, coinDist_pmf, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring)
        · intro x' _ hne; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hL, hR]
    refine Finset.sum_congr rfl fun σ _ => by rw [hν σ]
  -- Step 2: `d_nu ν = k * Pr_ν(B ≠ X_1)` by showing `Pr_ν(S_t ≠ X_t) = Pr_ν(S_{t+1} ≠ X_{t+1})` for `t < k - 1`
  have hd_eq : d_nu ν = (k : ℝ) *
      (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) := by
    -- Express `Pr_ν(S_t ≠ X_t)` for `t : Fin k` using `belief`
    let mis : Fin k → ℝ := fun t =>
      ∑ bx : Bool × (Fin k → Bool), ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|
    have hd_sum : d_nu ν = ∑ t : Fin k, mis t := by
      unfold d_nu mis; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    -- Show `mis ⟨t + 1, _⟩ = mis ⟨t, _⟩` for all `t < k - 1` using flow balance!
    have hmis_shift : ∀ t : Fin (k - 1),
        mis ⟨t.1 + 1, by omega⟩ = mis ⟨t.1, by omega⟩ := by
      intro t
      -- Rewrite `mis ⟨t.1, _⟩` in terms of `flowIn ν σ` and `mis ⟨t.1 + 1, _⟩` in terms of `flowOut hk1 ν σ`!
      have hA : mis ⟨t.1, by omega⟩ =
          ∑ σ : Bool × (Fin (k - 1) → Bool), flowIn ν σ *
            |boolToReal (σ.2 t) - belief σ.1 σ.2 t.castSucc| := by
        unfold mis flowIn
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_eq_single (bx.1, vecInit bx.2)]
        · simp only [↓reduceIte]
          congr 2
          have hbel : ∀ j : Fin (k - 1 + 1), belief bx.1 bx.2 ⟨j.1, by omega⟩ = belief bx.1 (vecInit bx.2) j := by
            intro j
            induction j using Fin.induction with
            | zero => rfl
            | succ i ih =>
              have h1 : (⟨i.succ.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).succ := rfl
              rw [h1, belief_succ, belief_succ]
              have hcast : (⟨i.1, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
              rw [hcast, ih]; rfl
          congr 1; exact hbel t.castSucc
        · intro σ _ hne
          have hnot : ¬ (bx.1 = σ.1 ∧ vecInit bx.2 = σ.2) := fun ⟨h1, h2⟩ =>
            hne (Prod.ext h1.symm h2.symm)
          simp [hnot]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hB : mis ⟨t.1 + 1, by omega⟩ =
          ∑ σ : Bool × (Fin (k - 1) → Bool), flowOut hk1 ν σ *
            |boolToReal (σ.2 t) - belief σ.1 σ.2 t.castSucc| := by
        unfold mis flowOut
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (vecTail bx.2)]
        · simp only [↓reduceIte, Fintype.sum_bool]
          -- Show `|x_{t+1} - belief bx.1 bx.2 (t+1)| = E_{S_1}[|x_{t+1} - belief S_1 (vecTail bx.2) t|]`!
          have hbel_step : ∀ j : Fin (k - 1 + 1),
              belief bx.1 bx.2 ⟨j.1 + 1, by omega⟩ =
                if bx.1 = bx.2 ⟨0, by omega⟩ then belief bx.1 (vecTail bx.2) j
                else (1 / 2 : ℝ) * belief false (vecTail bx.2) j + (1 / 2 : ℝ) * belief true (vecTail bx.2) j := by
            intro j
            induction j using Fin.induction with
            | zero =>
              have h1 : (⟨(0 : Fin (k - 1 + 1)).1 + 1, by omega⟩ : Fin (k + 1)) = (⟨0, by omega⟩ : Fin k).succ := rfl
              have h0 : (⟨0, by omega⟩ : Fin k).castSucc = 0 := rfl
              rw [h1, belief_succ, h0, belief_zero, belief_zero, belief_zero, belief_zero]
              cases bx.1 <;> cases bx.2 ⟨0, by omega⟩ <;> simp <;> ring
            | succ i ih =>
              have h1 : (⟨i.succ.1 + 1, by omega⟩ : Fin (k + 1)) = (⟨i.1 + 1, by omega⟩ : Fin k).succ := rfl
              rw [h1, belief_succ]
              have hcast : (⟨i.1 + 1, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.1 + 1, by omega⟩ := rfl
              rw [hcast, ih]
              split_ifs
              · rw [belief_succ]; rfl
              · rw [belief_succ, belief_succ]; unfold vecTail; ring
          have hcast_t : (⟨t.1 + 1, by omega⟩ : Fin k).castSucc = ⟨t.castSucc.1 + 1, by omega⟩ := rfl
          rw [hcast_t, hbel_step t.castSucc]
          have hβF := belief_mem_Icc false (vecTail bx.2) t.castSucc
          have hβT := belief_mem_Icc true (vecTail bx.2) t.castSucc
          by_cases heq : bx.1 = bx.2 ⟨0, by omega⟩
          · rw [if_pos heq, if_pos heq]
            cases hb : bx.1 <;> rw [hb] at heq <;> simp [← heq, vecTail] <;> ring
          · rw [if_neg heq]
            simp only [if_neg heq]
            have hx_eq : bx.2 ⟨t.1 + 1, by omega⟩ = vecTail bx.2 t := rfl
            rw [hx_eq]
            cases vecTail bx.2 t
            · simp only [boolToReal_false, zero_sub, abs_neg]
              rw [abs_of_nonneg (by linarith [hβF.1, hβT.1]),
                  abs_of_nonneg hβF.1, abs_of_nonneg hβT.1]
              ring
            · simp only [boolToReal_true]
              rw [abs_of_nonneg (by linarith [hβF.2, hβT.2]),
                  abs_of_nonneg (sub_nonneg.mpr hβF.2), abs_of_nonneg (sub_nonneg.mpr hβT.2)]
              ring
        · intro x' _ hne; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hA, hB]
      refine Finset.sum_congr rfl fun σ _ => by rw [hν σ]
    have hmis_const : ∀ t : Fin k, mis t = mis ⟨0, by omega⟩ := by
      intro ⟨t, ht⟩
      induction t with
      | zero => rfl
      | succ i ih =>
        rw [hmis_shift ⟨i, by omega⟩, ih (by omega)]
    have hmis0 : mis ⟨0, by omega⟩ =
        ∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0 := by
      unfold mis
      refine Finset.sum_congr rfl fun bx _ => ?_
      have h0 : (⟨0, by omega⟩ : Fin k).castSucc = 0 := rfl
      rw [h0, belief_zero]
      cases bx.1 <;> cases bx.2 ⟨0, by omega⟩ <;> simp
    rw [hd_sum]
    simp_rw [hmis_const, hmis0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 3: `H(Q_ν) ≥ k * H_ν(Y_k | Y_1^{k-1})` using `Y_1^{k-1} ≃_d Y_2^k` and strong subadditivity!
  have hH_ge : ((k : ℝ) * (shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit))) ≤
      shannonEntropy (Q_nu ν) := by
    -- By induction on `m ≤ k`, `H(Y_1^m) ≥ m * H_ν(Y_k | Y_1^{k-1})`!
    -- For each `t ∈ {0, ..., k - 1}`, `H(Y_1^{t+1}) - H(Y_1^t) = H(Y_{t+1} | Y_1^t) = H(Y_k | Y_{k-t}^{k-1}) ≥ H(Y_k | Y_1^{k-1})`!
    -- First show shift invariance of all contiguous slices of `Q_nu ν`:
    have hslice_shift : ∀ (m u : ℕ) (hu : u + 1 + m ≤ k),
        (Q_nu ν).map (fun y => vecSlice y (u + 1) hu) =
          (Q_nu ν).map (fun y => vecSlice y u (by omega)) := by
      intro m u hu
      have h1 : (fun y : Fin k → Bool => vecSlice y (u + 1) hu) =
          (fun y' : Fin (k - 1) → Bool => vecSlice y' u (by omega)) ∘ vecTail := by
        funext y i; unfold vecSlice vecTail; congr 1; apply Fin.ext; dsimp only; omega
      have h2 : (fun y : Fin k → Bool => vecSlice y u (by omega : u + m ≤ k)) =
          (fun y' : Fin (k - 1) → Bool => vecSlice y' u (by omega : u + m ≤ k - 1)) ∘ vecInit := by
        funext y i; unfold vecSlice vecInit; rfl
      rw [h1, h2, ← map_comp_eq, ← map_comp_eq, hY_shift]
    have hslice_eq_end : ∀ (m : ℕ) (hm : m ≤ k),
        (Q_nu ν).map (fun y => vecPrefix y hm) =
          (Q_nu ν).map (fun y => vecSlice y (k - m) (by omega)) := by
      intro m hm
      -- Induct on `d ≤ k - m`: `vecSlice y 0 = vecSlice y d`
      have hshift : ∀ (d : ℕ) (hd : d + m ≤ k),
          (Q_nu ν).map (fun y => vecSlice y 0 (by omega)) =
            (Q_nu ν).map (fun y => vecSlice y d hd) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          rw [ih (by omega), ← hslice_shift m d hd]
      have h0 : (fun y : Fin k → Bool => vecPrefix y hm) =
          (fun y : Fin k → Bool => vecSlice y 0 (by omega)) := by
        funext y i; unfold vecPrefix vecSlice; simp
      rw [h0]
      exact hshift (k - m) (by omega)
    -- Step bound: for each `t < k`, `H(Y_1^{t+1}) - H(Y_1^t) ≥ H(Y_1^k) - H(Y_1^{k-1})`
    have hstep_ge : ∀ (t : ℕ) (ht : t < k),
        shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit) ≤
          shannonEntropy ((Q_nu ν).map (fun y => vecPrefix y (by omega : t + 1 ≤ k))) -
          shannonEntropy ((Q_nu ν).map (fun y => vecPrefix y (by omega : t ≤ k))) := by
      intro t ht
      rw [hslice_eq_end (t + 1) (by omega), hslice_eq_end t (by omega)]
      -- Use `condMutualInfo_nonneg` for `A = Y_0^{k-t-2}`, `B = Y_{k-1}`, `C = Y_{k-t-1}^{k-2}`!
      let a_len := k - (t + 1)
      let P3 : ProbDist ((Fin a_len → Bool) × Bool × (Fin t → Bool)) :=
        (Q_nu ν).map (fun y =>
          (vecPrefix y (by omega : a_len ≤ k),
           y ⟨k - 1, by omega⟩,
           vecSlice y a_len (by omega : a_len + t ≤ k)))
      have hcmi := condMutualInfo_nonneg P3
      unfold condMutualInfo at hcmi
      -- Identify the 4 terms of `P3`:
      -- `P3` ↔ `Y_0^{k-1} = Q_nu ν`
      -- `P3.(1, 2.2)` ↔ `Y_0^{k-2} = (Q_nu ν).map vecInit`
      -- `P3.(2.1, 2.2)` ↔ `Y_{k-(t+1)}^{k-1} = vecSlice y (k - (t + 1))`
      -- `P3.2.2` ↔ `Y_{k-(t+1)}^{k-2} = vecSlice y (k - (t + 1))` of length `t`, which has same law as `vecSlice y (k - t)`?
      -- WAIT: `Y_{k-(t+1)}^{k-2}` has length `t`, and `hslice_shift` says `vecSlice y (k - t)` = `vecSlice y (k - t - 1)`!
      have hP3 : shannonEntropy P3 = shannonEntropy (Q_nu ν) := by
        let e : ((Fin a_len → Bool) × Bool × (Fin t → Bool)) ≃ (Fin k → Bool) :=
          { toFun := fun ⟨a, b, c⟩ i =>
              if h1 : i.1 < a_len then a ⟨i.1, h1⟩
              else if h2 : i.1 < k - 1 then c ⟨i.1 - a_len, by omega⟩
              else b
            invFun := fun y => (vecPrefix y (by omega), y ⟨k - 1, by omega⟩, vecSlice y a_len (by omega))
            left_inv := fun ⟨a, b, c⟩ => by
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i; simp [vecPrefix, i.2]
              · have h1 : ¬ (k - 1 < a_len) := by omega
                have h2 : ¬ (k - 1 < k - 1) := lt_irrefl _
                simp [h1, h2]
              · funext j
                have h1 : ¬ (a_len + j.1 < a_len) := by omega
                have h2 : a_len + j.1 < k - 1 := by omega
                simp [vecSlice, h1, h2]
            right_inv := fun y => by
              funext i
              by_cases h1 : i.1 < a_len
              · simp [vecPrefix, h1]
              · by_cases h2 : i.1 < k - 1
                · simp only [h1, h2, ↓reduceDIte, vecSlice]; congr 1; apply Fin.ext; dsimp only; omega
                · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
        rw [← shannonEntropy_map_equiv e P3]
        congr 1; rw [map_comp_eq]
        apply probDist_ext; intro y
        have hid : e ∘ (fun y => (vecPrefix y (by omega), y ⟨k - 1, by omega⟩, vecSlice y a_len (by omega))) = id := by
          funext y'; exact e.right_inv y'
        rw [hid]; unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single y]; · simp
        · intro y' _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hPxz : shannonEntropy (P3.map (fun p => (p.1, p.2.2))) =
          shannonEntropy ((Q_nu ν).map vecInit) := by
        let e : ((Fin a_len → Bool) × (Fin t → Bool)) ≃ (Fin (k - 1) → Bool) :=
          { toFun := fun ⟨a, c⟩ i => if h1 : i.1 < a_len then a ⟨i.1, h1⟩ else c ⟨i.1 - a_len, by omega⟩
            invFun := fun y' => (fun i => y' ⟨i.1, by omega⟩, fun j => y' ⟨a_len + j.1, by omega⟩)
            left_inv := fun ⟨a, c⟩ => by
              apply Prod.ext
              · funext i; simp [i.2]
              · funext j; have h1 : ¬ (a_len + j.1 < a_len) := by omega
                simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun y' => by
              funext i; by_cases h1 : i.1 < a_len
              · simp [h1]
              · simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
        rw [← shannonEntropy_map_equiv e]
        congr 1; rw [map_comp_eq, map_comp_eq]; congr 1
        funext y i; simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
        by_cases h1 : i.1 < a_len
        · simp only [h1, ↓reduceDIte, vecPrefix, vecInit]
        · simp only [h1, ↓reduceDIte, vecSlice, vecInit]; congr 1; apply Fin.ext; dsimp only; omega
      have hPyz : shannonEntropy (P3.map (fun p => (p.2.1, p.2.2))) =
          shannonEntropy ((Q_nu ν).map (fun y => vecSlice y (k - (t + 1)) (by omega : k - (t + 1) + (t + 1) ≤ k))) := by
        let e : (Bool × (Fin t → Bool)) ≃ (Fin (t + 1) → Bool) :=
          { toFun := fun ⟨b, c⟩ i => if h : i.1 < t then c ⟨i.1, h⟩ else b
            invFun := fun v => (v ⟨t, by omega⟩, fun i => v ⟨i.1, by omega⟩)
            left_inv := fun ⟨b, c⟩ => by
              apply Prod.ext
              · simp
              · funext i; simp [i.2]
            right_inv := fun v => by
              funext i; by_cases h : i.1 < t
              · simp [h]
              · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
        rw [← shannonEntropy_map_equiv e]
        congr 1; rw [map_comp_eq, map_comp_eq]; congr 1
        funext y i; simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
        by_cases h : i.1 < t
        · simp only [h, ↓reduceDIte, vecSlice, a_len]
        · simp only [h, ↓reduceDIte, vecSlice]; congr 1; apply Fin.ext; dsimp only; omega
      have hPz : shannonEntropy (P3.map (fun p => p.2.2)) =
          shannonEntropy ((Q_nu ν).map (fun y => vecSlice y (k - t) (by omega : k - t + t ≤ k))) := by
        rw [map_comp_eq]
        have hsh : (Q_nu ν).map (fun y => vecSlice y (k - t) (by omega : k - t + t ≤ k)) =
            (Q_nu ν).map (fun y => vecSlice y a_len (by omega : a_len + t ≤ k)) := by
          have : k - t = a_len + 1 := by omega
          convert hslice_shift t a_len (by omega) using 2
          funext y i; unfold vecSlice; congr 1; apply Fin.ext; dsimp only; omega
        rw [hsh]; rfl
      dsimp only at hcmi
      rw [hP3, hPxz, hPyz, hPz] at hcmi
      linarith
    -- Telescope `hstep_ge` from `t = 0` to `k - 1`
    have htel : ∀ m : ℕ, (hm : m ≤ k) →
        (m : ℝ) * (shannonEntropy (Q_nu ν) - shannonEntropy ((Q_nu ν).map vecInit)) ≤
          shannonEntropy ((Q_nu ν).map (fun y => vecPrefix y hm)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [shannonEntropy_nonneg]
      | succ m ih =>
        intro hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hstep_ge m (by omega)
        push_cast; linarith
    have hfull := htel k le_rfl
    have hpref_k : (Q_nu ν).map (fun y => vecPrefix y le_rfl) = Q_nu ν := by
      apply probDist_ext; intro y; unfold ProbDist.map vecPrefix; dsimp only
      rw [Finset.sum_eq_single y]; · simp
      · intro y' _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hpref_k] at hfull
    exact hfull
  refine ⟨hY_shift, hd_eq, ?_⟩
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hkr]
  unfold flowObj F_block
  rw [hd_eq]
  linarith

/-- **Theorem 1(a) (`thm:convergence`):** For every window length `k ≥ 2`,
`0 ≤ ρ_k^* - C_TD ≤ 5 / k`. -/
theorem thm_convergence_a {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ rho_k_star k (by omega) - C_TD ∧
      rho_k_star k (by omega) - C_TD ≤ 5 / (k : ℝ) := by
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · linarith [C_TD_le_rho_k_star hk]
  · obtain ⟨ν_opt, hν_opt, hrho_eq, _⟩ := lemma_duality_max hk
    have h1 := (lemma_duality_flow_le_F hk ν_opt hν_opt).2.2
    have h2 := lemma_joining_F_upper (by omega : 1 ≤ k) ν_opt
    rw [hrho_eq]
    have h3 : F_block ν_opt / (k : ℝ) ≤ C_TD + 5 / (k : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hkr)
      have hne : (k : ℝ) ≠ 0 := ne_of_gt hkr
      calc F_block ν_opt / (k : ℝ) ≤ ((k : ℝ) * C_TD + 5) / (k : ℝ) := hdiv
        _ = C_TD + 5 / (k : ℝ) := by field_simp [hne]
    linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
