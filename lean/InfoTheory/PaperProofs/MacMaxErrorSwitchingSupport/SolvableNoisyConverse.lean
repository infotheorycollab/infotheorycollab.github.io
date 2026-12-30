import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableSeries
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SwitchingCommon

/-!
# Theorem 1 (Setup, Converse, Entropy Chain Rule, and Product Chebyshev Inequality)

Helper module for Theorem 1 (`thm:solvable-noisy`) of `mac-maximal-error-switching`:

* `noisyGroupQuotientMAC`: noisy switching MAC `W((s', z) | x, s) = 1[s' = s] * P_{N_s}(π_s(x)⁻¹ z)`.
* `noisySwitchingRates`: per-state capacity `c_s = log₂ |H_s| - H(N_s)`.
* `noisyGroupQuotientMAC_converse`: `macOperationalRegion W ⊆ switchingRegion c`.
* `prod_chebyshev_upper_tail`: elementary finite-sum Chebyshev inequality for sums of
  independent real-valued random variables on a finite product space `∀ t : Fin n, Ω t`.
* `series_condEntropy_chain_rule`: chain rule `∑_j H(N_j | N_{<j}) = H(N)` for any
  distribution on a finite dependent product `∀ j : Fin ℓ, V j`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Noisy group-quotient switching MAC and converse -/

section NoisySwitchingDef

variable {G S : Type*} [Group G] [Fintype G] [Fintype S] [DecidableEq S]
variable (H : S → Type*) [∀ s, Group (H s)] [∀ s, Fintype (H s)]

/-- The noisy group-quotient switching MAC `W((s', z) | x, s) = 1[s'=s] * P_{N_s}(π_s(x)⁻¹ z)`. -/
noncomputable def noisyGroupQuotientMAC
    (π : ∀ s : S, G →* H s) (P_N : ∀ s : S, ProbDist (H s)) :
    DMC (G × S) (Σ s : S, H s) where
  trans := fun ⟨x, s⟩ ⟨s', z⟩ =>
    if h : s' = s then (P_N s).pmf ((π s x)⁻¹ * (h ▸ z)) else 0
  nonneg := fun ⟨x, s⟩ ⟨s', z⟩ => by
    dsimp only; split_ifs
    · exact (P_N s).nonneg _
    · exact le_rfl
  sum_one := fun ⟨x, s⟩ => by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun z _ => by simp [hs']) (by simp)]
    simp only [↓reduceDIte]
    exact (Equiv.sum_comp (Equiv.mulLeft (π s x)⁻¹) (P_N s).pmf).trans (P_N s).sum_one

/-- Helper: `negPLogP (a * b) = a * negPLogP b + b * negPLogP a` for `a, b ≥ 0`. -/
private lemma negPLogP_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = a * negPLogP b + b * negPLogP a := by
  unfold negPLogP
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have habp : 0 < a * b := mul_pos hap hbp
      simp only [not_le.mpr hap, not_le.mpr hbp, not_le.mpr habp, ↓reduceIte, log2]
      rw [Real.log_mul hap.ne' hbp.ne']
      ring

/-- Per-state capacity `c_s = log₂ |H_s| - H(N_s)`. -/
noncomputable def noisySwitchingRates (P_N : ∀ s : S, ProbDist (H s)) (s : S) : ℝ :=
  Real.logb 2 (Fintype.card (H s) : ℝ) - shannonEntropy (P_N s)

lemma noisySwitchingRates_nonneg (P_N : ∀ s : S, ProbDist (H s)) (s : S) :
    0 ≤ noisySwitchingRates H P_N s := by
  unfold noisySwitchingRates
  have h := shannonEntropy_le_log2_card (P_N s)
  have heq : log2 (Fintype.card (H s) : ℝ) = Real.logb 2 (Fintype.card (H s) : ℝ) := rfl
  linarith

/-- **Theorem 1 Step 1 (Converse):**
    `macOperationalRegion (noisyGroupQuotientMAC H π P_N) ⊆ switchingRegion (noisySwitchingRates H P_N)`. -/
theorem noisyGroupQuotientMAC_converse
    (π : ∀ s : S, G →* H s) (P_N : ∀ s : S, ProbDist (H s)) :
    macOperationalRegion (noisyGroupQuotientMAC H π P_N) ⊆
      switchingRegion (noisySwitchingRates H P_N) := by
  classical
  set W := noisyGroupQuotientMAC H π P_N
  refine macOperationalRegion_subset_switchingRegion W (noisySwitchingRates H P_N)
    ?_ (condMutualInfo_snd_le_shannonEntropy W)
  intro P Q
  set J := W.joint (P.prod Q)
  -- `I(X; Y | S) = H(Y | S) - H(Y | X, S)` directly from `condMutualInfo`
  set PYS := (J.map (fun t => (t.2, t.1.1, t.1.2))).map (fun t => (t.1, t.2.2))
  set PYXS := (J.map (fun t => (t.2, t.1.1, t.1.2))).map (fun t => (t.1, (t.2.1, t.2.2)))
  have hcmi_eq : condMutualInfo (J.map (fun t => (t.1.1, t.2, t.1.2))) =
      condEntropy PYS - condEntropy PYXS := by
    unfold condMutualInfo condEntropy
    dsimp only
    have h1 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) =
        shannonEntropy PYXS.snd := by
      congr 1; rw [map_comp_eq]; refine probDist_ext fun ⟨x, s⟩ => ?_
      dsimp only [PYXS]; rw [map_comp_eq]
      simp only [ProbDist.snd, ProbDist.map, Function.comp_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a.1 = (x, s)
      · rw [Finset.sum_eq_single a.2 (fun y _ hy => by simp [Prod.mk.injEq, hy.symm]) (by simp)]
        simp [h]
      · rw [if_neg h]
        exact (Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, h]).symm
    have h2 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) =
        shannonEntropy PYS := by
      congr 1; rw [map_comp_eq]; dsimp only [PYS]; rw [map_comp_eq]; rfl
    have h3 : shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy PYXS := by
      unfold shannonEntropy
      let e : (G × ((Σ s' : S, H s') × S)) ≃ ((Σ s' : S, H s') × (G × S)) :=
        { toFun := fun t => (t.2.1, (t.1, t.2.2))
          invFun := fun t => (t.2.1, (t.1, t.2.2))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      dsimp only [PYXS]; rw [map_comp_eq]
      simp only [ProbDist.map, Function.comp_apply, e, Equiv.coe_fn_mk]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases a with ⟨⟨gx, gs⟩, gy⟩; rcases t with ⟨tx, ty, ts⟩
      by_cases h : gx = tx ∧ gy = ty ∧ gs = ts
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · have h1 : ¬ ((gx, gy, gs) = (tx, ty, ts)) := by simpa [Prod.mk.injEq] using h
        have h2 : ¬ ((gy, gx, gs) = (ty, tx, ts)) := by
          simp only [Prod.mk.injEq]; intro ⟨h2a, h2b, h2c⟩; exact h ⟨h2b, h2a, h2c⟩
        simp [h1, h2]
    have h4 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) =
        shannonEntropy PYS.snd := by
      congr 1; rw [map_comp_eq]; refine probDist_ext fun s => ?_
      dsimp only [PYS]; rw [map_comp_eq]
      simp only [ProbDist.snd, ProbDist.map, Function.comp_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a.1.2 = s
      · rw [Finset.sum_eq_single a.2 (fun y _ hy => by simp [Prod.mk.injEq, hy.symm]) (by simp)]
        simp [h]
      · rw [if_neg h]
        exact (Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, h]).symm
    rw [h1, h2, h3, h4]; ring
  rw [hcmi_eq]
  -- Compute `PYXS.pmf (y, (x, s)) = P(x) * Q(s) * W.trans (x, s) y`
  have hPYXS_pmf : ∀ (y : Σ s' : S, H s') (x : G) (s : S),
      PYXS.pmf (y, (x, s)) = P.pmf x * Q.pmf s * W.trans (x, s) y := by
    intro y x s
    dsimp only [PYXS, J]
    rw [map_comp_eq]
    simp only [ProbDist.map, ProbDist.prod, DMC.joint, Function.comp_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y' _ => by
      simp [Prod.mk.injEq, ha]) (by simp)]
    rw [Finset.sum_eq_single s (fun b _ hb => Finset.sum_eq_zero fun y' _ => by
      simp [Prod.mk.injEq, hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Prod.mk.injEq, hy']) (by simp)]
    simp
  have hPYXS_snd : PYXS.snd = P.prod Q := by
    refine probDist_ext fun ⟨x, s⟩ => ?_
    simp only [ProbDist.snd, ProbDist.prod, hPYXS_pmf, ← Finset.mul_sum, W.sum_one, mul_one]
  -- Evaluate `condEntropy PYXS = ∑_s Q(s) * shannonEntropy (P_N s)`
  have hHYXS : condEntropy PYXS = ∑ s : S, Q.pmf s * shannonEntropy (P_N s) := by
    unfold condEntropy
    rw [hPYXS_snd]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    have hrow : ∀ x : G, ∀ s : S,
        (∑ y : Σ s' : S, H s', negPLogP (PYXS.pmf (y, (x, s)))) -
        negPLogP ((P.prod Q).pmf (x, s)) =
        P.pmf x * Q.pmf s * shannonEntropy (P_N s) := by
      intro x s
      simp only [hPYXS_pmf, ProbDist.prod]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single s
        (fun s' _ hs' => Finset.sum_eq_zero fun z _ => by simp [W, noisyGroupQuotientMAC, hs', negPLogP]) (by simp)]
      simp only [W, noisyGroupQuotientMAC, ↓reduceDIte]
      have hshift : (∑ z : H s, negPLogP (P.pmf x * Q.pmf s * (P_N s).pmf ((π s x)⁻¹ * z))) =
          ∑ z : H s, negPLogP (P.pmf x * Q.pmf s * (P_N s).pmf z) :=
        Equiv.sum_comp (Equiv.mulLeft (π s x)⁻¹) (fun z => negPLogP (P.pmf x * Q.pmf s * (P_N s).pmf z))
      rw [hshift]
      simp_rw [negPLogP_mul_nonneg (mul_nonneg (P.nonneg x) (Q.nonneg s)) ((P_N s).nonneg _),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (P_N s).sum_one, one_mul]
      unfold shannonEntropy; ring
    have hsum_xs :
        (∑ x : G, ((∑ s : S, ∑ y : Σ s' : S, H s', negPLogP (PYXS.pmf (y, (x, s)))) -
          (∑ s : S, negPLogP ((P.prod Q).pmf (x, s))))) =
        ∑ x : G, ∑ s : S, P.pmf x * Q.pmf s * shannonEntropy (P_N s) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => hrow x s
    rw [hsum_xs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_assoc, ← Finset.sum_mul, P.sum_one, one_mul]; rfl
  -- Bound `condEntropy PYS ≤ ∑_s Q(s) * log₂ |H_s|`
  have hPYS_pmf : ∀ (y : Σ s' : S, H s') (s : S),
      PYS.pmf (y, s) =
        if h : y.1 = s then
          Q.pmf s * ∑ x : G, P.pmf x * (P_N s).pmf ((π s x)⁻¹ * (h ▸ y.2))
        else 0 := by
    intro ⟨s', z⟩ s
    dsimp only [PYS, J]
    rw [map_comp_eq]
    simp only [ProbDist.map, ProbDist.prod, DMC.joint, Function.comp_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ x : G, ∀ s'' : S,
        ∑ y' : Σ s₀ : S, H s₀,
          (if (y', s'') = (⟨s', z⟩, s) then (P.pmf x * Q.pmf s'') * W.trans (x, s'') y' else 0) =
          if s'' = s then (P.pmf x * Q.pmf s) * W.trans (x, s) ⟨s', z⟩ else 0 := by
      intro x s''
      by_cases hs : s'' = s
      · subst hs
        rw [Finset.sum_eq_single ⟨s', z⟩ (fun y' _ hy' => by simp [hy']) (by simp)]
        simp
      · rw [if_neg hs]; exact Finset.sum_eq_zero fun y' _ => by simp [hs]
    simp_rw [hinner]
    have hsum_s : ∀ x : G,
        ∑ s'' : S, (if s'' = s then (P.pmf x * Q.pmf s) * W.trans (x, s) ⟨s', z⟩ else 0) =
          (P.pmf x * Q.pmf s) * W.trans (x, s) ⟨s', z⟩ := by
      intro x
      rw [Finset.sum_eq_single s (fun s'' _ hs => by simp [hs]) (by simp)]
      simp
    simp_rw [hsum_s]
    by_cases h : s' = s
    · subst h
      simp only [W, noisyGroupQuotientMAC, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [W, noisyGroupQuotientMAC, h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  have hPYS_snd : PYS.snd = Q := by
    refine probDist_ext fun s => ?_
    simp only [ProbDist.snd, hPYS_pmf]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun z _ => by simp [hs']) (by simp)]
    simp only [↓reduceDIte, ← Finset.mul_sum]
    have hsum_z : ∑ z : H s, ∑ x : G, P.pmf x * (P_N s).pmf ((π s x)⁻¹ * z) = 1 := by
      rw [Finset.sum_comm]
      have h1 : ∀ x : G, ∑ z : H s, P.pmf x * (P_N s).pmf ((π s x)⁻¹ * z) = P.pmf x := fun x => by
        rw [← Finset.mul_sum]
        have hshift : (∑ z : H s, (P_N s).pmf ((π s x)⁻¹ * z)) = ∑ z : H s, (P_N s).pmf z :=
          Equiv.sum_comp (Equiv.mulLeft (π s x)⁻¹) (P_N s).pmf
        rw [hshift, (P_N s).sum_one, mul_one]
      simp_rw [h1, P.sum_one]
    rw [hsum_z, mul_one]
  have hHYS_le : condEntropy PYS ≤ ∑ s : S, Q.pmf s * Real.logb 2 (Fintype.card (H s) : ℝ) := by
    unfold condEntropy
    rw [hPYS_snd]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type_right]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    let Zs : ProbDist (H s) :=
      { pmf := fun z => ∑ x : G, P.pmf x * (P_N s).pmf ((π s x)⁻¹ * z)
        nonneg := fun z => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((P_N s).nonneg _)
        sum_one := by
          rw [Finset.sum_comm]
          have h1 : ∀ x : G, ∑ z : H s, P.pmf x * (P_N s).pmf ((π s x)⁻¹ * z) = P.pmf x := fun x => by
            rw [← Finset.mul_sum]
            have hshift : (∑ z : H s, (P_N s).pmf ((π s x)⁻¹ * z)) = ∑ z : H s, (P_N s).pmf z :=
              Equiv.sum_comp (Equiv.mulLeft (π s x)⁻¹) (P_N s).pmf
            rw [hshift, (P_N s).sum_one, mul_one]
          simp_rw [h1, P.sum_one] }
    have hrow : (∑ y : Σ s' : S, H s', negPLogP (PYS.pmf (y, s))) - negPLogP (Q.pmf s) =
        Q.pmf s * shannonEntropy Zs := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single s
        (fun s' _ hs' => Finset.sum_eq_zero fun z _ => by simp [hPYS_pmf, hs', negPLogP]) (by simp)]
      simp only [hPYS_pmf, ↓reduceDIte]
      change (∑ z : H s, negPLogP (Q.pmf s * Zs.pmf z)) - negPLogP (Q.pmf s) =
        Q.pmf s * ∑ z : H s, negPLogP (Zs.pmf z)
      simp_rw [negPLogP_mul_nonneg (Q.nonneg s) (Zs.nonneg _),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Zs.sum_one, one_mul]
      ring
    rw [hrow]
    have hZle := shannonEntropy_le_log2_card Zs
    have heq : log2 (Fintype.card (H s) : ℝ) = Real.logb 2 (Fintype.card (H s) : ℝ) := rfl
    exact mul_le_mul_of_nonneg_left (heq ▸ hZle) (Q.nonneg s)
  -- Combine `H(Y | S) - H(Y | X, S) ≤ ∑_s Q(s) (log₂ |H_s| - H(N_s))`
  unfold expectedRate noisySwitchingRates
  have hsub : ∑ s : S, Q.pmf s * (Real.logb 2 (Fintype.card (H s) : ℝ) - shannonEntropy (P_N s)) =
      (∑ s : S, Q.pmf s * Real.logb 2 (Fintype.card (H s) : ℝ)) -
      (∑ s : S, Q.pmf s * shannonEntropy (P_N s)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hsub]
  linarith

end NoisySwitchingDef

/-! ### 2. Finite-Sum Product Chebyshev Inequality -/

section ProductChebyshev

/-- **Finite-sum Chebyshev inequality for independent variables:**
    Given finite probability distributions `P t` on `Ω t` (`t : Fin n`) and functions
    `Z t : Ω t → ℝ` with means `μ t = ∑ ω, P t ω * Z t ω` and bounded second central moments
    `∑ ω, P t ω * (Z t ω - μ t)^2 ≤ V`, for any `η > 0` and `n > 0`:
    `Pr[ ∑_t Z t (ω t) > ∑_t μ t + n * η ] ≤ V / (n * η^2)`. -/
theorem prod_chebyshev_upper_tail {n : ℕ} (hn : 0 < n)
    {Ω : Fin n → Type*} [∀ t, Fintype (Ω t)]
    (P : ∀ t : Fin n, ProbDist (Ω t))
    (Z : ∀ t : Fin n, Ω t → ℝ)
    {V η : ℝ} (hV : ∀ t : Fin n,
      ∑ ω : Ω t, (P t).pmf ω * (Z t ω - ∑ ω' : Ω t, (P t).pmf ω' * Z t ω') ^ 2 ≤ V)
    (hη : 0 < η) :
    ∑ ω : (∀ t : Fin n, Ω t),
      (if (∑ t : Fin n, ∑ ω' : Ω t, (P t).pmf ω' * Z t ω') + (n : ℝ) * η < ∑ t : Fin n, Z t (ω t)
       then ∏ t : Fin n, (P t).pmf (ω t) else 0) ≤
    V / ((n : ℝ) * η ^ 2) := by
  classical
  let μ (t : Fin n) : ℝ := ∑ ω' : Ω t, (P t).pmf ω' * Z t ω'
  let D (t : Fin n) (ω : Ω t) : ℝ := Z t ω - μ t
  have hD_mean : ∀ t : Fin n, ∑ ω : Ω t, (P t).pmf ω * D t ω = 0 := by
    intro t
    simp only [D, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (P t).sum_one, one_mul, μ, sub_self]
  -- Step 1: Markov on `(∑_t D t (ω t))^2`
  have hmarkov : ((n : ℝ) * η) ^ 2 *
      ∑ ω : (∀ t : Fin n, Ω t),
        (if (∑ t : Fin n, μ t) + (n : ℝ) * η < ∑ t : Fin n, Z t (ω t)
         then ∏ t : Fin n, (P t).pmf (ω t) else 0) ≤
      ∑ ω : (∀ t : Fin n, Ω t), (∏ t : Fin n, (P t).pmf (ω t)) * (∑ t : Fin n, D t (ω t)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hP_nn : 0 ≤ ∏ t : Fin n, (P t).pmf (ω t) := Finset.prod_nonneg fun t _ => (P t).nonneg _
    split_ifs with hgt
    · have hsum_D : (n : ℝ) * η < ∑ t : Fin n, D t (ω t) := by
        simp only [D, Finset.sum_sub_distrib]; linarith
      have hsq : ((n : ℝ) * η) ^ 2 ≤ (∑ t : Fin n, D t (ω t)) ^ 2 := by
        have hnn : 0 ≤ (n : ℝ) * η := by positivity
        nlinarith
      nlinarith
    · rw [mul_zero]; exact mul_nonneg hP_nn (sq_nonneg _)
  -- Step 2: Expand `(∑_t D t (ω t))^2 = ∑_t ∑_u D t (ω t) * D u (ω u)` and evaluate expectation!
  have hexp_sq : ∑ ω : (∀ t : Fin n, Ω t), (∏ t : Fin n, (P t).pmf (ω t)) * (∑ t : Fin n, D t (ω t)) ^ 2 =
      ∑ t : Fin n, ∑ ω : Ω t, (P t).pmf ω * (D t ω) ^ 2 := by
    have hsq_eq : ∀ ω : (∀ t : Fin n, Ω t),
        (∏ t : Fin n, (P t).pmf (ω t)) * (∑ t : Fin n, D t (ω t)) ^ 2 =
        ∑ t : Fin n, ∑ u : Fin n, (∏ k : Fin n, (P k).pmf (ω k)) * (D t (ω t) * D u (ω u)) := by
      intro ω
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hsq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    -- For each `u ≠ t`, the cross term vanishes by `hD_mean`; for `u = t`, it equals `∑ ω, P t ω * (D t ω)^2`!
    rw [Finset.sum_eq_single t]
    · -- Diagonal term `u = t`: factor out coordinate `t`
      have hdiag : ∀ ω : (∀ k : Fin n, Ω k),
          (∏ k : Fin n, (P k).pmf (ω k)) * (D t (ω t) * D t (ω t)) =
          ∏ k : Fin n, if k = t then (P k).pmf (ω k) * (D k (ω k)) ^ 2 else (P k).pmf (ω k) := by
        intro ω
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
        simp only [↓reduceIte, sq]
        have hrest : ∏ k ∈ Finset.univ.erase t,
            (if k = t then (P k).pmf (ω k) * (D k (ω k) * D k (ω k)) else (P k).pmf (ω k)) =
            ∏ k ∈ Finset.univ.erase t, (P k).pmf (ω k) :=
          Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        rw [hrest]; ring
      simp_rw [hdiag]
      rw [← Fintype.prod_sum (fun k x => if k = t then (P k).pmf x * (D k x) ^ 2 else (P k).pmf x)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
      simp only [↓reduceIte]
      have hrest : ∏ k ∈ Finset.univ.erase t, ∑ x : Ω k,
          (if k = t then (P k).pmf x * (D k x) ^ 2 else (P k).pmf x) = 1 :=
        Finset.prod_eq_one fun k hk => by simp [Finset.ne_of_mem_erase hk, (P k).sum_one]
      rw [hrest, mul_one]
    · -- Off-diagonal term `u ≠ t`: equals `0`
      intro u _ hut
      have hoff : ∀ ω : (∀ k : Fin n, Ω k),
          (∏ k : Fin n, (P k).pmf (ω k)) * (D t (ω t) * D u (ω u)) =
          ∏ k : Fin n, if k = t then (P k).pmf (ω k) * D k (ω k)
                       else if k = u then (P k).pmf (ω k) * D k (ω k)
                       else (P k).pmf (ω k) := by
        intro ω
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
        have hu_mem : u ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hut, Finset.mem_univ u⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hu_mem]
        simp only [↓reduceIte, hut]
        have hrest : ∏ k ∈ (Finset.univ.erase t).erase u,
            (if k = t then (P k).pmf (ω k) * D k (ω k)
             else if k = u then (P k).pmf (ω k) * D k (ω k)
             else (P k).pmf (ω k)) =
            ∏ k ∈ (Finset.univ.erase t).erase u, (P k).pmf (ω k) :=
          Finset.prod_congr rfl fun k hk => by
            have hk1 : k ≠ u := Finset.ne_of_mem_erase hk
            have hk2 : k ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [hk1, hk2]
        rw [hrest]; ring
      simp_rw [hoff]
      rw [← Fintype.prod_sum (fun k x =>
        if k = t then (P k).pmf x * D k x
        else if k = u then (P k).pmf x * D k x
        else (P k).pmf x)]
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      simp [hD_mean t]
    · intro h; exact (h (Finset.mem_univ t)).elim
  have hvar_sum : ∑ t : Fin n, ∑ ω : Ω t, (P t).pmf ω * (D t ω) ^ 2 ≤ (n : ℝ) * V := by
    calc ∑ t : Fin n, ∑ ω : Ω t, (P t).pmf ω * (D t ω) ^ 2
        ≤ ∑ _t : Fin n, V := Finset.sum_le_sum fun t _ => hV t
      _ = (n : ℝ) * V := by simp
  have hdenom_pos : 0 < ((n : ℝ) * η) ^ 2 := by positivity
  have h1 : ((n : ℝ) * η) ^ 2 *
      ∑ ω : (∀ t : Fin n, Ω t),
        (if (∑ t : Fin n, μ t) + (n : ℝ) * η < ∑ t : Fin n, Z t (ω t)
         then ∏ t : Fin n, (P t).pmf (ω t) else 0) ≤ (n : ℝ) * V := by linarith
  have hdiv := (le_div_iff₀' hdenom_pos).mpr h1
  refine hdiv.trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne, hη.ne']

end ProductChebyshev

/-! ### 3. Chain Rule for Conditional Entropy Across Series Layers -/

section SeriesChainRule

/-- Prefix projection of a dependent tuple `x : ∀ j : Fin ℓ, V j` to indices `< k`. -/
def layerPrefix {ℓ : ℕ} {V : Fin ℓ → Type*} (x : ∀ j : Fin ℓ, V j) (k : ℕ) :
    ∀ i : Fin (min k ℓ), V ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩ :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩

/-- Marginal probability of prefix `x_{<j}` under `P : ProbDist (∀ j : Fin ℓ, V j)`. -/
def layerPrefixProb {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ)
    (pre : ∀ i : Fin j.val, V ⟨i.val, lt_trans i.isLt j.isLt⟩) : ℝ :=
  ∑ x : (∀ m : Fin ℓ, V m),
    if (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i) then P.pmf x else 0

/-- Joint probability of `(x_{<j}, x_j)` under `P : ProbDist (∀ j : Fin ℓ, V j)`. -/
def layerJointProb {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ)
    (pre : ∀ i : Fin j.val, V ⟨i.val, lt_trans i.isLt j.isLt⟩) (cur : V j) : ℝ :=
  ∑ x : (∀ m : Fin ℓ, V m),
    if (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i) ∧ x j = cur
    then P.pmf x else 0

/-- Conditional probability `P(x_j | x_{<j}) = P(x_{<j}, x_j) / P(x_{<j})` (with `0 / 0 = 0`). -/
noncomputable def layerCondProb {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ)
    (pre : ∀ i : Fin j.val, V ⟨i.val, lt_trans i.isLt j.isLt⟩) (cur : V j) : ℝ :=
  layerJointProb P j pre cur / layerPrefixProb P j pre

/-- Conditional entropy `H(X_j | X_{<j}) = -∑_{x} P(x) log₂ P(x_j | x_{<j})`. -/
noncomputable def layerCondEntropy {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ) : ℝ :=
  -∑ x : (∀ m : Fin ℓ, V m),
    let p := layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j)
    if p = 0 then (0 : ℝ) else P.pmf x * log2 p

lemma layerJointProb_le_layerPrefixProb {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ)
    (pre : ∀ i : Fin j.val, V ⟨i.val, lt_trans i.isLt j.isLt⟩) (cur : V j) :
    layerJointProb P j pre cur ≤ layerPrefixProb P j pre := by
  unfold layerJointProb layerPrefixProb
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 h1.1).elim
  · exact P.nonneg x
  · exact le_rfl

lemma layerJointProb_pos_of_pmf_pos {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ) (x : ∀ m : Fin ℓ, V m) (hx : 0 < P.pmf x) :
    0 < layerJointProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j) := by
  unfold layerJointProb
  have hle := Finset.single_le_sum
    (f := fun y : ∀ m : Fin ℓ, V m =>
      if (∀ i : Fin j.val, y ⟨i.val, lt_trans i.isLt j.isLt⟩ = x ⟨i.val, lt_trans i.isLt j.isLt⟩) ∧ y j = x j
      then P.pmf y else 0)
    (fun y _ => by split_ifs; exact P.nonneg y; exact le_rfl)
    (Finset.mem_univ x)
  have hcond : (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = x ⟨i.val, lt_trans i.isLt j.isLt⟩) ∧
      x j = x j := ⟨fun _ => rfl, rfl⟩
  rw [if_pos hcond] at hle
  exact lt_of_lt_of_le hx hle

lemma sum_layerCondProb_eq_one {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) (j : Fin ℓ)
    (pre : ∀ i : Fin j.val, V ⟨i.val, lt_trans i.isLt j.isLt⟩)
    (hpre : 0 < layerPrefixProb P j pre) :
    ∑ cur : V j, layerCondProb P j pre cur = 1 := by
  unfold layerCondProb
  rw [← Finset.sum_div]
  have hsum : ∑ cur : V j, layerJointProb P j pre cur = layerPrefixProb P j pre := by
    unfold layerJointProb layerPrefixProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : ∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i
    · rw [Finset.sum_eq_single (x j) (fun cur _ hcur => by simp [hcur.symm]) (by simp)]
      simp [h]
    · rw [if_neg h]; exact Finset.sum_eq_zero fun cur _ => by simp [h]
  rw [hsum, div_self hpre.ne']

/-- **Chain rule for conditional entropy across layers:**
    `∑ j : Fin ℓ, layerCondEntropy P j = shannonEntropy P`, and each `layerCondEntropy P j ≤ log₂ |V j|`. -/
theorem series_condEntropy_chain_rule {ℓ : ℕ} {V : Fin ℓ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (P : ProbDist (∀ j : Fin ℓ, V j)) :
    (∑ j : Fin ℓ, layerCondEntropy P j = shannonEntropy P) ∧
    (∀ j : Fin ℓ, layerCondEntropy P j ≤ Real.logb 2 (Fintype.card (V j) : ℝ)) := by
  classical
  -- Step 1: For any `x` with `P.pmf x > 0`, `∏ j, layerCondProb P j (x_{<j}) (x j) = P.pmf x` (telescoping!).
  have hprod_cond : ∀ x : (∀ m : Fin ℓ, V m), 0 < P.pmf x →
      (∏ j : Fin ℓ, layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j)) = P.pmf x := by
    intro x hx
    -- Define `pref k = ∑ y, if (∀ i < k, y i = x i) then P.pmf y else 0`
    let pref (k : ℕ) : ℝ :=
      ∑ y : (∀ m : Fin ℓ, V m), if (∀ m : Fin ℓ, m.val < k → y m = x m) then P.pmf y else 0
    have hpref0 : pref 0 = 1 := by
      simp [pref, P.sum_one]
    have hpref_ell : pref ℓ = P.pmf x := by
      unfold pref
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        have hex : ∃ m : Fin ℓ, y m ≠ x m := by
          by_contra h; push Not at h; exact hy (funext h)
        obtain ⟨m, hm⟩ := hex
        exact if_neg (show ¬ (∀ m : Fin ℓ, m.val < ℓ → y m = x m) from fun h => hm (h m m.isLt))
      · intro h; exact (h (Finset.mem_univ x)).elim
    have hpref_pos : ∀ k : ℕ, 0 < pref k := by
      intro k
      have hle := Finset.single_le_sum
        (f := fun y : ∀ m : Fin ℓ, V m => if (∀ m : Fin ℓ, m.val < k → y m = x m) then P.pmf y else 0)
        (fun y _ => by split_ifs; exact P.nonneg y; exact le_rfl)
        (Finset.mem_univ x)
      simp only [implies_true, ↓reduceIte] at hle
      linarith
    have hstep : ∀ j : Fin ℓ,
        layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j) =
        pref (j.val + 1) / pref j.val := by
      intro j
      unfold layerCondProb layerJointProb layerPrefixProb pref
      congr 1
      · refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : ((∀ i : Fin j.val, y ⟨i.val, lt_trans i.isLt j.isLt⟩ = x ⟨i.val, lt_trans i.isLt j.isLt⟩) ∧
            y j = x j) ↔ (∀ m : Fin ℓ, m.val < j.val + 1 → y m = x m) := by
          constructor
          · rintro ⟨h1, h2⟩ m hm
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
            · exact h1 ⟨m.val, hlt⟩
            · have : m = j := Fin.ext heq; rw [this]; exact h2
          · intro h
            exact ⟨fun i => h ⟨i.val, lt_trans i.isLt j.isLt⟩ (Nat.lt_succ_of_lt i.isLt),
              h j (Nat.lt_succ_self j.val)⟩
        simp [hiff]
      · refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : (∀ i : Fin j.val, y ⟨i.val, lt_trans i.isLt j.isLt⟩ = x ⟨i.val, lt_trans i.isLt j.isLt⟩) ↔
            (∀ m : Fin ℓ, m.val < j.val → y m = x m) := by
          constructor
          · intro h m hm; exact h ⟨m.val, hm⟩
          · intro h i; exact h ⟨i.val, lt_trans i.isLt j.isLt⟩ i.isLt
        simp [hiff]
    simp_rw [hstep]
    -- Telescope `∏_{j : Fin ℓ} pref (j + 1) / pref j = pref ℓ / pref 0`
    have htele : ∀ k : ℕ, (hk : k ≤ ℓ) →
        (∏ j : Fin ℓ, if j.val < k then pref (j.val + 1) / pref j.val else 1) = pref k / pref 0 := by
      intro k
      induction k with
      | zero => intro _; simp [div_self (hpref_pos 0).ne']
      | succ k ih =>
        intro hk
        have ihk := ih (Nat.le_of_succ_le hk)
        let j₀ : Fin ℓ := ⟨k, hk⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have hj0 : j₀.val < k + 1 := by simp [j₀]
        simp only [hj0, ↓reduceIte]
        have hrest : ∏ j ∈ Finset.univ.erase j₀,
            (if j.val < k + 1 then pref (j.val + 1) / pref j.val else 1) =
            ∏ j : Fin ℓ, (if j.val < k then pref (j.val + 1) / pref j.val else 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
          have hj0' : ¬ (j₀.val < k) := by simp [j₀]
          simp only [hj0', ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j.val ≠ k := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
          by_cases hlt : j.val < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hlt' : ¬ (j.val < k + 1) := by omega
            simp [hlt, hlt']
        rw [hrest, ihk]
        have hne : pref k ≠ 0 := (hpref_pos k).ne'
        have hne0 : pref 0 ≠ 0 := (hpref_pos 0).ne'
        simp only [j₀]
        field_simp [hne, hne0]
    have hfull := htele ℓ le_rfl
    have hall : (∏ j : Fin ℓ, if j.val < ℓ then pref (j.val + 1) / pref j.val else 1) =
        ∏ j : Fin ℓ, pref (j.val + 1) / pref j.val :=
      Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    rw [hall, hpref0, hpref_ell, div_one] at hfull
    exact hfull
  constructor
  · -- Sum over `j : Fin ℓ`
    unfold layerCondEntropy shannonEntropy
    rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P.pmf x = 0
    · simp [hx, negPLogP]
    · have hx_pos : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)
      have hpos_j : ∀ j : Fin ℓ, 0 < layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j) := by
        intro j
        unfold layerCondProb
        have hj_pos := layerJointProb_pos_of_pmf_pos P j x hx_pos
        have hp_pos : 0 < layerPrefixProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) :=
          lt_of_lt_of_le hj_pos (layerJointProb_le_layerPrefixProb P j _ _)
        exact div_pos hj_pos hp_pos
      have hterm : ∀ j : Fin ℓ,
          (if layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j) = 0 then (0 : ℝ)
           else P.pmf x * log2 (layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j))) =
          P.pmf x * log2 (layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j)) :=
        fun j => by simp [(hpos_j j).ne']
      simp_rw [hterm, ← Finset.mul_sum]
      unfold negPLogP
      rw [if_neg (not_le.mpr hx_pos)]
      congr 1; congr 1
      have hlog_prod : ∑ j : Fin ℓ, log2 (layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j)) =
          log2 (∏ j : Fin ℓ, layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j)) := by
        unfold log2
        rw [← Finset.sum_div, Real.log_prod (fun j _ => (hpos_j j).ne')]
      rw [hlog_prod, hprod_cond x hx_pos]
      ring
  · -- Each `layerCondEntropy P j ≤ log₂ |V j|` via `shannonEntropy_le_log_card` on each prefix fiber
    intro j
    -- Group `x` by `(pre, cur) := (x_{<j}, x_j)`
    let preT := ∀ i : Fin j.val, V ⟨i.val, lt_trans i.isLt j.isLt⟩
    have hgroup : layerCondEntropy P j =
        ∑ pre : preT, layerPrefixProb P j pre *
          (-(∑ cur : V j,
              if layerCondProb P j pre cur = 0 then (0 : ℝ)
              else layerCondProb P j pre cur * log2 (layerCondProb P j pre cur))) := by
      unfold layerCondEntropy
      rw [← Finset.sum_neg_distrib]
      -- Partition `x` by `pre = fun i => x ⟨i.val, ...⟩` and `cur = x j`
      have hpart : (Finset.univ : Finset (∀ m : Fin ℓ, V m)) =
          (Finset.univ : Finset (preT × V j)).biUnion (fun p =>
            Finset.univ.filter (fun x : ∀ m : Fin ℓ, V m =>
              (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = p.1 i) ∧ x j = p.2)) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨(fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩, x j), fun _ => rfl, rfl⟩
      rw [hpart, Finset.sum_biUnion, Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun pre _ => ?_
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun cur _ => ?_
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : ∀ m : Fin ℓ, V m =>
            (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i) ∧ x j = cur),
            -(if layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j) = 0 then (0 : ℝ)
              else P.pmf x * log2 (layerCondProb P j (fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩) (x j))) =
            if layerCondProb P j pre cur = 0 then (0 : ℝ)
            else -(P.pmf x * log2 (layerCondProb P j pre cur)) := by
          intro x hx
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
          have hpre_eq : (fun i : Fin j.val => x ⟨i.val, lt_trans i.isLt j.isLt⟩) = pre := funext h1
          rw [hpre_eq, h2]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hconst]
        by_cases hc0 : layerCondProb P j pre cur = 0
        · simp [hc0]
        · simp only [hc0, ↓reduceIte, Finset.sum_neg_distrib, ← Finset.sum_mul]
          have hsum_j : ∑ x ∈ Finset.univ.filter (fun x : ∀ m : Fin ℓ, V m =>
              (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i) ∧ x j = cur), P.pmf x =
              layerJointProb P j pre cur := by
            unfold layerJointProb; rw [Finset.sum_filter]
          rw [hsum_j]
          have hpre_ne : layerPrefixProb P j pre ≠ 0 := by
            intro h0; apply hc0; simp [layerCondProb, h0]
          unfold layerCondProb
          rw [← mul_assoc, mul_div_cancel₀ _ hpre_ne]
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hx1).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hx2).2
        exact hne (Prod.ext (funext fun i => (h1a i).symm.trans (h2a i)) (h1b.symm.trans h2b))
    rw [hgroup]
    have hsum_pre : ∑ pre : preT, layerPrefixProb P j pre = 1 := by
      unfold layerPrefixProb
      rw [Finset.sum_comm]
      have h1 : ∀ x : ∀ m : Fin ℓ, V m,
          ∑ pre : preT, (if (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i) then P.pmf x else 0) =
          P.pmf x := by
        intro x
        rw [Finset.sum_eq_single (fun i : Fin j.val => x ⟨i.val, lt_trans i.isLt j.isLt⟩)]
        · simp
        · intro pre _ hpre
          have : ¬ (∀ i : Fin j.val, x ⟨i.val, lt_trans i.isLt j.isLt⟩ = pre i) :=
            fun h => hpre (funext h).symm
          exact if_neg this
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h1, P.sum_one]
    calc ∑ pre : preT, layerPrefixProb P j pre *
            (-(∑ cur : V j, if layerCondProb P j pre cur = 0 then (0 : ℝ)
              else layerCondProb P j pre cur * log2 (layerCondProb P j pre cur)))
        ≤ ∑ pre : preT, layerPrefixProb P j pre * Real.logb 2 (Fintype.card (V j) : ℝ) := by
          refine Finset.sum_le_sum fun pre _ => ?_
          have hpre_nn : 0 ≤ layerPrefixProb P j pre :=
            Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl
          by_cases h0 : layerPrefixProb P j pre = 0
          · simp [h0]
          · have hpre_pos : 0 < layerPrefixProb P j pre := lt_of_le_of_ne hpre_nn (Ne.symm h0)
            let Qpre : ProbDist (V j) :=
              { pmf := fun cur => layerCondProb P j pre cur
                nonneg := fun cur => div_nonneg
                  (Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl) hpre_nn
                sum_one := sum_layerCondProb_eq_one P j pre hpre_pos }
            haveI : Nonempty (V j) := by
              by_contra h
              rw [not_nonempty_iff] at h
              have := Qpre.sum_one
              simp at this
            have hH := shannonEntropy_le_log2_card Qpre
            have hH_eq : -(∑ cur : V j, if layerCondProb P j pre cur = 0 then (0 : ℝ)
                else layerCondProb P j pre cur * log2 (layerCondProb P j pre cur)) =
                shannonEntropy Qpre := by
              unfold shannonEntropy negPLogP
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun cur _ => ?_
              have hnn : 0 ≤ layerCondProb P j pre cur := Qpre.nonneg cur
              by_cases hc : layerCondProb P j pre cur = 0
              · simp [Qpre, hc]
              · have hpos : 0 < layerCondProb P j pre cur := lt_of_le_of_ne hnn (Ne.symm hc)
                simp [Qpre, hc, not_le.mpr hpos]
            rw [hH_eq]
            have heq : log2 (Fintype.card (V j) : ℝ) = Real.logb 2 (Fintype.card (V j) : ℝ) := rfl
            exact mul_le_mul_of_nonneg_left (heq ▸ hH) hpre_nn
      _ = Real.logb 2 (Fintype.card (V j) : ℝ) := by rw [← Finset.sum_mul, hsum_pre, one_mul]

end SeriesChainRule

end InfoTheory.PaperProofs.MacMaxErrorSwitching
