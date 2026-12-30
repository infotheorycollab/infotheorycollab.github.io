import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Duality
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Stationary Joint Processes and Existence of an Extremal (Ergodic) Optimizer (Theorem 1(b) & Excess Entropy)

This module formalizes stationary joint processes `(S_0, X_1^\infty)` for Blackwell's trapdoor
channel as consistent, flow-balanced families of finite-dimensional distributions
`ν_n ∈ Δ({0,1} × {0,1}^n)` (`n ≥ 0`), and proves:

1. **Stationary rate bound**: `R(P) := h(U) - μ(P) ≤ C_TD` for every stationary joint process `P`.
2. **Excess entropy bound (Theorem 1(c), eq. `eq:excess_ent`)**: If `R(P) = C_TD`, then
   `0 ≤ H(U_1^k) - k h(U) ≤ 5` for every `k ≥ 1`.
3. **Existence of a stationary capacity-achieving process** via subsequential compactness of
   the flow-balanced maximizers `ν^{(k)} ∈ F_k` from Lemma 4 (`lem:duality`).
4. **Affineness of `R`** on the compact convex set `S_inv` of stationary joint processes, and
   **existence of an extremal (= ergodic) capacity-achieving process (Theorem 1(b))** via
   Krein–Milman (`IsCompact.extremePoints_nonempty`) applied to the optimal face
   `K = {P ∈ S_inv | R(P) = C_TD}`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Set Filter Topology

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

private lemma continuous_finset_sum_sp {X ι : Type*} [TopologicalSpace X]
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


/-- Shift invariance of `(Q_nu ν)` under flow balance (`k ≥ 2`): `Y_1^{k-1} ≃_d Y_2^k`. -/
lemma flow_balance_out_shift {k : ℕ} (hk : 2 ≤ k) (ν : ProbDist (Bool × (Fin k → Bool)))
    (hν : IsFlowBalanced (by omega : 1 ≤ k) ν) :
    (Q_nu ν).map vecInit = (Q_nu ν).map vecTail := by
  classical
  have hk1 : 1 ≤ k := by omega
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

/-- Mismatch expectation under flow balance (`k ≥ 2`): `d_nu ν = k * Pr_ν(B ≠ X_0)`. -/
lemma flow_balance_d_nu {k : ℕ} (hk : 2 ≤ k) (ν : ProbDist (Bool × (Fin k → Bool)))
    (hν : IsFlowBalanced (by omega : 1 ≤ k) ν) :
    d_nu ν = (k : ℝ) *
      (∑ bx : Bool × (Fin k → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ν.pmf bx else 0) := by
  classical
  have hk1 : 1 ≤ k := by omega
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

/-! ### 1. Stationary Joint Processes in the Ambient LCTVS -/

/-- Ambient locally convex space of families of real-valued tables on `Bool × (Fin n → Bool)`. -/
abbrev ProcessSpace : Type := ∀ n : ℕ, (Bool × (Fin n → Bool)) → ℝ

private lemma continuous_coord (n : ℕ) (bx : Bool × (Fin n → Bool)) :
    Continuous (fun f : ProcessSpace => f n bx) :=
  (continuous_apply bx).comp (continuous_apply n)

/-- A stationary joint process `(S_0, X_1^\infty)` for the trapdoor channel, represented by its
consistent, flow-balanced finite-dimensional marginals `nu n ∈ Δ(Bool × (Fin n → Bool))`. -/
structure StationaryJointProcess where
  nu : ∀ n : ℕ, ProbDist (Bool × (Fin n → Bool))
  consistent : ∀ n : ℕ,
    (nu (n + 1)).map (fun bx => (bx.1, vecPrefix bx.2 (Nat.le_succ n))) = nu n
  flowBalanced : ∀ (n : ℕ) (hn : 2 ≤ n), IsFlowBalanced (by omega : 1 ≤ n) (nu n)

/-- Embed a `StationaryJointProcess` into `ProcessSpace`. -/
def StationaryJointProcess.toSpace (P : StationaryJointProcess) : ProcessSpace :=
  fun n bx => (P.nu n).pmf bx

/-- Output marginal `U_n = Q_{ν_n}` on `Fin n → Bool`. -/
noncomputable def StationaryJointProcess.outDist (P : StationaryJointProcess) (n : ℕ) : ProbDist (Fin n → Bool) :=
  Q_nu (P.nu n)

/-- Mismatch rate `μ(P) = Pr_{ν_1}(S_0 ≠ X_1)`. -/
def StationaryJointProcess.mismatchRate (P : StationaryJointProcess) : ℝ :=
  ∑ bx : Bool × (Fin 1 → Bool), if bx.1 ≠ bx.2 0 then (P.nu 1).pmf bx else 0

/-- Output conditional entropy `H(Y_k | Y_1^{k-1})` for `k ≥ 1`. -/
noncomputable def StationaryJointProcess.outCondEntropy (P : StationaryJointProcess) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  shannonEntropy (P.outDist k) - shannonEntropy ((P.outDist k).map (vecInit))

/-- Output entropy rate `h(U) = ⨅ n : ℕ, H(U_{n+1}) / (n + 1)`. -/
noncomputable def StationaryJointProcess.outEntropyRate (P : StationaryJointProcess) : ℝ :=
  ⨅ n : ℕ, shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)

/-- Stationary mutual information rate `R(P) = h(U) - μ(P)`. -/
noncomputable def StationaryJointProcess.statRate (P : StationaryJointProcess) : ℝ :=
  P.outEntropyRate - P.mismatchRate

/-! ### 2. Consistency of Output Marginals and Entropy Rate Identities -/

/-- Prefix consistency of `nu` extends to arbitrary `m ≤ n`. -/
lemma StationaryJointProcess.consistent_le (P : StationaryJointProcess) {m n : ℕ} (hmn : m ≤ n) :
    (P.nu n).map (fun bx => (bx.1, vecPrefix bx.2 hmn)) = P.nu m := by
  induction hmn with
  | refl =>
    apply probDist_ext; intro bx
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single bx]
    · have hself : (bx.1, vecPrefix bx.2 le_rfl) = bx :=
        Prod.ext rfl (funext fun i => rfl)
      simp [hself]
    · intro bx' _ hne
      have : (bx'.1, vecPrefix bx'.2 le_rfl) ≠ bx := by
        intro h; apply hne
        exact Prod.ext (congrArg Prod.fst h) (funext fun i => congrFun (congrArg Prod.snd h) i)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  | @step k hmk ih =>
    have hcomp : (fun bx : Bool × (Fin (k + 1) → Bool) => (bx.1, vecPrefix bx.2 (Nat.le_succ_of_le hmk))) =
        (fun bx : Bool × (Fin k → Bool) => (bx.1, vecPrefix bx.2 hmk)) ∘
        (fun bx : Bool × (Fin (k + 1) → Bool) => (bx.1, vecPrefix bx.2 (Nat.le_succ k))) := by
      funext bx; rfl
    rw [hcomp, ← map_comp_eq, P.consistent k, ih]

/-- Output marginals `U_n` are prefix-consistent: `U_{n+1}.map vecInit = U_n`. -/
lemma StationaryJointProcess.outDist_init (P : StationaryJointProcess) (n : ℕ) :
    (P.outDist (n + 1)).map (vecInit) = P.outDist n := by
  apply probDist_ext; intro y
  -- Split the `(n+1)` coins into `(Fin n, Bool)` and sum out the last coin and last input bit!
  let eSnoc : (Fin (n + 1) → Bool) ≃ ((Fin n → Bool) × Bool) :=
    { toFun := fun v => (vecPrefix v (Nat.le_succ n), v (Fin.last n))
      invFun := fun ⟨v1, b⟩ i => if h : i.1 < n then v1 ⟨i.1, h⟩ else b
      left_inv := fun v => by
        funext i; by_cases h : i.1 < n
        · simp [h, vecPrefix]
        · have hi : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          simp [h, hi]
      right_inv := fun ⟨v1, b⟩ => by
        apply Prod.ext
        · funext i; simp [vecPrefix, i.2]
        · simp [Fin.last] }
  have hout_init : ∀ (s0 : Bool) (x c : Fin (n + 1) → Bool),
      vecInit (trapdoorOut s0 x c) =
        trapdoorOut s0 (vecPrefix x (Nat.le_succ n)) (vecPrefix c (Nat.le_succ n)) := by
    intro s0 x c; funext i
    unfold vecInit vecPrefix trapdoorOut
    have hst : ∀ j : Fin (n + 1),
        stateAt s0 x c j.castSucc =
          stateAt s0 (vecPrefix x (Nat.le_succ n)) (vecPrefix c (Nat.le_succ n)) j := by
      intro j; induction j using Fin.induction with
      | zero => rfl
      | succ a iha =>
        have h1 : a.succ.castSucc = a.castSucc.succ := rfl
        rw [h1, stateAt_succ, stateAt_succ, iha]; rfl
    have hst_i := hst i.castSucc
    exact congrArg (fun st => (trapdoorStep st (x ⟨i.1, by omega⟩) (c ⟨i.1, by omega⟩)).1) hst_i
  have hQ_pmf : ∀ (k : ℕ) (ν : ProbDist (Bool × (Fin k → Bool))) (y0 : Fin k → Bool),
      (Q_nu ν).pmf y0 = ∑ bx : Bool × (Fin k → Bool), ∑ c : Fin k → Bool,
        if trapdoorOut bx.1 bx.2 c = y0 then ν.pmf bx * (coinDist k).pmf c else 0 := by
    intro k ν y0
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single bx]
    · simp only [Prod.mk.injEq, true_and]
    · intro bx' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold StationaryJointProcess.outDist
  have hL : ((Q_nu (P.nu (n + 1))).map vecInit).pmf y =
      ∑ bx : Bool × (Fin (n + 1) → Bool), ∑ c1 : Fin n → Bool,
        if trapdoorOut bx.1 (vecPrefix bx.2 (Nat.le_succ n)) c1 = y then
          (P.nu (n + 1)).pmf bx * (coinDist n).pmf c1
        else 0 := by
    unfold ProbDist.map; dsimp only
    simp_rw [hQ_pmf]
    trans (∑ bx : Bool × (Fin (n + 1) → Bool), ∑ c : Fin (n + 1) → Bool,
        if vecInit (trapdoorOut bx.1 bx.2 c) = y then (P.nu (n + 1)).pmf bx * (coinDist (n + 1)).pmf c else 0)
    · trans (∑ bx : Bool × (Fin (n + 1) → Bool), ∑ c : Fin (n + 1) → Bool, ∑ y1 : Fin (n + 1) → Bool,
          if vecInit y1 = y then
            if trapdoorOut bx.1 bx.2 c = y1 then (P.nu (n + 1)).pmf bx * (coinDist (n + 1)).pmf c else 0
          else 0)
      · conv_rhs => arg 2; ext bx; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ => by
          by_cases hy : vecInit y1 = y
          · simp only [hy, ↓reduceIte]
          · simp only [hy, ↓reduceIte, Finset.sum_const_zero]
      · refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (trapdoorOut bx.1 bx.2 c)]
        · simp
        · intro y1 _ hne; by_cases hy : vecInit y1 = y <;> simp [hy, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · simp_rw [hout_init]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      have hc1 : ∀ cn : Bool, vecPrefix (eSnoc.symm (c1, cn)) (Nat.le_succ n) = c1 := fun cn =>
        congrArg Prod.fst (eSnoc.right_inv (c1, cn))
      have hc_pmf : ∀ cn : Bool, (coinDist (n + 1)).pmf (eSnoc.symm (c1, cn)) = (coinDist n).pmf c1 * (1 / 2) :=
        fun cn => by simp [coinDist_pmf, pow_succ]
      simp_rw [hc1, hc_pmf, Fintype.sum_bool]
      split_ifs <;> ring
  have hR : (Q_nu (P.nu n)).pmf y =
      ∑ bx : Bool × (Fin (n + 1) → Bool), ∑ c1 : Fin n → Bool,
        if trapdoorOut bx.1 (vecPrefix bx.2 (Nat.le_succ n)) c1 = y then
          (P.nu (n + 1)).pmf bx * (coinDist n).pmf c1
        else 0 := by
    rw [hQ_pmf, ← P.consistent n]
    unfold ProbDist.map; dsimp only
    trans (∑ bx : Bool × (Fin (n + 1) → Bool), ∑ c1 : Fin n → Bool, ∑ bx0 : Bool × (Fin n → Bool),
        if trapdoorOut bx0.1 bx0.2 c1 = y then
          if (bx.1, vecPrefix bx.2 (Nat.le_succ n)) = bx0 then (P.nu (n + 1)).pmf bx * (coinDist n).pmf c1 else 0
        else 0)
    · conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext c1; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bx0 _ => Finset.sum_congr rfl fun c1 _ => ?_
      by_cases hy : trapdoorOut bx0.1 bx0.2 c1 = y
      · simp only [hy, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      · simp [hy]
    · refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 (Nat.le_succ n))]
      · simp
      · intro bx0 _ hne; by_cases hy : trapdoorOut bx0.1 bx0.2 c1 = y <;> simp [hy, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

/-- For `n ≥ 2`, `d_nu (P.nu n) = n * P.mismatchRate`. -/
lemma StationaryJointProcess.d_nu_eq (P : StationaryJointProcess) {n : ℕ} (hn : 1 ≤ n) :
    d_nu (P.nu n) = (n : ℝ) * P.mismatchRate := by
  by_cases hn2 : 2 ≤ n
  · have hfb := P.flowBalanced n hn2
    have hd := flow_balance_d_nu hn2 (P.nu n) hfb
    rw [hd]
    congr 1
    -- Show `Pr_{nu n}(B ≠ X_0) = P.mismatchRate` by prefix consistency `1 ≤ n`
    unfold StationaryJointProcess.mismatchRate
    rw [← P.consistent_le hn]
    unfold ProbDist.map; dsimp only
    trans (∑ bx : Bool × (Fin n → Bool), ∑ bx1 : Bool × (Fin 1 → Bool),
        if bx1.1 ≠ bx1.2 0 then
          if (bx.1, vecPrefix bx.2 hn) = bx1 then (P.nu n).pmf bx else 0
        else 0)
    · refine Finset.sum_congr rfl fun bx _ => ?_
      rw [Finset.sum_eq_single (bx.1, vecPrefix bx.2 hn)]
      · have h0 : vecPrefix bx.2 hn 0 = bx.2 ⟨0, by omega⟩ := rfl
        simp only [↓reduceIte, h0]
      · intro bx1 _ hne; by_cases h1 : bx1.1 ≠ bx1.2 0 <;> simp [h1, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bx1 _ => ?_
      by_cases h1 : bx1.1 ≠ bx1.2 0
      · simp_rw [if_pos h1]; refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> rfl
      · simp_rw [if_neg h1]; simp
  · have hn1 : n = 1 := by omega
    subst hn1
    unfold d_nu StationaryJointProcess.mismatchRate
    simp only [Nat.cast_one, one_mul, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun bx _ => ?_
    have hb0 : belief bx.1 bx.2 (0 : Fin 1).castSucc = boolToReal bx.1 := rfl
    rw [hb0]
    cases bx.1 <;> cases bx.2 0 <;> simp [boolToReal]

/-- For every `n ≥ 1`, `H(U_n) ≤ n * C_TD + n * μ(P) + 5` (directly from Lemma 3). -/
lemma StationaryJointProcess.outEntropy_upper (P : StationaryJointProcess) {n : ℕ} (hn : 1 ≤ n) :
    shannonEntropy (P.outDist n) - (n : ℝ) * P.mismatchRate ≤ (n : ℝ) * C_TD + 5 := by
  have hF := lemma_joining_F_upper hn (P.nu n)
  unfold F_block at hF
  rw [P.d_nu_eq hn] at hF
  exact hF

/-- For every `n ≥ 1`, `H(U_{n+1}) / (n + 1) ≥ 0`. -/
lemma StationaryJointProcess.outEntropy_div_nonneg (P : StationaryJointProcess) (n : ℕ) :
    0 ≤ shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ) :=
  div_nonneg (shannonEntropy_nonneg _) (Nat.cast_nonneg _)

/-- Every stationary joint process satisfies `R(P) ≤ C_TD`. -/
theorem StationaryJointProcess.statRate_le_C_TD (P : StationaryJointProcess) :
    P.statRate ≤ C_TD := by
  unfold StationaryJointProcess.statRate StationaryJointProcess.outEntropyRate
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hbdd : BddBelow (Set.range fun n : ℕ => shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact P.outEntropy_div_nonneg n⟩
  have hinf : (⨅ n : ℕ, shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) ≤
      shannonEntropy (P.outDist (N + 1)) / ((N + 1 : ℕ) : ℝ) := ciInf_le hbdd N
  have hup := P.outEntropy_upper (Nat.succ_pos N)
  have hdiv : (shannonEntropy (P.outDist (N + 1)) - ((N + 1 : ℕ) : ℝ) * P.mismatchRate) / ((N + 1 : ℕ) : ℝ) ≤
      (((N + 1 : ℕ) : ℝ) * C_TD + 5) / ((N + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hup (le_of_lt hpos)
  have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
  have h1 : shannonEntropy (P.outDist (N + 1)) / ((N + 1 : ℕ) : ℝ) - P.mismatchRate ≤
      C_TD + 5 / ((N + 1 : ℕ) : ℝ) := by
    have hL : (shannonEntropy (P.outDist (N + 1)) - ((N + 1 : ℕ) : ℝ) * P.mismatchRate) / ((N + 1 : ℕ) : ℝ) =
        shannonEntropy (P.outDist (N + 1)) / ((N + 1 : ℕ) : ℝ) - P.mismatchRate := by field_simp [hne]
    have hR : (((N + 1 : ℕ) : ℝ) * C_TD + 5) / ((N + 1 : ℕ) : ℝ) = C_TD + 5 / ((N + 1 : ℕ) : ℝ) := by
      field_simp [hne]
    linarith
  have h5 : 5 / ((N + 1 : ℕ) : ℝ) ≤ ε := by
    have hN1 : 5 / ε < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (div_le_iff₀ hpos).mpr (by linarith [(div_lt_iff₀ hε).mp hN1])
  linarith

/-- **Excess entropy bound (Theorem 1(c), eq. `eq:excess_ent`)**:
Every stationary capacity-achieving process satisfies `0 ≤ H(U_1^k) - k h(U) ≤ 5` for every `k ≥ 1`. -/
theorem StationaryJointProcess.excess_entropy_bound (P : StationaryJointProcess)
    (hopt : P.statRate = C_TD) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ shannonEntropy (P.outDist k) - (k : ℝ) * P.outEntropyRate ∧
      shannonEntropy (P.outDist k) - (k : ℝ) * P.outEntropyRate ≤ 5 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have hbdd : BddBelow (Set.range fun n : ℕ => shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact P.outEntropy_div_nonneg n⟩
    have hinf := ciInf_le hbdd (k - 1)
    have hkm : k - 1 + 1 = k := by omega
    rw [hkm] at hinf
    have := mul_le_mul_of_nonneg_left hinf (le_of_lt hkpos)
    rw [mul_div_cancel₀ _ (ne_of_gt hkpos)] at this
    unfold StationaryJointProcess.outEntropyRate
    linarith
  · have hup := P.outEntropy_upper hk
    unfold StationaryJointProcess.statRate at hopt
    nlinarith

/-- For any stationary joint process and `k ≥ 2`, `H(Y_k | Y_1^{k-1}) ≤ H(U_k) / k` does not hold,
rather `H(Y_k | Y_1^{k-1}) ≤ H(Y_m | Y_1^{m-1})` for `m ≤ k`, and `H(U_k) ≥ k * H(Y_k | Y_1^{k-1})`. -/
lemma StationaryJointProcess.outEntropy_ge_mul_cond (P : StationaryJointProcess)
    {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * P.outCondEntropy k (by omega) ≤ shannonEntropy (P.outDist k) := by
  have hflow := (lemma_duality_flow_le_F hk (P.nu k) (P.flowBalanced k hk)).2.2
  have hd := flow_balance_d_nu hk (P.nu k) (P.flowBalanced k hk)
  unfold F_block flowObj StationaryJointProcess.outCondEntropy StationaryJointProcess.outDist at *
  rw [hd] at hflow
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := (le_div_iff₀ hkpos).mp hflow
  linarith

/-- Chain-rule upper bound for stationary outputs: for `2 ≤ m ≤ t`,
`H(U_t) ≤ (m - 1) + (t - (m - 1)) * H(Y_m | Y_1^{m-1})`. -/
lemma StationaryJointProcess.outEntropy_le_add_mul_cond (P : StationaryJointProcess)
    {m t : ℕ} (hm : 2 ≤ m) (ht : m ≤ t) :
    shannonEntropy (P.outDist t) ≤
      ((m - 1 : ℕ) : ℝ) + ((t - (m - 1) : ℕ) : ℝ) * P.outCondEntropy m (by omega) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases htm : m ≤ t
    · have hstep := entropy_prefix_step_le_slice (hk := (by omega : 1 ≤ m))
        (P.outDist (t + 1)) (t + 1 - m) (by omega : (t + 1 - m) + m ≤ t + 1)
      have hpref1 : shannonEntropy ((P.outDist (t + 1)).map (fun y => vecPrefix y (by omega : (t + 1 - m) + m ≤ t + 1))) =
          shannonEntropy (P.outDist (t + 1)) := by
        let e1 : (Fin (t + 1) → Bool) ≃ (Fin ((t + 1 - m) + m) → Bool) :=
          Equiv.arrowCongr (finCongr (by omega : t + 1 = (t + 1 - m) + m)) (Equiv.refl Bool)
        have hmap : (P.outDist (t + 1)).map (fun y => vecPrefix y (by omega : (t + 1 - m) + m ≤ t + 1)) =
            (P.outDist (t + 1)).map e1 := by
          congr 1
        rw [hmap, shannonEntropy_map_equiv]
      have hpref0 : shannonEntropy ((P.outDist (t + 1)).map (fun y => vecPrefix y (by omega : (t + 1 - m) + m - 1 ≤ t + 1))) =
          shannonEntropy (P.outDist t) := by
        let e0 : (Fin t → Bool) ≃ (Fin ((t + 1 - m) + m - 1) → Bool) :=
          Equiv.arrowCongr (finCongr (by omega : t = (t + 1 - m) + m - 1)) (Equiv.refl Bool)
        have hmap : (P.outDist (t + 1)).map (fun y => vecPrefix y (by omega : (t + 1 - m) + m - 1 ≤ t + 1)) =
            ((P.outDist (t + 1)).map vecInit).map e0 := by
          rw [map_comp_eq]; congr 1
        rw [hmap, P.outDist_init t, shannonEntropy_map_equiv]
      have hslice_eq : (P.outDist (t + 1)).map (fun y => vecSlice y (t + 1 - m) (by omega)) = P.outDist m := by
        have hshift_u : ∀ (u : ℕ) (hu : u + m ≤ t + 1),
            (P.outDist (t + 1)).map (fun y => vecSlice y u hu) = P.outDist m := by
          intro u
          induction u with
          | zero =>
            intro hu
            have hpre : ∀ (k : ℕ) (hk : m ≤ k),
                (P.outDist k).map (fun y => vecPrefix y hk) = P.outDist m := by
              intro k hk
              induction hk with
              | refl =>
                apply probDist_ext; intro y; unfold ProbDist.map; dsimp only
                rw [Finset.sum_eq_single y]
                · have hself : vecPrefix y le_rfl = y := funext fun i => rfl
                  simp [hself]
                · intro y' _ hne
                  have : vecPrefix y' le_rfl ≠ y := fun h => hne (funext fun i => congrFun h i)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              | @step r hmr ihr =>
                have hc : (fun y : Fin (r + 1) → Bool => vecPrefix y (Nat.le_succ_of_le hmr)) =
                    (fun y : Fin r → Bool => vecPrefix y hmr) ∘ vecInit := by
                  funext y i; rfl
                rw [hc, ← map_comp_eq, P.outDist_init r, ihr]
            have heq : (fun y : Fin (t + 1) → Bool => vecSlice y 0 hu) =
                (fun y : Fin (t + 1) → Bool => vecPrefix y (by omega : m ≤ t + 1)) := by
              funext y i; simp [vecSlice, vecPrefix]
            rw [heq, hpre (t + 1) (by omega)]
          | succ u ihu =>
            intro hu
            have hfb := flow_balance_out_shift (by omega : 2 ≤ t + 1) (P.nu (t + 1))
              (P.flowBalanced (t + 1) (by omega))
            have h1 : (fun y : Fin (t + 1) → Bool => vecSlice y (u + 1) hu) =
                (fun z : Fin t → Bool => vecSlice (k := m) z u (by omega)) ∘ vecTail := by
              funext y i; simp only [Function.comp, vecSlice, vecTail]; congr 1; exact Fin.ext (by simp; omega)
            have h2 : (fun y : Fin (t + 1) → Bool => vecSlice y u (by omega)) =
                (fun z : Fin t → Bool => vecSlice (k := m) z u (by omega)) ∘ vecInit := by
              funext y i; simp only [Function.comp, vecSlice, vecInit]
            rw [h1, ← map_comp_eq]
            unfold StationaryJointProcess.outDist at hfb ⊢
            rw [← hfb, map_comp_eq, ← h2]
            exact ihu (by omega)
        exact hshift_u (t + 1 - m) (by omega)
      rw [hpref1, hpref0, hslice_eq] at hstep
      have hih := ih htm
      have hsub : ((t + 1 - (m - 1) : ℕ) : ℝ) = ((t - (m - 1) : ℕ) : ℝ) + 1 := by
        have : t + 1 - (m - 1) = (t - (m - 1)) + 1 := by omega
        exact_mod_cast this
      rw [hsub]
      unfold StationaryJointProcess.outCondEntropy at *
      nlinarith
    · have htm_eq : t + 1 = m := by omega
      rw [htm_eq]
      have hsub : m - (m - 1) = 1 := by omega
      rw [hsub, Nat.cast_one, one_mul]
      unfold StationaryJointProcess.outCondEntropy
      have hbase : shannonEntropy ((P.outDist m).map (vecInit)) ≤ ((m - 1 : ℕ) : ℝ) := by
        calc shannonEntropy ((P.outDist m).map (vecInit))
            ≤ log2 (Fintype.card (Fin (m - 1) → Bool) : ℝ) := shannonEntropy_le_log2_card _
          _ = ((m - 1 : ℕ) : ℝ) := by
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
              unfold log2
              rw [Real.log_pow]
              have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
              exact mul_div_cancel_right₀ _ hlog2
      linarith

/-- `h(U) ≤ H(Y_m | Y_1^{m-1})` for every `m ≥ 2`. -/
lemma StationaryJointProcess.outEntropyRate_le_cond (P : StationaryJointProcess)
    {m : ℕ} (hm : 2 ≤ m) :
    P.outEntropyRate ≤ P.outCondEntropy m (by omega) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / ε + (m : ℝ))
  let n := max m N
  have hmn : m ≤ n := le_max_left _ _
  have hNn : N ≤ n := le_max_right _ _
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbdd : BddBelow (Set.range fun j : ℕ => shannonEntropy (P.outDist (j + 1)) / ((j + 1 : ℕ) : ℝ)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact P.outEntropy_div_nonneg j⟩
  have hinf : P.outEntropyRate ≤ shannonEntropy (P.outDist n) / (n : ℝ) := by
    have h := ciInf_le hbdd (n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hbn := P.outEntropy_le_add_mul_cond hm hmn
  have hcond_nn : 0 ≤ P.outCondEntropy m (by omega) := by
    unfold StationaryJointProcess.outCondEntropy
    have hle := shannonEntropy_map_le (vecInit) (P.outDist m)
    linarith
  have hsub_le : ((n - (m - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (m - 1)
  have h1 : shannonEntropy (P.outDist n) ≤ (m : ℝ) + (n : ℝ) * P.outCondEntropy m (by omega) := by
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  have hdiv : shannonEntropy (P.outDist n) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) + P.outCondEntropy m (by omega) := by
    have := div_le_div_of_nonneg_right h1 (le_of_lt hnpos)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hR : ((m : ℝ) + (n : ℝ) * P.outCondEntropy m (by omega)) / (n : ℝ) =
        (m : ℝ) / (n : ℝ) + P.outCondEntropy m (by omega) := by field_simp [hne]
    linarith
  have hm_eps : (m : ℝ) / (n : ℝ) ≤ ε := by
    have hN' : (m : ℝ) / ε < (n : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    exact (div_le_iff₀ hnpos).mpr (by linarith [(div_lt_iff₀ hε).mp hN'])
  linarith

/-- Conversely, `h(U) = ⨅ m ≥ 2, H(Y_m | Y_1^{m-1})`: specifically, if `∀ m ≥ 2, c ≤ H(Y_m | Y_1^{m-1})`,
then `c ≤ h(U)`. -/
lemma StationaryJointProcess.le_outEntropyRate_of_le_cond (P : StationaryJointProcess) {c : ℝ}
    (hc : ∀ (m : ℕ) (hm : 2 ≤ m), c ≤ P.outCondEntropy m (by omega)) :
    c ≤ P.outEntropyRate := by
  unfold StationaryJointProcess.outEntropyRate
  apply le_ciInf
  intro n
  by_cases hn : n = 0
  · subst hn
    simp only [zero_add, Nat.cast_one, div_one]
    have h2 := hc 2 le_rfl
    have hle : P.outCondEntropy 2 (by omega) ≤ shannonEntropy (P.outDist 1) := by
      -- `H(Y_2 | Y_1) = H(Y_1, Y_2) - H(Y_1) ≤ H(Y_2) = H(Y_1)` by subadditivity and stationarity!
      unfold StationaryJointProcess.outCondEntropy
      have hsub := shannonEntropy_subadd ((P.outDist 2).map (fun y => (y 0, y 1)))
      have heq : shannonEntropy ((P.outDist 2).map (fun y => (y 0, y 1))) = shannonEntropy (P.outDist 2) := by
        let e : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun y => (y 0, y 1)
            invFun := fun p i => if i = 0 then p.1 else p.2
            left_inv := fun y => by funext i; fin_cases i <;> rfl
            right_inv := fun ⟨a, b⟩ => rfl }
        exact shannonEntropy_map_equiv e (P.outDist 2)
      have hfst : shannonEntropy ((P.outDist 2).map (fun y => (y 0, y 1))).fst =
          shannonEntropy ((P.outDist 2).map (vecInit)) := by
        let e1 : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ => b, invFun := fun v => v 0,
            left_inv := fun _ => rfl, right_inv := fun v => funext fun i => by fin_cases i; rfl }
        rw [← shannonEntropy_map_equiv e1]
        congr 1; apply probDist_ext; intro v
        unfold ProbDist.fst ProbDist.map; dsimp only
        trans (∑ y : Fin 2 → Bool, if e1 (y 0) = v then (P.outDist 2).pmf y else 0)
        · trans (∑ y : Fin 2 → Bool, ∑ b1 : Bool, ∑ b2 : Bool,
              if e1 b1 = v then if (y 0, y 1) = (b1, b2) then (P.outDist 2).pmf y else 0 else 0)
          · conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b1 _ => by
              by_cases hb1 : e1 b1 = v
              · simp only [hb1, ↓reduceIte]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
              · simp only [hb1, ↓reduceIte, Finset.sum_const_zero]
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single (y 0)]
            · by_cases hy0 : e1 (y 0) = v
              · simp only [hy0, ↓reduceIte]
                rw [Finset.sum_eq_single (y 1)]
                · simp
                · intro b2 _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [hy0]
            · intro b1 _ hne
              by_cases hb1 : e1 b1 = v
              · simp only [hb1, ↓reduceIte]; apply Finset.sum_eq_zero; intro b2 _; simp [Ne.symm hne]
              · simp [hb1]
            · intro h; exact absurd (Finset.mem_univ _) h
        · refine Finset.sum_congr rfl fun y _ => ?_
          have heq : e1 (y 0) = vecInit y := funext fun i => by fin_cases i; rfl
          rw [heq]; split_ifs <;> rfl
      have hsnd : shannonEntropy ((P.outDist 2).map (fun y => (y 0, y 1))).snd =
          shannonEntropy (P.outDist 1) := by
        let e1 : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ => b, invFun := fun v => v 0,
            left_inv := fun _ => rfl, right_inv := fun v => funext fun i => by fin_cases i; rfl }
        rw [← shannonEntropy_map_equiv e1]
        have hfb := flow_balance_out_shift (by omega : 2 ≤ 2) (P.nu 2) (P.flowBalanced 2 le_rfl)
        have hinit := P.outDist_init 1
        unfold StationaryJointProcess.outDist at hfb hinit ⊢
        rw [← hinit, hfb]
        congr 1; apply probDist_ext; intro v
        unfold ProbDist.snd ProbDist.map; dsimp only
        trans (∑ y : Fin 2 → Bool, if e1 (y 1) = v then (Q_nu (P.nu 2)).pmf y else 0)
        · trans (∑ y : Fin 2 → Bool, ∑ b2 : Bool, ∑ b1 : Bool,
              if e1 b2 = v then if (y 0, y 1) = (b1, b2) then (Q_nu (P.nu 2)).pmf y else 0 else 0)
          · conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b2 _ => by
              by_cases hb2 : e1 b2 = v
              · simp only [hb2, ↓reduceIte]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
              · simp only [hb2, ↓reduceIte, Finset.sum_const_zero]
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single (y 1)]
            · by_cases hy1 : e1 (y 1) = v
              · simp only [hy1, ↓reduceIte]
                rw [Finset.sum_eq_single (y 0)]
                · simp
                · intro b1 _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [hy1]
            · intro b2 _ hne
              by_cases hb2 : e1 b2 = v
              · simp only [hb2, ↓reduceIte]; apply Finset.sum_eq_zero; intro b1 _; simp [Ne.symm hne]
              · simp [hb2]
            · intro h; exact absurd (Finset.mem_univ _) h
        · refine Finset.sum_congr rfl fun y _ => ?_
          have heq : e1 (y 1) = vecTail y := funext fun i => by fin_cases i; rfl
          rw [heq]; split_ifs <;> rfl
      linarith
    linarith
  · have hge := P.outEntropy_ge_mul_cond (show 2 ≤ n + 1 by omega)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hc2 := hc (n + 1) (by omega)
    exact (le_div_iff₀ hpos).mpr (by nlinarith)

/-! ### 3. Compact Convex Set `stationarySet` and Existence of Capacity-Achieving Process -/

/-- The set of stationary joint processes inside `ProcessSpace`. -/
def stationarySet : Set ProcessSpace :=
  { f | (∀ n bx, 0 ≤ f n bx) ∧
        (∀ n, ∑ bx : Bool × (Fin n → Bool), f n bx = 1) ∧
        (∀ n (bx : Bool × (Fin n → Bool)),
          ∑ bx' : Bool × (Fin (n + 1) → Bool),
            (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) = f n bx) ∧
        (∀ (n : ℕ) (hn : 2 ≤ n) (bs : Bool × (Fin (n - 1) → Bool)),
          (∑ bx : Bool × (Fin n → Bool),
            if vecTail bx.2 = bs.2 then
              f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0) =
          (∑ bx : Bool × (Fin n → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0)) }

/-- Reconstruct a `StationaryJointProcess` from a point `f ∈ stationarySet`. -/
def StationaryJointProcess.ofMem {f : ProcessSpace} (hf : f ∈ stationarySet) :
    StationaryJointProcess where
  nu n :=
    { pmf := f n
      nonneg := hf.1 n
      sum_one := hf.2.1 n }
  consistent n := by
    apply probDist_ext; intro bx
    show (ProbDist.map (fun (bx' : Bool × (Fin (n + 1) → Bool)) => (bx'.1, vecPrefix bx'.2 (Nat.le_succ n))) _).pmf bx = f n bx
    rw [← hf.2.2.1 n bx]
    unfold ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun bx' _ => by split_ifs <;> rfl
  flowBalanced n hn bs := hf.2.2.2 n hn bs

lemma StationaryJointProcess.toSpace_mem (P : StationaryJointProcess) :
    P.toSpace ∈ stationarySet := by
  refine ⟨fun n => (P.nu n).nonneg, fun n => (P.nu n).sum_one, ?_, ?_⟩
  · intro n bx
    have h := congrArg (fun Q => Q.pmf bx) (P.consistent n)
    change (∑ bx' : Bool × (Fin (n + 1) → Bool),
      if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then (P.nu (n + 1)).pmf bx' else 0) = (P.nu n).pmf bx
    rw [← h]; unfold ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun bx' _ => by split_ifs <;> rfl
  · intro n hn bs
    exact P.flowBalanced n hn bs

lemma stationarySet_isClosed : IsClosed stationarySet := by
  unfold stationarySet
  have h1 : IsClosed { f : ProcessSpace | ∀ n bx, 0 ≤ f n bx } := by
    rw [show { f : ProcessSpace | ∀ n bx, 0 ≤ f n bx } = ⋂ n, ⋂ bx, { f : ProcessSpace | 0 ≤ f n bx } by ext; simp]
    exact isClosed_iInter fun n => isClosed_iInter fun bx =>
      isClosed_le continuous_const (continuous_coord n bx)
  have h2 : IsClosed { f : ProcessSpace | ∀ n, ∑ bx : Bool × (Fin n → Bool), f n bx = 1 } := by
    rw [show { f : ProcessSpace | ∀ n, ∑ bx : Bool × (Fin n → Bool), f n bx = 1 } =
        ⋂ n, { f : ProcessSpace | ∑ bx : Bool × (Fin n → Bool), f n bx = 1 } by ext; simp]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_finset_sum_sp _ fun bx _ => continuous_coord n bx)
        continuous_const
  have h3 : IsClosed { f : ProcessSpace | ∀ n (bx : Bool × (Fin n → Bool)),
      ∑ bx' : Bool × (Fin (n + 1) → Bool),
        (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) = f n bx } := by
    rw [show { f : ProcessSpace | ∀ n (bx : Bool × (Fin n → Bool)),
        ∑ bx' : Bool × (Fin (n + 1) → Bool),
          (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) = f n bx } =
        ⋂ n, ⋂ (bx : Bool × (Fin n → Bool)), { f : ProcessSpace |
          ∑ bx' : Bool × (Fin (n + 1) → Bool),
            (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) = f n bx } by ext; simp]
    exact isClosed_iInter fun n => isClosed_iInter fun bx =>
      isClosed_eq
        (continuous_finset_sum_sp _ fun bx' _ => by
          by_cases h : (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx
          · have heq : (fun f : ProcessSpace =>
                if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) =
                fun f => f (n + 1) bx' := funext fun _ => if_pos h
            rw [heq]; exact continuous_coord (n + 1) bx'
          · have heq : (fun f : ProcessSpace =>
                if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) =
                fun _ => (0 : ℝ) := funext fun _ => if_neg h
            rw [heq]; exact continuous_const)
        (continuous_coord n bx)
  have h4 : IsClosed { f : ProcessSpace | ∀ (n : ℕ) (hn : 2 ≤ n) (bs : Bool × (Fin (n - 1) → Bool)),
      (∑ bx : Bool × (Fin n → Bool),
        if vecTail bx.2 = bs.2 then
          f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
        else 0) =
      (∑ bx : Bool × (Fin n → Bool),
        if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) } := by
    rw [show { f : ProcessSpace | ∀ (n : ℕ) (hn : 2 ≤ n) (bs : Bool × (Fin (n - 1) → Bool)),
        (∑ bx : Bool × (Fin n → Bool),
          if vecTail bx.2 = bs.2 then
            f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
          else 0) =
        (∑ bx : Bool × (Fin n → Bool),
          if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) } =
        ⋂ n, ⋂ (hn : 2 ≤ n), ⋂ (bs : Bool × (Fin (n - 1) → Bool)), { f : ProcessSpace |
          (∑ bx : Bool × (Fin n → Bool),
            if vecTail bx.2 = bs.2 then
              f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0) =
          (∑ bx : Bool × (Fin n → Bool),
            if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) } by ext; simp]
    exact isClosed_iInter fun n => isClosed_iInter fun hn => isClosed_iInter fun bs =>
      isClosed_eq
        (continuous_finset_sum_sp _ fun bx _ => by
          by_cases h : vecTail bx.2 = bs.2
          · have heq : (fun f : ProcessSpace =>
                if vecTail bx.2 = bs.2 then
                  f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) = fun f => f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ)) :=
              funext fun _ => if_pos h
            rw [heq]; exact (continuous_coord n bx).mul continuous_const
          · have heq : (fun f : ProcessSpace =>
                if vecTail bx.2 = bs.2 then
                  f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) = fun _ => (0 : ℝ) := funext fun _ => if_neg h
            rw [heq]; exact continuous_const)
        (continuous_finset_sum_sp _ fun bx _ => by
          by_cases h : bx.1 = bs.1 ∧ vecInit bx.2 = bs.2
          · have heq : (fun f : ProcessSpace =>
                if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) = fun f => f n bx :=
              funext fun _ => if_pos h
            rw [heq]; exact continuous_coord n bx
          · have heq : (fun f : ProcessSpace =>
                if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) = fun _ => (0 : ℝ) :=
              funext fun _ => if_neg h
            rw [heq]; exact continuous_const)
  exact h1.inter (h2.inter (h3.inter h4))

lemma stationarySet_isCompact : IsCompact stationarySet := by
  let box : Set ProcessSpace := Set.univ.pi fun n => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset stationarySet_isClosed ?_
  intro f hf n _ bx _
  refine ⟨hf.1 n bx, ?_⟩
  have hle : f n bx ≤ ∑ bx' : Bool × (Fin n → Bool), f n bx' :=
    Finset.single_le_sum (fun bx' _ => hf.1 n bx') (Finset.mem_univ bx)
  linarith [hf.2.1 n]

lemma stationarySet_convex : Convex ℝ stationarySet := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun n bx => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.1 n bx)) (mul_nonneg hb (hg.1 n bx)),
    fun n => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hf.2.1 n, hg.2.1 n]; linarith,
    fun n bx => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsplit : ∀ bx' : Bool × (Fin (n + 1) → Bool),
          (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then a * f (n + 1) bx' + b * g (n + 1) bx' else 0) =
          a * (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) +
          b * (if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then g (n + 1) bx' else 0) := by
        intro bx'; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hf.2.2.1 n bx, hg.2.2.1 n bx],
    fun n hn bs => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hL : (∑ bx : Bool × (Fin n → Bool),
          if vecTail bx.2 = bs.2 then
            (a * f n bx + b * g n bx) *
              (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
          else 0) =
          a * (∑ bx : Bool × (Fin n → Bool),
            if vecTail bx.2 = bs.2 then
              f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0) +
          b * (∑ bx : Bool × (Fin n → Bool),
            if vecTail bx.2 = bs.2 then
              g n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      have hR : (∑ bx : Bool × (Fin n → Bool),
          if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then a * f n bx + b * g n bx else 0) =
          a * (∑ bx : Bool × (Fin n → Bool), if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) +
          b * (∑ bx : Bool × (Fin n → Bool), if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then g n bx else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
      rw [hL, hR, hf.2.2.2 n hn bs, hg.2.2.2 n hn bs]⟩

/-- Convex combination of two `StationaryJointProcess`es. -/
def StationaryJointProcess.mix (P Q : StationaryJointProcess) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : StationaryJointProcess :=
  StationaryJointProcess.ofMem
    (stationarySet_convex P.toSpace_mem Q.toSpace_mem ha hb hab)

/-- Entropy of a binary mixture of two finite distributions lies within `[a H(P) + b H(Q), a H(P) + b H(Q) + 1]`. -/
lemma shannonEntropy_mix_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : ProbDist α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let M : ProbDist α :=
      { pmf := fun x => a * P.pmf x + b * Q.pmf x
        nonneg := fun x => add_nonneg (mul_nonneg ha (P.nonneg x)) (mul_nonneg hb (Q.nonneg x))
        sum_one := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, Q.sum_one]; linarith }
    a * shannonEntropy P + b * shannonEntropy Q ≤ shannonEntropy M ∧
      shannonEntropy M ≤ a * shannonEntropy P + b * shannonEntropy Q + 1 := by
  intro M
  -- Build the joint distribution `J` on `Bool × α` with `J(false, x) = a * P(x)`, `J(true, x) = b * Q(x)`!
  let J : ProbDist (Bool × α) :=
    { pmf := fun bx => if bx.1 then b * Q.pmf bx.2 else a * P.pmf bx.2
      nonneg := fun ⟨s, x⟩ => by cases s <;> simp [mul_nonneg ha (P.nonneg x), mul_nonneg hb (Q.nonneg x)]
      sum_one := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, P.sum_one, Q.sum_one]
        linarith }
  have hJsnd : J.snd = M := by
    apply probDist_ext; intro x
    unfold ProbDist.snd J M; dsimp only
    rw [Fintype.sum_bool]; simp; ring
  have hHcond : shannonEntropy J - shannonEntropy J.fst = a * shannonEntropy P + b * shannonEntropy Q := by
    have hJfst_f : J.fst.pmf false = a := by
      unfold ProbDist.fst J; dsimp only; simp [← Finset.mul_sum, P.sum_one]
    have hJfst_t : J.fst.pmf true = b := by
      unfold ProbDist.fst J; dsimp only; simp [← Finset.mul_sum, Q.sum_one]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, hJfst_f, hJfst_t]
    have hsplit : ∀ (c : ℝ) (hc : 0 ≤ c) (R : ProbDist α),
        ∑ x : α, negPLogP (c * R.pmf x) = negPLogP c + c * ∑ x : α, negPLogP (R.pmf x) := by
      intro c hc R
      by_cases hc0 : c = 0
      · subst hc0; simp [negPLogP]
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have ht : ∀ x : α, negPLogP (c * R.pmf x) = R.pmf x * negPLogP c + c * negPLogP (R.pmf x) := by
          intro x
          by_cases hx0 : R.pmf x = 0
          · simp [hx0, negPLogP]
          · have hxpos : 0 < R.pmf x := lt_of_le_of_ne (R.nonneg x) (Ne.symm hx0)
            have hmul : 0 < c * R.pmf x := mul_pos hcpos hxpos
            unfold negPLogP
            rw [if_neg (not_le.mpr hmul), if_neg (not_le.mpr hcpos), if_neg (not_le.mpr hxpos),
              log2_mul_pos hcpos hxpos]
            ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, R.sum_one, one_mul]
    simp only [J, ↓reduceIte, Bool.false_eq_true]
    rw [hsplit a ha P, hsplit b hb Q]
    ring
  have hMI_nn := mutualInfo_nonneg J
  unfold mutualInfo at hMI_nn
  rw [hJsnd] at hMI_nn
  have hJfst_le : shannonEntropy J.fst ≤ 1 := by
    calc shannonEntropy J.fst
        ≤ log2 (Fintype.card Bool : ℝ) := shannonEntropy_le_log2_card J.fst
      _ = 1 := by simp [log2, Real.log_pos (by norm_num : (1 : ℝ) < 2), div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  have hJ_le : shannonEntropy M ≤ shannonEntropy J := by
    have hmap : J.map Prod.snd = J.snd := by
      apply probDist_ext; intro y
      unfold ProbDist.map ProbDist.snd; dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have := shannonEntropy_map_le Prod.snd J
    rwa [hmap, hJsnd] at this
  constructor <;> linarith

/-- **Affineness of `statRate`**: `R(a P + b Q) = a R(P) + b R(Q)` for `a, b ≥ 0, a + b = 1`. -/
theorem StationaryJointProcess.statRate_mix (P Q : StationaryJointProcess) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (P.mix Q ha hb hab).statRate = a * P.statRate + b * Q.statRate := by
  have hmu : (P.mix Q ha hb hab).mismatchRate = a * P.mismatchRate + b * Q.mismatchRate := by
    unfold StationaryJointProcess.mismatchRate StationaryJointProcess.mix StationaryJointProcess.ofMem
    dsimp only
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, StationaryJointProcess.toSpace]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bx _ => by split_ifs <;> ring
  have hout : ∀ n : ℕ, ((P.mix Q ha hb hab).outDist n).pmf =
      fun y => a * (P.outDist n).pmf y + b * (Q.outDist n).pmf y := by
    intro n; funext y
    unfold StationaryJointProcess.outDist StationaryJointProcess.mix StationaryJointProcess.ofMem
      Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod
    dsimp only
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, StationaryJointProcess.toSpace]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  -- Now compare `outEntropyRate` via `shannonEntropy_mix_bounds`!
  have hh : (P.mix Q ha hb hab).outEntropyRate = a * P.outEntropyRate + b * Q.outEntropyRate := by
    apply le_antisymm
    · -- `h(M) ≤ a h(P) + b h(Q)`
      apply le_of_forall_pos_le_add; intro ε hε
      -- Pick `n` large enough that `1/(n+1) ≤ ε/3`, `H(U_P, n)/(n+1) ≤ h(P) + ε/3`, `H(U_Q, n)/(n+1) ≤ h(Q) + ε/3`
      -- Even simpler: for any `n`, `h(M) ≤ H(M_{n+1})/(n+1) ≤ a H(P_{n+1})/(n+1) + b H(Q_{n+1})/(n+1) + 1/(n+1)`
      -- Wait: `H(P_n)/n` is decreasing/subadditive, actually `H(P_n)/n → h(P)`!
      -- Even better: for any `m ≥ 2`, `H(P_n)/n ≤ H(Y_m|Y_1^{m-1}) + m/n`, and `h(P) = inf_m H(Y_m|Y_1^{m-1})`!
      -- Let's use: `∀ k, h(M) ≤ H(M_k)/k`, and pick `k` via `a * (H(P_k)/k - h(P)) + b * (H(Q_k)/k - h(Q))`?
      -- Wait: we only need `H(P_{k+1})/(k+1) ≤ h(P) + ε/3` AND `H(Q_{k+1})/(k+1) ≤ h(Q) + ε/3` simultaneously!
      -- That holds for all sufficiently large `k` because `H(P_k)/k` is subadditive (or bounded by `h(P) + m/k` for any `m` with `H(Y_m|Y_1^{m-1}) ≤ h(P) + ε/6`)!
      have hconv : ∀ R : StationaryJointProcess, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
          shannonEntropy (R.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ) ≤ R.outEntropyRate + δ := by
        intro R δ hδ
        -- Since `h(R) = ⨅ m ≥ 2, H(Y_m | Y_1^{m-1})` (by `le_outEntropyRate_of_le_cond`),
        -- there exists `m ≥ 2` with `R.outCondEntropy m ≤ h(R) + δ/2`!
        have hex : ∃ m : ℕ, ∃ hm : 2 ≤ m, R.outCondEntropy m (by omega) < R.outEntropyRate + δ / 2 := by
          by_contra hall
          push_neg at hall
          have hge := R.le_outEntropyRate_of_le_cond (fun m hm => hall m hm)
          linarith
        obtain ⟨m, hm, hm_lt⟩ := hex
        obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / (δ / 2) + (m : ℝ))
        refine ⟨max m N, fun n hn => ?_⟩
        have hmn : m ≤ n + 1 := by omega
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hbn := R.outEntropy_le_add_mul_cond hm hmn
        have hcond_nn : 0 ≤ R.outCondEntropy m (by omega) := by
          unfold StationaryJointProcess.outCondEntropy
          have hle := shannonEntropy_map_le (vecInit) (R.outDist m)
          linarith
        have hsub_le : ((n + 1 - (m - 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le (n + 1) (m - 1)
        have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have h1 : shannonEntropy (R.outDist (n + 1)) ≤
            (m : ℝ) + ((n + 1 : ℕ) : ℝ) * R.outCondEntropy m (by omega) := by nlinarith
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hpos)
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
        have hR : ((m : ℝ) + ((n + 1 : ℕ) : ℝ) * R.outCondEntropy m (by omega)) / ((n + 1 : ℕ) : ℝ) =
            (m : ℝ) / ((n + 1 : ℕ) : ℝ) + R.outCondEntropy m (by omega) := by field_simp [hne]
        have hm_eps : (m : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ δ / 2 := by
          have hN' : (m : ℝ) / (δ / 2) < ((n + 1 : ℕ) : ℝ) := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right m N) hn
            push_cast; linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
          exact (div_le_iff₀ hpos).mpr (by linarith [(div_lt_iff₀ (by linarith : 0 < δ / 2)).mp hN'])
        linarith
      obtain ⟨N1, hN1⟩ := hconv P (ε / 3) (by linarith)
      obtain ⟨N2, hN2⟩ := hconv Q (ε / 3) (by linarith)
      obtain ⟨N3, hN3⟩ := exists_nat_gt (3 / ε)
      let n := max (max N1 N2) N3
      have h1 := hN1 n (le_trans (le_max_left _ _) (le_max_left _ _))
      have h2 := hN2 n (le_trans (le_max_right _ _) (le_max_left _ _))
      have h3 : 1 / ((n + 1 : ℕ) : ℝ) ≤ ε / 3 := by
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hN3' : 3 / ε < ((n + 1 : ℕ) : ℝ) := by
          have : (N3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N1 N2) N3
          push_cast; linarith
        exact (div_le_iff₀ hpos).mpr (by linarith [(div_lt_iff₀ hε).mp hN3'])
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hbdd : BddBelow (Set.range fun j : ℕ => shannonEntropy ((P.mix Q ha hb hab).outDist (j + 1)) / ((j + 1 : ℕ) : ℝ)) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact (P.mix Q ha hb hab).outEntropy_div_nonneg j⟩
      have hinf := ciInf_le hbdd n
      have hmix := (shannonEntropy_mix_bounds (P.outDist (n + 1)) (Q.outDist (n + 1)) ha hb hab).2
      have hMeq : (P.mix Q ha hb hab).outDist (n + 1) =
          { pmf := fun y => a * (P.outDist (n + 1)).pmf y + b * (Q.outDist (n + 1)).pmf y
            nonneg := fun y => add_nonneg (mul_nonneg ha ((P.outDist (n + 1)).nonneg y))
              (mul_nonneg hb ((Q.outDist (n + 1)).nonneg y))
            sum_one := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              (P.outDist (n + 1)).sum_one, (Q.outDist (n + 1)).sum_one]; linarith } :=
        probDist_ext fun y => congrFun (hout (n + 1)) y
      rw [← hMeq] at hmix
      have hdiv := div_le_div_of_nonneg_right hmix (le_of_lt hpos)
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
      have hR : (a * shannonEntropy (P.outDist (n + 1)) + b * shannonEntropy (Q.outDist (n + 1)) + 1) / ((n + 1 : ℕ) : ℝ) =
          a * (shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) +
          b * (shannonEntropy (Q.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) + 1 / ((n + 1 : ℕ) : ℝ) := by
        field_simp [hne]
      have hsum : a * (P.outEntropyRate + ε / 3) + b * (Q.outEntropyRate + ε / 3) =
          a * P.outEntropyRate + b * Q.outEntropyRate + ε / 3 := by
        calc a * (P.outEntropyRate + ε / 3) + b * (Q.outEntropyRate + ε / 3)
            = a * P.outEntropyRate + b * Q.outEntropyRate + (a + b) * (ε / 3) := by ring
          _ = a * P.outEntropyRate + b * Q.outEntropyRate + ε / 3 := by rw [hab, one_mul]
      unfold StationaryJointProcess.outEntropyRate at *
      nlinarith
    · -- `a h(P) + b h(Q) ≤ h(M)`
      unfold StationaryJointProcess.outEntropyRate
      apply le_ciInf; intro n
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hmix := (shannonEntropy_mix_bounds (P.outDist (n + 1)) (Q.outDist (n + 1)) ha hb hab).1
      have hMeq : (P.mix Q ha hb hab).outDist (n + 1) =
          { pmf := fun y => a * (P.outDist (n + 1)).pmf y + b * (Q.outDist (n + 1)).pmf y
            nonneg := fun y => add_nonneg (mul_nonneg ha ((P.outDist (n + 1)).nonneg y))
              (mul_nonneg hb ((Q.outDist (n + 1)).nonneg y))
            sum_one := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              (P.outDist (n + 1)).sum_one, (Q.outDist (n + 1)).sum_one]; linarith } :=
        probDist_ext fun y => congrFun (hout (n + 1)) y
      rw [← hMeq] at hmix
      have hbddP : BddBelow (Set.range fun j : ℕ => shannonEntropy (P.outDist (j + 1)) / ((j + 1 : ℕ) : ℝ)) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact P.outEntropy_div_nonneg j⟩
      have hbddQ : BddBelow (Set.range fun j : ℕ => shannonEntropy (Q.outDist (j + 1)) / ((j + 1 : ℕ) : ℝ)) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact Q.outEntropy_div_nonneg j⟩
      have hP := ciInf_le hbddP n
      have hQ := ciInf_le hbddQ n
      have hdiv := div_le_div_of_nonneg_right hmix (le_of_lt hpos)
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
      have hL : (a * shannonEntropy (P.outDist (n + 1)) + b * shannonEntropy (Q.outDist (n + 1))) / ((n + 1 : ℕ) : ℝ) =
          a * (shannonEntropy (P.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) +
          b * (shannonEntropy (Q.outDist (n + 1)) / ((n + 1 : ℕ) : ℝ)) := by field_simp [hne]
      nlinarith
  unfold StationaryJointProcess.statRate
  linarith

/-! ### 4. Existence of a Stationary Optimizer and Krein–Milman Extremal Optimizer (Theorem 1(b)) -/

/-- Auxiliary continuous functional `Φ_m(f) = H(Y_m | Y_1^{m-1}) - Pr(B ≠ X_1)` on `ProcessSpace`
for `m ≥ 2` (defined directly from `f m` via `negPLogP`). -/
noncomputable def condRateAt (m : ℕ) (hm : 2 ≤ m) (f : ProcessSpace) : ℝ :=
  let outPmf : (Fin m → Bool) → ℝ := fun y =>
    ∑ bx : Bool × (Fin m → Bool), ∑ c : Fin m → Bool,
      if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0
  let initPmf : (Fin (m - 1) → Bool) → ℝ := fun y1 =>
    ∑ y : Fin m → Bool, if vecInit y = y1 then outPmf y else 0
  (∑ y : Fin m → Bool, negPLogP (outPmf y)) -
    (∑ y1 : Fin (m - 1) → Bool, negPLogP (initPmf y1)) -
    (∑ bx : Bool × (Fin m → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then f m bx else 0)

lemma continuous_negPLogP_local : Continuous negPLogP := by
  have h2 : negPLogP = fun p => if p ≤ 0 then 0 else -(p * Real.log p) / Real.log 2 := by
    funext p; unfold negPLogP log2; split_ifs <;> ring
  rw [h2]
  have hc : Continuous (fun p : ℝ => -(p * Real.log p) / Real.log 2) :=
    (Real.continuous_mul_log.neg).div_const _
  exact continuous_const.if_le hc continuous_id continuous_const (fun p hp => by simp [hp])

lemma continuous_condRateAt (m : ℕ) (hm : 2 ≤ m) : Continuous (condRateAt m hm) := by
  unfold condRateAt
  have hout : ∀ y : Fin m → Bool, Continuous (fun f : ProcessSpace =>
      ∑ bx : Bool × (Fin m → Bool), ∑ c : Fin m → Bool,
        if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0) := fun y =>
    continuous_finset_sum_sp _ fun bx _ => continuous_finset_sum_sp _ fun c _ => by
      by_cases h : trapdoorOut bx.1 bx.2 c = y
      · have heq : (fun f : ProcessSpace =>
            if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0) =
            fun f : ProcessSpace => f m bx * (coinDist m).pmf c := funext fun _ => if_pos h
        rw [heq]
        exact (continuous_coord m bx).mul continuous_const
      · have heq : (fun f : ProcessSpace =>
            if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0) =
            fun _ : ProcessSpace => (0 : ℝ) := funext fun _ => if_neg h
        rw [heq]; exact continuous_const
  have hinit : ∀ y1 : Fin (m - 1) → Bool, Continuous (fun f : ProcessSpace =>
      ∑ y : Fin m → Bool, if vecInit y = y1 then
        ∑ bx : Bool × (Fin m → Bool), ∑ c : Fin m → Bool,
          if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0
      else 0) := fun y1 =>
    continuous_finset_sum_sp _ fun y _ => by
      by_cases h : vecInit y = y1
      · simp only [h, ↓reduceIte]; exact hout y
      · simp only [h, ↓reduceIte]; exact continuous_const
  have hmis : Continuous (fun f : ProcessSpace =>
      ∑ bx : Bool × (Fin m → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then f m bx else 0) :=
    continuous_finset_sum_sp _ fun bx _ => by
      by_cases h : bx.1 ≠ bx.2 ⟨0, by omega⟩
      · have heq : (fun f : ProcessSpace =>
            if bx.1 ≠ bx.2 ⟨0, by omega⟩ then f m bx else 0) =
            fun f : ProcessSpace => f m bx := funext fun _ => if_pos h
        rw [heq]; exact continuous_coord m bx
      · have heq : (fun f : ProcessSpace =>
            if bx.1 ≠ bx.2 ⟨0, by omega⟩ then f m bx else 0) =
            fun _ : ProcessSpace => (0 : ℝ) := funext fun _ => if_neg h
        rw [heq]; exact continuous_const
  exact ((continuous_finset_sum_sp _ fun y _ => continuous_negPLogP_local.comp (hout y)).sub
    (continuous_finset_sum_sp _ fun y1 _ => continuous_negPLogP_local.comp (hinit y1))).sub hmis

lemma condRateAt_eq_flowObj {m : ℕ} (hm : 2 ≤ m) (f : ProcessSpace)
    (ν : ProbDist (Bool × (Fin m → Bool))) (hfm : f m = ν.pmf) :
    condRateAt m hm f = flowObj (by omega) ν := by
  have hQ : ∀ y : Fin m → Bool,
      (Q_nu ν).pmf y = ∑ bx : Bool × (Fin m → Bool), ∑ c : Fin m → Bool,
        if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0 := by
    intro y
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single bx]
    · simp only [hfm, Prod.mk.injEq, true_and]
    · intro bx' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQinit : ∀ y1 : Fin (m - 1) → Bool,
      ((Q_nu ν).map vecInit).pmf y1 = ∑ y : Fin m → Bool,
        if vecInit y = y1 then
          ∑ bx : Bool × (Fin m → Bool), ∑ c : Fin m → Bool,
            if trapdoorOut bx.1 bx.2 c = y then f m bx * (coinDist m).pmf c else 0
        else 0 := by
    intro y1; unfold ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun y _ => by
      by_cases h : vecInit y = y1
      · simp only [h, ↓reduceIte, hQ y]
      · simp [h]
  unfold condRateAt flowObj shannonEntropy
  simp_rw [hQ, hQinit, hfm]

lemma condRateAt_of_mem {m : ℕ} (hm : 2 ≤ m) (P : StationaryJointProcess) :
    condRateAt m hm P.toSpace = P.outCondEntropy m (by omega) - P.mismatchRate := by
  rw [condRateAt_eq_flowObj hm P.toSpace (P.nu m) rfl]
  unfold flowObj StationaryJointProcess.outCondEntropy StationaryJointProcess.outDist
  have hmis : (∑ bx : Bool × (Fin m → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (P.nu m).pmf bx else 0) =
      P.mismatchRate := by
    have hd1 := P.d_nu_eq (by omega : 1 ≤ m)
    have hd2 := flow_balance_d_nu hm (P.nu m) (P.flowBalanced m hm)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  rw [hmis]

/-- **Existence of a stationary capacity-achieving joint process (Theorem 1(b), part 1)**. -/
theorem exists_stationary_capacity_achieving :
    ∃ P : StationaryJointProcess, P.statRate = C_TD := by
  -- For each `k ≥ 2`, choose a flow-balanced maximizer `ν_k ∈ F_k` attaining `ρ_k^*`.
  have hex_k : ∀ k : ℕ, ∃ ν : ProbDist (Bool × (Fin (k + 2) → Bool)),
      IsFlowBalanced (by omega : 1 ≤ k + 2) ν ∧ flowObj (by omega : 1 ≤ k + 2) ν = rho_k_star (k + 2) (by omega) := by
    intro k
    obtain ⟨ν, h1, h2, _⟩ := lemma_duality_max (by omega : 2 ≤ k + 2)
    exact ⟨ν, h1, h2.symm⟩
  choose νk hνk_fb hνk_opt using hex_k
  -- Embed `νk k` into the compact box `[0, 1]^I` by taking prefix marginals for `n ≤ k + 2`,
  -- and uniform distribution for `n > k + 2`.
  let seq : ℕ → ProcessSpace := fun k n =>
    if h : n ≤ k + 2 then ((νk k).map (fun bx => (bx.1, vecPrefix bx.2 h))).pmf
    else (ProbDist.uniform : ProbDist (Bool × (Fin n → Bool))).pmf
  let box : Set ProcessSpace := Set.univ.pi fun n => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hseq_mem : ∀ k, seq k ∈ box := by
    intro k n _ bx _
    unfold seq; split_ifs with h
    · let Q := (νk k).map (fun bx => (bx.1, vecPrefix bx.2 h))
      exact ⟨Q.nonneg bx, by
        have hle := Finset.single_le_sum (fun x _ => Q.nonneg x) (Finset.mem_univ bx)
        linarith [Q.sum_one]⟩
    · let U : ProbDist (Bool × (Fin n → Bool)) := ProbDist.uniform
      exact ⟨U.nonneg bx, by
        have hle := Finset.single_le_sum (fun x _ => U.nonneg x) (Finset.mem_univ bx)
        linarith [U.sum_one]⟩
  obtain ⟨f, _, hf_cluster⟩ := hbox.exists_clusterPt (f := Filter.map seq Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hseq_mem)))
  -- Helper: any continuous equality holding eventually along `seq` holds at the cluster point `f`!
  have hcluster_eq : ∀ {g₁ g₂ : ProcessSpace → ℝ}, Continuous g₁ → Continuous g₂ →
      (∀ᶠ k in Filter.atTop, g₁ (seq k) = g₂ (seq k)) → g₁ f = g₂ f := by
    intro g₁ g₂ hg₁ hg₂ hev
    have hcl : IsClosed { x : ProcessSpace | g₁ x = g₂ x } := isClosed_eq hg₁ hg₂
    have hmem : f ∈ closure { x : ProcessSpace | g₁ x = g₂ x } :=
      mem_closure_iff_clusterPt.mpr (hf_cluster.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev)))
    rwa [hcl.closure_eq] at hmem
  have hcluster_le : ∀ {g₁ g₂ : ProcessSpace → ℝ}, Continuous g₁ → Continuous g₂ →
      (∀ᶠ k in Filter.atTop, g₁ (seq k) ≤ g₂ (seq k)) → g₁ f ≤ g₂ f := by
    intro g₁ g₂ hg₁ hg₂ hev
    have hcl : IsClosed { x : ProcessSpace | g₁ x ≤ g₂ x } := isClosed_le hg₁ hg₂
    have hmem : f ∈ closure { x : ProcessSpace | g₁ x ≤ g₂ x } :=
      mem_closure_iff_clusterPt.mpr (hf_cluster.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev)))
    rwa [hcl.closure_eq] at hmem
  -- Verify `f ∈ stationarySet`!
  have hf_stat : f ∈ stationarySet := by
    refine ⟨fun n bx => ?_, fun n => ?_, fun n bx => ?_, fun n hn bs => ?_⟩
    · exact hcluster_le (g₁ := fun _ => (0 : ℝ)) continuous_const (continuous_coord n bx)
        (Filter.Eventually.of_forall fun k => (hseq_mem k n (Set.mem_univ _) bx (Set.mem_univ _)).1)
    · exact hcluster_eq (continuous_finset_sum_sp _ fun bx _ => continuous_coord n bx)
        continuous_const
        (Filter.Eventually.of_forall fun k => by
          by_cases h : n ≤ k + 2
          · simp only [seq, h, ↓reduceDIte]
            exact ProbDist.sum_one ((νk k).map (fun bx => (bx.1, vecPrefix bx.2 h)))
          · simp only [seq, h, ↓reduceDIte]
            exact ProbDist.sum_one (ProbDist.uniform : ProbDist (Bool × (Fin n → Bool))))
    · apply hcluster_eq
        (continuous_finset_sum_sp _ fun bx' _ => by
          by_cases h : (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx
          · have heq : (fun f : ProcessSpace =>
                if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) =
                fun f => f (n + 1) bx' := funext fun _ => if_pos h
            rw [heq]; exact continuous_coord (n + 1) bx'
          · have heq : (fun f : ProcessSpace =>
                if (bx'.1, vecPrefix bx'.2 (Nat.le_succ n)) = bx then f (n + 1) bx' else 0) =
                fun _ => (0 : ℝ) := funext fun _ => if_neg h
            rw [heq]; exact continuous_const)
        (continuous_coord n bx)
      rw [Filter.eventually_atTop]
      refine ⟨n, fun k hk => ?_⟩
      have h1 : n + 1 ≤ k + 2 := by omega
      have h2 : n ≤ k + 2 := by omega
      simp only [seq, h1, h2, ↓reduceDIte]
      have hcomp : ((νk k).map (fun bx' => (bx'.1, vecPrefix bx'.2 h1))).map
          (fun bx' => (bx'.1, vecPrefix bx'.2 (Nat.le_succ n))) =
          (νk k).map (fun bx' => (bx'.1, vecPrefix bx'.2 h2)) := by
        rw [map_comp_eq]; rfl
      have hpmf := congrArg (fun Q => Q.pmf bx) hcomp
      rw [← hpmf]; unfold ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun bx' _ => by split_ifs <;> rfl
    · apply hcluster_eq
        (continuous_finset_sum_sp _ fun bx _ => by
          by_cases h : vecTail bx.2 = bs.2
          · have heq : (fun f : ProcessSpace =>
                if vecTail bx.2 = bs.2 then
                  f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) = fun f => f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ)) :=
              funext fun _ => if_pos h
            rw [heq]; exact (continuous_coord n bx).mul continuous_const
          · have heq : (fun f : ProcessSpace =>
                if vecTail bx.2 = bs.2 then
                  f n bx * (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0) = fun _ => (0 : ℝ) := funext fun _ => if_neg h
            rw [heq]; exact continuous_const)
        (continuous_finset_sum_sp _ fun bx _ => by
          by_cases h : bx.1 = bs.1 ∧ vecInit bx.2 = bs.2
          · have heq : (fun f : ProcessSpace =>
                if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) = fun f => f n bx :=
              funext fun _ => if_pos h
            rw [heq]; exact continuous_coord n bx
          · have heq : (fun f : ProcessSpace =>
                if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then f n bx else 0) = fun _ => (0 : ℝ) :=
              funext fun _ => if_neg h
            rw [heq]; exact continuous_const)
      rw [Filter.eventually_atTop]
      refine ⟨n, fun k hk => ?_⟩
      have h1 : n ≤ k + 2 := by omega
      simp only [seq, h1, ↓reduceDIte]
      have hfb_k := hνk_fb k
      have hL : (∑ bx : Bool × (Fin n → Bool),
          if vecTail bx.2 = bs.2 then
            ((νk k).map (fun p => (p.1, vecPrefix p.2 h1))).pmf bx *
              (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
          else 0) =
        ∑ bx' : Bool × (Fin (k + 2 - 1) → Bool),
          if bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2 then
            flowOut (by omega : 1 ≤ k + 2) (νk k) bx'
          else 0 := by
        unfold ProbDist.map flowOut; dsimp only
        trans (∑ p : Bool × (Fin (k + 2) → Bool),
            if vecPrefix (vecTail p.2) (by omega : n - 1 ≤ k + 2 - 1) = bs.2 then
              (νk k).pmf p *
                (if p.1 = p.2 ⟨0, by omega⟩ then (if p.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
            else 0)
        · trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ bx : Bool × (Fin n → Bool),
              if vecTail bx.2 = bs.2 then
                if (p.1, vecPrefix p.2 h1) = bx then
                  (νk k).pmf p *
                    (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = bs.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0
              else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun bx _ => ?_
            by_cases h : vecTail bx.2 = bs.2
            · simp only [h, ↓reduceIte, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
            · simp [h]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1, vecPrefix p.2 h1)]
            · have ht : vecTail (vecPrefix p.2 h1) =
                  vecPrefix (vecTail p.2) (by omega : n - 1 ≤ k + 2 - 1) := by funext i; rfl
              have h0 : vecPrefix p.2 h1 ⟨0, by omega⟩ = p.2 ⟨0, by omega⟩ := rfl
              simp [ht, h0]
            · intro bx _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · symm
          trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ bx' : Bool × (Fin (k + 2 - 1) → Bool),
              if bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2 then
                if vecTail p.2 = bx'.2 then
                  (νk k).pmf p *
                    (if p.1 = p.2 ⟨0, by omega⟩ then (if p.1 = bx'.1 then (1 : ℝ) else 0) else (1 / 2 : ℝ))
                else 0
              else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun bx' _ => by
              by_cases h : bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2
              · simp only [h, ↓reduceIte]; refine Finset.sum_congr rfl fun p _ => by
                  by_cases ht : vecTail p.2 = bx'.2 <;> simp [ht]
              · simp [h]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (bs.1, vecTail p.2)]
            · simp
            · intro bx' _ hne
              by_cases h1' : bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2
              · have h2' : vecTail p.2 ≠ bx'.2 := fun heq => hne (Prod.ext h1'.1 heq.symm)
                simp [h1', h2']
              · simp [h1']
            · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (∑ bx : Bool × (Fin n → Bool),
          if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
            ((νk k).map (fun p => (p.1, vecPrefix p.2 h1))).pmf bx
          else 0) =
        ∑ bx' : Bool × (Fin (k + 2 - 1) → Bool),
          if bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2 then
            flowIn (νk k) bx'
          else 0 := by
        unfold ProbDist.map flowIn; dsimp only
        trans (∑ p : Bool × (Fin (k + 2) → Bool),
            if p.1 = bs.1 ∧ vecPrefix (vecInit p.2) (by omega : n - 1 ≤ k + 2 - 1) = bs.2 then
              (νk k).pmf p
            else 0)
        · trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ bx : Bool × (Fin n → Bool),
              if bx.1 = bs.1 ∧ vecInit bx.2 = bs.2 then
                if (p.1, vecPrefix p.2 h1) = bx then (νk k).pmf p else 0
              else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun bx _ => by
              by_cases h : bx.1 = bs.1 ∧ vecInit bx.2 = bs.2
              · simp only [h, ↓reduceIte]; refine Finset.sum_congr rfl fun p _ => by
                  by_cases ht : (p.1, vecPrefix p.2 h1) = bx <;> simp [ht]
              · simp [h]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1, vecPrefix p.2 h1)]
            · have hi : vecInit (vecPrefix p.2 h1) =
                  vecPrefix (vecInit p.2) (by omega : n - 1 ≤ k + 2 - 1) := by funext i; rfl
              simp [hi]
            · intro bx _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · symm
          trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ bx' : Bool × (Fin (k + 2 - 1) → Bool),
              if bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2 then
                if p.1 = bx'.1 ∧ vecInit p.2 = bx'.2 then (νk k).pmf p else 0
              else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun bx' _ => by
              by_cases h : bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2
              · simp only [h, ↓reduceIte]; refine Finset.sum_congr rfl fun p _ => by
                  by_cases ht : p.1 = bx'.1 ∧ vecInit p.2 = bx'.2 <;> simp [ht]
              · simp [h]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1, vecInit p.2)]
            · simp
            · intro bx' _ hne
              by_cases h : bx'.1 = bs.1 ∧ vecPrefix bx'.2 (by omega : n - 1 ≤ k + 2 - 1) = bs.2
              · have hne' : ¬ (p.1 = bx'.1 ∧ vecInit p.2 = bx'.2) := fun ⟨a, b⟩ => hne (Prod.ext a.symm b.symm)
                rw [if_pos h, if_neg hne']
              · rw [if_neg h]
            · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
      refine Finset.sum_congr rfl fun bx' _ => by rw [hfb_k bx']
  -- Let `P := ofMem hf_stat`. Show `∀ m ≥ 2, C_TD ≤ condRateAt m hm f`!
  let P := StationaryJointProcess.ofMem hf_stat
  have hcond_ge : ∀ (m : ℕ) (hm : 2 ≤ m), C_TD ≤ P.outCondEntropy m (by omega) - P.mismatchRate := by
    intro m hm
    rw [← condRateAt_of_mem hm P]
    have hto : P.toSpace = f := rfl
    rw [hto]
    apply hcluster_le continuous_const (continuous_condRateAt m hm)
    rw [Filter.eventually_atTop]
    refine ⟨m, fun k hk => ?_⟩
    have hmk : m ≤ k + 2 := by omega
    have hseq_m : seq k m = ((νk k).map (fun bx => (bx.1, vecPrefix bx.2 hmk))).pmf := by
      simp [seq, hmk]
    rw [condRateAt_eq_flowObj hm (seq k) ((νk k).map (fun bx => (bx.1, vecPrefix bx.2 hmk))) hseq_m]
    -- Show `flowObj hm (prefix_m (νk k)) ≥ flowObj (k + 2) (νk k) = rho_k_star (k + 2) ≥ C_TD`!
    have hge_opt : flowObj (by omega : 1 ≤ k + 2) (νk k) ≤
        flowObj (by omega : 1 ≤ m) ((νk k).map (fun bx => (bx.1, vecPrefix bx.2 hmk))) := by
      -- Same mismatch probability (at step 0), and `H(Y_m | Y_1^{m-1}) ≥ H(Y_{k+2} | Y_1^{k+1})` by conditioning!
      unfold flowObj
      have hmis_eq : (∑ bx : Bool × (Fin m → Bool),
            if bx.1 ≠ bx.2 ⟨0, by omega⟩ then ((νk k).map (fun p => (p.1, vecPrefix p.2 hmk))).pmf bx else 0) =
          ∑ bx : Bool × (Fin (k + 2) → Bool), if bx.1 ≠ bx.2 ⟨0, by omega⟩ then (νk k).pmf bx else 0 := by
        unfold ProbDist.map; dsimp only
        trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ bx : Bool × (Fin m → Bool),
            if bx.1 ≠ bx.2 ⟨0, by omega⟩ then
              if (p.1, vecPrefix p.2 hmk) = bx then (νk k).pmf p else 0
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bx _ => ?_
          by_cases h : bx.1 ≠ bx.2 ⟨0, by omega⟩
          · simp_rw [if_pos h]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
          · simp_rw [if_neg h]; simp
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (p.1, vecPrefix p.2 hmk)]
          · have h0 : vecPrefix p.2 hmk ⟨0, by omega⟩ = p.2 ⟨0, by omega⟩ := rfl
            simp only [↓reduceIte, h0]
          · intro bx _ hne; by_cases h : bx.1 ≠ bx.2 ⟨0, by omega⟩ <;> simp [h, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      -- Output of `prefix_m (νk k)` equals prefix_m of `Q_nu (νk k)`!
      have hout_pre : Q_nu ((νk k).map (fun p => (p.1, vecPrefix p.2 hmk))) =
          (Q_nu (νk k)).map (fun y => vecPrefix y hmk) := by
        apply probDist_ext; intro y
        -- Split `Fin (k + 2)` coins into `(Fin m, Fin (k + 2 - m))` and sum out suffix coins!
        let eC : (Fin (k + 2) → Bool) ≃ ((Fin m → Bool) × (Fin (k + 2 - m) → Bool)) :=
          { toFun := fun c => (vecPrefix c hmk, vecSlice c m (by omega))
            invFun := fun ⟨c1, c2⟩ i => if h : i.1 < m then c1 ⟨i.1, h⟩ else c2 ⟨i.1 - m, by omega⟩
            left_inv := fun c => by
              funext i; by_cases h : i.1 < m
              · simp [h, vecPrefix]
              · simp only [h, ↓reduceDIte, vecSlice]; congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun ⟨c1, c2⟩ => by
              apply Prod.ext
              · funext i; simp [vecPrefix, i.2]
              · funext i; have h : ¬ (m + i.1 < m) := by omega
                simp only [vecSlice, h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
        have hout_p : ∀ (b : Bool) (x c : Fin (k + 2) → Bool),
            vecPrefix (trapdoorOut b x c) hmk = trapdoorOut b (vecPrefix x hmk) (vecPrefix c hmk) := by
          intro b x c; funext i; unfold vecPrefix trapdoorOut
          have hst : ∀ j : Fin (m + 1),
              stateAt b x c ⟨j.1, by omega⟩ = stateAt b (vecPrefix x hmk) (vecPrefix c hmk) j := by
            intro j; induction j using Fin.induction with
            | zero => rfl
            | succ a iha =>
              have h1 : (⟨a.succ.1, by omega⟩ : Fin (k + 2 + 1)) = (⟨a.1, by omega⟩ : Fin (k + 2)).succ := rfl
              rw [h1, stateAt_succ, stateAt_succ]
              have hcast : (⟨a.1, by omega⟩ : Fin (k + 2)).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
              rw [hcast, iha]; rfl
          have hcast : (⟨i.1, by omega⟩ : Fin (k + 2)).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
          rw [hcast, hst i.castSucc]; rfl
        have hL : (Q_nu ((νk k).map (fun p => (p.1, vecPrefix p.2 hmk)))).pmf y =
            ∑ p : Bool × (Fin (k + 2) → Bool), ∑ c1 : Fin m → Bool,
              if trapdoorOut p.1 (vecPrefix p.2 hmk) c1 = y then (νk k).pmf p * (coinDist m).pmf c1 else 0 := by
          unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          trans (∑ bx : Bool × (Fin m → Bool), ∑ c1 : Fin m → Bool,
              if trapdoorOut bx.1 bx.2 c1 = y then
                (∑ p : Bool × (Fin (k + 2) → Bool), if (p.1, vecPrefix p.2 hmk) = bx then (νk k).pmf p else 0) *
                  (coinDist m).pmf c1
              else 0)
          · refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c1 _ => ?_
            rw [Finset.sum_eq_single bx]
            · simp only [Prod.mk.injEq, true_and]
              split_ifs
              · congr 1; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
              · rfl
            · intro bx' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ c1 : Fin m → Bool, ∑ bx : Bool × (Fin m → Bool),
                if trapdoorOut bx.1 bx.2 c1 = y then
                  if (p.1, vecPrefix p.2 hmk) = bx then (νk k).pmf p * (coinDist m).pmf c1 else 0
                else 0)
            · conv_rhs => rw [Finset.sum_comm]
              conv_rhs => arg 2; ext c1; rw [Finset.sum_comm]
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c1 _ => ?_
              by_cases hy : trapdoorOut bx.1 bx.2 c1 = y
              · simp only [hy, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
              · simp [hy]
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c1 _ => ?_
              rw [Finset.sum_eq_single (p.1, vecPrefix p.2 hmk)]
              · simp
              · intro bx _ hne; by_cases hy : trapdoorOut bx.1 bx.2 c1 = y <;> simp [hy, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
        have hR : ((Q_nu (νk k)).map (fun y' => vecPrefix y' hmk)).pmf y =
            ∑ p : Bool × (Fin (k + 2) → Bool), ∑ c1 : Fin m → Bool,
              if trapdoorOut p.1 (vecPrefix p.2 hmk) c1 = y then (νk k).pmf p * (coinDist m).pmf c1 else 0 := by
          unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
          trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ c : Fin (k + 2) → Bool,
              if vecPrefix (trapdoorOut p.1 p.2 c) hmk = y then (νk k).pmf p * (coinDist (k + 2)).pmf c else 0)
          · trans (∑ p : Bool × (Fin (k + 2) → Bool), ∑ c : Fin (k + 2) → Bool,
                ∑ y' : Fin (k + 2) → Bool, ∑ bx' : Bool × (Fin (k + 2) → Bool),
                  if vecPrefix y' hmk = y then
                    if ((p, c).1, trapdoorOut p.1 p.2 c) = (bx', y') then
                      (νk k).pmf p * (coinDist (k + 2)).pmf c
                    else 0
                  else 0)
            · conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y' _ => ?_
              by_cases hy' : vecPrefix y' hmk = y
              · simp only [hy', ↓reduceIte]
                rw [Finset.sum_comm, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ =>
                  Finset.sum_congr rfl fun bx' _ => by split_ifs <;> rfl
              · simp only [hy', ↓reduceIte, Finset.sum_const_zero]
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_eq_single (trapdoorOut p.1 p.2 c)]
              · rw [Finset.sum_eq_single p]; · simp
                · intro bx' _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' _ hne
                apply Finset.sum_eq_zero; intro bx' _; split_ifs <;> simp_all [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c1 _ => ?_
            have hc1 : ∀ c2, vecPrefix (eC.symm (c1, c2)) hmk = c1 := fun c2 =>
              congrArg Prod.fst (eC.right_inv (c1, c2))
            have hcp : ∀ c2, (coinDist (k + 2)).pmf (eC.symm (c1, c2)) =
                (coinDist m).pmf c1 * (coinDist (k + 2 - m)).pmf c2 := fun c2 => by
              simp only [coinDist_pmf, ← pow_add, show m + (k + 2 - m) = k + 2 by omega]
            simp_rw [hout_p, hc1, hcp]
            split_ifs
            · have : ∀ c2, (νk k).pmf p * ((coinDist m).pmf c1 * (coinDist (k + 2 - m)).pmf c2) =
                  ((νk k).pmf p * (coinDist m).pmf c1) * (coinDist (k + 2 - m)).pmf c2 := fun _ => by ring
              simp_rw [this, ← Finset.mul_sum, (coinDist (k + 2 - m)).sum_one, mul_one]
            · simp
        rw [hL, hR]
      rw [hmis_eq, hout_pre]
      -- By shift-invariance of `Q_nu (νk k)` (`flow_balance_out_shift`), `vecPrefix y hmk` has the same law
      -- as the suffix `vecSlice y (k + 2 - m)` of length `m`, and by `entropy_prefix_step_le_slice`,
      -- `H(Y_{k+2} | Y_1^{k+1}) ≤ H(Y_{k+2} | Y_{k+3-m}^{k+1}) = H(Y_m | Y_1^{m-1})`!
      have hslice_eq : (Q_nu (νk k)).map (fun y => vecSlice y (k + 2 - m) (by omega)) =
          (Q_nu (νk k)).map (fun y => vecPrefix y hmk) := by
        have hsh : ∀ (u : ℕ) (hu : u + m ≤ k + 2),
            (Q_nu (νk k)).map (fun y => vecSlice y u hu) = (Q_nu (νk k)).map (fun y => vecPrefix y hmk) := by
          intro u; induction u with
          | zero => intro hu; congr 1; funext y i; simp [vecSlice, vecPrefix]
          | succ u ihu =>
            intro hu
            have hfb := flow_balance_out_shift (by omega : 2 ≤ k + 2) (νk k) (hνk_fb k)
            have h1 : (fun y : Fin (k + 2) → Bool => vecSlice y (u + 1) hu) =
                (fun z : Fin (k + 2 - 1) → Bool => vecSlice (k := m) z u (by omega)) ∘ vecTail := by
              funext y i; simp only [Function.comp, vecSlice, vecTail]; congr 1; exact Fin.ext (by simp; omega)
            have h2 : (fun y : Fin (k + 2) → Bool => vecSlice y u (by omega)) =
                (fun z : Fin (k + 2 - 1) → Bool => vecSlice (k := m) z u (by omega)) ∘ vecInit := by
              funext y i; simp only [Function.comp, vecSlice, vecInit]
            rw [h1, ← map_comp_eq, ← hfb, map_comp_eq, ← h2]
            exact ihu (by omega)
        exact hsh (k + 2 - m) (by omega)
      have hstep := entropy_prefix_step_le_slice (hk := (by omega : 1 ≤ m)) (Q_nu (νk k)) (k + 2 - m) (by omega)
      rw [hslice_eq] at hstep
      have hpref1 : shannonEntropy ((Q_nu (νk k)).map (fun y => vecPrefix y (by omega : (k + 2 - m) + m ≤ k + 2))) =
          shannonEntropy (Q_nu (νk k)) := by
        let e1 : (Fin (k + 2) → Bool) ≃ (Fin ((k + 2 - m) + m) → Bool) :=
          Equiv.arrowCongr (finCongr (by omega : k + 2 = (k + 2 - m) + m)) (Equiv.refl Bool)
        have hmap : (Q_nu (νk k)).map (fun y => vecPrefix y (by omega : (k + 2 - m) + m ≤ k + 2)) =
            (Q_nu (νk k)).map e1 := by congr 1
        rw [hmap, shannonEntropy_map_equiv]
      have hpref0 : shannonEntropy ((Q_nu (νk k)).map (fun y => vecPrefix y (by omega : (k + 2 - m) + m - 1 ≤ k + 2))) =
          shannonEntropy ((Q_nu (νk k)).map (vecInit)) := by
        let e0 : (Fin (k + 2 - 1) → Bool) ≃ (Fin ((k + 2 - m) + m - 1) → Bool) :=
          Equiv.arrowCongr (finCongr (by omega : k + 2 - 1 = (k + 2 - m) + m - 1)) (Equiv.refl Bool)
        have hmap : (Q_nu (νk k)).map (fun y => vecPrefix y (by omega : (k + 2 - m) + m - 1 ≤ k + 2)) =
            ((Q_nu (νk k)).map vecInit).map e0 := by rw [map_comp_eq]; congr 1
        rw [hmap, shannonEntropy_map_equiv]
      rw [hpref1, hpref0] at hstep
      linarith
    have hge_C : C_TD ≤ rho_k_star (k + 2) (by omega) := C_TD_le_rho_k_star (by omega : 2 ≤ k + 2)
    linarith [hνk_opt k]
  refine ⟨P, le_antisymm P.statRate_le_C_TD ?_⟩
  unfold StationaryJointProcess.statRate
  have hle : C_TD + P.mismatchRate ≤ P.outEntropyRate :=
    P.le_outEntropyRate_of_le_cond (fun m hm => by linarith [hcond_ge m hm])
  linarith

/-- The optimal face `K = { f ∈ stationarySet | R(f) = C_TD }` inside `ProcessSpace`. -/
def optimalSet : Set ProcessSpace :=
  { f | ∃ hf : f ∈ stationarySet, (StationaryJointProcess.ofMem hf).statRate = C_TD }

lemma optimalSet_subset : optimalSet ⊆ stationarySet := fun _ ⟨hf, _⟩ => hf

lemma optimalSet_nonempty : optimalSet.Nonempty := by
  obtain ⟨P, hP⟩ := exists_stationary_capacity_achieving
  exact ⟨P.toSpace, P.toSpace_mem, hP⟩

lemma optimalSet_isClosed : IsClosed optimalSet := by
  have heq : optimalSet = stationarySet ∩ ⋂ (m : ℕ) (hm : 2 ≤ m), { f : ProcessSpace | C_TD ≤ condRateAt m hm f } := by
    ext f; simp only [optimalSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hf, hrate⟩
      refine ⟨hf, fun m hm => ?_⟩
      let P := StationaryJointProcess.ofMem hf
      have hto : P.toSpace = f := rfl
      rw [← hto, condRateAt_of_mem hm P]
      have hle := P.outEntropyRate_le_cond hm
      unfold StationaryJointProcess.statRate at hrate
      linarith
    · rintro ⟨hf, hall⟩
      refine ⟨hf, le_antisymm (StationaryJointProcess.ofMem hf).statRate_le_C_TD ?_⟩
      let P := StationaryJointProcess.ofMem hf
      have hto : P.toSpace = f := rfl
      unfold StationaryJointProcess.statRate
      have hge : C_TD + P.mismatchRate ≤ P.outEntropyRate :=
        P.le_outEntropyRate_of_le_cond fun m hm => by
          have := hall m hm
          rw [← hto, condRateAt_of_mem hm P] at this
          linarith
      linarith
  rw [heq]
  exact stationarySet_isClosed.inter
    (isClosed_iInter fun m => isClosed_iInter fun hm => isClosed_le continuous_const (continuous_condRateAt m hm))

lemma optimalSet_isExtreme : IsExtreme ℝ stationarySet optimalSet := by
  refine ⟨optimalSet_subset, ?_⟩
  intro x hx y hy z hz hmem
  obtain ⟨a, b, ha, hb, hab, hz_eq⟩ := hmem
  obtain ⟨hzs, hz_opt⟩ := hz
  let Px := StationaryJointProcess.ofMem hx
  let Py := StationaryJointProcess.ofMem hy
  let Pz := StationaryJointProcess.ofMem hzs
  have hmix_eq : Px.mix Py (le_of_lt ha) (le_of_lt hb) hab = Pz := by
    have hsp : (Px.mix Py (le_of_lt ha) (le_of_lt hb) hab).toSpace = Pz.toSpace := hz_eq
    have hnu : (Px.mix Py (le_of_lt ha) (le_of_lt hb) hab).nu = Pz.nu := by
      funext n; apply probDist_ext; intro bx
      exact congrFun (congrFun hsp n) bx
    cases h1 : Px.mix Py (le_of_lt ha) (le_of_lt hb) hab
    cases h2 : Pz
    simp only [StationaryJointProcess.mk.injEq]
    simpa [h1, h2] using hnu
  have hrate := Px.statRate_mix Py (le_of_lt ha) (le_of_lt hb) hab
  rw [hmix_eq, hz_opt] at hrate
  have hrx := Px.statRate_le_C_TD
  have hry := Py.statRate_le_C_TD
  have hPx_eq : Px.statRate = C_TD := by
    by_contra hne
    have hlt : Px.statRate < C_TD := lt_of_le_of_ne hrx hne
    have h1 := mul_lt_mul_of_pos_left hlt ha
    have h2 := mul_le_mul_of_nonneg_left hry (le_of_lt hb)
    have hsum : a * C_TD + b * C_TD = C_TD := by rw [← add_mul, hab, one_mul]
    linarith
  exact ⟨hx, hPx_eq⟩

/-- **Theorem 1(b) (Existence of an extremal / ergodic stationary capacity-achieving process)**:
Via Krein–Milman (`IsCompact.extremePoints_nonempty`) on the nonempty compact optimal face
`optimalSet`, there exists a capacity-achieving stationary joint process `P` that is an extreme
point of `stationarySet` (equivalently, an ergodic stationary capacity-achieving process). -/
theorem thm_convergence_b :
    ∃ P : StationaryJointProcess,
      P.statRate = C_TD ∧ P.toSpace ∈ stationarySet.extremePoints ℝ := by
  have hK_comp : IsCompact optimalSet :=
    stationarySet_isCompact.of_isClosed_subset optimalSet_isClosed optimalSet_subset
  obtain ⟨f, hf_ext⟩ := hK_comp.extremePoints_nonempty optimalSet_nonempty
  have hf_opt : f ∈ optimalSet := extremePoints_subset hf_ext
  have hf_stat_ext : f ∈ stationarySet.extremePoints ℝ :=
    optimalSet_isExtreme.extremePoints_subset_extremePoints hf_ext
  obtain ⟨hf_s, hf_rate⟩ := hf_opt
  exact ⟨StationaryJointProcess.ofMem hf_s, hf_rate, hf_stat_ext⟩

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
