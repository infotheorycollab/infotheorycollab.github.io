import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ZeroRun
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.FlagPerturbation
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.DivBoundMain

/-!
# Stationary Markov Process Embedding and Arbitrarily Long Zero Runs (Lemma 5)

This module:
1. Embeds any stationary order-`r` Markov joint-state law `(κ, π)` (`IsJointStationary κ π`)
   into `StationaryJointProcess` as `markovStationaryProcess κ π hπ`, verifying prefix
   consistency, flow balance, `outDist = jointOutDist`, and `mismatchRate = jointMismatchRate`.
2. Proves **Lemma 5 (`lem:zerorun`)**: in any irreducible stationary order-`r` Markov
   component attaining `C_TD`, the all-zero context `0^r` has positive stationary probability
   and its self-loop probability `p_0 = κ.stepProb 0^r false` satisfies `0 < p_0 < 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Embedding a Stationary Markov Input into `StationaryJointProcess` -/

/-- `(S_0, X^n)` block marginal of a stationary order-`r` Markov joint-state law `(κ, π)`. -/
noncomputable def markovNu {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r)) (n : ℕ) :
    ProbDist (Bool × (Fin n → Bool)) where
  pmf bx := ∑ c : Fin r → Bool, π.pmf (c, bx.1) * markovInputProb κ c bx.2
  nonneg bx := Finset.sum_nonneg fun c _ => mul_nonneg (π.nonneg _) (markovInputProb_nonneg κ c bx.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    trans (∑ s : Bool, ∑ c : Fin r → Bool, π.pmf (c, s) * ∑ x : Fin n → Bool, markovInputProb κ c x)
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    · simp_rw [markovInputProb_sum, mul_one]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      exact π.sum_one

/-- Extending `markovInputProb` by one bit at the end (`vecPrefix` + last bit). -/
lemma markovInputProb_snoc_sum {r n : ℕ} (κ : MarkovKernel r) (c : Fin r → Bool)
    (x' : Fin n → Bool) :
    (∑ x : Fin (n + 1) → Bool,
      if vecPrefix x (Nat.le_succ n) = x' then markovInputProb κ c x else 0) =
    markovInputProb κ c x' := by
  let eSnoc : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun ⟨v, b⟩ i => if h : i.1 < n then v ⟨i.1, h⟩ else b
      invFun := fun x => (vecPrefix x (Nat.le_succ n), x (Fin.last n))
      left_inv := fun ⟨v, b⟩ => Prod.ext (by funext i; simp [vecPrefix, i.2]) (by simp [Fin.last])
      right_inv := fun x => by
        funext i; by_cases h : i.1 < n
        · simp [h, vecPrefix]
        · have hi : i = Fin.last n := Fin.ext (by simp; omega); simp [h, hi] }
  rw [← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x']
  · have hpre : ∀ b : Bool, vecPrefix (eSnoc (x', b)) (Nat.le_succ n) = x' := fun b => by
      funext i; simp [vecPrefix, eSnoc, i.2]
    have hsplit : ∀ b : Bool, markovInputProb κ c (eSnoc (x', b)) =
        markovInputProb κ c x' * κ.stepProb (contextNat c x' n) b := by
      intro b
      unfold markovInputProb
      rw [Fin.prod_univ_castSucc]
      have hctx : ∀ k : ℕ, k ≤ n → contextNat c (eSnoc (x', b)) k = contextNat c x' k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have hk' : k < n := Nat.lt_of_succ_le hk
          simp only [contextNat, show k < n + 1 by omega, hk', ↓reduceDIte]
          rw [ihk (Nat.le_of_lt hk')]
          simp [eSnoc, hk']
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [Fin.val_castSucc, hctx t.1 (Nat.le_of_lt t.2)]
        simp [eSnoc, t.2]
      · rw [Fin.val_last, hctx n le_rfl]
        simp [eSnoc, Fin.last]
    have hite : ∀ b : Bool, (if vecPrefix (eSnoc (x', b)) (Nat.le_succ n) = x' then markovInputProb κ c (eSnoc (x', b)) else 0) =
        markovInputProb κ c x' * κ.stepProb (contextNat c x' n) b := fun b => by
      rw [if_pos (hpre b), hsplit b]
    simp_rw [hite, ← Finset.mul_sum, κ.stepProb_sum, mul_one]
  · intro v _ hne
    apply Finset.sum_eq_zero; intro b _
    have hpre : vecPrefix (eSnoc (v, b)) (Nat.le_succ n) = v := by
      funext i; simp [vecPrefix, eSnoc, i.2]
    simp [hpre, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Splitting `markovInputProb` at the first bit (`Fin.cons`). -/
lemma markovInputProb_cons {r n : ℕ} (κ : MarkovKernel r) (c : Fin r → Bool)
    (x0 : Bool) (xt : Fin n → Bool) :
    markovInputProb κ c (Fin.cons x0 xt) =
      κ.stepProb c x0 * markovInputProb κ (shiftContext c x0) xt := by
  unfold markovInputProb
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  have hctx : ∀ k : ℕ, k ≤ n →
      contextNat c (Fin.cons x0 xt) (k + 1) = contextNat (shiftContext c x0) xt k := by
    intro k
    induction k with
    | zero => intro _; simp [contextNat]
    | succ k ihk =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_le hk
      conv_lhs => unfold contextNat; simp only [show k + 1 < n + 1 by omega, ↓reduceDIte]
      rw [ihk (Nat.le_of_lt hk')]
      simp only [contextNat, hk', ↓reduceDIte]
      rfl
  rw [Fin.val_succ, hctx t.1 (Nat.le_of_lt t.2)]
  rfl

/-- Prefix consistency of `markovNu`. -/
lemma markovNu_consistent {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r)) (n : ℕ) :
    (markovNu κ π (n + 1)).map (fun bx => (bx.1, vecPrefix bx.2 (Nat.le_succ n))) =
      markovNu κ π n := by
  apply probDist_ext; intro ⟨s, x'⟩
  unfold ProbDist.map markovNu; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · trans (∑ c : Fin r → Bool, π.pmf (c, s) *
        ∑ x : Fin (n + 1) → Bool, if vecPrefix x (Nat.le_succ n) = x' then markovInputProb κ c x else 0)
    · trans (∑ x : Fin (n + 1) → Bool, ∑ c : Fin r → Bool,
          if vecPrefix x (Nat.le_succ n) = x' then π.pmf (c, s) * markovInputProb κ c x else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : vecPrefix x (Nat.le_succ n) = x'
        · simp [hx]
        · simp [hx]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    · refine Finset.sum_congr rfl fun c _ => by rw [markovInputProb_snoc_sum]
  · intro s' _ hne
    apply Finset.sum_eq_zero; intro x _
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Flow balance of `markovNu` when `π` is joint-stationary. -/
lemma markovNu_flowBalanced {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (n : ℕ) (hn : 2 ≤ n) :
    IsFlowBalanced (by omega : 1 ≤ n) (markovNu κ π n) := by
  intro ⟨s', x'⟩
  unfold flowOut flowIn
  -- First compute `flowIn (markovNu κ π n) (s', x') = ∑ c, π (c, s') * markovInputProb κ c x'`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hRHS : (∑ bx : Bool × (Fin (m + 1) → Bool),
      if bx.1 = s' ∧ vecInit bx.2 = x' then (markovNu κ π (m + 1)).pmf bx else 0) =
      ∑ c : Fin r → Bool, π.pmf (c, s') * markovInputProb κ c x' := by
    have hcons := congrArg (fun Q => Q.pmf (s', x')) (markovNu_consistent κ π m)
    unfold ProbDist.map markovNu at hcons; dsimp only at hcons
    rw [← hcons]
    refine Finset.sum_congr rfl fun bx _ => ?_
    have hinit : vecInit bx.2 = vecPrefix bx.2 (Nat.le_succ m) := rfl
    by_cases h : bx.1 = s' ∧ vecInit bx.2 = x'
    · have h' : (bx.1, vecPrefix bx.2 (Nat.le_succ m)) = (s', x') := Prod.ext h.1 (by exact h.2)
      rw [if_pos h, if_pos h']; rfl
    · have h' : (bx.1, vecPrefix bx.2 (Nat.le_succ m)) ≠ (s', x') := fun heq =>
        h ⟨congrArg Prod.fst heq, by exact congrArg Prod.snd heq⟩
      rw [if_neg h, if_neg h']
  -- Next compute `flowOut (markovNu κ π (m + 1)) (s', x')` using `Fin.cons` and `hπ`!
  let eCons : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun ⟨x0, xt⟩ => Fin.cons x0 xt
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨x0, xt⟩ => by simp
      right_inv := fun x => Fin.cons_self_tail x }
  have hLHS : (∑ bx : Bool × (Fin (m + 1) → Bool),
      if vecTail bx.2 = x' then
        (markovNu κ π (m + 1)).pmf bx *
          (if bx.1 = bx.2 ⟨0, by omega⟩ then (if bx.1 = s' then (1 : ℝ) else 0) else 1 / 2)
      else 0) =
      ∑ c' : Fin r → Bool, π.pmf (c', s') * markovInputProb κ c' x' := by
    rw [Fintype.sum_prod_type]
    have hstep_eq : ∀ s₀ x₀ : Bool,
        (if s₀ = x₀ then (if s₀ = s' then (1 : ℝ) else 0) else 1 / 2) =
        ∑ coin : Bool, if (trapdoorStep s₀ x₀ coin).2 = s' then (1 / 2 : ℝ) else 0 := by
      intro s₀ x₀; cases s₀ <;> cases x₀ <;> cases s' <;> simp [Fintype.sum_bool, trapdoorStep] <;> norm_num
    trans (∑ s₀ : Bool, ∑ x₀ : Bool,
        (∑ c : Fin r → Bool, π.pmf (c, s₀) * κ.stepProb c x₀ * markovInputProb κ (shiftContext c x₀) x') *
        (∑ coin : Bool, if (trapdoorStep s₀ x₀ coin).2 = s' then (1 / 2 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun s₀ _ => ?_
      rw [← Fintype.sum_equiv eCons _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      dsimp only
      let x'm : Fin m → Bool := x'
      rw [Finset.sum_eq_single x'm]
      · have htail : vecTail (eCons (x₀, x'm)) = x' := by funext i; rfl
        have h0 : (eCons (x₀, x'm)) ⟨0, by omega⟩ = x₀ := rfl
        simp only [htail, ↓reduceIte, h0, hstep_eq]
        congr 1
        unfold markovNu; dsimp only [eCons, Equiv.coe_fn_mk]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcons : markovInputProb κ c (Fin.cons x₀ x'm) =
            κ.stepProb c x₀ * markovInputProb κ (shiftContext c x₀) x'm :=
          markovInputProb_cons κ c x₀ x'm
        rw [hcons]; ring
      · intro xt _ hne
        have htail : vecTail (eCons (x₀, xt)) = xt := by funext i; rfl
        have hne' : xt ≠ x' := hne
        simp [htail, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · trans (∑ c' : Fin r → Bool,
          (∑ z : JointState r, π.pmf z * jointStepProb κ z (c', s')) * markovInputProb κ c' x')
      · -- Group by `c' = shiftContext c x₀`
        have hgrp : ∀ s₀ x₀ : Bool,
            (∑ c : Fin r → Bool, π.pmf (c, s₀) * κ.stepProb c x₀ * markovInputProb κ (shiftContext c x₀) x') *
              (∑ coin : Bool, if (trapdoorStep s₀ x₀ coin).2 = s' then (1 / 2 : ℝ) else 0) =
            ∑ c' : Fin r → Bool, ∑ c : Fin r → Bool, ∑ coin : Bool,
              (if (shiftContext c x₀, (trapdoorStep s₀ x₀ coin).2) = (c', s') then
                π.pmf (c, s₀) * (κ.stepProb c x₀ * (1 / 2 : ℝ))
              else 0) * markovInputProb κ c' x' := by
          intro s₀ x₀
          rw [Finset.sum_mul]
          trans (∑ c : Fin r → Bool, ∑ coin : Bool, ∑ c' : Fin r → Bool,
              (if (shiftContext c x₀, (trapdoorStep s₀ x₀ coin).2) = (c', s') then
                π.pmf (c, s₀) * (κ.stepProb c x₀ * (1 / 2 : ℝ))
              else 0) * markovInputProb κ c' x')
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun coin _ => ?_
            rw [Finset.sum_eq_single (shiftContext c x₀)]
            · by_cases hs : (trapdoorStep s₀ x₀ coin).2 = s'
              · simp [hs]; ring
              · simp [hs]
            · intro c' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_comm]
        simp_rw [hgrp]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s₀; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        -- Swap sums on LHS: `∑ s₀, ∑ x₀, ∑ c, ∑ coin` → `∑ c, ∑ s₀, ∑ x₀, ∑ coin`
        conv_lhs => arg 2; ext s₀; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        unfold jointStepProb
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun coin _ => by split_ifs <;> ring
      · refine Finset.sum_congr rfl fun c' _ => by rw [hπ (c', s')]
  -- Notice `Fin (m + 1 - 1) → Bool` vs `Fin m → Bool` are definitionally equal!
  exact hLHS.trans hRHS.symm

/-- The `StationaryJointProcess` induced by a stationary order-`r` Markov joint-state law `(κ, π)`. -/
noncomputable def markovStationaryProcess {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) : StationaryJointProcess where
  nu := markovNu κ π
  consistent := markovNu_consistent κ π
  flowBalanced := markovNu_flowBalanced κ π hπ

lemma markovStationaryProcess_outDist {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (n : ℕ) :
    (markovStationaryProcess κ π hπ).outDist n = jointOutDist κ π n := by
  apply probDist_ext; intro y
  unfold StationaryJointProcess.outDist markovStationaryProcess Q_nu channelJointDistB
    jointOutDist jointRunDist ProbDist.snd ProbDist.map ProbDist.prod markovNu
  dsimp only
  -- Both sides equal `∑ c, ∑ s, ∑ x, ∑ coin, if trapdoorOut s x coin = y then π(c, s) * markovInputProb κ c x * coinDist(coin) else 0`
  have hL : (∑ bx : Bool × (Fin n → Bool),
      ∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
        if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
          (∑ c : Fin r → Bool, π.pmf (c, bxc.1.1) * markovInputProb κ c bxc.1.2) * (coinDist n).pmf bxc.2
        else 0) =
      ∑ c : Fin r → Bool, ∑ s : Bool, ∑ x : Fin n → Bool, ∑ coin : Fin n → Bool,
        if trapdoorOut s x coin = y then π.pmf (c, s) * markovInputProb κ c x * (coinDist n).pmf coin else 0 := by
    rw [Finset.sum_comm]
    trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
        if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y then
          (∑ c : Fin r → Bool, π.pmf (c, bxc.1.1) * markovInputProb κ c bxc.1.2) * (coinDist n).pmf bxc.2
        else 0)
    · refine Finset.sum_congr rfl fun bxc _ => ?_
      rw [Finset.sum_eq_single bxc.1]
      · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y <;> simp [hy]
      · intro bx _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      trans (∑ s : Bool, ∑ x : Fin n → Bool, ∑ coin : Fin n → Bool, ∑ c : Fin r → Bool,
          if trapdoorOut s x coin = y then π.pmf (c, s) * markovInputProb κ c x * (coinDist n).pmf coin else 0)
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun coin _ => ?_
        by_cases hy : trapdoorOut s x coin = y <;> simp [hy]
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x; arg 2; ext s; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  have hR : (∑ zxy : JointState r × (Fin n → Bool) × (Fin n → Bool),
      if zxy.2.2 = y then
        ∑ a : (JointState r × (Fin n → Bool)) × (Fin n → Bool),
          if (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2) = zxy then
            π.pmf a.1.1 * markovInputProb κ a.1.1.1 a.1.2 * (coinDist n).pmf a.2
          else 0
      else 0) =
      ∑ c : Fin r → Bool, ∑ s : Bool, ∑ x : Fin n → Bool, ∑ coin : Fin n → Bool,
        if trapdoorOut s x coin = y then π.pmf (c, s) * markovInputProb κ c x * (coinDist n).pmf coin else 0 := by
    trans (∑ a : (JointState r × (Fin n → Bool)) × (Fin n → Bool),
        ∑ zxy : JointState r × (Fin n → Bool) × (Fin n → Bool),
          if zxy.2.2 = y then
            if (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2) = zxy then
              π.pmf a.1.1 * markovInputProb κ a.1.1.1 a.1.2 * (coinDist n).pmf a.2
            else 0
          else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zxy _ => ?_
      by_cases hy : zxy.2.2 = y <;> simp [hy]
    · trans (∑ a : (JointState r × (Fin n → Bool)) × (Fin n → Bool),
          if trapdoorOut a.1.1.2 a.1.2 a.2 = y then
            π.pmf a.1.1 * markovInputProb κ a.1.1.1 a.1.2 * (coinDist n).pmf a.2
          else 0)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2)]
        · simp
        · intro zxy _ hne; split_ifs with h1 h2
          · exact absurd h2.symm hne
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hgoal := hL.trans hR.symm
  refine (Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun bxc _ => by
    by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) <;> simp [h]).trans (hgoal.trans ?_)
  refine Finset.sum_congr rfl fun zxy _ => by
    by_cases h : zxy.2.2 = y
    · simp only [h, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => by
        by_cases h2 : (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2) = zxy <;> simp [h2]
    · simp [h]

lemma markovStationaryProcess_mismatchRate {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) :
    (markovStationaryProcess κ π hπ).mismatchRate = jointMismatchRate κ π := by
  unfold StationaryJointProcess.mismatchRate markovStationaryProcess jointMismatchRate markovNu
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  trans (∑ c : Fin r → Bool, π.pmf (c, s) *
      ∑ x : Fin 1 → Bool, if s ≠ x 0 then markovInputProb κ c x else 0)
  · trans (∑ x : Fin 1 → Bool, ∑ c : Fin r → Bool,
        if s ≠ x 0 then π.pmf (c, s) * markovInputProb κ c x else 0)
    · refine Finset.sum_congr rfl fun x _ => by by_cases h : s ≠ x 0 <;> simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [Finset.sum_eq_single (fun _ : Fin 1 => !s)]
    · have hne : s ≠ !s := by cases s <;> decide
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold markovInputProb; rw [Fin.prod_univ_one]; rfl
    · intro x _ hne
      have hx0 : x 0 = s := by
        cases hs : x 0 <;> cases s <;> simp_all
        · exfalso; apply hne; funext i; fin_cases i; exact hs
        · exfalso; apply hne; funext i; fin_cases i; exact hs
      simp [hx0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Stationarity of `ctxMarginal` and Zero-Run Dichotomy -/

lemma ctxMarginal_stationary {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (c' : Fin r → Bool) :
    (∑ c : Fin r → Bool, (ctxMarginal π).pmf c * ctxStepProb κ c c') = (ctxMarginal π).pmf c' := by
  unfold ctxMarginal ProbDist.fst ctxStepProb; dsimp only
  trans (∑ s' : Bool, ∑ z : JointState r, π.pmf z * jointStepProb κ z (c', s'))
  · conv_rhs =>
      arg 2; ext s'
      rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold jointStepProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have hcoin : ∀ coin : Bool,
        (∑ s' : Bool, if (shiftContext c x, (trapdoorStep s x coin).2) = (c', s') then κ.stepProb c x * (1 / 2 : ℝ) else 0) =
        if shiftContext c x = c' then κ.stepProb c x * (1 / 2 : ℝ) else 0 := by
      intro coin
      rw [Finset.sum_eq_single (trapdoorStep s x coin).2]
      · by_cases h : shiftContext c x = c' <;> simp [h]
      · intro s' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcoin, Fintype.sum_bool]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun s' _ => hπ (c', s')

/-- If `π_ctx(c) > 0` and `markovInputProb κ c x > 0`, then every intermediate context
`contextNat c x t` (`t ≤ n`) has positive stationary probability under `ctxMarginal π`. -/
lemma ctxMarginal_pos_along_path {r n : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (c : Fin r → Bool) (x : Fin n → Bool)
    (hc : 0 < (ctxMarginal π).pmf c) (hx : 0 < markovInputProb κ c x) (t : ℕ) (ht : t ≤ n) :
    0 < (ctxMarginal π).pmf (contextNat c x t) := by
  induction t with
  | zero => exact hc
  | succ t iht =>
    have ht' : t < n := Nat.lt_of_succ_le ht
    have hprev := iht (Nat.le_of_lt ht')
    have hstep_pos : 0 < κ.stepProb (contextNat c x t) (x ⟨t, ht'⟩) := by
      by_contra hle
      have h0 : κ.stepProb (contextNat c x t) (x ⟨t, ht'⟩) = 0 :=
        le_antisymm (not_lt.mp hle) (κ.stepProb_nonneg _ _)
      have hprod0 : markovInputProb κ c x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht'⟩ : Fin n)) h0
      linarith
    have hnext : contextNat c x (t + 1) = shiftContext (contextNat c x t) (x ⟨t, ht'⟩) := by
      simp [contextNat, ht']
    rw [hnext, ← ctxMarginal_stationary κ π hπ]
    refine lt_of_lt_of_le (show 0 < (ctxMarginal π).pmf (contextNat c x t) *
        ctxStepProb κ (contextNat c x t) (shiftContext (contextNat c x t) (x ⟨t, ht'⟩)) from ?_) ?_
    · refine mul_pos hprev ?_
      unfold ctxStepProb
      refine lt_of_lt_of_le hstep_pos ?_
      have hle := Finset.single_le_sum (f := fun b : Bool =>
          if shiftContext (contextNat c x t) b = shiftContext (contextNat c x t) (x ⟨t, ht'⟩) then
            κ.stepProb (contextNat c x t) b
          else 0) (fun b _ => by split_ifs; exact κ.stepProb_nonneg _ _; exact le_rfl)
        (Finset.mem_univ (x ⟨t, ht'⟩))
      simpa using hle
    · exact Finset.single_le_sum (fun c0 _ => mul_nonneg ((ctxMarginal π).nonneg c0)
        (Finset.sum_nonneg fun b _ => by split_ifs; exact κ.stepProb_nonneg _ _; exact le_rfl))
        (Finset.mem_univ (contextNat c x t))

/-- Shifting a context `r` times with `false` always produces `zeroCtx r`. -/
lemma contextNat_allFalse_eq_zeroCtx {r n : ℕ} (c : Fin r → Bool) (x : Fin n → Bool)
    (hr : r ≤ n) (hfalse : ∀ i : Fin n, i.1 < r → x i = false) :
    contextNat c x r = zeroCtx r := by
  have haux : ∀ k : ℕ, k ≤ r → ∀ j : Fin r, r - k ≤ j.1 → contextNat c x k j = false := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ihk =>
      intro hk j hj
      have hk' : k < n := by omega
      simp only [contextNat, hk', ↓reduceDIte, shiftContext]
      split_ifs with hlt
      · exact ihk (by omega) ⟨j.1 + 1, hlt⟩ (by dsimp only; omega)
      · have hj_last : j.1 + 1 = r := by omega
        exact hfalse ⟨k, hk'⟩ (by dsimp only; omega)
  funext j
  exact haux r le_rfl j (by omega)

/-- If `¬ (0 < (ctxMarginal π).pmf (zeroCtx r) ∧ 0 < κ.stepProb (zeroCtx r) false)`, then
every positive-probability input block of length `2 * (r + 1)` contains at least two `1`s. -/
lemma two_ones_in_block_of_no_zero_loop {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hno : ¬ (0 < (ctxMarginal π).pmf (zeroCtx r) ∧ 0 < κ.stepProb (zeroCtx r) false))
    (c : Fin r → Bool) (x : Fin (2 * (r + 1)) → Bool)
    (hc : 0 < (ctxMarginal π).pmf c) (hx : 0 < markovInputProb κ c x) :
    2 ≤ countOnes x := by
  -- Show there is at least one `true` in `[0, r+1)` AND at least one `true` in `[r+1, 2*(r+1))`!
  have hfirst : ∃ i : Fin (2 * (r + 1)), i.1 < r + 1 ∧ x i = true := by
    by_contra hall
    push_neg at hall
    have hfalse : ∀ i : Fin (2 * (r + 1)), i.1 < r + 1 → x i = false := fun i hi => by
      cases hxi : x i
      · rfl
      · exact absurd hxi (hall i hi)
    have hctx : contextNat c x r = zeroCtx r :=
      contextNat_allFalse_eq_zeroCtx c x (by omega) (fun i hi => hfalse i (by omega))
    have hpos_ctx : 0 < (ctxMarginal π).pmf (zeroCtx r) := by
      rw [← hctx]; exact ctxMarginal_pos_along_path κ π hπ c x hc hx r (by omega)
    have hstep_pos : 0 < κ.stepProb (zeroCtx r) false := by
      have hxr : x ⟨r, by omega⟩ = false := hfalse ⟨r, by omega⟩ (by dsimp only; omega)
      by_contra hle
      have h0 : κ.stepProb (contextNat c x r) (x ⟨r, by omega⟩) = 0 := by
        rw [hctx, hxr]; exact le_antisymm (not_lt.mp hle) (κ.stepProb_nonneg _ _)
      have hprod0 : markovInputProb κ c x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨r, by omega⟩ : Fin (2 * (r + 1)))) h0
      linarith
    exact hno ⟨hpos_ctx, hstep_pos⟩
  have hsecond : ∃ i : Fin (2 * (r + 1)), r + 1 ≤ i.1 ∧ x i = true := by
    by_contra hall
    push_neg at hall
    have hfalse : ∀ i : Fin (2 * (r + 1)), r + 1 ≤ i.1 → x i = false := fun i hi => by
      cases hxi : x i
      · rfl
      · exact absurd hxi (hall i hi)
    -- Apply the same argument starting from `c1 = contextNat c x (r + 1)` and suffix `x2`!
    let c1 := contextNat c x (r + 1)
    let x2 : Fin (r + 1) → Bool := fun j => x ⟨r + 1 + j.1, by omega⟩
    have hc1 : 0 < (ctxMarginal π).pmf c1 :=
      ctxMarginal_pos_along_path κ π hπ c x hc hx (r + 1) (by omega)
    have hctx_shift : ∀ k : ℕ, k ≤ r + 1 → contextNat c1 x2 k = contextNat c x (r + 1 + k) := by
      intro k
      induction k with
      | zero => intro _; simp [c1, contextNat]
      | succ k ihk =>
        intro hk
        have hk1 : k < r + 1 := Nat.lt_of_succ_le hk
        have hk2 : r + 1 + k < 2 * (r + 1) := by omega
        have hadd : r + 1 + (k + 1) = (r + 1 + k) + 1 := by omega
        rw [hadd]
        simp only [contextNat, hk1, hk2, ↓reduceDIte]
        rw [ihk (Nat.le_of_lt hk1)]
    have hctx_r : contextNat c x (r + 1 + r) = zeroCtx r := by
      rw [← hctx_shift r (by omega)]
      exact contextNat_allFalse_eq_zeroCtx c1 x2 (by omega)
        (fun i _ => hfalse ⟨r + 1 + i.1, by omega⟩ (by dsimp only; omega))
    have hpos_ctx : 0 < (ctxMarginal π).pmf (zeroCtx r) := by
      rw [← hctx_r]; exact ctxMarginal_pos_along_path κ π hπ c x hc hx (r + 1 + r) (by omega)
    have hstep_pos : 0 < κ.stepProb (zeroCtx r) false := by
      have hxr : x ⟨r + 1 + r, by omega⟩ = false := hfalse ⟨r + 1 + r, by omega⟩ (by dsimp only; omega)
      by_contra hle
      have h0 : κ.stepProb (contextNat c x (r + 1 + r)) (x ⟨r + 1 + r, by omega⟩) = 0 := by
        rw [hctx_r, hxr]; exact le_antisymm (not_lt.mp hle) (κ.stepProb_nonneg _ _)
      have hprod0 : markovInputProb κ c x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨r + 1 + r, by omega⟩ : Fin (2 * (r + 1)))) h0
      linarith
    exact hno ⟨hpos_ctx, hstep_pos⟩
  obtain ⟨i1, hi1_lt, hi1_eq⟩ := hfirst
  obtain ⟨i2, hi2_ge, hi2_eq⟩ := hsecond
  have hne : i1 ≠ i2 := fun h => by subst h; omega
  unfold countOnes
  have hsub : ({i1, i2} : Finset (Fin (2 * (r + 1)))) ⊆ Finset.univ := Finset.subset_univ _
  calc 2 = ∑ i ∈ ({i1, i2} : Finset (Fin (2 * (r + 1)))), boolNat (x i) := by
        rw [Finset.sum_pair hne, hi1_eq, hi2_eq]; rfl
    _ ≤ ∑ i : Fin (2 * (r + 1)), boolNat (x i) :=
        Finset.sum_le_sum_of_subset hsub

/-! ### 3. Binary Entropy Bounds and Coordinate-Wise Conditional Entropy -/

/-- `binaryEntropy` is monotone nondecreasing on `[0, 1/2]`. -/
lemma binaryEntropy_mono_Icc {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binaryEntropy p ≤ binaryEntropy q := by
  by_cases hpeq : p = q
  · rw [hpeq]
  have hlt : p < q := lt_of_le_of_ne hpq hpeq
  have hderiv : ∀ x ∈ Set.Ioo p q,
      HasDerivAt binaryEntropy (Real.log ((1 - x) / x) / Real.log 2) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hp0 hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 (by linarith)
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    -- On `(0, 1)`, `binaryEntropy x = -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2`.
    have heq : binaryEntropy =ᶠ[nhds x] fun t => -(t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr (sub_pos.mpr ht.2))]
      ring
    rw [heq.hasDerivAt_iff]
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx0))
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
        norm_num
      exact hsub.mul ((Real.hasDerivAt_log (ne_of_gt h1x)).comp x hsub)
    have hd := ((hd1.add hd2).neg).div_const (Real.log 2)
    convert hd using 1
    rw [Real.log_div (ne_of_gt h1x) (ne_of_gt hx0)]
    field_simp [ne_of_gt hx0, ne_of_gt h1x, hlog2]
    ring
  have hcont : ContinuousOn binaryEntropy (Set.Icc p q) := by
    have hc : Continuous binaryEntropy := by
      unfold binaryEntropy
      have hc1 : Continuous negPLogP := by
        -- `negPLogP x = -(x * Real.log x) / Real.log 2` for `x ≥ 0` and `0` for `x ≤ 0`
        have heq : negPLogP = fun x => -(max x 0 * Real.log (max x 0)) / Real.log 2 := by
          funext x; unfold negPLogP log2
          by_cases h : x ≤ 0
          · rw [if_pos h, max_eq_right h]; simp
          · rw [if_neg h, max_eq_left (le_of_not_ge h)]; ring
        rw [heq]
        exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _
      exact hc1.add (hc1.comp (continuous_const.sub continuous_id))
    exact hc.continuousOn
  have hnonneg : ∀ x ∈ Set.Ioo p q, 0 ≤ Real.log ((1 - x) / x) / Real.log 2 := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hp0 hx.1
    have hx12 : x ≤ 1 / 2 := le_trans (le_of_lt hx.2) hq
    have hge1 : 1 ≤ (1 - x) / x := by rw [le_div_iff₀ hx0]; linarith
    exact div_nonneg (Real.log_nonneg hge1) (le_of_lt (Real.log_pos (by norm_num)))
  exact monotoneOn_of_deriv_nonneg (convex_Icc p q) hcont
    (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hderiv x (by simpa [interior_Icc] using hx)).deriv]
      exact hnonneg x (by simpa [interior_Icc] using hx))
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

/-- Perturbation lower bound in Lemma 5: for `0 < ε ≤ 1/2` and `1/2 ≤ q ≤ 1`,
`h_2(ε q) - ε h_2(q) ≥ h_2(ε / 2) - ε`. -/
lemma binaryEntropy_perturbation_lb {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    binaryEntropy (ε / 2) - ε ≤ binaryEntropy (ε * q) - ε * binaryEntropy q := by
  have h1 : binaryEntropy (ε / 2) ≤ binaryEntropy (ε * q) :=
    binaryEntropy_mono_Icc (by linarith) (by nlinarith) (by nlinarith)
  have h2 : binaryEntropy q ≤ 1 := binaryEntropy_le_one (by linarith) hq1
  nlinarith

/-- Upper bound `h_2(2^{-d}) ≤ (d + 2) * 2^{-d}` for `d ≥ 1`. -/
lemma binaryEntropy_pow_two_neg_le (d : ℕ) (hd : 1 ≤ d) :
    binaryEntropy ((1 / 2 : ℝ) ^ d) ≤ ((d : ℝ) + 2) * (1 / 2 : ℝ) ^ d := by
  set p := (1 / 2 : ℝ) ^ d
  have hp0 : 0 < p := by positivity
  have hp12 : p ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 1 / 2 := pow_one _
  have h1p : 0 < 1 - p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr h1p)]
  -- First term: `-p * Real.log p / Real.log 2 = d * p`
  have hterm1 : -(p * (Real.log p / Real.log 2)) = (d : ℝ) * p := by
    have hlp : Real.log p = -((d : ℝ) * Real.log 2) := by
      simp only [p, one_div, inv_pow, Real.log_inv, Real.log_pow]
    rw [hlp]; field_simp [ne_of_gt hlog2]
  -- Second term: `-(1 - p) * Real.log (1 - p) / Real.log 2 ≤ p / Real.log 2 ≤ 2 * p`
  have hterm2 : -((1 - p) * (Real.log (1 - p) / Real.log 2)) ≤ 2 * p := by
    have hlog_ub : Real.log (1 / (1 - p)) ≤ p / (1 - p) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - p) by positivity)
      have hsub : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp [ne_of_gt h1p]; ring
      linarith
    have hneg_log : -Real.log (1 - p) ≤ p / (1 - p) := by
      rwa [one_div, Real.log_inv] at hlog_ub
    have hmul : (1 - p) * (-Real.log (1 - p)) ≤ p := by
      have := mul_le_mul_of_nonneg_left hneg_log (le_of_lt h1p)
      rwa [mul_div_cancel₀ _ (ne_of_gt h1p)] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h1
        rw [one_div, ← Real.exp_neg, neg_neg] at hinv
        norm_num at hinv; exact hinv
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hdiv : (1 - p) * (-Real.log (1 - p)) / Real.log 2 ≤ p / Real.log 2 :=
      div_le_div_of_nonneg_right hmul (le_of_lt hlog2)
    have hp_div : p / Real.log 2 ≤ 2 * p := by
      rw [div_le_iff₀ hlog2]; nlinarith
    have heq : -((1 - p) * (Real.log (1 - p) / Real.log 2)) = (1 - p) * (-Real.log (1 - p)) / Real.log 2 := by ring
    linarith
  linarith

/-- Geometric-linear sum bound: `∑_{d=1}^N (d + 2) * (1/2)^d ≤ 4`. -/
lemma sum_linear_pow_half_le_four (N : ℕ) :
    ∑ d ∈ Finset.range N, (((d + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (d + 1) ≤ 4 := by
  -- Exact closed form: `∑_{d=0}^{N-1} (d + 3) * (1/2)^{d+1} = 4 - (N + 4) * (1/2)^N ≤ 4`!
  have hclosed : ∀ k : ℕ,
      ∑ d ∈ Finset.range k, (((d + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (d + 1) =
        4 - ((k : ℝ) + 4) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]; ring
  rw [hclosed N]
  have : 0 ≤ ((N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- For any joint distribution `P` on `Bool × Bool`, `H(A | B) ≤ h_2(Pr(A ≠ B))`. -/
lemma binary_condEntropy_le_binaryEntropy_neq (P : ProbDist (Bool × Bool)) :
    condEntropy P ≤ binaryEntropy (∑ ab : Bool × Bool, if ab.1 ≠ ab.2 then P.pmf ab else 0) := by
  -- `H(A | B) = H(A, B) - H(B) = H(A ^^ B, B) - H(B) = H(A ^^ B | B) ≤ H(A ^^ B) = h_2(Pr(A ≠ B))`!
  let e : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun ab => (xor ab.1 ab.2, ab.2)
      invFun := fun zb => (xor zb.1 zb.2, zb.2)
      left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
      right_inv := fun ⟨z, b⟩ => by cases z <;> cases b <;> rfl }
  let Q : ProbDist (Bool × Bool) := P.map e
  have hH_eq : shannonEntropy Q = shannonEntropy P := by
    unfold shannonEntropy Q ProbDist.map; dsimp only
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    congr 1
    rw [Finset.sum_eq_single ab]
    · simp
    · intro ab' _ hne; simp [e.injective.ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsnd_eq : Q.snd = P.snd := by
    apply probDist_ext; intro b
    unfold Q ProbDist.snd ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    trans (∑ ab : Bool × Bool, if ab.2 = b then P.pmf ab else 0)
    · refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.sum_eq_single (xor ab.1 ab.2)]
      · by_cases h : ab.2 = b <;> simp [e, h]
      · intro z _ hne; simp [e, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hcond_le : condEntropy Q ≤ shannonEntropy Q.fst := by
    have hmi := InfoTheory.Bridge.mutualInfo_nonneg Q
    unfold mutualInfo at hmi
    unfold condEntropy
    linarith
  have hcond_eq : condEntropy P = condEntropy Q := by
    unfold condEntropy; rw [hH_eq, hsnd_eq]
  rw [hcond_eq]
  refine le_trans hcond_le ?_
  -- `shannonEntropy Q.fst = binaryEntropy (Pr(A ≠ B))`
  have hQtrue : Q.fst.pmf true = ∑ ab : Bool × Bool, if ab.1 ≠ ab.2 then P.pmf ab else 0 := by
    unfold Q ProbDist.fst ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_eq_single ab.2]
    · cases h1 : ab.1 <;> cases h2 : ab.2 <;> simp [e, h1, h2]
    · intro b _ hne; simp [e, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQfalse : Q.fst.pmf false = 1 - Q.fst.pmf true := by
    have := Q.fst.sum_one; rw [Fintype.sum_bool] at this; linarith
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, hQfalse, hQtrue, add_comm]

/-- Coordinate-wise upper bound on conditional entropy of two length-`n` Boolean vectors:
`H(Y | Ỹ) ≤ ∑ t, h_2(Pr(Y_t ≠ Ỹ_t))`. -/
lemma condEntropy_vec_le_sum_binaryEntropy_neq {n : ℕ}
    (P : ProbDist ((Fin n → Bool) × (Fin n → Bool))) :
    condEntropy P ≤
      ∑ t : Fin n, binaryEntropy (∑ yy : (Fin n → Bool) × (Fin n → Bool),
        if yy.1 t ≠ yy.2 t then P.pmf yy else 0) := by
  refine le_trans (condEntropy_vec_le_sum P) (Finset.sum_le_sum fun t _ => ?_)
  -- `H(Y_t | Ỹ) ≤ H(Y_t | Ỹ_t) ≤ h_2(Pr(Y_t ≠ Ỹ_t))`!
  let Q : ProbDist (Bool × (Fin n → Bool)) := P.map (fun yy => (yy.1 t, yy.2))
  let Q_t : ProbDist (Bool × Bool) := P.map (fun yy => (yy.1 t, yy.2 t))
  have hQ_t_eq : Q_t = Q.map (fun ay => (ay.1, ay.2 t)) := by
    unfold Q Q_t; rw [probDist_map_comp]; rfl
  have hdata : condEntropy Q ≤ condEntropy Q_t := by
    -- Data processing: `I(Y_t; Ỹ_t) ≤ I(Y_t; Ỹ)` ⇒ `H(Y_t | Ỹ) ≤ H(Y_t | Ỹ_t)`!
    have hmi := mutualInfo_map_snd_le Q (fun y => y t)
    rw [← hQ_t_eq] at hmi
    have hfst : Q_t.fst = Q.fst := by
      apply probDist_ext; intro a
      unfold Q_t Q ProbDist.fst ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      trans (∑ yy : (Fin n → Bool) × (Fin n → Bool), if yy.1 t = a then P.pmf yy else 0)
      · refine Finset.sum_congr rfl fun yy _ => ?_
        rw [Finset.sum_eq_single (yy.2 t)]
        · by_cases h : yy.1 t = a <;> simp [h]
        · intro b _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · symm; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yy _ => ?_
        rw [Finset.sum_eq_single yy.2]
        · by_cases h : yy.1 t = a <;> simp [h]
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy, hfst] at hmi
    linarith
  refine le_trans hdata ?_
  refine le_trans (binary_condEntropy_le_binaryEntropy_neq Q_t) (le_of_eq ?_)
  congr 1
  unfold Q_t ProbDist.map; dsimp only
  trans (∑ yy : (Fin n → Bool) × (Fin n → Bool), ∑ ab : Bool × Bool,
      if ab.1 ≠ ab.2 then (if (yy.1 t, yy.2 t) = ab then P.pmf yy else 0) else 0)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ => by
      by_cases h : ab.1 ≠ ab.2
      · rw [if_pos h]
        refine Finset.sum_congr rfl fun yy _ => by
          rw [if_pos h]; by_cases h2 : (yy.1 t, yy.2 t) = ab <;> simp [h2]
      · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun yy _ => by rw [if_neg h]
  · refine Finset.sum_congr rfl fun yy _ => ?_
    rw [Finset.sum_eq_single (yy.1 t, yy.2 t)]
    · simp
    · intro ab _ hne; split_ifs with h1 h2
      · exact absurd h2.symm hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 4. `J`-Cell Overwrite Coupling and Proof of Lemma 5 (`lem:zerorun`) -/

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Overwrite cell `j` (indices `[j*(m+1), (j+1)*(m+1))`) with `false` whenever `f j = true`. -/
def overwriteInput (J m : ℕ) (f : Fin J → Bool) (x : Fin (J * (m + 1)) → Bool) :
    Fin (J * (m + 1)) → Bool :=
  fun i =>
    have hj : i.1 / (m + 1) < J := div_lt_of_lt_mul_right i.2
    if f ⟨i.1 / (m + 1), hj⟩ then false else x i

/-- Distance from index `t` to the end of the most recent overwritten cell (0 if inside an
overwritten cell or before any overwritten cell). Specifically, if `f` has an overwritten cell
strictly before `t / (m+1)` and `f (t / (m+1)) = false`, returns `t - lastOverwrittenEnd + 1 ≥ 1`. -/
def distAfterOverwrite (J m : ℕ) (f : Fin J → Bool) (t : Fin (J * (m + 1))) : ℕ :=
  let j := t.1 / (m + 1)
  have hj : j < J := div_lt_of_lt_mul_right t.2
  if f ⟨j, hj⟩ then 0
  else
    let prev := (Finset.univ.filter fun j' : Fin J => j'.1 < j ∧ f j' = true)
    if h : prev.Nonempty then
      t.1 - (prev.max' h).1 * (m + 1) - m
    else 0

/-- If `x` and `x'` agree on `[a, b]` (`a ≤ b < n`), and `c` has at least one `false` in
`[a, b)` (wait: `trapdoorStep s x false` puts `x` in the box! So if `c k = false` at some
`a ≤ k < b`, then `stateAt s₀ x c (k+1) = x k = x' k = stateAt s₀ x' c (k+1)`, and hence
`trapdoorOut s₀ x c b = trapdoorOut s₀ x' c b`!). -/
lemma trapdoorOut_eq_of_agree_and_false_coin {n : ℕ} (s₀ : Bool) (x x' c : Fin n → Bool)
    (a b : ℕ) (hab : a ≤ b) (hbn : b < n)
    (hagree : ∀ k : Fin n, a ≤ k.1 → k.1 ≤ b → x k = x' k)
    (hcoin : ∃ k : Fin n, a ≤ k.1 ∧ k.1 < b ∧ c k = false) :
    trapdoorOut s₀ x c ⟨b, hbn⟩ = trapdoorOut s₀ x' c ⟨b, hbn⟩ := by
  obtain ⟨k0, hk0_ge, hk0_lt, hk0_c⟩ := hcoin
  -- At `k0 + 1`, both states equal `x k0 = x' k0`!
  have hst_eq : ∀ t : ℕ, (ht1 : k0.1 + 1 ≤ t) → (ht2 : t ≤ b) →
      stateAt s₀ x c ⟨t, by omega⟩ = stateAt s₀ x' c ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro ht1 _; omega
    | succ t iht =>
      intro ht1 ht2
      have ht_lt : t < n := by omega
      have hsucc : (⟨t + 1, by omega⟩ : Fin (n + 1)) = (⟨t, ht_lt⟩ : Fin n).succ := rfl
      rw [hsucc, stateAt_succ, stateAt_succ]
      by_cases htk : t = k0.1
      · have hfin : (⟨t, ht_lt⟩ : Fin n) = k0 := Fin.ext htk
        rw [hfin, hk0_c, hagree k0 hk0_ge (by omega)]
        simp [trapdoorStep]
      · have hst := iht (by omega) (by omega)
        have hcastt : (⟨t, ht_lt⟩ : Fin n).castSucc = ⟨t, by omega⟩ := rfl
        have hlt_b : t ≤ b := by omega
        have hge_a : a ≤ t := by omega
        have hfin_lt : (⟨t, ht_lt⟩ : Fin n).1 ≤ b := hlt_b
        have hfin_ge : a ≤ (⟨t, ht_lt⟩ : Fin n).1 := hge_a
        rw [hcastt, hst, hagree ⟨t, ht_lt⟩ hfin_ge hfin_lt]
  unfold trapdoorOut
  have hb_st := hst_eq b (by omega) le_rfl
  have hcast : (⟨b, hbn⟩ : Fin n).castSucc = ⟨b, by omega⟩ := rfl
  rw [hcast, hb_st, hagree ⟨b, hbn⟩ hab le_rfl]

/-- Under `overwriteInput J m f x`, at any coordinate `t` outside overwritten cells:
- if no overwritten cell precedes `t`, then `Y_t = Ỹ_t` for every coin `c`;
- if `d = distAfterOverwrite J m f t ≥ 1`, then `Y_t ≠ Ỹ_t` implies `c k = true` for all
  `k ∈ [t - d, t - 1]`, which has coin probability `≤ (1/2)^d`! -/
lemma overwrite_neq_coin_prob_le (J m : ℕ) (f : Fin J → Bool) (s₀ : Bool)
    (x : Fin (J * (m + 1)) → Bool) (t : Fin (J * (m + 1)))
    (hnot : f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = false) :
    (∑ c : Fin (J * (m + 1)) → Bool,
      if trapdoorOut s₀ x c t ≠ trapdoorOut s₀ (overwriteInput J m f x) c t then
        (coinDist (J * (m + 1))).pmf c
      else 0) ≤
    if distAfterOverwrite J m f t = 0 then 0 else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t) := by
  let n := J * (m + 1)
  let x' := overwriteInput J m f x
  let j := t.1 / (m + 1)
  have hj : j < J := div_lt_of_lt_mul_right t.2
  let prev := Finset.univ.filter fun j' : Fin J => j'.1 < j ∧ f j' = true
  by_cases hprev : prev.Nonempty
  · let j_last := prev.max' hprev
    have hj_last_mem : j_last ∈ prev := Finset.max'_mem prev hprev
    have hj_last_lt : j_last.1 < j := (Finset.mem_filter.mp hj_last_mem).2.1
    let a := (j_last.1 + 1) * (m + 1)
    have ha_le : a ≤ t.1 := by
      have h1 : (j_last.1 + 1) * (m + 1) ≤ j * (m + 1) := Nat.mul_le_mul_right (m + 1) hj_last_lt
      have h2 : j * (m + 1) ≤ t.1 := Nat.div_mul_le_self t.1 (m + 1)
      omega
    have hd_eq : distAfterOverwrite J m f t = t.1 - a + 1 := by
      unfold distAfterOverwrite; dsimp only
      rw [if_neg (by simp [hnot]), dif_pos hprev]
      have h1 : (j_last.1 + 1) * (m + 1) = j_last.1 * (m + 1) + m + 1 := by ring
      have h2 : a = (j_last.1 + 1) * (m + 1) := rfl
      have h3 : j_last.1 * (m + 1) + m + 1 ≤ t.1 := by omega
      change t.1 - j_last.1 * (m + 1) - m = t.1 - a + 1
      omega
    have hd_pos : 1 ≤ distAfterOverwrite J m f t := by omega
    rw [if_neg (by omega)]
    -- On `[a, t.1]`, `x` and `x'` agree!
    have hagree : ∀ k : Fin n, a ≤ k.1 → k.1 ≤ t.1 → x k = x' k := by
      intro k hka hkt
      dsimp only [x', overwriteInput]
      have hk_div_le : k.1 / (m + 1) ≤ j := Nat.div_le_div_right hkt
      have hk_div_gt : j_last.1 < k.1 / (m + 1) := by
        have h1 : (j_last.1 + 1) * (m + 1) ≤ k.1 := hka
        have h2 : j_last.1 + 1 ≤ k.1 / (m + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr h1
        omega
      have hfk : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ = false := by
        by_cases heq : k.1 / (m + 1) = j
        · convert hnot using 2; exact Fin.ext heq
        · cases hfv : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩
          · rfl
          · exfalso
            have hmem : (⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ : Fin J) ∈ prev :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hfv⟩
            have hle := Finset.le_max' prev _ hmem
            change k.1 / (m + 1) ≤ j_last.1 at hle
            omega
      simp [hfk]
    -- Also `trapdoorOut s₀ x c t ≠ trapdoorOut s₀ x' c t` forces `c k = true` for ALL `k ∈ [a, t.1)`:
    -- Wait: what about `k = t.1`? If `t.1 = a` (`d = 1`), does `Y_t ≠ Ỹ_t` force `c t = false`?
    -- YES!! If `c t = true`, then `trapdoorOut s₀ x c t = (trapdoorStep s x_t true).1 = x_t = x'_t = trapdoorOut s₀ x' c t`!
    -- So `Y_t ≠ Ỹ_t` forces `c k = true` for all `a ≤ k < t.1` AND `c t = false`! That's `t.1 - a + 1 = d` fixed coin bits!!
    have hforced : ∀ c : Fin n → Bool,
        trapdoorOut s₀ x c t ≠ trapdoorOut s₀ x' c t →
        (∀ k : Fin n, a ≤ k.1 → k.1 < t.1 → c k = true) ∧ c t = false := by
      intro c hne
      constructor
      · intro k hka hkt
        cases hck : c k
        · exfalso; exact hne (trapdoorOut_eq_of_agree_and_false_coin s₀ x x' c a t.1 ha_le t.2 hagree ⟨k, hka, hkt, hck⟩)
        · rfl
      · cases hct : c t
        · rfl
        · exfalso; apply hne
          unfold trapdoorOut
          rw [hct, hagree t ha_le le_rfl]
          simp [trapdoorStep]
    -- Bound the sum by the probability of the cylinder event `(∀ k ∈ [a, t.1), c k = true) ∧ c t = false`, which is `(1/2)^d`!
    set d := t.1 - a + 1
    let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => a ≤ k.1 ∧ k.1 ≤ t.1
    have hS_card : S.card = d := by
      have hbij : S.card = (Finset.Icc a t.1).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro b hb
          have hb' := Finset.mem_Icc.mp hb
          have ht_lt : t.1 < n := t.2
          exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    let target : Fin n → Bool := fun k => if k = t then false else true
    calc (∑ c : Fin n → Bool, if trapdoorOut s₀ x c t ≠ trapdoorOut s₀ x' c t then (coinDist n).pmf c else 0)
        ≤ ∑ c : Fin n → Bool, if (∀ k ∈ S, c k = target k) then (coinDist n).pmf c else 0 := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases h1 : trapdoorOut s₀ x c t ≠ trapdoorOut s₀ x' c t
          · have h2 : ∀ k ∈ S, c k = target k := by
              intro k hk
              have hk' := (Finset.mem_filter.mp hk).2
              by_cases hkt : k = t
              · subst hkt; simp [target, (hforced c h1).2]
              · have hlt : k.1 < t.1 := lt_of_le_of_ne hk'.2 (fun h => hkt (Fin.ext h))
                simp [target, hkt, (hforced c h1).1 k hk'.1 hlt]
            rw [if_pos h1, if_pos h2]
          · simp only [h1, ↓reduceIte]; split_ifs
            · exact (coinDist n).nonneg c
            · exact le_rfl
      _ = (1 / 2 : ℝ) ^ d := by
          -- Count of `c : Fin n → Bool` matching `target` on `S` is `2^{n - d}`, each with weight `(1/2)^n`!
          simp_rw [coinDist_pmf]
          have hcard : (Finset.univ.filter fun c : Fin n → Bool => ∀ k ∈ S, c k = target k).card = 2 ^ (n - d) := by
            let e : {c : Fin n → Bool // ∀ k ∈ S, c k = target k} ≃ ({k : Fin n // k ∉ S} → Bool) :=
              { toFun := fun ⟨c, _⟩ ⟨k, _⟩ => c k
                invFun := fun g => ⟨fun k => if h : k ∈ S then target k else g ⟨k, h⟩,
                  fun k hk => by simp [hk]⟩
                left_inv := fun ⟨c, hc⟩ => Subtype.ext (by funext k; by_cases h : k ∈ S <;> simp [h, hc])
                right_inv := fun g => by funext ⟨k, hk⟩; simp [hk] }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
          rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
          have hdn : d ≤ n := by have := t.2; omega
          have hpow : (2 : ℝ) ^ (n - d) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ d := by
            have h1 : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
            have h2 : (2 : ℝ) ^ (n - d) * (1 / 2 : ℝ) ^ (n - d) = 1 := by rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ (n - d) * (1 / 2 : ℝ) ^ n
                = (2 : ℝ) ^ (n - d) * ((1 / 2 : ℝ) ^ (n - d) * (1 / 2 : ℝ) ^ d) := by
                  congr 1; conv_lhs => rw [h1, pow_add]
              _ = ((2 : ℝ) ^ (n - d) * (1 / 2 : ℝ) ^ (n - d)) * (1 / 2 : ℝ) ^ d := by ring
              _ = (1 / 2 : ℝ) ^ d := by rw [h2, one_mul]
          simpa [Nat.cast_pow] using hpow
      _ = (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t) := by rw [hd_eq]
  · -- No overwritten cell precedes `t`, so `x = x'` on `[0, t.1]` and `Y_t = Ỹ_t` identically!
    have hd0 : distAfterOverwrite J m f t = 0 := by
      unfold distAfterOverwrite; dsimp only
      rw [if_neg (by simp [hnot]), dif_neg hprev]
    rw [if_pos hd0]
    have hagree : ∀ k : Fin n, k.1 ≤ t.1 → x k = x' k := by
      intro k hkt
      dsimp only [x', overwriteInput]
      have hk_div_le : k.1 / (m + 1) ≤ j := Nat.div_le_div_right hkt
      have hfk : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ = false := by
        by_cases heq : k.1 / (m + 1) = j
        · convert hnot using 2; exact Fin.ext heq
        · cases hfv : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩
          · rfl
          · exfalso
            exact hprev ⟨⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hfv⟩⟩
      simp [hfk]
    have heq_out : ∀ c : Fin n → Bool, trapdoorOut s₀ x c t = trapdoorOut s₀ x' c t := by
      intro c
      have ht_lt : t.1 < n := t.2
      have hst : ∀ k : ℕ, (hk : k ≤ t.1) → stateAt s₀ x c ⟨k, by omega⟩ = stateAt s₀ x' c ⟨k, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have hk_lt : k < n := by omega
          have hsucc : (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, hk_lt⟩ : Fin n).succ := rfl
          have hcastk : (⟨k, hk_lt⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
          have hkt : k ≤ t.1 := by omega
          rw [hsucc, stateAt_succ, stateAt_succ, hcastk, ihk hkt, hagree ⟨k, hk_lt⟩ hkt]
      unfold trapdoorOut
      have hcast : t.castSucc = ⟨t.1, by omega⟩ := rfl
      rw [hcast, hst t.1 le_rfl, hagree t le_rfl]
    exact le_of_eq (Finset.sum_eq_zero fun c _ => if_neg (not_not.mpr (heq_out c)))

/-- Expected mismatch increase from `overwriteInput J m f` is at most `(countOnes f) * (m + 3)`. -/
lemma mismatch_increase_overwrite_le (J m : ℕ) (f : Fin J → Bool) (s₀ : Bool)
    (x : Fin (J * (m + 1)) → Bool) :
    (∑ t : Fin (J * (m + 1)),
      |boolToReal (overwriteInput J m f x t) - belief s₀ (overwriteInput J m f x) t.castSucc|) -
    (∑ t : Fin (J * (m + 1)),
      |boolToReal (x t) - belief s₀ x t.castSucc|) ≤
    (countOnes f : ℝ) * ((m : ℝ) + 3) := by
  let n := J * (m + 1)
  set x' := overwriteInput J m f x
  rw [← Finset.sum_sub_distrib]
  -- Pointwise bound at each coordinate `t`:
  -- - if `f (t / (m+1)) = true`: difference ≤ 1.
  -- - if `f (t / (m+1)) = false` and `d = distAfterOverwrite J m f t = 0`: difference = 0.
  -- - if `f (t / (m+1)) = false` and `d ≥ 1`: `x' t = x t`, and `|belief x' t - belief x t| ≤ (1/2)^(d - 1)`!
  have hpt : ∀ t : Fin n,
      |boolToReal (x' t) - belief s₀ x' t.castSucc| - |boolToReal (x t) - belief s₀ x t.castSucc| ≤
      if f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ then 1
      else if distAfterOverwrite J m f t = 0 then 0
      else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1) := by
    intro t
    have hj : t.1 / (m + 1) < J := div_lt_of_lt_mul_right t.2
    by_cases hft : f ⟨t.1 / (m + 1), hj⟩ = true
    · rw [if_pos hft]
      have h1 : |boolToReal (x' t) - belief s₀ x' t.castSucc| ≤ 1 := by
        rcases belief_mem_Icc s₀ x' t.castSucc with ⟨hb0, hb1⟩
        cases x' t <;> simp [boolToReal, abs_le] <;> constructor <;> linarith
      have h2 : 0 ≤ |boolToReal (x t) - belief s₀ x t.castSucc| := abs_nonneg _
      linarith
    · have hff : f ⟨t.1 / (m + 1), hj⟩ = false := by cases h : f ⟨t.1 / (m + 1), hj⟩ <;> simp_all
      rw [if_neg hft]
      have hxt : x' t = x t := by unfold x' overwriteInput; simp [hff]
      rw [hxt]
      have htri : |boolToReal (x t) - belief s₀ x' t.castSucc| - |boolToReal (x t) - belief s₀ x t.castSucc| ≤
          |belief s₀ x' t.castSucc - belief s₀ x t.castSucc| := by
        have := abs_sub_abs_le_abs_sub (boolToReal (x t) - belief s₀ x' t.castSucc)
          (boolToReal (x t) - belief s₀ x t.castSucc)
        have hsub : (boolToReal (x t) - belief s₀ x' t.castSucc) - (boolToReal (x t) - belief s₀ x t.castSucc) =
            -(belief s₀ x' t.castSucc - belief s₀ x t.castSucc) := by ring
        rw [hsub, abs_neg] at this
        exact this
      refine le_trans htri ?_
      let j := t.1 / (m + 1)
      let prev := Finset.univ.filter fun j' : Fin J => j'.1 < j ∧ f j' = true
      have ht_lt : t.1 < n := t.2
      by_cases hprev : prev.Nonempty
      · let j_last := prev.max' hprev
        have hj_last_lt : j_last.1 < j := (Finset.mem_filter.mp (Finset.max'_mem prev hprev)).2.1
        let a := (j_last.1 + 1) * (m + 1)
        have ha_le : a ≤ t.1 := by
          have h1 : (j_last.1 + 1) * (m + 1) ≤ j * (m + 1) := Nat.mul_le_mul_right (m + 1) hj_last_lt
          have h2 : j * (m + 1) ≤ t.1 := Nat.div_mul_le_self t.1 (m + 1)
          omega
        have hd_eq : distAfterOverwrite J m f t = t.1 - a + 1 := by
          unfold distAfterOverwrite; dsimp only
          rw [if_neg (by simp [hff]), dif_pos hprev]
          have h1 : (j_last.1 + 1) * (m + 1) = j_last.1 * (m + 1) + m + 1 := by ring
          have h2 : a = (j_last.1 + 1) * (m + 1) := rfl
          have h3 : j_last.1 * (m + 1) + m + 1 ≤ t.1 := by omega
          change t.1 - j_last.1 * (m + 1) - m = t.1 - a + 1
          omega
        rw [if_neg (by omega)]
        -- By induction on `k ≤ t.1 - a`, `|belief s₀ x' (a + k) - belief s₀ x (a + k)| ≤ (1/2)^k`!
        have hagree : ∀ k : Fin n, a ≤ k.1 → k.1 < t.1 → x' k = x k := by
          intro k hka hkt
          unfold x' overwriteInput
          have hk_div_le : k.1 / (m + 1) ≤ j := Nat.div_le_div_right (le_of_lt hkt)
          have hk_div_gt : j_last.1 < k.1 / (m + 1) := by
            have h2 : j_last.1 + 1 ≤ k.1 / (m + 1) :=
              (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hka
            omega
          have hfk : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ = false := by
            by_cases heq : k.1 / (m + 1) = j
            · convert hff using 2; exact Fin.ext heq
            · cases hfv : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩
              · rfl
              · exfalso
                have hmem : (⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ : Fin J) ∈ prev :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hfv⟩
                have hle := Finset.le_max' prev _ hmem
                change k.1 / (m + 1) ≤ j_last.1 at hle; omega
          simp [hfk]
        have hdecay : ∀ k : ℕ, (hk : a + k ≤ t.1) →
            |belief s₀ x' ⟨a + k, by omega⟩ - belief s₀ x ⟨a + k, by omega⟩| ≤ (1 / 2 : ℝ) ^ k := by
          intro k
          induction k with
          | zero =>
            intro _
            rcases belief_mem_Icc s₀ x' ⟨a + 0, by omega⟩ with ⟨h10, h11⟩
            rcases belief_mem_Icc s₀ x ⟨a + 0, by omega⟩ with ⟨h20, h21⟩
            rw [pow_zero, abs_le]; constructor <;> linarith
          | succ k ihk =>
            intro hk
            have hak_lt : a + k < n := by omega
            have hsucc : (⟨a + (k + 1), by omega⟩ : Fin (n + 1)) = (⟨a + k, hak_lt⟩ : Fin n).succ := by
              ext; simp; omega
            have hge_a : a ≤ a + k := Nat.le_add_right a k
            have hlt_t : a + k < t.1 := by omega
            rw [hsucc, belief_succ, belief_succ, hagree ⟨a + k, hak_lt⟩ hge_a hlt_t]
            have hsub : (belief s₀ x' ⟨a + k, by omega⟩ + boolToReal (x ⟨a + k, hak_lt⟩)) / 2 -
                (belief s₀ x ⟨a + k, by omega⟩ + boolToReal (x ⟨a + k, hak_lt⟩)) / 2 =
                (1 / 2 : ℝ) * (belief s₀ x' ⟨a + k, by omega⟩ - belief s₀ x ⟨a + k, by omega⟩) := by ring
            have hcast : (⟨a + k, hak_lt⟩ : Fin n).castSucc = ⟨a + k, by omega⟩ := rfl
            rw [hcast, hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
            exact mul_le_mul_of_nonneg_left (ihk (by omega)) (by norm_num)
        have hcast : t.castSucc = ⟨a + (t.1 - a), by omega⟩ := by ext; simp [Nat.add_sub_cancel' ha_le]
        rw [hcast, hd_eq, Nat.add_sub_cancel]
        exact hdecay (t.1 - a) (by omega)
      · -- No overwritten cell precedes `t`: `x' = x` on `[0, t.1)`, so `belief s₀ x' t = belief s₀ x t`!
        have hd0 : distAfterOverwrite J m f t = 0 := by
          unfold distAfterOverwrite; dsimp only; rw [if_neg (by simp [hff]), dif_neg hprev]
        rw [if_pos hd0]
        have hagree : ∀ k : Fin n, k.1 < t.1 → x' k = x k := by
          intro k hkt
          unfold x' overwriteInput
          have hk_div_le : k.1 / (m + 1) ≤ j := Nat.div_le_div_right (le_of_lt hkt)
          have hfk : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ = false := by
            by_cases heq : k.1 / (m + 1) = j
            · convert hff using 2; exact Fin.ext heq
            · cases hfv : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩
              · rfl
              · exfalso
                exact hprev ⟨⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hfv⟩⟩
          simp [hfk]
        have hbel : ∀ k : ℕ, (hk : k ≤ t.1) → belief s₀ x' ⟨k, by omega⟩ = belief s₀ x ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            have hk_lt : k < n := by omega
            have hsucc : (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, hk_lt⟩ : Fin n).succ := rfl
            have hcastk : (⟨k, hk_lt⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
            have hkt : k < t.1 := by omega
            rw [hsucc, belief_succ, belief_succ, hcastk, ihk (by omega), hagree ⟨k, hk_lt⟩ hkt]
        have hcast : t.castSucc = ⟨t.1, by omega⟩ := rfl
        rw [hcast, hbel t.1 le_rfl, sub_self, abs_zero]
  refine le_trans (Finset.sum_le_sum fun t _ => hpt t) ?_
  -- Group the sum on RHS:
  -- 1. Overwritten coordinates: exactly `(countOnes f) * (m + 1)` terms, each `1`.
  -- 2. Non-overwritten coordinates with `d ≥ 1`: each maps injectively to `(j_last, d - 1)` where
  --    `f j_last = true` and `d - 1 < n`, contributing `(1/2)^(d-1)`; summing over `d - 1` gives `≤ 2` per `j_last`!
  let overSet := Finset.univ.filter fun t : Fin n =>
    f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = true
  let tailSet := Finset.univ.filter fun t : Fin n =>
    f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = false ∧
      distAfterOverwrite J m f t ≠ 0
  have hsplit : (∑ t : Fin n,
      if f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ then (1 : ℝ)
      else if distAfterOverwrite J m f t = 0 then 0
      else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1)) =
      (overSet.card : ℝ) + ∑ t ∈ tailSet, (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1) := by
    rw [← Finset.sum_add_sum_compl overSet]
    congr 1
    · rw [Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_filter.mp ht).2),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · trans (∑ t ∈ overSetᶜ, if distAfterOverwrite J m f t = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1))
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hnf : f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ ≠ true := by
          simpa [overSet] using ht
        rw [if_neg hnf]
      · rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_congr ?_ (fun t ht => by
          have hne0 : distAfterOverwrite J m f t ≠ 0 := (Finset.mem_filter.mp ht).2.2
          rw [if_neg hne0])
        ext t; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, overSet, tailSet]
        cases h : f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩
        · simp only [Bool.false_eq_true, not_false_eq_true, true_and, ne_eq]
          by_cases hd : distAfterOverwrite J m f t = 0
          · simp [hd]
          · simp only [hd, ↓reduceIte, not_false_eq_true, iff_true]; positivity
        · simp
  rw [hsplit]
  -- `overSet.card = countOnes f * (m + 1)`
  have hover_card : (overSet.card : ℝ) = (countOnes f : ℝ) * ((m : ℝ) + 1) := by
    have hnat : overSet.card = countOnes f * (m + 1) := by
      have h1 : countOnes f = (Finset.univ.filter fun j : Fin J => f j = true).card := by
        unfold countOnes
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => by cases f j <;> rfl
      rw [h1]
      have hbij : overSet.card = ((Finset.univ.filter fun j : Fin J => f j = true) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).card := by
        refine Finset.card_bij (fun t _ => (⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩,
            ⟨t.1 % (m + 1), Nat.mod_lt t.1 (Nat.succ_pos m)⟩)) ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _⟩
        · intro t1 _ t2 _ h
          have h1 := congrArg (fun p : Fin J × Fin (m + 1) => p.1.1) h
          have h2 := congrArg (fun p : Fin J × Fin (m + 1) => p.2.1) h
          dsimp only at h1 h2
          exact Fin.ext (by
            have hd1 := Nat.div_add_mod t1.1 (m + 1)
            have hd2 := Nat.div_add_mod t2.1 (m + 1)
            rw [h1, h2] at hd1; linarith)
        · intro ⟨j, r⟩ hjr
          have hjf := (Finset.mem_filter.mp (Finset.mem_product.mp hjr).1).2
          have hlt : j.1 * (m + 1) + r.1 < n := by
            have : (j.1 + 1) * (m + 1) ≤ J * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
            have : j.1 * (m + 1) + (m + 1) = (j.1 + 1) * (m + 1) := by ring
            omega
          refine ⟨⟨j.1 * (m + 1) + r.1, hlt⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hdiv : (j.1 * (m + 1) + r.1) / (m + 1) = j.1 := by
              rw [mul_comm j.1 (m + 1), Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.2, add_zero]
            convert hjf using 2; exact Fin.ext hdiv
          · apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [mul_comm j.1 (m + 1), Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.2, add_zero]
            · apply Fin.ext; dsimp only
              rw [mul_comm j.1 (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have htail_le : ∑ t ∈ tailSet, (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1) ≤ (countOnes f : ℝ) * 2 := by
    let onesF := Finset.univ.filter fun j : Fin J => f j = true
    have hones_card : onesF.card = countOnes f := by
      unfold countOnes; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by cases f j <;> rfl
    by_cases hJ : J = 0
    · subst hJ
      have h0 : tailSet = ∅ := Finset.eq_empty_of_forall_notMem fun t _ => by
        have := t.2; simp [n] at this
      rw [h0, Finset.sum_empty]; positivity
    have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
    let prevOf (t : Fin n) := Finset.univ.filter fun j' : Fin J => j'.1 < t.1 / (m + 1) ∧ f j' = true
    have hprev_ne : ∀ t ∈ tailSet, (prevOf t).Nonempty := by
      intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      by_contra hempty
      apply ht'.2
      unfold distAfterOverwrite
      rw [if_neg (by simp [ht'.1]), dif_neg hempty]
    let g : Fin n → Fin J × ℕ := fun t =>
      if h : (prevOf t).Nonempty then
        ((prevOf t).max' h, distAfterOverwrite J m f t - 1)
      else (⟨0, hJpos⟩, 0)
    have hdist_eq : ∀ t ∈ tailSet, ∀ h : (prevOf t).Nonempty,
        distAfterOverwrite J m f t = t.1 - ((prevOf t).max' h).1 * (m + 1) - m ∧
        ((prevOf t).max' h).1 * (m + 1) + m < t.1 := by
      intro t ht h
      have ht' := (Finset.mem_filter.mp ht).2
      have hmax := (Finset.mem_filter.mp (Finset.max'_mem (prevOf t) h)).2
      have h1 : (((prevOf t).max' h).1 + 1) * (m + 1) ≤ (t.1 / (m + 1)) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) hmax.1
      have h2 : (t.1 / (m + 1)) * (m + 1) ≤ t.1 := Nat.div_mul_le_self t.1 (m + 1)
      have h3 : (((prevOf t).max' h).1 + 1) * (m + 1) = ((prevOf t).max' h).1 * (m + 1) + m + 1 := by ring
      constructor
      · unfold distAfterOverwrite; rw [if_neg (by simp [ht'.1]), dif_pos h]
      · omega
    have hginj : ∀ t1 ∈ tailSet, ∀ t2 ∈ tailSet, g t1 = g t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 hEq
      have h1 := hprev_ne t1 ht1
      have h2 := hprev_ne t2 ht2
      simp only [g, dif_pos h1, dif_pos h2, Prod.mk.injEq] at hEq
      obtain ⟨hd1, hlt1⟩ := hdist_eq t1 ht1 h1
      obtain ⟨hd2, hlt2⟩ := hdist_eq t2 ht2 h2
      have hmax_eq : ((prevOf t1).max' h1).1 = ((prevOf t2).max' h2).1 := congrArg Fin.val hEq.1
      have hm_eq : ((prevOf t1).max' h1).1 * (m + 1) = ((prevOf t2).max' h2).1 * (m + 1) := by rw [hmax_eq]
      have hd_sub := hEq.2
      have hd1_pos : 1 ≤ distAfterOverwrite J m f t1 := by omega
      have hd2_pos : 1 ≤ distAfterOverwrite J m f t2 := by omega
      exact Fin.ext (by omega)
    have hmap : ∀ t ∈ tailSet, g t ∈ onesF ×ˢ Finset.range n := by
      intro t ht
      have h1 := hprev_ne t ht
      simp only [g, dif_pos h1]
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.max'_mem (prevOf t) h1)).2.2⟩
      · obtain ⟨hd1, _⟩ := hdist_eq t ht h1
        have ht_lt : t.1 < n := t.2
        exact Finset.mem_range.mpr (by omega)
    have hle_prod : ∑ t ∈ tailSet, (1 / 2 : ℝ) ^ (g t).2 ≤ ∑ p ∈ onesF ×ˢ Finset.range n, (1 / 2 : ℝ) ^ p.2 := by
      have heq := Finset.sum_fiberwise_of_maps_to hmap (fun t => (1 / 2 : ℝ) ^ (g t).2)
      rw [← heq]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hne : (tailSet.filter fun t => g t = p).Nonempty
      · obtain ⟨t0, ht0⟩ := hne
        have ht0' := Finset.mem_filter.mp ht0
        rw [Finset.sum_eq_single t0]
        · rw [ht0'.2]
        · intro t ht hneq
          have ht' := Finset.mem_filter.mp ht
          exact absurd (hginj t ht'.1 t0 ht0'.1 (ht'.2.trans ht0'.2.symm)) hneq
        · intro h; exact absurd ht0 h
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    calc ∑ t ∈ tailSet, (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1)
        = ∑ t ∈ tailSet, (1 / 2 : ℝ) ^ (g t).2 := by
          refine Finset.sum_congr rfl fun t ht => by simp only [g, dif_pos (hprev_ne t ht)]
      _ ≤ ∑ p ∈ onesF ×ˢ Finset.range n, (1 / 2 : ℝ) ^ p.2 := hle_prod
      _ = (onesF.card : ℝ) * ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d := by
          rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (countOnes f : ℝ) * 2 := by
          rw [hones_card]
          have hgeom : ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d ≤ 2 := by
            have hsum : ∀ k : ℕ, ∑ d ∈ Finset.range k, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ k := by
              intro k; induction k with
              | zero => simp
              | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
            rw [hsum n]
            have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)
  linarith

/-- Reusable sum bound over `tailSet` for any nonnegative `φ : ℕ → ℝ`. -/
lemma sum_tailSet_le (J m : ℕ) (f : Fin J → Bool) (φ : ℕ → ℝ) (hφ : ∀ d, 0 ≤ φ d) :
    ∑ t ∈ (Finset.univ.filter fun t : Fin (J * (m + 1)) =>
        f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = false ∧
          distAfterOverwrite J m f t ≠ 0),
      φ (distAfterOverwrite J m f t - 1) ≤
    (countOnes f : ℝ) * ∑ d ∈ Finset.range (J * (m + 1)), φ d := by
  let n := J * (m + 1)
  let tailSet := Finset.univ.filter fun t : Fin n =>
    f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = false ∧
      distAfterOverwrite J m f t ≠ 0
  let onesF := Finset.univ.filter fun j : Fin J => f j = true
  have hones_card : onesF.card = countOnes f := by
    unfold countOnes; rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by cases f j <;> rfl
  by_cases hJ : J = 0
  · subst hJ
    have h0 : tailSet = ∅ := Finset.eq_empty_of_forall_notMem fun t _ => by
      have := t.2; simp [n] at this
    change ∑ t ∈ tailSet, φ (distAfterOverwrite 0 m f t - 1) ≤ _
    rw [h0, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun d _ => hφ d)
  have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
  let prevOf (t : Fin n) := Finset.univ.filter fun j' : Fin J => j'.1 < t.1 / (m + 1) ∧ f j' = true
  have hprev_ne : ∀ t ∈ tailSet, (prevOf t).Nonempty := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    by_contra hempty
    apply ht'.2
    unfold distAfterOverwrite
    rw [if_neg (by simp [ht'.1]), dif_neg hempty]
  let g : Fin n → Fin J × ℕ := fun t =>
    if h : (prevOf t).Nonempty then
      ((prevOf t).max' h, distAfterOverwrite J m f t - 1)
    else (⟨0, hJpos⟩, 0)
  have hdist_eq : ∀ t ∈ tailSet, ∀ h : (prevOf t).Nonempty,
      distAfterOverwrite J m f t = t.1 - ((prevOf t).max' h).1 * (m + 1) - m ∧
      ((prevOf t).max' h).1 * (m + 1) + m < t.1 := by
    intro t ht h
    have ht' := (Finset.mem_filter.mp ht).2
    have hmax := (Finset.mem_filter.mp (Finset.max'_mem (prevOf t) h)).2
    have h1 : (((prevOf t).max' h).1 + 1) * (m + 1) ≤ (t.1 / (m + 1)) * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) hmax.1
    have h2 : (t.1 / (m + 1)) * (m + 1) ≤ t.1 := Nat.div_mul_le_self t.1 (m + 1)
    have h3 : (((prevOf t).max' h).1 + 1) * (m + 1) = ((prevOf t).max' h).1 * (m + 1) + m + 1 := by ring
    constructor
    · unfold distAfterOverwrite; rw [if_neg (by simp [ht'.1]), dif_pos h]
    · omega
  have hginj : ∀ t1 ∈ tailSet, ∀ t2 ∈ tailSet, g t1 = g t2 → t1 = t2 := by
    intro t1 ht1 t2 ht2 hEq
    have h1 := hprev_ne t1 ht1
    have h2 := hprev_ne t2 ht2
    simp only [g, dif_pos h1, dif_pos h2, Prod.mk.injEq] at hEq
    obtain ⟨hd1, hlt1⟩ := hdist_eq t1 ht1 h1
    obtain ⟨hd2, hlt2⟩ := hdist_eq t2 ht2 h2
    have hmax_eq : ((prevOf t1).max' h1).1 = ((prevOf t2).max' h2).1 := congrArg Fin.val hEq.1
    have hm_eq : ((prevOf t1).max' h1).1 * (m + 1) = ((prevOf t2).max' h2).1 * (m + 1) := by rw [hmax_eq]
    have hd_sub := hEq.2
    have hd1_pos : 1 ≤ distAfterOverwrite J m f t1 := by omega
    have hd2_pos : 1 ≤ distAfterOverwrite J m f t2 := by omega
    exact Fin.ext (by omega)
  have hmap : ∀ t ∈ tailSet, g t ∈ onesF ×ˢ Finset.range n := by
    intro t ht
    have h1 := hprev_ne t ht
    simp only [g, dif_pos h1]
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.max'_mem (prevOf t) h1)).2.2⟩
    · obtain ⟨hd1, _⟩ := hdist_eq t ht h1
      have ht_lt : t.1 < n := t.2
      exact Finset.mem_range.mpr (by omega)
  have hle_prod : ∑ t ∈ tailSet, φ (g t).2 ≤ ∑ p ∈ onesF ×ˢ Finset.range n, φ p.2 := by
    have heq := Finset.sum_fiberwise_of_maps_to hmap (fun t => φ (g t).2)
    rw [← heq]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hne : (tailSet.filter fun t => g t = p).Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have ht0' := Finset.mem_filter.mp ht0
      rw [Finset.sum_eq_single t0]
      · rw [ht0'.2]
      · intro t ht hneq
        have ht' := Finset.mem_filter.mp ht
        exact absurd (hginj t ht'.1 t0 ht0'.1 (ht'.2.trans ht0'.2.symm)) hneq
      · intro h; exact absurd ht0 h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact hφ p.2
  calc ∑ t ∈ tailSet, φ (distAfterOverwrite J m f t - 1)
      = ∑ t ∈ tailSet, φ (g t).2 := Finset.sum_congr rfl fun t ht => by simp only [g, dif_pos (hprev_ne t ht)]
    _ ≤ ∑ p ∈ onesF ×ˢ Finset.range n, φ p.2 := hle_prod
    _ = (onesF.card : ℝ) * ∑ d ∈ Finset.range n, φ d := by
        rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
    _ = (countOnes f : ℝ) * ∑ d ∈ Finset.range n, φ d := by rw [hones_card]

/-- Cardinality of overwritten coordinates in `Fin (J * (m + 1))` equals `countOnes f * (m + 1)`. -/
lemma overSet_card_eq (J m : ℕ) (f : Fin J → Bool) :
    ((Finset.univ.filter fun t : Fin (J * (m + 1)) =>
      f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = true).card : ℝ) =
    (countOnes f : ℝ) * ((m : ℝ) + 1) := by
  let n := J * (m + 1)
  set overSet := Finset.univ.filter fun t : Fin n =>
    f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = true
  have hnat : overSet.card = countOnes f * (m + 1) := by
    have h1 : countOnes f = (Finset.univ.filter fun j : Fin J => f j = true).card := by
      unfold countOnes; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by cases f j <;> rfl
    rw [h1]
    have hbij : overSet.card = ((Finset.univ.filter fun j : Fin J => f j = true) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).card := by
      refine Finset.card_bij (fun t _ => (⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩,
          ⟨t.1 % (m + 1), Nat.mod_lt t.1 (Nat.succ_pos m)⟩)) ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _⟩
      · intro t1 _ t2 _ h
        have h1 := congrArg (fun p : Fin J × Fin (m + 1) => p.1.1) h
        have h2 := congrArg (fun p : Fin J × Fin (m + 1) => p.2.1) h
        dsimp only at h1 h2
        exact Fin.ext (by
          have hd1 := Nat.div_add_mod t1.1 (m + 1)
          have hd2 := Nat.div_add_mod t2.1 (m + 1)
          rw [h1, h2] at hd1; linarith)
      · intro ⟨j, r⟩ hjr
        have hjf := (Finset.mem_filter.mp (Finset.mem_product.mp hjr).1).2
        have hlt : j.1 * (m + 1) + r.1 < n := by
          have : (j.1 + 1) * (m + 1) ≤ J * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
          have : j.1 * (m + 1) + (m + 1) = (j.1 + 1) * (m + 1) := by ring
          omega
        refine ⟨⟨j.1 * (m + 1) + r.1, hlt⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hdiv : (j.1 * (m + 1) + r.1) / (m + 1) = j.1 := by
            rw [mul_comm j.1 (m + 1), Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.2, add_zero]
          convert hjf using 2; exact Fin.ext hdiv
        · apply Prod.ext
          · apply Fin.ext; dsimp only
            rw [mul_comm j.1 (m + 1), Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.2, add_zero]
          · apply Fin.ext; dsimp only
            rw [mul_comm j.1 (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hnat

/-- For any fixed overwrite pattern `f : Fin J → Bool` and input law `ν` on `Bool × (Fin (J*(m+1)) → Bool)`,
`H(Y | Ỹ) ≤ (countOnes f) * (m + 5)` under the shared-coin coupling `(Y, Ỹ)`. -/
lemma condEntropy_overwrite_le (J m : ℕ) (f : Fin J → Bool)
    (ν : ProbDist (Bool × (Fin (J * (m + 1)) → Bool))) :
    let n := J * (m + 1)
    let coupled : ProbDist ((Fin n → Bool) × (Fin n → Bool)) :=
      (ν.prod (coinDist n)).map fun bxc =>
        (trapdoorOut bxc.1.1 bxc.1.2 bxc.2, trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2)
    condEntropy coupled ≤ (countOnes f : ℝ) * ((m : ℝ) + 5) := by
  intro n coupled
  refine le_trans (condEntropy_vec_le_sum_binaryEntropy_neq coupled) ?_
  -- Bound each coordinate `t : Fin n`!
  have hcoord : ∀ t : Fin n,
      binaryEntropy (∑ yy : (Fin n → Bool) × (Fin n → Bool), if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0) ≤
      if f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ then 1
      else if distAfterOverwrite J m f t = 0 then 0
      else (((distAfterOverwrite J m f t - 1 + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1 + 1) := by
    intro t
    have hj : t.1 / (m + 1) < J := div_lt_of_lt_mul_right t.2
    -- Rewrite `Pr(Y_t ≠ Ỹ_t)` as `∑ bx, ν(bx) * ∑ c, if Y_t ≠ Ỹ_t then (coinDist n)(c) else 0`
    have hprob_eq : (∑ yy : (Fin n → Bool) × (Fin n → Bool), if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0) =
        ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
          ∑ c : Fin n → Bool,
            if trapdoorOut bx.1 bx.2 c t ≠ trapdoorOut bx.1 (overwriteInput J m f bx.2) c t then
              (coinDist n).pmf c
            else 0 := by
      unfold coupled ProbDist.map ProbDist.prod; dsimp only
      trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool), ∑ yy : (Fin n → Bool) × (Fin n → Bool),
          if yy.1 t ≠ yy.2 t then
            if (trapdoorOut bxc.1.1 bxc.1.2 bxc.2, trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2) = yy then
              ν.pmf bxc.1 * (coinDist n).pmf bxc.2
            else 0
          else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yy _ => by
          by_cases h : yy.1 t ≠ yy.2 t
          · rw [if_pos h]
            refine Finset.sum_congr rfl fun bxc _ => by
              rw [if_pos h]
              by_cases h2 : (trapdoorOut bxc.1.1 bxc.1.2 bxc.2, trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2) = yy <;>
                simp [h2]
          · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun bxc _ => by rw [if_neg h]
      · trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 t ≠ trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2 t then
              ν.pmf bxc.1 * (coinDist n).pmf bxc.2
            else 0)
        · refine Finset.sum_congr rfl fun bxc _ => ?_
          rw [Finset.sum_eq_single (trapdoorOut bxc.1.1 bxc.1.2 bxc.2, trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2)]
          · simp
          · intro yy _ hne; split_ifs with h1 h2
            · exact absurd h2.symm hne
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    have hp0 : 0 ≤ ∑ yy, if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0 :=
      Finset.sum_nonneg fun yy _ => by split_ifs; exact coupled.nonneg yy; exact le_rfl
    have hp1 : (∑ yy, if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0) ≤ 1 := by
      calc (∑ yy, if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0)
          ≤ ∑ yy, coupled.pmf yy := Finset.sum_le_sum fun yy _ => by split_ifs; exact le_rfl; exact coupled.nonneg yy
        _ = 1 := coupled.sum_one
    by_cases hft : f ⟨t.1 / (m + 1), hj⟩ = true
    · rw [if_pos hft]; exact binaryEntropy_le_one hp0 hp1
    · have hff : f ⟨t.1 / (m + 1), hj⟩ = false := by cases h : f ⟨t.1 / (m + 1), hj⟩ <;> simp_all
      rw [if_neg hft]
      have hle : (∑ yy, if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0) ≤
          if distAfterOverwrite J m f t = 0 then 0 else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t) := by
        rw [hprob_eq]
        calc (∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
              ∑ c : Fin n → Bool,
                if trapdoorOut bx.1 bx.2 c t ≠ trapdoorOut bx.1 (overwriteInput J m f bx.2) c t then
                  (coinDist n).pmf c else 0)
            ≤ ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
                (if distAfterOverwrite J m f t = 0 then 0 else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t)) :=
              Finset.sum_le_sum fun bx _ => mul_le_mul_of_nonneg_left
                (overwrite_neq_coin_prob_le J m f bx.1 bx.2 t hff) (ν.nonneg bx)
          _ = if distAfterOverwrite J m f t = 0 then 0 else (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t) := by
              rw [← Finset.sum_mul, ν.sum_one, one_mul]
      by_cases hd0 : distAfterOverwrite J m f t = 0
      · rw [if_pos hd0] at hle ⊢
        have hpeq0 : (∑ yy, if yy.1 t ≠ yy.2 t then coupled.pmf yy else 0) = 0 := le_antisymm hle hp0
        rw [hpeq0]; unfold binaryEntropy negPLogP; simp [log2]
      · rw [if_neg hd0] at hle ⊢
        have hd1 : 1 ≤ distAfterOverwrite J m f t := Nat.one_le_iff_ne_zero.mpr hd0
        have hpow_le : (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t) ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t) ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
            _ = 1 / 2 := pow_one _
        refine le_trans (binaryEntropy_mono_Icc hp0 hle hpow_le) ?_
        have hsub : distAfterOverwrite J m f t - 1 + 1 = distAfterOverwrite J m f t := Nat.sub_add_cancel hd1
        rw [hsub]
        exact binaryEntropy_pow_two_neg_le _ hd1
  refine le_trans (Finset.sum_le_sum fun t _ => hcoord t) ?_
  -- Split into `overSet` and `tailSet` and apply `overSet_card_eq` + `sum_tailSet_le` + `sum_linear_pow_half_le_four`!
  let overSet := Finset.univ.filter fun t : Fin n =>
    f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = true
  let tailSet := Finset.univ.filter fun t : Fin n =>
    f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ = false ∧
      distAfterOverwrite J m f t ≠ 0
  have hsplit : (∑ t : Fin n,
      if f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ then (1 : ℝ)
      else if distAfterOverwrite J m f t = 0 then 0
      else (((distAfterOverwrite J m f t - 1 + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1 + 1)) =
      (overSet.card : ℝ) +
      ∑ t ∈ tailSet, (((distAfterOverwrite J m f t - 1 + 1 : ℕ) : ℝ) + 2) *
        (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1 + 1) := by
    rw [← Finset.sum_add_sum_compl overSet]
    congr 1
    · rw [Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_filter.mp ht).2),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · trans (∑ t ∈ overSetᶜ, if distAfterOverwrite J m f t = 0 then (0 : ℝ) else
          (((distAfterOverwrite J m f t - 1 + 1 : ℕ) : ℝ) + 2) *
            (1 / 2 : ℝ) ^ (distAfterOverwrite J m f t - 1 + 1))
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hnf : f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩ ≠ true := by
          simpa [overSet] using ht
        rw [if_neg hnf]
      · rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_congr ?_ (fun t ht => by
          have hne0 : distAfterOverwrite J m f t ≠ 0 := (Finset.mem_filter.mp ht).2.2
          rw [if_neg hne0])
        ext t; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, overSet, tailSet]
        cases h : f ⟨t.1 / (m + 1), div_lt_of_lt_mul_right t.2⟩
        · simp only [Bool.false_eq_true, not_false_eq_true, true_and, ne_eq]
          by_cases hd : distAfterOverwrite J m f t = 0
          · simp [hd]
          · simp only [hd, ↓reduceIte, not_false_eq_true, iff_true]
            positivity
        · simp
  rw [hsplit, overSet_card_eq]
  have htail := sum_tailSet_le J m f (fun d => (((d + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (d + 1)) (fun d => by positivity)
  have hfour := sum_linear_pow_half_le_four n
  have hmul : (countOnes f : ℝ) * ∑ d ∈ Finset.range n, (((d + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (d + 1) ≤
      (countOnes f : ℝ) * 4 := mul_le_mul_of_nonneg_left hfour (Nat.cast_nonneg _)
  linarith

/-- Binary mutual information `I(E; A)` when `Pr(E = true) = ε`, `Pr(A = true | E = false) = 0`,
and `Pr(A = true | E = true) = q ∈ [1/2, 1]`, satisfies `I(E; A) ≥ h_2(ε / 2) - ε`. -/
lemma binary_flag_MI_lb (P : ProbDist (Bool × Bool)) {ε q : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hft : P.pmf (false, true) = 0)
    (hff : P.pmf (false, false) = 1 - ε)
    (htt : P.pmf (true, true) = ε * q)
    (htf : P.pmf (true, false) = ε * (1 - q)) :
    binaryEntropy (ε / 2) - ε ≤ mutualInfo P := by
  -- `I(E; A) = H(A) - H(A | E) = H(A) - (H(E, A) - H(E))`!
  -- Actually `H(A) = h_2(ε q)` and `H(A | E) = (1 - ε) * 0 + ε * h_2(q) = ε * h_2(q)`!
  have hAsnd : shannonEntropy P.snd = binaryEntropy (ε * q) := by
    have ht : P.snd.pmf true = ε * q := by
      unfold ProbDist.snd; dsimp only; rw [Fintype.sum_bool, hft, htt, add_zero]
    have hf : P.snd.pmf false = 1 - ε * q := by
      have := P.snd.sum_one; rw [Fintype.sum_bool, ht] at this; linarith
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool, hf, ht, add_comm]
  have hEfst : shannonEntropy P.fst = binaryEntropy ε := by
    have ht : P.fst.pmf true = ε := by
      unfold ProbDist.fst; dsimp only; rw [Fintype.sum_bool, htf, htt]; ring
    have hf : P.fst.pmf false = 1 - ε := by
      unfold ProbDist.fst; dsimp only; rw [Fintype.sum_bool, hff, hft, zero_add]
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool, hf, ht, add_comm]
  have hJoint : shannonEntropy P = binaryEntropy ε + ε * binaryEntropy q := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      hff, hft, htf, htt]
    have h0 : negPLogP 0 = 0 := by unfold negPLogP; simp
    rw [h0, zero_add]
    -- Show `negPLogP (ε * (1 - q)) + negPLogP (ε * q) = negPLogP ε + ε * (negPLogP (1 - q) + negPLogP q)`!
    have hmul_neg : ∀ x : ℝ, 0 ≤ x → negPLogP (ε * x) = x * negPLogP ε + ε * negPLogP x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [negPLogP]
      have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      unfold negPLogP log2
      rw [if_neg (not_le.mpr (mul_pos hε0 hxp)), if_neg (not_le.mpr hε0), if_neg (not_le.mpr hxp),
        Real.log_mul (ne_of_gt hε0) (ne_of_gt hxp)]
      ring
    rw [hmul_neg (1 - q) (by linarith), hmul_neg q (by linarith)]
    ring
  have hMI : mutualInfo P = binaryEntropy (ε * q) - ε * binaryEntropy q := by
    unfold mutualInfo; rw [hEfst, hAsnd, hJoint]; ring
  rw [hMI]
  exact binaryEntropy_perturbation_lb hε0 hε1 hq0 hq1

/-- **Lemma 5 (`lem:zerorun`, Arbitrarily long zero runs):**
In any irreducible stationary order-`r` Markov component `(κ, π)` attaining `C_TD`,
the all-zero context `0^r` has positive stationary probability and self-loop transition
probability `p_0 = κ.stepProb 0^r false ∈ (0, 1)`. -/
theorem lemma_zerorun {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (hirr : IsIrreducibleContext κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD) :
    0 < (ctxMarginal π).pmf (zeroCtx r) ∧
      0 < κ.stepProb (zeroCtx r) false ∧
      0 < κ.probOne (zeroCtx r) := by
  -- First prove `0 < (ctxMarginal π).pmf (zeroCtx r) ∧ 0 < κ.stepProb (zeroCtx r) false`
  have hzero_run : 0 < (ctxMarginal π).pmf (zeroCtx r) ∧ 0 < κ.stepProb (zeroCtx r) false := by
    by_contra hno
    set m := 2 * (r + 1)
    have hm_pos : 1 ≤ m := by omega
    -- Choose `ε ∈ (0, 1/2]` such that `binaryEntropy (ε / 2) > (2 * m + 10) * ε`!
    obtain ⟨ε, hε0, hε1, hε_gain⟩ := exists_eps_binaryEntropy_gt ((2 * (m : ℝ) + 10))
    have hε_le1 : ε ≤ 1 := by linarith
    set δ := (binaryEntropy (ε / 2) - (2 * (m : ℝ) + 9) * ε) / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := by
      have hnum : 0 < binaryEntropy (ε / 2) - (2 * (m : ℝ) + 9) * ε := by linarith
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact div_pos hnum hden
    -- Pick `J` large enough that `5 / (J * (m + 1)) < δ`!
    obtain ⟨J0, hJ0⟩ := exists_nat_gt (5 / (δ * ((m : ℝ) + 1)))
    set J := J0 + 1
    have hJ1 : 1 ≤ J := Nat.succ_pos J0
    let n := J * (m + 1)
    have hn1 : 1 ≤ n := Nat.mul_pos hJ1 (Nat.succ_pos m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    -- Define the original block law `ν := markovNu κ π n` and flag law `P_E := bernVecDist J ε`.
    set ν := markovNu κ π n
    set PE := bernVecDist J ε (le_of_lt hε0) hε_le1
    -- Modified input block law `ν_tilde` (marginal of `(S_0, X̃^n)` after averaging over `E`):
    let ν_f (f : Fin J → Bool) : ProbDist (Bool × (Fin n → Bool)) :=
      ν.map (fun bx => (bx.1, overwriteInput J m f bx.2))
    let ν_tilde : ProbDist (Bool × (Fin n → Bool)) :=
      (PE.prod ν).map (fun fbx => (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2))
    -- Joint law of `(E, Ỹ^n)` under `PE`, `ν`, and fresh coins `coinDist n`:
    let P_EY : ProbDist ((Fin J → Bool) × (Fin n → Bool)) :=
      ((PE.prod ν).prod (coinDist n)).map fun fbxc =>
        (fbxc.1.1, trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2)
    -- Step 1: `P_EY.fst = PE` and `P_EY.snd = Q_nu ν_tilde`!
    have hPEY_fst : P_EY.fst = PE := by
      apply probDist_ext; intro f
      unfold P_EY ProbDist.fst ProbDist.map ProbDist.prod; dsimp only
      rw [Finset.sum_comm]
      trans (∑ fbxc : ((Fin J → Bool) × (Bool × (Fin n → Bool))) × (Fin n → Bool),
          if fbxc.1.1 = f then PE.pmf fbxc.1.1 * ν.pmf fbxc.1.2 * (coinDist n).pmf fbxc.2 else 0)
      · refine Finset.sum_congr rfl fun fbxc _ => ?_
        rw [Finset.sum_eq_single (trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2)]
        · by_cases hf : fbxc.1.1 = f <;> simp [hf]
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single f]
        · simp only [↓reduceIte]
          simp_rw [← Finset.mul_sum, (coinDist n).sum_one, mul_one, ← Finset.mul_sum, ν.sum_one, mul_one]
        · intro f' _ hne; apply Finset.sum_eq_zero; intro bx _; apply Finset.sum_eq_zero; intro c _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hPEY_snd : P_EY.snd = Q_nu ν_tilde := by
      apply probDist_ext; intro y
      unfold P_EY Q_nu channelJointDistB ν_tilde ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
      -- Both sides equal `∑ f, ∑ bx, ∑ c, if trapdoorOut bx.1 (overwriteInput J m f bx.2) c = y then PE(f) * ν(bx) * coin(c) else 0`
      have hL : (∑ f : Fin J → Bool,
          ∑ fbxc : ((Fin J → Bool) × (Bool × (Fin n → Bool))) × (Fin n → Bool),
            if (fbxc.1.1, trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2) = (f, y) then
              PE.pmf fbxc.1.1 * ν.pmf fbxc.1.2 * (coinDist n).pmf fbxc.2
            else 0) =
          ∑ f : Fin J → Bool, ∑ bx : Bool × (Fin n → Bool), ∑ c : Fin n → Bool,
            if trapdoorOut bx.1 (overwriteInput J m f bx.2) c = y then
              PE.pmf f * ν.pmf bx * (coinDist n).pmf c
            else 0 := by
        rw [Finset.sum_comm]
        trans (∑ fbxc : ((Fin J → Bool) × (Bool × (Fin n → Bool))) × (Fin n → Bool),
            if trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2 = y then
              PE.pmf fbxc.1.1 * ν.pmf fbxc.1.2 * (coinDist n).pmf fbxc.2
            else 0)
        · refine Finset.sum_congr rfl fun fbxc _ => ?_
          rw [Finset.sum_eq_single fbxc.1.1]
          · by_cases hy : trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2 = y <;> simp [hy]
          · intro f _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hR : (∑ bx : Bool × (Fin n → Bool),
          ∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
              (∑ fbx : (Fin J → Bool) × (Bool × (Fin n → Bool)),
                if (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2) = bxc.1 then PE.pmf fbx.1 * ν.pmf fbx.2 else 0) *
                (coinDist n).pmf bxc.2
            else 0) =
          ∑ f : Fin J → Bool, ∑ bx : Bool × (Fin n → Bool), ∑ c : Fin n → Bool,
            if trapdoorOut bx.1 (overwriteInput J m f bx.2) c = y then
              PE.pmf f * ν.pmf bx * (coinDist n).pmf c
            else 0 := by
        rw [Finset.sum_comm]
        trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y then
              (∑ fbx : (Fin J → Bool) × (Bool × (Fin n → Bool)),
                if (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2) = bxc.1 then PE.pmf fbx.1 * ν.pmf fbx.2 else 0) *
                (coinDist n).pmf bxc.2
            else 0)
        · refine Finset.sum_congr rfl fun bxc _ => ?_
          rw [Finset.sum_eq_single bxc.1]
          · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y <;> simp [hy]
          · intro bx _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
          trans (∑ c : Fin n → Bool, ∑ fbx : (Fin J → Bool) × (Bool × (Fin n → Bool)),
              if trapdoorOut fbx.2.1 (overwriteInput J m fbx.1 fbx.2.2) c = y then
                PE.pmf fbx.1 * ν.pmf fbx.2 * (coinDist n).pmf c
              else 0)
          · refine Finset.sum_congr rfl fun c _ => ?_
            trans (∑ bx : Bool × (Fin n → Bool), ∑ fbx : (Fin J → Bool) × (Bool × (Fin n → Bool)),
                if trapdoorOut bx.1 bx.2 c = y then
                  if (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2) = bx then
                    PE.pmf fbx.1 * ν.pmf fbx.2 * (coinDist n).pmf c
                  else 0
                else 0)
            · refine Finset.sum_congr rfl fun bx _ => ?_
              by_cases hy : trapdoorOut bx.1 bx.2 c = y
              · simp only [hy, ↓reduceIte, Finset.sum_mul]
                exact Finset.sum_congr rfl fun fbx _ => by split_ifs <;> ring
              · simp [hy]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun fbx _ => ?_
              rw [Finset.sum_eq_single (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2)]
              · simp
              · intro bx _ hne; split_ifs with h1 h2
                · exact absurd h2.symm hne
                · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            simp_rw [Fintype.sum_prod_type]
      have hgoal := hL.trans hR.symm
      refine (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun fbxc _ => by
        by_cases h : (fbxc.1.1, trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2) = (f, y) <;>
          simp [h]).trans (hgoal.trans ?_)
      refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun bxc _ => by
        by_cases h : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y)
        · simp only [h, ↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun fbx _ => by
            by_cases h2 : (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2) = bxc.1 <;> simp [h2]
        · simp [h]
    -- Step 2: `H(Q_nu ν_tilde) = I(E; Ỹ) + ∑ f, PE(f) * H(Q_nu (ν_f f))`!
    -- Wait: `H(Ỹ) - H(Ỹ | E) = I(E; Ỹ)`, and `H(Ỹ | E) = ∑ f, PE(f) * H(Q_nu (ν_f f))`!
    have hH_decomp : shannonEntropy (Q_nu ν_tilde) =
        mutualInfo P_EY + ∑ f : Fin J → Bool, PE.pmf f * shannonEntropy (Q_nu (ν_f f)) := by
      have hmi : mutualInfo P_EY = shannonEntropy P_EY.snd -
          (shannonEntropy P_EY - shannonEntropy P_EY.fst) := by
        unfold mutualInfo; ring
      rw [hmi, hPEY_snd, hPEY_fst]
      -- Show `shannonEntropy P_EY - shannonEntropy PE = ∑ f, PE(f) * shannonEntropy (Q_nu (ν_f f))`!
      have hcond_f : ∀ f y, P_EY.pmf (f, y) = PE.pmf f * (Q_nu (ν_f f)).pmf y := by
        intro f y
        unfold P_EY Q_nu channelJointDistB ν_f ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single f]
        · rw [Finset.mul_sum]
          trans (∑ bx : Bool × (Fin n → Bool), ∑ c : Fin n → Bool,
              if trapdoorOut bx.1 (overwriteInput J m f bx.2) c = y then
                PE.pmf f * ν.pmf bx * (coinDist n).pmf c
              else 0)
          · refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => by simp
          · symm
            trans (∑ bx : Bool × (Fin n → Bool),
                ∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
                  if (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) = (bx, y) then
                    PE.pmf f * ((∑ bx0 : Bool × (Fin n → Bool),
                      if (bx0.1, overwriteInput J m f bx0.2) = bxc.1 then ν.pmf bx0 else 0) * (coinDist n).pmf bxc.2)
                  else 0)
            · refine Finset.sum_congr rfl fun bx _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun bxc _ => by split_ifs <;> ring
            rw [Finset.sum_comm]
            trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
                if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y then
                  PE.pmf f * (∑ bx0 : Bool × (Fin n → Bool),
                    if (bx0.1, overwriteInput J m f bx0.2) = bxc.1 then ν.pmf bx0 else 0) * (coinDist n).pmf bxc.2
                else 0)
            · refine Finset.sum_congr rfl fun bxc _ => ?_
              rw [Finset.sum_eq_single bxc.1]
              · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y
                · simp only [hy, ↓reduceIte]
                  have : PE.pmf f * ((∑ bx0 : Bool × (Fin n → Bool),
                        if (bx0.1, overwriteInput J m f bx0.2) = bxc.1 then ν.pmf bx0 else 0) * (coinDist n).pmf bxc.2) =
                      PE.pmf f * (∑ bx0 : Bool × (Fin n → Bool),
                        if (bx0.1, overwriteInput J m f bx0.2) = bxc.1 then ν.pmf bx0 else 0) * (coinDist n).pmf bxc.2 := by ring
                  exact this
                · simp [hy]
              · intro bx _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Fintype.sum_prod_type, Finset.sum_comm]
              trans (∑ c : Fin n → Bool, ∑ bx0 : Bool × (Fin n → Bool),
                  if trapdoorOut bx0.1 (overwriteInput J m f bx0.2) c = y then
                    PE.pmf f * ν.pmf bx0 * (coinDist n).pmf c
                  else 0)
              · refine Finset.sum_congr rfl fun c _ => ?_
                trans (∑ bx : Bool × (Fin n → Bool), ∑ bx0 : Bool × (Fin n → Bool),
                    if trapdoorOut bx.1 bx.2 c = y then
                      if (bx0.1, overwriteInput J m f bx0.2) = bx then
                        PE.pmf f * ν.pmf bx0 * (coinDist n).pmf c
                      else 0
                    else 0)
                · refine Finset.sum_congr rfl fun bx _ => ?_
                  by_cases hy : trapdoorOut bx.1 bx.2 c = y
                  · simp only [hy, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun bx0 _ => by split_ifs <;> ring
                  · simp [hy]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun bx0 _ => ?_
                  rw [Finset.sum_eq_single (bx0.1, overwriteInput J m f bx0.2)]
                  · simp
                  · intro bx _ hne; split_ifs with h1 h2
                    · exact absurd h2.symm hne
                    · rfl
                    · rfl
                  · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_comm]
        · intro f' _ hne
          apply Finset.sum_eq_zero; intro bx _; apply Finset.sum_eq_zero; intro c _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hjoint : shannonEntropy P_EY =
          shannonEntropy PE + ∑ f : Fin J → Bool, PE.pmf f * shannonEntropy (Q_nu (ν_f f)) := by
        unfold shannonEntropy
        rw [Fintype.sum_prod_type]
        simp_rw [hcond_f]
        have hmul_neg : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → negPLogP (p * q) = q * negPLogP p + p * negPLogP q := by
          intro p q hp hq
          by_cases hp0 : p = 0
          · subst hp0; simp [negPLogP]
          by_cases hq0 : q = 0
          · subst hq0; simp [negPLogP]
          have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
          have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
          unfold negPLogP log2
          rw [if_neg (not_le.mpr (mul_pos hpp hqp)), if_neg (not_le.mpr hpp), if_neg (not_le.mpr hqp),
            Real.log_mul (ne_of_gt hpp) (ne_of_gt hqp)]
          ring
        trans (∑ f : Fin J → Bool, (negPLogP (PE.pmf f) + PE.pmf f * ∑ y : Fin n → Bool, negPLogP ((Q_nu (ν_f f)).pmf y)))
        · refine Finset.sum_congr rfl fun f _ => ?_
          trans (∑ y : Fin n → Bool, ((Q_nu (ν_f f)).pmf y * negPLogP (PE.pmf f) + PE.pmf f * negPLogP ((Q_nu (ν_f f)).pmf y)))
          · exact Finset.sum_congr rfl fun y _ => hmul_neg _ _ (PE.nonneg f) ((Q_nu (ν_f f)).nonneg y)
          · rw [Finset.sum_add_distrib, ← Finset.sum_mul, (Q_nu (ν_f f)).sum_one, one_mul, ← Finset.mul_sum]
        · rw [Finset.sum_add_distrib]
      linarith
    -- Step 3: Lower bound `I(E; Ỹ) ≥ J * (binaryEntropy (ε / 2) - ε)` via `mutualInfo_bernVec_superadd`!
    let A_cell (j : Fin J) (y : Fin n → Bool) : Bool :=
      decide (∀ t : Fin m, y ⟨j.1 * (m + 1) + 1 + t.1, by
        have h1 : (j.1 + 1) * (m + 1) ≤ J * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
        have h2 : (j.1 + 1) * (m + 1) = j.1 * (m + 1) + m + 1 := by ring
        omega⟩ = false)
    have hMI_lb : (J : ℝ) * (binaryEntropy (ε / 2) - ε) ≤ mutualInfo P_EY := by
      refine le_trans ?_ (mutualInfo_bernVec_superadd (le_of_lt hε0) hε_le1 P_EY hPEY_fst A_cell)
      have hcard : (J : ℝ) * (binaryEntropy (ε / 2) - ε) =
          ∑ _j : Fin J, (binaryEntropy (ε / 2) - ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hcard]
      refine Finset.sum_le_sum fun j _ => ?_
      -- Analyze `P_j := P_EY.map (fun ey => (ey.1 j, A_cell j ey.2))`!
      set Pj := P_EY.map (fun ey => (ey.1 j, A_cell j ey.2))
      -- Helper: `Pj.pmf (b, a) = ∑ f with f j = b, PE(f) * Pr(A_cell j (Ỹ(f)) = a)`
      have hPj_pmf : ∀ b a : Bool, Pj.pmf (b, a) =
          ∑ f : Fin J → Bool, if f j = b then
            PE.pmf f * ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
              ∑ c : Fin n → Bool,
                if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = a then (coinDist n).pmf c else 0
          else 0 := by
        intro b a
        unfold Pj P_EY ProbDist.map ProbDist.prod; dsimp only
        trans (∑ fbxc : ((Fin J → Bool) × (Bool × (Fin n → Bool))) × (Fin n → Bool),
            if fbxc.1.1 j = b ∧ A_cell j (trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2) = a then
              PE.pmf fbxc.1.1 * ν.pmf fbxc.1.2 * (coinDist n).pmf fbxc.2
            else 0)
        · trans (∑ ey : (Fin J → Bool) × (Fin n → Bool),
              ∑ fbxc : ((Fin J → Bool) × (Bool × (Fin n → Bool))) × (Fin n → Bool),
                if (ey.1 j, A_cell j ey.2) = (b, a) then
                  if (fbxc.1.1, trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2) = ey then
                    PE.pmf fbxc.1.1 * ν.pmf fbxc.1.2 * (coinDist n).pmf fbxc.2
                  else 0
                else 0)
          · refine Finset.sum_congr rfl fun ey _ => by
              by_cases h : (ey.1 j, A_cell j ey.2) = (b, a)
              · rw [if_pos h]
                refine Finset.sum_congr rfl fun fbxc _ => by
                  rw [if_pos h]
                  by_cases h2 : (fbxc.1.1, trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2) = ey <;> simp [h2]
              · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun fbxc _ => by rw [if_neg h]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun fbxc _ => ?_
          rw [Finset.sum_eq_single (fbxc.1.1, trapdoorOut fbxc.1.2.1 (overwriteInput J m fbxc.1.1 fbxc.1.2.2) fbxc.2)]
          · simp [Prod.mk.injEq]
          · intro ey _ hne; split_ifs with h1 h2
            · exact absurd h2.symm hne
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hfj : f j = b
          · simp only [hfj, true_and, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun bx _ => ?_
            trans (∑ c : Fin n → Bool,
                PE.pmf f * (ν.pmf bx * (if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = a then (coinDist n).pmf c else 0)))
            · exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
            · rw [← Finset.mul_sum, ← Finset.mul_sum]
          · simp [hfj]
      -- When `f j = false` and `ν.pmf bx > 0`, the last `m` inputs of cell `j` have `≥ 2` ones,
      -- so `A_cell j = false` for EVERY coin `c`!
      have hft : Pj.pmf (false, true) = 0 := by
        rw [hPj_pmf]
        refine Finset.sum_eq_zero fun f _ => ?_
        by_cases hfj : f j = false
        · rw [if_pos hfj]
          have hzero : (∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
              ∑ c : Fin n → Bool,
                if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = true then (coinDist n).pmf c else 0) = 0 := by
            refine Finset.sum_eq_zero fun bx _ => ?_
            by_cases hν0 : ν.pmf bx = 0
            · rw [hν0, zero_mul]
            have hν_pos : 0 < ν.pmf bx := lt_of_le_of_ne (ν.nonneg bx) (Ne.symm hν0)
            -- Extract `c0` with `π (c0, bx.1) > 0` and `markovInputProb κ c0 bx.2 > 0`!
            have hex : ∃ c0 : Fin r → Bool, 0 < π.pmf (c0, bx.1) * markovInputProb κ c0 bx.2 := by
              by_contra hall; push_neg at hall
              have hle0 : ν.pmf bx ≤ 0 := Finset.sum_nonpos fun c0 _ => hall c0
              linarith
            obtain ⟨c0, hc0_pos⟩ := hex
            have hpi_pos : 0 < π.pmf (c0, bx.1) := by
              by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (π.nonneg _); rw [h0, zero_mul] at hc0_pos; linarith
            have hm_pos' : 0 < markovInputProb κ c0 bx.2 := by
              by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (markovInputProb_nonneg _ _ _); rw [h0, mul_zero] at hc0_pos; linarith
            have hctx0_pos : 0 < (ctxMarginal π).pmf c0 := by
              unfold ctxMarginal ProbDist.fst; dsimp only
              exact lt_of_lt_of_le hpi_pos (Finset.single_le_sum (fun s _ => π.nonneg (c0, s)) (Finset.mem_univ bx.1))
            -- Start of last `m` bits of cell `j`: `off = j.1 * (m + 1) + 1`!
            set off := j.1 * (m + 1) + 1
            have hoff_le : off + m ≤ n := by
              have h1 : (j.1 + 1) * (m + 1) ≤ J * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
              have h2 : (j.1 + 1) * (m + 1) = j.1 * (m + 1) + m + 1 := by ring
              omega
            let x_seg : Fin m → Bool := vecSlice bx.2 off hoff_le
            have hc_off_pos : 0 < (ctxMarginal π).pmf (contextNat c0 bx.2 off) :=
              ctxMarginal_pos_along_path κ π hπ c0 bx.2 hctx0_pos hm_pos' off (by omega)
            have hx_seg_pos : 0 < markovInputProb κ (contextNat c0 bx.2 off) x_seg := by
              by_contra hle
              have h0 : markovInputProb κ (contextNat c0 bx.2 off) x_seg = 0 :=
                le_antisymm (not_lt.mp hle) (markovInputProb_nonneg _ _ _)
              -- Since `markovInputProb κ (contextNat c0 bx.2 off) x_seg` is a subproduct of `markovInputProb κ c0 bx.2`,
              -- one of its factors is 0, making `markovInputProb κ c0 bx.2 = 0`!
              unfold markovInputProb at h0
              obtain ⟨t0, _, ht0⟩ := Finset.prod_eq_zero_iff.mp h0
              have hctx_shift : ∀ k : ℕ, k ≤ m →
                  contextNat (contextNat c0 bx.2 off) x_seg k = contextNat c0 bx.2 (off + k) := by
                intro k; induction k with
                | zero => intro _; simp [contextNat]
                | succ k ihk =>
                  intro hk
                  have hk1 : k < m := Nat.lt_of_succ_le hk
                  have hk2 : off + k < n := by omega
                  have hadd : off + (k + 1) = (off + k) + 1 := by omega
                  rw [hadd]; simp only [contextNat, hk1, hk2, ↓reduceDIte]
                  rw [ihk (Nat.le_of_lt hk1)]; rfl
              rw [hctx_shift t0.1 (Nat.le_of_lt t0.2)] at ht0
              have hfac0 : κ.stepProb (contextNat c0 bx.2 (off + t0.1)) (bx.2 ⟨off + t0.1, by omega⟩) = 0 := ht0
              have hprod0 : markovInputProb κ c0 bx.2 = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ (⟨off + t0.1, by omega⟩ : Fin n)) hfac0
              linarith
            have h2ones : 2 ≤ countOnes x_seg :=
              two_ones_in_block_of_no_zero_loop κ π hπ hno (contextNat c0 bx.2 off) x_seg hc_off_pos hx_seg_pos
            -- On cell `j` (where `f j = false`), `overwriteInput J m f bx.2` agrees with `bx.2` on `[off, off + m)`!
            have hseg_eq : vecSlice (overwriteInput J m f bx.2) off hoff_le = x_seg := by
              funext t; unfold vecSlice overwriteInput x_seg
              have hdiv : (off + t.1) / (m + 1) = j.1 := by
                have h1 : off + t.1 = (m + 1) * j.1 + (t.1 + 1) := by dsimp only [off]; ring
                rw [h1, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
              have hfj' : f ⟨(off + t.1) / (m + 1), div_lt_of_lt_mul_right (by omega)⟩ = false := by
                convert hfj using 2; exact Fin.ext hdiv
              dsimp only
              have hfj'' : f ⟨(off + t.1) / (m + 1), div_lt_of_lt_mul_right (show off + t.1 < J * (m + 1) by omega)⟩ = false := hfj'
              rw [hfj'']; rfl
            -- Therefore for every coin `c`, `trapdoorOut` on `[off, off + m)` is NOT all-zero, so `A_cell j = false`!
            have hA_false : ∀ c : Fin n → Bool,
                A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = false := by
              intro c
              have hne_zero := trapdoor_out_ne_allZero_of_two_ones
                (stateAt bx.1 (overwriteInput J m f bx.2) c ⟨off, by omega⟩)
                x_seg (vecSlice c off hoff_le) h2ones
              rw [← hseg_eq, ← trapdoorOut_vecSlice hoff_le bx.1 (overwriteInput J m f bx.2) c] at hne_zero
              unfold A_cell
              simp only [decide_eq_false_iff_not, not_forall]
              by_contra hall; push_neg at hall
              apply hne_zero; funext t; exact hall t
            simp [hA_false]
          rw [hzero, mul_zero]
        · rw [if_neg hfj]
      -- Compute `Pj.pmf (false, false) = 1 - ε` and `Pj.pmf (true, true) + Pj.pmf (true, false) = ε`!
      have hPE_false : (∑ f : Fin J → Bool, if f j = false then PE.pmf f else 0) = 1 - ε := by
        have hmarg := congrArg (fun Q => Q.pmf false) (bernVecDist_marginal (N := J) (le_of_lt hε0) hε_le1 j)
        simp only [ProbDist.map, ProbDist.bernoulli, Bool.false_eq_true, ↓reduceIte] at hmarg
        rw [← hmarg]; refine Finset.sum_congr rfl fun f _ => by by_cases h : f j = false <;> simp [h, PE]
      have hPE_true : (∑ f : Fin J → Bool, if f j = true then PE.pmf f else 0) = ε := by
        have hmarg := congrArg (fun Q => Q.pmf true) (bernVecDist_marginal (N := J) (le_of_lt hε0) hε_le1 j)
        simp only [ProbDist.map, ProbDist.bernoulli, ↓reduceIte] at hmarg
        rw [← hmarg]; refine Finset.sum_congr rfl fun f _ => by by_cases h : f j = true <;> simp [h, PE]
      have hff : Pj.pmf (false, false) = 1 - ε := by
        have hsum : Pj.pmf (false, false) + Pj.pmf (false, true) = 1 - ε := by
          rw [hPj_pmf, hPj_pmf, ← Finset.sum_add_distrib]
          trans (∑ f : Fin J → Bool, if f j = false then PE.pmf f else 0)
          · refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hfj : f j = false
            · rw [if_pos hfj, if_pos hfj, if_pos hfj, ← mul_add, ← Finset.sum_add_distrib]
              trans (PE.pmf f * ∑ bx : Bool × (Fin n → Bool), ν.pmf bx * 1)
              · congr 1; refine Finset.sum_congr rfl fun bx _ => ?_
                rw [← mul_add, ← Finset.sum_add_distrib]
                congr 1
                trans (∑ c : Fin n → Bool, (coinDist n).pmf c)
                · refine Finset.sum_congr rfl fun c _ => by cases A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) <;> simp
                · exact (coinDist n).sum_one
              · simp [ν.sum_one]
            · simp [hfj]
          · exact hPE_false
        linarith
      -- Lower bound `Pj.pmf (true, true) ≥ ε / 2`: when `f j = true`, cell `j` is `0^{m+1}`!
      have htt_ge : ε / 2 ≤ Pj.pmf (true, true) := by
        rw [hPj_pmf]
        have hinner : ∀ f : Fin J → Bool, f j = true →
            (1 / 2 : ℝ) ≤ ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
              ∑ c : Fin n → Bool,
                if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = true then (coinDist n).pmf c else 0 := by
          intro f hfj
          calc (1 / 2 : ℝ) = ∑ bx : Bool × (Fin n → Bool), ν.pmf bx * (1 / 2 : ℝ) := by
                rw [← Finset.sum_mul, ν.sum_one, one_mul]
            _ ≤ ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
                  ∑ c : Fin n → Bool,
                    if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = true then (coinDist n).pmf c else 0 := by
                refine Finset.sum_le_sum fun bx _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg bx)
                -- Whenever `c (j*(m+1)) = false`, after step `j*(m+1)` (input `0`), box state is `0`,
                -- and the next `m` inputs are `0^m`, so outputs are `0^m`, giving `A_cell j = true`!
                let pos0 : Fin n := ⟨j.1 * (m + 1), by
                  have h1 : (j.1 + 1) * (m + 1) ≤ J * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
                  have h2 : (j.1 + 1) * (m + 1) = j.1 * (m + 1) + m + 1 := by ring
                  omega⟩
                have hcell_zero : ∀ k : Fin n, j.1 * (m + 1) ≤ k.1 → k.1 < (j.1 + 1) * (m + 1) →
                    overwriteInput J m f bx.2 k = false := by
                  intro k hk1 hk2
                  unfold overwriteInput
                  have hdiv : k.1 / (m + 1) = j.1 := by
                    have h1 : k.1 = (m + 1) * j.1 + (k.1 - j.1 * (m + 1)) := by
                      have : (m + 1) * j.1 = j.1 * (m + 1) := mul_comm _ _; omega
                    have h2 : k.1 - j.1 * (m + 1) < m + 1 := by
                      have : (j.1 + 1) * (m + 1) = j.1 * (m + 1) + (m + 1) := by ring
                      omega
                    rw [h1, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt h2, add_zero]
                  have hfj' : f ⟨k.1 / (m + 1), div_lt_of_lt_mul_right k.2⟩ = true := by
                    convert hfj using 2; exact Fin.ext hdiv
                  simp [hfj']
                have hcoin_implies : ∀ c : Fin n → Bool, c pos0 = false →
                    A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = true := by
                  intro c hc0
                  have hcell_ub : (j.1 + 1) * (m + 1) ≤ n := Nat.mul_le_mul_right (m + 1) j.2
                  have hcell_eq : (j.1 + 1) * (m + 1) = j.1 * (m + 1) + m + 1 := by ring
                  have hx0 : overwriteInput J m f bx.2 pos0 = false :=
                    hcell_zero pos0 le_rfl (by dsimp only [pos0]; omega)
                  have hst1 : stateAt bx.1 (overwriteInput J m f bx.2) c ⟨pos0.1 + 1, by dsimp only [pos0]; omega⟩ = false := by
                    have hsucc : (⟨pos0.1 + 1, by dsimp only [pos0]; omega⟩ : Fin (n + 1)) = pos0.succ := rfl
                    rw [hsucc, stateAt_succ, hx0, hc0]; simp [trapdoorStep]
                  have hst_all : ∀ k : ℕ, (hk : k ≤ m) →
                      stateAt bx.1 (overwriteInput J m f bx.2) c ⟨pos0.1 + 1 + k, by dsimp only [pos0]; omega⟩ = false := by
                    intro k; induction k with
                    | zero => intro _; simpa using hst1
                    | succ k ihk =>
                      intro hk
                      have hk_lt : k < m := Nat.lt_of_succ_le hk
                      have hpos_lt : pos0.1 + 1 + (k + 1) < n + 1 := by dsimp only [pos0]; omega
                      have hpos_lt' : pos0.1 + 1 + k < n := by dsimp only [pos0]; omega
                      have hsucc : (⟨pos0.1 + 1 + (k + 1), hpos_lt⟩ : Fin (n + 1)) =
                        (⟨pos0.1 + 1 + k, hpos_lt'⟩ : Fin n).succ := by ext; simp; omega
                      rw [hsucc, stateAt_succ]
                      have hprev := ihk (by omega)
                      have hcast : (⟨pos0.1 + 1 + k, hpos_lt'⟩ : Fin n).castSucc =
                        ⟨pos0.1 + 1 + k, by dsimp only [pos0]; omega⟩ := rfl
                      rw [hcast, hprev, hcell_zero _ (by dsimp only [pos0]; omega) (by dsimp only [pos0]; omega)]
                      cases c _ <;> rfl
                  unfold A_cell; simp only [decide_eq_true_eq]
                  intro t
                  unfold trapdoorOut
                  have hst := hst_all t.1 (Nat.le_of_lt t.2)
                  have hcast : (⟨j.1 * (m + 1) + 1 + t.1, by omega⟩ : Fin n).castSucc =
                    ⟨pos0.1 + 1 + t.1, by dsimp only [pos0]; omega⟩ := rfl
                  rw [hcast, hst, hcell_zero _ (by dsimp only; omega) (by dsimp only; omega)]
                  cases c _ <;> rfl
                calc (1 / 2 : ℝ) = ∑ c : Fin n → Bool, if c pos0 = false then (coinDist n).pmf c else 0 := by
                      -- Flipping `c pos0` pairs `false` and `true` equally!
                      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
                        { toFun := fun c => Function.update c pos0 (!(c pos0))
                          invFun := fun c => Function.update c pos0 (!(c pos0))
                          left_inv := fun c => by funext i; by_cases h : i = pos0 <;> simp [Function.update, h]
                          right_inv := fun c => by funext i; by_cases h : i = pos0 <;> simp [Function.update, h] }
                      have h2 : 2 * (∑ c : Fin n → Bool, if c pos0 = false then (coinDist n).pmf c else 0) = 1 := by
                        have heq : (∑ c : Fin n → Bool, if c pos0 = false then (coinDist n).pmf c else 0) =
                            ∑ c : Fin n → Bool, if c pos0 = true then (coinDist n).pmf c else 0 := by
                          rw [← Fintype.sum_equiv flip _ _ (fun _ => rfl)]
                          refine Finset.sum_congr rfl fun c _ => ?_
                          simp only [flip, Equiv.coe_fn_mk, Function.update_self, coinDist_pmf]
                          cases c pos0 <;> simp
                        have hsum1 : (∑ c : Fin n → Bool, if c pos0 = false then (coinDist n).pmf c else 0) +
                            (∑ c : Fin n → Bool, if c pos0 = true then (coinDist n).pmf c else 0) = 1 := by
                          rw [← Finset.sum_add_distrib]
                          trans (∑ c : Fin n → Bool, (coinDist n).pmf c)
                          · refine Finset.sum_congr rfl fun c _ => by cases c pos0 <;> simp
                          · exact (coinDist n).sum_one
                        linarith
                      linarith
                  _ ≤ ∑ c : Fin n → Bool,
                        if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = true then (coinDist n).pmf c else 0 := by
                      refine Finset.sum_le_sum fun c _ => ?_
                      by_cases hc0 : c pos0 = false
                      · rw [if_pos hc0, if_pos (hcoin_implies c hc0)]
                      · rw [if_neg hc0]; split_ifs; exact (coinDist n).nonneg c; exact le_rfl
        calc ε / 2 = (∑ f : Fin J → Bool, if f j = true then PE.pmf f else 0) * (1 / 2 : ℝ) := by
              rw [hPE_true]; ring
          _ = ∑ f : Fin J → Bool, if f j = true then PE.pmf f * (1 / 2 : ℝ) else 0 := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
          _ ≤ ∑ f : Fin J → Bool, if f j = true then
                PE.pmf f * ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
                  ∑ c : Fin n → Bool,
                    if A_cell j (trapdoorOut bx.1 (overwriteInput J m f bx.2) c) = true then (coinDist n).pmf c else 0
              else 0 := by
              refine Finset.sum_le_sum fun f _ => ?_
              by_cases hfj : f j = true
              · rw [if_pos hfj, if_pos hfj]
                exact mul_le_mul_of_nonneg_left (hinner f hfj) (PE.nonneg f)
              · simp [hfj]
      have htt_le : Pj.pmf (true, true) ≤ ε := by
        have hsum : Pj.pmf (true, true) + Pj.pmf (true, false) = ε := by
          have := Pj.sum_one
          rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, hft, hff] at this
          linarith
        linarith [Pj.nonneg (true, false)]
      set qj := Pj.pmf (true, true) / ε
      have hqj0 : 1 / 2 ≤ qj := by rw [le_div_iff₀ hε0]; linarith
      have hqj1 : qj ≤ 1 := by rw [div_le_one hε0]; exact htt_le
      have htt_eq : Pj.pmf (true, true) = ε * qj := by
        change Pj.pmf (true, true) = ε * (Pj.pmf (true, true) / ε)
        field_simp [ne_of_gt hε0]
      have htf_eq : Pj.pmf (true, false) = ε * (1 - qj) := by
        have := Pj.sum_one
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, hft, hff, htt_eq] at this
        linarith
      exact binary_flag_MI_lb Pj hε0 hε1 hqj0 hqj1 hft hff htt_eq htf_eq
    -- Step 4: Lower bound `H(Q_nu (ν_f f)) ≥ H(Q_nu ν) - (countOnes f) * (m + 5)`!
    have hHf_lb : ∀ f : Fin J → Bool,
        shannonEntropy (Q_nu ν) - (countOnes f : ℝ) * ((m : ℝ) + 5) ≤ shannonEntropy (Q_nu (ν_f f)) := by
      intro f
      let coupled : ProbDist ((Fin n → Bool) × (Fin n → Bool)) :=
        (ν.prod (coinDist n)).map fun bxc =>
          (trapdoorOut bxc.1.1 bxc.1.2 bxc.2, trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2)
      have hfst : coupled.fst = Q_nu ν := by
        apply probDist_ext; intro y
        unfold coupled Q_nu channelJointDistB ProbDist.fst ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
        rw [Finset.sum_comm]
        trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y then ν.pmf bxc.1 * (coinDist n).pmf bxc.2 else 0)
        · refine Finset.sum_congr rfl fun bxc _ => ?_
          rw [Finset.sum_eq_single (trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2)]
          · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y <;> simp [hy]
          · intro y2 _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bxc _ => ?_
          rw [Finset.sum_eq_single bxc.1]
          · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y <;> simp [hy]
          · intro bx _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hsnd : coupled.snd = Q_nu (ν_f f) := by
        apply probDist_ext; intro y
        unfold coupled Q_nu channelJointDistB ν_f ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
        rw [Finset.sum_comm]
        trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2 = y then ν.pmf bxc.1 * (coinDist n).pmf bxc.2 else 0)
        · refine Finset.sum_congr rfl fun bxc _ => ?_
          rw [Finset.sum_eq_single (trapdoorOut bxc.1.1 bxc.1.2 bxc.2)]
          · by_cases hy : trapdoorOut bxc.1.1 (overwriteInput J m f bxc.1.2) bxc.2 = y <;> simp [hy]
          · intro y1 _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm; rw [Finset.sum_comm]
          trans (∑ bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool),
              if trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y then
                (∑ bx0 : Bool × (Fin n → Bool), if (bx0.1, overwriteInput J m f bx0.2) = bxc.1 then ν.pmf bx0 else 0) *
                  (coinDist n).pmf bxc.2
              else 0)
          · refine Finset.sum_congr rfl fun bxc _ => ?_
            rw [Finset.sum_eq_single bxc.1]
            · by_cases hy : trapdoorOut bxc.1.1 bxc.1.2 bxc.2 = y
              · simp only [hy, ↓reduceIte]
                congr 1; refine Finset.sum_congr rfl fun bx0 _ => by
                  by_cases h2 : (bx0.1, overwriteInput J m f bx0.2) = bxc.1 <;> simp [h2]
              · simp [hy]
            · intro bx _ hne
              have hne' : (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2) ≠ (bx, y) :=
                fun h => hne (congrArg Prod.fst h).symm
              rw [if_neg hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type, Finset.sum_comm]
            conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            trans (∑ bx : Bool × (Fin n → Bool), ∑ bx0 : Bool × (Fin n → Bool),
                if trapdoorOut bx.1 bx.2 c = y then
                  if (bx0.1, overwriteInput J m f bx0.2) = bx then ν.pmf bx0 * (coinDist n).pmf c else 0
                else 0)
            · refine Finset.sum_congr rfl fun bx _ => ?_
              by_cases hy : trapdoorOut bx.1 bx.2 c = y
              · simp only [hy, ↓reduceIte, Finset.sum_mul]
                exact Finset.sum_congr rfl fun bx0 _ => by split_ifs <;> ring
              · simp [hy]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bx0 _ => ?_
              rw [Finset.sum_eq_single (bx0.1, overwriteInput J m f bx0.2)]
              · simp
              · intro bx _ hne; split_ifs with h1 h2
                · exact absurd h2.symm hne
                · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
      -- `H(Y) ≤ H(Y, Ỹ) = H(Ỹ) + H(Y | Ỹ)`!
      have hH_le : shannonEntropy coupled.fst ≤ shannonEntropy coupled.snd + condEntropy coupled := by
        have h1 : shannonEntropy coupled.fst ≤ shannonEntropy coupled := by
          have hfst_map : coupled.fst = coupled.map Prod.fst := by
            apply probDist_ext; intro y
            unfold ProbDist.fst ProbDist.map; dsimp only
            symm
            rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
            · simp
            · intro y' _ hne; apply Finset.sum_eq_zero; intro y2 _; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hfst_map]; exact InfoTheory.Bridge.shannonEntropy_map_le Prod.fst coupled
        unfold condEntropy; linarith
      rw [hfst, hsnd] at hH_le
      linarith [condEntropy_overwrite_le J m f ν]
    -- Step 5: Upper bound `d_nu ν_tilde ≤ d_nu ν + J * ε * (m + 3)`!
    have hE_countOnes : (∑ f : Fin J → Bool, PE.pmf f * (countOnes f : ℝ)) = (J : ℝ) * ε := by
      have h1 : ∀ f : Fin J → Bool, (countOnes f : ℝ) = ∑ j : Fin J, if f j = true then (1 : ℝ) else 0 := by
        intro f; unfold countOnes; push_cast
        exact Finset.sum_congr rfl fun j _ => by cases f j <;> simp [boolNat]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ _j : Fin J, ε)
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hmarg := congrArg (fun Q => Q.pmf true) (bernVecDist_marginal (N := J) (le_of_lt hε0) hε_le1 j)
        simp only [ProbDist.map, ProbDist.bernoulli, ↓reduceIte] at hmarg
        rw [← hmarg]
        exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_ub : d_nu ν_tilde ≤ d_nu ν + (J : ℝ) * ε * ((m : ℝ) + 3) := by
      -- Expand `d_nu ν_tilde = ∑ f, PE(f) * ∑ bx, ν(bx) * ∑ t, |x̃_t - β̃_{t-1}|`
      have hd_eq : d_nu ν_tilde = ∑ f : Fin J → Bool, PE.pmf f *
          ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
            ∑ t : Fin n, |boolToReal (overwriteInput J m f bx.2 t) - belief bx.1 (overwriteInput J m f bx.2) t.castSucc| := by
        unfold d_nu ν_tilde ProbDist.map ProbDist.prod; dsimp only
        trans (∑ fbx : (Fin J → Bool) × (Bool × (Fin n → Bool)), ∑ bx' : Bool × (Fin n → Bool),
            if (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2) = bx' then
              PE.pmf fbx.1 * ν.pmf fbx.2 *
                ∑ t : Fin n, |boolToReal (bx'.2 t) - belief bx'.1 bx'.2 t.castSucc|
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bx' _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun fbx _ => by split_ifs <;> ring
        · trans (∑ fbx : (Fin J → Bool) × (Bool × (Fin n → Bool)),
              PE.pmf fbx.1 * ν.pmf fbx.2 *
                ∑ t : Fin n, |boolToReal (overwriteInput J m fbx.1 fbx.2.2 t) - belief fbx.2.1 (overwriteInput J m fbx.1 fbx.2.2) t.castSucc|)
          · refine Finset.sum_congr rfl fun fbx _ => ?_
            rw [Finset.sum_eq_single (fbx.2.1, overwriteInput J m fbx.1 fbx.2.2)]
            · simp
            · intro bx' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun bx _ => by ring
      rw [hd_eq]
      calc ∑ f : Fin J → Bool, PE.pmf f *
              ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
                ∑ t : Fin n, |boolToReal (overwriteInput J m f bx.2 t) - belief bx.1 (overwriteInput J m f bx.2) t.castSucc|
          ≤ ∑ f : Fin J → Bool, PE.pmf f *
              (d_nu ν + (countOnes f : ℝ) * ((m : ℝ) + 3)) := by
            refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (PE.nonneg f)
            unfold d_nu
            calc ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
                    ∑ t : Fin n, |boolToReal (overwriteInput J m f bx.2 t) - belief bx.1 (overwriteInput J m f bx.2) t.castSucc|
                ≤ ∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
                    ((∑ t : Fin n, |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) + (countOnes f : ℝ) * ((m : ℝ) + 3)) :=
                  Finset.sum_le_sum fun bx _ => mul_le_mul_of_nonneg_left
                    (by linarith [mismatch_increase_overwrite_le J m f bx.1 bx.2]) (ν.nonneg bx)
              _ = (∑ bx, ν.pmf bx * ∑ t, |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) +
                    (countOnes f : ℝ) * ((m : ℝ) + 3) := by
                  trans (∑ bx : Bool × (Fin n → Bool),
                      (ν.pmf bx * (∑ t : Fin n, |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) +
                        ν.pmf bx * ((countOnes f : ℝ) * ((m : ℝ) + 3))))
                  · exact Finset.sum_congr rfl fun bx _ => mul_add _ _ _
                  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ν.sum_one, one_mul]
        _ = d_nu ν + (J : ℝ) * ε * ((m : ℝ) + 3) := by
            trans (∑ f : Fin J → Bool, (PE.pmf f * d_nu ν + PE.pmf f * ((countOnes f : ℝ) * ((m : ℝ) + 3))))
            · exact Finset.sum_congr rfl fun f _ => mul_add _ _ _
            · rw [Finset.sum_add_distrib, ← Finset.sum_mul, PE.sum_one, one_mul]
              have h2 : ∑ f : Fin J → Bool, PE.pmf f * ((countOnes f : ℝ) * ((m : ℝ) + 3)) =
                  (∑ f : Fin J → Bool, PE.pmf f * (countOnes f : ℝ)) * ((m : ℝ) + 3) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
              rw [h2, hE_countOnes]
    -- Step 6: Combine `F_block ν_tilde ≥ F_block ν + J * (h_2(ε/2) - (2m + 9) ε)` with
    -- `F_block ν_tilde ≤ n * C_TD + 5` (Lemma 3) and `F_block ν ≥ n * C_TD` (optimality)!
    have hF_tilde_lb : F_block ν + (J : ℝ) * (binaryEntropy (ε / 2) - (2 * (m : ℝ) + 9) * ε) ≤ F_block ν_tilde := by
      unfold F_block
      have hH_sum : shannonEntropy (Q_nu ν) - (J : ℝ) * ε * ((m : ℝ) + 5) ≤
          ∑ f : Fin J → Bool, PE.pmf f * shannonEntropy (Q_nu (ν_f f)) := by
        calc shannonEntropy (Q_nu ν) - (J : ℝ) * ε * ((m : ℝ) + 5)
            = ∑ f : Fin J → Bool, PE.pmf f * (shannonEntropy (Q_nu ν) - (countOnes f : ℝ) * ((m : ℝ) + 5)) := by
              simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PE.sum_one, one_mul]
              congr 1
              rw [← hE_countOnes, Finset.sum_mul]
              exact Finset.sum_congr rfl fun f _ => by ring
          _ ≤ ∑ f : Fin J → Bool, PE.pmf f * shannonEntropy (Q_nu (ν_f f)) :=
              Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hHf_lb f) (PE.nonneg f)
      linarith
    have hF_upper := lemma_joining_F_upper hn1 ν_tilde
    have hF_opt := (markovStationaryProcess κ π hπ).F_block_ge_of_opt hopt hn1
    -- `n * C_TD + n * δ ≤ F_block ν_tilde ≤ n * C_TD + 5`, contradicting `5 < n * δ`!
    have h5_lt : (5 : ℝ) < (n : ℝ) * δ := by
      have hn_cast : (n : ℝ) = (J : ℝ) * ((m : ℝ) + 1) := by push_cast [n]; ring
      have hJ_gt : 5 / (δ * ((m : ℝ) + 1)) < (J : ℝ) := by
        have : (J0 : ℝ) < (J : ℝ) := by push_cast [J]; linarith
        linarith
      have hdm : 0 < δ * ((m : ℝ) + 1) := by positivity
      have hmul := (div_lt_iff₀ hdm).mp hJ_gt
      rw [hn_cast]; linarith
    have hn_delta : (J : ℝ) * (binaryEntropy (ε / 2) - (2 * (m : ℝ) + 9) * ε) = (n : ℝ) * δ := by
      have hn_cast : (n : ℝ) = (J : ℝ) * ((m : ℝ) + 1) := by push_cast [n]; ring
      rw [hn_cast]; unfold δ
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm1]
    change (n : ℝ) * C_TD ≤ F_block ν at hF_opt
    linarith
  -- Second half: `0 < κ.probOne (zeroCtx r)` directly from `markov_selfloop_lt_one` (`ZeroRun.lean`)!
  refine ⟨hzero_run.1, hzero_run.2, ?_⟩
  refine markov_selfloop_lt_one κ π hπ hirr hzero_run.1 ?_
  intro N hN _
  refine ⟨C_TD, rfl, ?_⟩
  -- `C_TD = statRate ≤ outEntropyRate ≤ H(U_1) / 1 = H(jointOutDist κ π 1)`!
  have h1 : (markovStationaryProcess κ π hπ).outEntropyRate ≤
      shannonEntropy ((markovStationaryProcess κ π hπ).outDist 1) / ((1 : ℕ) : ℝ) :=
    ciInf_le (⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (shannonEntropy_nonneg _) (by positivity)⟩) 0
  have hmis_nn : 0 ≤ (markovStationaryProcess κ π hπ).mismatchRate := by
    unfold StationaryJointProcess.mismatchRate
    exact Finset.sum_nonneg fun bx _ => by split_ifs; exact (markovNu κ π 1).nonneg bx; exact le_rfl
  rw [markovStationaryProcess_outDist] at h1
  unfold StationaryJointProcess.statRate at hopt
  norm_num at h1
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

