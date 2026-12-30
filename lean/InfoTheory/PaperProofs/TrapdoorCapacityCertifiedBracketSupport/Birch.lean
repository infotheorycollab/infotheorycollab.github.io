import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WindowDual
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Joining

/-!
# Joint-State Birch-Type Lower Bound (Lemma 11)

This module formalizes finite-order Markov input kernels `κ : (Fin m → Bool) → [0, 1]`,
their induced joint-state Markov chain `Z_t = (Γ_t, S_t)` on `(Fin m → Bool) × Bool`,
stationary laws `π` and mismatch rates `μ`, and proves **Lemma 11 (Birch-type lower bound)**
(`lem:birch`): `C_TD ≥ H(Y_N | Y_1^{N-1}, Z_0) - μ` for every `N ≥ 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Finite-Order Markov Input Kernel and Joint-State Chain -/

/-- A time-homogeneous order-`m` Markov input kernel `κ(c) = Pr(X_t = 1 | X_{t-m}^{t-1} = c)`. -/
structure MarkovKernel (m : ℕ) where
  probOne : (Fin m → Bool) → ℝ
  nonneg : ∀ c, 0 ≤ probOne c
  le_one : ∀ c, probOne c ≤ 1

/-- Probability of emitting bit `x` from context `c` under `κ`. -/
def MarkovKernel.stepProb {m : ℕ} (κ : MarkovKernel m) (c : Fin m → Bool) (x : Bool) : ℝ :=
  if x then κ.probOne c else 1 - κ.probOne c

lemma MarkovKernel.stepProb_nonneg {m : ℕ} (κ : MarkovKernel m) (c : Fin m → Bool) (x : Bool) :
    0 ≤ κ.stepProb c x := by
  cases x <;> simp only [stepProb, ↓reduceIte, Bool.false_eq_true]
  · linarith [κ.le_one c]
  · exact κ.nonneg c

lemma MarkovKernel.stepProb_sum {m : ℕ} (κ : MarkovKernel m) (c : Fin m → Bool) :
    ∑ x : Bool, κ.stepProb c x = 1 := by
  simp [Fintype.sum_bool, stepProb]

/-- Shift context `c : Fin m → Bool` left and append new bit `x` at the end. -/
def shiftContext {m : ℕ} (c : Fin m → Bool) (x : Bool) : Fin m → Bool :=
  fun i => if h : i.1 + 1 < m then c ⟨i.1 + 1, h⟩ else x

/-- Joint state `Z = (Γ, S) ∈ (Fin m → Bool) × Bool`. -/
abbrev JointState (m : ℕ) := (Fin m → Bool) × Bool

/-- One-step transition probability `P(z' | z)` of the joint-state Markov chain `(Γ_t, S_t)`. -/
noncomputable def jointStepProb {m : ℕ} (κ : MarkovKernel m) (z z' : JointState m) : ℝ :=
  ∑ x : Bool, ∑ c : Bool,
    if (shiftContext z.1 x, (trapdoorStep z.2 x c).2) = z' then
      κ.stepProb z.1 x * (1 / 2 : ℝ)
    else 0

lemma jointStepProb_nonneg {m : ℕ} (κ : MarkovKernel m) (z z' : JointState m) :
    0 ≤ jointStepProb κ z z' := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · exact mul_nonneg (κ.stepProb_nonneg z.1 x) (by norm_num)
  · exact le_rfl

lemma jointStepProb_sum {m : ℕ} (κ : MarkovKernel m) (z : JointState m) :
    ∑ z' : JointState m, jointStepProb κ z z' = 1 := by
  unfold jointStepProb
  rw [Finset.sum_comm]
  have h1 : ∀ x : Bool,
      ∑ z' : JointState m, ∑ c : Bool,
        (if (shiftContext z.1 x, (trapdoorStep z.2 x c).2) = z' then κ.stepProb z.1 x * (1 / 2 : ℝ) else 0) =
      κ.stepProb z.1 x := by
    intro x
    rw [Finset.sum_comm]
    have h2 : ∀ c : Bool,
        ∑ z' : JointState m,
          (if (shiftContext z.1 x, (trapdoorStep z.2 x c).2) = z' then κ.stepProb z.1 x * (1 / 2 : ℝ) else 0) =
        κ.stepProb z.1 x * (1 / 2 : ℝ) := by
      intro c
      rw [Finset.sum_eq_single (shiftContext z.1 x, (trapdoorStep z.2 x c).2)]
      · simp
      · intro z' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h2, Fintype.sum_bool]
    ring
  simp_rw [h1]
  exact κ.stepProb_sum z.1

/-- Stationarity predicate `π P = π` for a joint-state distribution `π`. -/
def IsJointStationary {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m)) : Prop :=
  ∀ z' : JointState m, ∑ z : JointState m, π.pmf z * jointStepProb κ z z' = π.pmf z'

/-- Stationary mismatch rate `μ = Pr_π(S_0 ≠ X_1)`. -/
noncomputable def jointMismatchRate {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m)) : ℝ :=
  ∑ z : JointState m, π.pmf z * κ.stepProb z.1 (!z.2)

/-! ### 2. Multi-Step Input/Output Law from Initial Joint State -/

/-- Context sequence `Γ_0, Γ_1, ..., Γ_n` driven by initial context `c₀` and inputs `x : Fin n → Bool`. -/
def contextNat {m n : ℕ} (c₀ : Fin m → Bool) (x : Fin n → Bool) : ℕ → (Fin m → Bool)
  | 0 => c₀
  | t + 1 =>
    if h : t < n then shiftContext (contextNat c₀ x t) (x ⟨t, h⟩)
    else contextNat c₀ x t

/-- Probability of generating input sequence `x : Fin n → Bool` from initial context `c₀`. -/
noncomputable def markovInputProb {m n : ℕ} (κ : MarkovKernel m)
    (c₀ : Fin m → Bool) (x : Fin n → Bool) : ℝ :=
  ∏ t : Fin n, κ.stepProb (contextNat c₀ x t.1) (x t)

lemma markovInputProb_nonneg {m n : ℕ} (κ : MarkovKernel m)
    (c₀ : Fin m → Bool) (x : Fin n → Bool) :
    0 ≤ markovInputProb κ c₀ x :=
  Finset.prod_nonneg fun t _ => κ.stepProb_nonneg _ _

lemma markovInputProb_sum {m n : ℕ} (κ : MarkovKernel m) (c₀ : Fin m → Bool) :
    ∑ x : Fin n → Bool, markovInputProb κ c₀ x = 1 := by
  induction n generalizing c₀ with
  | zero =>
    unfold markovInputProb
    simp
  | succ n ih =>
    -- Split `x : Fin (n + 1) → Bool` into `(x 0, tail x)`
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun ⟨x0, xt⟩ => Fin.cons x0 xt
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨x0, xt⟩ => by simp
        right_inv := fun x => Fin.cons_self_tail x }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit : ∀ (x0 : Bool) (xt : Fin n → Bool),
        markovInputProb κ c₀ (Fin.cons x0 xt) =
          κ.stepProb c₀ x0 * markovInputProb κ (shiftContext c₀ x0) xt := by
      intro x0 xt
      unfold markovInputProb
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      have hctx : ∀ k : ℕ, k ≤ n →
          contextNat c₀ (Fin.cons x0 xt) (k + 1) = contextNat (shiftContext c₀ x0) xt k := by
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
    simp_rw [e, Equiv.coe_fn_mk, hsplit, ← Finset.mul_sum, ih, mul_one]
    exact κ.stepProb_sum c₀

/-- Input distribution `P_{X^n | Γ_0 = c₀}` induced by `κ`. -/
noncomputable def markovInputDist {m n : ℕ} (κ : MarkovKernel m) (c₀ : Fin m → Bool) :
    ProbDist (Fin n → Bool) where
  pmf := markovInputProb κ c₀
  nonneg := markovInputProb_nonneg κ c₀
  sum_one := markovInputProb_sum κ c₀

/-- Full joint distribution of `(Z_0, X^n, Y^n)` starting from `Z_0 ~ π` and driving
`κ` through the trapdoor channel for `n` steps. -/
noncomputable def jointRunDist {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m)) (n : ℕ) :
    ProbDist (JointState m × (Fin n → Bool) × (Fin n → Bool)) :=
  let P_ZX : ProbDist (JointState m × (Fin n → Bool)) :=
    { pmf := fun ⟨z, x⟩ => π.pmf z * markovInputProb κ z.1 x
      nonneg := fun ⟨z, x⟩ => mul_nonneg (π.nonneg z) (markovInputProb_nonneg κ z.1 x)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, markovInputProb_sum, mul_one, π.sum_one] }
  (P_ZX.prod (coinDist n)).map (fun zxc => (zxc.1.1, zxc.1.2, trapdoorOut zxc.1.1.2 zxc.1.2 zxc.2))

/-- Marginal `(Z_0, Y^n)` distribution. -/
noncomputable def jointZ0OutDist {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m)) (n : ℕ) :
    ProbDist (JointState m × (Fin n → Bool)) :=
  (jointRunDist κ π n).map (fun t => (t.1, t.2.2))

/-- Marginal `Y^n` output distribution. -/
noncomputable def jointOutDist {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m)) (n : ℕ) :
    ProbDist (Fin n → Bool) :=
  (jointRunDist κ π n).map (fun t => t.2.2)

/-- Birch conditional entropy `H(Y_N | Y_1^{N-1}, Z_0)` for `N ≥ 1`. -/
noncomputable def birchCondEntropy {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m))
    (N : ℕ) (hN : 1 ≤ N) : ℝ :=
  shannonEntropy (jointZ0OutDist κ π N) -
    shannonEntropy ((jointZ0OutDist κ π N).map (fun zy => (zy.1, vecInit zy.2)))

/-! ### 3. Stationarity of `(Z_t, Y_{t+1}^{t+N})` and Lemma 11 (`lem:birch`) -/

/-- Splitting `markovInputProb` across a prefix of length `k` and suffix of length `t - k`. -/
lemma markovInputProb_split {m k t : ℕ} (hk : k ≤ t) (κ : MarkovKernel m)
    (c0 : Fin m → Bool) (x : Fin t → Bool) :
    markovInputProb κ c0 x =
      markovInputProb κ c0 (vecPrefix x hk) *
        markovInputProb κ (contextNat c0 (vecPrefix x hk) k)
          (vecSlice x k (by omega : k + (t - k) ≤ t)) := by
  have hkt : k + (t - k) = t := by omega
  have hctx1 : ∀ j : ℕ, j ≤ k → contextNat c0 x j = contextNat c0 (vecPrefix x hk) j := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; have hjk : j < k := Nat.lt_of_succ_le hj
      simp only [contextNat, show j < t by omega, hjk, ↓reduceDIte]
      rw [ih (Nat.le_of_lt hjk)]; rfl
  have hctx2 : ∀ j : ℕ, j ≤ t - k →
      contextNat c0 x (k + j) =
        contextNat (contextNat c0 (vecPrefix x hk) k)
          (vecSlice x k (by omega : k + (t - k) ≤ t)) j := by
    intro j; induction j with
    | zero => intro _; exact hctx1 k le_rfl
    | succ j ih =>
      intro hj; have hjl : j < t - k := Nat.lt_of_succ_le hj
      rw [show k + (j + 1) = (k + j) + 1 by omega]
      simp only [contextNat, show k + j < t by omega, hjl, ↓reduceDIte]
      rw [ih (Nat.le_of_lt hjl)]; rfl
  unfold markovInputProb
  let eFin : Fin k ⊕ Fin (t - k) ≃ Fin t := finSumFinEquiv.trans (finCongr hkt)
  rw [← Fintype.prod_equiv eFin _ _ (fun _ => rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (eFin (Sum.inl i)).1 = i.1 := rfl
    rw [hi, hctx1 i.1 (Nat.le_of_lt i.2)]; rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (eFin (Sum.inr j)).1 = k + j.1 := rfl
    rw [hj, hctx2 j.1 (Nat.le_of_lt j.2)]; rfl

/-- Marginal distribution of the joint state `Z_j` after `j` steps equals `π`. -/
lemma joint_state_marginal_eq_pi {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m))
    (hπ : IsJointStationary κ π) :
    ∀ (j : ℕ) (z : JointState m),
      (∑ z0 : JointState m, ∑ x : Fin j → Bool, ∑ c : Fin j → Bool,
        if (contextNat z0.1 x j, stateAt z0.2 x c (Fin.last j)) = z then
          π.pmf z0 * markovInputProb κ z0.1 x * (coinDist j).pmf c
        else 0) = π.pmf z := by
  intro j
  induction j with
  | zero =>
    intro z
    rw [Finset.sum_eq_single z]
    · simp only [contextNat, Fin.last_zero, stateAt_zero, ↓reduceIte]
      simp_rw [← Finset.mul_sum, (coinDist 0).sum_one, mul_one]
      rw [← Finset.mul_sum, markovInputProb_sum, mul_one]
    · intro z0 _ hne
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro c _
      simp [contextNat, Fin.last_zero, stateAt_zero, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ j ih =>
    intro z
    rw [← hπ z]
    let eSnoc : (Fin (j + 1) → Bool) ≃ ((Fin j → Bool) × Bool) :=
      { toFun := fun v => (vecPrefix v (Nat.le_succ j), v (Fin.last j))
        invFun := fun ⟨v1, b⟩ i => if h : i.1 < j then v1 ⟨i.1, h⟩ else b
        left_inv := fun v => by
          funext i; by_cases h : i.1 < j
          · simp [h, vecPrefix]
          · have hi : i = Fin.last j := Fin.ext (by simp [Fin.last]; omega)
            simp [h, hi]
        right_inv := fun ⟨v1, b⟩ => by
          apply Prod.ext
          · funext i; simp [vecPrefix, i.2]
          · simp [Fin.last] }
    have hst_snoc : ∀ (s0 : Bool) (x1 c1 : Fin j → Bool) (xj cj : Bool),
        stateAt s0 (eSnoc.symm (x1, xj)) (eSnoc.symm (c1, cj)) (Fin.last (j + 1)) =
          (trapdoorStep (stateAt s0 x1 c1 (Fin.last j)) xj cj).2 := by
      intro s0 x1 c1 xj cj
      have hpre : ∀ i : Fin (j + 1),
          stateAt s0 (eSnoc.symm (x1, xj)) (eSnoc.symm (c1, cj)) i.castSucc = stateAt s0 x1 c1 i := by
        intro i; induction i using Fin.induction with
        | zero => simp [stateAt_zero]
        | succ a iha =>
          have h1 : a.succ.castSucc = a.castSucc.succ := rfl
          rw [h1, stateAt_succ, stateAt_succ, iha]
          simp [eSnoc, a.2]
      have hlast : (Fin.last (j + 1) : Fin (j + 2)) = (Fin.last j).succ := rfl
      rw [hlast, stateAt_succ, hpre (Fin.last j)]
      simp [eSnoc, Fin.last]
    have hctx_snoc : ∀ (c0 : Fin m → Bool) (x1 : Fin j → Bool) (xj : Bool),
        contextNat c0 (eSnoc.symm (x1, xj)) (j + 1) = shiftContext (contextNat c0 x1 j) xj := by
      intro c0 x1 xj
      have hpre : ∀ i : ℕ, i ≤ j → contextNat c0 (eSnoc.symm (x1, xj)) i = contextNat c0 x1 i := by
        intro i; induction i with
        | zero => intro _; rfl
        | succ a iha =>
          intro ha; have haj : a < j := Nat.lt_of_succ_le ha
          simp only [contextNat, show a < j + 1 by omega, haj, ↓reduceDIte]
          rw [iha (Nat.le_of_lt haj)]; simp [eSnoc, haj]
      simp only [contextNat, show j < j + 1 by omega, ↓reduceDIte]
      rw [hpre j le_rfl]; simp [eSnoc]
    have hm_snoc : ∀ (c0 : Fin m → Bool) (x1 : Fin j → Bool) (xj : Bool),
        markovInputProb κ c0 (eSnoc.symm (x1, xj)) =
          markovInputProb κ c0 x1 * κ.stepProb (contextNat c0 x1 j) xj := by
      intro c0 x1 xj
      have h := markovInputProb_split (Nat.le_succ j) κ c0 (eSnoc.symm (x1, xj))
      have h1 : vecPrefix (eSnoc.symm (x1, xj)) (Nat.le_succ j) = x1 :=
        congrArg Prod.fst (eSnoc.right_inv (x1, xj))
      rw [h1] at h
      rw [h]; congr 1
      unfold markovInputProb
      rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin (j + 1 - j))]
      · simp [contextNat, vecSlice, eSnoc]
      · intro a _ ha; exact absurd (Fin.ext (by omega)) ha
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hc_snoc : ∀ (c1 : Fin j → Bool) (cj : Bool),
        (coinDist (j + 1)).pmf (eSnoc.symm (c1, cj)) = (coinDist j).pmf c1 * (1 / 2 : ℝ) := by
      intro c1 cj; simp [coinDist_pmf, pow_succ]
    trans (∑ z_prev : JointState m,
      (∑ z0 : JointState m, ∑ x1 : Fin j → Bool, ∑ c1 : Fin j → Bool,
        if (contextNat z0.1 x1 j, stateAt z0.2 x1 c1 (Fin.last j)) = z_prev then
          π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist j).pmf c1
        else 0) * jointStepProb κ z_prev z)
    · have hL : (∑ z0 : JointState m, ∑ x : Fin (j + 1) → Bool, ∑ c : Fin (j + 1) → Bool,
          if (contextNat z0.1 x (j + 1), stateAt z0.2 x c (Fin.last (j + 1))) = z then
            π.pmf z0 * markovInputProb κ z0.1 x * (coinDist (j + 1)).pmf c
          else 0) =
        ∑ z0 : JointState m, ∑ x1 : Fin j → Bool, ∑ c1 : Fin j → Bool,
          (π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist j).pmf c1) *
            jointStepProb κ (contextNat z0.1 x1 j, stateAt z0.2 x1 c1 (Fin.last j)) z := by
        refine Finset.sum_congr rfl fun z0 _ => ?_
        rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        simp_rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        unfold jointStepProb
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xj _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cj _ => ?_
        rw [hst_snoc, hctx_snoc, hm_snoc, hc_snoc]
        split_ifs <;> ring
      rw [hL]
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_eq_single (contextNat z0.1 x1 j, stateAt z0.2 x1 c1 (Fin.last j))]
      · simp
      · intro zp _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun z_prev _ => ?_
      rw [ih z_prev]

/-- Marginal distribution of `Z_j` in a length-`t` run (`j ≤ t`) equals `π`. -/
lemma joint_state_marginal_le_eq_pi {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m))
    (hπ : IsJointStationary κ π) {j t : ℕ} (hj : j ≤ t) (z : JointState m) :
    (∑ z0 : JointState m, ∑ x : Fin t → Bool, ∑ c : Fin t → Bool,
      if (contextNat z0.1 x j, stateAt z0.2 x c ⟨j, by omega⟩) = z then
        π.pmf z0 * markovInputProb κ z0.1 x * (coinDist t).pmf c
      else 0) = π.pmf z := by
  let eSplit : (Fin t → Bool) ≃ ((Fin j → Bool) × (Fin (t - j) → Bool)) :=
    { toFun := fun v => (vecPrefix v hj, vecSlice v j (by omega))
      invFun := fun ⟨v1, v2⟩ i => if h : i.1 < j then v1 ⟨i.1, h⟩ else v2 ⟨i.1 - j, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.1 < j
        · simp [h, vecPrefix]
        · simp only [h, ↓reduceDIte, vecSlice]; congr 1; exact Fin.ext (by simp; omega)
      right_inv := fun ⟨v1, v2⟩ => by
        apply Prod.ext
        · funext i; simp [vecPrefix, i.2]
        · funext i; have h : ¬ (j + i.1 < j) := by omega
          simp only [vecSlice, h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp) }
  have hctx : ∀ (c0 : Fin m → Bool) (x1 : Fin j → Bool) (x2 : Fin (t - j) → Bool),
      contextNat c0 (eSplit.symm (x1, x2)) j = contextNat c0 x1 j := by
    intro c0 x1 x2
    have h : ∀ i : ℕ, i ≤ j → contextNat c0 (eSplit.symm (x1, x2)) i = contextNat c0 x1 i := by
      intro i; induction i with
      | zero => intro _; rfl
      | succ a iha =>
        intro ha; have haj : a < j := Nat.lt_of_succ_le ha
        simp only [contextNat, show a < t by omega, haj, ↓reduceDIte]
        rw [iha (Nat.le_of_lt haj)]; simp [eSplit, haj]
    exact h j le_rfl
  have hst : ∀ (s0 : Bool) (x1 c1 : Fin j → Bool) (x2 c2 : Fin (t - j) → Bool),
      stateAt s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) ⟨j, by omega⟩ =
        stateAt s0 x1 c1 (Fin.last j) := by
    intro s0 x1 c1 x2 c2
    have h : ∀ i : Fin (j + 1),
        stateAt s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) ⟨i.1, by omega⟩ = stateAt s0 x1 c1 i := by
      intro i; induction i using Fin.induction with
      | zero => rfl
      | succ a iha =>
        have h1 : (⟨a.succ.1, by omega⟩ : Fin (t + 1)) = (⟨a.1, by omega⟩ : Fin t).succ := rfl
        rw [h1, stateAt_succ, stateAt_succ]
        have hcast : (⟨a.1, by omega⟩ : Fin t).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
        rw [hcast, iha]; simp [eSplit, a.2]
    exact h (Fin.last j)
  have hcoin : ∀ (c1 : Fin j → Bool) (c2 : Fin (t - j) → Bool),
      (coinDist t).pmf (eSplit.symm (c1, c2)) = (coinDist j).pmf c1 * (coinDist (t - j)).pmf c2 := by
    intro c1 c2; simp only [coinDist_pmf, ← pow_add, show j + (t - j) = t by omega]
  rw [← joint_state_marginal_eq_pi κ π hπ j z]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  simp_rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  have hmark : ∀ x2 : Fin (t - j) → Bool,
      markovInputProb κ z0.1 (eSplit.symm (x1, x2)) =
        markovInputProb κ z0.1 x1 * markovInputProb κ (contextNat z0.1 x1 j) x2 := by
    intro x2
    have h := markovInputProb_split hj κ z0.1 (eSplit.symm (x1, x2))
    have h1 : vecPrefix (eSplit.symm (x1, x2)) hj = x1 := congrArg Prod.fst (eSplit.right_inv (x1, x2))
    have h2 : vecSlice (eSplit.symm (x1, x2)) j (by omega : j + (t - j) ≤ t) = x2 :=
      congrArg Prod.snd (eSplit.right_inv (x1, x2))
    rw [h1, h2] at h; exact h
  simp_rw [hctx, hst, hmark, hcoin]
  split_ifs with hcond
  · have : ∀ (x2 c2 : Fin (t - j) → Bool),
        π.pmf z0 * (markovInputProb κ z0.1 x1 * markovInputProb κ (contextNat z0.1 x1 j) x2) *
          ((coinDist j).pmf c1 * (coinDist (t - j)).pmf c2) =
        (π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist j).pmf c1) *
          (markovInputProb κ (contextNat z0.1 x1 j) x2 * (coinDist (t - j)).pmf c2) := fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, (coinDist (t - j)).sum_one, mul_one, markovInputProb_sum, mul_one]
  · simp

/-- Expected mismatch indicator at step `t` in a stationary length-`n` run equals `jointMismatchRate κ π`. -/
lemma joint_mismatch_at_eq {m n : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m))
    (hπ : IsJointStationary κ π) (t : Fin n) :
    (∑ z0 : JointState m, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
      if stateAt z0.2 x c t.castSucc ≠ x t then
        π.pmf z0 * markovInputProb κ z0.1 x * (coinDist n).pmf c
      else 0) = jointMismatchRate κ π := by
  have ht1 : t.1 + 1 ≤ n := t.2
  let eSplit : (Fin n → Bool) ≃ ((Fin (t.1 + 1) → Bool) × (Fin (n - (t.1 + 1)) → Bool)) :=
    { toFun := fun v => (vecPrefix v ht1, vecSlice v (t.1 + 1) (by omega))
      invFun := fun ⟨v1, v2⟩ i =>
        if h : i.1 < t.1 + 1 then v1 ⟨i.1, h⟩ else v2 ⟨i.1 - (t.1 + 1), by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.1 < t.1 + 1
        · simp [h, vecPrefix]
        · simp only [h, ↓reduceDIte, vecSlice]; congr 1; exact Fin.ext (by simp; omega)
      right_inv := fun ⟨v1, v2⟩ => by
        apply Prod.ext
        · funext i; simp [vecPrefix, i.2]
        · funext i; have h : ¬ (t.1 + 1 + i.1 < t.1 + 1) := by omega
          simp only [vecSlice, h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp) }
  have hstep1 : (∑ z0 : JointState m, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
      if stateAt z0.2 x c t.castSucc ≠ x t then
        π.pmf z0 * markovInputProb κ z0.1 x * (coinDist n).pmf c
      else 0) =
    ∑ z0 : JointState m, ∑ x1 : Fin (t.1 + 1) → Bool, ∑ c1 : Fin (t.1 + 1) → Bool,
      if stateAt z0.2 x1 c1 (Fin.last t.1).castSucc ≠ x1 (Fin.last t.1) then
        π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist (t.1 + 1)).pmf c1
      else 0 := by
    have hst : ∀ (s0 : Bool) (x1 c1 : Fin (t.1 + 1) → Bool) (x2 c2 : Fin (n - (t.1 + 1)) → Bool),
        stateAt s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) t.castSucc =
          stateAt s0 x1 c1 (Fin.last t.1).castSucc := by
      intro s0 x1 c1 x2 c2
      have h : ∀ i : Fin (t.1 + 1),
          stateAt s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) ⟨i.1, by omega⟩ =
            stateAt s0 x1 c1 i.castSucc := by
        intro i; induction i using Fin.induction with
        | zero => simp [stateAt_zero]
        | succ a iha =>
          have h1 : (⟨a.succ.1, by omega⟩ : Fin (n + 1)) = (⟨a.1, by omega⟩ : Fin n).succ := rfl
          have h2 : a.succ.castSucc = a.castSucc.succ := rfl
          rw [h1, h2, stateAt_succ, stateAt_succ]
          have hcast : (⟨a.1, by omega⟩ : Fin n).castSucc = ⟨a.castSucc.1, by omega⟩ := rfl
          rw [hcast, iha]
          have hlt : a.1 < t.1 + 1 := by omega
          simp only [eSplit, Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte]; rfl
      exact h (Fin.last t.1)
    have hxt : ∀ (x1 : Fin (t.1 + 1) → Bool) (x2 : Fin (n - (t.1 + 1)) → Bool),
        eSplit.symm (x1, x2) t = x1 (Fin.last t.1) := by
      intro x1 x2; simp [eSplit, Fin.last]
    have hcoin : ∀ (c1 : Fin (t.1 + 1) → Bool) (c2 : Fin (n - (t.1 + 1)) → Bool),
        (coinDist n).pmf (eSplit.symm (c1, c2)) =
          (coinDist (t.1 + 1)).pmf c1 * (coinDist (n - (t.1 + 1))).pmf c2 := by
      intro c1 c2; simp only [coinDist_pmf, ← pow_add, show t.1 + 1 + (n - (t.1 + 1)) = n by omega]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    simp_rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    have hmark : ∀ x2 : Fin (n - (t.1 + 1)) → Bool,
        markovInputProb κ z0.1 (eSplit.symm (x1, x2)) =
          markovInputProb κ z0.1 x1 * markovInputProb κ (contextNat z0.1 x1 (t.1 + 1)) x2 := by
      intro x2
      have h := markovInputProb_split ht1 κ z0.1 (eSplit.symm (x1, x2))
      have h1 : vecPrefix (eSplit.symm (x1, x2)) ht1 = x1 := congrArg Prod.fst (eSplit.right_inv (x1, x2))
      have h2 : vecSlice (eSplit.symm (x1, x2)) (t.1 + 1) (by omega : t.1 + 1 + (n - (t.1 + 1)) ≤ n) = x2 :=
        congrArg Prod.snd (eSplit.right_inv (x1, x2))
      rw [h1, h2] at h; exact h
    simp_rw [hst, hxt, hmark, hcoin]
    split_ifs with hcond
    · have : ∀ (x2 c2 : Fin (n - (t.1 + 1)) → Bool),
          π.pmf z0 * (markovInputProb κ z0.1 x1 * markovInputProb κ (contextNat z0.1 x1 (t.1 + 1)) x2) *
            ((coinDist (t.1 + 1)).pmf c1 * (coinDist (n - (t.1 + 1))).pmf c2) =
          (π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist (t.1 + 1)).pmf c1) *
            (markovInputProb κ (contextNat z0.1 x1 (t.1 + 1)) x2 * (coinDist (n - (t.1 + 1))).pmf c2) :=
        fun _ _ => by ring
      simp_rw [this, ← Finset.mul_sum, (coinDist (n - (t.1 + 1))).sum_one, mul_one,
        markovInputProb_sum, mul_one]
    · simp
  rw [hstep1]
  let eSnoc : (Fin (t.1 + 1) → Bool) ≃ ((Fin t.1 → Bool) × Bool) :=
    { toFun := fun v => (vecPrefix v (Nat.le_succ t.1), v (Fin.last t.1))
      invFun := fun ⟨v1, b⟩ i => if h : i.1 < t.1 then v1 ⟨i.1, h⟩ else b
      left_inv := fun v => by
        funext i; by_cases h : i.1 < t.1
        · simp [h, vecPrefix]
        · have hi : i = Fin.last t.1 := Fin.ext (by simp [Fin.last]; omega)
          simp [h, hi]
      right_inv := fun ⟨v1, b⟩ => by
        apply Prod.ext
        · funext i; simp [vecPrefix, i.2]
        · simp [Fin.last] }
  have hst_pre : ∀ (s0 : Bool) (x1 c1 : Fin t.1 → Bool) (xt ct : Bool),
      stateAt s0 (eSnoc.symm (x1, xt)) (eSnoc.symm (c1, ct)) (Fin.last t.1).castSucc =
        stateAt s0 x1 c1 (Fin.last t.1) := by
    intro s0 x1 c1 xt ct
    have h : ∀ i : Fin (t.1 + 1),
        stateAt s0 (eSnoc.symm (x1, xt)) (eSnoc.symm (c1, ct)) i.castSucc = stateAt s0 x1 c1 i := by
      intro i; induction i using Fin.induction with
      | zero => rfl
      | succ a iha =>
        have h1 : a.succ.castSucc = a.castSucc.succ := rfl
        rw [h1, stateAt_succ, stateAt_succ, iha]; simp [eSnoc, a.2]
    exact h (Fin.last t.1)
  have hm_snoc : ∀ (c0 : Fin m → Bool) (x1 : Fin t.1 → Bool) (xt : Bool),
      markovInputProb κ c0 (eSnoc.symm (x1, xt)) =
        markovInputProb κ c0 x1 * κ.stepProb (contextNat c0 x1 t.1) xt := by
    intro c0 x1 xt
    have h := markovInputProb_split (Nat.le_succ t.1) κ c0 (eSnoc.symm (x1, xt))
    have h1 : vecPrefix (eSnoc.symm (x1, xt)) (Nat.le_succ t.1) = x1 :=
      congrArg Prod.fst (eSnoc.right_inv (x1, xt))
    rw [h1] at h; rw [h]; congr 1
    unfold markovInputProb
    rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin (t.1 + 1 - t.1))]
    · simp [contextNat, vecSlice, eSnoc]
    · intro a _ ha; exact absurd (Fin.ext (by omega)) ha
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hc_snoc : ∀ (c1 : Fin t.1 → Bool) (ct : Bool),
      (coinDist (t.1 + 1)).pmf (eSnoc.symm (c1, ct)) = (coinDist t.1).pmf c1 * (1 / 2 : ℝ) := by
    intro c1 ct; simp [coinDist_pmf, pow_succ]
  unfold jointMismatchRate
  trans (∑ z : JointState m,
      (∑ z0 : JointState m, ∑ x1 : Fin t.1 → Bool, ∑ c1 : Fin t.1 → Bool,
        if (contextNat z0.1 x1 t.1, stateAt z0.2 x1 c1 (Fin.last t.1)) = z then
          π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist t.1).pmf c1
        else 0) * κ.stepProb z.1 (!z.2))
  · have hL : (∑ z0 : JointState m, ∑ x1 : Fin (t.1 + 1) → Bool, ∑ c1 : Fin (t.1 + 1) → Bool,
        if stateAt z0.2 x1 c1 (Fin.last t.1).castSucc ≠ x1 (Fin.last t.1) then
          π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist (t.1 + 1)).pmf c1
        else 0) =
      ∑ z0 : JointState m, ∑ x1 : Fin t.1 → Bool, ∑ c1 : Fin t.1 → Bool,
        (π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist t.1).pmf c1) *
          κ.stepProb (contextNat z0.1 x1 t.1) (!(stateAt z0.2 x1 c1 (Fin.last t.1))) := by
      refine Finset.sum_congr rfl fun z0 _ => ?_
      rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      simp_rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      simp_rw [hst_pre, hm_snoc, hc_snoc]
      have hlast : ∀ xt, eSnoc.symm (x1, xt) (Fin.last t.1) = xt := fun xt => by simp [eSnoc, Fin.last]
      simp_rw [hlast, Fintype.sum_bool]
      cases stateAt z0.2 x1 c1 (Fin.last t.1) <;> simp <;> ring
    rw [hL]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_eq_single (contextNat z0.1 x1 t.1, stateAt z0.2 x1 c1 (Fin.last t.1))]
    · simp
    · intro z _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [joint_state_marginal_eq_pi κ π hπ t.1 z]

/-- One-step shift invariance: if `π` is stationary, then `jointOutDist κ π (n + 1)`
shifted by 1 has the same law as `jointOutDist κ π n`, and more generally
`H(Y_t | Y_1^{t-1}) ≥ H(Y_N | Y_1^{N-1}, Z_0)` for every `t ≥ N`. -/
lemma jointOutDist_shift_entropy_ge {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m))
    (hπ : IsJointStationary κ π) {N n : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) :
    shannonEntropy (jointOutDist κ π n) ≥
      ((n - N + 1 : ℕ) : ℝ) * birchCondEntropy κ π N hN := by
  classical
  -- Step 1: For any `t` with `N ≤ t ≤ n`, show
  -- `H(Y^t) - H(Y^{t-1}) ≥ H(Y_N | Y_1^{N-1}, Z_0) = birchCondEntropy κ π N hN`.
  -- Indeed, let `k = t - N ≥ 0`. Reveal `Z_k` (the joint state after `k` steps):
  -- by strong subadditivity `H(Y_t | Y_1^{t-1}) ≥ H(Y_t | Y_1^{t-1}, Z_k) = H(Y_t | Y_{k+1}^{t-1}, Z_k)`
  -- (by Markov property: `Y_1^k` is conditionally independent of `(Y_{k+1}^t)` given `Z_k`!),
  -- and by stationarity `Z_k ~ π`, so `(Z_k, Y_{k+1}^t) ≃_d (Z_0, Y_1^N)`!
  -- Hence `H(Y_t | Y_{k+1}^{t-1}, Z_k) = birchCondEntropy κ π N hN`!
  have hstep : ∀ t : ℕ, N ≤ t →
      birchCondEntropy κ π N hN ≤
        shannonEntropy (jointOutDist κ π t) - shannonEntropy (jointOutDist κ π (t - 1)) := by
    intro t ht
    set k := t - N
    have hkt : k + N = t := by omega
    -- Construct the full joint distribution of `(Y_1^k, Z_k, Y_{k+1}^t)` by running `k` steps then `N` steps!
    let Z_k_of : JointState m × (Fin t → Bool) × (Fin t → Bool) → JointState m :=
      fun ⟨z0, x, c⟩ => (contextNat z0.1 x k, stateAt z0.2 x c ⟨k, by omega⟩)
    let P_full : ProbDist ((Fin k → Bool) × (Fin N → Bool) × JointState m) :=
      (let P_ZX : ProbDist (JointState m × (Fin t → Bool)) :=
        { pmf := fun ⟨z, x⟩ => π.pmf z * markovInputProb κ z.1 x
          nonneg := fun ⟨z, x⟩ => mul_nonneg (π.nonneg z) (markovInputProb_nonneg κ z.1 x)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, markovInputProb_sum, mul_one, π.sum_one] }
      (P_ZX.prod (coinDist t)).map (fun zxc =>
        (vecPrefix (trapdoorOut zxc.1.1.2 zxc.1.2 zxc.2) (by omega : k ≤ t),
         vecSlice (trapdoorOut zxc.1.1.2 zxc.1.2 zxc.2) k (by omega : k + N ≤ t),
         Z_k_of (zxc.1.1, zxc.1.2, zxc.2))))
    -- Step 1a: Show `P_full` factors as `P(Y_1^k, Z_k) * P(Y_{k+1}^t | Z_k)` with `Z_k ~ π`!
    -- Even better: `P_full.map (fun p => (p.2.2, p.2.1)) = jointZ0OutDist κ π N`
    -- and `condMutualInfo P_full = 0` (`Y_1^k — Z_k — Y_{k+1}^t`)!
    -- First prove by induction on `k` that the state `Z_k` after `k` steps has marginal `π`,
    -- and `(Y_1^k, Z_k)` is independent of `(X_{k+1}^t, C_{k+1}^t)` given `Z_k`.
    have hfactor : ∀ (y1 : Fin k → Bool) (y2 : Fin N → Bool) (zk : JointState m),
        P_full.pmf (y1, y2, zk) =
          (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) *
          (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf y2) := by
      intro y1 y2 zk
      -- Split `(x, c)` into prefix on `Fin k` and suffix on `Fin N` using `eSplit`
      let eSplit : (Fin t → Bool) ≃ ((Fin k → Bool) × (Fin N → Bool)) :=
        { toFun := fun v => (vecPrefix v (by omega), vecSlice v k (by omega))
          invFun := fun ⟨v1, v2⟩ i => if h : i.1 < k then v1 ⟨i.1, h⟩ else v2 ⟨i.1 - k, by omega⟩
          left_inv := fun v => by
            funext i; by_cases h : i.1 < k
            · simp [h, vecPrefix]
            · simp only [h, ↓reduceDIte, vecSlice]; congr 1; exact Fin.ext (by simp; omega)
          right_inv := fun ⟨v1, v2⟩ => by
            apply Prod.ext
            · funext i; simp [vecPrefix, i.2]
            · funext j; have h : ¬ (k + j.1 < k) := by omega
              simp only [vecSlice, h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp) }
      have hmarkov_split : ∀ (c0 : Fin m → Bool) (x1 : Fin k → Bool) (x2 : Fin N → Bool),
          markovInputProb κ c0 (eSplit.symm (x1, x2)) =
            markovInputProb κ c0 x1 * markovInputProb κ (contextNat c0 x1 k) x2 := by
        intro c0 x1 x2
        have hctx1 : ∀ j : ℕ, j ≤ k →
            contextNat c0 (eSplit.symm (x1, x2)) j = contextNat c0 x1 j := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj
            have hjk : j < k := Nat.lt_of_succ_le hj
            simp only [contextNat, show j < t by omega, hjk, ↓reduceDIte]
            rw [ihj (Nat.le_of_lt hjk)]
            simp [eSplit, hjk]
        have hctx2 : ∀ j : ℕ, j ≤ N →
            contextNat c0 (eSplit.symm (x1, x2)) (k + j) = contextNat (contextNat c0 x1 k) x2 j := by
          intro j
          induction j with
          | zero => intro _; exact hctx1 k le_rfl
          | succ j ihj =>
            intro hj
            have hjN : j < N := Nat.lt_of_succ_le hj
            have hnot : ¬ (k + j < k) := by omega
            rw [show k + (j + 1) = (k + j) + 1 by omega]
            simp only [contextNat, show k + j < t by omega, hjN, ↓reduceDIte]
            rw [ihj (Nat.le_of_lt hjN)]
            simp [eSplit, hnot]
        unfold markovInputProb
        let eFin : Fin k ⊕ Fin N ≃ Fin t :=
          (finSumFinEquiv).trans (finCongr hkt)
        rw [← Fintype.prod_equiv eFin _ _ (fun _ => rfl), Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hi : (eFin (Sum.inl i)).1 = i.1 := rfl
          rw [hi, hctx1 i.1 (Nat.le_of_lt i.2)]
          simp [eSplit, eFin, i.2]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hj : (eFin (Sum.inr j)).1 = k + j.1 := rfl
          have hnot : ¬ (k + j.1 < k) := by omega
          rw [hj, hctx2 j.1 (Nat.le_of_lt j.2)]
          simp [eSplit, eFin, hnot]
      -- Now evaluate `P_full.pmf (y1, y2, zk)` by reindexing `(x, c)` via `eSplit`
      have hq_sum1 : (∑ y2' : Fin N → Bool,
          ∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf y2') = 1 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, (channelOutDist _ _).sum_one, mul_one, markovInputProb_sum]
      -- Compute `P_full.pmf (y1, y2', zk)` for any `y2'` as `A(y1, zk) * B(zk, y2')`
      let A : (Fin k → Bool) → JointState m → ℝ := fun y1' z' =>
        ∑ z0 : JointState m, ∑ x1 : Fin k → Bool, ∑ c1 : Fin k → Bool,
          if trapdoorOut z0.2 x1 c1 = y1' ∧ (contextNat z0.1 x1 k, stateAt z0.2 x1 c1 (Fin.last k)) = z' then
            π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist k).pmf c1
          else 0
      have hP_eq : ∀ y2' : Fin N → Bool,
          P_full.pmf (y1, y2', zk) =
            A y1 zk * (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf y2') := by
        intro y2'
        unfold P_full ProbDist.map ProbDist.prod; dsimp only
        let eAll : ((JointState m × (Fin t → Bool)) × (Fin t → Bool)) ≃
            ((JointState m × (Fin k → Bool) × (Fin k → Bool)) × ((Fin N → Bool) × (Fin N → Bool))) :=
          { toFun := fun ⟨⟨z0, x⟩, c⟩ => ((z0, (eSplit x).1, (eSplit c).1), ((eSplit x).2, (eSplit c).2))
            invFun := fun ⟨⟨z0, x1, c1⟩, ⟨x2, c2⟩⟩ => ((z0, eSplit.symm (x1, x2)), eSplit.symm (c1, c2))
            left_inv := fun ⟨⟨z0, x⟩, c⟩ => by simp
            right_inv := fun ⟨⟨z0, x1, c1⟩, ⟨x2, c2⟩⟩ => by simp }
        rw [← Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have hst1 : ∀ (s0 : Bool) (x1 c1 : Fin k → Bool) (x2 c2 : Fin N → Bool) (j : Fin (k + 1)),
            stateAt s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) ⟨j.1, by omega⟩ = stateAt s0 x1 c1 j := by
          intro s0 x1 c1 x2 c2 j
          induction j using Fin.induction with
          | zero => rfl
          | succ i ihi =>
            have h1 : (⟨i.succ.1, by omega⟩ : Fin (t + 1)) = (⟨i.1, by omega⟩ : Fin t).succ := rfl
            rw [h1, stateAt_succ, stateAt_succ]
            have hcast : (⟨i.1, by omega⟩ : Fin t).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
            rw [hcast, ihi]; simp [eSplit, i.2]
        have hout1 : ∀ (s0 : Bool) (x1 c1 : Fin k → Bool) (x2 c2 : Fin N → Bool),
            vecPrefix (trapdoorOut s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2))) (by omega : k ≤ t) =
              trapdoorOut s0 x1 c1 := by
          intro s0 x1 c1 x2 c2; funext i
          unfold vecPrefix trapdoorOut
          have hcast : (⟨i.1, by omega⟩ : Fin t).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
          rw [hcast, hst1]; simp [eSplit, i.2]
        have hout2 : ∀ (s0 : Bool) (x1 c1 : Fin k → Bool) (x2 c2 : Fin N → Bool),
            vecSlice (trapdoorOut s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2))) k (by omega : k + N ≤ t) =
              trapdoorOut (stateAt s0 x1 c1 (Fin.last k)) x2 c2 := by
          intro s0 x1 c1 x2 c2
          rw [trapdoorOut_slice s0 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) k (by omega : k + N ≤ t)]
          have hlast : (⟨k, by omega⟩ : Fin (t + 1)) = ⟨(Fin.last k).1, by omega⟩ := rfl
          rw [hlast, hst1 s0 x1 c1 x2 c2 (Fin.last k)]
          have hx : vecSlice (eSplit.symm (x1, x2)) k (by omega) = x2 := by
            have := congrArg Prod.snd (eSplit.right_inv (x1, x2)); exact this
          have hc : vecSlice (eSplit.symm (c1, c2)) k (by omega) = c2 := by
            have := congrArg Prod.snd (eSplit.right_inv (c1, c2)); exact this
          rw [hx, hc]
        have hctx_k : ∀ (c0 : Fin m → Bool) (x1 : Fin k → Bool) (x2 : Fin N → Bool),
            contextNat c0 (eSplit.symm (x1, x2)) k = contextNat c0 x1 k := by
          intro c0 x1 x2
          have h : ∀ j : ℕ, j ≤ k → contextNat c0 (eSplit.symm (x1, x2)) j = contextNat c0 x1 j := by
            intro j; induction j with
            | zero => intro _; rfl
            | succ j ihj =>
              intro hj; have hjk : j < k := Nat.lt_of_succ_le hj
              simp only [contextNat, show j < t by omega, hjk, ↓reduceDIte]
              rw [ihj (Nat.le_of_lt hjk)]; simp [eSplit, hjk]
          exact h k le_rfl
        have hcoin : ∀ (c1 : Fin k → Bool) (c2 : Fin N → Bool),
            (coinDist t).pmf (eSplit.symm (c1, c2)) = (coinDist k).pmf c1 * (coinDist N).pmf c2 := by
          intro c1 c2; simp [coinDist_pmf, ← hkt, pow_add]
        unfold A
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z0 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        have hst_last : ∀ (x2 c2 : Fin N → Bool),
            stateAt z0.2 (eSplit.symm (x1, x2)) (eSplit.symm (c1, c2)) ⟨k, by omega⟩ =
              stateAt z0.2 x1 c1 (Fin.last k) := fun x2 c2 => hst1 z0.2 x1 c1 x2 c2 (Fin.last k)
        rw [Fintype.sum_prod_type]
        by_cases h1 : trapdoorOut z0.2 x1 c1 = y1 ∧ (contextNat z0.1 x1 k, stateAt z0.2 x1 c1 (Fin.last k)) = zk
        · rw [if_pos h1]
          have hzk1 : contextNat z0.1 x1 k = zk.1 := congrArg Prod.fst h1.2
          have hzk2 : stateAt z0.2 x1 c1 (Fin.last k) = zk.2 := congrArg Prod.snd h1.2
          unfold channelOutDist ProbDist.map; dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x2 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c2 _ => ?_
          simp only [eAll, Equiv.coe_fn_symm_mk, Z_k_of]
          rw [hout1, hout2, hctx_k, hst_last, hmarkov_split, hcoin, h1.1, h1.2, hzk1, hzk2]
          simp only [Prod.mk.injEq, true_and, and_true]
          split_ifs <;> ring
        · rw [if_neg h1, zero_mul]
          apply Finset.sum_eq_zero; intro x2 _
          apply Finset.sum_eq_zero; intro c2 _
          simp only [eAll, Equiv.coe_fn_symm_mk, Z_k_of]
          rw [hout1, hout2, hctx_k, hst_last]
          have hne : (trapdoorOut z0.2 x1 c1, trapdoorOut (stateAt z0.2 x1 c1 (Fin.last k)) x2 c2,
              (contextNat z0.1 x1 k, stateAt z0.2 x1 c1 (Fin.last k))) ≠ (y1, y2', zk) := by
            intro heq; apply h1
            exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.2) heq⟩
          exact if_neg hne
      rw [hP_eq y2]
      congr 1
      unfold ProbDist.map; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single zk]
        · simp only [↓reduceIte]
          simp_rw [hP_eq, ← Finset.mul_sum, hq_sum1, mul_one]
        · intro zk' _ hne; apply Finset.sum_eq_zero; intro y2' _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y1' _ hne; apply Finset.sum_eq_zero; intro p _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 1b: Marginal of `Z_k` under `P_full` equals `π` by stationarity!
    have hZk_eq_pi : P_full.map (fun p => p.2.2) = π := by
      apply probDist_ext; intro z
      unfold P_full ProbDist.map ProbDist.prod; dsimp only
      rw [← joint_state_marginal_le_eq_pi κ π hπ (by omega : k ≤ t) z]
      trans (∑ p : (JointState m × (Fin t → Bool)) × (Fin t → Bool),
          if Z_k_of (p.1.1, p.1.2, p.2) = z then
            π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist t).pmf p.2
          else 0)
      · trans (∑ p : (JointState m × (Fin t → Bool)) × (Fin t → Bool),
            ∑ a : (Fin k → Bool) × (Fin N → Bool) × JointState m,
              if a.2.2 = z then
                if (vecPrefix (trapdoorOut p.1.1.2 p.1.2 p.2) (by omega),
                    vecSlice (trapdoorOut p.1.1.2 p.1.2 p.2) k (by omega),
                    Z_k_of (p.1.1, p.1.2, p.2)) = a then
                  π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist t).pmf p.2
                else 0
              else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a.2.2 = z
          · simp only [ha, ↓reduceIte]
            refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
          · simp [ha]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (vecPrefix (trapdoorOut p.1.1.2 p.1.2 p.2) (by omega),
              vecSlice (trapdoorOut p.1.1.2 p.1.2 p.2) k (by omega), Z_k_of (p.1.1, p.1.2, p.2))]
          · simp
          · intro a _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    -- Step 1c: From `hfactor` and `hZk_eq_pi`, deduce:
    --   (i) `P_full.map (fun p => (p.2.2, p.2.1)) = jointZ0OutDist κ π N`
    --   (ii) `H(Y_t | Y_1^{t-1}) ≥ H(Y_t | Y_1^{t-1}, Z_k) = H(Y_N | Y_1^{N-1}, Z_0)`!
    have hZ0Y : P_full.map (fun p => (p.2.2, p.2.1)) = jointZ0OutDist κ π N := by
      apply probDist_ext; rintro ⟨zk, y2⟩
      have hL : (P_full.map (fun p => (p.2.2, p.2.1))).pmf (zk, y2) =
          π.pmf zk * (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf y2) := by
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]; dsimp only
        have h1 : ∀ y1 : Fin k → Bool,
            (∑ p2 : (Fin N → Bool) × JointState m,
              if (p2.2, p2.1) = (zk, y2) then P_full.pmf (y1, p2) else 0) =
            P_full.pmf (y1, y2, zk) := by
          intro y1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y2]
          · rw [Finset.sum_eq_single zk]; · simp
            · intro zk' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y2' _ hne; apply Finset.sum_eq_zero; intro zk' _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ y1 : Fin k → Bool, P_full.pmf (y1, y2, zk))
        · refine Finset.sum_congr rfl fun y1 _ => ?_
          rw [← h1 y1]
          refine Finset.sum_congr rfl fun p2 _ => by split_ifs <;> rfl
        simp_rw [hfactor]
        rw [← Finset.sum_mul]
        congr 1
        rw [← hZk_eq_pi]
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
        · refine Finset.sum_congr rfl fun x _ => by simp only [Prod.mk.injEq, true_and]; split_ifs <;> rfl
        · intro y1' _ hne; apply Finset.sum_eq_zero; intro p _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (jointZ0OutDist κ π N).pmf (zk, y2) =
          π.pmf zk * (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf y2) := by
        unfold jointZ0OutDist jointRunDist channelOutDist ProbDist.map ProbDist.prod; dsimp only
        trans (∑ p : (JointState m × (Fin N → Bool)) × (Fin N → Bool),
            if p.1.1 = zk ∧ trapdoorOut p.1.1.2 p.1.2 p.2 = y2 then
              π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist N).pmf p.2
            else 0)
        · trans (∑ p : (JointState m × (Fin N → Bool)) × (Fin N → Bool),
              ∑ a : JointState m × (Fin N → Bool) × (Fin N → Bool),
                if (a.1, a.2.2) = (zk, y2) then
                  if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                    π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist N).pmf p.2
                  else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : (a.1, a.2.2) = (zk, y2)
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
            · simp [ha]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
            · simp [Prod.mk.injEq]
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single zk]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x2 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c2 _ => by simp; split_ifs <;> ring
          · intro z' _ hne; apply Finset.sum_eq_zero; intro x2 _; apply Finset.sum_eq_zero; intro c2 _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
    -- Now apply strong subadditivity + conditional independence `Y_1^k ⊥ Y_{k+1}^t | Z_k`:
    -- Let `P_tri : ProbDist ((Fin k → Bool) × Bool × ((Fin (N - 1) → Bool) × JointState m))`
    -- represent `(Y_1^k, Y_t, (Y_{k+1}^{t-1}, Z_k))`.
    -- `condMutualInfo P_tri = 0` because `P_full` factors over `Z_k`!
    -- Therefore `H(Y_t | Y_1^{t-1}, Z_k) = H(Y_t | Y_{k+1}^{t-1}, Z_k) = birchCondEntropy κ π N hN`!
    -- And by strong subadditivity `H(Y_t | Y_1^{t-1}) ≥ H(Y_t | Y_1^{t-1}, Z_k)`!
    let P_3 : ProbDist (Bool × JointState m × (Fin (t - 1) → Bool)) :=
      P_full.map (fun p =>
        (p.2.1 ⟨N - 1, by omega⟩,
         p.2.2,
         fun i : Fin (t - 1) =>
           if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2.1 ⟨i.1 - k, by omega⟩))
    -- `condMutualInfo P_3 ≥ 0` gives `H(Y_t | Y_1^{t-1}) ≥ H(Y_t | Y_1^{t-1}, Z_k)`!
    have hSSA := condMutualInfo_nonneg P_3
    -- `P_full` conditional independence gives `H(Y_1^k, Y_{k+1}^t, Z_k) - H(Y_1^k, Y_{k+1}^{t-1}, Z_k) = H(Y_{k+1}^t, Z_k) - H(Y_{k+1}^{t-1}, Z_k)`!
    have hCI_full : condMutualInfo P_full = 0 := by
      rw [condMutualInfo_eq_zero_iff]
      apply probDist_ext; rintro ⟨y1, y2, zk⟩
      have h23 : (P_full.map (fun p => (p.2.1, p.2.2))).pmf (y2, zk) =
          (P_full.map (fun p => p.2.2)).pmf zk *
            (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf y2) := by
        rw [hZk_eq_pi]
        have hswap : (P_full.map (fun p => (p.2.1, p.2.2))).pmf (y2, zk) =
            (P_full.map (fun p => (p.2.2, p.2.1))).pmf (zk, y2) := by
          unfold ProbDist.map; dsimp only
          refine Finset.sum_congr rfl fun p _ => by
            by_cases h : (p.2.1, p.2.2) = (y2, zk)
            · have h' : (p.2.2, p.2.1) = (zk, y2) := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              simp [h, h']
            · have h' : (p.2.2, p.2.1) ≠ (zk, y2) := fun heq => h (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
              simp [h, h']
        rw [hswap, hZ0Y]
        unfold jointZ0OutDist jointRunDist channelOutDist ProbDist.map ProbDist.prod; dsimp only
        trans (∑ p : (JointState m × (Fin N → Bool)) × (Fin N → Bool),
            if p.1.1 = zk ∧ trapdoorOut p.1.1.2 p.1.2 p.2 = y2 then
              π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist N).pmf p.2
            else 0)
        · trans (∑ p : (JointState m × (Fin N → Bool)) × (Fin N → Bool),
              ∑ a : JointState m × (Fin N → Bool) × (Fin N → Bool),
                if (a.1, a.2.2) = (zk, y2) then
                  if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                    π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist N).pmf p.2
                  else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : (a.1, a.2.2) = (zk, y2)
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
            · simp [ha]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
            · simp [Prod.mk.injEq]
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single zk]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x2 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c2 _ => by simp; split_ifs <;> ring
          · intro z' _ hne; apply Finset.sum_eq_zero; intro x2 _; apply Finset.sum_eq_zero; intro c2 _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      unfold condIndepDist; dsimp only
      by_cases hZ0 : (P_full.map (fun p => p.2.2)).pmf zk = 0
      · rw [if_pos hZ0]
        have h13_zero : (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) = 0 := by
          have hle : (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) ≤ (P_full.map (fun p => p.2.2)).pmf zk := by
            unfold ProbDist.map; dsimp only
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases h : (p.1, p.2.2) = (y1, zk)
            · have hx : p.1 = y1 := congrArg Prod.fst h
              have hz : p.2.2 = zk := congrArg Prod.snd h
              simp [hx, hz]
            · simp only [h, ↓reduceIte]; split_ifs; exact P_full.nonneg p; exact le_rfl
          exact le_antisymm (hZ0 ▸ hle) ((P_full.map _).nonneg _)
        rw [hfactor, h13_zero, zero_mul]
      · rw [if_neg hZ0, hfactor, h23]
        field_simp [hZ0]
    -- Similarly `Y_1^k ⊥ Y_{k+1}^{t-1} | Z_k`!
    let P_init : ProbDist ((Fin k → Bool) × (Fin (N - 1) → Bool) × JointState m) :=
      P_full.map (fun p => (p.1, vecInit p.2.1, p.2.2))
    have hCI_init : condMutualInfo P_init = 0 := by
      rw [condMutualInfo_eq_zero_iff]
      apply probDist_ext; rintro ⟨y1, y2', zk⟩
      have hP_init : P_init.pmf (y1, y2', zk) =
          (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) *
            ((∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf (vecSnoc hN y2' false)) +
             (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf (vecSnoc hN y2' true))) := by
        let e : (Fin (N - 1) → Bool) × Bool ≃ (Fin N → Bool) :=
          { toFun := fun p => vecSnoc hN p.1 p.2
            invFun := fun y => (vecInit y, y ⟨N - 1, by omega⟩)
            left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hN a b) (vecSnoc_last hN a b)
            right_inv := fun y => vecSnoc_init hN y }
        conv_lhs => unfold P_init ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
        · rw [Fintype.sum_prod_type, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
          rw [Finset.sum_eq_single y2']
          · simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc]
            rw [Finset.sum_eq_single zk]
            · rw [Finset.sum_eq_single zk]
              · simp only [↓reduceIte]
                rw [hfactor y1 (vecSnoc hN y2' true) zk, hfactor y1 (vecSnoc hN y2' false) zk]; ring
              · intro zk' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro zk' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y2'' _ hne; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro zk' _
            simp [e, vecInit_snoc, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y1' _ hne; apply Finset.sum_eq_zero; intro p _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h13 : (P_init.map (fun p => (p.1, p.2.2))).pmf (y1, zk) =
          (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) := by
        rw [map_comp_eq]; rfl
      have hZ : (P_init.map (fun p => p.2.2)).pmf zk = (P_full.map (fun p => p.2.2)).pmf zk := by
        rw [map_comp_eq]; rfl
      have h23 : (P_init.map (fun p => (p.2.1, p.2.2))).pmf (y2', zk) =
          (P_full.map (fun p => p.2.2)).pmf zk *
            ((∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf (vecSnoc hN y2' false)) +
             (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf (vecSnoc hN y2' true))) := by
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]; dsimp only
        have h1 : ∀ y1' : Fin k → Bool,
            (∑ p2 : (Fin (N - 1) → Bool) × JointState m,
              if (p2.1, p2.2) = (y2', zk) then P_init.pmf (y1', p2) else 0) =
            P_init.pmf (y1', y2', zk) := by
          intro y1'
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y2']
          · rw [Finset.sum_eq_single zk]; · simp
            · intro zk' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y2'' _ hne; apply Finset.sum_eq_zero; intro zk' _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ y1' : Fin k → Bool, P_init.pmf (y1', y2', zk))
        · refine Finset.sum_congr rfl fun y1' _ => ?_
          rw [← h1 y1']
          refine Finset.sum_congr rfl fun p2 _ => by split_ifs <;> rfl
        have hPi : ∀ y1' : Fin k → Bool, P_init.pmf (y1', y2', zk) =
            (P_full.map (fun p => (p.1, p.2.2))).pmf (y1', zk) *
              ((∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf (vecSnoc hN y2' false)) +
               (∑ x2 : Fin N → Bool, markovInputProb κ zk.1 x2 * (channelOutDist zk.2 x2).pmf (vecSnoc hN y2' true))) := by
          intro y1'
          let e : (Fin (N - 1) → Bool) × Bool ≃ (Fin N → Bool) :=
            { toFun := fun p => vecSnoc hN p.1 p.2
              invFun := fun y => (vecInit y, y ⟨N - 1, by omega⟩)
              left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc hN a b) (vecSnoc_last hN a b)
              right_inv := fun y => vecSnoc_init hN y }
          conv_lhs => unfold P_init ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y1']
          · rw [Fintype.sum_prod_type, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
            rw [Finset.sum_eq_single y2']
            · simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, vecInit_snoc]
              rw [Finset.sum_eq_single zk]
              · rw [Finset.sum_eq_single zk]
                · simp only [↓reduceIte]
                  rw [hfactor y1' (vecSnoc hN y2' true) zk, hfactor y1' (vecSnoc hN y2' false) zk]; ring
                · intro zk' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro zk' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y2'' _ hne; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro zk' _
              simp [e, vecInit_snoc, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y1'' _ hne; apply Finset.sum_eq_zero; intro p _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hPi, ← Finset.sum_mul]
        congr 1
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y1' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y1']
        · refine Finset.sum_congr rfl fun x _ => by simp only [Prod.mk.injEq, true_and]; split_ifs <;> rfl
        · intro y1'' _ hne; apply Finset.sum_eq_zero; intro p _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold condIndepDist; dsimp only
      rw [h13, hZ, h23]
      by_cases hZ0 : (P_full.map (fun p => p.2.2)).pmf zk = 0
      · rw [if_pos hZ0]
        have h13_zero : (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) = 0 := by
          have hle : (P_full.map (fun p => (p.1, p.2.2))).pmf (y1, zk) ≤ (P_full.map (fun p => p.2.2)).pmf zk := by
            unfold ProbDist.map; dsimp only
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases h : (p.1, p.2.2) = (y1, zk)
            · have hx : p.1 = y1 := congrArg Prod.fst h
              have hz : p.2.2 = zk := congrArg Prod.snd h
              simp [hx, hz]
            · simp only [h, ↓reduceIte]; split_ifs; exact P_full.nonneg p; exact le_rfl
          exact le_antisymm (hZ0 ▸ hle) ((P_full.map _).nonneg _)
        rw [hP_init, h13_zero, zero_mul]
      · rw [if_neg hZ0, hP_init]
        field_simp [hZ0]
    -- Identify the entropies in `hSSA`, `hCI_full`, `hCI_init` and combine!
    unfold condMutualInfo at hSSA hCI_full hCI_init
    -- Match each entropy by simple bijections:
    have hE_P3 : shannonEntropy P_3 = shannonEntropy P_full := by
      let e : ((Fin k → Bool) × (Fin N → Bool) × JointState m) ≃
          (Bool × JointState m × (Fin (t - 1) → Bool)) :=
        { toFun := fun p => (p.2.1 ⟨N - 1, by omega⟩, p.2.2,
            fun i : Fin (t - 1) => if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2.1 ⟨i.1 - k, by omega⟩)
          invFun := fun ⟨b, z, v⟩ => (fun i => v ⟨i.1, by omega⟩,
            fun j => if h : j.1 < N - 1 then v ⟨k + j.1, by omega⟩ else b, z)
          left_inv := fun ⟨y1, y2, z⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · funext i; simp [i.2]
            · funext j; by_cases h : j.1 < N - 1
              · have h1 : ¬ (k + j.1 < k) := by omega
                simp only [h, h1, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
              · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
          right_inv := fun ⟨b, z, v⟩ => by
            refine Prod.ext ?_ (Prod.ext rfl ?_)
            · have h : ¬ (N - 1 < N - 1) := lt_irrefl _
              simp [h]
            · funext i; by_cases h1 : i.1 < k
              · simp [h1]
              · have h2 : i.1 - k < N - 1 := by omega
                simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega) }
      exact shannonEntropy_map_equiv e P_full
    have hE_P3_yz : shannonEntropy (P_3.map (fun q => (q.2.1, q.2.2))) = shannonEntropy P_init := by
      let e : ((Fin k → Bool) × (Fin (N - 1) → Bool) × JointState m) ≃
          (JointState m × (Fin (t - 1) → Bool)) :=
        { toFun := fun ⟨y1, y2', z⟩ => (z, fun i => if h : i.1 < k then y1 ⟨i.1, h⟩ else y2' ⟨i.1 - k, by omega⟩)
          invFun := fun ⟨z, v⟩ => (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨k + j.1, by omega⟩, z)
          left_inv := fun ⟨y1, y2', z⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · funext i; simp [i.2]
            · funext j; have h : ¬ (k + j.1 < k) := by omega
              simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
          right_inv := fun ⟨z, v⟩ => by
            refine Prod.ext rfl ?_
            funext i; by_cases h : i.1 < k
            · simp [h]
            · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega) }
      rw [← shannonEntropy_map_equiv e P_init]
      congr 1; change (P_full.map _).map _ = (P_full.map _).map _
      rw [map_comp_eq P_full, map_comp_eq P_full]
      refine congrArg (fun f => P_full.map f) ?_
      funext ⟨y1, y2, z⟩; refine Prod.ext rfl ?_
      funext i; by_cases h : i.1 < k <;> simp [e, vecInit, h]
    have hE_P3_xz : shannonEntropy (P_3.map (fun q => (q.1, q.2.2))) = shannonEntropy (jointOutDist κ π t) := by
      let e : (Bool × (Fin (t - 1) → Bool)) ≃ (Fin t → Bool) :=
        { toFun := fun ⟨b, v⟩ => vecSnoc (by omega : 1 ≤ t) v b
          invFun := fun y => (y ⟨t - 1, by omega⟩, vecInit y)
          left_inv := fun ⟨b, v⟩ => Prod.ext (vecSnoc_last (by omega : 1 ≤ t) v b) (vecInit_snoc (by omega : 1 ≤ t) v b)
          right_inv := fun y => vecSnoc_init (by omega : 1 ≤ t) y }
      rw [← shannonEntropy_map_equiv e]
      congr 1; unfold P_3 P_full jointOutDist jointRunDist
      rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]
      congr 1; funext zxc; funext i
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, vecSnoc, vecPrefix, vecSlice]
      by_cases h1 : i.1 < t - 1
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : i.1 < k
        · simp [h2]
        · simp only [h2, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      · simp only [h1, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
    have hE_P3_z : shannonEntropy (P_3.map (fun q => q.2.2)) = shannonEntropy (jointOutDist κ π (t - 1)) := by
      -- Notice `jointOutDist κ π t` restricted to `Fin (t - 1)` equals `jointOutDist κ π (t - 1)`!
      have hmarg : (jointOutDist κ π t).map vecInit = jointOutDist κ π (t - 1) := by
        apply probDist_ext; intro y'
        -- Sum over the last input bit `x_{t-1}` and last coin `c_{t-1}` gives 1!
        let e : (Fin (t - 1) → Bool) × Bool ≃ (Fin t → Bool) :=
          { toFun := fun p => vecSnoc (by omega : 1 ≤ t) p.1 p.2
            invFun := fun v => (vecInit v, v ⟨t - 1, by omega⟩)
            left_inv := fun ⟨a, b⟩ => Prod.ext (vecInit_snoc (by omega : 1 ≤ t) a b) (vecSnoc_last (by omega : 1 ≤ t) a b)
            right_inv := fun v => vecSnoc_init (by omega : 1 ≤ t) v }
        have hL : ((jointOutDist κ π t).map vecInit).pmf y' =
            ∑ z0 : JointState m, ∑ x : Fin t → Bool, ∑ c : Fin t → Bool,
              if vecInit (trapdoorOut z0.2 x c) = y' then
                π.pmf z0 * markovInputProb κ z0.1 x * (coinDist t).pmf c
              else 0 := by
          unfold jointOutDist jointRunDist ProbDist.map ProbDist.prod; dsimp only
          trans (∑ p : (JointState m × (Fin t → Bool)) × (Fin t → Bool),
              if vecInit (trapdoorOut p.1.1.2 p.1.2 p.2) = y' then
                π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist t).pmf p.2
              else 0)
          · trans (∑ p : (JointState m × (Fin t → Bool)) × (Fin t → Bool),
                ∑ y : Fin t → Bool, if vecInit y = y' then
                  ∑ a : JointState m × (Fin t → Bool) × (Fin t → Bool),
                    if a.2.2 = y then
                      if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                        π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist t).pmf p.2
                      else 0
                    else 0
                else 0)
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : vecInit y = y'
              · simp only [hy, ↓reduceIte]
                trans (∑ p : (JointState m × (Fin t → Bool)) × (Fin t → Bool),
                    ∑ a : JointState m × (Fin t → Bool) × (Fin t → Bool),
                      if a.2.2 = y then
                        if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                          π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist t).pmf p.2
                        else 0
                      else 0)
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  by_cases ha : a.2.2 = y
                  · simp only [ha, ↓reduceIte]
                    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
                  · simp [ha]
                · rfl
              · simp [hy]
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_eq_single (trapdoorOut p.1.1.2 p.1.2 p.2)]
              · by_cases hy : vecInit (trapdoorOut p.1.1.2 p.1.2 p.2) = y'
                · simp only [hy, ↓reduceIte]
                  rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
                  · simp
                  · intro a _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · simp [hy]
              · intro y _ hne
                by_cases hy : vecInit y = y'
                · simp only [hy, ↓reduceIte]
                  apply Finset.sum_eq_zero; intro a _
                  by_cases ha : a.2.2 = y
                  · have hne2 : (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) ≠ a := by
                      intro heq; apply hne; rw [← ha, ← heq]
                    simp [ha, hne2]
                  · simp [ha]
                · simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hR : (jointOutDist κ π (t - 1)).pmf y' =
            ∑ z0 : JointState m, ∑ x1 : Fin (t - 1) → Bool, ∑ c1 : Fin (t - 1) → Bool,
              if trapdoorOut z0.2 x1 c1 = y' then
                π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist (t - 1)).pmf c1
              else 0 := by
          unfold jointOutDist jointRunDist ProbDist.map ProbDist.prod; dsimp only
          trans (∑ p : (JointState m × (Fin (t - 1) → Bool)) × (Fin (t - 1) → Bool),
              if trapdoorOut p.1.1.2 p.1.2 p.2 = y' then
                π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist (t - 1)).pmf p.2
              else 0)
          · trans (∑ p : (JointState m × (Fin (t - 1) → Bool)) × (Fin (t - 1) → Bool),
                ∑ a : JointState m × (Fin (t - 1) → Bool) × (Fin (t - 1) → Bool),
                  if a.2.2 = y' then
                    if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                      π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist (t - 1)).pmf p.2
                    else 0
                  else 0)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a.2.2 = y'
              · simp only [ha, ↓reduceIte]
                refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
              · simp [ha]
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
              · simp
              · intro a _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [hL, hR]
        refine Finset.sum_congr rfl fun z0 _ => ?_
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        have hmark : ∀ xb : Bool,
            markovInputProb κ z0.1 (vecSnoc (by omega : 1 ≤ t) x1 xb) =
              markovInputProb κ z0.1 x1 * κ.stepProb (contextNat z0.1 x1 (t - 1)) xb := by
          intro xb
          have hctx : ∀ r : ℕ, r ≤ t - 1 →
              contextNat z0.1 (vecSnoc (by omega : 1 ≤ t) x1 xb) r = contextNat z0.1 x1 r := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr =>
              intro hr; have hrt : r < t - 1 := Nat.lt_of_succ_le hr
              simp only [contextNat, show r < t by omega, hrt, ↓reduceDIte]
              rw [ihr (Nat.le_of_lt hrt)]; simp [vecSnoc, hrt]
          unfold markovInputProb
          let eF : Fin (t - 1) ⊕ Unit ≃ Fin t :=
            { toFun := fun s => match s with
                | Sum.inl i => ⟨i.1, by omega⟩
                | Sum.inr () => ⟨t - 1, by omega⟩
              invFun := fun i => if h : i.1 < t - 1 then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
              left_inv := fun s => by rcases s with i | ⟨⟩; simp [i.2]; simp
              right_inv := fun i => by by_cases h : i.1 < t - 1; simp [h]; simp [h]; exact Fin.ext (by simp; omega) }
          rw [← Fintype.prod_equiv eF _ _ (fun _ => rfl), Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            change κ.stepProb (contextNat z0.1 (vecSnoc (by omega : 1 ≤ t) x1 xb) i.1)
              (vecSnoc (by omega : 1 ≤ t) x1 xb ⟨i.1, _⟩) = _
            rw [hctx i.1 (Nat.le_of_lt i.2)]; simp [vecSnoc, i.2]
          · rw [Fintype.prod_unique]
            change κ.stepProb (contextNat z0.1 (vecSnoc (by omega : 1 ≤ t) x1 xb) (t - 1))
              (vecSnoc (by omega : 1 ≤ t) x1 xb ⟨t - 1, _⟩) = _
            rw [hctx (t - 1) le_rfl, vecSnoc_last]
        have hout_init : ∀ (xb : Bool) (c1 : Fin (t - 1) → Bool) (cb : Bool),
            vecInit (trapdoorOut z0.2 (vecSnoc (by omega : 1 ≤ t) x1 xb) (vecSnoc (by omega : 1 ≤ t) c1 cb)) =
              trapdoorOut z0.2 x1 c1 := by
          intro xb c1 cb
          have hst : ∀ r : Fin (t - 1 + 1),
              stateAt z0.2 (vecSnoc (by omega : 1 ≤ t) x1 xb) (vecSnoc (by omega : 1 ≤ t) c1 cb) ⟨r.1, by omega⟩ =
                stateAt z0.2 x1 c1 r := by
            intro r; induction r using Fin.induction with
            | zero => simp [stateAt_zero]
            | succ i ihi =>
              have h1 : (⟨i.succ.1, by omega⟩ : Fin (t + 1)) = (⟨i.1, by omega⟩ : Fin t).succ := rfl
              rw [h1, stateAt_succ, stateAt_succ]
              have hcast : (⟨i.1, by omega⟩ : Fin t).castSucc = ⟨i.castSucc.1, by omega⟩ := rfl
              rw [hcast, ihi]
              simp [vecSnoc, i.2]
          funext i; unfold vecInit trapdoorOut
          have hcast : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le t 1)⟩ : Fin t).castSucc =
              ⟨i.castSucc.1, by omega⟩ := rfl
          rw [hcast, hst i.castSucc]; simp [vecSnoc, i.2]
        have hcoin_snoc : ∀ (c1 : Fin (t - 1) → Bool) (cb : Bool),
            (coinDist t).pmf (vecSnoc (by omega : 1 ≤ t) c1 cb) = (coinDist (t - 1)).pmf c1 * (1 / 2 : ℝ) := by
          intro c1 cb; simp only [coinDist_pmf]
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        conv_lhs =>
          arg 2; ext xb
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp only [e, Equiv.coe_fn_mk]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        have hterm : ∀ xb : Bool,
            ∑ cb : Bool,
              (if vecInit (trapdoorOut z0.2 (vecSnoc (by omega : 1 ≤ t) x1 xb) (vecSnoc (by omega : 1 ≤ t) c1 cb)) = y' then
                π.pmf z0 * markovInputProb κ z0.1 (vecSnoc (by omega : 1 ≤ t) x1 xb) *
                  (coinDist t).pmf (vecSnoc (by omega : 1 ≤ t) c1 cb)
              else 0) =
            if trapdoorOut z0.2 x1 c1 = y' then
              (π.pmf z0 * markovInputProb κ z0.1 x1 * (coinDist (t - 1)).pmf c1) *
                κ.stepProb (contextNat z0.1 x1 (t - 1)) xb
            else 0 := by
          intro xb
          simp_rw [hout_init, hmark, hcoin_snoc, Fintype.sum_bool]
          split_ifs <;> ring
        simp_rw [hterm]
        by_cases hy : trapdoorOut z0.2 x1 c1 = y'
        · simp only [hy, ↓reduceIte, ← Finset.mul_sum, κ.stepProb_sum, mul_one]
        · simp [hy]
      rw [← hmarg]
      congr 1; unfold P_3 P_full jointOutDist jointRunDist
      rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]
      congr 1; funext zxc; funext i
      simp only [Function.comp_apply, vecInit, vecPrefix, vecSlice]
      by_cases h : i.1 < k
      · simp [h]
      · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
    -- Also match `P_full` and `P_init` marginals in `hCI_full`, `hCI_init`:
    have hE_13 : shannonEntropy (P_full.map (fun p => (p.1, p.2.2))) =
        shannonEntropy (P_init.map (fun p => (p.1, p.2.2))) := by
      congr 1; symm; exact map_comp_eq P_full _ _
    have hE_3 : shannonEntropy (P_full.map (fun p => p.2.2)) =
        shannonEntropy (P_init.map (fun p => p.2.2)) := by
      congr 1; symm; exact map_comp_eq P_full _ _
    have hE_23_full : shannonEntropy (P_full.map (fun p => (p.2.1, p.2.2))) =
        shannonEntropy (jointZ0OutDist κ π N) := by
      rw [← hZ0Y, ← shannonEntropy_swap]
      congr 1; exact map_comp_eq P_full _ _
    have hE_23_init : shannonEntropy (P_init.map (fun p => (p.2.1, p.2.2))) =
        shannonEntropy ((jointZ0OutDist κ π N).map (fun zy => (zy.1, vecInit zy.2))) := by
      rw [← hZ0Y, ← shannonEntropy_swap]
      congr 1
      change ((P_full.map _).map _).map _ = (P_full.map _).map _
      rw [map_comp_eq P_full, map_comp_eq P_full, map_comp_eq P_full]
      rfl
    dsimp only at hSSA hCI_full hCI_init
    rw [hE_P3, hE_P3_yz, hE_P3_xz, hE_P3_z] at hSSA
    rw [hE_23_full] at hCI_full
    rw [hE_23_init, ← hE_13, ← hE_3] at hCI_init
    unfold birchCondEntropy
    linarith
  -- Step 2: Telescope `hstep` from `N` to `n`
  have htel : ∀ d : ℕ,
      (d : ℝ) * birchCondEntropy κ π N hN ≤ shannonEntropy (jointOutDist κ π (N - 1 + d)) := by
    intro d
    induction d with
    | zero =>
      simp [shannonEntropy_nonneg]
    | succ d ih =>
      have h1 := hstep (N + d) (by omega)
      have h2 : N - 1 + (d + 1) = N + d := by omega
      have h3 : N + d - 1 = N - 1 + d := by omega
      rw [h2]
      rw [h3] at h1
      push_cast; linarith
  have hfull := htel (n - N + 1)
  have hlen : N - 1 + (n - N + 1) = n := by omega
  rw [hlen] at hfull
  exact hfull

/-- **Lemma 11 (Birch-type lower bound, `lem:birch`):**
For every `N ≥ 1`, `C_TD ≥ H(Y_N | Y_1^{N-1}, Z_0) - μ`. -/
theorem lemma_birch_lower_bound {m : ℕ} (κ : MarkovKernel m) (π : ProbDist (JointState m))
    (hπ : IsJointStationary κ π) (N : ℕ) (hN : 1 ≤ N) :
    birchCondEntropy κ π N hN - jointMismatchRate κ π ≤ C_TD := by
  classical
  -- For every `n ≥ N`, apply `lemma_joining_F_upper` to the `(S_0, X^n)` marginal `ν_n` of `jointRunDist κ π n`!
  have hbound : ∀ n : ℕ, N ≤ n →
      (((n - N + 1 : ℕ) : ℝ) / (n : ℝ)) * birchCondEntropy κ π N hN -
        jointMismatchRate κ π ≤ C_TD + 5 / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let ν : ProbDist (Bool × (Fin n → Bool)) :=
      (jointRunDist κ π n).map (fun t => (t.1.2, t.2.1))
    -- 1. `Q_nu ν = jointOutDist κ π n`
    have hQ : Q_nu ν = jointOutDist κ π n := by
      apply probDist_ext; intro y
      -- Both sides sum `π(z0) * markovInputProb κ z0.1 x * coinDist(c)` over `(z0, x, c)` with `trapdoorOut z0.2 x c = y`
      have hν_pmf : ∀ (s : Bool) (x : Fin n → Bool),
          ν.pmf (s, x) = ∑ c0 : Fin m → Bool, π.pmf (c0, s) * markovInputProb κ c0 x := by
        intro s x
        unfold ν jointRunDist ProbDist.map ProbDist.prod; dsimp only
        trans (∑ p : (JointState m × (Fin n → Bool)) × (Fin n → Bool),
            if p.1.1.2 = s ∧ p.1.2 = x then
              π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist n).pmf p.2
            else 0)
        · trans (∑ p : (JointState m × (Fin n → Bool)) × (Fin n → Bool),
              ∑ a : JointState m × (Fin n → Bool) × (Fin n → Bool),
                if (a.1.2, a.2.1) = (s, x) then
                  if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                    π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist n).pmf p.2
                  else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : (a.1.2, a.2.1) = (s, x)
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
            · simp [ha]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
            · simp [Prod.mk.injEq]
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, and_self, ← Finset.mul_sum, (coinDist n).sum_one, mul_one]
            · intro x' _ hne; apply Finset.sum_eq_zero; intro c _; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro s' _ hne; apply Finset.sum_eq_zero; intro x' _; apply Finset.sum_eq_zero; intro c _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hL : (Q_nu ν).pmf y =
          ∑ z0 : JointState m, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
            if trapdoorOut z0.2 x c = y then
              π.pmf z0 * markovInputProb κ z0.1 x * (coinDist n).pmf c
            else 0 := by
        unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
        trans (∑ p : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if trapdoorOut p.1.1 p.1.2 p.2 = y then ν.pmf p.1 * (coinDist n).pmf p.2 else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p.1]; · simp
          · intro bx _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [hν_pmf, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hy : trapdoorOut s x c = y
          · simp only [hy, ↓reduceIte, Finset.sum_mul]
          · simp [hy]
      have hR : (jointOutDist κ π n).pmf y =
          ∑ z0 : JointState m, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
            if trapdoorOut z0.2 x c = y then
              π.pmf z0 * markovInputProb κ z0.1 x * (coinDist n).pmf c
            else 0 := by
        unfold jointOutDist jointRunDist ProbDist.map ProbDist.prod; dsimp only
        trans (∑ p : (JointState m × (Fin n → Bool)) × (Fin n → Bool),
            if trapdoorOut p.1.1.2 p.1.2 p.2 = y then
              π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist n).pmf p.2
            else 0)
        · trans (∑ p : (JointState m × (Fin n → Bool)) × (Fin n → Bool),
              ∑ a : JointState m × (Fin n → Bool) × (Fin n → Bool),
                if a.2.2 = y then
                  if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                    π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist n).pmf p.2
                  else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a.2.2 = y
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
            · simp [ha]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
            · simp
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hL, hR]
    -- 2. `d_nu ν = n * jointMismatchRate κ π` by stationarity of `Z_t`!
    have hd : d_nu ν = (n : ℝ) * jointMismatchRate κ π := by
      -- For each `t : Fin n`, `Pr(S_t ≠ X_t) = jointMismatchRate κ π` because `Z_t ~ π` and `X_t ~ κ(Γ_t)`!
      have hν_pmf : ∀ (s : Bool) (x : Fin n → Bool),
          ν.pmf (s, x) = ∑ c0 : Fin m → Bool, π.pmf (c0, s) * markovInputProb κ c0 x := by
        intro s x
        unfold ν jointRunDist ProbDist.map ProbDist.prod; dsimp only
        trans (∑ p : (JointState m × (Fin n → Bool)) × (Fin n → Bool),
            if p.1.1.2 = s ∧ p.1.2 = x then
              π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist n).pmf p.2
            else 0)
        · trans (∑ p : (JointState m × (Fin n → Bool)) × (Fin n → Bool),
              ∑ a : JointState m × (Fin n → Bool) × (Fin n → Bool),
                if (a.1.2, a.2.1) = (s, x) then
                  if (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2) = a then
                    π.pmf p.1.1 * markovInputProb κ p.1.1.1 p.1.2 * (coinDist n).pmf p.2
                  else 0
                else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : (a.1.2, a.2.1) = (s, x)
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
            · simp [ha]
          · refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (p.1.1, p.1.2, trapdoorOut p.1.1.2 p.1.2 p.2)]
            · simp [Prod.mk.injEq]
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, and_self, ← Finset.mul_sum, (coinDist n).sum_one, mul_one]
            · intro x' _ hne; apply Finset.sum_eq_zero; intro c _; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro s' _ hne; apply Finset.sum_eq_zero; intro x' _; apply Finset.sum_eq_zero; intro c _; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      unfold d_nu
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_t : ∀ t : Fin n,
          (∑ bx : Bool × (Fin n → Bool), ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) =
            jointMismatchRate κ π := by
        intro t
        simp_rw [← mismatch_prob_eq_abs_sub_belief]
        -- Rewrite in terms of `(z0, x, c)`
        have hrew : (∑ bx : Bool × (Fin n → Bool), ν.pmf bx *
              ∑ c : Fin n → Bool, if stateAt bx.1 bx.2 c t.castSucc ≠ bx.2 t then (coinDist n).pmf c else 0) =
            ∑ z0 : JointState m, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
              if stateAt z0.2 x c t.castSucc ≠ x t then
                π.pmf z0 * markovInputProb κ z0.1 x * (coinDist n).pmf c
              else 0 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hν_pmf, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        rw [hrew]
        exact joint_mismatch_at_eq κ π hπ t
      simp_rw [hper_t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hF := lemma_joining_F_upper hn1 ν
    have hH := jointOutDist_shift_entropy_ge κ π hπ hN hn
    unfold F_block at hF
    rw [hQ, hd] at hF
    have h1 : ((n - N + 1 : ℕ) : ℝ) * birchCondEntropy κ π N hN - (n : ℝ) * jointMismatchRate κ π ≤
        (n : ℝ) * C_TD + 5 := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hnr)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnr
    calc (((n - N + 1 : ℕ) : ℝ) / (n : ℝ)) * birchCondEntropy κ π N hN - jointMismatchRate κ π
        = (((n - N + 1 : ℕ) : ℝ) * birchCondEntropy κ π N hN - (n : ℝ) * jointMismatchRate κ π) / (n : ℝ) := by
          field_simp [hne]
      _ ≤ ((n : ℝ) * C_TD + 5) / (n : ℝ) := hdiv
      _ = C_TD + 5 / (n : ℝ) := by field_simp [hne]
  -- Let `n → ∞`!
  apply le_of_forall_pos_le_add
  intro ε hε
  set B := birchCondEntropy κ π N hN
  obtain ⟨M, hM⟩ := exists_nat_gt ((5 + (N : ℝ) * |B|) / ε + (N : ℝ))
  let n := max N M
  have hNn : N ≤ n := le_max_left _ _
  have hMn : M ≤ n := le_max_right _ _
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := hbound n hNn
  -- `((n - N + 1) / n) * B = B - ((N - 1) / n) * B`
  have hdiff : B - (((n - N + 1 : ℕ) : ℝ) / (n : ℝ)) * B ≤ ((N : ℝ) * |B|) / (n : ℝ) := by
    have hsub : ((n - N + 1 : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) + 1 := by
      have : n - N + 1 + N = n + 1 := by omega
      have hcast : ((n - N + 1 : ℕ) : ℝ) + (N : ℝ) = (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnr
    have heq : B - (((n - N + 1 : ℕ) : ℝ) / (n : ℝ)) * B = (((N : ℝ) - 1) / (n : ℝ)) * B := by
      rw [hsub]; field_simp [hne]; ring
    rw [heq]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    calc (((N : ℝ) - 1) / (n : ℝ)) * B
        ≤ (((N : ℝ) - 1) / (n : ℝ)) * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity)
      _ ≤ ((N : ℝ) / (n : ℝ)) * |B| := by gcongr; linarith
      _ = ((N : ℝ) * |B|) / (n : ℝ) := by ring
  have hsmall : (5 + (N : ℝ) * |B|) / (n : ℝ) ≤ ε := by
    have h1 : (5 + (N : ℝ) * |B|) / ε < (n : ℝ) := by
      have hM' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
      linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    exact (div_le_iff₀ hnr).mpr (by linarith [(div_lt_iff₀ hε).mp h1])
  have hsplit : (5 + (N : ℝ) * |B|) / (n : ℝ) = 5 / (n : ℝ) + ((N : ℝ) * |B|) / (n : ℝ) := add_div _ _ _
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
