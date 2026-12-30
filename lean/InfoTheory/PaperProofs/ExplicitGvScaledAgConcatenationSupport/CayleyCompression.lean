import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaTheorem
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateTheorem
import Lean.Util.CollectAxioms

/-! Compression of inactive positions in a stationary multiplier walk. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Number of active positions, using the recursion of the walk product. -/
def walkActiveCount : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, active => walkActiveCount n (fun i => active i.castSucc) +
      (if active (Fin.last n) then 1 else 0)

/-- The count is the cardinality of the corresponding coordinate filter. -/
theorem walkActiveCount_eq_card : ∀ (n : ℕ) (active : Fin n → Bool),
    walkActiveCount n active = (univ.filter fun i => active i = true).card := by
  intro n
  induction n with
  | zero => intro active; simp [walkActiveCount]
  | succ n ih =>
    intro active
    rw [walkActiveCount, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

/-- A step with diagonal one only adds one to the preceding gap. Leading
inactive steps leave the stationary starting vector unchanged. -/
theorem walkVec_compress {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (v : Fin N₀ → ℝ) (hv : P.mulVec v = v) :
    ∀ (n : ℕ) (A : Fin n → Fin N₀ → ℝ) (active : Fin n → Bool) {w : ℕ},
      (∀ i, active i = false → A i = fun _ => 1) → walkActiveCount n active = w →
      ∃ (D : Fin w → Fin N₀ → ℝ) (steps : Fin w → ℕ),
        (∀ j, 1 ≤ steps j) ∧ (∀ j, ∃ i, active i = true ∧ D j = A i) ∧
        walkVec P n A (fun _ => 1) v = walkVec P w D steps v := by
  intro n
  induction n with
  | zero =>
    intro A active w hInactive hw
    simp only [walkActiveCount] at hw
    subst w
    exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, rfl⟩
  | succ n ih =>
    intro A active w hInactive hw
    let APrev := fun i : Fin n => A i.castSucc
    let aPrev := fun i : Fin n => active i.castSucc
    obtain ⟨wPrev, hwPrev⟩ : ∃ wPrev : ℕ, walkActiveCount n aPrev = wPrev := ⟨_, rfl⟩
    obtain ⟨D, steps, hSteps, hActive, hPrefix⟩ :=
      ih APrev aPrev (fun j hj => hInactive j.castSucc hj) hwPrev
    have hCount : walkActiveCount (n + 1) active = wPrev + (if active (Fin.last n) then 1 else 0) := by
      rw [walkActiveCount, ← hwPrev]
    rw [hCount] at hw
    have hFull : walkVec P (n + 1) A (fun _ => 1) v =
        P.mulVec (fun x => A (Fin.last n) x * walkVec P n APrev (fun _ => 1) v x) := by
      simp only [walkVec, one_ne_zero, if_false, pow_one, APrev]
    cases hLast : active (Fin.last n)
    · simp only [hLast, Bool.false_eq_true, if_false, Nat.add_zero] at hw
      subst w
      rw [hFull, hInactive _ hLast, hPrefix]
      simp only [one_mul]
      cases wPrev with
      | zero =>
        exact ⟨D, steps, hSteps, fun j => (Fin.elim0 j), hv⟩
      | succ wPrev =>
        let last := Fin.last wPrev
        let steps' : Fin (wPrev + 1) → ℕ :=
          Fin.snoc (α := fun _ => ℕ) (fun j : Fin wPrev => steps j.castSucc) (steps last + 1)
        refine ⟨D, steps', ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simpa only [steps', last, Fin.snoc_last] using Nat.succ_le_succ (Nat.zero_le (steps last))
          · simpa only [steps', Fin.snoc_castSucc] using hSteps j.castSucc
        · intro j
          obtain ⟨i, hi, hD⟩ := hActive j
          exact ⟨i.castSucc, hi, hD⟩
        · have hsNe : steps (Fin.last wPrev) ≠ 0 := Nat.ne_of_gt (hSteps _)
          have hsNew : steps (Fin.last wPrev) + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [walkVec, steps', last, Fin.snoc_last, Fin.snoc_castSucc, if_neg hsNe, if_neg hsNew]
          rw [pow_succ', ← Matrix.mulVec_mulVec]
    · simp only [hLast, if_true] at hw
      subst w
      let D' : Fin (wPrev + 1) → Fin N₀ → ℝ := Fin.snoc (α := fun _ => Fin N₀ → ℝ) D (A (Fin.last n))
      let steps' : Fin (wPrev + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) steps 1
      refine ⟨D', steps', ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [steps', Fin.snoc_last, le_refl]
        · simpa only [steps', Fin.snoc_castSucc] using hSteps j
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact ⟨Fin.last n, hLast, by simp only [D', Fin.snoc_last]⟩
        · obtain ⟨i, hi, hD⟩ := hActive j
          exact ⟨i.castSucc, hi, by simp only [D', Fin.snoc_castSucc]; exact hD⟩
      · rw [hFull, hPrefix]
        simp only [walkVec, D', steps', Fin.snoc_last, Fin.snoc_castSucc, one_ne_zero, if_false, pow_one]

private theorem stochastic_mulVec_const {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1) (c : ℝ) :
    P.mulVec (fun _ => c) = fun _ => c := by
  funext x
  change (∑ y : Fin N₀, P x y * c) = c
  rw [← sum_mul, hstoc, one_mul]

private theorem symmetric_stochastic_preserves_inner_const {N₀ : ℕ}
    (P : Matrix (Fin N₀) (Fin N₀) ℝ) (hsym : P.transpose = P)
    (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1) (c : ℝ) (v : Fin N₀ → ℝ) :
    (∑ x : Fin N₀, c * P.mulVec v x) = ∑ x : Fin N₀, c * v x := by
  have hCol (y : Fin N₀) : ∑ x : Fin N₀, P x y = 1 := by
    calc
      _ = ∑ x : Fin N₀, P y x := sum_congr rfl fun x _ => congrFun (congrFun hsym y) x
      _ = _ := hstoc y
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y : Fin N₀, (∑ x : Fin N₀, P x y) * (c * v y) := by
      apply sum_congr rfl
      intro y _
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := sum_congr rfl fun y _ => by rw [hCol, one_mul]

private theorem walkStepVec_add_last_step {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1) :
    ∀ n (A : Fin n → Fin N₀ → ℝ),
      P.mulVec (walkStepVec P n A) =
        walkVec P n A (fun _ => 1) (fun _ => (Real.sqrt (N₀ : ℝ))⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro A
    exact stochastic_mulVec_const P hstoc _
  | succ n ih =>
    intro A
    cases n with
    | zero =>
      simp only [walkStepVec, walkVec, one_ne_zero, if_false, pow_one] <;> rfl
    | succ n =>
      rw [walkStepVec, walkVec]
      simp only [one_ne_zero, if_false, pow_one]
      rw [← ih]

/-- The original full walk expectation uses only the active diagonal weights
and is controlled by the same transfer matrix at their count. -/
theorem markovWalk_active_expect_le {N₀ n : ℕ} (hN₀ : 0 < N₀) (hn : 1 ≤ n)
    (P : Matrix (Fin N₀) (Fin N₀) ℝ) (hsym : P.transpose = P)
    (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1)
    {lam M B σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hM : 0 < M) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hvar : σ ^ 2 ≤ B * M - M ^ 2)
    (hspec : ∀ v : Fin N₀ → ℝ, ∑ x : Fin N₀, v x = 0 →
      ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2)
    (A : Fin n → Fin N₀ → ℝ) (active : Fin n → Bool)
    (hInactive : ∀ i, active i = false → A i = fun _ => 1)
    (hA0 : ∀ i, active i = true → ∀ x, 0 ≤ A i x)
    (hAB : ∀ i, active i = true → ∀ x, A i x ≤ B)
    (hMean : ∀ i, active i = true → ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, A i x = M)
    (hVar : ∀ i, active i = true → ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, (A i x - M) ^ 2 ≤ σ ^ 2) :
    (∑ α : Fin n → Fin N₀, markovWalkProb P n α * ∏ i : Fin n, A i (α i)) ≤
      (transferRho M σ lam B) ^ walkActiveCount n active := by
  let c := (Real.sqrt (N₀ : ℝ))⁻¹
  let u := fun _ : Fin N₀ => c
  have hStable : P.mulVec u = u := stochastic_mulVec_const P hstoc c
  obtain ⟨D, steps, hSteps, hActive, hCompressed⟩ := walkVec_compress P u hStable n A active hInactive rfl
  have hD0 : ∀ j x, 0 ≤ D j x := by
    intro j x
    obtain ⟨i, hi, hEq⟩ := hActive j
    rw [hEq]
    exact hA0 i hi x
  have hDB : ∀ j x, D j x ≤ B := by
    intro j x
    obtain ⟨i, hi, hEq⟩ := hActive j
    rw [hEq]
    exact hAB i hi x
  have hDMean : ∀ j, ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, D j x = M := by
    intro j
    obtain ⟨i, hi, hEq⟩ := hActive j
    rw [hEq]
    exact hMean i hi
  have hDVar : ∀ j, ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, (D j x - M) ^ 2 ≤ σ ^ 2 := by
    intro j
    obtain ⟨i, hi, hEq⟩ := hActive j
    rw [hEq]
    exact hVar i hi
  have hBound := lemma6_walk_matrix hN₀ P hsym hstoc hlam0 hlam1 hM hB hσ hvar hspec D
    hD0 hDB hDMean hDVar steps (fun j _ => hSteps j)
  rw [markovWalk_expect_eq_inner hN₀ P hsym n hn A]
  change (∑ x : Fin N₀, c * walkStepVec P n A x) ≤ _
  rw [← symmetric_stochastic_preserves_inner_const P hsym hstoc c (walkStepVec P n A),
    walkStepVec_add_last_step P hstoc n A]
  change (∑ x : Fin N₀, c * walkVec P n A (fun _ => 1) u x) ≤ _
  rw [hCompressed]
  exact (le_abs_self _).trans hBound

private theorem uniform_variance_le {N₀ : ℕ} (hN₀ : 0 < N₀) (A : Fin N₀ → ℝ) {B M : ℝ}
    (hA0 : ∀ x, 0 ≤ A x) (hAB : ∀ x, A x ≤ B)
    (hMean : ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, A x = M) :
    ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, (A x - M) ^ 2 ≤ B * M - M ^ 2 := by
  have hN : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have hMean' : (∑ x : Fin N₀, A x) = M * (N₀ : ℝ) := by
    rw [inv_mul_eq_div] at hMean
    exact (div_eq_iff hN.ne').mp hMean
  have hSq : ∑ x : Fin N₀, (A x) ^ 2 ≤ B * ∑ x : Fin N₀, A x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hAB x) (hA0 x)
  have hEq : (∑ x : Fin N₀, (A x - M) ^ 2) =
      (∑ x : Fin N₀, (A x) ^ 2) - (2 * M) * (∑ x : Fin N₀, A x) + (N₀ : ℝ) * M ^ 2 := by
    have hPt (x : Fin N₀) : (A x - M) ^ 2 = (A x) ^ 2 - (2 * M) * A x + M ^ 2 := by ring
    simp_rw [hPt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hEq, inv_mul_eq_div]
  apply (div_le_iff₀ hN).mpr
  rw [hMean'] at hSq ⊢
  nlinarith only [hSq]

private def nonzeroMulRight {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    {x : F // x ≠ 0} ≃ {x : F // x ≠ 0} where
  toFun x := ⟨x.val * a, mul_ne_zero x.property ha⟩
  invFun x := ⟨x.val / a, div_ne_zero x.property ha⟩
  left_inv x := Subtype.ext (mul_div_cancel_right₀ x.val ha)
  right_inv x := Subtype.ext (div_mul_cancel₀ x.val ha)

/-- The Cayley-walk moment bound for any nonzero symbol function with the
common mean and sharp bounded-variable variance bound. -/
theorem markovWalk_nonzero_symbolProduct_le {F : Type*} [Field F] [DecidableEq F] {N₀ n : ℕ}
    (hN₀ : 0 < N₀) (hn : 1 ≤ n) (η : Fin N₀ ≃ {x : F // x ≠ 0})
    (P : Matrix (Fin N₀) (Fin N₀) ℝ) (hsym : P.transpose = P)
    (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1)
    {lam M B ν : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hM : 0 < M) (hB : 0 ≤ B) (hν1 : lam * B / M ≤ ν) (hν2 : ν ≤ 1 / 2)
    (hspec : ∀ v : Fin N₀ → ℝ, ∑ x : Fin N₀, v x = 0 →
      ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2)
    (A : {x : F // x ≠ 0} → ℝ) (hA0 : ∀ x, 0 ≤ A x) (hAB : ∀ x, A x ≤ B)
    (hMean : ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, A (η x) = M) (f : Fin n → F) :
    let D := fun (i : Fin n) (x : Fin N₀) =>
      if h : f i = 0 then 1 else A (nonzeroMulRight h (η x))
    (∑ α : Fin n → Fin N₀, markovWalkProb P n α * ∏ i : Fin n, D i (α i)) ≤
      ((1 + 2 * ν) * M) ^ hammingWt f := by
  intro D
  let active := fun i : Fin n => decide (f i ≠ 0)
  let σ := Real.sqrt (B * M - M ^ 2)
  have hInactive (i : Fin n) (hi : active i = false) : D i = fun _ => 1 := by
    have hfi : f i = 0 := by simpa [active] using hi
    funext x
    simp only [D, dif_pos hfi]
  have hActive0 (i : Fin n) (hi : active i = true) (x : Fin N₀) : 0 ≤ D i x := by
    have hfi : f i ≠ 0 := of_decide_eq_true hi
    simp only [D, dif_neg hfi]
    exact hA0 _
  have hActiveB (i : Fin n) (hi : active i = true) (x : Fin N₀) : D i x ≤ B := by
    have hfi : f i ≠ 0 := of_decide_eq_true hi
    simp only [D, dif_neg hfi]
    exact hAB _
  have hDMean (i : Fin n) (hi : active i = true) : ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, D i x = M := by
    have hfi : f i ≠ 0 := of_decide_eq_true hi
    let e := (η.trans (nonzeroMulRight hfi)).trans η.symm
    have hSum : ∑ x : Fin N₀, D i x = ∑ x : Fin N₀, A (η x) := by
      apply Fintype.sum_equiv e
      intro x
      simp [D, hfi, e, Equiv.trans_apply]
    rw [hSum, hMean]
  have hABVar := uniform_variance_le hN₀ (fun x => A (η x)) (fun x => hA0 (η x)) (fun x => hAB (η x)) hMean
  have hBK : 0 ≤ B * M - M ^ 2 := (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)).trans hABVar
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = B * M - M ^ 2 := Real.sq_sqrt hBK
  have hVar (i : Fin n) (hi : active i = true) : ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, (D i x - M) ^ 2 ≤ σ ^ 2 := by
    rw [hσ2]
    exact uniform_variance_le hN₀ (D i) (hActive0 i hi) (hActiveB i hi) (hDMean i hi)
  have hTransfer := markovWalk_active_expect_le hN₀ hn P hsym hstoc hlam0 hlam1 hM hB hσ hσ2.le hspec D active
    hInactive hActive0 hActiveB hDMean hVar
  have hCount : walkActiveCount n active = hammingWt f := by
    simp [walkActiveCount_eq_card, active, hammingWt]
  rw [hCount] at hTransfer
  exact hTransfer.trans (pow_le_pow_left₀ (by unfold transferRho; positivity)
    (lemma6_rho_le hM hlam0 hσ2.le hν1 hν2) _)

/-- Nonnegative transitions give nonnegative weights on every path. -/
theorem markovWalkProb_nonneg {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (hP : ∀ x y, 0 ≤ P x y) : ∀ n (α : Fin n → Fin N₀), 0 ≤ markovWalkProb P n α
  | 0, _ => by norm_num [markovWalkProb]
  | 1, _ => by simp only [markovWalkProb]; positivity
  | n + 2, α => by
    rw [markovWalkProb]
    exact mul_nonneg (markovWalkProb_nonneg P hP (n + 1) _) (hP _ _)

/-- The recursively defined stationary walk weights sum to one. -/
theorem markovWalkProb_sum_one {N₀ : ℕ} (hN : 0 < N₀) (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (hSym : P.transpose = P) (hRow : ∀ x, ∑ y : Fin N₀, P x y = 1) (n : ℕ) :
    ∑ α : Fin n → Fin N₀, markovWalkProb P n α = 1 := by
  let u := (Real.sqrt (N₀ : ℝ))⁻¹
  have hVec : ∀ (j : ℕ) (x : Fin N₀), walkStepVec P j (fun _ _ => 1) x = u := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      cases j with
      | zero => simp only [walkStepVec, one_mul, u]
      | succ k =>
        simp only [walkStepVec, one_mul, Matrix.mulVec, dotProduct, ih]
        rw [← sum_mul, hRow, one_mul]
  by_cases hn : n = 0
  · subst n
    simp [markovWalkProb, Fintype.card_fun]
  · have hnR : (0 : ℝ) < N₀ := by exact_mod_cast hN
    have hu : u * u = ((N₀ : ℝ)⁻¹) := by
      dsimp only [u]
      rw [← mul_inv, ← sq, Real.sq_sqrt hnR.le]
    have hSum : (∑ α : Fin n → Fin N₀, markovWalkProb P n α) = ∑ x : Fin N₀, u * u := by
      simpa only [prod_const_one, mul_one, hVec, u] using
        markovWalk_expect_eq_inner hN P hSym n (Nat.pos_of_ne_zero hn) (fun _ _ => 1)
    rw [hSum, hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hnR.ne']

/-- Symbolwise lower and complement tilted weights for the concatenated walk. -/
noncomputable def tiltedInnerWeight {F : Type*} [Zero F] {m : ℕ}
    (encode : F → Fin m → ZMod 2) (z : ℝ) (upper : Bool) (a : F) : ℝ :=
  z ^ (if upper then m - hammingWt (encode a) else hammingWt (encode a))

/-- The spectral walk bound applies to the true concatenated weight and its
complement. Inactive coordinates contribute factors at most one. -/
theorem markovWalk_concat_moment_le {F : Type*} [Field F] [DecidableEq F] {N₀ n m : ℕ}
    (hN₀ : 0 < N₀) (hn : 1 ≤ n) (η : Fin N₀ ≃ {x : F // x ≠ 0})
    (P : Matrix (Fin N₀) (Fin N₀) ℝ) (hsym : P.transpose = P)
    (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1) (hP : ∀ x y, 0 ≤ P x y)
    {lam ν z d : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hν : ν ≤ 1 / 2)
    (hz0 : 0 < z) (hz1 : z < 1)
    (hspec : ∀ v : Fin N₀ → ℝ, ∑ x : Fin N₀, v x = 0 →
      ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2)
    (encode : F → Fin m → ZMod 2)
    (hWeight : ∀ a : F, a ≠ 0 → d * (m : ℝ) ≤ (hammingWt (encode a) : ℝ) ∧
      (hammingWt (encode a) : ℝ) ≤ (1 - d) * (m : ℝ))
    (f : Fin n → F) (upper : Bool) :
    let M := ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, tiltedInnerWeight encode z upper (η x).val
    let B := z ^ (d * (m : ℝ))
    lam * B / M ≤ ν →
      (∑ α : Fin n → Fin N₀, markovWalkProb P n α *
        z ^ (if upper then n * m - concatWt encode (fun i => (η (α i)).val) f
          else concatWt encode (fun i => (η (α i)).val) f)) ≤ ((1 + 2 * ν) * M) ^ hammingWt f := by
  intro M B hν1
  let A := fun a : {x : F // x ≠ 0} => tiltedInnerWeight encode z upper a.val
  let W := fun (α : Fin n → Fin N₀) => concatWt encode (fun i => (η (α i)).val) f
  let X := fun (α : Fin n → Fin N₀) (i : Fin n) => hammingWt (encode ((η (α i)).val * f i))
  let Y := fun α i => if upper then m - X α i else X α i
  let D := fun (i : Fin n) (x : Fin N₀) => if h : f i = 0 then 1 else A (nonzeroMulRight h (η x))
  have hApos (a : {x : F // x ≠ 0}) : 0 < A a := pow_pos hz0 _
  have hM : 0 < M := by
    have hNonempty : (univ : Finset (Fin N₀)).Nonempty := ⟨⟨0, hN₀⟩, mem_univ _⟩
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN₀))
      (sum_pos (fun x _ => hApos (η x)) hNonempty)
  have hAB (a : {x : F // x ≠ 0}) : A a ≤ B := by
    obtain ⟨hLo, hHi⟩ := hWeight a.val a.property
    cases upper
    · change z ^ hammingWt (encode a.val) ≤ z ^ (d * (m : ℝ))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hLo
    · change z ^ (m - hammingWt (encode a.val)) ≤ z ^ (d * (m : ℝ))
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le
      rw [Nat.cast_sub (hammingWt_le _)]
      linarith only [hHi]
  have hMean : ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, A (η x) = M := rfl
  have hMain := markovWalk_nonzero_symbolProduct_le hN₀ hn η P hsym hstoc hlam0 hlam1
    hM (show 0 ≤ B from Real.rpow_nonneg hz0.le _) hν1 hν hspec A (fun a => (hApos a).le) hAB hMean f
  have hWC (α : Fin n → Fin N₀) : n * m - W α = ∑ i : Fin n, (m - X α i) := by
    have hSum : ∑ i : Fin n, (X α i + (m - X α i)) = n * m := by
      have hEach : ∀ i : Fin n, X α i + (m - X α i) = m := fun _ => Nat.add_sub_of_le (hammingWt_le _)
      simp only [hEach, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [sum_add_distrib] at hSum
    dsimp only [W, concatWt, X]
    rw [← hSum, Nat.add_sub_cancel_left]
  have hProd (α : Fin n → Fin N₀) : z ^ (if upper then n * m - W α else W α) =
      ∏ i : Fin n, z ^ Y α i := by
    rw [prod_pow_eq_pow_sum]
    cases upper
    · rfl
    · exact congrArg (fun j : ℕ => z ^ j) (hWC α)
  refine le_trans ?_ hMain
  apply sum_le_sum
  intro α _
  apply mul_le_mul_of_nonneg_left _ (markovWalkProb_nonneg P hP n α)
  change z ^ (if upper then n * m - W α else W α) ≤ ∏ i : Fin n, D i (α i)
  rw [hProd]
  apply prod_le_prod₀ (fun _ _ => pow_nonneg hz0.le _)
  intro i _
  by_cases hi : f i = 0
  · simp only [D, dif_pos hi]
    exact pow_le_one₀ hz0.le hz1.le
  · simp only [D, dif_neg hi] <;> rfl

/-- The tilt means against the uniform nonzero-symbol marginal are the exact
Walsh means after subtracting the zero symbol. -/
theorem markovWalk_tiltedMean_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N₀ k m : ℕ} (η : Fin N₀ ≃ {x : F // x ≠ 0}) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (upper : Bool) :
    let encode := fun x => innerEncode G (iso x)
    let Q := (Fintype.card F : ℝ)
    ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, tiltedInnerWeight encode (zParam s) upper (η x).val =
      if upper then (Q * ZBarVal G s - (zParam s) ^ m) / (Q - 1) else (Q * ZVal G s - 1) / (Q - 1) := by
  intro encode Q
  let f : Fin 1 → F := fun _ => 1
  let e := (Equiv.funUnique (Fin 1) {x : F // x ≠ 0}).trans η.symm
  have hQ1 : 1 ≤ Fintype.card F := (Fintype.one_lt_card (α := F)).le
  have hN0 : N₀ = Fintype.card F - 1 := by
    have h := Fintype.card_congr η
    simpa only [Fintype.card_fin, Fintype.card_subtype_compl,
      show Fintype.card {x : F // x = 0} = 1 from Fintype.card_unique] using h
  have hN : (N₀ : ℝ) = Q - 1 := by
    rw [hN0, Nat.cast_sub hQ1, Nat.cast_one]
  have hWt : hammingWt f = 1 := by simp [f, hammingWt]
  have hSum : ∑ α : Fin 1 → {x : F // x ≠ 0},
      (zParam s) ^ (if upper then 1 * m - concatWt encode (fun i => (α i).val) f
        else concatWt encode (fun i => (α i).val) f) =
      ∑ x : Fin N₀, tiltedInnerWeight encode (zParam s) upper (η x).val := by
    apply Fintype.sum_equiv e
    intro α
    have hη : η (e α) = α 0 := by
      simp [e, Equiv.funUnique, Equiv.piUnique]
    have hW : concatWt encode (fun i => (α i).val) f = hammingWt (encode (α 0).val) := by
      simp [concatWt, f, Fin.sum_univ_one]
    simp only [hη, hW, tiltedInnerWeight, one_mul]
  cases upper
  · simp only [Bool.false_eq_true, if_false] at hSum ⊢
    have h := indep_nonzero_mgf iso G s f
    simp only [hWt, pow_one] at h
    rw [hN, ← hSum]
    exact h
  · simp only [if_true, one_mul] at hSum ⊢
    have h := indep_nonzero_mgf_comp iso G hs0 hs1 f
    simp only [hWt, pow_one, Nat.sub_self, zero_mul, pow_zero, one_mul] at h
    rw [hN, ← hSum]
    exact h

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``walkActiveCount, ``walkActiveCount_eq_card, ``walkVec_compress,
      ``markovWalk_active_expect_le, ``markovWalk_nonzero_symbolProduct_le,
      ``markovWalkProb_nonneg, ``markovWalkProb_sum_one, ``tiltedInnerWeight, ``markovWalk_concat_moment_le,
      ``markovWalk_tiltedMean_eq] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
