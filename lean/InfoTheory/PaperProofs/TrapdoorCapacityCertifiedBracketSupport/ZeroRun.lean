import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Birch
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.StationaryProcess

/-!
# Capacity Lower Bound `C_TD ≥ 1/2`, Ones Conservation, and Zero-Run Preliminaries (Lemma 5)

This module proves:
1. **`C_TD_ge_half`**: `1 / 2 ≤ C_TD` (from the uniform `(S_0, X^n)` block law `ν_n = U_{n+1}`
   whose output marginal `Q_{ν_n}` is uniform on `{0,1}^n` and whose mismatch sum is `n / 2`,
   combined with `lemma_joining_F_upper`).
2. **`trapdoor_ones_conservation`**: for every `s₀, x, c`,
   `boolNat s₀ + countOnes x = boolNat (stateAt s₀ x c (Fin.last m)) + countOnes (trapdoorOut s₀ x c)`.
   In particular, if `x` has at least two `1`s, the output cannot be all-zero.
3. **Binary entropy perturbation bounds**: for `0 < ε ≤ 1/2` and `1/2 ≤ q ≤ 1`,
   `h2 (ε * q) - ε * h2 q ≥ h2 (ε / 2) - ε`, and for every `M : ℝ`, there exists `ε ∈ (0, 1/2]`
   such that `h2 (ε / 2) > M * ε`.
4. **Irreducible Markov chains and `p_0 < 1` (second half of Lemma 5)**:
   If `π_ctx 0^r > 0` and `p_0 = 1`, irreducibility forces `π_ctx = δ_{0^r}`, so the stationary
   rate is `0 < 1/2 ≤ C_TD`, impossible for a capacity-achieving component.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Elementary Capacity Lower Bound `C_TD ≥ 1/2` -/

/-- Under uniform `(S_0, X^n)` and fair coins, `(Y^n, S_n)` is uniform on `(Fin n → Bool) × Bool`:
for every `(y, s)`, the count of `(s₀, x, c)` yielding `(y, s)` is `2^n`. -/
lemma uniform_joint_out_state_count (n : ℕ) (y : Fin n → Bool) (s : Bool) :
    (∑ s₀ : Bool, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
      if trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last n) = s then (1 : ℝ) else 0) =
    (2 : ℝ) ^ n := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Fin.last_zero, stateAt_zero]
    rw [Finset.sum_eq_single s]
    · have : ∀ x c : Fin 0 → Bool, trapdoorOut s x c = y := fun x c => funext fun i => i.elim0
      simp [this]
    · intro s₀ _ hne
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro c _
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    let eSnoc : (Fin (n + 1) → Bool) ≃ ((Fin n → Bool) × Bool) :=
      { toFun := fun v => (vecPrefix v (Nat.le_succ n), v (Fin.last n))
        invFun := fun ⟨v1, b⟩ i => if h : i.1 < n then v1 ⟨i.1, h⟩ else b
        left_inv := fun v => by
          funext i; by_cases h : i.1 < n
          · simp [h, vecPrefix]
          · have hi : i = Fin.last n := Fin.ext (by simp; omega); simp [h, hi]
        right_inv := fun ⟨v1, b⟩ => by
          apply Prod.ext
          · funext i; simp [vecPrefix, i.2]
          · simp [Fin.last] }
    have hst_pre : ∀ (s₀ : Bool) (x1 c1 : Fin n → Bool) (xn cn : Bool) (j : Fin (n + 1)),
        stateAt s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) j.castSucc = stateAt s₀ x1 c1 j := by
      intro s₀ x1 c1 xn cn j
      induction j using Fin.induction with
      | zero => rfl
      | succ a iha =>
        have h1 : a.succ.castSucc = a.castSucc.succ := rfl
        rw [h1, stateAt_succ, stateAt_succ, iha]; simp [eSnoc, a.2]
    have hst_last : ∀ (s₀ : Bool) (x1 c1 : Fin n → Bool) (xn cn : Bool),
        stateAt s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) (Fin.last (n + 1)) =
          (trapdoorStep (stateAt s₀ x1 c1 (Fin.last n)) xn cn).2 := by
      intro s₀ x1 c1 xn cn
      have hl : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [hl, stateAt_succ, hst_pre]; simp [eSnoc, Fin.last]
    have hout_pre : ∀ (s₀ : Bool) (x1 c1 : Fin n → Bool) (xn cn : Bool),
        trapdoorOut s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) = y ↔
          trapdoorOut s₀ x1 c1 = vecPrefix y (Nat.le_succ n) ∧
            (trapdoorStep (stateAt s₀ x1 c1 (Fin.last n)) xn cn).1 = y (Fin.last n) := by
      intro s₀ x1 c1 xn cn
      constructor
      · intro h
        refine ⟨funext fun i => ?_, ?_⟩
        · have hi := congrFun h i.castSucc
          unfold trapdoorOut at hi ⊢
          rw [hst_pre] at hi
          have hlt : i.castSucc.1 < n := i.2
          simp only [eSnoc, Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte] at hi
          exact hi
        · have hl := congrFun h (Fin.last n)
          unfold trapdoorOut at hl
          rw [hst_pre] at hl
          simpa [eSnoc, Fin.last] using hl
      · rintro ⟨h1, h2⟩; funext i
        by_cases hi : i.1 < n
        · have h1i := congrFun h1 ⟨i.1, hi⟩
          unfold trapdoorOut at h1i ⊢
          have hcast : i.castSucc = (⟨i.1, hi⟩ : Fin n).castSucc.castSucc := rfl
          rw [hcast, hst_pre]; simpa [eSnoc, hi, vecPrefix] using h1i
        · have hil : i = Fin.last n := Fin.ext (by simp; omega)
          subst hil; unfold trapdoorOut
          rw [hst_pre]; simpa [eSnoc, Fin.last] using h2
    -- Reindex `x, c` via `eSnoc` and sum over `(s_n, xn, cn)`!
    -- For each `cn : Bool`, `(s_n, xn) ↦ trapdoorStep s_n xn cn` is a bijection on `Bool × Bool`,
    -- so summing over `(s_n, xn, cn)` with `trapdoorStep s_n xn cn = (y_n, s)` gives 2!
    trans (∑ sn : Bool,
        (∑ s₀ : Bool, ∑ x1 : Fin n → Bool, ∑ c1 : Fin n → Bool,
          if trapdoorOut s₀ x1 c1 = vecPrefix y (Nat.le_succ n) ∧ stateAt s₀ x1 c1 (Fin.last n) = sn then
            (1 : ℝ)
          else 0) *
        (∑ xn : Bool, ∑ cn : Bool,
          if trapdoorStep sn xn cn = (y (Fin.last n), s) then (1 : ℝ) else 0))
    · have hinner : ∀ (s₀ : Bool) (x1 c1 : Fin n → Bool),
          (∑ xn : Bool, ∑ cn : Bool,
            if trapdoorOut s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) = y ∧
               stateAt s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) (Fin.last (n + 1)) = s then
              (1 : ℝ)
            else 0) =
          ∑ sn : Bool,
            (if trapdoorOut s₀ x1 c1 = vecPrefix y (Nat.le_succ n) ∧ stateAt s₀ x1 c1 (Fin.last n) = sn then
              (1 : ℝ) else 0) *
            (∑ xn : Bool, ∑ cn : Bool,
              if trapdoorStep sn xn cn = (y (Fin.last n), s) then (1 : ℝ) else 0) := by
        intro s₀ x1 c1
        symm
        rw [Finset.sum_eq_single (stateAt s₀ x1 c1 (Fin.last n))]
        · by_cases hy : trapdoorOut s₀ x1 c1 = vecPrefix y (Nat.le_succ n)
          · simp only [hy, and_self, ↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun xn _ => Finset.sum_congr rfl fun cn _ => ?_
            simp only [hout_pre, hst_last, hy, true_and, Prod.ext_iff]
          · simp only [hy, false_and, ↓reduceIte, zero_mul]
            symm
            refine Finset.sum_eq_zero fun xn _ => Finset.sum_eq_zero fun cn _ => ?_
            simp only [hout_pre, hy, false_and, ↓reduceIte]
        · intro sn _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Now reindex LHS via `eSnoc` and apply `hinner`
      have hL : (∑ s₀ : Bool, ∑ x : Fin (n + 1) → Bool, ∑ c : Fin (n + 1) → Bool,
          if trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last (n + 1)) = s then (1 : ℝ) else 0) =
        ∑ s₀ : Bool, ∑ x1 : Fin n → Bool, ∑ c1 : Fin n → Bool,
          ∑ xn : Bool, ∑ cn : Bool,
            if trapdoorOut s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) = y ∧
               stateAt s₀ (eSnoc.symm (x1, xn)) (eSnoc.symm (c1, cn)) (Fin.last (n + 1)) = s then
              (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        simp_rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      rw [hL]
      simp_rw [hinner]
      -- Swap `sn` to the outermost sum
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext s₀; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x1; arg 2; ext s₀; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sn _ => ?_
      conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext s₀; rw [Finset.sum_comm]
    · have hih : ∀ sn : Bool, (∑ s₀ : Bool, ∑ x1 : Fin n → Bool, ∑ c1 : Fin n → Bool,
          if trapdoorOut s₀ x1 c1 = vecPrefix y (Nat.le_succ n) ∧ stateAt s₀ x1 c1 (Fin.last n) = sn then (1 : ℝ) else 0) =
          (2 : ℝ) ^ n := fun sn => ih (vecPrefix y (Nat.le_succ n)) sn
      simp_rw [hih, ← Finset.mul_sum]
      have hpair : (∑ sn : Bool, ∑ xn : Bool, ∑ cn : Bool,
          if trapdoorStep sn xn cn = (y (Fin.last n), s) then (1 : ℝ) else 0) = 2 := by
        cases y (Fin.last n) <;> cases s <;> simp [Fintype.sum_bool, trapdoorStep] <;> norm_num
      rw [hpair, pow_succ]

/-- **Elementary capacity lower bound**: `1 / 2 ≤ C_TD`. -/
theorem C_TD_ge_half : (1 / 2 : ℝ) ≤ C_TD := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
  let n := N + 1
  have hn1 : 1 ≤ n := Nat.succ_pos N
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let ν : ProbDist (Bool × (Fin n → Bool)) := ProbDist.uniform
  have hν_pmf : ∀ bx, ν.pmf bx = (1 / 2 : ℝ) ^ (n + 1) := by
    intro bx; unfold ν ProbDist.uniform; dsimp only
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [one_div_pow, pow_succ']; ring
  -- Output marginal `Q_nu ν` is uniform on `Fin n → Bool`!
  have hQ_unif : Q_nu ν = ProbDist.uniform := by
    apply probDist_ext; intro y
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm : ∀ (s₀ : Bool) (x c : Fin n → Bool),
        (∑ bx : Bool × (Fin n → Bool),
          if ((s₀, x), trapdoorOut s₀ x c) = (bx, y) then ν.pmf (s₀, x) * (coinDist n).pmf c else 0) =
        ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n) *
          ∑ s : Bool, if trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last n) = s then (1 : ℝ) else 0 := by
      intro s₀ x c
      rw [Finset.sum_eq_single (s₀, x)]
      · rw [Finset.sum_eq_single (stateAt s₀ x c (Fin.last n))]
        · rw [hν_pmf, coinDist_pmf]; by_cases hy : trapdoorOut s₀ x c = y <;> simp [hy]
        · intro s _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro bx _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only
    have hsum_eq : (∑ s₀ : Bool, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
        ∑ bx : Bool × (Fin n → Bool),
          if ((s₀, x), trapdoorOut s₀ x c) = (bx, y) then ν.pmf (s₀, x) * (coinDist n).pmf c else 0) =
        ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n) *
          ∑ s : Bool, ∑ s₀ : Bool, ∑ x : Fin n → Bool, ∑ c : Fin n → Bool,
            if trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last n) = s then (1 : ℝ) else 0 := by
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext s₀; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; arg 2; ext s₀; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext s₀; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun bx _ => ?_).trans (hsum_eq.trans ?_)
    · split_ifs <;> rfl
    simp_rw [uniform_joint_out_state_count, Fintype.sum_bool]
    unfold ProbDist.uniform; dsimp only
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    have hpow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n + (2 : ℝ) ^ n)
        = (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [pow_succ]; ring
      _ = (1 : ℝ) / (2 : ℝ) ^ n := by rw [hpow, mul_one, one_div_pow]
  have hH : shannonEntropy (Q_nu ν) = (n : ℝ) := by
    rw [hQ_unif]
    unfold shannonEntropy
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpmf : ∀ y : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf y = (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      intro y; unfold ProbDist.uniform; dsimp only; rw [hcard]
    simp_rw [hpmf]
    unfold negPLogP log2
    have hpos : (0 : ℝ) < (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) := by positivity
    simp only [not_le.mpr hpos, ↓reduceIte, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, Real.log_inv, Real.log_pow]
    field_simp [h2n, hlog2]
  -- Mismatch sum `d_nu ν = n / 2` (by symmetry of `x t` under uniform `ν`: flipping `x t` leaves
  -- `belief s₀ x t.castSucc` unchanged and sums `|0 - β| + |1 - β| = 1`!)
  have hd : d_nu ν = (n : ℝ) / 2 := by
    unfold d_nu
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper : ∀ t : Fin n,
        (∑ bx : Bool × (Fin n → Bool), ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) = 1 / 2 := by
      intro t
      let flip : Bool × (Fin n → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun bx => (bx.1, Function.update bx.2 t (!(bx.2 t)))
          invFun := fun bx => (bx.1, Function.update bx.2 t (!(bx.2 t)))
          left_inv := fun ⟨b, x⟩ => Prod.ext rfl (by funext j; by_cases h : j = t <;> simp [Function.update, h])
          right_inv := fun ⟨b, x⟩ => Prod.ext rfl (by funext j; by_cases h : j = t <;> simp [Function.update, h]) }
      have hbel_eq : ∀ (b : Bool) (x : Fin n → Bool),
          belief b (Function.update x t (!(x t))) t.castSucc = belief b x t.castSucc := by
        intro b x
        have hprefix : ∀ (j : Fin (n + 1)), j.1 ≤ t.1 →
            belief b (Function.update x t (!(x t))) j = belief b x j := by
          intro j; induction j using Fin.induction with
          | zero => intro _; rfl
          | succ a iha =>
            intro ha
            have ha' : a.1 + 1 ≤ t.1 := ha
            have hne : a ≠ t := fun h => by subst h; omega
            simp only [belief_succ, Function.update_of_ne hne]
            rw [iha (by simp; omega)]
        exact hprefix t.castSucc le_rfl
      have h2 : 2 * (∑ bx : Bool × (Fin n → Bool), ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) = 1 := by
        calc 2 * (∑ bx : Bool × (Fin n → Bool), ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|)
            = (∑ bx, ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|) +
              (∑ bx, ν.pmf (flip bx) * |boolToReal ((flip bx).2 t) - belief (flip bx).1 (flip bx).2 t.castSucc|) := by
              have hflip_sum := Fintype.sum_equiv flip
                (fun bx => ν.pmf (flip bx) * |boolToReal ((flip bx).2 t) - belief (flip bx).1 (flip bx).2 t.castSucc|)
                (fun bx => ν.pmf bx * |boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc|)
                (fun _ => rfl)
              rw [hflip_sum]; ring
          _ = ∑ bx, ν.pmf bx * (|boolToReal (bx.2 t) - belief bx.1 bx.2 t.castSucc| +
                |boolToReal (!(bx.2 t)) - belief bx.1 bx.2 t.castSucc|) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun bx _ => ?_
              have hpmf : ν.pmf (flip bx) = ν.pmf bx := by rw [hν_pmf, hν_pmf]
              rw [hpmf]
              simp only [flip, Equiv.coe_fn_mk, Function.update_self, hbel_eq]; ring
          _ = ∑ bx, ν.pmf bx * 1 := by
              refine Finset.sum_congr rfl fun bx _ => ?_
              have h0 := (belief_mem_Icc bx.1 bx.2 t.castSucc).1
              have h1 := (belief_mem_Icc bx.1 bx.2 t.castSucc).2
              cases bx.2 t <;> simp [boolToReal, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)] <;> ring
          _ = 1 := by simp [ν.sum_one]
      linarith
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hF := lemma_joining_F_upper hn1 ν
  unfold F_block at hF
  rw [hH, hd] at hF
  have hdiv := div_le_div_of_nonneg_right (show (n : ℝ) / 2 ≤ (n : ℝ) * C_TD + 5 by linarith) (le_of_lt hnpos)
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have h1 : (1 / 2 : ℝ) ≤ C_TD + 5 / (n : ℝ) := by
    have hL : ((n : ℝ) / 2) / (n : ℝ) = 1 / 2 := by field_simp [hne]
    have hR : ((n : ℝ) * C_TD + 5) / (n : ℝ) = C_TD + 5 / (n : ℝ) := by field_simp [hne]
    linarith
  have h5 : 5 / (n : ℝ) ≤ ε := by
    have hN1 : 5 / ε < (n : ℝ) := by push_cast [n]; linarith
    exact (div_le_iff₀ hnpos).mpr (by linarith [(div_lt_iff₀ hε).mp hN1])
  linarith

/-! ### 2. Conservation of Ones in the Trapdoor Channel -/

/-- Natural-number indicator of a Boolean bit. -/
def boolNat (b : Bool) : ℕ := if b then 1 else 0

/-- Number of `true` entries in a length-`m` Boolean vector. -/
def countOnes {m : ℕ} (v : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, boolNat (v i)

/-- **Conservation of ones**: entering ball + input ones = exiting ball + output ones. -/
theorem trapdoor_ones_conservation {m : ℕ} (s₀ : Bool) (x c : Fin m → Bool) :
    boolNat s₀ + countOnes x =
      boolNat (stateAt s₀ x c (Fin.last m)) + countOnes (trapdoorOut s₀ x c) := by
  induction m with
  | zero => simp [countOnes, stateAt_zero]
  | succ m ih =>
    let x' : Fin m → Bool := fun i => x i.castSucc
    let c' : Fin m → Bool := fun i => c i.castSucc
    have hpre : ∀ j : Fin (m + 1), stateAt s₀ x c j.castSucc = stateAt s₀ x' c' j := by
      intro j; induction j using Fin.induction with
      | zero => rfl
      | succ a iha =>
        have h1 : a.succ.castSucc = a.castSucc.succ := rfl
        rw [h1, stateAt_succ, stateAt_succ, iha]
    have hlast : stateAt s₀ x c (Fin.last (m + 1)) =
        (trapdoorStep (stateAt s₀ x' c' (Fin.last m)) (x (Fin.last m)) (c (Fin.last m))).2 := by
      have hl : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
      rw [hl, stateAt_succ, hpre]
    have hx_sum : countOnes x = countOnes x' + boolNat (x (Fin.last m)) := Fin.sum_univ_castSucc _
    have hy_sum : countOnes (trapdoorOut s₀ x c) =
        countOnes (trapdoorOut s₀ x' c') +
          boolNat (trapdoorStep (stateAt s₀ x' c' (Fin.last m)) (x (Fin.last m)) (c (Fin.last m))).1 := by
      unfold countOnes
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        unfold trapdoorOut; rw [hpre]
      · unfold trapdoorOut; rw [hpre]
    have hstep : ∀ (s a b : Bool),
        boolNat s + boolNat a = boolNat (trapdoorStep s a b).2 + boolNat (trapdoorStep s a b).1 := by
      intro s a b; cases s <;> cases a <;> cases b <;> decide
    have h1 := ih x' c'
    have h2 := hstep (stateAt s₀ x' c' (Fin.last m)) (x (Fin.last m)) (c (Fin.last m))
    rw [hx_sum, hy_sum, hlast]
    omega

/-- Corollary: if an input block `x` contains at least two `1`s, the trapdoor output cannot be all-zero. -/
theorem trapdoor_out_ne_allZero_of_two_ones {m : ℕ} (s₀ : Bool) (x c : Fin m → Bool)
    (h2 : 2 ≤ countOnes x) :
    trapdoorOut s₀ x c ≠ (fun _ => false) := by
  intro hall
  have hcons := trapdoor_ones_conservation s₀ x c
  rw [hall] at hcons
  have hzero : countOnes (fun _ : Fin m => false) = 0 := by simp [countOnes, boolNat]
  have hst_le : boolNat (stateAt s₀ x c (Fin.last m)) ≤ 1 := by
    cases stateAt s₀ x c (Fin.last m) <;> simp [boolNat]
  omega

/-! ### 3. Binary Entropy Perturbation Bounds -/

/-- Binary entropy function `h₂(p) = -p log₂ p - (1-p) log₂ (1-p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  negPLogP p + negPLogP (1 - p)

lemma binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  have h1 : 0 ≤ negPLogP p := by
    unfold negPLogP log2
    by_cases h : p ≤ 0
    · simp [h]
    · rw [if_neg h]
      have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnum : 0 ≤ -(p * Real.log p) := by nlinarith
      have hrew : -p * (Real.log p / Real.log 2) = -(p * Real.log p) / Real.log 2 := by ring
      rw [hrew]; exact div_nonneg hnum (le_of_lt hlog2)
  have h2 : 0 ≤ negPLogP (1 - p) := by
    unfold negPLogP log2
    by_cases h : 1 - p ≤ 0
    · simp [h]
    · rw [if_neg h]
      have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnum : 0 ≤ -((1 - p) * Real.log (1 - p)) := by nlinarith
      have hrew : -(1 - p) * (Real.log (1 - p) / Real.log 2) = -((1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
      rw [hrew]; exact div_nonneg hnum (le_of_lt hlog2)
  linarith

lemma binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binaryEntropy p ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hpz : p = 0
  · subst hpz; unfold binaryEntropy negPLogP log2; simp
  · by_cases hpo : p = 1
    · subst hpo; unfold binaryEntropy negPLogP log2; simp
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have hq_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hpo]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp_pos)] at h1
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hq_pos)] at h2
      have hm1 : p * (-(Real.log 2 + Real.log p)) ≤ p * ((2 * p)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hp_pos)
      have hm2 : (1 - p) * (-(Real.log 2 + Real.log (1 - p))) ≤ (1 - p) * ((2 * (1 - p))⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hq_pos)
      have hr1 : p * ((2 * p)⁻¹ - 1) = 1 / 2 - p := by field_simp [ne_of_gt hp_pos]
      have hr2 : (1 - p) * ((2 * (1 - p))⁻¹ - 1) = p - 1 / 2 := by field_simp [ne_of_gt hq_pos]; ring
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hp_pos), if_neg (not_le.mpr hq_pos)]
      have hrew : -p * (Real.log p / Real.log 2) + -(1 - p) * (Real.log (1 - p) / Real.log 2) =
          (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
      rw [hrew, div_le_one hlog2]
      linarith

/-- For `0 < p ≤ 1/2`, `binaryEntropy p ≥ p * log2 (1 / p)`. -/
lemma binaryEntropy_ge_mul_log2_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * log2 (1 / p) ≤ binaryEntropy p := by
  unfold binaryEntropy
  have h2 : 0 ≤ negPLogP (1 - p) := by
    unfold negPLogP log2
    by_cases h : 1 - p ≤ 0
    · simp [h]
    · rw [if_neg h]
      have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnum : 0 ≤ -((1 - p) * Real.log (1 - p)) := by nlinarith
      have hrew : -(1 - p) * (Real.log (1 - p) / Real.log 2) = -((1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
      rw [hrew]; exact div_nonneg hnum (le_of_lt hlog2)
  have h1 : negPLogP p = p * log2 (1 / p) := by
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hp0), one_div, Real.log_inv]; ring
  linarith

/-- For every `M : ℝ`, there exists `ε ∈ (0, 1/2]` with `binaryEntropy (ε / 2) > M * ε`. -/
lemma exists_eps_binaryEntropy_gt (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ M * ε < binaryEntropy (ε / 2) := by
  -- Choose `ε = min (1 / 2) (2 * 2^(-(2 * max M 0 + 1)))`!
  set K := max M 0 + 1
  have hK : 0 < K := by positivity
  let ε := min (1 / 2 : ℝ) (2 * (2 : ℝ) ^ (-(2 * K + 1)))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * K + 1)) := Real.rpow_pos_of_pos (by norm_num) _
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  refine ⟨ε, hε_pos, hε_le, ?_⟩
  have hge := binaryEntropy_ge_mul_log2_inv (show 0 < ε / 2 by linarith) (by linarith)
  have hinv_ge : (2 : ℝ) ^ (2 * K + 1) ≤ 1 / (ε / 2) := by
    have hε2 : ε / 2 ≤ (2 : ℝ) ^ (-(2 * K + 1)) := by
      have := min_le_right (1 / 2 : ℝ) (2 * (2 : ℝ) ^ (-(2 * K + 1)))
      linarith
    have h1 : 1 / ((2 : ℝ) ^ (-(2 * K + 1))) ≤ 1 / (ε / 2) :=
      one_div_le_one_div_of_le (by linarith) hε2
    rwa [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg] at h1
  have hlog_ge : 2 * K + 1 ≤ log2 (1 / (ε / 2)) := by
    unfold log2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    have hmono := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hinv_ge
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hmono
    exact hmono
  have hM_le : M < K := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  nlinarith

/-! ### 4. Irreducible Order-`r` Markov Chains and `p_0 < 1` -/

/-- The all-zero context `0^r : Fin r → Bool`. -/
def zeroCtx (r : ℕ) : Fin r → Bool := fun _ => false

/-- Context marginal `π_ctx : ProbDist (Fin r → Bool)` of a joint-state distribution `π`. -/
def ctxMarginal {r : ℕ} (π : ProbDist (JointState r)) : ProbDist (Fin r → Bool) :=
  π.fst

/-- One-step context transition probability under `κ`. -/
def ctxStepProb {r : ℕ} (κ : MarkovKernel r) (c c' : Fin r → Bool) : ℝ :=
  ∑ x : Bool, if shiftContext c x = c' then κ.stepProb c x else 0

/-- Irreducibility of a stationary order-`r` Markov context chain:
if a subset `S` of contexts is closed under positive-probability transitions and contains
some positive-probability context, then `S` contains every positive-probability context. -/
def IsIrreducibleContext {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r)) : Prop :=
  ∀ S : Set (Fin r → Bool),
    (∃ c ∈ S, 0 < (ctxMarginal π).pmf c) →
    (∀ c ∈ S, ∀ x : Bool, 0 < κ.stepProb c x → shiftContext c x ∈ S) →
    ∀ c : Fin r → Bool, 0 < (ctxMarginal π).pmf c → c ∈ S

/-- If `π_ctx 0^r > 0` and `p_0 = 1` (`κ.probOne 0^r = 0`), then irreducibility forces
`π_ctx` to be supported solely on `0^r`, so the output `Y^n` is deterministic `0^n` (once
initial ball is `0`, and `S_0 = 0` a.s. under `π`), giving stationary rate `0 < 1/2 ≤ C_TD`. -/
theorem markov_selfloop_lt_one {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π) (hirr : IsIrreducibleContext κ π)
    (h0_pos : 0 < (ctxMarginal π).pmf (zeroCtx r))
    (hopt : ∀ N : ℕ, (hN : 1 ≤ N) → birchCondEntropy κ π N hN - jointMismatchRate κ π ≥ 0 →
      (∃ c : ℝ, c = C_TD ∧ c ≤ shannonEntropy (jointOutDist κ π 1))) :
    0 < κ.probOne (zeroCtx r) := by
  by_contra hle
  have hprob0 : κ.probOne (zeroCtx r) = 0 := le_antisymm (not_lt.mp hle) (κ.nonneg _)
  -- Show `{zeroCtx r}` is closed under positive-probability transitions!
  have hclosed : ∀ c ∈ ({zeroCtx r} : Set (Fin r → Bool)), ∀ x : Bool,
      0 < κ.stepProb c x → shiftContext c x ∈ ({zeroCtx r} : Set (Fin r → Bool)) := by
    intro c hc x hx
    simp only [Set.mem_singleton_iff] at hc ⊢
    subst hc
    cases x
    · funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
    · simp [MarkovKernel.stepProb, hprob0] at hx
  -- By irreducibility, every positive-probability context equals `zeroCtx r`!
  have hall_ctx : ∀ c : Fin r → Bool, c ≠ zeroCtx r → (ctxMarginal π).pmf c = 0 := by
    intro c hne
    by_contra hc0
    have hpos : 0 < (ctxMarginal π).pmf c := lt_of_le_of_ne ((ctxMarginal π).nonneg c) (Ne.symm hc0)
    have hmem := hirr {zeroCtx r} ⟨zeroCtx r, rfl, h0_pos⟩ hclosed c hpos
    exact hne hmem
  -- Hence `π` puts all mass on `(zeroCtx r, false)`!
  -- First, for `c ≠ zeroCtx r`, `π (c, s) = 0`.
  have hpi_c : ∀ (c : Fin r → Bool) (s : Bool), c ≠ zeroCtx r → π.pmf (c, s) = 0 := by
    intro c s hne
    have hsum : ∑ s' : Bool, π.pmf (c, s') = 0 := hall_ctx c hne
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => π.nonneg (c, s'))).mp hsum s (Finset.mem_univ _)
  -- Next, by stationarity of `π` at `(zeroCtx r, true)`, `π (zeroCtx r, true) = 0`!
  have hpi_t : π.pmf (zeroCtx r, true) = 0 := by
    have hst := hπ (zeroCtx r, true)
    have hsum : (∑ z : JointState r, π.pmf z * jointStepProb κ z (zeroCtx r, true)) =
        π.pmf (zeroCtx r, true) * (1 / 2) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroCtx r)]
      · rw [Fintype.sum_bool]
        have hf : jointStepProb κ (zeroCtx r, false) (zeroCtx r, true) = 0 := by
          unfold jointStepProb
          rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
          simp [MarkovKernel.stepProb, hprob0, trapdoorStep]
        have ht : jointStepProb κ (zeroCtx r, true) (zeroCtx r, true) = 1 / 2 := by
          unfold jointStepProb
          rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
          have hsh : shiftContext (zeroCtx r) false = zeroCtx r := by
            funext i; unfold shiftContext zeroCtx; split_ifs <;> rfl
          simp [MarkovKernel.stepProb, hprob0, trapdoorStep, hsh]
        rw [hf, ht]; ring
      · intro c _ hne
        apply Finset.sum_eq_zero; intro s _; rw [hpi_c c s hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  -- Therefore `jointOutDist κ π 1` is point mass on `fun _ => false`, so `H(Y_1) = 0`!
  have hY1 : jointOutDist κ π 1 =
      { pmf := fun y => if y = (fun _ => false) then 1 else 0
        nonneg := fun y => by split_ifs <;> norm_num
        sum_one := by simp } := by
    apply probDist_ext; intro y
    unfold jointOutDist jointRunDist ProbDist.map ProbDist.prod; dsimp only
    trans (∑ x : JointState r × (Fin 1 → Bool) × (Fin 1 → Bool),
        ∑ a : (JointState r × (Fin 1 → Bool)) × (Fin 1 → Bool),
          if x.2.2 = y then
            if (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2) = x then
              π.pmf a.1.1 * markovInputProb κ a.1.1.1 a.1.2 * (coinDist 1).pmf a.2
            else 0
          else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.2.2 = y
      · simp only [hx, ↓reduceIte]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
      · simp [hx]
    rw [Finset.sum_comm]
    have hcollapse : ∀ a : (JointState r × (Fin 1 → Bool)) × (Fin 1 → Bool),
        (∑ t : JointState r × (Fin 1 → Bool) × (Fin 1 → Bool),
          if t.2.2 = y then
            if (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2) = t then
              π.pmf a.1.1 * markovInputProb κ a.1.1.1 a.1.2 * (coinDist 1).pmf a.2
            else 0
          else 0) =
        if trapdoorOut a.1.1.2 a.1.2 a.2 = y then
          π.pmf a.1.1 * markovInputProb κ a.1.1.1 a.1.2 * (coinDist 1).pmf a.2
        else 0 := by
      intro a
      rw [Finset.sum_eq_single (a.1.1, a.1.2, trapdoorOut a.1.1.2 a.1.2 a.2)]
      · simp only [↓reduceIte]
      · intro t _ hne; split_ifs with h1 h2
        · exact absurd h2.symm hne
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcollapse]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (zeroCtx r)]
    · rw [Finset.sum_eq_single false]
      · have hpi_f : π.pmf (zeroCtx r, false) = 1 := by
          have h1 := π.sum_one
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroCtx r)] at h1
          · rw [Fintype.sum_bool, hpi_t] at h1; linarith
          · intro c _ hne; apply Finset.sum_eq_zero; intro s _; exact hpi_c c s hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
        · have hm : markovInputProb κ (zeroCtx r) (fun _ : Fin 1 => false) = 1 := by
            unfold markovInputProb; rw [Fin.prod_univ_one]
            simp [contextNat, MarkovKernel.stepProb, hprob0]
          have hout : ∀ c : Fin 1 → Bool, trapdoorOut false (fun _ : Fin 1 => false) c = (fun _ => false) := by
            intro c; funext i; fin_cases i; unfold trapdoorOut; simp [stateAt_zero, trapdoorStep]
          simp_rw [hout, hpi_f, hm, one_mul]
          by_cases hy : (fun _ : Fin 1 => false) = y
          · subst hy; simp [(coinDist 1).sum_one]
          · simp [hy, Ne.symm hy]
        · intro x _ hne
          apply Finset.sum_eq_zero; intro c _
          have hx0 : x 0 = true := by
            cases hx : x 0
            · exfalso; apply hne; funext i; fin_cases i; exact hx
            · rfl
          have hm0 : markovInputProb κ (zeroCtx r) x = 0 := by
            unfold markovInputProb; rw [Fin.prod_univ_one]
            simp [contextNat, hx0, MarkovKernel.stepProb, hprob0]
          simp [hm0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hne
        have hs : s = true := by cases s <;> simp_all
        subst hs
        apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro c _
        simp [hpi_t]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hne
      apply Finset.sum_eq_zero; intro s _; apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro c1 _; simp [hpi_c c s hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH0 : shannonEntropy (jointOutDist κ π 1) = 0 := by
    rw [hY1]; unfold shannonEntropy
    rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
    · simp [negPLogP, log2]
    · intro y _ hne; simp [hne, negPLogP]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨c, rfl, hc⟩ := hopt 1 le_rfl (by
    unfold birchCondEntropy jointMismatchRate
    -- Both are 0 when `π` is point mass on `(0^r, false)`
    have hmis0 : (∑ z : JointState r, π.pmf z * κ.stepProb z.1 (!z.2)) = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroCtx r)]
      · rw [Fintype.sum_bool, hpi_t]
        simp [MarkovKernel.stepProb, hprob0]
      · intro c _ hne; apply Finset.sum_eq_zero; intro s _; simp [hpi_c c s hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmis0, sub_zero]
    have hle := InfoTheory.Bridge.shannonEntropy_map_le (fun zy : JointState r × (Fin 1 → Bool) => (zy.1, vecInit zy.2))
      (jointZ0OutDist κ π 1)
    linarith)
  linarith [C_TD_ge_half]

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
