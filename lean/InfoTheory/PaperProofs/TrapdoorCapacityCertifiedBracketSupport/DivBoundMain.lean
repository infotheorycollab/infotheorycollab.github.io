import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ConvergenceFull

/-!
# Divergence Bound (`eq:div_bound`) and Full Support (Theorem 1(c))

This module proves:
- `thm_div_bound`: for any stationary capacity-achieving `P : StationaryJointProcess`,
  `n ≥ 1`, and test law `νPi : ProbDist (Bool × (Fin n → Bool))`,
  `AbsCont VPi (P.outDist n) ∧ klDivergence VPi (P.outDist n) ≤ n * C_TD - F_block νPi + 10`,
  where `VPi = Q_nu ((P.nu 0).fst.prod νPi.snd)`.
- `thm_convergence_c_full_support`: `0 < (P.outDist n).pmf y` for all `n ≥ 1` and `y`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Exact Mixture Chain Rule for the Trapdoor Channel -/

private lemma negPLogP_mul_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = b * negPLogP a + a * negPLogP b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [negPLogP]
  by_cases hb0 : b = 0
  · subst hb0; simp [negPLogP]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  unfold negPLogP log2
  rw [if_neg (not_le.mpr hab_pos), if_neg (not_le.mpr ha_pos), if_neg (not_le.mpr hb_pos),
    Real.log_mul ha0 hb0]
  ring

/-- Conditional entropy decomposition for any finite mixture `P_XY(a, b) = P_A(a) * K(a, b)`. -/
private lemma shannonEntropy_kernel_eq {α β : Type*} [Fintype α] [Fintype β]
    (P_A : ProbDist α) (K : α → ProbDist β) :
    let P_AB : ProbDist (α × β) :=
      { pmf := fun p => P_A.pmf p.1 * (K p.1).pmf p.2
        nonneg := fun p => mul_nonneg (P_A.nonneg p.1) ((K p.1).nonneg p.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (K _).sum_one, mul_one, P_A.sum_one] }
    shannonEntropy P_AB = shannonEntropy P_A + ∑ a : α, P_A.pmf a * shannonEntropy (K a) := by
  intro P_AB
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : α,
      (∑ b : β, negPLogP (P_A.pmf a * (K a).pmf b)) =
        negPLogP (P_A.pmf a) + P_A.pmf a * ∑ b : β, negPLogP ((K a).pmf b) := by
    intro a
    trans (∑ b : β, ((K a).pmf b * negPLogP (P_A.pmf a) + P_A.pmf a * negPLogP ((K a).pmf b)))
    · exact Finset.sum_congr rfl fun b _ => negPLogP_mul_eq _ _ (P_A.nonneg a) ((K a).nonneg b)
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, (K a).sum_one, one_mul, ← Finset.mul_sum]
  simp_rw [P_AB, h1, Finset.sum_add_distrib]

/-- Transition kernel of the trapdoor channel from initial state `s₀` for length `M`. -/
private noncomputable def trapdoorKernel (s₀ : Bool) (M : ℕ) (x : Fin M → Bool) :
    ProbDist (Fin M → Bool) :=
  (coinDist M).map (trapdoorOut s₀ x)

private lemma channelJointDist_pmf_eq_kernel (s₀ : Bool) {M : ℕ}
    (μX : ProbDist (Fin M → Bool)) (x y : Fin M → Bool) :
    (channelJointDist s₀ μX).pmf (x, y) = μX.pmf x * (trapdoorKernel s₀ M x).pmf y := by
  classical
  unfold channelJointDist trapdoorKernel ProbDist.map ProbDist.prod; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by simp only [Prod.mk.injEq, true_and]; split_ifs <;> ring
  · intro x' _ hne; apply Finset.sum_eq_zero; intro c _; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mutualInfo_channelJointDist_eq (s₀ : Bool) {M : ℕ}
    (μX : ProbDist (Fin M → Bool)) :
    mutualInfo (channelJointDist s₀ μX) =
      shannonEntropy (channelJointDist s₀ μX).snd -
        ∑ x : Fin M → Bool, μX.pmf x * shannonEntropy (trapdoorKernel s₀ M x) := by
  have hfst : (channelJointDist s₀ μX).fst = μX := by
    apply probDist_ext; intro x
    unfold ProbDist.fst; dsimp only
    simp_rw [channelJointDist_pmf_eq_kernel, ← Finset.mul_sum, (trapdoorKernel s₀ M x).sum_one, mul_one]
  have hH := shannonEntropy_kernel_eq μX (trapdoorKernel s₀ M)
  have hPeq : channelJointDist s₀ μX =
      { pmf := fun p => μX.pmf p.1 * (trapdoorKernel s₀ M p.1).pmf p.2
        nonneg := fun p => mul_nonneg (μX.nonneg p.1) ((trapdoorKernel s₀ M p.1).nonneg p.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (trapdoorKernel s₀ M _).sum_one, mul_one, μX.sum_one] } := by
    apply probDist_ext; intro ⟨x, y⟩; exact channelJointDist_pmf_eq_kernel s₀ μX x y
  unfold mutualInfo
  rw [hfst, hPeq, hH]; ring

/-- Exact mixture chain rule for the trapdoor channel:
`I(E; Y) + E_E[I(X; Y | E)] = I(X_mix; Y_mix)`. -/
lemma mutualInfo_channel_mixture {α : Type*} [Fintype α] (s₀ : Bool) {M : ℕ}
    (P_E : ProbDist α) (μ : α → ProbDist (Fin M → Bool)) :
    let mixX : ProbDist (Fin M → Bool) :=
      { pmf := fun x => ∑ e : α, P_E.pmf e * (μ e).pmf x
        nonneg := fun x => Finset.sum_nonneg fun e _ => mul_nonneg (P_E.nonneg e) ((μ e).nonneg x)
        sum_one := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (μ _).sum_one, mul_one, P_E.sum_one] }
    let jointEY : ProbDist (α × (Fin M → Bool)) :=
      { pmf := fun p => P_E.pmf p.1 * (channelJointDist s₀ (μ p.1)).snd.pmf p.2
        nonneg := fun p => mul_nonneg (P_E.nonneg p.1) ((channelJointDist s₀ (μ p.1)).snd.nonneg p.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (channelJointDist s₀ (μ _)).snd.sum_one, mul_one, P_E.sum_one] }
    mutualInfo jointEY + ∑ e : α, P_E.pmf e * mutualInfo (channelJointDist s₀ (μ e)) =
      mutualInfo (channelJointDist s₀ mixX) := by
  intro mixX jointEY
  have hfst : jointEY.fst = P_E := by
    apply probDist_ext; intro e
    unfold jointEY ProbDist.fst; dsimp only
    rw [← Finset.mul_sum, (channelJointDist s₀ (μ e)).snd.sum_one, mul_one]
  have hsnd : jointEY.snd = (channelJointDist s₀ mixX).snd := by
    apply probDist_ext; intro y
    unfold jointEY ProbDist.snd; dsimp only
    simp_rw [channelJointDist_pmf_eq_kernel]
    trans (∑ e : α, P_E.pmf e * ∑ x : Fin M → Bool, (μ e).pmf x * (trapdoorKernel s₀ M x).pmf y)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rfl
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = (∑ e : α, P_E.pmf e * (μ e).pmf x) * (trapdoorKernel s₀ M x).pmf y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by ring
  have hH_EY := shannonEntropy_kernel_eq P_E (fun e => (channelJointDist s₀ (μ e)).snd)
  have hMI_EY : mutualInfo jointEY =
      shannonEntropy (channelJointDist s₀ mixX).snd -
        ∑ e : α, P_E.pmf e * shannonEntropy (channelJointDist s₀ (μ e)).snd := by
    unfold mutualInfo
    rw [hfst, hsnd]
    change shannonEntropy P_E + shannonEntropy (channelJointDist s₀ mixX).snd - shannonEntropy jointEY = _
    rw [hH_EY]; ring
  rw [hMI_EY, mutualInfo_channelJointDist_eq]
  simp_rw [mutualInfo_channelJointDist_eq, mul_sub, Finset.sum_sub_distrib]
  have hcond : (∑ e : α, P_E.pmf e * ∑ x : Fin M → Bool, (μ e).pmf x * shannonEntropy (trapdoorKernel s₀ M x)) =
      ∑ x : Fin M → Bool, mixX.pmf x * shannonEntropy (trapdoorKernel s₀ M x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = (∑ e : α, P_E.pmf e * (μ e).pmf x) * shannonEntropy (trapdoorKernel s₀ M x)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => by ring
  linarith

/-! ### 2. Product-Bernoulli Helpers for the Flag Process -/

/-- Expected number of `true` flags under `bernVecDist N p` is `N * p`. -/
lemma bernVecDist_expected_count_true {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ e : Fin N → Bool, (bernVecDist N p hp0 hp1).pmf e * ((List.ofFn e).count true : ℝ) =
      (N : ℝ) * p := by
  have hcount : ∀ e : Fin N → Bool,
      ((List.ofFn e).count true : ℝ) = ∑ j : Fin N, if e j = true then (1 : ℝ) else 0 := by
    intro e
    have hnat : (List.ofFn e).count true = ∑ j : Fin N, if e j = true then 1 else 0 := by
      rw [List.count_eq_countP]
      induction N with
      | zero => simp
      | succ k ih =>
        rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih (fun i => e i.succ)]
        cases e 0 <;> simp [Nat.add_comm]
    rw [hnat]; push_cast; rfl
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin N,
      (∑ e : Fin N → Bool, (bernVecDist N p hp0 hp1).pmf e * if e j = true then (1 : ℝ) else 0) = p := by
    intro j
    have hm := congrArg (fun Q => Q.pmf true) (bernVecDist_marginal hp0 hp1 j)
    unfold ProbDist.map ProbDist.bernoulli at hm; dsimp only at hm
    rw [if_pos rfl] at hm
    trans (∑ e : Fin N → Bool, if e j = true then (bernVecDist N p hp0 hp1).pmf e else 0)
    · exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    · exact (Finset.sum_congr rfl fun e _ => by by_cases h : e j = true <;> simp [h]).trans hm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Conditional weight of `e_{-j}` under `bernVecDist N p`, independent of coordinate `j`. -/
private noncomputable def bernCondWeight {N : ℕ} (p : ℝ) (j : Fin N) (e : Fin N → Bool) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, if e i then p else 1 - p

private lemma bernCondWeight_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin N) (e : Fin N → Bool) : 0 ≤ bernCondWeight p j e := by
  unfold bernCondWeight
  exact Finset.prod_nonneg fun i _ => by cases e i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> [linarith; exact hp0]

private lemma bernVecDist_pmf_split {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin N) (e : Fin N → Bool) :
    (bernVecDist N p hp0 hp1).pmf e =
      (if e j then p else 1 - p) * bernCondWeight p j e := by
  unfold bernVecDist bernCondWeight; dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun i => if e i then p else 1 - p) (Finset.mem_univ j)]

private lemma sum_bernCondWeight_eq_one {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin N) (b : Bool) :
    ∑ e : Fin N → Bool, (if e j = b then bernCondWeight p j e else 0) = 1 := by
  have hm := congrArg (fun Q => Q.pmf b) (bernVecDist_marginal (le_of_lt hp0) (le_of_lt hp1) j)
  unfold ProbDist.map ProbDist.bernoulli at hm; dsimp only at hm
  have hpb_pos : 0 < (if b = true then p else 1 - p) := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> [linarith; exact hp0]
  have hmul : (if b = true then p else 1 - p) *
      (∑ e : Fin N → Bool, if e j = b then bernCondWeight p j e else 0) =
      if b = true then p else 1 - p := by
    rw [Finset.mul_sum]
    trans (∑ e : Fin N → Bool, if e j = b then (bernVecDist N p (le_of_lt hp0) (le_of_lt hp1)).pmf e else 0)
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e j = b
      · rw [if_pos h, if_pos h, bernVecDist_pmf_split (le_of_lt hp0) (le_of_lt hp1) j e, h]
      · rw [if_neg h, if_neg h, mul_zero]
    · rw [← hm]; exact Finset.sum_congr rfl fun e _ => by by_cases h : e j = b <;> simp [h]
  exact mul_left_cancel₀ (ne_of_gt hpb_pos) (by linarith)

/-- Probability that coordinate `i ≠ j` is `true` conditioned on `e j = b` is `p`. -/
private lemma sum_bernCondWeight_coord_true {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j i : Fin N) (hij : i ≠ j) (b : Bool) :
    ∑ e : Fin N → Bool, (if e j = b ∧ e i = true then bernCondWeight p j e else 0) = p := by
  -- Use the involution flipping coordinate `i`!
  let flipI : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun e => Function.update e i (!e i)
      invFun := fun e => Function.update e i (!e i)
      left_inv := fun e => funext fun k => by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun e => funext fun k => by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  have hsplit : ∀ e : Fin N → Bool,
      bernCondWeight p j e =
        (if e i then p else 1 - p) * ∏ k ∈ (Finset.univ.erase j).erase i, if e k then p else 1 - p := by
    intro e
    unfold bernCondWeight
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => if e k then p else 1 - p)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  have h1 := sum_bernCondWeight_eq_one hp0 hp1 j b
  have hpair : ∑ e : Fin N → Bool, (if e j = b ∧ e i = true then bernCondWeight p j e else 0) =
      p * ∑ e : Fin N → Bool, (if e j = b ∧ e i = true then
        ∏ k ∈ (Finset.univ.erase j).erase i, if e k then p else 1 - p else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e j = b ∧ e i = true
    · rw [if_pos h, if_pos h, hsplit e, h.2]; simp
    · rw [if_neg h, if_neg h, mul_zero]
  have hpairF : ∑ e : Fin N → Bool, (if e j = b ∧ e i = false then bernCondWeight p j e else 0) =
      (1 - p) * ∑ e : Fin N → Bool, (if e j = b ∧ e i = true then
        ∏ k ∈ (Finset.univ.erase j).erase i, if e k then p else 1 - p else 0) := by
    rw [← Fintype.sum_equiv flipI _ _ (fun _ => rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfj : flipI e j = e j := by simp [flipI, hij.symm]
    have hfi : flipI e i = !e i := by simp [flipI]
    have hprod : (∏ k ∈ (Finset.univ.erase j).erase i, if flipI e k then p else 1 - p) =
        ∏ k ∈ (Finset.univ.erase j).erase i, if e k then p else 1 - p := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [flipI, hki]
    by_cases h : e j = b ∧ e i = true
    · have hf : flipI e j = b ∧ flipI e i = false := by rw [hfj, hfi, h.1, h.2]; simp
      rw [if_pos hf, if_pos h, hsplit (flipI e), hfi, h.2, hprod]; simp
    · have hf : ¬ (flipI e j = b ∧ flipI e i = false) := by
        intro ⟨h1, h2⟩; rw [hfj] at h1; rw [hfi] at h2
        exact h ⟨h1, by cases he : e i <;> simp_all⟩
      rw [if_neg hf, if_neg h, mul_zero]
  have hsum_both : (∑ e : Fin N → Bool, if e j = b ∧ e i = true then bernCondWeight p j e else 0) +
      (∑ e : Fin N → Bool, if e j = b ∧ e i = false then bernCondWeight p j e else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hj : e j = b
    · cases hi : e i <;> simp [hj, hi]
    · simp [hj]
  set S := ∑ e : Fin N → Bool, (if e j = b ∧ e i = true then
    ∏ k ∈ (Finset.univ.erase j).erase i, if e k then p else 1 - p else 0)
  have hS : S = 1 := by linarith
  rw [hpair, hS, mul_one]

/-- Union bound: conditioned on `e j = b`, the probability that at least one of the `b_win`
preceding flags `j - b_win, ..., j - 1` is `true` is at most `b_win * p`. -/
lemma sum_bernCondWeight_bad_le {N b_win : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin N) (hbj : b_win ≤ j.1) (b : Bool) :
    ∑ e : Fin N → Bool,
      (if e j = b ∧ ¬ (∀ i : Fin b_win, e ⟨j.1 - b_win + i.1, by omega⟩ = false) then
        bernCondWeight p j e else 0) ≤ (b_win : ℝ) * p := by
  classical
  calc ∑ e : Fin N → Bool,
        (if e j = b ∧ ¬ (∀ i : Fin b_win, e ⟨j.1 - b_win + i.1, by omega⟩ = false) then
          bernCondWeight p j e else 0)
      ≤ ∑ e : Fin N → Bool, ∑ i : Fin b_win,
          (if e j = b ∧ e ⟨j.1 - b_win + i.1, by omega⟩ = true then bernCondWeight p j e else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases h : e j = b ∧ ¬ (∀ i : Fin b_win, e ⟨j.1 - b_win + i.1, by omega⟩ = false)
        · rw [if_pos h]
          push_neg at h
          obtain ⟨hjb, i0, hi0⟩ := h
          have hi0_true : e ⟨j.1 - b_win + i0.1, by omega⟩ = true := by
            cases he : e ⟨j.1 - b_win + i0.1, by omega⟩
            · exact absurd he hi0
            · rfl
          have hle := Finset.single_le_sum (f := fun i : Fin b_win =>
              if e j = b ∧ e ⟨j.1 - b_win + i.1, by omega⟩ = true then bernCondWeight p j e else 0)
            (fun i _ => by split_ifs <;> [exact bernCondWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) j e; exact le_rfl])
            (Finset.mem_univ i0)
          rw [if_pos ⟨hjb, hi0_true⟩] at hle
          exact hle
        · rw [if_neg h]
          exact Finset.sum_nonneg fun i _ => by
            split_ifs <;> [exact bernCondWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) j e; exact le_rfl]
    _ = ∑ i : Fin b_win, ∑ e : Fin N → Bool,
          (if e j = b ∧ e ⟨j.1 - b_win + i.1, by omega⟩ = true then bernCondWeight p j e else 0) :=
        Finset.sum_comm
    _ = ∑ _i : Fin b_win, p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (⟨j.1 - b_win + i.1, by omega⟩ : Fin N) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        exact sum_bernCondWeight_coord_true hp0 hp1 j ⟨j.1 - b_win + i.1, by omega⟩ hne b
    _ = (b_win : ℝ) * p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 3. The Divergence Bound (`eq:div_bound`) -/

private lemma reindexDist_nu_snd {a c : ℕ} (h : a = c) (P : StationaryJointProcess) :
    reindexDist h (P.nu a).snd = (P.nu c).snd := by
  subst h; exact reindexDist_rfl _

private lemma reindexDist_symm_cancel {a c : ℕ} (h : a = c) (Q : ProbDist (Fin c → Bool)) :
    reindexDist h (reindexDist h.symm Q) = Q := by
  subst h; rw [reindexDist_rfl, reindexDist_rfl]

set_option maxHeartbeats 800000 in
/-- **Divergence bound (`eq:div_bound` in Theorem 1(c)):**
For any stationary capacity-achieving process `P`, block length `n ≥ 1`, and test law
`νPi : ProbDist (Bool × (Fin n → Bool))`, letting `VPi = Q_nu ((P.nu 0).fst.prod νPi.snd)`,
we have `VPi ≪ P.outDist n` and
`D(VPi ‖ P.outDist n) ≤ n * C_TD - F_block νPi + 10`. -/
theorem thm_div_bound {n : ℕ} (hn : 1 ≤ n) (P : StationaryJointProcess)
    (hopt : P.statRate = C_TD) (νPi : ProbDist (Bool × (Fin n → Bool))) :
    let VPi := Q_nu ((P.nu 0).fst.prod νPi.snd)
    AbsCont VPi (P.outDist n) ∧
      klDivergence VPi (P.outDist n) ≤ (n : ℝ) * C_TD - F_block νPi + 10 := by
  classical
  intro VPi
  set U := P.outDist n
  set B := (n : ℝ) * C_TD - F_block νPi + 10
  apply klDivergence_lsc_finite VPi U B
  intro ε hε
  -- Step 1: Choose lookback window `b ≥ 1` with `(1/2)^(b * n) ≤ ε / 4`
  obtain ⟨b0, hb0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set b := max b0 1
  have hb1 : 1 ≤ b := le_max_right b0 1
  have hmix : (1 / 2 : ℝ) ^ (b * n) ≤ ε / 4 := by
    have hbn : b0 ≤ b * n := by
      have : b0 ≤ b := le_max_left b0 1
      nlinarith
    calc (1 / 2 : ℝ) ^ (b * n) ≤ (1 / 2 : ℝ) ^ b0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hbn
      _ ≤ ε / 4 := le_of_lt hb0
  -- Step 2: Choose flag probability `p ∈ (0, 1)` with `p ≤ ε / 4` and `b * p ≤ ε / 4`
  set p := min (1 / 2 : ℝ) (ε / (4 * ((b : ℝ) + 1)))
  have hp0 : 0 < p := lt_min (by norm_num) (by positivity)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hp_le : p ≤ ε / (4 * ((b : ℝ) + 1)) := min_le_right _ _
  have hbp_le : (b : ℝ) * p ≤ ε / 4 := by
    have h1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    calc (b : ℝ) * p ≤ (b : ℝ) * (ε / (4 * ((b : ℝ) + 1))) := by gcongr
      _ ≤ ((b : ℝ) + 1) * (ε / (4 * ((b : ℝ) + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp [ne_of_gt h1]
  have hp_eps : p ≤ ε / 4 := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
    calc p ≤ ε / (4 * ((b : ℝ) + 1)) := hp_le
      _ ≤ ε / (4 * 1) := by gcongr
      _ = ε / 4 := by ring
  -- Step 3: Choose `N ≥ b + 1` large enough that the normalized upper bound is `≤ B + ε`!
  -- Using `C_n_tendsto_C_TD false`: `C_n false (N * n) → C_TD` as `N → ∞`.
  have hlim_seq : Filter.Tendsto (fun N : ℕ =>
      ((N : ℝ) / ((N - b : ℕ) : ℝ)) *
        ((n : ℝ) * (C_n false (N * n) - C_TD) / p + 5 / ((N : ℝ) * p) + B))
      Filter.atTop (nhds B) := by
    have hCn : Filter.Tendsto (fun N : ℕ => C_n false (N * n)) Filter.atTop (nhds C_TD) := by
      have hmul : Filter.Tendsto (fun N : ℕ => N * n) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro k; exact ⟨k, fun N hN => by nlinarith⟩
      exact (C_n_tendsto_C_TD false).comp hmul
    have hterm1 : Filter.Tendsto (fun N : ℕ => (n : ℝ) * (C_n false (N * n) - C_TD) / p)
        Filter.atTop (nhds 0) := by
      have h := ((hCn.sub (tendsto_const_nhds (x := C_TD))).const_mul (n : ℝ)).div_const p
      simpa using h
    have hterm2 : Filter.Tendsto (fun N : ℕ => 5 / ((N : ℝ) * p)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * p) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hp0 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    have hratio : Filter.Tendsto (fun N : ℕ => (N : ℝ) / ((N - b : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
      have hev : ∀ᶠ N : ℕ in Filter.atTop,
          (N : ℝ) / ((N - b : ℕ) : ℝ) = (1 - (b : ℝ) / (N : ℝ))⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop (b + 1)] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hNb_cast : ((N - b : ℕ) : ℝ) = (N : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
        rw [hNb_cast]
        have hNb_pos : (0 : ℝ) < (N : ℝ) - (b : ℝ) := by
          have : (b : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        field_simp [ne_of_gt hN_pos, ne_of_gt hNb_pos]
      have hinv : Filter.Tendsto (fun N : ℕ => (1 - (b : ℝ) / (N : ℝ))⁻¹) Filter.atTop (nhds 1) := by
        have hbN : Filter.Tendsto (fun N : ℕ => (b : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1sub : Filter.Tendsto (fun N : ℕ => 1 - (b : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds.sub hbN)
        simpa using h1sub.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      exact hinv.congr' (hev.mono fun _ h => h.symm)
    have hsum : Filter.Tendsto (fun N : ℕ =>
        (n : ℝ) * (C_n false (N * n) - C_TD) / p + 5 / ((N : ℝ) * p) + B)
        Filter.atTop (nhds B) := by
      simpa using (hterm1.add hterm2).add tendsto_const_nhds
    simpa using hratio.mul hsum
  have hev_bound : ∀ᶠ N : ℕ in Filter.atTop,
      ((N : ℝ) / ((N - b : ℕ) : ℝ)) *
        ((n : ℝ) * (C_n false (N * n) - C_TD) / p + 5 / ((N : ℝ) * p) + B) < B + ε :=
    hlim_seq.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN_bound⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop (b + 1)).and hev_bound)
  have hN_ge : b + 1 ≤ N := (hN_bound N le_rfl).1
  have hN_lt : ((N : ℝ) / ((N - b : ℕ) : ℝ)) *
      ((n : ℝ) * (C_n false (N * n) - C_TD) / p + 5 / ((N : ℝ) * p) + B) < B + ε :=
    (hN_bound N le_rfl).2
  -- Step 4: Construct `jointEY` for `(N, p)` and bound `I(E; Y)` from above!
  let P_E := bernVecDist N p (le_of_lt hp0) (le_of_lt hp1)
  let μ : (Fin N → Bool) → ProbDist (Fin (N * n) → Bool) := flagInputDist n P νPi
  let mixX : ProbDist (Fin (N * n) → Bool) :=
    { pmf := fun x => ∑ e : Fin N → Bool, P_E.pmf e * (μ e).pmf x
      nonneg := fun x => Finset.sum_nonneg fun e _ => mul_nonneg (P_E.nonneg e) ((μ e).nonneg x)
      sum_one := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, (μ _).sum_one, mul_one, P_E.sum_one] }
  let jointEY : ProbDist ((Fin N → Bool) × (Fin (N * n) → Bool)) :=
    { pmf := fun q => P_E.pmf q.1 * (channelJointDist false (μ q.1)).snd.pmf q.2
      nonneg := fun q => mul_nonneg (P_E.nonneg q.1) ((channelJointDist false (μ q.1)).snd.nonneg q.2)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (channelJointDist false (μ _)).snd.sum_one, mul_one, P_E.sum_one] }
  have hchain := mutualInfo_channel_mixture false P_E μ
  -- `mutualInfo (channelJointDist false mixX) ≤ (N * n) * C_n false (N * n)`
  have hcap : mutualInfo (channelJointDist false mixX) ≤ ((N * n : ℕ) : ℝ) * C_n false (N * n) :=
    mutualInfo_le_mul_C_n (by nlinarith : 0 < N * n) false mixX
  -- Expectation of `flagInputDist_joining_lb` over `P_E`:
  have hjoin_exp :
      (N : ℝ) * (n : ℝ) * C_TD - 5 - (N : ℝ) * p * B ≤
        ∑ e : Fin N → Bool, P_E.pmf e * mutualInfo (channelJointDist false (μ e)) := by
    have hpt : ∀ e : Fin N → Bool,
        (N : ℝ) * (n : ℝ) * C_TD - 5 - ((List.ofFn e).count true : ℝ) * B ≤
          mutualInfo (channelJointDist false (μ e)) := by
      intro e
      have hj := flagInputDist_joining_lb hn P hopt νPi e
      dsimp only at hj
      have hcle : (List.ofFn e).count true ≤ N := by
        calc (List.ofFn e).count true ≤ (List.ofFn e).length := List.count_le_length
          _ = N := List.length_ofFn
      have hsub_cast : ((N - (List.ofFn e).count true : ℕ) : ℝ) =
          (N : ℝ) - ((List.ofFn e).count true : ℝ) := Nat.cast_sub hcle
      rw [hsub_cast] at hj
      change _ ≤ mutualInfo (channelJointDist false (flagInputDist n P νPi e))
      linarith
    calc (N : ℝ) * (n : ℝ) * C_TD - 5 - (N : ℝ) * p * B
        = ∑ e : Fin N → Bool, P_E.pmf e * ((N : ℝ) * (n : ℝ) * C_TD - 5 -
            ((List.ofFn e).count true : ℝ) * B) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P_E.sum_one, one_mul]
          have hexp := bernVecDist_expected_count_true (N := N) (le_of_lt hp0) (le_of_lt hp1)
          have h2 : (∑ e : Fin N → Bool, P_E.pmf e * (((List.ofFn e).count true : ℝ) * B)) =
              (N : ℝ) * p * B := by
            trans ((∑ e : Fin N → Bool, P_E.pmf e * ((List.ofFn e).count true : ℝ)) * B)
            · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
            · rw [hexp]
          linarith
      _ ≤ ∑ e : Fin N → Bool, P_E.pmf e * mutualInfo (channelJointDist false (μ e)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpt e) (P_E.nonneg e)
  have hMI_upper : mutualInfo jointEY ≤
      (N : ℝ) * (n : ℝ) * (C_n false (N * n) - C_TD) + 5 + (N : ℝ) * p * B := by
    push_cast at hcap
    linarith
  -- Step 5: Superadditivity of `I(E; Y)` across cells `j ∈ Fin N`, then pick minimum over `j ≥ b`!
  let cellSlice : Fin N → (Fin (N * n) → Bool) → (Fin n → Bool) :=
    fun j y => vecSlice y (j.1 * n) (by nlinarith [j.2])
  have hfst_EY : jointEY.fst = P_E := by
    apply probDist_ext; intro e
    unfold jointEY ProbDist.fst; dsimp only
    rw [← Finset.mul_sum, (channelJointDist false (μ e)).snd.sum_one, mul_one]
  have hsuper := mutualInfo_bernVec_superadd (le_of_lt hp0) (le_of_lt hp1) jointEY hfst_EY cellSlice
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => b ≤ j.1
  have hS_card : S.card = N - b := by
    have hbij : S.card = (Finset.Ico b N).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨hbk, hkN⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, hS_card]; omega
  have hsum_S : ∑ j ∈ S, mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2))) ≤
      mutualInfo jointEY := by
    calc ∑ j ∈ S, mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2)))
        ≤ ∑ j : Fin N, mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2))) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => InfoTheory.Bridge.mutualInfo_nonneg _
      _ ≤ mutualInfo jointEY := hsuper
  obtain ⟨j, hjS, hj_min⟩ := Finset.exists_min_image S
    (fun j => mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2)))) hS_ne
  have hbj : b ≤ j.1 := (Finset.mem_filter.mp hjS).2
  have hNb_pos : (0 : ℝ) < ((N - b : ℕ) : ℝ) := by
    have : 0 < N - b := by omega
    exact_mod_cast this
  have hMI_j : mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2))) ≤
      mutualInfo jointEY / ((N - b : ℕ) : ℝ) := by
    rw [le_div_iff₀ hNb_pos]
    calc mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2))) * ((N - b : ℕ) : ℝ)
        = ∑ _i ∈ S, mutualInfo (jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2))) := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, mutualInfo (jointEY.map (fun eb => (eb.1 i, cellSlice i eb.2))) :=
          Finset.sum_le_sum fun i hi => hj_min i hi
      _ ≤ mutualInfo jointEY := hsum_S
  -- Step 6: Express `(E_j, Y_j)` as binary mixture of `V₁` and `V₀` with weight `p`!
  let cellOut : (Fin N → Bool) → ProbDist (Fin n → Bool) :=
    fun e => (channelJointDist false (μ e)).snd.map (cellSlice j)
  let V₁ : ProbDist (Fin n → Bool) :=
    { pmf := fun y => ∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e * (cellOut e).pmf y else 0
      nonneg := fun y => Finset.sum_nonneg fun e _ => by
        split_ifs <;> [exact mul_nonneg (bernCondWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) j e)
          ((cellOut e).nonneg y); exact le_rfl]
      sum_one := by
        rw [Finset.sum_comm]
        trans (∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e else 0)
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : e j = true
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, (cellOut e).sum_one, mul_one]
          · simp [h]
        · exact sum_bernCondWeight_eq_one hp0 hp1 j true }
  let V₀ : ProbDist (Fin n → Bool) :=
    { pmf := fun y => ∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e * (cellOut e).pmf y else 0
      nonneg := fun y => Finset.sum_nonneg fun e _ => by
        split_ifs <;> [exact mul_nonneg (bernCondWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) j e)
          ((cellOut e).nonneg y); exact le_rfl]
      sum_one := by
        rw [Finset.sum_comm]
        trans (∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e else 0)
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : e j = false
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, (cellOut e).sum_one, mul_one]
          · simp [h]
        · exact sum_bernCondWeight_eq_one hp0 hp1 j false }
  let M : ProbDist (Fin n → Bool) :=
    { pmf := fun y => p * V₁.pmf y + (1 - p) * V₀.pmf y
      nonneg := fun y => add_nonneg (mul_nonneg (le_of_lt hp0) (V₁.nonneg y))
        (mul_nonneg (by linarith) (V₀.nonneg y))
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, V₁.sum_one, V₀.sum_one]; ring }
  let P_BY : ProbDist (Bool × (Fin n → Bool)) :=
    { pmf := fun ⟨bl, y⟩ => if bl then p * V₁.pmf y else (1 - p) * V₀.pmf y
      nonneg := fun ⟨bl, y⟩ => by
        cases bl <;> dsimp only
        · exact mul_nonneg (by linarith) (V₀.nonneg y)
        · exact mul_nonneg (le_of_lt hp0) (V₁.nonneg y)
      sum_one := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, V₁.sum_one, V₀.sum_one]; ring }
  have hPBY_eq : jointEY.map (fun eb => (eb.1 j, cellSlice j eb.2)) = P_BY := by
    apply probDist_ext; intro ⟨bl, y⟩
    unfold ProbDist.map jointEY P_BY; dsimp only
    rw [Fintype.sum_prod_type]
    have hsplit_y : ∀ e : Fin N → Bool,
        (∑ yN : Fin (N * n) → Bool,
          if (e j, cellSlice j yN) = (bl, y) then
            P_E.pmf e * (channelJointDist false (μ e)).snd.pmf yN
          else 0) =
        if e j = bl then P_E.pmf e * (cellOut e).pmf y else 0 := by
      intro e
      by_cases he : e j = bl
      · rw [if_pos he]
        unfold cellOut ProbDist.map; dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun yN _ => ?_
        simp only [Prod.mk.injEq, he, true_and]; split_ifs <;> ring
      · rw [if_neg he]
        apply Finset.sum_eq_zero; intro yN _; simp [Prod.mk.injEq, he]
    simp_rw [hsplit_y]
    cases bl
    · dsimp only [V₀]; simp only [↓reduceIte, Bool.false_eq_true]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e j = false
      · rw [if_pos he, if_pos he, bernVecDist_pmf_split (le_of_lt hp0) (le_of_lt hp1) j e, he]
        simp [mul_assoc]
      · rw [if_neg he, if_neg he, mul_zero]
    · dsimp only [V₁]; simp only [↓reduceIte]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e j = true
      · rw [if_pos he, if_pos he, bernVecDist_pmf_split (le_of_lt hp0) (le_of_lt hp1) j e, he]
        simp [mul_assoc]
      · rw [if_neg he, if_neg he, mul_zero]
  have hKL_le : klDivergence V₁ M ≤ B + ε := by
    have hbm := binary_mixture_MI_ge_kl hp0 hp1 V₁ V₀
    dsimp only at hbm
    have hMI_PBY : p * klDivergence V₁ M ≤ mutualInfo P_BY := hbm
    rw [← hPBY_eq] at hMI_PBY
    have h1 : p * klDivergence V₁ M ≤
        ((N : ℝ) * (n : ℝ) * (C_n false (N * n) - C_TD) + 5 + (N : ℝ) * p * B) / ((N - b : ℕ) : ℝ) :=
      le_trans hMI_PBY (le_trans hMI_j (div_le_div_of_nonneg_right hMI_upper (le_of_lt hNb_pos)))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have h2 : klDivergence V₁ M ≤
        ((N : ℝ) / ((N - b : ℕ) : ℝ)) *
          ((n : ℝ) * (C_n false (N * n) - C_TD) / p + 5 / ((N : ℝ) * p) + B) := by
      rw [← mul_le_mul_iff_right₀ hp0]
      calc p * klDivergence V₁ M
          ≤ ((N : ℝ) * (n : ℝ) * (C_n false (N * n) - C_TD) + 5 + (N : ℝ) * p * B) / ((N - b : ℕ) : ℝ) := h1
        _ = p * (((N : ℝ) / ((N - b : ℕ) : ℝ)) *
              ((n : ℝ) * (C_n false (N * n) - C_TD) / p + 5 / ((N : ℝ) * p) + B)) := by
            field_simp [ne_of_gt hp0, ne_of_gt hN_pos, ne_of_gt hNb_pos]
    linarith
  have hAbs : AbsCont V₁ M := fun y hMy => by
    have h1 : 0 ≤ p * V₁.pmf y := mul_nonneg (le_of_lt hp0) (V₁.nonneg y)
    have h2 : 0 ≤ (1 - p) * V₀.pmf y := mul_nonneg (by linarith) (V₀.nonneg y)
    have hpV1 : p * V₁.pmf y = 0 := by
      have : p * V₁.pmf y + (1 - p) * V₀.pmf y = 0 := hMy
      linarith
    exact (mul_eq_zero.mp hpV1).resolve_left (ne_of_gt hp0)
  -- Step 7: Pointwise closeness `|V₁.pmf y - VPi.pmf y| ≤ ε` and `|M.pmf y - U.pmf y| ≤ ε`!
  have hcell_good : ∀ (e : Fin N → Bool),
      (∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false) →
      (e j = false → ∀ y : Fin n → Bool, |(cellOut e).pmf y - U.pmf y| ≤ (1 / 2 : ℝ) ^ (b * n)) ∧
      (e j = true → ∀ y : Fin n → Bool, |(cellOut e).pmf y - VPi.pmf y| ≤ (1 / 2 : ℝ) ^ (b * n)) := by
    intro e hzeros
    have hlb := flagInputDist_lookback_slice hb1 P νPi e j hbj hzeros
    have hbound_bn : (j.1 - b) * n + (b * n + n) ≤ N * n := by
      have h1 : j.1 - b + (b + 1) ≤ N := by omega
      calc (j.1 - b) * n + (b * n + n) = (j.1 - b + (b + 1)) * n := by ring
        _ ≤ N * n := Nat.mul_le_mul_right n h1
    constructor
    · intro hej y
      have hmarg_raw := hlb.1 hej
      have hcast_len : (b + 1) * n = b * n + n := by ring
      have hmarg : (μ e).map (fun x => vecSlice (k := b * n + n) x ((j.1 - b) * n) hbound_bn) =
          (P.nu (b * n + n)).snd := by
        have h1 := congrArg (reindexDist hcast_len) hmarg_raw
        rw [reindexDist_nu_snd hcast_len P] at h1
        rw [← h1]; unfold reindexDist; rw [probDist_map_comp]; congr 1
      have hmix_e := trapdoor_lookback_mixing (M := N * n) (k := (j.1 - b) * n) (m := b * n) (n := n)
        hbound_bn false (μ e) (P.nu (b * n + n)) hmarg y
      have hidx_eq : (j.1 - b) * n + b * n = j.1 * n := by
        calc (j.1 - b) * n + b * n = (j.1 - b + b) * n := by ring
          _ = j.1 * n := by rw [Nat.sub_add_cancel hbj]
      have hLHS_eq : ((channelJointDist false (μ e)).snd.map
          (fun yM => vecSlice yM ((j.1 - b) * n + b * n) (by omega : (j.1 - b) * n + b * n + n ≤ N * n))).pmf y =
          (cellOut e).pmf y := by
        congr 1; unfold cellOut cellSlice; congr 1; funext yM; funext i
        unfold vecSlice; congr 1; apply Fin.ext; dsimp only; omega
      have hRHS_eq : ((Q_nu (P.nu (b * n + n))).map (fun ymn => vecSlice ymn (b * n) (le_refl _))).pmf y =
          U.pmf y := congrArg (fun Q => Q.pmf y) (P.outDist_slice (b * n) n)
      rw [hLHS_eq, hRHS_eq] at hmix_e
      exact hmix_e
    · intro hej y
      have hmarg_raw := hlb.2 hej
      have hcast_len : (b + 1) * n = b * n + n := by ring
      have hmarg_concat : (μ e).map (fun x => vecSlice (k := b * n + n) x ((j.1 - b) * n) hbound_bn) =
          concatDist (P.nu (b * n)).snd νPi.snd := by
        have h1 := congrArg (reindexDist hcast_len) hmarg_raw
        rw [reindexDist_symm_cancel hcast_len] at h1
        rw [← h1]; unfold reindexDist; rw [probDist_map_comp]; congr 1
      have ho := P.out_after_prefix_indep (b * n) n νPi
      set ν_j : ProbDist (Bool × (Fin (b * n + n) → Bool)) :=
        { pmf := fun ⟨bl, x⟩ =>
            (P.nu (b * n)).pmf (bl, vecPrefix x (Nat.le_add_right (b * n) n)) *
              νPi.snd.pmf (vecSlice x (b * n) (le_refl (b * n + n)))
          nonneg := fun _ => mul_nonneg ((P.nu (b * n)).nonneg _) (νPi.snd.nonneg _)
          sum_one := by
            let e : ((Bool × (Fin (b * n) → Bool)) × (Fin n → Bool)) ≃ (Bool × (Fin (b * n + n) → Bool)) :=
              { toFun := fun ⟨⟨bl, x1⟩, x2⟩ => (bl, vecAppend x1 x2)
                invFun := fun ⟨bl, x⟩ => ((bl, vecPrefix x (Nat.le_add_right (b * n) n)), vecSlice x (b * n) (le_refl (b * n + n)))
                left_inv := fun ⟨⟨bl, x1⟩, x2⟩ => Prod.ext (Prod.ext rfl (funext fun i => by
                  change (if h : i.1 < b * n then x1 ⟨i.1, h⟩ else _) = x1 i; rw [dif_pos i.2]))
                  (funext fun i => by
                    have hnot : ¬ (b * n + i.1 < b * n) := by omega
                    change (if h : b * n + i.1 < b * n then _ else x2 ⟨b * n + i.1 - b * n, by omega⟩) = x2 i
                    rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega)
                right_inv := fun ⟨bl, x⟩ => Prod.ext rfl (funext fun i => by
                  by_cases h : i.1 < b * n
                  · change (if h' : i.1 < b * n then x ⟨i.1, by omega⟩ else _) = x i; rw [dif_pos h]
                  · change (if h' : i.1 < b * n then _ else x ⟨b * n + (i.1 - b * n), by omega⟩) = x i
                    rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega) }
            rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
            have hpmf : ∀ (q : Bool × (Fin (b * n) → Bool)) (x2 : Fin n → Bool),
                (P.nu (b * n)).pmf ((e (q, x2)).1, vecPrefix (e (q, x2)).2 (Nat.le_add_right (b * n) n)) *
                  νPi.snd.pmf (vecSlice (e (q, x2)).2 (b * n) (le_refl (b * n + n))) =
                (P.nu (b * n)).pmf q * νPi.snd.pmf x2 := by
              intro ⟨bl, x1⟩ x2
              have h1 : vecPrefix (vecAppend x1 x2) (Nat.le_add_right (b * n) n) = x1 :=
                funext fun i => by change (if h : i.1 < b * n then x1 ⟨i.1, h⟩ else _) = x1 i; rw [dif_pos i.2]
              have h2 : vecSlice (vecAppend x1 x2) (b * n) (le_refl (b * n + n)) = x2 :=
                funext fun i => by
                  have hnot : ¬ (b * n + i.1 < b * n) := by omega
                  change (if h : b * n + i.1 < b * n then _ else x2 ⟨b * n + i.1 - b * n, by omega⟩) = x2 i
                  rw [dif_neg hnot]; congr 1; apply Fin.ext; dsimp only; omega
              change (P.nu (b * n)).pmf (bl, vecPrefix (vecAppend x1 x2) _) *
                νPi.snd.pmf (vecSlice (vecAppend x1 x2) _ _) = _
              rw [h1, h2]
            simp_rw [hpmf, ← Finset.mul_sum, νPi.snd.sum_one, mul_one, (P.nu (b * n)).sum_one] }
      have hmix_e := trapdoor_lookback_mixing (M := N * n) (k := (j.1 - b) * n) (m := b * n) (n := n)
        (by
          have h1 : j.1 - b + (b + 1) ≤ N := by omega
          calc (j.1 - b) * n + (b * n + n) = (j.1 - b + (b + 1)) * n := by ring
            _ ≤ N * n := Nat.mul_le_mul_right n h1)
        false (μ e) ν_j (by rw [hmarg_concat]; exact ho.1.symm) y
      have hLHS_eq : ((channelJointDist false (μ e)).snd.map
          (fun yM => vecSlice yM ((j.1 - b) * n + b * n) (by
            have h1 : j.1 - b + (b + 1) ≤ N := by omega
            calc (j.1 - b) * n + b * n + n = (j.1 - b + (b + 1)) * n := by ring
              _ ≤ N * n := Nat.mul_le_mul_right n h1))).pmf y = (cellOut e).pmf y := by
        congr 1; unfold cellOut cellSlice; congr 1; funext yM; funext i
        unfold vecSlice; congr 1; apply Fin.ext; dsimp only
        have : (j.1 - b) * n + b * n = j.1 * n := by
          calc (j.1 - b) * n + b * n = (j.1 - b + b) * n := by ring
            _ = j.1 * n := by rw [Nat.sub_add_cancel hbj]
        omega
      have hRHS_eq : ((Q_nu ν_j).map (fun ymn => vecSlice ymn (b * n) (le_refl _))).pmf y = VPi.pmf y :=
        congrArg (fun Q => Q.pmf y) ho.2
      rw [hLHS_eq, hRHS_eq] at hmix_e
      exact hmix_e
  have hV1_close : ∀ y : Fin n → Bool, |V₁.pmf y - VPi.pmf y| ≤ ε / 2 := by
    intro y
    have hsum1 := sum_bernCondWeight_eq_one hp0 hp1 j true
    have hdiff : V₁.pmf y - VPi.pmf y =
        ∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e * ((cellOut e).pmf y - VPi.pmf y) else 0 := by
      have h1 : VPi.pmf y = ∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e * VPi.pmf y else 0 := by
        trans ((∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e else 0) * VPi.pmf y)
        · rw [hsum1, one_mul]
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      conv_lhs => rw [h1]
      change (∑ e, _) - (∑ e, _) = _; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hdiff]
    calc |∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e * ((cellOut e).pmf y - VPi.pmf y) else 0|
        ≤ ∑ e : Fin N → Bool, |if e j = true then bernCondWeight p j e * ((cellOut e).pmf y - VPi.pmf y) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin N → Bool,
            ((if e j = true then bernCondWeight p j e * (1 / 2 : ℝ) ^ (b * n) else 0) +
             (if e j = true ∧ ¬ (∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false) then bernCondWeight p j e else 0)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hw := bernCondWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) j e
          by_cases he : e j = true
          · by_cases hg : ∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false
            · rw [if_pos he, if_pos he, if_neg (by simp [hg]), add_zero, abs_mul, abs_of_nonneg hw]
              exact mul_le_mul_of_nonneg_left ((hcell_good e hg).2 he y) hw
            · rw [if_pos he, if_pos he, if_pos ⟨he, hg⟩, abs_mul, abs_of_nonneg hw]
              have hle1 : |(cellOut e).pmf y - VPi.pmf y| ≤ 1 := by
                have h1 : (cellOut e).pmf y ≤ 1 := by
                  calc (cellOut e).pmf y ≤ ∑ z, (cellOut e).pmf z :=
                        Finset.single_le_sum (fun z _ => (cellOut e).nonneg z) (Finset.mem_univ y)
                    _ = 1 := (cellOut e).sum_one
                have h2 : VPi.pmf y ≤ 1 := by
                  calc VPi.pmf y ≤ ∑ z, VPi.pmf z :=
                        Finset.single_le_sum (fun z _ => VPi.nonneg z) (Finset.mem_univ y)
                    _ = 1 := VPi.sum_one
                rw [abs_le]; constructor <;> linarith [(cellOut e).nonneg y, VPi.nonneg y]
              nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b * n) by positivity]
          · simp [he]
      _ = (1 / 2 : ℝ) ^ (b * n) +
            ∑ e : Fin N → Bool, if e j = true ∧ ¬ (∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false) then
              bernCondWeight p j e else 0 := by
          rw [Finset.sum_add_distrib]; congr 1
          trans ((∑ e : Fin N → Bool, if e j = true then bernCondWeight p j e else 0) * (1 / 2 : ℝ) ^ (b * n))
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
          · rw [hsum1, one_mul]
      _ ≤ (1 / 2 : ℝ) ^ (b * n) + (b : ℝ) * p :=
          by linarith [sum_bernCondWeight_bad_le hp0 hp1 j hbj true]
      _ ≤ ε / 2 := by linarith
  have hV0_close : ∀ y : Fin n → Bool, |V₀.pmf y - U.pmf y| ≤ ε / 2 := by
    intro y
    have hsum0 := sum_bernCondWeight_eq_one hp0 hp1 j false
    have hdiff : V₀.pmf y - U.pmf y =
        ∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e * ((cellOut e).pmf y - U.pmf y) else 0 := by
      have h1 : U.pmf y = ∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e * U.pmf y else 0 := by
        trans ((∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e else 0) * U.pmf y)
        · rw [hsum0, one_mul]
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      conv_lhs => rw [h1]
      change (∑ e, _) - (∑ e, _) = _; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hdiff]
    calc |∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e * ((cellOut e).pmf y - U.pmf y) else 0|
        ≤ ∑ e : Fin N → Bool, |if e j = false then bernCondWeight p j e * ((cellOut e).pmf y - U.pmf y) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin N → Bool,
            ((if e j = false then bernCondWeight p j e * (1 / 2 : ℝ) ^ (b * n) else 0) +
             (if e j = false ∧ ¬ (∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false) then bernCondWeight p j e else 0)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hw := bernCondWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) j e
          by_cases he : e j = false
          · by_cases hg : ∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false
            · rw [if_pos he, if_pos he, if_neg (by simp [hg]), add_zero, abs_mul, abs_of_nonneg hw]
              exact mul_le_mul_of_nonneg_left ((hcell_good e hg).1 he y) hw
            · rw [if_pos he, if_pos he, if_pos ⟨he, hg⟩, abs_mul, abs_of_nonneg hw]
              have hle1 : |(cellOut e).pmf y - U.pmf y| ≤ 1 := by
                have h1 : (cellOut e).pmf y ≤ 1 := by
                  calc (cellOut e).pmf y ≤ ∑ z, (cellOut e).pmf z :=
                        Finset.single_le_sum (fun z _ => (cellOut e).nonneg z) (Finset.mem_univ y)
                    _ = 1 := (cellOut e).sum_one
                have h2 : U.pmf y ≤ 1 := by
                  calc U.pmf y ≤ ∑ z, U.pmf z :=
                        Finset.single_le_sum (fun z _ => U.nonneg z) (Finset.mem_univ y)
                    _ = 1 := U.sum_one
                rw [abs_le]; constructor <;> linarith [(cellOut e).nonneg y, U.nonneg y]
              nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b * n) by positivity]
          · simp [he]
      _ = (1 / 2 : ℝ) ^ (b * n) +
            ∑ e : Fin N → Bool, if e j = false ∧ ¬ (∀ i : Fin b, e ⟨j.1 - b + i.1, by omega⟩ = false) then
              bernCondWeight p j e else 0 := by
          rw [Finset.sum_add_distrib]; congr 1
          trans ((∑ e : Fin N → Bool, if e j = false then bernCondWeight p j e else 0) * (1 / 2 : ℝ) ^ (b * n))
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
          · rw [hsum0, one_mul]
      _ ≤ (1 / 2 : ℝ) ^ (b * n) + (b : ℝ) * p :=
          by linarith [sum_bernCondWeight_bad_le hp0 hp1 j hbj false]
      _ ≤ ε / 2 := by linarith
  refine ⟨V₁, M, hAbs, hKL_le, fun y => le_trans (hV1_close y) (by linarith), fun y => ?_⟩
  have hMdiff : M.pmf y - U.pmf y = p * (V₁.pmf y - V₀.pmf y) + (V₀.pmf y - U.pmf y) := by
    change p * V₁.pmf y + (1 - p) * V₀.pmf y - U.pmf y = _; ring
  rw [hMdiff]
  have hV10 : |V₁.pmf y - V₀.pmf y| ≤ 1 := by
    have h1 : V₁.pmf y ≤ 1 := by
      calc V₁.pmf y ≤ ∑ z, V₁.pmf z := Finset.single_le_sum (fun z _ => V₁.nonneg z) (Finset.mem_univ y)
        _ = 1 := V₁.sum_one
    have h2 : V₀.pmf y ≤ 1 := by
      calc V₀.pmf y ≤ ∑ z, V₀.pmf z := Finset.single_le_sum (fun z _ => V₀.nonneg z) (Finset.mem_univ y)
        _ = 1 := V₀.sum_one
    rw [abs_le]; constructor <;> linarith [V₁.nonneg y, V₀.nonneg y]
  calc |p * (V₁.pmf y - V₀.pmf y) + (V₀.pmf y - U.pmf y)|
      ≤ |p * (V₁.pmf y - V₀.pmf y)| + |V₀.pmf y - U.pmf y| := abs_add_le _ _
    _ = p * |V₁.pmf y - V₀.pmf y| + |V₀.pmf y - U.pmf y| := by rw [abs_mul, abs_of_pos hp0]
    _ ≤ p * 1 + ε / 2 := add_le_add (mul_le_mul_of_nonneg_left hV10 (le_of_lt hp0)) (hV0_close y)
    _ ≤ ε := by linarith

/-! ### 4. Full Support of the Optimal Output Process (Theorem 1(c)) -/

/-- When the coin sequence is all-`true`, `trapdoorOut s x (fun _ => true) = x` for every initial ball `s`. -/
private lemma trapdoorOut_all_true {n : ℕ} (s : Bool) (x : Fin n → Bool) :
    trapdoorOut s x (fun _ => true) = x := by
  funext i
  unfold trapdoorOut trapdoorStep
  cases stateAt s x (fun _ => true) i.castSucc <;> cases x i <;> rfl

/-- **Full support (Theorem 1(c), first part):**
For every stationary capacity-achieving process `P`, every block length `n ≥ 1`, and every
output word `y : Fin n → Bool`, we have `0 < (P.outDist n).pmf y`. -/
theorem thm_convergence_c_full_support {n : ℕ} (hn : 1 ≤ n)
    (P : StationaryJointProcess) (hopt : P.statRate = C_TD)
    (y : Fin n → Bool) :
    0 < (P.outDist n).pmf y := by
  classical
  let νU : ProbDist (Bool × (Fin n → Bool)) := ProbDist.uniform
  have hdiv := thm_div_bound hn P hopt νU
  have hAbs : AbsCont (Q_nu ((P.nu 0).fst.prod νU.snd)) (P.outDist n) := hdiv.1
  have hpos : 0 < (Q_nu ((P.nu 0).fst.prod νU.snd)).pmf y := by
    -- Pick `s0 : Bool` with `0 < (P.nu 0).fst.pmf s0`
    have hs_ex : ∃ s0 : Bool, 0 < (P.nu 0).fst.pmf s0 := by
      by_contra h
      push_neg at h
      have h0 : ∀ s : Bool, (P.nu 0).fst.pmf s = 0 := fun s => le_antisymm (h s) ((P.nu 0).fst.nonneg s)
      have hsum := (P.nu 0).fst.sum_one
      simp [h0] at hsum
    obtain ⟨s0, hs0⟩ := hs_ex
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    -- Single term `bx = (s0, y)` and `c = fun _ => true`
    have hterm_le : ((P.nu 0).fst.pmf s0 * νU.snd.pmf y) * (coinDist n).pmf (fun _ => true) ≤
        ∑ bx : Bool × (Fin n → Bool),
          ∑ z : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
              ((P.nu 0).fst.pmf z.1.1 * νU.snd.pmf z.1.2) * (coinDist n).pmf z.2
            else 0 := by
      have h1 := Finset.single_le_sum
        (f := fun bx : Bool × (Fin n → Bool) =>
          ∑ z : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
              ((P.nu 0).fst.pmf z.1.1 * νU.snd.pmf z.1.2) * (coinDist n).pmf z.2
            else 0)
        (fun bx _ => Finset.sum_nonneg fun z _ => by
          split_ifs <;> [exact mul_nonneg (mul_nonneg ((P.nu 0).fst.nonneg _) (νU.snd.nonneg _))
            ((coinDist n).nonneg _); exact le_rfl])
        (Finset.mem_univ (s0, y))
      have h2 := Finset.single_le_sum
        (f := fun z : (Bool × (Fin n → Bool)) × (Fin n → Bool) =>
          if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = ((s0, y), y) then
            ((P.nu 0).fst.pmf z.1.1 * νU.snd.pmf z.1.2) * (coinDist n).pmf z.2
          else 0)
        (fun z _ => by
          split_ifs <;> [exact mul_nonneg (mul_nonneg ((P.nu 0).fst.nonneg _) (νU.snd.nonneg _))
            ((coinDist n).nonneg _); exact le_rfl])
        (Finset.mem_univ ((s0, y), fun _ => true))
      simp only [trapdoorOut_all_true, ↓reduceIte] at h2
      exact le_trans h2 h1
    have hnu_pos : 0 < νU.snd.pmf y := by
      unfold νU ProbDist.snd ProbDist.uniform; dsimp only
      rw [Fintype.sum_bool]
      have hcard : (0 : ℝ) < (Fintype.card (Bool × (Fin n → Bool)) : ℝ) := by positivity
      positivity
    have hcoin_pos : 0 < (coinDist n).pmf (fun _ => true) := by
      rw [coinDist_pmf]; positivity
    have hgoal_eq : (∑ bx : Bool × (Fin n → Bool),
        ∑ z : (Bool × (Fin n → Bool)) × (Fin n → Bool),
          if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
            ((P.nu 0).fst.pmf z.1.1 * νU.snd.pmf z.1.2) * (coinDist n).pmf z.2
          else 0) =
        (∑ a : Bool × (Fin n → Bool),
          ∑ a_1 : (Bool × (Fin n → Bool)) × (Fin n → Bool),
            @ite ℝ ((a_1.1, trapdoorOut a_1.1.1 a_1.1.2 a_1.2) = (a, y))
              (Classical.propDecidable ((fun bxc : (Bool × (Fin n → Bool)) × (Fin n → Bool) =>
                (bxc.1, trapdoorOut bxc.1.1 bxc.1.2 bxc.2)) a_1 = (a, y)))
              (((P.nu 0).fst.pmf a_1.1.1 * ∑ b, νU.pmf (b, a_1.1.2)) * (coinDist n).pmf a_1.2) 0) :=
      Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun z _ => by
        by_cases h : (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) <;> simp [h, ProbDist.snd]
    rw [← hgoal_eq]
    exact lt_of_lt_of_le (mul_pos (mul_pos hs0 hnu_pos) hcoin_pos) hterm_le
  by_contra hle
  have h0 : (P.outDist n).pmf y = 0 := le_antisymm (not_lt.mp hle) ((P.outDist n).nonneg y)
  have := hAbs y h0
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
