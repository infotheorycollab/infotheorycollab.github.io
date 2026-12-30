import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarSingleCell

/-!
# Single-Cell Variational Inequalities for Lemma 7

Wires `LocalVarPinCell`, `LocalVarSingleCell`, `LocalVarTransfer`, and `telescoping_F_block_le_zero`
into the two finite-`L'` variational inequalities for ANY pattern `u : Fin τ → Bool` of weight
`s ≥ 1` (`r + τ < L'`):
1. `localvar_forward_finite_ineq`: forward perturbation (`0^{6L'} → patCell L' u`) gives
   an explicit upper bound on `∑ yInt, q(yInt) * (-log2 ((R_L(yInt) + ε) / (1 - ε))) - Δ_mis`
   that vanishes as `L' → ∞` and `ε ↓ 0`.
2. `localvar_reverse_finite_ineq`: reverse perturbation (`patCell L' u → 0^{6L'}`) when
   `a_u := zeroBgRelProb κ u > 0` and `∀ yInt : GoodInt L' s, 0 < R_L κ L' yInt.1` gives an
   explicit upper bound on `∑ yInt, q(yInt) * log2 ((1 - ε) * R_L(yInt)) + Δ_mis`
   that vanishes as `L' → ∞` and `ε ↓ 0`.
-/

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

open scoped BigOperators
open InfoTheory

/-! ### 1. Good-Trigger Characterization and Failure Probability -/

/-- If `x` has `0^{6L'}` in cell `j` and `GoodEnter j s₀ x c` holds, then `y = trapdoorOut s₀ x c`
is a good exterior (`IsGoodExt j y`) and `@PinEvent r J L' j s₀ x c` holds! -/
lemma goodEnter_zeroCell_ext_and_pin {r J L' : ℕ} (hrL : r ≤ L') (j : Fin J)
    (s₀ : Bool) (x c : Fin (J * (6 * L')) → Bool)
    (hx0 : getCell j x = fun _ => false) (henter : GoodEnter j s₀ x c) :
    IsGoodExt j (trapdoorOut s₀ x c) ∧ @PinEvent r J L' j s₀ x c := by
  let N := J * (6 * L')
  let base0 := j.1 * (6 * L')
  have hcell_end : base0 + 6 * L' ≤ N := by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
    dsimp only [N]; omega
  -- Helper: from `stateAt (base0 + L') = false` with `0^{5L'}` input on `[base0 + L', base0 + 6*L')`,
  -- all states on `[base0 + L', base0 + 6*L']` and all outputs on `[base0 + L', base0 + 6*L')` are `false`!
  have hst_zero : ∀ (k : ℕ) (hk : k ≤ 5 * L'),
      stateAt s₀ x c ⟨base0 + L' + k, by omega⟩ = false := by
    intro k; induction k with
    | zero => intro _; exact henter
    | succ k ihk =>
      intro hk
      have h1 : (⟨base0 + L' + (k + 1), by omega⟩ : Fin (N + 1)) =
          (⟨base0 + L' + k, by omega⟩ : Fin N).succ := Fin.ext (by simp; omega)
      rw [h1, stateAt_succ]
      have h2 : (⟨base0 + L' + k, by omega⟩ : Fin N).castSucc = ⟨base0 + L' + k, by omega⟩ := rfl
      rw [h2, ihk (by omega)]
      have hx_k : x ⟨base0 + L' + k, by omega⟩ = false := by
        have := congrFun hx0 ⟨L' + k, by omega⟩
        dsimp only [getCell] at this
        exact (congrArg x (Fin.ext (by dsimp only [base0]; omega))).trans this
      rw [hx_k]; cases c _ <;> rfl
  have hout_zero : ∀ t : Fin (6 * L'), L' ≤ t.1 → getCell j (trapdoorOut s₀ x c) t = false := by
    intro t ht
    unfold getCell trapdoorOut
    have h1 : (⟨j.1 * (6 * L') + t.1, by have := t.2; dsimp only [base0] at hcell_end; omega⟩ : Fin N).castSucc =
        ⟨base0 + L' + (t.1 - L'), by have := t.2; omega⟩ := Fin.ext (by dsimp only [base0]; simp; omega)
    rw [h1, hst_zero (t.1 - L') (by have := t.2; omega)]
    have hx_t : x ⟨j.1 * (6 * L') + t.1, by have := t.2; dsimp only [base0] at hcell_end; omega⟩ = false :=
      congrFun hx0 t
    rw [hx_t]; cases c _ <;> rfl
  -- On `[base0, base0 + L')`, input is `0^{L'}`, so `countOnes (y on [base0, base0 + L')) ≤ 1`!
  have hcnt1 : countOnes (fun t : Fin L' => getCell j (trapdoorOut s₀ x c) ⟨t.1, by omega⟩) ≤ 1 := by
    let yL : Fin L' → Bool := fun t => getCell j (trapdoorOut s₀ x c) ⟨t.1, by omega⟩
    let xL : Fin L' → Bool := fun _ => false
    let cL : Fin L' → Bool := fun t => c ⟨base0 + t.1, by omega⟩
    have hyL_eq : yL = trapdoorOut (stateAt s₀ x c ⟨base0, by omega⟩) xL cL := by
      funext t
      have hwin := trapdoorOut_window s₀ x c base0 L' (by omega) t
      have hxL : (fun i : Fin L' => x ⟨base0 + i.1, by omega⟩) = xL := by
        funext i; exact congrFun hx0 ⟨i.1, by omega⟩
      rw [hxL] at hwin
      exact hwin
    have hcons := trapdoor_ones_conservation (stateAt s₀ x c ⟨base0, by omega⟩) xL cL
    rw [← hyL_eq] at hcons
    have hcx : countOnes xL = 0 := by unfold countOnes; simp [xL, boolNat]
    rw [hcx] at hcons
    have hbn : ∀ b : Bool, boolNat b ≤ 1 := fun b => by cases b <;> decide
    have h1 := hbn (stateAt s₀ x c ⟨base0, by omega⟩)
    have h2 := hbn (stateAt (stateAt s₀ x c ⟨base0, by omega⟩) xL cL (Fin.last L'))
    change countOnes yL ≤ 1
    omega
  refine ⟨⟨hcnt1, hout_zero⟩, ?_, ?_, ?_, ?_⟩
  · have := hst_zero L' (by omega)
    convert this using 2; exact Fin.ext (by dsimp only [base0]; omega)
  · intro t ht1 ht2
    have hcell_lo : base0 ≤ t.1 := by dsimp only [base0] at ht1 ⊢; omega
    have hcell_hi : t.1 - base0 < 6 * L' := by dsimp only [base0] at ht2 ⊢; omega
    have h := congrFun hx0 ⟨t.1 - base0, hcell_hi⟩
    dsimp only [getCell] at h
    exact (congrArg x (Fin.ext (by dsimp only [base0] at hcell_lo ⊢; omega))).trans h
  · have := hst_zero (4 * L') (by omega)
    convert this using 2; exact Fin.ext (by dsimp only [base0]; omega)
  · intro t _
    have ht := t.2
    have h := congrFun hx0 ⟨2 * L' + t.1, by omega⟩
    dsimp only [getCell] at h; unfold getInner
    exact (congrArg x (Fin.ext (by dsimp only [base0]; omega))).trans h

/-- If `x` has `0^{6L'}` in cell `j`, `GoodEnter j s₀ x c`, and `GoodExit j u s c` (`τ < L'`),
then replacing cell `j` by `patCell L' u` produces output `mkPat e yInt` where `e` is the zero-cell
output and `yInt` is the inner output of `innerPat L' u`, AND `@PinEvent` holds for the patterned input! -/
lemma goodTrig_patCell_out_and_pin {r J L' τ s : ℕ} (hrL : r + τ < L') (j : Fin J)
    (u : Fin τ → Bool) (s₀ : Bool) (x c : Fin (J * (6 * L')) → Bool)
    (hx0 : getCell j x = fun _ => false)
    (henter : GoodEnter j s₀ x c) (hexit : GoodExit j u s c) :
    let e : GoodExt J L' j := ⟨trapdoorOut s₀ x c, (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j s₀ x c hx0 henter).1⟩
    let yInt : GoodInt L' s := ⟨trapdoorOut false (innerPat L' u) (getInner j c), hexit.1⟩
    trapdoorOut s₀ (replaceCell j (patCell L' u) x) c = mkPat e yInt ∧
    @PinEvent r J L' j s₀ (replaceCell j (patCell L' u) x) c := by
  intro e yInt
  let N := J * (6 * L')
  let base0 := j.1 * (6 * L')
  let base := base0 + 2 * L'
  have hcell_end : base0 + 6 * L' ≤ N := by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
    dsimp only [N]; omega
  let x₁ := replaceCell j (patCell L' u) x
  -- `x₁` and `x` agree everywhere outside `[base, base + 3*L')`!
  have hx_agree_out : ∀ t : Fin N, t.1 < base ∨ base + 3 * L' ≤ t.1 → x₁ t = x t := by
    intro t ht
    unfold x₁ replaceCell
    by_cases hcell : base0 ≤ t.1 ∧ t.1 < (j.1 + 1) * (6 * L')
    · rw [dif_pos hcell]
      have h1 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
      have hx_t : x t = false := by
        have := congrFun hx0 ⟨t.1 - base0, by omega⟩
        dsimp only [getCell] at this
        exact (congrArg x (Fin.ext (by dsimp only [base0] at hcell ⊢; omega))).trans this
      rw [hx_t]; unfold patCell; rw [dif_neg]
      dsimp only [base] at ht; dsimp only; omega
    · rw [dif_neg hcell]
  have hpre_st : ∀ (k : ℕ) (hk : k ≤ base), stateAt s₀ x₁ c ⟨k, by omega⟩ = stateAt s₀ x c ⟨k, by omega⟩ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro hk
      have h1 : (⟨k + 1, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).succ := rfl
      rw [h1, stateAt_succ, stateAt_succ]
      have h2 : (⟨k, by omega⟩ : Fin N).castSucc = ⟨k, by omega⟩ := rfl
      rw [h2, ihk (by omega), hx_agree_out ⟨k, by omega⟩ (Or.inl (by dsimp only; omega))]
  have hpin0 := (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j s₀ x c hx0 henter).2
  have hst_base : stateAt s₀ x₁ c ⟨base, by omega⟩ = false := by
    rw [hpre_st base le_rfl]; exact hpin0.1
  have hin_eq : (fun i : Fin (3 * L') => x₁ ⟨base + i.1, by omega⟩) = innerPat L' u :=
    getInner_patCell j u x
  have hst_end : stateAt s₀ x₁ c ⟨base + 3 * L', by omega⟩ = false := by
    have hwin := stateAt_window s₀ x₁ c base (3 * L') (by omega) (Fin.last (3 * L'))
    rw [hst_base, hin_eq] at hwin
    exact hwin.trans hexit.2
  have hst_end0 : stateAt s₀ x c ⟨base + 3 * L', by omega⟩ = false := by
    convert hpin0.2.2.1 using 2; exact Fin.ext (by dsimp only [base, base0]; omega)
  have hpost_st : ∀ (d : ℕ) (hd : base + 3 * L' + d ≤ N),
      stateAt s₀ x₁ c ⟨base + 3 * L' + d, by omega⟩ = stateAt s₀ x c ⟨base + 3 * L' + d, by omega⟩ := by
    intro d; induction d with
    | zero => intro _; simpa [hst_end, hst_end0]
    | succ d ihd =>
      intro hd
      have h1 : (⟨base + 3 * L' + (d + 1), by omega⟩ : Fin (N + 1)) =
          (⟨base + 3 * L' + d, by omega⟩ : Fin N).succ := Fin.ext (by simp; omega)
      rw [h1, stateAt_succ, stateAt_succ]
      have h2 : (⟨base + 3 * L' + d, by omega⟩ : Fin N).castSucc = ⟨base + 3 * L' + d, by omega⟩ := rfl
      rw [h2, ihd (by omega), hx_agree_out ⟨base + 3 * L' + d, by omega⟩ (Or.inr (by dsimp only; omega))]
  refine ⟨funext fun t => ?_, hst_base, ?_, ?_, ?_⟩
  · unfold mkPat replaceInner
    by_cases hin : base ≤ t.1 ∧ t.1 < base + 3 * L'
    · rw [dif_pos ⟨by dsimp only [base, base0] at hin; omega, by dsimp only [base, base0] at hin; omega⟩]
      have hwin := trapdoorOut_window s₀ x₁ c base (3 * L') (by omega) ⟨t.1 - base, by omega⟩
      rw [hst_base, hin_eq] at hwin
      have hteq : (⟨base + (t.1 - base), by omega⟩ : Fin N) = t := Fin.ext (by dsimp only; omega)
      rw [hteq] at hwin; exact hwin
    · rw [dif_neg (by dsimp only [base, base0] at hin; omega)]
      rcases lt_or_ge t.1 base with hlt | hge
      · change trapdoorOut s₀ x₁ c t = e.1 t
        unfold trapdoorOut
        have h1 : t.castSucc = ⟨t.1, by omega⟩ := rfl
        rw [h1, hpre_st t.1 (by omega), hx_agree_out t (Or.inl hlt)]; rfl
      · have hge2 : base + 3 * L' ≤ t.1 := by omega
        change trapdoorOut s₀ x₁ c t = e.1 t
        unfold trapdoorOut
        have h1 : t.castSucc = ⟨base + 3 * L' + (t.1 - (base + 3 * L')), by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, hpost_st (t.1 - (base + 3 * L')) (by omega), hx_agree_out t (Or.inr hge2)]
        exact congrArg (fun k => (trapdoorStep (stateAt s₀ x c k) (x t) (c t)).1) (Fin.ext (by simp; omega))
  · intro t ht1 ht2
    change x₁ t = false
    rw [hx_agree_out t (Or.inl (by dsimp only [base, base0]; omega))]
    exact hpin0.2.1 t ht1 ht2
  · convert hst_end using 2; exact Fin.ext (by dsimp only [base, base0]; omega)
  · intro t ht
    have h1 : getInner j x₁ t = innerPat L' u t := congrFun hin_eq t
    rw [h1]; unfold innerPat; rw [dif_neg]; omega

/-- Failure probability of `GoodEnter j s₀ x c ∧ GoodExit j u s c` given `(s₀, x)` whose cell `j`
is `0^{6L'}` or `patCell L' u` is at most `(1 / 2) ^ L' + (1 - ∑ yInt : GoodInt L' s, q yInt)`. -/
lemma prob_not_goodTrig_le {J L' τ s : ℕ} (j : Fin J) (u : Fin τ → Bool)
    (s₀ : Bool) (x : Fin (J * (6 * L')) → Bool)
    (hx_pre : ∀ t : Fin L', getCell j x ⟨t.1, by omega⟩ = false) :
    (∑ c : Fin (J * (6 * L')) → Bool,
      if ¬ (GoodEnter j s₀ x c ∧ GoodExit j u s c) then (1 / 2 : ℝ) ^ (J * (6 * L')) else 0) ≤
    (1 / 2 : ℝ) ^ L' +
      (1 - ∑ yInt : GoodInt L' s, trapdoorTransProb false (innerPat L' u) yInt.1 false) := by
  let N := J * (6 * L')
  let base0 := j.1 * (6 * L')
  have hcell_end : base0 + 6 * L' ≤ N := by
    have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
    have h2 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
    dsimp only [N]; omega
  -- Union bound: `Pr[¬(A ∧ B)] ≤ Pr[¬A] + Pr[¬B]`!
  have hunion : (∑ c : Fin N → Bool,
        if ¬ (GoodEnter j s₀ x c ∧ GoodExit j u s c) then (1 / 2 : ℝ) ^ N else 0) ≤
      (∑ c : Fin N → Bool, if ¬ GoodEnter j s₀ x c then (1 / 2 : ℝ) ^ N else 0) +
      (∑ c : Fin N → Bool, if ¬ GoodExit j u s c then (1 / 2 : ℝ) ^ N else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases h1 : GoodEnter j s₀ x c <;> by_cases h2 : GoodExit j u s c <;> simp [h1, h2] <;> positivity
  -- Bound 1: `Pr[¬ GoodEnter] ≤ (1/2)^L'` by splitting `c` on `[base0, base0 + L')` + `prob_stateAt_true_after_zeros`!
  have h1 : (∑ c : Fin N → Bool, if ¬ GoodEnter j s₀ x c then (1 / 2 : ℝ) ^ N else 0) ≤ (1 / 2 : ℝ) ^ L' := by
    let ZeroWin := { c₀ : Fin N → Bool // ∀ t : Fin L', c₀ ⟨base0 + t.1, by omega⟩ = false }
    let repWin : (Fin L' → Bool) → (Fin N → Bool) → (Fin N → Bool) := fun cIn c₀ i =>
      if h : base0 ≤ i.1 ∧ i.1 < base0 + L' then cIn ⟨i.1 - base0, by omega⟩ else c₀ i
    let eC : (ZeroWin × (Fin L' → Bool)) ≃ (Fin N → Bool) :=
      { toFun := fun ⟨c₀, cIn⟩ => repWin cIn c₀.1
        invFun := fun c =>
          (⟨repWin (fun _ => false) c, fun t => by have := t.2; dsimp only [repWin]; rw [dif_pos ⟨by omega, by omega⟩]⟩,
           fun t => c ⟨base0 + t.1, by omega⟩)
        left_inv := fun ⟨⟨c₀, hc₀⟩, cIn⟩ => by
          ext i
          · dsimp only [repWin]
            by_cases h : base0 ≤ i.1 ∧ i.1 < base0 + L'
            · rw [dif_pos h]; have := hc₀ ⟨i.1 - base0, by omega⟩
              exact (congrArg c₀ (Fin.ext (by dsimp only; omega))).symm.trans this |>.symm
            · rw [dif_neg h, dif_neg h]
          · have hi := i.2; dsimp only [repWin]; rw [dif_pos ⟨by omega, by omega⟩]; congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun c => by
          funext i; dsimp only [repWin]
          by_cases h : base0 ≤ i.1 ∧ i.1 < base0 + L'
          · rw [dif_pos h]; congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [dif_neg h, dif_neg h] }
    rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hcard_ZW : (Fintype.card ZeroWin : ℝ) = (2 : ℝ) ^ (N - L') := by
      have hcard_eq : Fintype.card ZeroWin * Fintype.card (Fin L' → Bool) = Fintype.card (Fin N → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eC
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard_eq
      have hpow : 2 ^ N = 2 ^ (N - L') * 2 ^ L' := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow] at hcard_eq
      have hnat : Fintype.card ZeroWin = 2 ^ (N - L') := Nat.eq_of_mul_eq_mul_right (by positivity) hcard_eq
      rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
    have hpowN : (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ (N - L') * (1 / 2 : ℝ) ^ L' := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpre_st : ∀ (c₀ : ZeroWin) (cIn : Fin L' → Bool),
        stateAt s₀ x (repWin cIn c₀.1) ⟨base0, by omega⟩ = stateAt s₀ x c₀.1 ⟨base0, by omega⟩ := by
      intro c₀ cIn
      have hall : ∀ (m : ℕ) (hm : m ≤ base0),
          stateAt s₀ x (repWin cIn c₀.1) ⟨m, by omega⟩ = stateAt s₀ x c₀.1 ⟨m, by omega⟩ := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          have h1 : (⟨m + 1, by omega⟩ : Fin (N + 1)) = (⟨m, by omega⟩ : Fin N).succ := rfl
          rw [h1, stateAt_succ, stateAt_succ]
          have h2 : (⟨m, by omega⟩ : Fin N).castSucc = ⟨m, by omega⟩ := rfl
          rw [h2, ihm (by omega)]
          have hc : repWin cIn c₀.1 ⟨m, by omega⟩ = c₀.1 ⟨m, by omega⟩ := by
            dsimp only [repWin]; rw [dif_neg]; omega
          rw [hc]
      exact hall base0 le_rfl
    have hx_win : (fun i : Fin L' => x ⟨base0 + i.1, by omega⟩) = fun _ => false := by
      funext i; exact hx_pre i
    calc (∑ c₀ : ZeroWin, ∑ cIn : Fin L' → Bool,
            if ¬ GoodEnter j s₀ x (repWin cIn c₀.1) then (1 / 2 : ℝ) ^ N else 0)
        ≤ ∑ _c₀ : ZeroWin, (1 / 2 : ℝ) ^ (N - L') * (1 / 2 : ℝ) ^ L' := by
          refine Finset.sum_le_sum fun c₀ _ => ?_
          have heq : (∑ cIn : Fin L' → Bool,
                if ¬ GoodEnter j s₀ x (repWin cIn c₀.1) then (1 / 2 : ℝ) ^ N else 0) =
              (1 / 2 : ℝ) ^ (N - L') * ∑ cIn : Fin L' → Bool,
                if stateAt (stateAt s₀ x c₀.1 ⟨base0, by omega⟩) (fun _ : Fin L' => false) cIn (Fin.last L') = true
                then (1 / 2 : ℝ) ^ L' else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cIn _ => ?_
            have hst_eq : stateAt s₀ x (repWin cIn c₀.1) ⟨base0 + L', by omega⟩ =
                stateAt (stateAt s₀ x c₀.1 ⟨base0, by omega⟩) (fun _ : Fin L' => false) cIn (Fin.last L') := by
              have hwin := stateAt_window s₀ x (repWin cIn c₀.1) base0 L' (by omega) (Fin.last L')
              rw [hpre_st c₀ cIn, hx_win] at hwin
              have hcIn : (fun i : Fin L' => repWin cIn c₀.1 ⟨base0 + i.1, by omega⟩) = cIn := by
                funext i; have hi := i.2; dsimp only [repWin]; rw [dif_pos ⟨by omega, by omega⟩]; congr 1; exact Fin.ext (by dsimp only; omega)
              rwa [hcIn] at hwin
            rw [hpowN]
            have hiff : ¬ GoodEnter j s₀ x (repWin cIn c₀.1) ↔
                stateAt (stateAt s₀ x c₀.1 ⟨base0, by omega⟩) (fun _ : Fin L' => false) cIn (Fin.last L') = true := by
              unfold GoodEnter; rw [hst_eq]; simp
            by_cases h : stateAt (stateAt s₀ x c₀.1 ⟨base0, by omega⟩) (fun _ : Fin L' => false) cIn (Fin.last L') = true
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (prob_stateAt_true_after_zeros _) (by positivity)
      _ = (Fintype.card ZeroWin : ℝ) * ((1 / 2 : ℝ) ^ (N - L') * (1 / 2 : ℝ) ^ L') := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (1 / 2 : ℝ) ^ L' := by
          rw [hcard_ZW, ← mul_assoc, ← mul_pow]; norm_num
  -- Bound 2: `Pr[¬ GoodExit] = 1 - ∑ yInt : GoodInt L' s, trapdoorTransProb false (innerPat L' u) yInt.1 false`!
  have h2 : (∑ c : Fin N → Bool, if ¬ GoodExit j u s c then (1 / 2 : ℝ) ^ N else 0) =
      1 - ∑ yInt : GoodInt L' s, trapdoorTransProb false (innerPat L' u) yInt.1 false := by
    let ZeroInner := { c₀ : Fin N → Bool // getInner j c₀ = fun _ => false }
    let eC : (ZeroInner × (Fin (3 * L') → Bool)) ≃ (Fin N → Bool) :=
      { toFun := fun ⟨c₀, cInt⟩ => replaceInner j cInt c₀.1
        invFun := fun c => (⟨replaceInner j (fun _ => false) c, getInner_replaceInner j _ c⟩, getInner j c)
        left_inv := fun ⟨⟨c₀, hc₀⟩, cInt⟩ => by
          ext
          · have : replaceInner j (fun _ => false) (replaceInner j cInt c₀) = c₀ := by
              rw [replaceInner_replaceInner, ← hc₀, replaceInner_getInner]
            exact congrFun this _
          · exact congrFun (getInner_replaceInner j cInt c₀) _
        right_inv := fun c => by dsimp only; rw [replaceInner_replaceInner, replaceInner_getInner] }
    have hcard_ZI : (Fintype.card ZeroInner : ℝ) = (2 : ℝ) ^ (N - 3 * L') := by
      have hcard_eq : Fintype.card ZeroInner * Fintype.card (Fin (3 * L') → Bool) = Fintype.card (Fin N → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eC
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard_eq
      have hpow : 2 ^ N = 2 ^ (N - 3 * L') * 2 ^ (3 * L') := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow] at hcard_eq
      have hnat : Fintype.card ZeroInner = 2 ^ (N - 3 * L') := Nat.eq_of_mul_eq_mul_right (by positivity) hcard_eq
      rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
    have hpowN : (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ (N - 3 * L') * (1 / 2 : ℝ) ^ (3 * L') := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hsum1 : (∑ c : Fin N → Bool, (1 / 2 : ℝ) ^ N) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    have hcompl : (∑ c : Fin N → Bool, if ¬ GoodExit j u s c then (1 / 2 : ℝ) ^ N else 0) =
        1 - ∑ c : Fin N → Bool, if GoodExit j u s c then (1 / 2 : ℝ) ^ N else 0 := by
      rw [← hsum1, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by by_cases h : GoodExit j u s c <;> simp [h]
    rw [hcompl]; congr 1
    rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ c₀ : ZeroInner,
        (∑ cInt : Fin (3 * L') → Bool,
          if GoodExit j u s (replaceInner j cInt c₀.1) then (1 / 2 : ℝ) ^ N else 0) =
        (1 / 2 : ℝ) ^ (N - 3 * L') *
          ∑ yInt : GoodInt L' s, trapdoorTransProb false (innerPat L' u) yInt.1 false := fun c₀ => by
      unfold trapdoorTransProb
      simp only [coinDist_pmf]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cInt _ => ?_
      unfold GoodExit
      simp only [getInner_replaceInner, hpowN]
      by_cases hg : IsGoodInt L' s (trapdoorOut false (innerPat L' u) cInt) ∧
          stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false
      · rw [if_pos hg]
        let y₀ : GoodInt L' s := ⟨trapdoorOut false (innerPat L' u) cInt, hg.1⟩
        rw [Finset.sum_eq_single y₀]
        · simp [y₀, hg.2]
        · intro yInt _ hne; rw [if_neg]; rintro ⟨h, _⟩; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hg, Finset.sum_eq_zero, mul_zero]
        intro yInt _
        rw [if_neg]; rintro ⟨hout, hst⟩
        exact hg ⟨hout ▸ yInt.2, hst⟩
    refine (Finset.sum_congr rfl fun c₀ _ => hinner c₀).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ZI, ← mul_assoc, ← mul_pow]; norm_num
  linarith

/-! ### 2. Shared Good-Trigger Independence and Exterior-Mass Helpers -/

private lemma goodTrig_indep_post {J L' τ s : ℕ} (j : Fin J) (u : Fin τ → Bool)
    (s₀ : Bool) (x c₁ c₂ : Fin (J * (6 * L')) → Bool)
    (hagree : ∀ t : Fin (J * (6 * L')), t.1 < (j.1 + 1) * (6 * L') → c₁ t = c₂ t) :
    (GoodEnter j s₀ x c₁ ∧ GoodExit j u s c₁) ↔ (GoodEnter j s₀ x c₂ ∧ GoodExit j u s c₂) := by
  have h1 : (j.1 + 1) * (6 * L') = j.1 * (6 * L') + 6 * L' := by ring
  have h2 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right (6 * L') j.2
  have hst : stateAt s₀ x c₁ ⟨j.1 * (6 * L') + L', by omega⟩ =
      stateAt s₀ x c₂ ⟨j.1 * (6 * L') + L', by omega⟩ := by
    have hall : ∀ (k : ℕ) (hk : k ≤ j.1 * (6 * L') + L'),
        stateAt s₀ x c₁ ⟨k, by omega⟩ = stateAt s₀ x c₂ ⟨k, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hs : (⟨k + 1, by omega⟩ : Fin (J * (6 * L') + 1)) = (⟨k, by omega⟩ : Fin (J * (6 * L'))).succ := rfl
        rw [hs, stateAt_succ, stateAt_succ]
        have hc : (⟨k, by omega⟩ : Fin (J * (6 * L'))).castSucc = ⟨k, by omega⟩ := rfl
        rw [hc, ihk (by omega), hagree ⟨k, by omega⟩ (by dsimp only; omega)]
    exact hall (j.1 * (6 * L') + L') le_rfl
  have hin : getInner j c₁ = getInner j c₂ := by
    funext t; unfold getInner
    exact hagree _ (by have := t.2; dsimp only; omega)
  unfold GoodEnter GoodExit
  rw [hst, hin]

/-- Exterior good-entry mass `μ_fwd e` on zero-cell inputs. -/
private noncomputable def muFwd {J L' : ℕ} (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) (e : GoodExt J L' j) : ℝ :=
  ∑ bx : Bool × (Fin (J * (6 * L')) → Bool), ∑ c : Fin (J * (6 * L')) → Bool,
    if getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkZero e then
      ν.pmf bx * (1 / 2 : ℝ) ^ (J * (6 * L'))
    else 0

private lemma muFwd_props {r J L' : ℕ} (hrL : r ≤ L') (j : Fin J)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) :
    let b := ∑ bx : Bool × (Fin (J * (6 * L')) → Bool),
      if getCell j bx.2 = fun _ => false then ν.pmf bx else 0
    (∀ e, 0 ≤ muFwd j ν e) ∧
    (∀ e, muFwd j ν e ≤ D_mass r j ν e) ∧
    (1 - (1 / 2 : ℝ) ^ L') * b ≤ ∑ e : GoodExt J L' j, muFwd j ν e ∧
    (∑ e : GoodExt J L' j, muFwd j ν e) ≤ b := by
  intro b
  let N := J * (6 * L')
  have hnn : ∀ e, 0 ≤ muFwd j ν e := fun e => by
    unfold muFwd; refine Finset.sum_nonneg fun bx _ => Finset.sum_nonneg fun c _ => ?_
    split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
    · exact le_rfl
  have hleD : ∀ e, muFwd j ν e ≤ D_mass r j ν e := fun e => by
    unfold muFwd D_mass
    refine Finset.sum_le_sum fun bx _ => Finset.sum_le_sum fun c _ => ?_
    by_cases h : getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkZero e
    · have hpin := (goodEnter_zeroCell_ext_and_pin hrL j bx.1 bx.2 c h.1 h.2.1).2
      rw [if_pos h, if_pos ⟨h.2.2, hpin⟩]
    · rw [if_neg h]; split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
      · exact le_rfl
  have hsum_eq : (∑ e : GoodExt J L' j, muFwd j ν e) =
      ∑ bx : Bool × (Fin N → Bool),
        if getCell j bx.2 = fun _ => false then
          ν.pmf bx * ∑ c : Fin N → Bool, if GoodEnter j bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0
        else 0 := by
    unfold muFwd
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [Finset.sum_comm]
    by_cases h0 : getCell j bx.2 = fun _ => false
    · rw [if_pos h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases he : GoodEnter j bx.1 bx.2 c
      · rw [if_pos he]
        let e₀ : GoodExt J L' j := ⟨trapdoorOut bx.1 bx.2 c, (goodEnter_zeroCell_ext_and_pin hrL j bx.1 bx.2 c h0 he).1⟩
        rw [Finset.sum_eq_single e₀]
        · rw [if_pos ⟨h0, he, rfl⟩]
        · intro e _ hne; rw [if_neg]; rintro ⟨_, _, hy⟩; exact hne (mkZero_injective hy.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg he, mul_zero]; exact Finset.sum_eq_zero fun e _ => if_neg (fun h => he h.2.1)
    · rw [if_neg h0]; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => if_neg (fun h => h0 h.1)
  have hsum1 : (∑ _c : Fin N → Bool, (1 / 2 : ℝ) ^ N) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have hle_b : (∑ e : GoodExt J L' j, muFwd j ν e) ≤ b := by
    rw [hsum_eq]; dsimp only [b]
    refine Finset.sum_le_sum fun bx _ => ?_
    split_ifs
    · calc ν.pmf bx * (∑ c : Fin N → Bool, if GoodEnter j bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0)
          ≤ ν.pmf bx * (∑ _c : Fin N → Bool, (1 / 2 : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => by
              by_cases h : GoodEnter j bx.1 bx.2 c <;> simp [h]) (ν.nonneg _)
        _ = ν.pmf bx := by rw [hsum1, mul_one]
    · exact le_rfl
  have hge_b : (1 - (1 / 2 : ℝ) ^ L') * b ≤ ∑ e : GoodExt J L' j, muFwd j ν e := by
    rw [hsum_eq]; dsimp only [b]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun bx _ => ?_
    by_cases h0 : getCell j bx.2 = fun _ => false
    · rw [if_pos h0, if_pos h0, mul_comm (1 - (1 / 2 : ℝ) ^ L')]
      refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg _)
      -- Use `prob_not_goodTrig_le`? Actually we just need `Pr[¬ GoodEnter] ≤ (1/2)^L'`, which is `h1`!
      -- Even simpler: call `prob_not_goodTrig_le`? No, that has `GoodExit` too! Let's prove `Pr[¬GoodEnter] ≤ (1/2)^L'`
      -- directly from `prob_stateAt_true_after_zeros` (identical 15 lines) or call `prob_not_goodTrig_le` with `s = 0`!
      -- Wait: `prob_not_goodTrig_le` with `u = fun _ : Fin 0 => false` and `s = 0` has `GoodExit` = ALWAYS TRUE (`Z = 1`)!!
      -- Let's check: for `u : Fin 0 → Bool` and `s = 0`, `innerPat L' u = 0^{3L'}`, so `trapdoorOut false 0^{3L'} cInt = 0^{3L'}`
      -- (which IS in `GoodInt L' 0`!) and `stateAt = false` ALWAYS! So `∑_{yInt : GoodInt L' 0} q yInt = 1`!
      -- HAHA! `prob_not_goodTrig_le` with `u = Fin.elim0` and `s = 0` gives `Pr[¬ GoodEnter] ≤ (1/2)^L'` in 5 LINES!
      have hbad := prob_not_goodTrig_le (s := 0) j (Fin.elim0 : Fin 0 → Bool) bx.1 bx.2
        (fun t => congrFun h0 ⟨t.1, by omega⟩)
      have hZ1 : (∑ yInt : GoodInt L' 0, trapdoorTransProb false (innerPat L' (Fin.elim0 : Fin 0 → Bool)) yInt.1 false) = 1 := by
        have hzero_in : innerPat L' (Fin.elim0 : Fin 0 → Bool) = fun _ => false := by
          funext t; unfold innerPat; rw [dif_neg]; omega
        have hy0_good : IsGoodInt L' 0 (fun _ : Fin (3 * L') => false) :=
          ⟨by unfold countOnes; simp [boolNat], fun _ _ => rfl⟩
        let y0 : GoodInt L' 0 := ⟨fun _ => false, hy0_good⟩
        rw [Finset.sum_eq_single y0]
        · rw [hzero_in]; simpa [y0] using trapdoorTransProb_allZero (T := 3 * L') (fun _ => false) false
        · intro yInt _ hne
          exfalso; apply hne; apply Subtype.ext; funext t
          by_contra ht
          have h1 : 1 ≤ countOnes yInt.1 := by
            have hle := Finset.single_le_sum (f := fun i => boolNat (yInt.1 i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
            cases hyt : yInt.1 t
            · exact absurd hyt ht
            · rw [hyt] at hle; exact hle
          have := yInt.2.1; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hZ1, sub_self, add_zero] at hbad
      have hle_not : (∑ c : Fin N → Bool, if ¬ GoodEnter j bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0) ≤ (1 / 2 : ℝ) ^ L' := by
        refine le_trans (Finset.sum_le_sum fun c _ => ?_) hbad
        by_cases he : GoodEnter j bx.1 bx.2 c
        · rw [if_neg (not_not.mpr he)]; split_ifs <;> positivity
        · rw [if_pos he, if_pos (fun h => he h.1)]
      have hcompl : (∑ c : Fin N → Bool, if GoodEnter j bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0) +
          (∑ c : Fin N → Bool, if ¬ GoodEnter j bx.1 bx.2 c then (1 / 2 : ℝ) ^ N else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hsum1]
        refine Finset.sum_congr rfl fun c _ => by by_cases h : GoodEnter j bx.1 bx.2 c <;> simp [h]
      linarith
    · rw [if_neg h0, if_neg h0, mul_zero]
  exact ⟨hnn, hleD, hge_b, hle_b⟩

/-- Exact formula for `P_Ω.map Y_good` in the forward perturbation (`0^{6L'} → patCell L' u`):
it equals `(Q_nu ν).pmf y + ε * v_fwd y` where `v_fwd` moves mass `muFwd j ν e * q yInt` from
`mkZero e` to `mkPat e yInt`! -/
private lemma good_map_pmf_fwd {r J L' τ s : ℕ} (hrL : r + τ < L') (hs : 1 ≤ s) (j : Fin J)
    (u : Fin τ → Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν : ProbDist (Bool × (Fin (J * (6 * L')) → Bool))) :
    let N := J * (6 * L')
    let flipDist : ProbDist Bool :=
      { pmf := fun b => if b then ε else 1 - ε
        nonneg := fun b => by cases b <;> simp <;> linarith
        sum_one := by rw [Fintype.sum_bool]; simp }
    let Ω := (Bool × (Fin N → Bool)) × (Fin N → Bool) × Bool
    let P_Ω : ProbDist Ω := ν.prod ((coinDist N).prod flipDist)
    let Y_good : Ω → (Fin N → Bool) := fun ⟨bx, c, fl⟩ =>
      if fl ∧ getCell j bx.2 = (fun _ => false) ∧ (GoodEnter j bx.1 bx.2 c ∧ GoodExit j u s c) then
        trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c
      else trapdoorOut bx.1 bx.2 c
    let q : GoodInt L' s → ℝ := fun yInt => trapdoorTransProb false (innerPat L' u) yInt.1 false
    let Z := ∑ yInt : GoodInt L' s, q yInt
    ∀ y : Fin N → Bool,
      (P_Ω.map Y_good).pmf y = (Q_nu ν).pmf y + ε *
        ((∑ e : GoodExt J L' j, if y = mkZero e then -(muFwd j ν e * Z) else 0) +
         (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then muFwd j ν e * q yInt else 0)) := by
  intro N flipDist Ω P_Ω Y_good q Z y
  let Good : Bool → (Fin N → Bool) → (Fin N → Bool) → Prop := fun s₀ x c => GoodEnter j s₀ x c ∧ GoodExit j u s c
  -- Compute `(P_Ω.map Y_good).pmf y - (Q_nu ν).pmf y`!
  have hdiff : (P_Ω.map Y_good).pmf y - (Q_nu ν).pmf y =
      ε * ((∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
                 trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
           (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
                 trapdoorOut bx.1 bx.2 c = y
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) := by
    rw [Q_nu_pmf_eq]
    unfold ProbDist.map
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool]
    dsimp only [P_Ω, ProbDist.prod, flipDist, Y_good, Good]
    rw [coinDist_pmf]
    by_cases h0 : getCell j bx.2 = fun _ => false <;>
      by_cases hg : GoodEnter j bx.1 bx.2 c ∧ GoodExit j u s c <;>
      by_cases h1 : trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y <;>
      by_cases h2 : trapdoorOut bx.1 bx.2 c = y <;>
      simp [h0, hg, h1, h2] <;> ring
  -- Now prove the coin-independence factorization for `GoodEnter` + `GoodExit`!
  -- Split `c` via `eC : ZeroInner × (Fin (3 * L') → Bool) ≃ (Fin N → Bool)`!
  let ZeroInner := { c₀ : Fin N → Bool // getInner j c₀ = fun _ => false }
  let eC : (ZeroInner × (Fin (3 * L') → Bool)) ≃ (Fin N → Bool) :=
    { toFun := fun ⟨c₀, cInt⟩ => replaceInner j cInt c₀.1
      invFun := fun c => (⟨replaceInner j (fun _ => false) c, getInner_replaceInner j _ c⟩, getInner j c)
      left_inv := fun ⟨⟨c₀, hc₀⟩, cInt⟩ => by
        ext
        · have : replaceInner j (fun _ => false) (replaceInner j cInt c₀) = c₀ := by
            rw [replaceInner_replaceInner, ← hc₀, replaceInner_getInner]
          exact congrFun this _
        · exact congrFun (getInner_replaceInner j cInt c₀) _
      right_inv := fun c => by dsimp only; rw [replaceInner_replaceInner, replaceInner_getInner] }
  -- Key independence: when `getCell j bx.2 = 0^{6L'}`, BOTH `GoodEnter j bx.1 bx.2 c` and
  -- `trapdoorOut bx.1 bx.2 c` are INDEPENDENT of `cInt = getInner j c`!
  have hindep : ∀ (bx : Bool × (Fin N → Bool)) (c₀ : ZeroInner) (cInt : Fin (3 * L') → Bool),
      getCell j bx.2 = (fun _ => false) →
      (GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) ↔ GoodEnter j bx.1 bx.2 c₀.1) ∧
      (GoodEnter j bx.1 bx.2 c₀.1 → trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) = trapdoorOut bx.1 bx.2 c₀.1) := by
    intro bx c₀ cInt h0
    let base0 := j.1 * (6 * L')
    have hcell_end : base0 + 6 * L' ≤ N := by
      have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
      have h2 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
      dsimp only [N]; omega
    have hpre_st : ∀ (k : ℕ) (hk : k ≤ base0 + 2 * L'),
        stateAt bx.1 bx.2 (replaceInner j cInt c₀.1) ⟨k, by omega⟩ = stateAt bx.1 bx.2 c₀.1 ⟨k, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).succ := rfl
        rw [h1, stateAt_succ, stateAt_succ]
        have h2 : (⟨k, by omega⟩ : Fin N).castSucc = ⟨k, by omega⟩ := rfl
        rw [h2, ihk (by omega)]
        have hc : replaceInner j cInt c₀.1 ⟨k, by omega⟩ = c₀.1 ⟨k, by omega⟩ := by
          unfold replaceInner; rw [dif_neg]; dsimp only [base0] at hk; dsimp only; omega
        rw [hc]
    have hge_iff : GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) ↔ GoodEnter j bx.1 bx.2 c₀.1 := by
      unfold GoodEnter; rw [hpre_st (base0 + L') (by omega)]
    refine ⟨hge_iff, fun henter => ?_⟩
    have hpin_c0 := (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 c₀.1 h0 henter).2
    have hpin_c1 := (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 (replaceInner j cInt c₀.1) h0 (hge_iff.mpr henter)).2
    have hpost_st : ∀ (d : ℕ) (hd : base0 + 5 * L' + d ≤ N),
        stateAt bx.1 bx.2 (replaceInner j cInt c₀.1) ⟨base0 + 5 * L' + d, by omega⟩ =
        stateAt bx.1 bx.2 c₀.1 ⟨base0 + 5 * L' + d, by omega⟩ := by
      intro d; induction d with
      | zero => intro _; dsimp only [base0]; simp only [Nat.add_zero]; rw [hpin_c1.2.2.1, hpin_c0.2.2.1]
      | succ d ihd =>
        intro hd
        have h1 : (⟨base0 + 5 * L' + (d + 1), by omega⟩ : Fin (N + 1)) =
            (⟨base0 + 5 * L' + d, by omega⟩ : Fin N).succ := Fin.ext (by simp; omega)
        rw [h1, stateAt_succ, stateAt_succ]
        have h2 : (⟨base0 + 5 * L' + d, by omega⟩ : Fin N).castSucc = ⟨base0 + 5 * L' + d, by omega⟩ := rfl
        rw [h2, ihd (by omega)]
        have hc : replaceInner j cInt c₀.1 ⟨base0 + 5 * L' + d, by omega⟩ = c₀.1 ⟨base0 + 5 * L' + d, by omega⟩ := by
          unfold replaceInner; rw [dif_neg]; dsimp only [base0]; omega
        rw [hc]
    funext t
    by_cases h1 : t.1 < base0 + 2 * L'
    · unfold trapdoorOut
      have ht1 : t.castSucc = ⟨t.1, by omega⟩ := rfl
      rw [ht1, hpre_st t.1 (by omega)]
      have hc : replaceInner j cInt c₀.1 t = c₀.1 t := by
        unfold replaceInner; rw [dif_neg]; dsimp only [base0] at h1; omega
      rw [hc]
    · by_cases h2 : t.1 < base0 + 5 * L'
      · have he0 := (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 c₀.1 h0 henter).1.2
          ⟨t.1 - base0, by omega⟩ (by dsimp only; omega)
        have he1 := (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 (replaceInner j cInt c₀.1) h0 (hge_iff.mpr henter)).1.2
          ⟨t.1 - base0, by omega⟩ (by dsimp only; omega)
        dsimp only [getCell] at he0 he1
        have h1' : trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) t = false :=
          (congrArg (trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1)) (Fin.ext (by dsimp only [base0]; omega))).trans he1
        have h2' : trapdoorOut bx.1 bx.2 c₀.1 t = false :=
          (congrArg (trapdoorOut bx.1 bx.2 c₀.1) (Fin.ext (by dsimp only [base0]; omega))).trans he0
        rw [h1', h2']
      · unfold trapdoorOut
        have ht1 : t.castSucc = ⟨base0 + 5 * L' + (t.1 - (base0 + 5 * L')), by omega⟩ := Fin.ext (by simp; omega)
        rw [ht1, hpost_st (t.1 - (base0 + 5 * L')) (by omega)]
        have hc : replaceInner j cInt c₀.1 t = c₀.1 t := by
          unfold replaceInner; rw [dif_neg]; dsimp only [base0] at h2; omega
        rw [hc]
  -- Helper: for any `e : GoodExt` and any `f : (Fin (3 * L') → Bool) → ℝ`,
  -- `∑ bx, ∑ c₀, ∑ cInt, if getCell j bx.2 = 0 ∧ GoodEnter ∧ out = mkZero e then ν.pmf bx * (1/2)^N * f cInt`
  -- `= muFwd j ν e * (∑ cInt, (1/2)^(3*L') * f cInt)`!
  have hfactor_mu : ∀ (e : GoodExt J L' j) (P_int : (Fin (3 * L') → Bool) → Prop) [DecidablePred P_int],
      (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
        if getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 c ∧
           trapdoorOut bx.1 bx.2 c = mkZero e ∧ P_int (getInner j c)
        then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
      muFwd j ν e * (∑ cInt : Fin (3 * L') → Bool, if P_int cInt then (1 / 2 : ℝ) ^ (3 * L') else 0) := by
    intro e P_int _
    have hpow2 : (2 : ℝ) ^ (3 * L') * (1 / 2 : ℝ) ^ (3 * L') = 1 := by rw [← mul_pow]; norm_num
    unfold muFwd
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun bx _ => ?_
    rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [← Fintype.sum_equiv eC _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
    simp only [eC, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    by_cases h0 : getCell j bx.2 = fun _ => false
    · by_cases hgood : GoodEnter j bx.1 bx.2 c₀.1 ∧ trapdoorOut bx.1 bx.2 c₀.1 = mkZero e
      · have hL : (∑ cInt : Fin (3 * L') → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) ∧
               trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) = mkZero e ∧
               P_int (getInner j (replaceInner j cInt c₀.1))
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
            (ν.pmf bx * (1 / 2 : ℝ) ^ N) * ∑ cInt : Fin (3 * L') → Bool, if P_int cInt then 1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun cInt _ => ?_
          have ⟨hi1, hi2⟩ := hindep bx c₀ cInt h0
          rw [getInner_replaceInner]
          have h1 : GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) := hi1.mpr hgood.1
          have h2 : trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) = mkZero e := (hi2 hgood.1).trans hgood.2
          by_cases hp : P_int cInt <;> simp [h0, h1, h2, hp]
        have hR : (∑ cInt : Fin (3 * L') → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) ∧
               trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) = mkZero e
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
            (2 : ℝ) ^ (3 * L') * (ν.pmf bx * (1 / 2 : ℝ) ^ N) := by
          trans (∑ _cInt : Fin (3 * L') → Bool, ν.pmf bx * (1 / 2 : ℝ) ^ N)
          · refine Finset.sum_congr rfl fun cInt _ => ?_
            have ⟨hi1, hi2⟩ := hindep bx c₀ cInt h0
            rw [if_pos ⟨h0, hi1.mpr hgood.1, (hi2 hgood.1).trans hgood.2⟩]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hL, hR]
        have hsum_scale : (∑ cInt : Fin (3 * L') → Bool, if P_int cInt then (1 / 2 : ℝ) ^ (3 * L') else 0) =
            (1 / 2 : ℝ) ^ (3 * L') * ∑ cInt : Fin (3 * L') → Bool, if P_int cInt then 1 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cInt _ => by split_ifs <;> ring
        rw [hsum_scale]
        calc ν.pmf bx * (1 / 2 : ℝ) ^ N * ∑ cInt : Fin (3 * L') → Bool, (if P_int cInt then (1 : ℝ) else 0)
            = ((2 : ℝ) ^ (3 * L') * (1 / 2 : ℝ) ^ (3 * L')) *
                (ν.pmf bx * (1 / 2 : ℝ) ^ N * ∑ cInt : Fin (3 * L') → Bool, (if P_int cInt then (1 : ℝ) else 0)) := by
              rw [hpow2, one_mul]
          _ = (2 : ℝ) ^ (3 * L') * (ν.pmf bx * (1 / 2 : ℝ) ^ N) *
                ((1 / 2 : ℝ) ^ (3 * L') * ∑ cInt : Fin (3 * L') → Bool, (if P_int cInt then (1 : ℝ) else 0)) := by ring
      · have hL0 : (∑ cInt : Fin (3 * L') → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) ∧
               trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) = mkZero e ∧
               P_int (getInner j (replaceInner j cInt c₀.1))
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
          Finset.sum_eq_zero fun cInt _ => if_neg fun h => by
            have ⟨hi1, hi2⟩ := hindep bx c₀ cInt h0
            have he1 := hi1.mp h.2.1
            exact hgood ⟨he1, (hi2 he1).symm.trans h.2.2.1⟩
        have hR0 : (∑ cInt : Fin (3 * L') → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ GoodEnter j bx.1 bx.2 (replaceInner j cInt c₀.1) ∧
               trapdoorOut bx.1 bx.2 (replaceInner j cInt c₀.1) = mkZero e
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 :=
          Finset.sum_eq_zero fun cInt _ => if_neg fun h => by
            have ⟨hi1, hi2⟩ := hindep bx c₀ cInt h0
            have he1 := hi1.mp h.2.1
            exact hgood ⟨he1, (hi2 he1).symm.trans h.2.2⟩
        rw [hL0, hR0, zero_mul]
    · simp [h0]
  -- Evaluate the two sums in `hdiff` using `hfactor_mu` and `goodTrig_patCell_out_and_pin`!
  have hterm1 : (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
        if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
           trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y
        then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
      ∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then muFwd j ν e * q yInt else 0 := by
    by_cases hP : ∃ e : GoodExt J L' j, ∃ yInt : GoodInt L' s, y = mkPat e yInt
    · obtain ⟨e₀, y₀, hy_eq⟩ := hP
      have hRHS : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then muFwd j ν e * q yInt else 0) =
          muFwd j ν e₀ * q y₀ := by
        rw [Finset.sum_eq_single e₀]
        · rw [Finset.sum_eq_single y₀]
          · simp [hy_eq]
          · intro yInt _ hne; rw [if_neg]; intro h; exact hne (mkPat_injective _ _ _ _ (hy_eq.symm.trans h)).2.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro e _ hne; refine Finset.sum_eq_zero fun yInt _ => if_neg fun h =>
            hne (mkPat_injective _ _ _ _ (hy_eq.symm.trans h)).1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hRHS]
      have hfm := hfactor_mu e₀ (fun cInt => trapdoorOut false (innerPat L' u) cInt = y₀.1 ∧
          stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false)
      have hq_eq : (∑ cInt : Fin (3 * L') → Bool,
            if trapdoorOut false (innerPat L' u) cInt = y₀.1 ∧
               stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false
            then (1 / 2 : ℝ) ^ (3 * L') else 0) = q y₀ := by
        unfold q trapdoorTransProb; simp only [coinDist_pmf]
      rw [hq_eq] at hfm
      rw [← hfm]
      refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => ?_
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h0, ⟨henter, hexit⟩, hout⟩
        have hpat := (goodTrig_patCell_out_and_pin hrL j u bx.1 bx.2 c h0 henter hexit).1
        have hmk : mkPat ⟨trapdoorOut bx.1 bx.2 c, (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 c h0 henter).1⟩
            ⟨trapdoorOut false (innerPat L' u) (getInner j c), hexit.1⟩ = mkPat e₀ y₀ := by
          rw [← hpat, hout, hy_eq]
        have ⟨he_eq, hy_eq'⟩ := mkPat_injective _ _ _ _ hmk
        exact ⟨h0, henter, congrArg Subtype.val he_eq, congrArg Subtype.val hy_eq', hexit.2⟩
      · rintro ⟨h0, henter, hout0, hout_in, hst_in⟩
        have hexit : GoodExit j u s c := ⟨hout_in ▸ y₀.2, hst_in⟩
        refine ⟨h0, ⟨henter, hexit⟩, ?_⟩
        have hpat := (goodTrig_patCell_out_and_pin hrL j u bx.1 bx.2 c h0 henter hexit).1
        rw [hpat, hy_eq]
        have he_sub : (⟨trapdoorOut bx.1 bx.2 c, (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 c h0 henter).1⟩ : GoodExt J L' j) = e₀ :=
          Subtype.ext hout0
        have hy_sub : (⟨trapdoorOut false (innerPat L' u) (getInner j c), hexit.1⟩ : GoodInt L' s) = y₀ :=
          Subtype.ext hout_in
        rw [he_sub, hy_sub]
    · have hRHS : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then muFwd j ν e * q yInt else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun yInt _ => if_neg fun h => hP ⟨e, yInt, h⟩
      rw [hRHS]
      refine Finset.sum_eq_zero fun bx _ => Finset.sum_eq_zero fun c _ => if_neg ?_
      rintro ⟨h0, ⟨henter, hexit⟩, hout⟩
      have hpat := (goodTrig_patCell_out_and_pin hrL j u bx.1 bx.2 c h0 henter hexit).1
      exact hP ⟨_, _, hout.symm.trans hpat⟩
  have hterm2 : (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
        if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = y
        then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
      ∑ e : GoodExt J L' j, if y = mkZero e then muFwd j ν e * Z else 0 := by
    by_cases hZ : ∃ e : GoodExt J L' j, y = mkZero e
    · obtain ⟨e₀, hy_eq⟩ := hZ
      have hRHS : (∑ e : GoodExt J L' j, if y = mkZero e then muFwd j ν e * Z else 0) = muFwd j ν e₀ * Z := by
        rw [Finset.sum_eq_single e₀]
        · simp [hy_eq]
        · intro e _ hne; rw [if_neg]; intro h; exact hne (mkZero_injective (hy_eq.symm.trans h)).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hRHS]
      have hfm := hfactor_mu e₀ (fun cInt => IsGoodInt L' s (trapdoorOut false (innerPat L' u) cInt) ∧
          stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false)
      have hZ_eq : (∑ cInt : Fin (3 * L') → Bool,
            if IsGoodInt L' s (trapdoorOut false (innerPat L' u) cInt) ∧
               stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false
            then (1 / 2 : ℝ) ^ (3 * L') else 0) = Z := by
        unfold Z q trapdoorTransProb; simp only [coinDist_pmf]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cInt _ => ?_
        by_cases hg : IsGoodInt L' s (trapdoorOut false (innerPat L' u) cInt) ∧
            stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false
        · rw [if_pos hg]
          let y₀ : GoodInt L' s := ⟨trapdoorOut false (innerPat L' u) cInt, hg.1⟩
          symm; rw [Finset.sum_eq_single y₀]
          · simp [y₀, hg.2]
          · intro yInt _ hne; rw [if_neg]; rintro ⟨h, _⟩; exact hne (Subtype.ext h.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hg]; symm; refine Finset.sum_eq_zero fun yInt _ => if_neg ?_
          rintro ⟨hout, hst⟩; exact hg ⟨hout ▸ yInt.2, hst⟩
      rw [hZ_eq] at hfm
      rw [← hfm]
      refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => ?_
      refine if_congr ?_ rfl rfl
      rw [hy_eq]; unfold Good GoodExit; tauto
    · have hRHS : (∑ e : GoodExt J L' j, if y = mkZero e then muFwd j ν e * Z else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => if_neg fun h => hZ ⟨e, h⟩
      rw [hRHS]
      refine Finset.sum_eq_zero fun bx _ => Finset.sum_eq_zero fun c _ => if_neg ?_
      rintro ⟨h0, ⟨henter, _⟩, hout⟩
      exact hZ ⟨⟨trapdoorOut bx.1 bx.2 c, (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 bx.2 c h0 henter).1⟩, hout.symm⟩
  have hneg : (∑ e : GoodExt J L' j, if y = mkZero e then -(muFwd j ν e * Z) else 0) =
      -(∑ e : GoodExt J L' j, if y = mkZero e then muFwd j ν e * Z else 0) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [hterm1, hterm2] at hdiff
  rw [hneg]; linarith

/-! ### 3. Finite-`L'` Forward Variational Inequality -/

set_option maxHeartbeats 400000 in
/-- **Finite-`L'` forward variational inequality**:
For an optimal stationary order-`r` Markov chain `(κ, π)` with `0 < π_ctx(0^r)` and `0 < p₀`,
and any pattern `u : Fin τ → Bool` of weight `s ≥ 1` (`r + τ < L'`), for every `ε ∈ (0, 1/2)`:
`E_fwd - (1/2)^L' * |E_fwd| - Δ_mis - err_mis - err_pin - err_bad ≤ 0`. -/
theorem localvar_forward_finite_ineq {r L' τ s : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD)
    (hπ0 : 0 < (ctxMarginal π).pmf (zeroCtx r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false)
    (hs : 1 ≤ s) (hL : r + τ < L')
    (u : Fin τ → Bool) (hu_ne : (fun _ : Fin (6 * L') => false) ≠ patCell L' u)
    (Δ_mis : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (p_bad : ℝ) (hp_bad_pos : 0 < p_bad)
    (hp_bad_ge : (1 / 2 : ℝ) ^ L' +
      (1 - ∑ yInt : GoodInt L' s, trapdoorTransProb false (innerPat L' u) yInt.1 false) ≤ p_bad)
    (hη_le : ε * p_bad ≤ 1 / 2) :
    let p₀ := κ.stepProb (zeroCtx r) false
    let π₀ := (ctxMarginal π).pmf (zeroCtx r)
    let q : GoodInt L' s → ℝ := fun yInt => trapdoorTransProb false (innerPat L' u) yInt.1 false
    let u_ext : ℕ → Bool := fun k => if h : k < τ then u ⟨k, h⟩ else false
    let err_mis := |(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
      6 * (1 / 2 : ℝ) ^ L'
    let err_pin := (1 / (ε * Real.log 2)) *
      (2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
    let err_bad := (6 * (L' : ℝ) + 4) * (p_bad * (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * p_bad)) + 2))
    let E_fwd := ∑ yInt : GoodInt L' s, q yInt * (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))
    E_fwd - (1 / 2 : ℝ) ^ L' * |E_fwd| - Δ_mis - err_mis - err_pin - err_bad ≤ 0 := by
  intro p₀ π₀ q u_ext err_mis err_pin err_bad E_fwd
  by_contra hgt
  push Not at hgt
  set γ := E_fwd - (1 / 2 : ℝ) ^ L' * |E_fwd| - Δ_mis - err_mis - err_pin - err_bad
  have hγ_pos : 0 < γ := hgt
  let b_lo := π₀ * p₀ ^ (6 * L')
  have hb_lo_pos : 0 < b_lo := mul_pos hπ0 (pow_pos hp0 _)
  let δ := ε * b_lo * γ
  have hδ_pos : 0 < δ := mul_pos (mul_pos hε0 hb_lo_pos) hγ_pos
  have htele := telescoping_F_block_le_zero κ π hπ hopt (m := 6 * L') (by omega) (δ := δ)
    (fun J k => iterPerturb (fun _ => false) (patCell L' u) hu_ne ε (le_of_lt hε0) (by linarith)
      (markovNu κ π (J * (6 * L'))) k)
    (fun _ _ => rfl) ?_
  · linarith
  · intro J hJ j_nat hj_lt
    let j : Fin J := ⟨j_nat, hj_lt⟩
    let N := J * (6 * L')
    let ν := iterPerturb (fun _ => false) (patCell L' u) hu_ne ε (le_of_lt hε0) (by linarith)
      (markovNu κ π N) j.1
    let ν' := cellPerturb j (fun _ => false) (patCell L' u) hu_ne ε (le_of_lt hε0) (by linarith) ν
    have hstep_eq : iterPerturb (fun _ => false) (patCell L' u) hu_ne ε (le_of_lt hε0) (by linarith)
        (markovNu κ π (J * (6 * L'))) (j_nat + 1) = ν' := by
      simp only [iterPerturb, hj_lt, ↓reduceDIte, ν', ν, j, N]
    rw [hstep_eq]
    let b := ∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = (fun _ => false) then ν.pmf bx else 0
    have hb_ge : b_lo ≤ b := by
      dsimp only [b, ν, b_lo, π₀, p₀]
      rw [iterPerturb_cell_prob (fun _ => false) (patCell L' u) hu_ne ε (le_of_lt hε0) (by linarith) _ j j.1 le_rfl]
      exact markovNu_zeroCell_prob_ge κ π hπ j
    have hb_le1 : b ≤ 1 := by
      calc b ≤ ∑ bx : Bool × (Fin N → Bool), ν.pmf bx :=
            Finset.sum_le_sum fun bx _ => by split_ifs; · exact le_rfl
                                             · exact ν.nonneg bx
        _ = 1 := ν.sum_one
    have hb_pos : 0 < b := lt_of_lt_of_le hb_lo_pos hb_ge
    -- 1. Bad-trigger entropy bound via `single_cell_bad_trigger_entropy_le`
    let Good : Bool → (Fin N → Bool) → (Fin N → Bool) → Prop :=
      fun s₀ x c => GoodEnter j s₀ x c ∧ GoodExit j u s c
    have hbad_cpl := single_cell_bad_trigger_entropy_le j (fun _ => false) (patCell L' u) hu_ne
      ε (le_of_lt hε0) (by linarith) ν Good (goodTrig_indep_post j u) p_bad (le_of_lt hp_bad_pos)
      (fun bx h0 => le_trans (prob_not_goodTrig_le j u bx.1 bx.2 (fun t => congrFun h0 ⟨t.1, by omega⟩)) hp_bad_ge)
      (mul_pos (mul_pos hε0 hb_pos) hp_bad_pos)
      (by calc ε * b * p_bad ≤ ε * 1 * p_bad :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le1 (le_of_lt hε0)) (le_of_lt hp_bad_pos)
            _ = ε * p_bad := by ring
            _ ≤ 1 / 2 := hη_le)
    -- Bound `(6*L' + 4) * (η * (log2 (1/η) + 2)) ≤ ε * b * err_bad` using `b_lo ≤ b`!
    have hlog_mono : log2 (1 / (ε * b * p_bad)) ≤ log2 (1 / (ε * b_lo * p_bad)) := by
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (le_of_lt (Real.log_pos (by norm_num)))
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_ge (le_of_lt hε0)) (le_of_lt hp_bad_pos))
    let flipDist : ProbDist Bool :=
      { pmf := fun b => if b then ε else 1 - ε
        nonneg := fun b => by cases b <;> simp <;> linarith
        sum_one := by rw [Fintype.sum_bool]; simp }
    let Ω := (Bool × (Fin N → Bool)) × (Fin N → Bool) × Bool
    let P_Ω : ProbDist Ω := ν.prod ((coinDist N).prod flipDist)
    let Y_good : Ω → (Fin N → Bool) := fun ⟨bx, c, fl⟩ =>
      if fl ∧ getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c then
        trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c
      else trapdoorOut bx.1 bx.2 c
    have hbad_err : |shannonEntropy (Q_nu ν') - shannonEntropy (P_Ω.map Y_good)| ≤ ε * b * err_bad := by
      refine le_trans hbad_cpl.2 ?_
      dsimp only [err_bad]
      have hmul : (6 * (L' : ℝ) + 4) * (ε * b * p_bad * (log2 (1 / (ε * b * p_bad)) + 2)) ≤
          (6 * (L' : ℝ) + 4) * (ε * b * p_bad * (log2 (1 / (ε * b_lo * p_bad)) + 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      linarith
    -- 2. Entropy transfer lower bound via `entropy_transfer_forward_lb`!
    have ⟨hμ_nn, hμ_leD, hμ_ge, hμ_le⟩ := muFwd_props (r := r) (by omega) j ν
    have hZ_le1 : ∑ yInt : GoodInt L' s, q yInt ≤ 1 := by
      unfold q trapdoorTransProb; simp only [coinDist_pmf]
      rw [Finset.sum_comm]
      have hsum1 : (∑ _cInt : Fin (3 * L') → Bool, (1 / 2 : ℝ) ^ (3 * L')) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      rw [← hsum1]
      refine Finset.sum_le_sum fun cInt _ => ?_
      by_cases hg : IsGoodInt L' s (trapdoorOut false (innerPat L' u) cInt) ∧
          stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false
      · let y₀ : GoodInt L' s := ⟨trapdoorOut false (innerPat L' u) cInt, hg.1⟩
        rw [Finset.sum_eq_single y₀]
        · simp [y₀, hg.2]
        · intro yInt _ hne; rw [if_neg]; rintro ⟨h, _⟩; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]; · positivity
        intro yInt _; rw [if_neg]; rintro ⟨hout, hst⟩; exact hg ⟨hout ▸ yInt.2, hst⟩
    have htrans := entropy_transfer_forward_lb (Q_nu ν) (mkZero (j := j)) (mkPat (j := j))
      mkZero_injective mkPat_injective (mkZero_ne_mkPat hs)
      (muFwd j ν) (D_mass r j ν) (B0_mass r j ν) q (fun yInt => R_L κ L' yInt.1) (By_mass r j ν)
      hμ_nn (fun yInt => trapdoorTransProb_nonneg _ _ _ _) hZ_le1 hμ_leD
      (B0_mass_nonneg r j ν) (fun yInt => R_L_nonneg κ L' yInt.1) (By_mass_nonneg r j ν)
      (Q_nu_mkZero_eq r j ν)
      (Q_nu_mkPat_eq κ π hp0 (by omega) _ _ hu_ne ε (le_of_lt hε0) (by linarith) j j.1 le_rfl)
      hε0 (by linarith)
    -- Match `Q_good` in `htrans` with `P_Ω.map Y_good` via `good_map_pmf_fwd`!
    have hprob_eq : ∀ {P Q : ProbDist (Fin N → Bool)}, (∀ y, P.pmf y = Q.pmf y) → P = Q := by
      intro P Q h; cases P; cases Q; congr; exact funext h
    have htrans' : ε * ((∑ e : GoodExt J L' j, muFwd j ν e) * E_fwd) -
          (1 / Real.log 2) * (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
        shannonEntropy (P_Ω.map Y_good) - shannonEntropy (Q_nu ν) := by
      dsimp only at htrans
      rw [← mul_assoc]
      convert htrans using 2
      congr 1; apply hprob_eq; intro y
      exact good_map_pmf_fwd hL hs j u ε (le_of_lt hε0) (by linarith) ν y
    -- Bound the unpinned remainder term `(1 / Real.log 2) * ∑ e, ∑ yInt, By_mass ≤ ε * b * err_pin`!
    have hpin_bound := unpinned_remainder_sum_le (s := s) κ π hp0 (by omega) hs
      (fun _ => false) (patCell L' u) hu_ne ε (le_of_lt hε0) (by linarith) j j.1 le_rfl
    have hBy_le : (1 / Real.log 2) * (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
        ε * b * err_pin := by
      have hB0_nn : 0 ≤ ∑ e : GoodExt J L' j, B0_mass r j ν e :=
        Finset.sum_nonneg fun e _ => B0_mass_nonneg r j ν e
      have hBy_sum : (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
          2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) * p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L' := by
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hrew_pin : ε * b_lo * err_pin =
          (1 / Real.log 2) * (2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) *
            p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L') := by
        let C_pin : ℝ := 2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r)
        have hε_ne : ε ≠ 0 := ne_of_gt hε0
        have hπ_ne : π₀ ≠ 0 := ne_of_gt hπ0
        calc ε * b_lo * err_pin
            = (ε / (ε * Real.log 2)) * (π₀ * (C_pin / π₀)) * p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L' := by
                dsimp only [b_lo, err_pin, C_pin]; ring
          _ = (1 / Real.log 2) * C_pin * p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L' := by
                rw [mul_div_cancel₀ _ hπ_ne, show ε / (ε * Real.log 2) = 1 / Real.log 2 by
                  rw [div_mul_eq_div_div, div_self hε_ne]]
          _ = (1 / Real.log 2) * (C_pin * p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L') := by ring
      have h1 : (1 / Real.log 2) * (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt) ≤
          ε * b_lo * err_pin := by
        rw [hrew_pin]; exact mul_le_mul_of_nonneg_left hBy_sum (by positivity)
      have herr_pin_nn : 0 ≤ err_pin := by dsimp only [err_pin]; positivity
      have h2 : ε * b_lo * err_pin ≤ ε * b * err_pin :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_ge (le_of_lt hε0)) herr_pin_nn
      exact le_trans h1 h2
    -- Bound `(∑ e, muFwd j ν e) * E_fwd ≥ b * (E_fwd - (1 / 2)^L' * |E_fwd|)`!
    have hE_lb : b * (E_fwd - (1 / 2 : ℝ) ^ L' * |E_fwd|) ≤ (∑ e : GoodExt J L' j, muFwd j ν e) * E_fwd := by
      have h1 : |(∑ e : GoodExt J L' j, muFwd j ν e) - b| ≤ (1 / 2 : ℝ) ^ L' * b := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 : |((∑ e : GoodExt J L' j, muFwd j ν e) - b) * E_fwd| ≤ (1 / 2 : ℝ) ^ L' * b * |E_fwd| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      linarith [(abs_le.mp h2).1]
    -- Mismatch bound from `cellPerturb_mismatch_change_fwd`!
    have hmis := cellPerturb_mismatch_change_fwd (by omega) j u hu_ne ε (le_of_lt hε0) (by linarith) ν Δ_mis
    have hmis_ub : d_nu ν' - d_nu ν ≤ ε * b * (Δ_mis + err_mis) := by
      have h := (abs_le.mp hmis).2
      dsimp only [err_mis]; linarith
    -- Combine all 4 pieces to get `F_block ν' - F_block ν ≥ ε * b * γ ≥ δ`!
    have hH_lb : ε * b * (E_fwd - (1 / 2 : ℝ) ^ L' * |E_fwd| - err_pin - err_bad) ≤
        shannonEntropy (Q_nu ν') - shannonEntropy (Q_nu ν) := by
      have h1 := (abs_le.mp hbad_err).1
      have h2 : ε * (b * (E_fwd - (1 / 2 : ℝ) ^ L' * |E_fwd|)) ≤ ε * ((∑ e : GoodExt J L' j, muFwd j ν e) * E_fwd) :=
        mul_le_mul_of_nonneg_left hE_lb (le_of_lt hε0)
      linarith
    have hF_lb : ε * b * γ ≤ F_block ν' - F_block ν := by
      unfold F_block; dsimp only [γ]; linarith
    have hδ_le : δ ≤ ε * b * γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_ge (le_of_lt hε0)) (le_of_lt hγ_pos)
    exact le_trans hδ_le hF_lb

set_option maxHeartbeats 800000 in
/-- **Finite-`L'` reverse variational inequality**:
When `a_u := zeroBgRelProb κ u > 0` and `∀ yInt : GoodInt L' s, 0 < R_L κ L' yInt.1`,
reversing `patCell L' u → 0^{6L'}` yields an explicit upper bound on
`∑ yInt, q yInt * log2 ((1 - ε) * R_L yInt) - Z * log2 (1 + ε * a_u + err_B0) + Δ_mis`! -/
theorem localvar_reverse_finite_ineq {r L' τ s : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD)
    (hπ0 : 0 < (ctxMarginal π).pmf (zeroCtx r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false)
    (hs : 1 ≤ s) (hL : r + τ < L')
    (u : Fin τ → Bool) (hu_ne : patCell L' u ≠ fun _ : Fin (6 * L') => false)
    (ha_u : 0 < zeroBgRelProb κ u)
    (hR_pos : ∀ yInt : GoodInt L' s, 0 < R_L κ L' yInt.1)
    (Δ_mis : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (p_bad : ℝ) (hp_bad_pos : 0 < p_bad)
    (hp_bad_ge : (1 / 2 : ℝ) ^ L' +
      (1 - ∑ yInt : GoodInt L' s, trapdoorTransProb false (innerPat L' u) yInt.1 false) ≤ p_bad)
    (hη_le : ε * p_bad ≤ 1 / 2)
    (hL_half : (1 / 2 : ℝ) ^ L' ≤ 1 / 2) :
    let p₀ := κ.stepProb (zeroCtx r) false
    let π₀ := (ctxMarginal π).pmf (zeroCtx r)
    let a_u := zeroBgRelProb κ u
    let q : GoodInt L' s → ℝ := fun yInt => trapdoorTransProb false (innerPat L' u) yInt.1 false
    let Z := ∑ yInt : GoodInt L' s, q yInt
    let u_ext : ℕ → Bool := fun k => if h : k < τ then u ⟨k, h⟩ else false
    let err_mis := |(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| +
      6 * (1 / 2 : ℝ) ^ L'
    let err_B0 := 4 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'
    let err_bad := (6 * (L' : ℝ) + 4) * (p_bad * (log2 (1 / (ε * (a_u * π₀ * p₀ ^ (6 * L')) * p_bad)) + 2))
    let E_rev := (∑ yInt : GoodInt L' s, q yInt * log2 ((1 - ε) * R_L κ L' yInt.1)) -
      Z * log2 (1 + ε * a_u + err_B0)
    E_rev - (1 / 2 : ℝ) ^ L' * |E_rev| + Δ_mis - err_mis - err_bad ≤ 0 := by
  intro p₀ π₀ a_u q Z u_ext err_mis err_B0 err_bad E_rev
  by_contra hgt
  push Not at hgt
  set γ := E_rev - (1 / 2 : ℝ) ^ L' * |E_rev| + Δ_mis - err_mis - err_bad
  have hγ_pos : 0 < γ := hgt
  let b_lo := a_u * π₀ * p₀ ^ (6 * L')
  have hb_lo_pos : 0 < b_lo := mul_pos (mul_pos ha_u hπ0) (pow_pos hp0 _)
  let δ := ε * b_lo * γ
  have hδ_pos : 0 < δ := mul_pos (mul_pos hε0 hb_lo_pos) hγ_pos
  have htele := telescoping_F_block_le_zero κ π hπ hopt (m := 6 * L') (by omega) (δ := δ)
    (fun J k => iterPerturb (patCell L' u) (fun _ => false) hu_ne ε (le_of_lt hε0) (by linarith)
      (markovNu κ π (J * (6 * L'))) k)
    (fun _ _ => rfl) ?_
  · linarith
  · intro J hJ j_nat hj_lt
    let j : Fin J := ⟨j_nat, hj_lt⟩
    let N := J * (6 * L')
    let ν := iterPerturb (patCell L' u) (fun _ => false) hu_ne ε (le_of_lt hε0) (by linarith)
      (markovNu κ π N) j.1
    let ν' := cellPerturb j (patCell L' u) (fun _ => false) hu_ne ε (le_of_lt hε0) (by linarith) ν
    have hstep_eq : iterPerturb (patCell L' u) (fun _ => false) hu_ne ε (le_of_lt hε0) (by linarith)
        (markovNu κ π (J * (6 * L'))) (j_nat + 1) = ν' := by
      simp only [iterPerturb, hj_lt, ↓reduceDIte, ν', ν, j, N]
    rw [hstep_eq]
    let b_zero := ∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = (fun _ => false) then ν.pmf bx else 0
    let b_pat := ∑ bx : Bool × (Fin N → Bool), if getCell j bx.2 = patCell L' u then ν.pmf bx else 0
    have hb_pat_eq : b_pat = a_u * b_zero := by
      dsimp only [b_pat, b_zero]
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun bx _ => (bx.1, replaceCell j (fun _ => false) bx.2))
        (fun bx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩)
        (fun bx₁ h1 bx₂ h2 heq => by
          have hg1 := (Finset.mem_filter.mp h1).2
          have hg2 := (Finset.mem_filter.mp h2).2
          have hs := (Prod.mk.inj heq).1
          have hx := (Prod.mk.inj heq).2
          refine Prod.ext hs ?_
          calc bx₁.2 = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx₁.2) := by
                rw [replaceCell_replaceCell, ← hg1, replaceCell_getCell]
            _ = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx₂.2) := by rw [hx]
            _ = bx₂.2 := by rw [replaceCell_replaceCell, ← hg2, replaceCell_getCell])
        (fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          exact ⟨(bx.1, replaceCell j (patCell L' u) bx.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩,
            Prod.ext rfl (by rw [replaceCell_replaceCell, ← hg, replaceCell_getCell])⟩)
        fun bx h => by
          have hg := (Finset.mem_filter.mp h).2
          have hrep : bx.2 = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx.2) := by
            rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]
          have hrat := iterPerturb_pat_ratio κ π hp0 hL u (patCell L' u) (fun _ => false) hu_ne
            ε (le_of_lt hε0) (by linarith) j j.1 le_rfl bx.1 (replaceCell j (fun _ => false) bx.2)
            (getCell_replaceCell_self j _ _)
          dsimp only [ν, a_u]; rw [← hrep] at hrat; exact hrat
    have hb_zero_ge : π₀ * p₀ ^ (6 * L') ≤ b_zero := by
      dsimp only [b_zero, ν, π₀, p₀]
      rw [iterPerturb_cell_prob (patCell L' u) (fun _ => false) hu_ne ε (le_of_lt hε0) (by linarith) _ j j.1 le_rfl]
      exact markovNu_zeroCell_prob_ge κ π hπ j
    have hb_pat_ge : b_lo ≤ b_pat := by dsimp only [b_lo]; rw [hb_pat_eq]; nlinarith
    have hb_pat_le1 : b_pat ≤ 1 := by
      calc b_pat ≤ ∑ bx : Bool × (Fin N → Bool), ν.pmf bx :=
            Finset.sum_le_sum fun bx _ => by split_ifs; · exact le_rfl
                                             · exact ν.nonneg bx
        _ = 1 := ν.sum_one
    have hb_pat_pos : 0 < b_pat := lt_of_lt_of_le hb_lo_pos hb_pat_ge
    -- 1. Bad-trigger entropy bound via `single_cell_bad_trigger_entropy_le`
    let Good : Bool → (Fin N → Bool) → (Fin N → Bool) → Prop :=
      fun s₀ x c => GoodEnter j s₀ x c ∧ GoodExit j u s c
    have hx_pat_pre : ∀ bx : Bool × (Fin N → Bool), getCell j bx.2 = patCell L' u →
        ∀ t : Fin L', getCell j bx.2 ⟨t.1, by omega⟩ = false := by
      intro bx hp t; rw [hp]; unfold patCell; rw [dif_neg]; have := t.2; dsimp only; omega
    have hbad_cpl := single_cell_bad_trigger_entropy_le j (patCell L' u) (fun _ => false) hu_ne
      ε (le_of_lt hε0) (by linarith) ν Good (goodTrig_indep_post j u) p_bad (le_of_lt hp_bad_pos)
      (fun bx hp => le_trans (prob_not_goodTrig_le j u bx.1 bx.2 (hx_pat_pre bx hp)) hp_bad_ge)
      (mul_pos (mul_pos hε0 hb_pat_pos) hp_bad_pos)
      (by calc ε * b_pat * p_bad ≤ ε * 1 * p_bad :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_pat_le1 (le_of_lt hε0)) (le_of_lt hp_bad_pos)
            _ = ε * p_bad := by ring
            _ ≤ 1 / 2 := hη_le)
    have hlog_mono : log2 (1 / (ε * b_pat * p_bad)) ≤ log2 (1 / (ε * b_lo * p_bad)) := by
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (le_of_lt (Real.log_pos (by norm_num)))
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_pat_ge (le_of_lt hε0)) (le_of_lt hp_bad_pos))
    let flipDist : ProbDist Bool :=
      { pmf := fun b => if b then ε else 1 - ε
        nonneg := fun b => by cases b <;> simp <;> linarith
        sum_one := by rw [Fintype.sum_bool]; simp }
    let Ω := (Bool × (Fin N → Bool)) × (Fin N → Bool) × Bool
    let P_Ω : ProbDist Ω := ν.prod ((coinDist N).prod flipDist)
    let Y_good : Ω → (Fin N → Bool) := fun ⟨bx, c, fl⟩ =>
      if fl ∧ getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c then
        trapdoorOut bx.1 (replaceCell j (fun _ => false) bx.2) c
      else trapdoorOut bx.1 bx.2 c
    have hbad_err : |shannonEntropy (Q_nu ν') - shannonEntropy (P_Ω.map Y_good)| ≤ ε * b_pat * err_bad := by
      refine le_trans hbad_cpl.2 ?_
      dsimp only [err_bad]
      have hmul : (6 * (L' : ℝ) + 4) * (ε * b_pat * p_bad * (log2 (1 / (ε * b_pat * p_bad)) + 2)) ≤
          (6 * (L' : ℝ) + 4) * (ε * b_pat * p_bad * (log2 (1 / (ε * b_lo * p_bad)) + 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      linarith
    -- 2. Define `muRev e := a_u * muFwd j ν e` and verify ALL hypotheses of `entropy_transfer_reverse_lb`!
    let muRev : GoodExt J L' j → ℝ := fun e => a_u * muFwd j ν e
    have ⟨hμf_nn, hμf_leD, hμf_ge, hμf_le⟩ := muFwd_props (r := r) (by omega) j ν
    have hμr_nn : ∀ e, 0 ≤ muRev e := fun e => mul_nonneg (le_of_lt ha_u) (hμf_nn e)
    have hμr_leD : ∀ e, muRev e ≤ a_u * D_mass r j ν e := fun e => mul_le_mul_of_nonneg_left (hμf_leD e) (le_of_lt ha_u)
    have hμr_sum_eq : (∑ e : GoodExt J L' j, muRev e) = a_u * ∑ e : GoodExt J L' j, muFwd j ν e := by
      dsimp only [muRev]; rw [← Finset.mul_sum]
    have hμr_ge : (1 - (1 / 2 : ℝ) ^ L') * b_pat ≤ ∑ e : GoodExt J L' j, muRev e := by
      rw [hμr_sum_eq, hb_pat_eq]; nlinarith
    have hμr_le : (∑ e : GoodExt J L' j, muRev e) ≤ b_pat := by
      rw [hμr_sum_eq, hb_pat_eq]; nlinarith
    have hb'_pos : 0 < ∑ e : GoodExt J L' j, muRev e := by nlinarith
    have hZ_le1 : ∑ yInt : GoodInt L' s, q yInt ≤ 1 := by
      unfold q trapdoorTransProb; simp only [coinDist_pmf]
      rw [Finset.sum_comm]
      have hsum1 : (∑ _cInt : Fin (3 * L') → Bool, (1 / 2 : ℝ) ^ (3 * L')) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      rw [← hsum1]
      refine Finset.sum_le_sum fun cInt _ => ?_
      by_cases hg : IsGoodInt L' s (trapdoorOut false (innerPat L' u) cInt) ∧
          stateAt false (innerPat L' u) cInt (Fin.last (3 * L')) = false
      · let y₀ : GoodInt L' s := ⟨trapdoorOut false (innerPat L' u) cInt, hg.1⟩
        rw [Finset.sum_eq_single y₀]
        · simp [y₀, hg.2]
        · intro yInt _ hne; rw [if_neg]; rintro ⟨h, _⟩; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]; · positivity
        intro yInt _; rw [if_neg]; rintro ⟨hout, hst⟩; exact hg ⟨hout ▸ yInt.2, hst⟩
    -- Key reverse identity: `P_Ω.map Y_good` moves `ε * muRev e * q yInt` from `mkPat e yInt` to `mkZero e`,
    -- AND `muRev e * q yInt ≤ R_L κ L' yInt.1 * D_mass r j ν e`!
    -- Both follow from bijecting `getCell j bx.2 = patCell L' u` with `getCell j bx.2 = 0^{6L'}` via `iterPerturb_pat_ratio`!
    have hgood_enter_eq : ∀ (s₀ : Bool) (x c : Fin N → Bool),
        getCell j x = (fun _ => false) →
        (GoodEnter j s₀ (replaceCell j (patCell L' u) x) c ↔ GoodEnter j s₀ x c) := by
      intro s₀ x c h0
      let base0 := j.1 * (6 * L')
      have hcell_end : base0 + 6 * L' ≤ N := by
        have h1 : (j.1 + 1) * (6 * L') ≤ J * (6 * L') := Nat.mul_le_mul_right _ j.2
        have h2 : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
        dsimp only [N]; omega
      have hpre : ∀ (k : ℕ) (hk : k ≤ base0 + L'),
          stateAt s₀ (replaceCell j (patCell L' u) x) c ⟨k, by omega⟩ = stateAt s₀ x c ⟨k, by omega⟩ := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have h1 : (⟨k + 1, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).succ := rfl
          rw [h1, stateAt_succ, stateAt_succ]
          have h2 : (⟨k, by omega⟩ : Fin N).castSucc = ⟨k, by omega⟩ := rfl
          rw [h2, ihk (by omega)]
          have hx : replaceCell j (patCell L' u) x ⟨k, by omega⟩ = x ⟨k, by omega⟩ := by
            unfold replaceCell
            by_cases hc : base0 ≤ k ∧ k < (j.1 + 1) * (6 * L')
            · rw [dif_pos hc]
              have hcell_eq : (j.1 + 1) * (6 * L') = base0 + 6 * L' := by dsimp only [base0]; ring
              have hxk : x ⟨k, by omega⟩ = false := by
                have := congrFun h0 ⟨k - base0, by omega⟩
                dsimp only [getCell] at this
                exact (congrArg x (Fin.ext (by dsimp only [base0] at hc ⊢; omega))).trans this
              rw [hxk]; unfold patCell; rw [dif_neg]; dsimp only [base0] at hc hk; dsimp only; omega
            · rw [dif_neg hc]
          rw [hx]
      unfold GoodEnter; rw [hpre (base0 + L') le_rfl]
    -- Show `P_Ω.map Y_good` equals `Q_nu ν + ε * v_rev` using `good_map_pmf_fwd` + `iterPerturb_pat_ratio`!
    have hQgood_pmf : ∀ y : Fin N → Bool,
        (P_Ω.map Y_good).pmf y = (Q_nu ν).pmf y + ε *
          ((∑ e : GoodExt J L' j, if y = mkZero e then muRev e * Z else 0) +
           (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then -(muRev e * q yInt) else 0)) := by
      intro y
      have hfwd_pmf := good_map_pmf_fwd hL hs j u ε (le_of_lt hε0) (by linarith) ν y
      have hrev_diff : (P_Ω.map Y_good).pmf y - (Q_nu ν).pmf y =
          ε * ((∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                  if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧
                     trapdoorOut bx.1 (replaceCell j (fun _ => false) bx.2) c = y
                  then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
               (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                  if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧
                     trapdoorOut bx.1 bx.2 c = y
                  then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) := by
        rw [Q_nu_pmf_eq]; unfold ProbDist.map; simp only [Finset.sum_filter]
        rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_bool]; dsimp only [P_Ω, ProbDist.prod, flipDist, Y_good, Good]
        rw [coinDist_pmf]
        by_cases hp : getCell j bx.2 = patCell L' u <;>
          by_cases hg : GoodEnter j bx.1 bx.2 c ∧ GoodExit j u s c <;>
          by_cases h1 : trapdoorOut bx.1 (replaceCell j (fun _ => false) bx.2) c = y <;>
          by_cases h2 : trapdoorOut bx.1 bx.2 c = y <;>
          simp [hp, hg, h1, h2] <;> ring
      -- Reindex both sums in `hrev_diff` from `getCell j bx.2 = patCell L' u` to `getCell j bx.2 = 0^{6L'}`!
      have hbij_sum : ∀ (P : Bool → (Fin N → Bool) → (Fin N → Bool) → Prop) [∀ s x c, Decidable (P s x c)],
          (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ P bx.1 bx.2 c
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
          a_u * ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧ P bx.1 (replaceCell j (patCell L' u) bx.2) c
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
        intro P _
        rw [Finset.sum_comm]
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        symm
        refine Finset.sum_congr rfl fun c _ => ?_
        have hA : (∑ bx : Bool × (Fin N → Bool),
              if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ P bx.1 bx.2 c
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
            ∑ bx ∈ Finset.univ.filter (fun bx : Bool × (Fin N → Bool) => getCell j bx.2 = patCell L' u),
              if Good bx.1 bx.2 c ∧ P bx.1 bx.2 c then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun bx _ => by by_cases h : getCell j bx.2 = patCell L' u <;> simp [h]
        have hB : (∑ bx : Bool × (Fin N → Bool),
              a_u * (if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧ P bx.1 (replaceCell j (patCell L' u) bx.2) c
                then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) =
            ∑ bx ∈ Finset.univ.filter (fun bx : Bool × (Fin N → Bool) => getCell j bx.2 = fun _ => false),
              a_u * (if Good bx.1 bx.2 c ∧ P bx.1 (replaceCell j (patCell L' u) bx.2) c
                then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun bx _ => by by_cases h : getCell j bx.2 = fun _ => false <;> simp [h]
        rw [hA, hB]
        refine Finset.sum_bij (fun bx _ => (bx.1, replaceCell j (fun _ => false) bx.2))
          (fun bx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩)
          (fun bx₁ h1 bx₂ h2 heq => by
            have hg1 := (Finset.mem_filter.mp h1).2
            have hg2 := (Finset.mem_filter.mp h2).2
            refine Prod.ext (Prod.mk.inj heq).1 ?_
            calc bx₁.2 = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx₁.2) := by
                  rw [replaceCell_replaceCell, ← hg1, replaceCell_getCell]
              _ = replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx₂.2) := by rw [(Prod.mk.inj heq).2]
              _ = bx₂.2 := by rw [replaceCell_replaceCell, ← hg2, replaceCell_getCell])
          (fun bx h => by
            have hg := (Finset.mem_filter.mp h).2
            exact ⟨(bx.1, replaceCell j (patCell L' u) bx.2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; exact getCell_replaceCell_self j _ _⟩,
              Prod.ext rfl (by rw [replaceCell_replaceCell, ← hg, replaceCell_getCell])⟩)
          fun bx h => by
            have hg := (Finset.mem_filter.mp h).2
            have hrep : replaceCell j (patCell L' u) (replaceCell j (fun _ => false) bx.2) = bx.2 := by
              rw [replaceCell_replaceCell, ← hg, replaceCell_getCell]
            have hge : Good bx.1 bx.2 c ↔ Good bx.1 (replaceCell j (fun _ => false) bx.2) c := by
              dsimp only [Good]
              have h1 := hgood_enter_eq bx.1 (replaceCell j (fun _ => false) bx.2) c (getCell_replaceCell_self j _ _)
              rw [hrep] at h1; exact and_congr_left' h1
            have hrat := iterPerturb_pat_ratio κ π hp0 hL u (patCell L' u) (fun _ => false) hu_ne
              ε (le_of_lt hε0) (by linarith) j j.1 le_rfl bx.1 (replaceCell j (fun _ => false) bx.2)
              (getCell_replaceCell_self j _ _)
            dsimp only [ν, a_u] at hrat ⊢; rw [hrep] at hrat ⊢
            by_cases hc : Good bx.1 (replaceCell j (fun _ => false) bx.2) c ∧ P bx.1 bx.2 c
            · rw [if_pos ⟨hge.mpr hc.1, hc.2⟩, if_pos hc, hrat]; ring
            · rw [if_neg (fun h' => hc ⟨hge.mp h'.1, h'.2⟩), if_neg hc, mul_zero]
      -- Now match with `good_map_pmf_fwd` (with `ε = 1` or directly)!
      have hfwd_diff : (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
               trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
          (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
               trapdoorOut bx.1 bx.2 c = y
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
          (∑ e : GoodExt J L' j, if y = mkZero e then -(muFwd j ν e * Z) else 0) +
          (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then muFwd j ν e * q yInt else 0) := by
        have h1 := good_map_pmf_fwd hL hs j u 1 zero_le_one le_rfl ν y
        -- Wait: compute `(P_Ω.map Y_good_fwd).pmf y - (Q_nu ν).pmf y` for `ε = 1`!
        let flip1 : ProbDist Bool :=
          { pmf := fun b => if b then (1 : ℝ) else 1 - 1
            nonneg := fun b => by cases b <;> simp
            sum_one := by rw [Fintype.sum_bool]; simp }
        have h2 : (ProbDist.map (fun ω : (Bool × (Fin N → Bool)) × (Fin N → Bool) × Bool =>
              if ω.2.2 = true ∧ getCell j ω.1.2 = (fun _ => false) ∧ (GoodEnter j ω.1.1 ω.1.2 ω.2.1 ∧ GoodExit j u s ω.2.1)
              then trapdoorOut ω.1.1 (replaceCell j (patCell L' u) ω.1.2) ω.2.1
              else trapdoorOut ω.1.1 ω.1.2 ω.2.1)
            (ν.prod ((coinDist N).prod flip1))).pmf y -
            (Q_nu ν).pmf y =
            (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
                 trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
            (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
                 trapdoorOut bx.1 bx.2 c = y
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) := by
          rw [Q_nu_pmf_eq]; unfold ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_bool]; dsimp only [ProbDist.prod, flip1, Good, N]; rw [coinDist_pmf]
          by_cases h0 : getCell j bx.2 = fun _ => false <;>
            by_cases hg : GoodEnter j bx.1 bx.2 c ∧ GoodExit j u s c <;>
            by_cases h1' : trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y <;>
            by_cases h2' : trapdoorOut bx.1 bx.2 c = y <;>
            simp [h0, hg, h1', h2'] <;> ring
        linarith
      rw [hbij_sum (fun s x c => trapdoorOut s (replaceCell j (fun _ => false) x) c = y),
          hbij_sum (fun s x c => trapdoorOut s x c = y)] at hrev_diff
      have hsimp1 : (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
               trapdoorOut bx.1 (replaceCell j (fun _ => false) (replaceCell j (patCell L' u) bx.2)) c = y
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
          ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = y
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
        refine Finset.sum_congr rfl fun bx _ => Finset.sum_congr rfl fun c _ => ?_
        by_cases h0 : getCell j bx.2 = fun _ => false
        · have hrep : replaceCell j (fun _ => false) (replaceCell j (patCell L' u) bx.2) = bx.2 := by
            rw [replaceCell_replaceCell, ← h0, replaceCell_getCell]
          simp [h0, hrep]
        · simp [h0]
      rw [hsimp1] at hrev_diff
      have hscale : a_u * ((∑ e : GoodExt J L' j, if y = mkZero e then -(muFwd j ν e * Z) else 0) +
            (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then muFwd j ν e * q yInt else 0)) =
          -((∑ e : GoodExt J L' j, if y = mkZero e then muRev e * Z else 0) +
            (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then -(muRev e * q yInt) else 0)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun e _ => by dsimp only [muRev]; split_ifs <;> ring
        · refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun yInt _ => by dsimp only [muRev]; split_ifs <;> ring
      have hrev2 : (P_Ω.map Y_good).pmf y - (Q_nu ν).pmf y =
          ε * ((∑ e : GoodExt J L' j, if y = mkZero e then muRev e * Z else 0) +
            (∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, if y = mkPat e yInt then -(muRev e * q yInt) else 0)) := by
        rw [hrev_diff, ← mul_sub,
          show (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = y
                then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
              (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
                   trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y
                then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) =
              -((∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                  if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧
                     trapdoorOut bx.1 (replaceCell j (patCell L' u) bx.2) c = y
                  then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
                (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                  if getCell j bx.2 = (fun _ => false) ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = y
                  then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) by ring,
          hfwd_diff, mul_neg, hscale, neg_neg]
      linarith [hrev2]
    -- Also deduce `muRev e * q yInt ≤ R_L κ L' yInt.1 * D_mass r j ν e` from `hQgood_pmf (mkPat e yInt)`!
    -- Even better: directly from `Q_nu_mkPat_eq` + `goodTrig_patCell_out_and_pin`!
    have hpat_le : ∀ (e : GoodExt J L' j) (yInt : GoodInt L' s),
        muRev e * q yInt ≤ R_L κ L' yInt.1 * D_mass r j ν e := by
      intro e yInt
      -- By `hQgood_pmf (mkPat e yInt)` with `ε = 1`? No, just compare sums directly:
      -- `muRev e * q yInt = ∑ bx, ∑ c, if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ trapdoorOut = mkPat e yInt`
      -- `≤ ∑ bx, ∑ c, if trapdoorOut = mkPat e yInt ∧ PinEvent = (Q_nu ν).pmf (mkPat e yInt) - By_mass = R_L * D_mass`!
      have h1 := hQgood_pmf (mkPat e yInt)
      have hv_pat : ((∑ e' : GoodExt J L' j, if mkPat e yInt = mkZero e' then muRev e' * Z else 0) +
            (∑ e' : GoodExt J L' j, ∑ yInt' : GoodInt L' s,
              if mkPat e yInt = mkPat e' yInt' then -(muRev e' * q yInt') else 0)) = -(muRev e * q yInt) := by
        have hS1 : (∑ e' : GoodExt J L' j, if mkPat e yInt = mkZero e' then muRev e' * Z else 0) = 0 :=
          Finset.sum_eq_zero fun e' _ => if_neg fun h => mkZero_ne_mkPat hs e' e yInt h.symm
        have hS2 : (∑ e' : GoodExt J L' j, ∑ yInt' : GoodInt L' s,
              if mkPat e yInt = mkPat e' yInt' then -(muRev e' * q yInt') else 0) = -(muRev e * q yInt) := by
          rw [Finset.sum_eq_single e]
          · rw [Finset.sum_eq_single yInt]
            · simp
            · intro y' _ hne; rw [if_neg]; intro h; exact hne (mkPat_injective _ _ _ _ h).2.symm
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro e' _ hne; exact Finset.sum_eq_zero fun y' _ => if_neg fun h => hne (mkPat_injective _ _ _ _ h).1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hS1, hS2, zero_add]
      -- And from `hrev_diff` at `y = mkPat e yInt` (or simpler: we know `muRev e * q yInt = a_u * muFwd j ν e * q yInt`),
      -- actually `Q_nu_mkPat_eq` says `R_L * D_mass = ∑ bx, ∑ c, if trapdoorOut = mkPat e yInt ∧ PinEvent`,
      -- and we already showed in `hQgood_pmf` that `muRev e * q yInt` equals the sum over
      -- `getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkPat e yInt`!
      -- Wait: if we apply `good_map_pmf_fwd` at `ε = 1` and `y = mkPat e yInt`:
      -- `muFwd j ν e * q yInt = ∑ bx, ∑ c, if getCell j bx.2 = 0 ∧ Good ∧ trapdoorOut (patCell) = mkPat e yInt`!
      -- Multiply by `a_u`, reindex to `getCell j bx.2 = patCell L' u`, and note every term satisfies `PinEvent`!
      have hpin_eq : R_L κ L' yInt.1 * D_mass r j ν e =
          ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if trapdoorOut bx.1 bx.2 c = mkPat e yInt ∧ @PinEvent r J L' j bx.1 bx.2 c
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
        have hmk := Q_nu_mkPat_eq κ π hp0 (by omega) (patCell L' u) (fun _ => false) hu_ne
          ε (le_of_lt hε0) (by linarith) j j.1 le_rfl e yInt
        have hQ := Q_nu_pmf_eq ν (mkPat e yInt)
        have hsplit : (Q_nu ν).pmf (mkPat e yInt) =
            (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if trapdoorOut bx.1 bx.2 c = mkPat e yInt ∧ @PinEvent r J L' j bx.1 bx.2 c
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) + By_mass r j ν e yInt := by
          rw [hQ]; unfold By_mass; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun bx _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by
            dsimp only [N]
            by_cases h1 : trapdoorOut bx.1 bx.2 c = mkPat e yInt <;>
              by_cases h2 : @PinEvent r J L' j bx.1 bx.2 c <;> simp [h1, h2]
        linarith
      -- Now show `muRev e * q yInt ≤ RHS of hpin_eq`!
      have hmu_eq_sum : muRev e * q yInt =
          ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkPat e yInt
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by
        -- From `h1` and `hv_pat` vs `hrev_diff`! Notice `mkPat e yInt` is NEVER `mkZero e'`, so the first sum in `hrev_diff` is `0`!
        have hfirst0 : (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧
                 trapdoorOut bx.1 (replaceCell j (fun _ => false) bx.2) c = mkPat e yInt
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) = 0 := by
          refine Finset.sum_eq_zero fun bx _ => Finset.sum_eq_zero fun c _ => if_neg ?_
          rintro ⟨hp, ⟨henter, _⟩, hout⟩
          let x0 := replaceCell j (fun _ => false) bx.2
          have hx0 : getCell j x0 = fun _ => false := getCell_replaceCell_self j _ _
          have hrep : replaceCell j (patCell L' u) x0 = bx.2 := by
            dsimp only [x0]; rw [replaceCell_replaceCell, ← hp, replaceCell_getCell]
          have henter0 : GoodEnter j bx.1 x0 c := by
            have hge := hgood_enter_eq bx.1 x0 c hx0; rw [hrep] at hge; exact hge.mp henter
          have he0 := (goodEnter_zeroCell_ext_and_pin (r := r) (by omega) j bx.1 x0 c hx0 henter0).1
          exact mkZero_ne_mkPat hs ⟨trapdoorOut bx.1 x0 c, he0⟩ e yInt hout
        -- Now extract `muRev e * q yInt` from `h1` + `hv_pat`!
        have hrev_at : (P_Ω.map Y_good).pmf (mkPat e yInt) - (Q_nu ν).pmf (mkPat e yInt) =
            -(ε * ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
              if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkPat e yInt
              then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) := by
          have hsub : (P_Ω.map Y_good).pmf (mkPat e yInt) - (Q_nu ν).pmf (mkPat e yInt) =
              ε * ((∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                  if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧
                     trapdoorOut bx.1 (replaceCell j (fun _ => false) bx.2) c = mkPat e yInt
                  then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0) -
                (∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
                  if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧
                     trapdoorOut bx.1 bx.2 c = mkPat e yInt
                  then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0)) := by
            rw [Q_nu_pmf_eq]; unfold ProbDist.map; dsimp only
            rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun bx _ => ?_
            rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Fintype.sum_bool]; dsimp only [P_Ω, ProbDist.prod, flipDist, Y_good, Good, N]; rw [coinDist_pmf]
            by_cases hp : getCell j bx.2 = patCell L' u <;>
              by_cases hg : GoodEnter j bx.1 bx.2 c ∧ GoodExit j u s c <;>
              by_cases h1' : trapdoorOut bx.1 (replaceCell j (fun _ => false) bx.2) c = mkPat e yInt <;>
              by_cases h2' : trapdoorOut bx.1 bx.2 c = mkPat e yInt <;>
              simp [hp, hg, h1', h2'] <;> ring
          rw [hsub, hfirst0]; ring
        rw [hv_pat] at h1
        have hmul_eq : ε * (muRev e * q yInt) = ε * ∑ bx : Bool × (Fin N → Bool), ∑ c : Fin N → Bool,
            if getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkPat e yInt
            then ν.pmf bx * (1 / 2 : ℝ) ^ N else 0 := by linarith
        exact mul_left_cancel₀ (ne_of_gt hε0) hmul_eq
      rw [hpin_eq, hmu_eq_sum]
      refine Finset.sum_le_sum fun bx _ => Finset.sum_le_sum fun c _ => ?_
      by_cases h : getCell j bx.2 = patCell L' u ∧ Good bx.1 bx.2 c ∧ trapdoorOut bx.1 bx.2 c = mkPat e yInt
      · let x0 := replaceCell j (fun _ => false) bx.2
        have hx0 : getCell j x0 = fun _ => false := getCell_replaceCell_self j _ _
        have hrep : replaceCell j (patCell L' u) x0 = bx.2 := by
          dsimp only [x0]; rw [replaceCell_replaceCell, ← h.1, replaceCell_getCell]
        have henter0 : GoodEnter j bx.1 x0 c := by
          have hge := hgood_enter_eq bx.1 x0 c hx0; rw [hrep] at hge; exact hge.mp h.2.1.1
        have hpin := (goodTrig_patCell_out_and_pin hL j u bx.1 x0 c hx0 henter0 h.2.1.2).2
        rw [hrep] at hpin
        rw [if_pos h, if_pos ⟨h.2.2, hpin⟩]
      · rw [if_neg h]; split_ifs; · exact mul_nonneg (ν.nonneg _) (by positivity)
        · exact le_rfl
    -- 3. Apply `entropy_transfer_reverse_lb`!
    have htrans := entropy_transfer_reverse_lb (Q_nu ν) (mkZero (j := j)) (mkPat (j := j))
      mkZero_injective mkPat_injective (mkZero_ne_mkPat hs)
      a_u ha_u muRev (D_mass r j ν) (B0_mass r j ν) q (fun yInt => R_L κ L' yInt.1) (By_mass r j ν)
      hμr_nn (fun yInt => trapdoorTransProb_nonneg _ _ _ _) hb'_pos hZ_le1 hμr_leD
      (B0_mass_nonneg r j ν) hR_pos (By_mass_nonneg r j ν) hpat_le
      (Q_nu_mkZero_eq r j ν)
      (Q_nu_mkPat_eq κ π hp0 (by omega) _ _ hu_ne ε (le_of_lt hε0) (by linarith) j j.1 le_rfl)
      hε0 (by linarith)
    have hprob_eq : ∀ {P Q : ProbDist (Fin N → Bool)}, (∀ y, P.pmf y = Q.pmf y) → P = Q := by
      intro P Q h; cases P; cases Q; congr; exact funext h
    have htrans' : ε * (∑ e : GoodExt J L' j, muRev e) *
          ((∑ yInt : GoodInt L' s, q yInt * log2 ((1 - ε) * R_L κ L' yInt.1)) -
            Z * log2 (1 + ε * a_u + (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e))) ≤
        shannonEntropy (P_Ω.map Y_good) - shannonEntropy (Q_nu ν) := by
      dsimp only at htrans
      convert htrans using 2
      congr 1; apply hprob_eq; exact hQgood_pmf
    -- Bound `(a_u / b') * ∑ e, B0_mass ≤ err_B0` using `unpinned_remainder_sum_le` and `b' ≥ (1/2) * b_lo`!
    have hB0_bound : (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e) ≤ err_B0 := by
      have hpin_b := unpinned_remainder_sum_le (s := s) κ π hp0 (by omega) hs
        (patCell L' u) (fun _ => false) hu_ne ε (le_of_lt hε0) (by linarith) j j.1 le_rfl
      have hBy_nn : 0 ≤ ∑ e : GoodExt J L' j, ∑ yInt : GoodInt L' s, By_mass r j ν e yInt :=
        Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun yInt _ => By_mass_nonneg r j ν e yInt
      have hB0_le : (∑ e : GoodExt J L' j, B0_mass r j ν e) ≤
          2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) * p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L' := by
        linarith
      have hb'_ge_half : (1 / 2 : ℝ) * b_lo ≤ ∑ e : GoodExt J L' j, muRev e := by nlinarith
      have hrat_le : a_u / (∑ e : GoodExt J L' j, muRev e) ≤ a_u / ((1 / 2 : ℝ) * b_lo) :=
        div_le_div_of_nonneg_left (le_of_lt ha_u) (by positivity) hb'_ge_half
      have hB0_nn : 0 ≤ ∑ e : GoodExt J L' j, B0_mass r j ν e :=
        Finset.sum_nonneg fun e _ => B0_mass_nonneg r j ν e
      calc (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e)
          ≤ (a_u / ((1 / 2 : ℝ) * b_lo)) * (2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) *
              p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L') :=
            mul_le_mul hrat_le hB0_le hB0_nn (by positivity)
        _ = err_B0 := by
            let C_B0 : ℝ := ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r)
            have ha_ne : a_u ≠ 0 := ne_of_gt ha_u
            have hp6_ne : p₀ ^ (6 * L') ≠ 0 := ne_of_gt (pow_pos hp0 (6 * L'))
            have h1 : (a_u / ((1 / 2 : ℝ) * b_lo)) * (2 * ((6 * L' + 1 : ℝ) ^ (s + 2)) * p₀⁻¹ ^ ((s + 2) * (r + 1) + r) *
                p₀ ^ (6 * L') * (1 / 2 : ℝ) ^ L') =
                ((a_u * p₀ ^ (6 * L')) / (a_u * p₀ ^ (6 * L'))) * (4 * C_B0 / π₀ * (1 / 2 : ℝ) ^ L') := by
              dsimp only [b_lo, C_B0]; ring
            rw [h1, div_self (mul_ne_zero ha_ne hp6_ne), one_mul]
            dsimp only [err_B0, C_B0]; ring
    have hlog_B0 : log2 (1 + ε * a_u + (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e)) ≤
        log2 (1 + ε * a_u + err_B0) := by
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log ?_ (by linarith [hB0_bound])) (le_of_lt (Real.log_pos (by norm_num)))
      have h1 : 0 ≤ (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e) :=
        mul_nonneg (div_nonneg (le_of_lt ha_u) (le_of_lt hb'_pos)) (Finset.sum_nonneg fun e _ => B0_mass_nonneg r j ν e)
      nlinarith [hε0, ha_u, h1]
    have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun yInt _ => trapdoorTransProb_nonneg _ _ _ _
    have hE_lb : b_pat * (E_rev - (1 / 2 : ℝ) ^ L' * |E_rev|) ≤ (∑ e : GoodExt J L' j, muRev e) * E_rev := by
      have h1 : |(∑ e : GoodExt J L' j, muRev e) - b_pat| ≤ (1 / 2 : ℝ) ^ L' * b_pat := by
        rw [abs_le]; constructor <;> linarith [hμr_ge, hμr_le]
      have h2 : |((∑ e : GoodExt J L' j, muRev e) - b_pat) * E_rev| ≤ (1 / 2 : ℝ) ^ L' * b_pat * |E_rev| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h3 := (abs_le.mp h2).1
      linarith [h3]
    have hmis := cellPerturb_mismatch_change_rev (by omega) j u hu_ne ε (le_of_lt hε0) (by linarith) ν Δ_mis
    have hmis_ub : d_nu ν' - d_nu ν ≤ ε * b_pat * (-Δ_mis + err_mis) := by
      have h := (abs_le.mp hmis).2
      have hrew : ε * b_pat * (-Δ_mis + err_mis) =
          -(ε * b_pat * Δ_mis) + ε * b_pat * (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (u_ext k) - beliefSeq u_ext k|) - Δ_mis| + 6 * (1 / 2 : ℝ) ^ L') := by
        dsimp only [err_mis]; ring
      linarith [h, hrew]
    have hH_lb : ε * b_pat * (E_rev - (1 / 2 : ℝ) ^ L' * |E_rev| - err_bad) ≤
        shannonEntropy (Q_nu ν') - shannonEntropy (Q_nu ν) := by
      have h1 := (abs_le.mp hbad_err).1
      have h2 : E_rev ≤ (∑ yInt : GoodInt L' s, q yInt * log2 ((1 - ε) * R_L κ L' yInt.1)) -
          Z * log2 (1 + ε * a_u + (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e)) := by
        have hZlog := mul_le_mul_of_nonneg_left hlog_B0 hZ_nn
        dsimp only [E_rev]; linarith [hZlog]
      have h4 : (∑ e : GoodExt J L' j, muRev e) * E_rev ≤
          (∑ e : GoodExt J L' j, muRev e) *
            ((∑ yInt : GoodInt L' s, q yInt * log2 ((1 - ε) * R_L κ L' yInt.1)) -
              Z * log2 (1 + ε * a_u + (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e))) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hb'_pos)
      have h3 : ε * (b_pat * (E_rev - (1 / 2 : ℝ) ^ L' * |E_rev|)) ≤
          ε * (∑ e : GoodExt J L' j, muRev e) *
            ((∑ yInt : GoodInt L' s, q yInt * log2 ((1 - ε) * R_L κ L' yInt.1)) -
              Z * log2 (1 + ε * a_u + (a_u / ∑ e : GoodExt J L' j, muRev e) * (∑ e : GoodExt J L' j, B0_mass r j ν e))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_trans hE_lb h4) (le_of_lt hε0)
      linarith [h1, h3, htrans']
    have hF_lb : ε * b_pat * γ ≤ F_block ν' - F_block ν := by
      have hF_eq : F_block ν' - F_block ν =
          (shannonEntropy (Q_nu ν') - shannonEntropy (Q_nu ν)) - (d_nu ν' - d_nu ν) := by
        unfold F_block; ring
      have hγ_eq : ε * b_pat * γ =
          ε * b_pat * (E_rev - (1 / 2 : ℝ) ^ L' * |E_rev| - err_bad) - ε * b_pat * (-Δ_mis + err_mis) := by
        dsimp only [γ]; ring
      linarith [hF_eq, hγ_eq, hH_lb, hmis_ub]
    have hδ_le : δ ≤ ε * b_pat * γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_pat_ge (le_of_lt hε0)) (le_of_lt hγ_pos)
    exact le_trans hδ_le hF_lb

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket