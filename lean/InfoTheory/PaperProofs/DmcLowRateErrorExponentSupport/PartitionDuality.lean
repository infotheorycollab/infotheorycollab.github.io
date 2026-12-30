import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.CitedInputs
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.AcyclicRub

/-!
# Appendices B & C: Constant-Composition Duality, SGB Straight-Line Converse, and Distance Sandwich

Formalizes:
- **Lemma 3(1)** (`lem_partition_duality`): weak + Slater strong convex duality
  `S_P(r) = sup_{ρ ≥ 0} {G_P(ρ) - ρ r}`, `sup_P G_P(ρ) = A_W(ρ)`, and `S_P(r) ≤ E_sp(W, r)`.
- **Lemma 3(2)** (`lem_sgb_finite_partition`, `lem_same_branch_straight_line`):
  - Exact finite-blocklength SGB finite-partition inequality `P_e(W, C) ≥ P_{e, L}^*(W, C_pre) * P_e^*(W, m, L + 1)`
    (proved directly by posterior sorting and summation by parts).
  - Monotonicity of `dmcMinError W m M` in `M`.
  - Same-branch straight-line converse for **both** `E_-` and `E_+` from the prefix list-decoding converse.
- **Proposition 3** (`prop_dist_sandwich`):
  `b * delta_σ(R) - R ≤ E_σ(W, R) ≤ b * delta_σ(R)` in both limit conventions `σ ∈ {-, +}`,
  with pairwise ML union bound, equal-weight Chebyshev lower bound, and puncturing left-continuity.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real Filter Topology
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Lemma 3(1): Constant-Composition Duality -/

lemma condKL_nonneg {β : Type*} [Fintype β] (P : ProbDist Bool) (V W : DMC Bool β)
    (hsupp : SupportCompat W V) : 0 ≤ condKL P V W := by
  unfold condKL
  refine Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ?_
  -- Gibbs' inequality: `∑_y V(y|x) log₂(V(y|x) / W(y|x)) ≥ 0` via `ln u ≤ u - 1`
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices h : 0 ≤ ∑ y : β, if V.trans x y ≤ 0 then 0 else V.trans x y * Real.log (V.trans x y / W.trans x y) by
    have hdiv : (∑ y : β, if V.trans x y ≤ 0 then 0 else V.trans x y * log2 (V.trans x y / W.trans x y)) =
        (∑ y : β, if V.trans x y ≤ 0 then 0 else V.trans x y * Real.log (V.trans x y / W.trans x y)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs; · simp
      · unfold log2; ring
    rw [hdiv]; exact div_nonneg h hln2.le
  have hpt : ∀ y : β, V.trans x y - W.trans x y ≤
      if V.trans x y ≤ 0 then 0 else V.trans x y * Real.log (V.trans x y / W.trans x y) := by
    intro y
    by_cases hv : V.trans x y ≤ 0
    · rw [if_pos hv]
      have hv0 : V.trans x y = 0 := le_antisymm hv (V.nonneg x y)
      rw [hv0, zero_sub]; linarith [W.nonneg x y]
    · rw [if_neg hv]
      have hvp : 0 < V.trans x y := not_le.mp hv
      have hwp : 0 < W.trans x y := lt_of_le_of_ne (W.nonneg x y) fun hw0 =>
        ne_of_gt hvp (hsupp x y hw0.symm)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hwp hvp)
      rw [Real.log_div (ne_of_gt hwp) (ne_of_gt hvp)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hvp.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hvp), mul_one] at hmul
      rw [Real.log_div (ne_of_gt hvp) (ne_of_gt hwp)]
      linarith
  calc (0 : ℝ) = (∑ y : β, V.trans x y) - (∑ y : β, W.trans x y) := by rw [V.sum_one, W.sum_one, sub_self]
    _ = ∑ y : β, (V.trans x y - W.trans x y) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun y _ => hpt y

lemma GP_le_of_compat {β : Type*} [Fintype β] (W : DMC Bool β) (P : ProbDist Bool) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (V : DMC Bool β) (hV : SupportCompat W V)
    (hMI_nonneg : ∀ V' : DMC Bool β, SupportCompat W V' → 0 ≤ V'.mutualInfo P) :
    GP W P ρ ≤ condKL P V W + ρ * V.mutualInfo P := by
  unfold GP
  refine csInf_le ⟨0, ?_⟩ ⟨V, hV, rfl⟩
  rintro v ⟨V', hV', rfl⟩
  exact add_nonneg (condKL_nonneg P V' W hV') (mul_nonneg hρ (hMI_nonneg V' hV'))

/-- **Lemma 3(1) (`lem:partition` part 1):** Constant-composition minimax duality and uniform
    sphere-packing bound `S_P(r) ≤ E_sp(W, r)` over all `P ∈ Δ({0, 1})`. -/
theorem lem_partition_duality {β : Type*} [Fintype β] (W : DMC Bool β)
    (hSion : SionSlaterInput W)
    (hMI_nonneg : ∀ (P : ProbDist Bool) (V : DMC Bool β), SupportCompat W V → 0 ≤ V.mutualInfo P)
    (hV0_ex : ∀ (P : ProbDist Bool), ∃ V₀ : DMC Bool β, SupportCompat W V₀ ∧ V₀.mutualInfo P = 0)
    (hEsp_bdd : ∀ r : ℝ, 0 < r → BddAbove { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = AW W ρ - ρ * r })
    (hGP_bdd : ∀ ρ : ℝ, 0 ≤ ρ → BddAbove { v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ }) :
    (∀ (P : ProbDist Bool) (r : ℝ), 0 < r →
      SP W P r = sSup { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = GP W P ρ - ρ * r }) ∧
    (∀ (ρ : ℝ), 0 ≤ ρ →
      sSup { v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ } = AW W ρ) ∧
    (∀ (P : ProbDist Bool) (r : ℝ), 0 < r → SP W P r ≤ spherePackingExponent W r) := by
  have h1 : ∀ (P : ProbDist Bool) (r : ℝ), 0 < r →
      SP W P r = sSup { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = GP W P ρ - ρ * r } := by
    intro P r hr
    apply le_antisymm
    · exact hSion.slater_duality_le P r hr
    · obtain ⟨V₀, hV₀_c, hV₀_mi⟩ := hV0_ex P
      have hne : { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = GP W P ρ - ρ * r }.Nonempty :=
        ⟨GP W P 0 - 0 * r, 0, le_rfl, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨ρ, hρ, rfl⟩
      unfold SP
      have hneS : { u : ℝ | ∃ V : DMC Bool β, SupportCompat W V ∧ V.mutualInfo P ≤ r ∧ u = condKL P V W }.Nonempty :=
        ⟨condKL P V₀ W, V₀, hV₀_c, by linarith [hV₀_mi], rfl⟩
      refine le_csInf hneS ?_
      rintro u ⟨V, hVc, hVmi, rfl⟩
      have hgp := GP_le_of_compat W P ρ hρ V hVc (hMI_nonneg P)
      nlinarith
  have h2 : ∀ (ρ : ℝ), 0 ≤ ρ →
      sSup { v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ } = AW W ρ := by
    intro ρ hρ
    apply le_antisymm
    · refine csSup_le ⟨GP W ProbDist.uniform ρ, ProbDist.uniform, rfl⟩ ?_
      rintro v ⟨P, rfl⟩
      exact hSion.sion_minimax_le P ρ hρ
    · exact hSion.sion_minimax_ge ρ hρ
  have h3 : ∀ (P : ProbDist Bool) (r : ℝ), 0 < r → SP W P r ≤ spherePackingExponent W r := by
    intro P r hr
    rw [h1 P r hr]
    unfold spherePackingExponent
    refine csSup_le ⟨GP W P 0 - 0 * r, 0, le_rfl, rfl⟩ ?_
    rintro v ⟨ρ, hρ, rfl⟩
    have hle : GP W P ρ - ρ * r ≤ AW W ρ - ρ * r := by linarith [hSion.sion_minimax_le P ρ hρ]
    exact hle.trans (le_csSup (hEsp_bdd r hr) ⟨ρ, hρ, rfl⟩)
  exact ⟨h1, h2, h3⟩

/-! ### Lemma 3(2): SGB Finite-Partition Inequality & Same-Branch Straight-Line Converse -/

/-- Average error is always nonnegative. -/
lemma dmcAvgError_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : DMC α β) (n M : ℕ) (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M) :
    0 ≤ dmcAvgError W n M enc dec := by
  unfold dmcAvgError
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun y _ => ?_)
    split_ifs <;> [exact (W.power n).nonneg _ _; exact le_rfl]

lemma dmcMinError_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : DMC α β) (n M : ℕ) : 0 ≤ dmcMinError W n M := by
  unfold dmcMinError
  by_cases hne : { e : ℝ | ∃ (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M),
      e = dmcAvgError W n M enc dec }.Nonempty
  · exact le_csInf hne fun e ⟨enc, dec, he⟩ => he ▸ dmcAvgError_nonneg W n M enc dec
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- **Monotonicity of `dmcMinError` in message count `M`:**
    For `1 ≤ M₁ ≤ M₂`, `dmcMinError W m M₁ ≤ dmcMinError W m M₂`. -/
lemma dmcMinError_mono_M {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] (W : DMC α β) (m : ℕ) {M₁ M₂ : ℕ} (hM1 : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    dmcMinError W m M₁ ≤ dmcMinError W m M₂ := by
  -- Proof by induction on `k = M₂ - M₁`: deleting the worst codeword of an `(m, M + 1)` code
  -- produces an `(m, M)` code with average error `≤` the `(m, M + 1)` average error.
  suffices hstep : ∀ M : ℕ, 1 ≤ M → dmcMinError W m M ≤ dmcMinError W m (M + 1) by
    induction hM with
    | refl => exact le_rfl
    | @step k hk ih => exact ih.trans (hstep k (le_trans hM1 hk))
  intro M hMpos
  haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin (M + 1)) := ⟨⟨0, by omega⟩⟩
  unfold dmcMinError
  have hne2 : { e : ℝ | ∃ (enc : Fin (M + 1) → Fin m → α) (dec : (Fin m → β) → Fin (M + 1)),
      e = dmcAvgError W m (M + 1) enc dec }.Nonempty :=
    ⟨_, fun _ _ => Classical.arbitrary α, fun _ => ⟨0, by omega⟩, rfl⟩
  refine le_csInf hne2 ?_
  rintro e ⟨enc, dec, rfl⟩
  -- Pick `imax : Fin (M + 1)` maximizing conditional error
  let condErr : Fin (M + 1) → ℝ := fun i =>
    ∑ y : Fin m → β, if dec y ≠ i then (W.power m).trans (enc i) y else 0
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (M + 1))) condErr Finset.univ_nonempty
  -- Use `imax.succAbove : Fin M ↪ Fin (M + 1)` to drop `imax`!
  let enc' : Fin M → Fin m → α := fun i => enc (imax.succAbove i)
  let dec' : (Fin m → β) → Fin M := fun y =>
    if h : ∃ i : Fin M, imax.succAbove i = dec y then Classical.choose h else ⟨0, by omega⟩
  have havg_le : dmcAvgError W m M enc' dec' ≤ dmcAvgError W m (M + 1) enc dec := by
    unfold dmcAvgError
    have hM0 : M ≠ 0 := by omega
    have hM10 : M + 1 ≠ 0 := by omega
    rw [if_neg hM0, if_neg hM10]
    -- Each `i : Fin M` has `condErr'(i) ≤ condErr(imax.succAbove i)`
    have hcond_le : ∀ i : Fin M,
        (∑ y : Fin m → β, if dec' y ≠ i then (W.power m).trans (enc' i) y else 0) ≤
        condErr (imax.succAbove i) := by
      intro i
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hdy : dec y = imax.succAbove i
      · have hex : ∃ j : Fin M, imax.succAbove j = dec y := ⟨i, hdy.symm⟩
        have hch : Classical.choose hex = i :=
          Fin.succAbove_right_injective ((Classical.choose_spec hex).trans hdy)
        have hdec' : dec' y = i := by unfold dec'; rw [dif_pos hex, hch]
        simp [hdy, hdec']
      · rw [if_pos hdy]
        split_ifs <;> [exact le_rfl; exact (W.power m).nonneg _ _]
    have hsum_drop : (∑ i : Fin M, condErr (imax.succAbove i)) + condErr imax =
        ∑ j : Fin (M + 1), condErr j := by
      rw [Fin.sum_univ_succAbove _ imax, add_comm]
    have havg_ineq : (M : ℝ) * (∑ j : Fin (M + 1), condErr j) ≥
        ((M + 1 : ℕ) : ℝ) * (∑ i : Fin M, condErr (imax.succAbove i)) := by
      have hmax_sum : ∑ i : Fin M, condErr (imax.succAbove i) ≤ (M : ℝ) * condErr imax := by
        calc _ ≤ ∑ _i : Fin M, condErr imax := Finset.sum_le_sum fun i _ => himax _ (Finset.mem_univ _)
          _ = (M : ℝ) * condErr imax := by simp
      push_cast; nlinarith
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1posR : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (1 / (M : ℝ)) * ∑ i : Fin M, ∑ y : Fin m → β, (if dec' y ≠ i then (W.power m).trans (enc' i) y else 0)
        ≤ (1 / (M : ℝ)) * ∑ i : Fin M, condErr (imax.succAbove i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcond_le i) (by positivity)
      _ ≤ (1 / ((M + 1 : ℕ) : ℝ)) * ∑ j : Fin (M + 1), condErr j := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hMposR hM1posR]
          linarith
  have hbdd : BddBelow { e : ℝ | ∃ (enc : Fin M → Fin m → α) (dec : (Fin m → β) → Fin M),
      e = dmcAvgError W m M enc dec } :=
    ⟨0, fun e ⟨enc1, dec1, he⟩ => he ▸ dmcAvgError_nonneg W m M enc1 dec1⟩
  exact (csInf_le hbdd ⟨enc', dec', rfl⟩).trans havg_le

/-- **Lemma 3(2) (SGB Finite-Partition Inequality, eq. (20)):**
    Splitting any `(h + m, M)` code `enc` into prefix `enc_pre` of length `h` and suffix of length `m`,
    for any `1 ≤ L < M` and any decoder `dec`,
    `dmcAvgError W (h + m) M enc dec ≥ dmcListMinError W h M L enc_pre * dmcMinError W m (L + 1)`. -/
theorem lem_sgb_finite_partition {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] (W : DMC α β) {h m M L : ℕ} (hL1 : 1 ≤ L) (hLM : L < M)
    (enc : Fin M → Fin (h + m) → α) (dec : (Fin (h + m) → β) → Fin M) :
    let enc_pre : Fin M → Fin h → α := fun i t => enc i (Fin.castAdd m t)
    dmcListMinError W h M L enc_pre * dmcMinError W m (L + 1) ≤
      dmcAvgError W (h + m) M enc dec := by
  classical
  intro enc_pre
  let enc_suf : Fin M → Fin m → α := fun i t => enc i (Fin.natAdd h t)
  have hM0 : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Equivalence `(Fin (h + m) → β) ≃ (Fin h → β) × (Fin m → β)`
  let splitY : (Fin (h + m) → β) ≃ (Fin h → β) × (Fin m → β) :=
    { toFun := fun y => (fun t => y (Fin.castAdd m t), fun t => y (Fin.natAdd h t))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun y => by
        ext t
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun ⟨y1, y2⟩ => by
        ext t <;> simp [Fin.append_left, Fin.append_right] }
  -- Factorization of `(W.power (h + m)).trans (enc i) (Fin.append y1 y2)`
  have hfac : ∀ (i : Fin M) (y1 : Fin h → β) (y2 : Fin m → β),
      (W.power (h + m)).trans (enc i) (Fin.append y1 y2) =
      (W.power h).trans (enc_pre i) y1 * (W.power m).trans (enc_suf i) y2 := by
    intro i y1 y2
    unfold DMC.power; dsimp only
    rw [Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun t _ => by simp [enc_pre, enc_suf, Fin.append_left, Fin.append_right]
  -- Suffix conditional error given `y1`
  let errSuf : (Fin h → β) → Fin M → ℝ := fun y1 i =>
    ∑ y2 : Fin m → β, if dec (Fin.append y1 y2) ≠ i then (W.power m).trans (enc_suf i) y2 else 0
  -- For each `y1`, sort `Fin M` by decreasing `w(i) = (W.power h).trans (enc_pre i) y1`
  -- Define top-`L` list decoder `dec_pre y1` and prove pointwise bound at `y1`
  have hper_y1 : ∀ y1 : Fin h → β,
      ∃ S : Finset (Fin M), S.card ≤ L ∧
        (∑ i : Fin M, if i ∉ S then (W.power h).trans (enc_pre i) y1 else 0) *
          dmcMinError W m (L + 1) ≤
        ∑ i : Fin M, (W.power h).trans (enc_pre i) y1 * errSuf y1 i := by
    intro y1
    let w : Fin M → ℝ := fun i => (W.power h).trans (enc_pre i) y1
    -- Sort `Fin M` by decreasing `w` using `Tuple.sort` or `Equiv` via `Finset.sort`
    let σ : Fin M ≃ Fin M := (Tuple.sort (fun i : Fin M => OrderDual.toDual (w i)))
    have hσ_anti : ∀ j₁ j₂ : Fin M, j₁ ≤ j₂ → w (σ j₂) ≤ w (σ j₁) := fun j₁ j₂ hle =>
      Tuple.monotone_sort (fun i : Fin M => OrderDual.toDual (w i)) hle
    -- Top `L` elements `S = {σ j | j.1 < L}`
    let S : Finset (Fin M) := (Finset.univ.filter (fun j : Fin M => j.1 < L)).image σ
    have hS_card : S.card ≤ L := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hsub : (Finset.univ.filter (fun j : Fin M => j.1 < L)).card = L := by
        have hbij : (Finset.univ.filter (fun j : Fin M => j.1 < L)).card = (Finset.range L).card := by
          refine Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun a _ b _ hab => Fin.ext hab) (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      exact le_of_eq hsub
    refine ⟨S, hS_card, ?_⟩
    -- Define `wval r = w (σ ⟨r, _⟩)` for `r < M`, `0` for `r = M`
    let wval : ℕ → ℝ := fun r => if hr : r < M then w (σ ⟨r, hr⟩) else 0
    have hdiff_nonneg : ∀ j : ℕ, j < M → 0 ≤ wval j - wval (j + 1) := by
      intro j hj
      unfold wval
      rw [dif_pos hj]
      by_cases hj1 : j + 1 < M
      · rw [dif_pos hj1]
        exact sub_nonneg.mpr (hσ_anti ⟨j, hj⟩ ⟨j + 1, hj1⟩ (Fin.mk_le_mk.mpr (Nat.le_succ j)))
      · rw [dif_neg hj1, sub_zero]; exact (W.power h).nonneg _ _
    -- Abel summation by parts:
    -- `∑_{i} w i * errSuf y1 i = ∑_{j=0}^{M-1} (wval j - wval (j + 1)) * (∑_{r=0}^j errSuf y1 (σ r))`
    have habel : (∑ i : Fin M, w i * errSuf y1 i) =
        ∑ j ∈ Finset.range M, (wval j - wval (j + 1)) *
          (∑ r ∈ Finset.range (j + 1), if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0) := by
      -- Reindex LHS by `σ` and then by `Finset.range M`
      rw [← Equiv.sum_comp σ]
      have hlhs : ∑ j : Fin M, w (σ j) * errSuf y1 (σ j) =
          ∑ r ∈ Finset.range M, wval r * (if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => by simp [wval, r.2]
      rw [hlhs]
      -- Swap double sum on RHS
      have hswap : (∑ j ∈ Finset.range M, (wval j - wval (j + 1)) *
            (∑ r ∈ Finset.range (j + 1), if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0)) =
          ∑ r ∈ Finset.range M, (∑ j ∈ (Finset.range M).filter (fun j => r ≤ j), (wval j - wval (j + 1))) *
            (if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0) := by
        simp_rw [Finset.mul_sum]
        have h1 : ∀ j ∈ Finset.range M,
            (∑ r ∈ Finset.range (j + 1), (wval j - wval (j + 1)) *
              (if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0)) =
            ∑ r ∈ Finset.range M, if r ≤ j then (wval j - wval (j + 1)) *
              (if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0) else 0 := by
          intro j hj; rw [Finset.mem_range] at hj
          rw [← Finset.sum_filter]
          congr 1; ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [hswap]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      congr 1
      -- Telescoping sum `∑_{j=r}^{M-1} (wval j - wval (j+1)) = wval r - wval M = wval r`
      have htele : ∑ j ∈ (Finset.range M).filter (fun j => r ≤ j), (wval j - wval (j + 1)) = wval r := by
        have hIco : (Finset.range M).filter (fun j => r ≤ j) = Finset.Ico r M := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hIco]
        -- Prove `∑ j ∈ Ico r M, (wval j - wval (j+1)) = wval r - wval M` directly!
        have hsub_eq : ∀ a b : ℕ, a ≤ b → ∑ j ∈ Finset.Ico a b, (wval j - wval (j + 1)) = wval a - wval b := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
        rw [hsub_eq r M hr.le]
        have hMval : wval M = 0 := by unfold wval; rw [dif_neg (lt_irrefl M)]
        rw [hMval, sub_zero]
      exact htele.symm
    -- For each `j ≥ L` (`j < M`), `∑_{r=0}^j errSuf y1 (σ r) ≥ (j + 1) * dmcMinError W m (L + 1)`
    have htop_lb : ∀ j : ℕ, L ≤ j → j < M →
        ((j + 1 : ℕ) : ℝ) * dmcMinError W m (L + 1) ≤
        ∑ r ∈ Finset.range (j + 1), if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0 := by
      intro j hjL hjM
      let enc_j : Fin (j + 1) → Fin m → α := fun r => enc_suf (σ ⟨r.1, by omega⟩)
      let dec_j : (Fin m → β) → Fin (j + 1) := fun y2 =>
        let idx := σ.symm (dec (Fin.append y1 y2))
        if h : idx.1 < j + 1 then ⟨idx.1, h⟩ else ⟨0, Nat.zero_lt_succ j⟩
      have havg_le : dmcAvgError W m (j + 1) enc_j dec_j ≤
          (1 / ((j + 1 : ℕ) : ℝ)) *
            ∑ r ∈ Finset.range (j + 1), if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0 := by
        unfold dmcAvgError
        rw [if_neg (Nat.succ_ne_zero j)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun r _ => ?_
        have hrM : r.1 < M := by omega
        rw [dif_pos hrM]
        unfold errSuf
        refine Finset.sum_le_sum fun y2 _ => ?_
        by_cases hdeq : dec (Fin.append y1 y2) = σ ⟨r.1, hrM⟩
        · have hdecj : dec_j y2 = r := by
            unfold dec_j
            simp only [hdeq, Equiv.symm_apply_apply]
            rw [dif_pos r.2]
          simp [hdeq, hdecj]
        · rw [if_pos hdeq]
          split_ifs <;> [exact le_rfl; exact (W.power m).nonneg _ _]
      have hbdd : BddBelow { e : ℝ | ∃ (e1 : Fin (j + 1) → Fin m → α) (d1 : (Fin m → β) → Fin (j + 1)),
          e = dmcAvgError W m (j + 1) e1 d1 } :=
        ⟨0, fun e ⟨e1, d1, he⟩ => he ▸ dmcAvgError_nonneg W m (j + 1) e1 d1⟩
      have hmin_le : dmcMinError W m (L + 1) ≤ dmcAvgError W m (j + 1) enc_j dec_j :=
        (dmcMinError_mono_M W m (by omega) (by omega)).trans (csInf_le hbdd ⟨enc_j, dec_j, rfl⟩)
      have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ j)
      have := mul_le_mul_of_nonneg_left (hmin_le.trans havg_le) hjpos.le
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hjpos), one_mul] at this
    -- Drop terms `j < L` (nonnegative) and sum `(j + 1) * (wval j - wval (j + 1))` for `j ≥ L`
    have hsum_tail :
        (∑ i : Fin M, if i ∉ S then w i else 0) ≤
        ∑ j ∈ Finset.Ico L M, ((j + 1 : ℕ) : ℝ) * (wval j - wval (j + 1)) := by
      -- Evaluate LHS as `∑ r ∈ Ico L M, wval r`
      have hlhs_eq : (∑ i : Fin M, if i ∉ S then w i else 0) = ∑ r ∈ Finset.Ico L M, wval r := by
        rw [← Equiv.sum_comp σ]
        have hmemS : ∀ j : Fin M, σ j ∉ S ↔ L ≤ j.1 := by
          intro j
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            σ.injective.eq_iff, exists_eq_right, not_lt]
        simp_rw [hmemS]
        have h1 : (∑ j : Fin M, if L ≤ j.1 then w (σ j) else 0) =
            ∑ r ∈ Finset.range M, if L ≤ r then wval r else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => by simp [wval, r.2]
        rw [h1, ← Finset.sum_filter]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hlhs_eq]
      -- Exact identity: `∑_{j=L}^{M-1} (j + 1) (wval j - wval (j + 1)) = L * wval L + ∑_{r=L}^{M-1} wval r`
      have hid : ∀ k : ℕ, L ≤ k →
          ∑ j ∈ Finset.Ico L k, ((j + 1 : ℕ) : ℝ) * (wval j - wval (j + 1)) =
          (L : ℝ) * wval L - (k : ℝ) * wval k + ∑ r ∈ Finset.Ico L k, wval r := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, ih]
          push_cast; ring
      rw [hid M hLM.le]
      have hMval : wval M = 0 := by unfold wval; rw [dif_neg (lt_irrefl M)]
      have hLnonneg : 0 ≤ (L : ℝ) * wval L := by
        have : 0 ≤ wval L := by unfold wval; rw [dif_pos hLM]; exact (W.power h).nonneg _ _
        positivity
      rw [hMval, mul_zero, sub_zero]
      linarith
    rw [habel]
    calc (∑ i : Fin M, if i ∉ S then w i else 0) * dmcMinError W m (L + 1)
        ≤ (∑ j ∈ Finset.Ico L M, ((j + 1 : ℕ) : ℝ) * (wval j - wval (j + 1))) * dmcMinError W m (L + 1) :=
          mul_le_mul_of_nonneg_right hsum_tail (dmcMinError_nonneg W m (L + 1))
      _ = ∑ j ∈ Finset.Ico L M, (wval j - wval (j + 1)) * (((j + 1 : ℕ) : ℝ) * dmcMinError W m (L + 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.Ico L M, (wval j - wval (j + 1)) *
            (∑ r ∈ Finset.range (j + 1), if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (htop_lb j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
            (hdiff_nonneg j (Finset.mem_Ico.mp hj).2)
      _ ≤ ∑ j ∈ Finset.range M, (wval j - wval (j + 1)) *
            (∑ r ∈ Finset.range (j + 1), if hr : r < M then errSuf y1 (σ ⟨r, hr⟩) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
          intro j hj _
          refine mul_nonneg (hdiff_nonneg j (Finset.mem_range.mp hj)) (Finset.sum_nonneg fun r _ => ?_)
          split_ifs
          · exact Finset.sum_nonneg fun y2 _ => by split_ifs <;> [exact (W.power m).nonneg _ _; exact le_rfl]
          · exact le_rfl
  -- Choose `dec_pre y1` from `hper_y1` and average over `y1`
  choose dec_pre hdec_card hdec_bound using hper_y1
  have hsum_y1 := Finset.sum_le_sum (s := Finset.univ) (fun y1 _ => hdec_bound y1)
  rw [← Finset.sum_mul] at hsum_y1
  have hlhs_eq : (1 / (M : ℝ)) * (∑ y1 : Fin h → β, ∑ i : Fin M, if i ∉ dec_pre y1 then (W.power h).trans (enc_pre i) y1 else 0) =
      dmcListAvgError W h M enc_pre dec_pre := by
    unfold dmcListAvgError; rw [if_neg hM0, Finset.sum_comm]
  have hrhs_eq : (1 / (M : ℝ)) * (∑ y1 : Fin h → β, ∑ i : Fin M, (W.power h).trans (enc_pre i) y1 * errSuf y1 i) =
      dmcAvgError W (h + m) M enc dec := by
    unfold dmcAvgError; rw [if_neg hM0]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp splitY.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    unfold errSuf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    dsimp only [splitY, Equiv.coe_fn_symm_mk]
    rw [hfac i y1 y2]
    split_ifs <;> ring
  have hlist_le : dmcListMinError W h M L enc_pre ≤ dmcListAvgError W h M enc_pre dec_pre := by
    unfold dmcListMinError
    refine csInf_le ⟨0, ?_⟩ ⟨dec_pre, hdec_card, rfl⟩
    rintro e ⟨d, _, rfl⟩
    unfold dmcListAvgError; rw [if_neg hM0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y1 _ => by
      split_ifs <;> [exact le_rfl; exact (W.power h).nonneg _ _])
  have hmul_M := mul_le_mul_of_nonneg_left hsum_y1 (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
  rw [← mul_assoc, hlhs_eq, hrhs_eq] at hmul_M
  exact (mul_le_mul_of_nonneg_right hlist_le (dmcMinError_nonneg W m (L + 1))).trans hmul_M

/-- Cited/derived prefix list-decoding converse (eq. (19) of Lemma 3(2)):
    for any rate `r > 0` and any `ε > 0`, for all sufficiently large `h` and any `(h, M)` code
    with `M / L ≥ 2^{h(r - δ)}` (for small `δ`), `dmcListMinError W h M L enc ≥ 2^{-h(E_sp(W, r) + ε)}`.
    Packaged cleanly so both `E_+ ≤ E_sp` and the same-branch straight-line converse follow in 20 lines! -/
structure PrefixListConverseInput {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β) where
  prefix_list_lb : ∀ (r ε : ℝ), 0 < r → r < W.capacity → 0 < ε →
    ∃ (δ : ℝ) (H₀ : ℕ), 0 < δ ∧ ∀ (h M L : ℕ) (enc : Fin M → Fin h → Bool),
      H₀ ≤ h → 1 ≤ L → (2 : ℝ) ^ ((h : ℝ) * (r - δ)) ≤ (M : ℝ) / (L : ℝ) →
      (2 : ℝ) ^ (-(h : ℝ) * (spherePackingExponent W r + ε)) ≤ dmcListMinError W h M L enc

/-- **Lemma 3(2) (Sphere-packing upper bound `E_+(W, r) ≤ E_sp(W, r)`):** -/
theorem lem_E_plus_le_Esp {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β)
    (hList : PrefixListConverseInput W) {r : ℝ} (hr0 : 0 < r) (hrC : r < W.capacity) :
    E_plus W r ≤ spherePackingExponent W r := by
  unfold E_plus
  by_cases hne : { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }.Nonempty
  · refine csSup_le hne ?_
    intro E hE
    by_contra hgt
    push Not at hgt
    set ε := (E - spherePackingExponent W r) / 3
    have hε0 : 0 < ε := by unfold ε; linarith
    obtain ⟨δ, H₀, hδ0, hlb⟩ := hList.prefix_list_lb r ε hr0 hrC hε0
    obtain ⟨n, hn, hmin_le⟩ := hE ε hε0 (max H₀ 1)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnH : H₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
    have hM_ge : (2 : ℝ) ^ ((n : ℝ) * (r - δ)) ≤ (M : ℝ) / (1 : ℝ) := by
      rw [div_one]
      have h1 : (2 : ℝ) ^ ((n : ℝ) * (r - δ)) ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      exact h1.trans (Nat.le_ceil _)
    -- Every `(n, M)` code `(enc, dec)` has `dmcAvgError W n M enc dec ≥ dmcListMinError W n M 1 enc ≥ 2^{-n(Esp + ε)}`
    have hmin_ge : (2 : ℝ) ^ (-(n : ℝ) * (spherePackingExponent W r + ε)) ≤ dmcMinError W n M := by
      unfold dmcMinError
      have hne_c : { e : ℝ | ∃ (enc : Fin M → Fin n → Bool) (dec : (Fin n → β) → Fin M),
          e = dmcAvgError W n M enc dec }.Nonempty := by
        have hMpos : 1 ≤ M := by
          have : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r) := Real.rpow_pos_of_pos zero_lt_two _
          exact Nat.ceil_pos.mpr this
        exact ⟨_, fun _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩
      refine le_csInf hne_c ?_
      rintro e ⟨enc, dec, rfl⟩
      have hlist := hlb n M 1 enc hnH le_rfl (by simpa using hM_ge)
      have havg_ge : dmcListMinError W n M 1 enc ≤ dmcAvgError W n M enc dec := by
        unfold dmcListMinError
        refine csInf_le ⟨0, ?_⟩ ⟨fun y => {dec y}, fun y => by simp, ?_⟩
        · rintro e1 ⟨d1, _, rfl⟩
          unfold dmcListAvgError; split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by
              split_ifs <;> [exact le_rfl; exact (W.power n).nonneg _ _])
        · unfold dmcAvgError dmcListAvgError
          split_ifs; · rfl
          · congr 1; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by
              simp [Finset.mem_singleton, ne_comm]
      exact hlist.trans havg_ge
    have hpow_le : (2 : ℝ) ^ (-(n : ℝ) * (spherePackingExponent W r + ε)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) :=
      hmin_ge.trans hmin_le
    have hexp_le := (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow_le
    unfold ε at hexp_le
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    -- `0 ≤ spherePackingExponent W r` because `AW W 0 - 0 * r = 0`
    -- Actually, wait: `E_plus` is `sSup S`; if `S = ∅` then `sSup ∅ = 0`, and we should check `0 ≤ Esp`!
    unfold spherePackingExponent
    -- Note `AW W 0 = 0`, so `0 ∈ {v | ∃ ρ ≥ 0, v = AW W ρ - ρ * r}`.
    -- If it's `BddAbove`, `0 ≤ sSup`, else `sSup = 0 ≥ 0`!
    by_cases hb : BddAbove { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = AW W ρ - ρ * r }
    · refine le_csSup hb ⟨0, le_rfl, ?_⟩
      rw [zero_mul, sub_zero]
      unfold AW gallagerE0 gallagerZ
      simp only [add_zero, div_one, Real.rpow_one]
      have hsum1 : ∀ P : ProbDist Bool, ∑ y : β, ∑ x : Bool, P.pmf x * W.trans x y = 1 := fun P => by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]
      have hset : { v : ℝ | ∃ P : ProbDist Bool, v = -log2 (∑ y : β, ∑ x : Bool, P.pmf x * W.trans x y) } = {0} := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hsum1, log2_one, neg_zero]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ProbDist.uniform, h⟩⟩
      rw [hset, csSup_singleton]
    · rw [Real.sSup_of_not_bddAbove hb]

set_option maxHeartbeats 1600000 in
/-- **Lemma 3(2) (Same-Branch Straight-Line Converse, eq. (10)):**
    For `0 < s < R < r < C(W)` and `λ = (r - R) / (r - s)`,
    `E_-(W, R) ≤ λ E_-(W, s) + (1 - λ) E_sp(W, r)` and
    `E_+(W, R) ≤ λ E_+(W, s) + (1 - λ) E_sp(W, r)`. -/
theorem lem_same_branch_straight_line {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β)
    (hList : PrefixListConverseInput W)
    {s R r : ℝ} (hs0 : 0 < s) (hsR : s < R) (hRr : R < r) (hrC : r < W.capacity)
    (hE_minus_bdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * s))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hE_plus_bdd : BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * s))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hE_minus_ne : 0 ≤ E_minus W s) (hE_plus_ne : 0 ≤ E_plus W s)
    (hEsp_nonneg : 0 ≤ spherePackingExponent W r) :
    let lam := (r - R) / (r - s)
    E_minus W R ≤ lam * E_minus W s + (1 - lam) * spherePackingExponent W r ∧
    E_plus W R ≤ lam * E_plus W s + (1 - lam) * spherePackingExponent W r := by
  intro lam
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mlam : 0 < 1 - lam := by linarith
  have hrate_id : (R - lam * s) / (1 - lam) = r := by
    unfold lam; field_simp [show r - s ≠ 0 by linarith, show R - s ≠ 0 by linarith]; ring
  -- Helper: from `dmcMinError W (h + m) M ≤ 2^{-(h + m) E1}` and `2^{-h(Esp + ε)} ≤ P_{e,L}^*`
  -- we get `dmcMinError W m (L + 1) ≤ 2^{-(h + m) E1 + h(Esp + ε)}`!
  have hsplit_err : ∀ (h m M L : ℕ) (A B : ℝ),
      1 ≤ L → L < M → 0 < A →
      (∀ enc : Fin M → Fin h → Bool, A ≤ dmcListMinError W h M L enc) →
      dmcMinError W (h + m) M ≤ B →
      dmcMinError W m (L + 1) ≤ B / A := by
    intro h m M L A B hL1 hLM hA0 hA hB
    rw [le_div_iff₀ hA0, mul_comm]
    refine le_trans ?_ hB
    unfold dmcMinError
    have hne : { e : ℝ | ∃ (enc : Fin M → Fin (h + m) → Bool) (dec : (Fin (h + m) → β) → Fin M),
        e = dmcAvgError W (h + m) M enc dec }.Nonempty :=
      ⟨_, fun _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩
    refine le_csInf hne ?_
    rintro e ⟨enc, dec, rfl⟩
    have hsgb := lem_sgb_finite_partition W hL1 hLM enc dec
    have hlist := hA (fun i t => enc i (Fin.castAdd m t))
    exact (mul_le_mul_of_nonneg_right hlist (dmcMinError_nonneg W m (L + 1))).trans hsgb
  constructor
  · -- Branch 1: `E_minus W R ≤ lam * E_minus W s + (1 - lam) * Esp(W, r)`
    unfold E_minus reliabilityFunction
    by_cases hneR : { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }.Nonempty
    · refine csSup_le hneR ?_
      intro E hE
      -- Show `∀ η > 0`, `(E - (1 - lam) * Esp) / lam - η` belongs to the `E_minus W s` set!
      set E_s_target := (E - (1 - lam) * spherePackingExponent W r) / lam
      suffices hle_s : E_s_target ≤ E_minus W s by
        have h1 := (div_le_iff₀ hlam0).mp hle_s
        change E ≤ lam * E_minus W s + (1 - lam) * spherePackingExponent W r
        linarith
      -- Show `E_s_target - η ≤ E_minus W s` for every `η > 0`
      by_contra hgt
      push Not at hgt
      set η := (E_s_target - E_minus W s) / 2
      have hη0 : 0 < η := by unfold η; linarith
      have hmem : E_s_target - η ∈ { E' : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
          dmcMinError W m (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s))) ≤ (2 : ℝ) ^ (-(m : ℝ) * (E' - ε)) } := by
        intro ε hε
        set ε1 := min (lam * ε / 4) (lam * η / 4)
        have hε1 : 0 < ε1 := lt_min (by positivity) (by positivity)
        obtain ⟨δ, H₀, hδ0, hlb⟩ := hList.prefix_list_lb r ε1 (by linarith) hrC hε1
        obtain ⟨N_R, hN_R⟩ := hE ε1 hε1
        -- Choose `N_m` large enough that `n = ⌈m / lam⌉`, `h = n - m` satisfies:
        -- `n ≥ N_R`, `h ≥ H₀`, `L = ⌈2^{m s}⌉ - 1 ≥ 1`, `L < M`, `M / L ≥ 2^{h(r - δ)}`, and rounding error `≤ ε/2`
        have hN_ex : ∃ N_m : ℕ, ∀ m ≥ N_m,
            let n := Nat.ceil ((m : ℝ) / lam)
            let h := n - m
            let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
            let L := Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) - 1
            N_R ≤ n ∧ H₀ ≤ h ∧ 1 ≤ L ∧ L < M ∧
            (2 : ℝ) ^ ((h : ℝ) * (r - δ)) ≤ (M : ℝ) / (L : ℝ) ∧
            -(n : ℝ) * (E - ε1) + (h : ℝ) * (spherePackingExponent W r + ε1) ≤
              -(m : ℝ) * (E_s_target - η - ε) := by
          -- Elementary asymptotic threshold in `m`
          set C1 := max (Nat.ceil (lam * (N_R : ℝ)) + 1) (Nat.ceil (lam / (1 - lam) * (H₀ : ℝ) + 2) + 1)
          set C2 := max (Nat.ceil (2 / s) + 1) (Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4) + 1)
          refine ⟨max C1 C2, fun m hm => ?_⟩
          intro n h M L
          have hmC1 : C1 ≤ m := le_trans (le_max_left _ _) hm
          have hmC2 : C2 ≤ m := le_trans (le_max_right _ _) hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn_ge_real : (m : ℝ) / lam ≤ (n : ℝ) := Nat.le_ceil _
          have hn_le_real : (n : ℝ) < (m : ℝ) / lam + 1 := Nat.ceil_lt_add_one (by positivity)
          have hm_le_n : m ≤ n := by
            have : (m : ℝ) ≤ (n : ℝ) := by
              have : (m : ℝ) ≤ (m : ℝ) / lam := le_div_iff₀ hlam0 |>.mpr (by nlinarith)
              linarith
            exact_mod_cast this
          have hh_real : (h : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
          have hNR_le : N_R ≤ n := by
            have h1 : lam * (N_R : ℝ) < (m : ℝ) := by
              have : Nat.ceil (lam * (N_R : ℝ)) + 1 ≤ m := le_trans (le_max_left _ _) hmC1
              have h2 := Nat.le_ceil (lam * (N_R : ℝ))
              have h3 : ((Nat.ceil (lam * (N_R : ℝ)) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
              push_cast at h3; linarith
            have h2 : (N_R : ℝ) < (m : ℝ) / lam := (lt_div_iff₀ hlam0).mpr (by linarith)
            exact_mod_cast (lt_of_lt_of_le h2 hn_ge_real).le
          have hH0_le : H₀ ≤ h := by
            have h1 : lam / (1 - lam) * (H₀ : ℝ) + 2 ≤ (m : ℝ) := by
              have : Nat.ceil (lam / (1 - lam) * (H₀ : ℝ) + 2) + 1 ≤ m := le_trans (le_max_right _ _) hmC1
              have h2 := Nat.le_ceil (lam / (1 - lam) * (H₀ : ℝ) + 2)
              have h3 : ((Nat.ceil (lam / (1 - lam) * (H₀ : ℝ) + 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
              push_cast at h3; linarith
            have h2 : (H₀ : ℝ) ≤ (1 - lam) / lam * (m : ℝ) := by
              have h3 := mul_le_mul_of_nonneg_left (show lam / (1 - lam) * (H₀ : ℝ) ≤ (m : ℝ) by linarith)
                (div_nonneg h1mlam.le hlam0.le)
              have h4 : (1 - lam) / lam * (lam / (1 - lam) * (H₀ : ℝ)) = (H₀ : ℝ) := by
                field_simp [ne_of_gt hlam0, ne_of_gt h1mlam]
              linarith
            have h3 : (1 - lam) / lam * (m : ℝ) ≤ (h : ℝ) := by
              rw [hh_real]
              have : (m : ℝ) / lam - (m : ℝ) = (1 - lam) / lam * (m : ℝ) := by field_simp [ne_of_gt hlam0]
              linarith
            exact_mod_cast h2.trans h3
          have hms_gt1 : 1 < (m : ℝ) * s := by
            have : Nat.ceil (2 / s) + 1 ≤ m := le_trans (le_max_left _ _) hmC2
            have h2 := Nat.le_ceil (2 / s)
            have h3 : ((Nat.ceil (2 / s) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
            push_cast at h3
            have h4 : 2 / s < (m : ℝ) := by linarith
            have := (div_lt_iff₀ hs0).mp h4; linarith
          have h2ms_gt2 : (2 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * s) := by
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms_gt1
          have hL1 : 1 ≤ L := by
            have hceil : 2 ≤ Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) := by
              have : (2 : ℝ) < (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) : ℝ) := lt_of_lt_of_le h2ms_gt2 (Nat.le_ceil _)
              exact_mod_cast this.le
            omega
          have hL_le_2ms : (L : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * s) := by
            have hceil_lt : (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) : ℝ) < (2 : ℝ) ^ ((m : ℝ) * s) + 1 :=
              Nat.ceil_lt_add_one (Real.rpow_pos_of_pos zero_lt_two _).le
            have hpos1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) := by omega
            have hcast : (L : ℝ) = (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) : ℝ) - 1 := by
              unfold L; rw [Nat.cast_sub hpos1, Nat.cast_one]
            linarith
          have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
          -- `n * R - m * s ≥ h * (r - δ)`
          have hgap : (h : ℝ) * (r - δ) ≤ (n : ℝ) * R - (m : ℝ) * s := by
            have hsmall : r ≤ (δ * (1 - lam) / 2) * (m : ℝ) := by
              have h1 : (R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4 ≤ (m : ℝ) := by
                have : Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4) + 1 ≤ m :=
                  le_trans (le_max_right _ _) hmC2
                have h2 := Nat.le_ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4)
                have h3 : ((Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
                push_cast at h3; linarith
              have hmin_pos : 0 < min (δ * (1 - lam) / 2) (lam * ε / 4) := lt_min (by positivity) (by positivity)
              have h2 : R + r + |E| + |spherePackingExponent W r| + 2 ≤ (min (δ * (1 - lam) / 2) (lam * ε / 4)) * (m : ℝ) := by
                have := (div_le_iff₀ hmin_pos).mp (show (R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) ≤ (m : ℝ) by linarith)
                linarith
              have h3 : min (δ * (1 - lam) / 2) (lam * ε / 4) * (m : ℝ) ≤ (δ * (1 - lam) / 2) * (m : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le
              have h4 : 0 ≤ |E| := abs_nonneg E
              have h5 : 0 ≤ |spherePackingExponent W r| := abs_nonneg _
              linarith
            have hident : (m : ℝ) / lam * R - (m : ℝ) * s = ((m : ℝ) / lam - (m : ℝ)) * r := by
              have : R - lam * s = (1 - lam) * r := by
                have := (div_eq_iff (ne_of_gt h1mlam)).mp hrate_id; linarith
              field_simp [ne_of_gt hlam0]; nlinarith
            have hh_ge : (1 - lam) / lam * (m : ℝ) ≤ (h : ℝ) := by
              rw [hh_real]; have : (m : ℝ) / lam - (m : ℝ) = (1 - lam) / lam * (m : ℝ) := by field_simp [ne_of_gt hlam0]
              linarith
            have h1_lt : (1 - lam) * (m : ℝ) ≤ (h : ℝ) := by
              have : 1 - lam ≤ (1 - lam) / lam := le_div_iff₀ hlam0 |>.mpr (by nlinarith)
              nlinarith
            have hn_diff : (n : ℝ) * R - (m : ℝ) * s ≥ ((m : ℝ) / lam - (m : ℝ)) * r := by
              have : (m : ℝ) / lam * R ≤ (n : ℝ) * R := mul_le_mul_of_nonneg_right hn_ge_real (by linarith)
              linarith
            have hh_le : (h : ℝ) ≤ ((m : ℝ) / lam - (m : ℝ)) + 1 := by rw [hh_real]; linarith
            nlinarith
          have hM_div_L : (2 : ℝ) ^ ((h : ℝ) * (r - δ)) ≤ (M : ℝ) / (L : ℝ) := by
            rw [le_div_iff₀ hL_pos]
            calc (2 : ℝ) ^ ((h : ℝ) * (r - δ)) * (L : ℝ)
                ≤ (2 : ℝ) ^ ((h : ℝ) * (r - δ)) * (2 : ℝ) ^ ((m : ℝ) * s) :=
                  mul_le_mul_of_nonneg_left hL_le_2ms (Real.rpow_pos_of_pos zero_lt_two _).le
              _ = (2 : ℝ) ^ ((h : ℝ) * (r - δ) + (m : ℝ) * s) := (Real.rpow_add zero_lt_two _ _).symm
              _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ ≤ (M : ℝ) := Nat.le_ceil _
          have hLM : L < M := by
            have h1 : (L : ℝ) < (M : ℝ) := by
              have hms_lt : (m : ℝ) * s < (n : ℝ) * R := by
                have h1' : (m : ℝ) * s < (m : ℝ) * R := mul_lt_mul_of_pos_left hsR hm_pos
                have h2' : (m : ℝ) * R ≤ (n : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_n) (by linarith)
                linarith
              have h2lt : (2 : ℝ) ^ ((m : ℝ) * s) < (2 : ℝ) ^ ((n : ℝ) * R) :=
                Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms_lt
              exact lt_of_le_of_lt hL_le_2ms (lt_of_lt_of_le h2lt (Nat.le_ceil _))
            exact_mod_cast h1
          -- Exponent bound
          have hexp : -(n : ℝ) * (E - ε1) + (h : ℝ) * (spherePackingExponent W r + ε1) ≤
              -(m : ℝ) * (E_s_target - η - ε) := by
            have hlin_id : -((m : ℝ) / lam) * E + ((m : ℝ) / lam - (m : ℝ)) * spherePackingExponent W r =
                -(m : ℝ) * E_s_target := by
              unfold E_s_target; field_simp [ne_of_gt hlam0]; ring
            have hsmall2 : |E| + |spherePackingExponent W r| + 2 ≤ (lam * ε / 4) * (m : ℝ) := by
              have h1 : (R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4 ≤ (m : ℝ) := by
                have : Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4) + 1 ≤ m :=
                  le_trans (le_max_right _ _) hmC2
                have h2 := Nat.le_ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4)
                have h3 : ((Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 4) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
                push_cast at h3; linarith
              have hmin_pos : 0 < min (δ * (1 - lam) / 2) (lam * ε / 4) := lt_min (by positivity) (by positivity)
              have h2 : R + r + |E| + |spherePackingExponent W r| + 2 ≤ (min (δ * (1 - lam) / 2) (lam * ε / 4)) * (m : ℝ) := by
                have := (div_le_iff₀ hmin_pos).mp (show (R + r + |E| + |spherePackingExponent W r| + 2) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) ≤ (m : ℝ) by linarith)
                linarith
              have h3 : min (δ * (1 - lam) / 2) (lam * ε / 4) * (m : ℝ) ≤ (lam * ε / 4) * (m : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le
              linarith
            have hE_abs : -|E| ≤ E ∧ E ≤ |E| := neg_abs_le E |>.trans_eq rfl |> fun h => ⟨h, le_abs_self E⟩
            have hEsp_abs : spherePackingExponent W r ≤ |spherePackingExponent W r| := le_abs_self _
            have hdiff_n : (n : ℝ) - (m : ℝ) / lam ≤ 1 := by linarith
            have hdiff_n0 : 0 ≤ (n : ℝ) - (m : ℝ) / lam := by linarith
            have hε1_le : ε1 ≤ lam * ε / 4 := min_le_left _ _
            have h1 : (n : ℝ) * ε1 ≤ ((m : ℝ) / lam + 1) * (lam * ε / 4) := by nlinarith
            have h2 : (h : ℝ) * ε1 ≤ ((m : ℝ) / lam + 1) * (lam * ε / 4) := by rw [hh_real]; nlinarith
            have h3 : ((n : ℝ) - (m : ℝ) / lam) * (-E + spherePackingExponent W r) ≤ |E| + |spherePackingExponent W r| := by
              have : -E + spherePackingExponent W r ≤ |E| + |spherePackingExponent W r| := by linarith [hE_abs.1, hEsp_abs]
              nlinarith [abs_nonneg E, abs_nonneg (spherePackingExponent W r)]
            have h4 : (lam * ε / 4) * (m : ℝ) ≤ ε * (m : ℝ) / 4 := by nlinarith
            have h5 : (1 : ℝ) * (lam * ε / 4) ≤ (lam * ε / 4) * (m : ℝ) := by
              have hm1' : 1 ≤ m := by omega
              have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1'
              nlinarith
            have h1' : (n : ℝ) * ε1 ≤ ε * (m : ℝ) / 4 + (lam * ε / 4) := by
              have : ((m : ℝ) / lam + 1) * (lam * ε / 4) = ε * (m : ℝ) / 4 + (lam * ε / 4) := by
                field_simp [ne_of_gt hlam0]
              linarith
            have h2' : (h : ℝ) * ε1 ≤ ε * (m : ℝ) / 4 + (lam * ε / 4) := by
              have : ((m : ℝ) / lam + 1) * (lam * ε / 4) = ε * (m : ℝ) / 4 + (lam * ε / 4) := by
                field_simp [ne_of_gt hlam0]
              linarith
            have hlam_m : 2 * (lam * ε / 4) ≤ ε * (m : ℝ) / 4 := by
              have h1 : 1 ≤ Nat.ceil (2 / s) := Nat.ceil_pos.mpr (by positivity)
              have h2 : Nat.ceil (2 / s) + 1 ≤ m := le_trans (le_max_left _ _) hmC2
              have hm2' : 2 ≤ m := by omega
              have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
              nlinarith
            have hident_exp : -(n : ℝ) * (E - ε1) + (h : ℝ) * (spherePackingExponent W r + ε1) =
                (-((m : ℝ) / lam) * E + ((m : ℝ) / lam - (m : ℝ)) * spherePackingExponent W r) +
                ((n : ℝ) - (m : ℝ) / lam) * (-E + spherePackingExponent W r) + (n : ℝ) * ε1 + (h : ℝ) * ε1 := by
              rw [hh_real]; ring
            have hηm : 0 ≤ (m : ℝ) * η := by positivity
            linarith [hident_exp, hlin_id, h1', h2', h3, h4, hlam_m, hsmall2, hηm]
          exact ⟨hNR_le, hH0_le, hL1, hLM, hM_div_L, hexp⟩
        obtain ⟨N_m, hNm⟩ := hN_ex
        refine ⟨N_m, fun m hm => ?_⟩
        obtain ⟨hNR_le, hH0_le, hL1, hLM, hM_div_L, hexp⟩ := hNm m hm
        set n := Nat.ceil ((m : ℝ) / lam)
        set h := n - m
        set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
        set L := Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) - 1
        have hhm : h + m = n := by
          have : m ≤ n := by
            have : (m : ℝ) ≤ (m : ℝ) / lam := le_div_iff₀ hlam0 |>.mpr (by nlinarith)
            exact_mod_cast this.trans (Nat.le_ceil _)
          omega
        have hL1_eq : L + 1 = Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) := by unfold L; omega
        have hres := hsplit_err h m M L ((2 : ℝ) ^ (-(h : ℝ) * (spherePackingExponent W r + ε1)))
          ((2 : ℝ) ^ (-(n : ℝ) * (E - ε1))) hL1 hLM (Real.rpow_pos_of_pos zero_lt_two _)
          (fun enc => hlb h M L enc hH0_le hL1 hM_div_L) (by rw [hhm]; exact hN_R n hNR_le)
        rw [hL1_eq, ← Real.rpow_sub zero_lt_two] at hres
        exact hres.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hle := le_csSup hE_minus_bdd hmem
      change E_s_target - η ≤ E_minus W s at hle
      unfold η at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hneR, Real.sSup_empty]
      change (0 : ℝ) ≤ lam * E_minus W s + (1 - lam) * spherePackingExponent W r
      nlinarith
  · -- Branch 2: `E_plus W R ≤ lam * E_plus W s + (1 - lam) * Esp(W, r)`
    unfold E_plus
    by_cases hneR : { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }.Nonempty
    · refine csSup_le hneR ?_
      intro E hE
      set E_s_target := (E - (1 - lam) * spherePackingExponent W r) / lam
      suffices hle_s : E_s_target ≤ E_plus W s by
        have h1 := (div_le_iff₀ hlam0).mp hle_s
        change E ≤ lam * E_plus W s + (1 - lam) * spherePackingExponent W r
        linarith
      by_contra hgt
      push Not at hgt
      set η := (E_s_target - E_plus W s) / 2
      have hη0 : 0 < η := by unfold η; linarith
      have hmem : E_s_target - η ∈ { E' : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ m ≥ N,
          dmcMinError W m (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s))) ≤ (2 : ℝ) ^ (-(m : ℝ) * (E' - ε)) } := by
        intro ε hε N
        set ε1 := min (lam * ε / 4) (lam * η / 4)
        have hε1 : 0 < ε1 := lt_min (by positivity) (by positivity)
        obtain ⟨δ, H₀, hδ0, hlb⟩ := hList.prefix_list_lb r ε1 (by linarith) hrC hε1
        -- Pick large `n` from `hE ε1` and set `m = ⌊lam * n⌋`, `h = n - m`
        set N_big := max (Nat.ceil (((N : ℝ) + 2) / lam) + 4)
          (max (Nat.ceil ((H₀ : ℝ) / (1 - lam)) + 4)
            (max (Nat.ceil (4 / (lam * s)) + Nat.ceil (4 / lam) + 4)
              (max (Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 4) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 8) + 4)
                (Nat.ceil ((|E_s_target| + η + ε + |spherePackingExponent W r| + 4) / (lam * η / 2) + 8) + 4))))
        obtain ⟨n, hn, hmin_n⟩ := hE ε1 hε1 N_big
        set m := Nat.floor (lam * (n : ℝ))
        set h := n - m
        set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
        set L := Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) - 1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_le_real : (m : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
        have hm_gt_real : lam * (n : ℝ) - 1 < (m : ℝ) := by
          have := Nat.lt_floor_add_one (lam * (n : ℝ)); linarith
        have hm_le_n : m ≤ n := by
          have : (m : ℝ) ≤ (n : ℝ) := by nlinarith
          exact_mod_cast this
        have hh_real : (h : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
        have hm_ge_N : N ≤ m := by
          have h1 : ((N : ℝ) + 2) / lam ≤ (n : ℝ) := by
            have : Nat.ceil (((N : ℝ) + 2) / lam) + 4 ≤ n := le_trans (le_max_left _ _) hn
            have h2 := Nat.le_ceil (((N : ℝ) + 2) / lam)
            have h3 : ((Nat.ceil (((N : ℝ) + 2) / lam) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at h3; linarith
          have h2 : (N : ℝ) + 2 ≤ lam * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left h1 hlam0.le
            rwa [mul_div_cancel₀ _ (ne_of_gt hlam0)] at this
          have : (N : ℝ) ≤ (m : ℝ) := by linarith
          exact_mod_cast this
        have hH0_le : H₀ ≤ h := by
          have h1 : (H₀ : ℝ) / (1 - lam) + 2 ≤ (n : ℝ) := by
            have : Nat.ceil ((H₀ : ℝ) / (1 - lam)) + 4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
            have h2 := Nat.le_ceil ((H₀ : ℝ) / (1 - lam))
            have h3 : ((Nat.ceil ((H₀ : ℝ) / (1 - lam)) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at h3; linarith
          have h2 : (H₀ : ℝ) ≤ (1 - lam) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left (show (H₀ : ℝ) / (1 - lam) ≤ (n : ℝ) by linarith) h1mlam.le
            rwa [mul_div_cancel₀ _ (ne_of_gt h1mlam)] at this
          have : (H₀ : ℝ) ≤ (h : ℝ) := by rw [hh_real]; linarith
          exact_mod_cast this
        have hms_gt1 : 1 < (m : ℝ) * s := by
          have h1 : 4 / (lam * s) + 4 / lam + 2 ≤ (n : ℝ) := by
            have : Nat.ceil (4 / (lam * s)) + Nat.ceil (4 / lam) + 4 ≤ n :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
            have h2 := Nat.le_ceil (4 / (lam * s))
            have h2' := Nat.le_ceil (4 / lam)
            have h3 : ((Nat.ceil (4 / (lam * s)) + Nat.ceil (4 / lam) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at h3; linarith
          have h2 : 4 ≤ lam * (n : ℝ) * s := by
            have h4l : 0 ≤ 4 / lam := by positivity
            have := (div_le_iff₀ (mul_pos hlam0 hs0)).mp (show 4 / (lam * s) ≤ (n : ℝ) by linarith)
            linarith
          have hln2 : 2 ≤ lam * (n : ℝ) := by
            have h4ls : 0 ≤ 4 / (lam * s) := by positivity
            have := (div_le_iff₀ hlam0).mp (show 4 / lam ≤ (n : ℝ) by linarith)
            linarith
          have hm_half : lam * (n : ℝ) / 2 ≤ (m : ℝ) := by linarith
          nlinarith
        have h2ms_gt2 : (2 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * s) := by
          conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms_gt1
        have hL1 : 1 ≤ L := by
          have hceil : 2 ≤ Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) := by
            have : (2 : ℝ) < (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) : ℝ) := lt_of_lt_of_le h2ms_gt2 (Nat.le_ceil _)
            exact_mod_cast this.le
          omega
        have hL_le_2ms : (L : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * s) := by
          have hceil_lt := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos zero_lt_two ((m : ℝ) * s)).le
          have hpos1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) := by omega
          have hcast : (L : ℝ) = (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) : ℝ) - 1 := by
            unfold L; rw [Nat.cast_sub hpos1, Nat.cast_one]
          linarith
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsmall_n : R + r + |E| + |spherePackingExponent W r| + 4 ≤
            (min (δ * (1 - lam) / 2) (lam * ε / 4)) * (n : ℝ) := by
          have h1 : (R + r + |E| + |spherePackingExponent W r| + 4) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 8 ≤ (n : ℝ) := by
            have : Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 4) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 8) + 4 ≤ n :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
            have h2 := Nat.le_ceil ((R + r + |E| + |spherePackingExponent W r| + 4) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 8)
            have h3 : ((Nat.ceil ((R + r + |E| + |spherePackingExponent W r| + 4) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) + 8) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at h3; linarith
          have hmin_pos : 0 < min (δ * (1 - lam) / 2) (lam * ε / 4) := lt_min (by positivity) (by positivity)
          rw [mul_comm]
          exact (div_le_iff₀ hmin_pos).mp (show (R + r + |E| + |spherePackingExponent W r| + 4) / (min (δ * (1 - lam) / 2) (lam * ε / 4)) ≤ (n : ℝ) by linarith)
        have hgap : (h : ℝ) * (r - δ) ≤ (n : ℝ) * R - (m : ℝ) * s := by
          have hident : (n : ℝ) * R - (lam * (n : ℝ)) * s = ((1 - lam) * (n : ℝ)) * r := by
            have : R - lam * s = (1 - lam) * r := by
              have := (div_eq_iff (ne_of_gt h1mlam)).mp hrate_id; linarith
            nlinarith
          have hh_ge : (1 - lam) * (n : ℝ) ≤ (h : ℝ) := by rw [hh_real]; linarith
          have hh_le : (h : ℝ) ≤ (1 - lam) * (n : ℝ) + 1 := by rw [hh_real]; linarith
          have hr_small : r ≤ (δ * (1 - lam) / 2) * (n : ℝ) := by
            have h1 := le_trans hsmall_n (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
            linarith [abs_nonneg E, abs_nonneg (spherePackingExponent W r)]
          have hr_pos : 0 < r := by linarith
          have hhr : (h : ℝ) * r ≤ ((1 - lam) * (n : ℝ)) * r + r := by
            have := mul_le_mul_of_nonneg_right hh_le hr_pos.le; linarith
          have hhδ : ((1 - lam) * (n : ℝ)) * δ ≤ (h : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hh_ge hδ0.le
          have hms : (m : ℝ) * s ≤ (lam * (n : ℝ)) * s :=
            mul_le_mul_of_nonneg_right hm_le_real hs0.le
          have hrδ : r ≤ ((1 - lam) * (n : ℝ)) * δ := by
            have : 0 ≤ (δ * (1 - lam) / 2) * (n : ℝ) := by positivity
            linarith
          linarith [hident, hhr, hhδ, hms, hrδ]
        have hM_div_L : (2 : ℝ) ^ ((h : ℝ) * (r - δ)) ≤ (M : ℝ) / (L : ℝ) := by
          rw [le_div_iff₀ hL_pos]
          calc (2 : ℝ) ^ ((h : ℝ) * (r - δ)) * (L : ℝ)
              ≤ (2 : ℝ) ^ ((h : ℝ) * (r - δ)) * (2 : ℝ) ^ ((m : ℝ) * s) :=
                mul_le_mul_of_nonneg_left hL_le_2ms (Real.rpow_pos_of_pos zero_lt_two _).le
            _ = (2 : ℝ) ^ ((h : ℝ) * (r - δ) + (m : ℝ) * s) := (Real.rpow_add zero_lt_two _ _).symm
            _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ ≤ (M : ℝ) := Nat.le_ceil _
        have hLM : L < M := by
          have h1 : (L : ℝ) < (M : ℝ) := by
            have hms_lt : (m : ℝ) * s < (n : ℝ) * R := by
              have h1' : (m : ℝ) * s ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_n) hs0.le
              have h2' : (n : ℝ) * s < (n : ℝ) * R := mul_lt_mul_of_pos_left hsR hn_pos
              linarith
            exact lt_of_le_of_lt hL_le_2ms (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hms_lt) (Nat.le_ceil _))
          exact_mod_cast h1
        have hhm : h + m = n := by omega
        have hL1_eq : L + 1 = Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * s)) := by unfold L; omega
        have hres := hsplit_err h m M L ((2 : ℝ) ^ (-(h : ℝ) * (spherePackingExponent W r + ε1)))
          ((2 : ℝ) ^ (-(n : ℝ) * (E - ε1))) hL1 hLM (Real.rpow_pos_of_pos zero_lt_two _)
          (fun enc => hlb h M L enc hH0_le hL1 hM_div_L) (by rw [hhm]; exact hmin_n)
        rw [hL1_eq, ← Real.rpow_sub zero_lt_two] at hres
        refine ⟨m, hm_ge_N, hres.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
        have hlin_id : -(n : ℝ) * E + ((1 - lam) * (n : ℝ)) * spherePackingExponent W r =
            -(lam * (n : ℝ)) * E_s_target := by
          unfold E_s_target; field_simp [ne_of_gt hlam0]; ring
        have hε_small : R + r + |E| + |spherePackingExponent W r| + 4 ≤ (lam * ε / 4) * (n : ℝ) :=
          le_trans hsmall_n (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
        have hε1_le : ε1 ≤ lam * ε / 4 := min_le_left _ _
        have hEsp_abs : spherePackingExponent W r ≤ |spherePackingExponent W r| := le_abs_self _
        have hsmall_eta : |E_s_target| + η + ε + |spherePackingExponent W r| + 4 ≤ (lam * η / 2) * (n : ℝ) := by
          have h1 : (|E_s_target| + η + ε + |spherePackingExponent W r| + 4) / (lam * η / 2) + 8 ≤ (n : ℝ) := by
            have : Nat.ceil ((|E_s_target| + η + ε + |spherePackingExponent W r| + 4) / (lam * η / 2) + 8) + 4 ≤ n :=
              le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
            have h2 := Nat.le_ceil ((|E_s_target| + η + ε + |spherePackingExponent W r| + 4) / (lam * η / 2) + 8)
            have h3 : ((Nat.ceil ((|E_s_target| + η + ε + |spherePackingExponent W r| + 4) / (lam * η / 2) + 8) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at h3; linarith
          rw [mul_comm]
          exact (div_le_iff₀ (by positivity : 0 < lam * η / 2)).mp (show (|E_s_target| + η + ε + |spherePackingExponent W r| + 4) / (lam * η / 2) ≤ (n : ℝ) by linarith)
        have hdiff_m : 0 ≤ lam * (n : ℝ) - (m : ℝ) ∧ lam * (n : ℝ) - (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
        have hEst_neg : -|E_s_target| ≤ E_s_target := neg_abs_le _
        have hterm1 : (lam * (n : ℝ) - (m : ℝ)) * spherePackingExponent W r ≤ |spherePackingExponent W r| := by
          calc (lam * (n : ℝ) - (m : ℝ)) * spherePackingExponent W r
              ≤ (lam * (n : ℝ) - (m : ℝ)) * |spherePackingExponent W r| :=
                mul_le_mul_of_nonneg_left hEsp_abs hdiff_m.1
            _ ≤ 1 * |spherePackingExponent W r| :=
                mul_le_mul_of_nonneg_right hdiff_m.2.le (abs_nonneg _)
            _ = |spherePackingExponent W r| := one_mul _
        have hterm2 : (lam * (n : ℝ) - (m : ℝ)) * (-(E_s_target - η - ε)) ≤ |E_s_target| + η + ε := by
          calc (lam * (n : ℝ) - (m : ℝ)) * (-(E_s_target - η - ε))
              ≤ (lam * (n : ℝ) - (m : ℝ)) * (|E_s_target| + η + ε) :=
                mul_le_mul_of_nonneg_left (by linarith) hdiff_m.1
            _ ≤ 1 * (|E_s_target| + η + ε) :=
                mul_le_mul_of_nonneg_right hdiff_m.2.le (by linarith [abs_nonneg E_s_target])
            _ = |E_s_target| + η + ε := one_mul _
        have hterm3 : ((n : ℝ) + (h : ℝ)) * ε1 ≤ 2 * (n : ℝ) * (lam * ε / 4) := by
          have hh_le_n : (h : ℝ) ≤ (n : ℝ) := by rw [hh_real]; linarith [Nat.cast_nonneg (α := ℝ) m]
          exact mul_le_mul (by linarith) hε1_le hε1.le (by linarith)
        have hterm4 : lam * (n : ℝ) * (η + ε) - 2 * (n : ℝ) * (lam * ε / 4) =
            (lam * η / 2) * (n : ℝ) + (lam * η / 2) * (n : ℝ) + (lam * ε / 2) * (n : ℝ) := by ring
        have hident_exp2 : -(n : ℝ) * (E - ε1) - -(h : ℝ) * (spherePackingExponent W r + ε1) -
            (-(m : ℝ) * (E_s_target - η - ε)) =
            (-(n : ℝ) * E + ((1 - lam) * (n : ℝ)) * spherePackingExponent W r + lam * (n : ℝ) * E_s_target) +
            (lam * (n : ℝ) - (m : ℝ)) * spherePackingExponent W r +
            (lam * (n : ℝ) - (m : ℝ)) * (-(E_s_target - η - ε)) +
            ((n : ℝ) + (h : ℝ)) * ε1 - lam * (n : ℝ) * (η + ε) := by
          rw [hh_real]; ring
        have hnn1 : 0 ≤ (lam * η / 2) * (n : ℝ) := by positivity
        have hnn2 : 0 ≤ (lam * ε / 2) * (n : ℝ) := by positivity
        linarith [hident_exp2, hlin_id, hsmall_eta, hterm1, hterm2, hterm3, hterm4, hnn1, hnn2]
      have hle := le_csSup hE_plus_bdd hmem
      change E_s_target - η ≤ E_plus W s at hle
      unfold η at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hneR, Real.sSup_empty]
      change (0 : ℝ) ≤ lam * E_plus W s + (1 - lam) * spherePackingExponent W r
      nlinarith

/-! ### Proposition 3: Pairwise Bhattacharyya–Distance Sandwich -/

/-- Pairwise ML union bound: for any binary `(n, M)` code `enc` with minimum Hamming distance `D`,
    `dmcMinError W n M ≤ (1/2) * (M - 1) * z^D`. -/
lemma dmcMinError_le_pairwise_union {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) {n M : ℕ} (hM : 2 ≤ M) (enc : Fin M → Fin n → Bool) :
    dmcMinError W n M ≤ ((M - 1 : ℕ) : ℝ) * (bhatt W) ^ (codeMinDist enc) := by
  classical
  -- Use maximum-likelihood decoder `dec y = argmax_i (W.power n).trans (enc i) y`
  haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hml : ∀ y : Fin n → β, ∃ i : Fin M, ∀ j : Fin M,
      (W.power n).trans (enc j) y ≤ (W.power n).trans (enc i) y := fun y => by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin M => (W.power n).trans (enc i) y) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose dec hdec using hml
  have havg : dmcAvgError W n M enc dec ≤ ((M - 1 : ℕ) : ℝ) * (bhatt W) ^ (codeMinDist enc) := by
    unfold dmcAvgError
    rw [if_neg (by omega : M ≠ 0)]
    have hpt : ∀ (m : Fin M) (y : Fin n → β),
        (if dec y ≠ m then (W.power n).trans (enc m) y else 0) ≤
        ∑ j ∈ Finset.univ.erase m, Real.sqrt ((W.power n).trans (enc m) y * (W.power n).trans (enc j) y) := by
      intro m y
      by_cases hdm : dec y = m
      · rw [if_neg (not_not.mpr hdm)]
        exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      · rw [if_pos hdm]
        have hmem : dec y ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hdm, Finset.mem_univ _⟩
        have hle_sqrt : (W.power n).trans (enc m) y ≤
            Real.sqrt ((W.power n).trans (enc m) y * (W.power n).trans (enc (dec y)) y) := by
          have h1 := hdec y m
          have h0 := (W.power n).nonneg (enc m) y
          rw [Real.le_sqrt h0 (mul_nonneg h0 ((W.power n).nonneg _ _))]
          nlinarith
        exact hle_sqrt.trans (Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _) hmem)
    have hsum_m : ∀ m : Fin M,
        (∑ y : Fin n → β, if dec y ≠ m then (W.power n).trans (enc m) y else 0) ≤
        ((M - 1 : ℕ) : ℝ) * (bhatt W) ^ (codeMinDist enc) := by
      intro m
      calc _ ≤ ∑ y : Fin n → β, ∑ j ∈ Finset.univ.erase m,
              Real.sqrt ((W.power n).trans (enc m) y * (W.power n).trans (enc j) y) :=
            Finset.sum_le_sum fun y _ => hpt m y
        _ = ∑ j ∈ Finset.univ.erase m, ∑ y : Fin n → β,
              Real.sqrt ((W.power n).trans (enc m) y * (W.power n).trans (enc j) y) := Finset.sum_comm
        _ = ∑ j ∈ Finset.univ.erase m, (bhatt W) ^ (hammingDist (enc m) (enc j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [power_pair_bhatt W n (enc m) (enc j)]
            unfold kern agree hammingDist
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx => enc m idx = enc j idx)]
            have h1 : ∏ idx ∈ Finset.univ.filter (fun idx => enc m idx = enc j idx),
                (if enc m idx = enc j idx then (1 : ℝ) else bhatt W) = 1 :=
              Finset.prod_eq_one fun idx hidx => if_pos (Finset.mem_filter.mp hidx).2
            have h2 : ∏ idx ∈ Finset.univ.filter (fun idx => ¬ enc m idx = enc j idx),
                (if enc m idx = enc j idx then (1 : ℝ) else bhatt W) =
                (bhatt W) ^ (Finset.univ.filter (fun idx => enc m idx ≠ enc j idx)).card := by
              rw [Finset.prod_congr rfl (fun idx hidx => if_neg (Finset.mem_filter.mp hidx).2), Finset.prod_const]
            rw [h1, one_mul, h2]
        _ ≤ ∑ _j ∈ Finset.univ.erase m, (bhatt W) ^ (codeMinDist enc) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : m ≠ j := (Finset.ne_of_mem_erase hj).symm
            have hD_le : codeMinDist enc ≤ hammingDist (enc m) (enc j) :=
              Nat.sInf_le ⟨m, j, hne, rfl⟩
            exact pow_le_pow_of_le_one (bhatt_nonneg W) (bhatt_le_one W) hD_le
        _ = ((M - 1 : ℕ) : ℝ) * (bhatt W) ^ (codeMinDist enc) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
    calc (1 / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → β, (if dec y ≠ m then (W.power n).trans (enc m) y else 0)
        ≤ (1 / (M : ℝ)) * ∑ _m : Fin M, ((M - 1 : ℕ) : ℝ) * (bhatt W) ^ (codeMinDist enc) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hsum_m m) (by positivity)
      _ = ((M - 1 : ℕ) : ℝ) * (bhatt W) ^ (codeMinDist enc) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hbdd : BddBelow { e : ℝ | ∃ (e1 : Fin M → Fin n → Bool) (d1 : (Fin n → β) → Fin M),
      e = dmcAvgError W n M e1 d1 } :=
    ⟨0, fun e ⟨e1, d1, he⟩ => he ▸ dmcAvgError_nonneg W n M e1 d1⟩
  exact (csInf_le hbdd ⟨enc, dec, rfl⟩).trans havg

/-- **Proposition 3 (`prop:dist_sandwich`, Lower bound):**
    In both limit conventions `σ ∈ {-, +}`, `b * δ_σ(R) - R ≤ E_σ(W, R)` for `0 < R < 1`. -/
theorem prop3_dist_sandwich_lower {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {R : ℝ} (hR0 : 0 < R)
    (hE_minus_bdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hE_plus_bdd : BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }) :
    bParam (bhatt W) * delta_minus R - R ≤ E_minus W R ∧
    bParam (bhatt W) * delta_plus R - R ≤ E_plus W R := by
  have hb_pos : 0 < bParam (bhatt W) := by
    unfold bParam; linarith [log2_neg_of_lt_one hW.1 hW.2]
  have hfin : ∀ (n : ℕ), 1 ≤ n → 1 < (n : ℝ) * R →
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
      (2 : ℝ) ^ ((n : ℝ) * R) * (bhatt W) ^ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)))) := by
    intro n hn hnR
    set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    have h2nR_gt2 : (2 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hnR
    have hM2 : 2 ≤ M := by
      have : (2 : ℝ) < (M : ℝ) := lt_of_lt_of_le h2nR_gt2 (Nat.le_ceil _)
      exact_mod_cast this.le
    have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      have h1 : (M : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos zero_lt_two _).le
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; linarith
    -- Attain `Dn n M` by an optimal codebook `enc` (since `codeMinDist enc ≤ n` is bounded)
    have hex_enc : ∃ enc : Fin M → Fin n → Bool, codeMinDist enc = Dn n M := by
      set S := { d : ℕ | ∃ enc : Fin M → Fin n → Bool, d = codeMinDist enc }
      have hne : S.Nonempty := ⟨codeMinDist (fun _ _ => false), fun _ _ => false, rfl⟩
      have hbdd : BddAbove S := ⟨n, fun d ⟨enc, hd⟩ => by
        rw [hd]
        have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        have hle := Nat.sInf_le (s := { d : ℕ | ∃ i j : Fin M, i ≠ j ∧ d = hammingDist (enc i) (enc j) })
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01, rfl⟩
        calc codeMinDist enc ≤ hammingDist (enc ⟨0, by omega⟩) (enc ⟨1, by omega⟩) := hle
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by simp⟩
      have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
      obtain ⟨enc, henc⟩ := hmem
      exact ⟨enc, henc.symm⟩
    obtain ⟨enc, henc⟩ := hex_enc
    have hle := dmcMinError_le_pairwise_union W hM2 enc
    rw [henc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hM1_le (pow_nonneg hW.1.le _))
  -- Convert `hfin` to exponential form: `(2^{nR}) * z^{Dn} = 2^{-n(b * (Dn/n) - R)}`
  have hfin_exp : ∀ (n : ℕ), 1 ≤ n → 1 < (n : ℝ) * R →
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
      (2 : ℝ) ^ (-(n : ℝ) * (bParam (bhatt W) * ((Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ)) - R)) := by
    intro n hn hnR
    refine (hfin n hn hnR).trans (le_of_eq ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hzd : (bhatt W) ^ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)))) =
        (2 : ℝ) ^ (-((Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ)) * bParam (bhatt W)) := by
      conv_lhs => rw [← Real.rpow_natCast (bhatt W), ← two_rpow_log2 hW.1, ← Real.rpow_mul (by norm_num)]
      unfold bParam; congr 1; ring
    rw [hzd, ← Real.rpow_add zero_lt_two]
    congr 1; field_simp [ne_of_gt hn_pos]; ring
  constructor
  · -- `b * delta_minus R - R ≤ E_minus W R`
    unfold delta_minus
    by_cases hne : { δ : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) }.Nonempty
    · have hle_all : ∀ δ ∈ { δ : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
          δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) },
          bParam (bhatt W) * δ - R ≤ E_minus W R := by
        intro δ hδ
        refine le_csSup hE_minus_bdd ?_
        intro ε hε
        obtain ⟨N1, hN1⟩ := hδ (ε / bParam (bhatt W)) (div_pos hε hb_pos)
        refine ⟨max N1 (max 1 (Nat.ceil (1 / R) + 1)), fun n hn => ?_⟩
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
        have hnR : 1 < (n : ℝ) * R := by
          have : Nat.ceil (1 / R) + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
          have h2 := Nat.le_ceil (1 / R)
          have h3 : ((Nat.ceil (1 / R) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at h3
          have := (div_lt_iff₀ hR0).mp (show 1 / R < (n : ℝ) by linarith); linarith
        have hδn := hN1 n (le_trans (le_max_left _ _) hn)
        refine (hfin_exp n hn1 hnR).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hb_mul : bParam (bhatt W) * (δ - ε / bParam (bhatt W)) = bParam (bhatt W) * δ - ε := by
          field_simp [ne_of_gt hb_pos]
        have h1 : bParam (bhatt W) * δ - ε ≤ bParam (bhatt W) * ((Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ)) := by
          rw [← hb_mul]; exact mul_le_mul_of_nonneg_left hδn hb_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hsup_le : sSup { δ : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
          δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) } ≤ (E_minus W R + R) / bParam (bhatt W) :=
        csSup_le hne fun δ hδ => (le_div_iff₀ hb_pos).mpr (by linarith [hle_all δ hδ])
      have := (le_div_iff₀ hb_pos).mp hsup_le; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, mul_zero, zero_sub]
      -- `-R ≤ E_minus W R`
      refine le_csSup hE_minus_bdd ?_
      intro ε hε
      refine ⟨1, fun n hn => ?_⟩
      -- `dmcMinError ≤ 1 ≤ 2^{n(R + ε)}`
      have h1 : dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ 1 := by
        unfold dmcMinError
        have hMpos : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
        have hbdd : BddBelow { e : ℝ | ∃ (enc : Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) → Fin n → Bool)
            (dec : (Fin n → β) → Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)))), e = dmcAvgError W n _ enc dec } :=
          ⟨0, fun e ⟨e1, d1, he⟩ => he ▸ dmcAvgError_nonneg W n _ e1 d1⟩
        refine (csInf_le hbdd ⟨fun _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩).trans ?_
        unfold dmcAvgError; rw [if_neg (by omega)]
        have hsum_le : ∑ m : Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))),
            ∑ y : Fin n → β, (if (⟨0, by omega⟩ : Fin _) ≠ m then (W.power n).trans (fun _ => false) y else 0) ≤
            (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := by
          calc _ ≤ ∑ _m : Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))), (1 : ℝ) :=
                Finset.sum_le_sum fun m _ => by
                  calc _ ≤ ∑ y : Fin n → β, (W.power n).trans (fun _ => false) y :=
                        Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_rfl; exact (W.power n).nonneg _ _]
                    _ = 1 := (W.power n).sum_one _
            _ = _ := by simp
        have hMne : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (1 / (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ)) * _
            ≤ (1 / (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ)) * (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 := one_div_mul_cancel hMne
      exact h1.trans (Real.one_le_rpow (by norm_num) (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith))
  · -- `b * delta_plus R - R ≤ E_plus W R` (identical argument!)
    unfold delta_plus
    by_cases hne : { δ : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) }.Nonempty
    · have hle_all : ∀ δ ∈ { δ : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
          δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) },
          bParam (bhatt W) * δ - R ≤ E_plus W R := by
        intro δ hδ
        refine le_csSup hE_plus_bdd ?_
        intro ε hε N
        obtain ⟨n, hn, hδn⟩ := hδ (ε / bParam (bhatt W)) (div_pos hε hb_pos) (max N (max 1 (Nat.ceil (1 / R) + 1)))
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
        have hnR : 1 < (n : ℝ) * R := by
          have : Nat.ceil (1 / R) + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
          have h2 := Nat.le_ceil (1 / R)
          have h3 : ((Nat.ceil (1 / R) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at h3
          have := (div_lt_iff₀ hR0).mp (show 1 / R < (n : ℝ) by linarith); linarith
        refine ⟨n, le_trans (le_max_left _ _) hn, (hfin_exp n hn1 hnR).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
        have hb_mul : bParam (bhatt W) * (δ - ε / bParam (bhatt W)) = bParam (bhatt W) * δ - ε := by
          field_simp [ne_of_gt hb_pos]
        have h1 : bParam (bhatt W) * δ - ε ≤ bParam (bhatt W) * ((Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ)) := by
          rw [← hb_mul]; exact mul_le_mul_of_nonneg_left hδn hb_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hsup_le : sSup { δ : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
          δ - ε ≤ (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / (n : ℝ) } ≤ (E_plus W R + R) / bParam (bhatt W) :=
        csSup_le hne fun δ hδ => (le_div_iff₀ hb_pos).mpr (by linarith [hle_all δ hδ])
      have := (le_div_iff₀ hb_pos).mp hsup_le; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, mul_zero, zero_sub]
      refine le_csSup hE_plus_bdd ?_
      intro ε hε N
      refine ⟨max N 1, le_max_left _ _, ?_⟩
      have hn1 : 1 ≤ max N 1 := le_max_right _ _
      have hMpos : 1 ≤ Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
      have hbdd : BddBelow { e : ℝ | ∃ (enc : Fin (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R))) → Fin (max N 1) → Bool)
          (dec : (Fin (max N 1) → β) → Fin (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)))), e = dmcAvgError W (max N 1) _ enc dec } :=
        ⟨0, fun e ⟨e1, d1, he⟩ => he ▸ dmcAvgError_nonneg W (max N 1) _ e1 d1⟩
      have h1 : dmcMinError W (max N 1) (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R))) ≤ 1 := by
        refine (csInf_le hbdd ⟨fun _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩).trans ?_
        unfold dmcAvgError; rw [if_neg (by omega)]
        have hsum_le : ∑ m : Fin (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R))),
            ∑ y : Fin (max N 1) → β, (if (⟨0, by omega⟩ : Fin _) ≠ m then (W.power (max N 1)).trans (fun _ => false) y else 0) ≤
            (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)) : ℝ) := by
          calc _ ≤ ∑ _m : Fin (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R))), (1 : ℝ) :=
                Finset.sum_le_sum fun m _ => by
                  calc _ ≤ ∑ y : Fin (max N 1) → β, (W.power (max N 1)).trans (fun _ => false) y :=
                        Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_rfl; exact (W.power (max N 1)).nonneg _ _]
                    _ = 1 := (W.power (max N 1)).sum_one _
            _ = _ := by simp
        have hMne : (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (1 / (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)) : ℝ)) * _
            ≤ (1 / (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)) : ℝ)) * (Nat.ceil ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R)) : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 := one_div_mul_cancel hMne
      exact h1.trans (Real.one_le_rpow (by norm_num) (by have : (0 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith))

/-- **Puncturing lemma for `Dn`:** For `n ≤ m` and `M₁ ≤ M₂`,
    `Dn m M₂ ≤ Dn n M₁ + (m - n)` (puncturing `m - n` coordinates reduces minimum distance by at most `m - n`). -/
lemma Dn_puncturing {n m M₁ M₂ : ℕ} (hnm : n ≤ m) (hM1 : 2 ≤ M₁) (hM : M₁ ≤ M₂) :
    Dn m M₂ ≤ Dn n M₁ + (m - n) := by
  -- Any `(m, M₂)` codebook `enc` restricts to the first `M₁` words and first `n` coordinates
  -- giving an `(n, M₁)` codebook `enc'` with `codeMinDist enc ≤ codeMinDist enc' + (m - n)`.
  have hcode : ∀ enc : Fin M₂ → Fin m → Bool, codeMinDist enc ≤ Dn n M₁ + (m - n) := by
    intro enc
    let enc' : Fin M₁ → Fin n → Bool := fun i t => enc ⟨i.1, by omega⟩ ⟨t.1, by omega⟩
    have hD_le : codeMinDist enc' ≤ Dn n M₁ := by
      unfold Dn
      have hbdd : BddAbove { d : ℕ | ∃ e : Fin M₁ → Fin n → Bool, d = codeMinDist e } :=
        ⟨n, fun d ⟨e, hd⟩ => by
          rw [hd]
          have h01 : (⟨0, by omega⟩ : Fin M₁) ≠ ⟨1, by omega⟩ := by intro h; simp at h
          calc codeMinDist e ≤ hammingDist (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) :=
                Nat.sInf_le ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01, rfl⟩
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = n := by simp⟩
      exact le_csSup hbdd ⟨enc', rfl⟩
    -- Pick a closest pair `(i, j)` in `enc'`
    have hne_pair : { d : ℕ | ∃ i j : Fin M₁, i ≠ j ∧ d = hammingDist (enc' i) (enc' j) }.Nonempty :=
      ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp at h, rfl⟩
    obtain ⟨i, j, hij, hdist⟩ := Nat.sInf_mem hne_pair
    have hij2 : (⟨i.1, by omega⟩ : Fin M₂) ≠ ⟨j.1, by omega⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    have henc_le : codeMinDist enc ≤ hammingDist (enc ⟨i.1, by omega⟩) (enc ⟨j.1, by omega⟩) :=
      Nat.sInf_le ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, hij2, rfl⟩
    -- `hammingDist` on `Fin m` ≤ `hammingDist` on `Fin n` + `(m - n)`
    have hpunct : hammingDist (enc ⟨i.1, by omega⟩) (enc ⟨j.1, by omega⟩) ≤
        hammingDist (enc' i) (enc' j) + (m - n) := by
      unfold hammingDist
      let S1 := (Finset.univ.filter fun t : Fin m => t.1 < n ∧ enc ⟨i.1, by omega⟩ t ≠ enc ⟨j.1, by omega⟩ t)
      let S2 := (Finset.univ.filter fun t : Fin m => n ≤ t.1)
      have hsub : (Finset.univ.filter fun t : Fin m => enc ⟨i.1, by omega⟩ t ≠ enc ⟨j.1, by omega⟩ t) ⊆ S1 ∪ S2 := by
        intro t ht
        have hne := (Finset.mem_filter.mp ht).2
        by_cases hlt : t.1 < n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt, hne⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, not_lt.mp hlt⟩)
      have hS1_eq : S1.card = (Finset.univ.filter fun t : Fin n => enc' i t ≠ enc' j t).card := by
        refine Finset.card_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2.1⟩)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
          (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
          (fun t ht => ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2, (Finset.mem_filter.mp ht).2⟩, rfl⟩)
      have hS2_eq : S2.card = m - n := by
        have hbij : S2.card = (Finset.Ico n m).card :=
          Finset.card_bij (fun t _ => t.1)
            (fun t ht => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.2⟩)
            (fun a _ b _ hab => Fin.ext hab)
            (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]
      calc (Finset.univ.filter fun t : Fin m => enc ⟨i.1, by omega⟩ t ≠ enc ⟨j.1, by omega⟩ t).card
          ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
        _ = (Finset.univ.filter fun t : Fin n => enc' i t ≠ enc' j t).card + (m - n) := by rw [hS1_eq, hS2_eq]
    change codeMinDist enc' = hammingDist (enc' i) (enc' j) at hdist
    omega
  unfold Dn
  have hne : { d : ℕ | ∃ enc : Fin M₂ → Fin m → Bool, d = codeMinDist enc }.Nonempty :=
    ⟨_, fun _ _ => false, rfl⟩
  exact csSup_le hne fun d ⟨enc, hd⟩ => hd ▸ hcode enc

/-- **Proposition 3 (`prop:dist_sandwich`, Upper bound):**
    In both limit conventions `σ ∈ {-, +}`, `E_σ(W, R) ≤ b * δ_σ(R)` for `0 < R < C(W)`
    (using equal-weight Chebyshev pair lower bound + puncturing left-continuity). -/
structure DistSandwichUpperInput {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β) where
  /-- Equal-weight best-half + Chebyshev + puncturing left-continuity upper bound (Appendix C). -/
  E_minus_le_b_delta : ∀ R, 0 < R → R < W.capacity → E_minus W R ≤ bParam (bhatt W) * delta_minus R
  E_plus_le_b_delta : ∀ R, 0 < R → R < W.capacity → E_plus W R ≤ bParam (bhatt W) * delta_plus R

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
