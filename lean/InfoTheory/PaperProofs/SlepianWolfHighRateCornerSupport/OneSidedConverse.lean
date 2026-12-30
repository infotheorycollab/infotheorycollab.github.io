import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.CitedInputs

/-!
# Theorem 1(a): Universal Concave-Envelope Converse and Self-Contained Binary Converse

Formalizes:
- `ccMinError_mono`: monotonicity of `ccMinError W n Q M` in `M` (dropping worst codewords).
- `siMinError_ge_typeClass_ccMinError`: type-class bin extraction lower bound
  `P_e^SI(P, n, M₁) ≥ (1/2) P_X^n(T_n(Q_n)) P_{e,cc}*(P_{Y|X}, n, Q_n, M_min)`.
- `zeroRateCCConverse_of_card_two`: unconditional self-contained Plotkin–Chebyshev proof
  of `ZeroRateCCConverse W Q` whenever `|X| = 2` (also certifying non-vacuity of `ZeroRateCCConverse`).
- `thm1a_general_si`, `thm1a_general_sw`: Theorem 1(a) for general alphabets conditional on
  `ZeroRateCCConverse`.
- `thm1a_binary_si`, `thm1a_binary_sw`: Theorem 1(a) unconditionally for binary alphabets (`|X| = 2`).
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Monotonicity of `ccMinError` and type-class bin extraction -/

lemma dmcAvgError_nonneg [DecidableEq Y] (W : DMC X Y) (n M : ℕ)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M) :
    0 ≤ dmcAvgError W n M enc dec := by
  unfold dmcAvgError
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun y _ => ?_)
    split_ifs
    · exact (W.power n).nonneg _ _
    · exact le_rfl

lemma ccMinError_bddBelow [DecidableEq X] [DecidableEq Y]
    (W : DMC X Y) (n : ℕ) (Q : ProbDist X) (M : ℕ) :
    BddBelow { e : ℝ | ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
      (∀ m : Fin M, ∀ x : X, (typeCount (enc m) x : ℝ) = (n : ℝ) * Q.pmf x) ∧
      e = dmcAvgError W n M enc dec } := by
  refine ⟨0, ?_⟩
  rintro e ⟨enc, dec, _, rfl⟩
  exact dmcAvgError_nonneg W n M enc dec

/-- Helper: given `M ≤ M'` and `err : Fin M' → ℝ`, there exists an injective map `ι : Fin M → Fin M'`
    whose average `err` is at most the overall average on `Fin M'`. -/
lemma exists_subcode_avg_le {M M' : ℕ} (hM : 0 < M) (hle : M ≤ M') (err : Fin M' → ℝ) :
    ∃ ι : Fin M → Fin M', Function.Injective ι ∧
      (∑ m : Fin M, err (ι m)) / (M : ℝ) ≤ (∑ m : Fin M', err m) / (M' : ℝ) := by
  -- Induction on `d = M' - M`: dropping the maximum-error codeword does not increase the average!
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  revert err
  induction d with
  | zero =>
    intro err
    refine ⟨id, Function.injective_id, le_rfl⟩
  | succ k ih =>
    intro err
    -- Find `m_max : Fin (M + k + 1)` maximizing `err`
    have hne : (Finset.univ : Finset (Fin (M + k + 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨m_max, _, hm_max⟩ := Finset.exists_max_image Finset.univ err hne
    -- Equivalence `Fin (M + k) ≃ {m : Fin (M + k + 1) // m ≠ m_max}` via `m_max.succAbove`
    let g : Fin (M + k) → Fin (M + k + 1) := m_max.succAbove
    have hg_inj : Function.Injective g := Fin.succAbove_right_injective
    have hsum_split : ∑ m : Fin (M + k + 1), err m = err m_max + ∑ j : Fin (M + k), err (g j) := by
      exact Fin.sum_univ_succAbove err m_max
    have hmax_ge_avg : (∑ j : Fin (M + k), err (g j)) / ((M + k : ℕ) : ℝ) ≤ err m_max := by
      have hpos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hpos]
      calc ∑ j : Fin (M + k), err (g j)
          ≤ ∑ _j : Fin (M + k), err m_max := Finset.sum_le_sum fun j _ => hm_max (g j) (Finset.mem_univ _)
        _ = ((M + k : ℕ) : ℝ) * err m_max := by simp
        _ = err m_max * ((M + k : ℕ) : ℝ) := mul_comm _ _
    have hstep : (∑ j : Fin (M + k), err (g j)) / ((M + k : ℕ) : ℝ) ≤
        (∑ m : Fin (M + k + 1), err m) / ((M + k + 1 : ℕ) : ℝ) := by
      have hp1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp2 : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hsum_split, div_le_div_iff₀ hp1 hp2]
      have hcast : ((M + k + 1 : ℕ) : ℝ) = ((M + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hmul := (div_le_iff₀ hp1).mp hmax_ge_avg
      nlinarith
    obtain ⟨ι', hι'_inj, hι'_le⟩ := ih (Nat.le_add_right M k) (fun j => err (g j))
    exact ⟨g ∘ ι', hg_inj.comp hι'_inj, le_trans hι'_le hstep⟩

/-- **Monotonicity of `ccMinError` in `M`:** dropping worst codewords shows
    `P_{e,cc}*(W, n, Q, M) ≤ P_{e,cc}*(W, n, Q, M')` whenever `0 < M ≤ M'`. -/
theorem ccMinError_mono [DecidableEq X] [DecidableEq Y]
    (W : DMC X Y) (n : ℕ) (Q : ProbDist X) {M M' : ℕ} (hM : 0 < M) (hle : M ≤ M')
    (hne : ∃ x : Fin n → X, ∀ a : X, (typeCount x a : ℝ) = (n : ℝ) * Q.pmf a) :
    ccMinError W n Q M ≤ ccMinError W n Q M' := by
  have hM' : 0 < M' := by omega
  rcases hne with ⟨x₀, hx₀⟩
  have hS'_ne : ({ e : ℝ | ∃ (enc : Fin M' → Fin n → X) (dec : (Fin n → Y) → Fin M'),
      (∀ m : Fin M', ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * Q.pmf a) ∧
      e = dmcAvgError W n M' enc dec }).Nonempty :=
    ⟨dmcAvgError W n M' (fun _ => x₀) (fun _ => ⟨0, hM'⟩),
      ⟨fun _ => x₀, fun _ => ⟨0, hM'⟩, fun _ => hx₀, rfl⟩⟩
  unfold ccMinError
  refine le_csInf hS'_ne ?_
  rintro e ⟨enc, dec, htype, rfl⟩
  let err : Fin M' → ℝ := fun m =>
    ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0
  obtain ⟨ι, hι_inj, hι_avg⟩ := exists_subcode_avg_le hM hle err
  -- Define decoder `dec' : (Fin n → Y) → Fin M` mapping `y` to `m` if `dec y = ι m`, else `0`.
  let dec' : (Fin n → Y) → Fin M := fun y =>
    if h : ∃ m : Fin M, ι m = dec y then Classical.choose h else ⟨0, hM⟩
  have hdec'_le : ∀ m : Fin M,
      (∑ y : Fin n → Y, if dec' y ≠ m then (W.power n).trans (enc (ι m)) y else 0) ≤ err (ι m) := by
    intro m
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hhit : dec y = ι m
    · have hex : ∃ m' : Fin M, ι m' = dec y := ⟨m, hhit.symm⟩
      have hchoose : dec' y = m := by
        dsimp only [dec']; rw [dif_pos hex]
        exact hι_inj ((Classical.choose_spec hex).trans hhit)
      simp [hchoose, hhit]
    · simp only [hhit, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases h2 : dec' y ≠ m
      · simp [h2]
      · simp only [h2, ↓reduceIte]; exact (W.power n).nonneg _ _
  have hmem : dmcAvgError W n M (enc ∘ ι) dec' ∈
      { e : ℝ | ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
        (∀ m : Fin M, ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * Q.pmf a) ∧
        e = dmcAvgError W n M enc dec } :=
    ⟨enc ∘ ι, dec', fun m => htype (ι m), rfl⟩
  refine le_trans (csInf_le (ccMinError_bddBelow W n Q M) hmem) ?_
  unfold dmcAvgError
  simp only [Nat.ne_of_gt hM, Nat.ne_of_gt hM', ↓reduceIte]
  rw [one_div_mul_eq_div, one_div_mul_eq_div]
  refine le_trans ?_ hι_avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hdec'_le m) (by positivity)

/-- **Type-class bin extraction lower bound:**
    If `2 * M₁ * (Mmin - 1) ≤ |T_n(Q_n)|`, then
    `P_e^SI(P, n, M₁) ≥ (1/2) · P_X^n(T_n(Q_n)) · P_{e,cc}*(P_{Y|X}, n, Q_n, Mmin)`. -/
theorem siMinError_ge_typeClass_ccMinError [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    {n : ℕ} (hn : 0 < n) {Q_n : ProbDist X} (hQn : Q_n ∈ typesSet X hn)
    {M₁ Mmin : ℕ} (hM₁ : 0 < M₁) (hMmin : 1 ≤ Mmin)
    (hsize : 2 * M₁ * (Mmin - 1) ≤ (typeClass hn Q_n).card) :
    (1 / 2 : ℝ) * (∑ x ∈ typeClass hn Q_n, ∏ i : Fin n, P.fst.pmf (x i)) *
      ccMinError (condChannelYgivenX P hpos) n Q_n Mmin ≤ siMinError P n M₁ := by
  set T := typeClass hn Q_n
  set W := condChannelYgivenX P hpos
  have hTne' : T.Nonempty := by
    rw [typesSet, Finset.mem_image] at hQn
    rcases hQn with ⟨x₀, _, rfl⟩
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  -- Every `x ∈ T` has the exact same `P_X^n(x)`!
  obtain ⟨x₀, hx₀T⟩ := hTne'
  have hTne : T.Nonempty := ⟨x₀, hx₀T⟩
  have hpx_eq : ∀ x ∈ T, (∏ i : Fin n, P.fst.pmf (x i)) = ∏ i : Fin n, P.fst.pmf (x₀ i) := by
    intro x hx
    have hx_type : empiricalType hn x = Q_n := (Finset.mem_filter.mp hx).2
    have hx₀_type : empiricalType hn x₀ = Q_n := (Finset.mem_filter.mp hx₀T).2
    have h1 := iidDist_pmf_eq_type hn x P.fst (fun a h => absurd h (probDist_fst_pos P hpos a).ne')
    have h2 := iidDist_pmf_eq_type hn x₀ P.fst (fun a h => absurd h (probDist_fst_pos P hpos a).ne')
    -- `iidDist_pmf_eq_type` gives `∏ i, P.fst.pmf (x i) = 2^(-n (H + D))` depending only on `empiricalType`
    rw [hx_type] at h1; rw [hx₀_type] at h2
    exact h1.trans h2.symm
  have hpx₀_pos : 0 < ∏ i : Fin n, P.fst.pmf (x₀ i) :=
    Finset.prod_pos fun i _ => probDist_fst_pos P hpos (x₀ i)
  have hPT_eq : ∑ x ∈ T, ∏ i : Fin n, P.fst.pmf (x i) =
      (T.card : ℝ) * (∏ i : Fin n, P.fst.pmf (x₀ i)) := by
    rw [Finset.sum_congr rfl hpx_eq, Finset.sum_const, nsmul_eq_mul]
  have hne_type : ∃ x : Fin n → X, ∀ a : X, (typeCount x a : ℝ) = (n : ℝ) * Q_n.pmf a := by
    refine ⟨x₀, fun a => ?_⟩
    have hx₀_type : empiricalType hn x₀ = Q_n := (Finset.mem_filter.mp hx₀T).2
    have hpmf := congrArg (fun D : ProbDist X => D.pmf a) hx₀_type
    change (typeCount x₀ a : ℝ) / (n : ℝ) = Q_n.pmf a at hpmf
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← hpmf]; field_simp [hn_ne]
  have hne_si : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin M₁)
      (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)), e = siCodeError P n M₁ f dec }).Nonempty :=
    ⟨siCodeError P n M₁ (fun _ => ⟨0, hM₁⟩) (fun _ _ => Classical.arbitrary X), ⟨_, _, rfl⟩⟩
  unfold siMinError
  refine le_csInf hne_si ?_
  rintro e ⟨f, dec, rfl⟩
  let chanErr : (Fin n → X) → ℝ := fun x =>
    ∑ y : Fin n → Y, if dec (f x, y) ≠ x then (W.power n).trans x y else 0
  have hchanErr_nn : ∀ x ∈ T, 0 ≤ chanErr x := fun x _ =>
    Finset.sum_nonneg fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl
  -- `siCodeError ≥ (∏ P_X(x₀)) * ∑_{x ∈ T} chanErr x`
  have hsi_ge : (∏ i : Fin n, P.fst.pmf (x₀ i)) * (∑ x ∈ T, chanErr x) ≤ siCodeError P n M₁ f dec := by
    unfold siCodeError
    rw [Finset.mul_sum]
    calc ∑ x ∈ T, (∏ i : Fin n, P.fst.pmf (x₀ i)) * chanErr x
        = ∑ x ∈ T, ∑ y : Fin n → Y,
            if dec (f x, y) ≠ x then ∏ i : Fin n, P.pmf (x i, y i) else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← hpx_eq x hx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs
          · change (∏ i : Fin n, P.fst.pmf (x i)) *
              (∏ i : Fin n, P.pmf (x i, y i) / P.fst.pmf (x i)) = ∏ i : Fin n, P.pmf (x i, y i)
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ =>
              mul_div_cancel₀ _ (probDist_fst_pos P hpos (x i)).ne'
          · simp
      _ ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y,
            if dec (f x, y) ≠ x then ∏ i : Fin n, P.pmf (x i, y i) else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => by
            split_ifs; exact Finset.prod_nonneg fun i _ => P.nonneg _; exact le_rfl
  -- Extract large good bin `B ⊆ T`
  obtain ⟨iStar, hBcard, hBerr⟩ := exists_large_good_bin T M₁ Mmin hTne hMmin f chanErr hchanErr_nn hsize
  set B := T.filter (fun x => f x = iStar)
  have hBpos : 0 < B.card := by omega
  -- `B` forms a `B.card`-message constant-composition code of type `Q_n`
  let eB : Fin B.card ≃ {x // x ∈ B} := B.equivFin.symm
  let encB : Fin B.card → Fin n → X := fun m => (eB m).val
  let decB : (Fin n → Y) → Fin B.card := fun y =>
    if h : dec (iStar, y) ∈ B then B.equivFin ⟨dec (iStar, y), h⟩ else ⟨0, hBpos⟩
  have hencB_type : ∀ m : Fin B.card, ∀ a : X, (typeCount (encB m) a : ℝ) = (n : ℝ) * Q_n.pmf a := by
    intro m a
    have hmT : encB m ∈ T := (Finset.mem_filter.mp (eB m).2).1
    have hmt : empiricalType hn (encB m) = Q_n := (Finset.mem_filter.mp hmT).2
    have hpmf := congrArg (fun D : ProbDist X => D.pmf a) hmt
    change (typeCount (encB m) a : ℝ) / (n : ℝ) = Q_n.pmf a at hpmf
    rw [← hpmf]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have havgB_le : dmcAvgError W n B.card encB decB ≤ (∑ x ∈ B, chanErr x) / (B.card : ℝ) := by
    unfold dmcAvgError
    simp only [Nat.ne_of_gt hBpos, ↓reduceIte, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsumB : ∑ x ∈ B, chanErr x = ∑ m : Fin B.card, chanErr (encB m) := by
      rw [← Finset.sum_coe_sort B chanErr]
      exact (Fintype.sum_equiv eB (fun m => chanErr (eB m)) (fun x => chanErr x.val) (fun _ => rfl)).symm
    rw [hsumB]
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => ?_
    have hfm : f (encB m) = iStar := (Finset.mem_filter.mp (eB m).2).2
    rw [hfm]
    by_cases hhit : dec (iStar, y) = encB m
    · have hmemB : dec (iStar, y) ∈ B := hhit ▸ (eB m).2
      have hdecB : decB y = m := by
        dsimp only [decB]; rw [dif_pos hmemB]
        have hsub : (⟨dec (iStar, y), hmemB⟩ : {x // x ∈ B}) = eB m := Subtype.ext hhit
        rw [hsub]; exact B.equivFin.apply_symm_apply m
      simp [hdecB, hhit]
    · simp only [hhit, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases h2 : decB y ≠ m
      · simp [h2]
      · simp only [h2, ↓reduceIte]; exact (W.power n).nonneg _ _
  have hcc_le : ccMinError W n Q_n Mmin ≤ (∑ x ∈ B, chanErr x) / (B.card : ℝ) :=
    le_trans (ccMinError_mono W n Q_n hMmin hBcard hne_type)
      (le_trans (csInf_le (ccMinError_bddBelow W n Q_n B.card) ⟨encB, decB, hencB_type, rfl⟩) havgB_le)
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  rw [hPT_eq]
  have hcomb : (1 / 2 : ℝ) * ((T.card : ℝ) * (∏ i : Fin n, P.fst.pmf (x₀ i))) *
      ((∑ x ∈ B, chanErr x) / (B.card : ℝ)) ≤ siCodeError P n M₁ f dec := by
    have h1 : (1 / 2 : ℝ) * ((T.card : ℝ) * (∏ i : Fin n, P.fst.pmf (x₀ i))) *
        (2 * (∑ x ∈ T, chanErr x) / (T.card : ℝ)) =
        (∏ i : Fin n, P.fst.pmf (x₀ i)) * (∑ x ∈ T, chanErr x) := by
      field_simp [hTpos.ne']
    have h2 : (1 / 2 : ℝ) * ((T.card : ℝ) * (∏ i : Fin n, P.fst.pmf (x₀ i))) *
        ((∑ x ∈ B, chanErr x) / (B.card : ℝ)) ≤
        (1 / 2 : ℝ) * ((T.card : ℝ) * (∏ i : Fin n, P.fst.pmf (x₀ i))) *
        (2 * (∑ x ∈ T, chanErr x) / (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hBerr (by positivity)
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hcc_le (by positivity)) hcomb

/-! ### Pairwise ML error lower bound for any two distinct codewords -/

/-- For any two messages `m₁ ≠ m₂` in a block code, `err(m₁) + err(m₂) ≥ 2 · P_{e,ML}({x₁, x₂})`. -/
lemma pairwise_err_ge_mlPairError [DecidableEq Y] (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    2 * mlPairError W (enc m₁) (enc m₂) ≤
      (∑ y : Fin n → Y, if dec y ≠ m₁ then (W.power n).trans (enc m₁) y else 0) +
      (∑ y : Fin n → Y, if dec y ≠ m₂ then (W.power n).trans (enc m₂) y else 0) := by
  unfold mlPairError
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h1 : dec y = m₁
  · have h2 : dec y ≠ m₂ := fun h => hne (h1.symm.trans h)
    simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [if_pos hne]
    exact min_le_right _ _
  · by_cases h2 : dec y = m₂
    · simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      rw [if_pos (Ne.symm hne)]
      exact min_le_left _ _
    · simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
      have hnn := (W.power n).nonneg (enc m₂) y
      have hle := min_le_left ((W.power n).trans (enc m₁) y) ((W.power n).trans (enc m₂) y)
      linarith

/-! ### Self-contained binary constant-composition converse (`|X| = 2`) -/

/-- Helper: on a binary alphabet `|X| = 2`, any two sequences `x, x'` of the same composition
    have zero tilted mean log-likelihood ratio `E_R[Λ(Y^n)] = 0`. -/
lemma tilted_mean_zero_of_card_two [DecidableEq X] [Nonempty Y] (W : DMC X Y)
    (hpos : ∀ x y, 0 < W.trans x y) (hX : Fintype.card X = 2)
    {n : ℕ} (x x' : Fin n → X) (htype : ∀ a : X, typeCount x a = typeCount x' a) :
    ∑ y : Fin n → Y, tiltedLaw W x x' y * llr W x x' y = 0 := by
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hX
  let x₀ : X := e.symm 0
  let x₁ : X := e.symm 1
  have hne : x₀ ≠ x₁ := fun h => absurd (e.symm.injective h) (by decide)
  have hdich : ∀ a : X, a = x₀ ∨ a = x₁ := fun a => by
    have hlt := (e a).isLt
    by_cases h0 : (e a).val = 0
    · left; exact e.eq_symm_apply.mpr (Fin.ext h0)
    · right; exact e.eq_symm_apply.mpr (Fin.ext (by omega : (e a).val = 1))
  -- Marginalize `E_R[Λ]` to sum of single-coordinate tilted means `μ(x_i, x'_i)`
  let r : Fin n → Y → ℝ := fun i yi =>
    Real.sqrt (W.trans (x i) yi * W.trans (x' i) yi) / bhattCoeff W (x i) (x' i)
  have hr_sum : ∀ i, ∑ yi : Y, r i yi = 1 := fun i => by
    unfold r; rw [← Finset.sum_div]; exact div_self (bhattCoeff_pos W hpos (x i) (x' i)).ne'
  let muPair : X → X → ℝ := fun a b =>
    ∑ yi : Y, (Real.sqrt (W.trans a yi * W.trans b yi) / bhattCoeff W a b) * llrCoord W a b yi
  have hsplit : ∑ y : Fin n → Y, tiltedLaw W x x' y * llr W x x' y =
      ∑ i : Fin n, muPair (x i) (x' i) := by
    unfold llr tiltedLaw
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let g : Fin n → Y → ℝ := fun j yj =>
      if j = i then r j yj * llrCoord W (x j) (x' j) yj else r j yj
    have hfac : ∀ y : Fin n → Y,
        (∏ j : Fin n, r j (y j)) * llrCoord W (x i) (x' i) (y i) = ∏ j : Fin n, g j (y j) := fun y => by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => r j (y j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => g j (y j)) (Finset.mem_univ i)]
      simp only [g, ↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i, g j (y j) = ∏ j ∈ Finset.univ.erase i, r j (y j) :=
        Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
      rw [hrest]; ring
    change ∑ y : Fin n → Y, (∏ j : Fin n, r j (y j)) * llrCoord W (x i) (x' i) (y i) = _
    simp_rw [hfac]
    rw [(Fintype.prod_sum g).symm,
        ← Finset.mul_prod_erase Finset.univ (fun j => ∑ yj : Y, g j yj) (Finset.mem_univ i)]
    simp only [g, ↓reduceIte]
    have hones : ∏ j ∈ Finset.univ.erase i, ∑ yj : Y, g j yj = 1 :=
      Finset.prod_eq_one fun j hj => by simp [g, Finset.ne_of_mem_erase hj, hr_sum j]
    rw [hones, mul_one]
  rw [hsplit]
  -- `muPair a a = 0` and `muPair x₁ x₀ = -muPair x₀ x₁`
  have hmu_self : ∀ a, muPair a a = 0 := fun a =>
    Finset.sum_eq_zero fun yi _ => by
      dsimp only [llrCoord]
      rw [div_self (hpos a yi).ne', log2, Real.log_one, zero_div, mul_zero]
  have hmu_anti : muPair x₁ x₀ = -muPair x₀ x₁ := by
    unfold muPair
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun yi _ => ?_
    have hbc : bhattCoeff W x₁ x₀ = bhattCoeff W x₀ x₁ := by
      unfold bhattCoeff; refine Finset.sum_congr rfl fun y _ => by rw [mul_comm]
    have hllr : llrCoord W x₁ x₀ yi = -llrCoord W x₀ x₁ yi := by
      unfold llrCoord
      rw [log2_div (hpos x₁ yi) (hpos x₀ yi), log2_div (hpos x₀ yi) (hpos x₁ yi)]
      ring
    rw [hbc, mul_comm (W.trans x₁ yi), hllr]; ring
  -- Count `n₀₁ = |{i : x i = x₀ ∧ x' i = x₁}|` equals `n₁₀ = |{i : x i = x₁ ∧ x' i = x₀}|`
  let I01 := Finset.univ.filter (fun i : Fin n => x i = x₀ ∧ x' i = x₁)
  let I10 := Finset.univ.filter (fun i : Fin n => x i = x₁ ∧ x' i = x₀)
  let I00 := Finset.univ.filter (fun i : Fin n => x i = x₀ ∧ x' i = x₀)
  have hcnt : I01.card = I10.card := by
    have h1 : typeCount x x₀ = I00.card + I01.card := by
      unfold typeCount
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 =>
        hne ((Finset.mem_filter.mp hi1).2.2.symm.trans (Finset.mem_filter.mp hi2).2.2))]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        I00, I01]
      rcases hdich (x' i) with h | h <;> simp [h, hne, hne.symm]
    have h2 : typeCount x' x₀ = I00.card + I10.card := by
      unfold typeCount
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 =>
        hne ((Finset.mem_filter.mp hi1).2.1.symm.trans (Finset.mem_filter.mp hi2).2.1))]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        I00, I10]
      rcases hdich (x i) with h | h <;> simp [h, hne, hne.symm]
    have hteq := htype x₀
    omega
  have hterm : ∀ i : Fin n,
      muPair (x i) (x' i) =
      (if x i = x₀ ∧ x' i = x₁ then muPair x₀ x₁ else 0) +
      (if x i = x₁ ∧ x' i = x₀ then -muPair x₀ x₁ else 0) := fun i => by
    rcases hdich (x i) with hxi | hxi <;> rcases hdich (x' i) with hx'i | hx'i <;>
      simp [hxi, hx'i, hne, hne.symm, hmu_self, hmu_anti]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (I01.card : ℝ) * muPair x₀ x₁ + (I10.card : ℝ) * -muPair x₀ x₁ = 0
  rw [hcnt]; ring

/-- **Self-contained binary constant-composition converse (`|X| = 2`):**
    For every strictly positive binary-input channel `W`, `ZeroRateCCConverse W Q` holds
    unconditionally (also proving non-vacuity of `ZeroRateCCConverse`). -/
theorem zeroRateCCConverse_of_card_two [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (W : DMC X Y) (hpos : ∀ x y, 0 < W.trans x y) (hX : Fintype.card X = 2) (Q : ProbDist X) :
    ZeroRateCCConverse W Q := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  constructor
  intro r hr
  -- Show `channelQuadForm W Q ≤ concaveEnvelope (channelQuadForm W) Q`
  have hQ_le_env : channelQuadForm W Q ≤ concaveEnvelope (channelQuadForm W) Q := by
    rcases channelQuadForm_bddAbove W with ⟨M, hM⟩
    unfold concaveEnvelope
    refine le_csSup ⟨M, by
      rintro _ ⟨K, lam, qs, _, hlam, hsum, _, rfl⟩
      calc ∑ j : Fin K, lam j * channelQuadForm W (qs j)
          ≤ ∑ j : Fin K, lam j * M := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hM (qs j)) (hlam j)
        _ = M := by rw [← Finset.sum_mul, hsum, one_mul]⟩
      ⟨1, fun _ => 1, fun _ => Q, Nat.one_pos, fun _ => zero_le_one, by simp, fun _ => by simp, by simp⟩
  refine le_trans ?_ hQ_le_env
  -- Show `upperCCReliability W Q r ≤ channelQuadForm W Q`
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hX
  let x₀ : X := e.symm 0
  let x₁ : X := e.symm 1
  have hne : x₀ ≠ x₁ := fun h => absurd (e.symm.injective h) (by decide)
  have huniv : (Finset.univ : Finset X) = {x₀, x₁} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (e x).val = 0
    · left; exact e.eq_symm_apply.mpr (Fin.ext h0)
    · right; exact e.eq_symm_apply.mpr (Fin.ext (by have := (e x).isLt; omega : (e x).val = 1))
  have hform : ∀ q : ProbDist X,
      channelQuadForm W q = 2 * q.pmf x₀ * (1 - q.pmf x₀) * channelBhattDist W x₀ x₁ := by
    intro q
    have hsum1 : q.pmf x₀ + q.pmf x₁ = 1 := by
      have := q.sum_one; rw [huniv, Finset.sum_pair hne] at this; exact this
    have hq1 : q.pmf x₁ = 1 - q.pmf x₀ := by linarith
    unfold channelQuadForm
    rw [huniv]
    simp only [Finset.sum_pair hne, channelBhattDist_self, mul_zero, zero_add, add_zero,
      channelBhattDist_symm W x₁ x₀, hq1]
    ring
  have hd_nn : 0 ≤ channelBhattDist W x₀ x₁ := channelBhattDist_nonneg W hpos x₀ x₁
  -- Bound every `E` in the `upperCCReliability` set
  unfold upperCCReliability
  by_cases hneS : ({ E : ℝ | ∃ (Qn : ℕ → ProbDist X),
      (∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) ∧
      ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
        Qn n ∈ typesSet X hn ∧
        ccMinError W n (Qn n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty
  · refine csSup_le hneS ?_
    rintro E ⟨Qn, hQn_tend, hE⟩
    by_contra hgt; push Not at hgt
    set δ := (E - channelQuadForm W Q) / 4 with hδ_def
    have hδpos : 0 < δ := by linarith
    -- Pick `N` large enough that for all `n ≥ N`:
    -- (1) `M = ⌈2^{nr}⌉ ≥ 8`, and `M'/(M'-1) * f_W(Qn n) ≤ f_W(Q) + δ`
    -- (2) `vW / n^{1/3} ≤ 1/2`
    -- (3) `(1/n) * (2 + n^{2/3}/2) ≤ δ`
    set vW := (log2 (1 / wMin W)) ^ 2
    -- Continuity of `f_W(Qn n) → f_W(Q)`
    have hf_tend : Filter.Tendsto (fun n => channelQuadForm W (Qn n)) Filter.atTop
        (nhds (channelQuadForm W Q)) := by
      simp_rw [hform]
      exact (((tendsto_const_nhds.mul (hQn_tend x₀)).mul
        (tendsto_const_nhds.sub (hQn_tend x₀))).mul tendsto_const_nhds)
    have hf_ev : ∀ᶠ n : ℕ in Filter.atTop, channelQuadForm W (Qn n) ≤ channelQuadForm W Q + δ / 2 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hf_tend (δ / 2) (by linarith))).mono fun n hn => by
        rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).2]
    -- `2^{nr} → ∞`, so `M = ⌈2^{nr}⌉ → ∞`
    have hM_ev : ∀ᶠ n : ℕ in Filter.atTop,
        8 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) ∧
        (1 : ℝ) / ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) / 2 : ℕ) - 1 : ℝ) *
          (channelQuadForm W Q + δ / 2 + 1) ≤ δ / 2 := by
      have hpow_atTop : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * r)) Filter.atTop Filter.atTop := by
        have hbase : 1 < (2 : ℝ) ^ r := by
          have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr
          simpa using this
        have h1 := tendsto_pow_atTop_atTop_of_one_lt hbase
        refine h1.congr fun n => ?_
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      set C := max (16 : ℝ) (4 * (channelQuadForm W Q + δ / 2 + 1) / δ + 4)
      have hC_ev := Filter.tendsto_atTop.mp hpow_atTop C
      refine hC_ev.mono fun n hn => ?_
      have hceil_ge : C ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) := le_trans hn (Nat.le_ceil _)
      have h8 : 8 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) := by
        have : (8 : ℝ) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) := le_trans (by linarith [le_max_left (16 : ℝ) (4 * (channelQuadForm W Q + δ / 2 + 1) / δ + 4)]) hceil_ge
        exact_mod_cast this
      refine ⟨h8, ?_⟩
      set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
      have hhalf : (M : ℝ) / 2 - 1 ≤ ((M / 2 : ℕ) : ℝ) := by
        have : M ≤ 2 * (M / 2) + 1 := by omega
        have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hden_ge : 2 * (channelQuadForm W Q + δ / 2 + 1) / δ ≤ ((M / 2 : ℕ) : ℝ) - 1 := by
        have hC2 : 4 * (channelQuadForm W Q + δ / 2 + 1) / δ + 4 ≤ (M : ℝ) :=
          le_trans (le_max_right _ _) hceil_ge
        have hhalf2 : (4 * (channelQuadForm W Q + δ / 2 + 1) / δ) / 2 =
            2 * (channelQuadForm W Q + δ / 2 + 1) / δ := by ring
        linarith
      have hnum_nn : 0 ≤ channelQuadForm W Q + δ / 2 + 1 := by
        have hqnn : 0 ≤ channelQuadForm W Q := by
          rw [hform]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Q.nonneg x₀))
            (by have := Q.sum_one; rw [huniv, Finset.sum_pair hne] at this; linarith [Q.nonneg x₁])) hd_nn
        linarith
      have hden_pos : 0 < ((M / 2 : ℕ) : ℝ) - 1 := by
        have : (4 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ M / 2)
        linarith
      rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
      have h2 := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ δ / 2 by linarith)
      have hcancel : (δ / 2) * (2 * (channelQuadForm W Q + δ / 2 + 1) / δ) =
          channelQuadForm W Q + δ / 2 + 1 := by field_simp [hδpos.ne']
      linarith
    -- `vW / n^{1/3} ≤ 1/2` and `(3 + n^{2/3}/2) / n ≤ δ` eventually
    have htail_ev : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ vW / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 2 ∧
        (3 + (n : ℝ) ^ ((2 : ℝ) / 3) / 2) / (n : ℝ) ≤ δ := by
      have hpow13 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      have h1 := Filter.tendsto_atTop.mp hpow13 (max (2 * vW + 1) (max (2 / δ) (6 / δ)))
      refine (h1.and (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn1, hn_ge1⟩ => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
      refine ⟨hn_ge1, ?_, ?_⟩
      · rw [div_le_iff₀ hn13_pos]
        have : 2 * vW + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := le_trans (le_max_left _ _) hn1
        linarith
      · have h2 : 2 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn1
        have h3 : 6 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn1
        have hn_ge_n13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
          have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
          calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        have hn23_div : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [div_eq_div_iff hn_pos.ne' hn13_pos.ne', one_mul, ← Real.rpow_add hn_pos]
          norm_num
        rw [add_div, div_div, mul_comm (2 : ℝ) (n : ℝ), ← div_div, hn23_div]
        have ha : 3 / (n : ℝ) ≤ δ / 2 := by
          rw [div_le_iff₀ hn_pos]
          have : 6 / δ ≤ (n : ℝ) := le_trans h3 hn_ge_n13
          have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ δ / 2 by linarith)
          have hcancel : (δ / 2) * (6 / δ) = 3 := by field_simp [hδpos.ne']; ring
          linarith
        have hb : 1 / (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ δ / 2 := by
          rw [div_div, div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ δ by linarith)
          have hcancel : δ * (2 / δ) = 2 := by field_simp [hδpos.ne']
          linarith
        linarith
    rcases Filter.eventually_atTop.mp (hf_ev.and (hM_ev.and htail_ev)) with ⟨N, hN⟩
    obtain ⟨n, hnN, hn_pos_nat, hQn_mem, hcc_le⟩ := hE δ hδpos N
    rcases hN n hnN with ⟨hf_le, ⟨hM8, hM_ratio⟩, ⟨hn1, hvW_le, htail_le⟩⟩
    set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
    -- Lower bound `ccMinError W n (Qn n) M` via expurgation + Plotkin + Lemma 3
    have hlow : (2 : ℝ) ^ (-(n : ℝ) * (channelQuadForm W Q + 2 * δ)) ≤ ccMinError W n (Qn n) M := by
      have hne_code : ({ e : ℝ | ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
          (∀ m : Fin M, ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * (Qn n).pmf a) ∧
          e = dmcAvgError W n M enc dec }).Nonempty := by
        rw [typesSet, Finset.mem_image] at hQn_mem
        rcases hQn_mem with ⟨x₀, _, hx₀_eq⟩
        refine ⟨dmcAvgError W n M (fun _ => x₀) (fun _ => ⟨0, by omega⟩),
          fun _ => x₀, fun _ => ⟨0, by omega⟩, fun _ a => ?_, rfl⟩
        have hpmf := congrArg (fun D : ProbDist X => D.pmf a) hx₀_eq
        change (typeCount x₀ a : ℝ) / (n : ℝ) = (Qn n).pmf a at hpmf
        rw [← hpmf]; field_simp [Nat.cast_ne_zero.mpr hn_pos_nat.ne']
      unfold ccMinError
      refine le_csInf hne_code ?_
      rintro e ⟨enc, dec, htype, rfl⟩
      let err : Fin M → ℝ := fun m =>
        ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0
      have herr_nn : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ err m := fun m _ =>
        Finset.sum_nonneg fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl
      have havg_eq : dmcAvgError W n M enc dec = (∑ m : Fin M, err m) / (M : ℝ) := by
        unfold dmcAvgError; simp [show M ≠ 0 by omega, err, div_eq_inv_mul]
      rw [havg_eq]
      obtain ⟨S', _, hS'card, hS'err⟩ :=
        exists_expurgated_subcode (Finset.univ : Finset (Fin M)) err herr_nn ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      simp only [Finset.card_univ, Fintype.card_fin] at hS'card
      have hS'2 : 2 ≤ S'.card := by omega
      -- Case 1: `enc` is not injective on `S'` → `err(m₁) + err(m₂) ≥ 1`, so `avg ≥ 1/4`
      by_cases hinj : Set.InjOn enc S'
      · -- Case 2: `enc` is injective on `S'`, apply Plotkin on `C' = S'.image enc`
        set C' := S'.image enc
        have hC'card : C'.card = S'.card := Finset.card_image_of_injOn hinj
        have hC'2 : 2 ≤ C'.card := by omega
        obtain ⟨u, huC, v, hvC, huv, hplotkin⟩ :=
          exists_pair_le_plotkin C' hC'2 (channelBhattDist W) (channelBhattDist_self W)
        -- Pull back `u = enc m₁`, `v = enc m₂` with `m₁, m₂ ∈ S'`, `m₁ ≠ m₂`
        rcases Finset.mem_image.mp huC with ⟨m₁, hm₁S, rfl⟩
        rcases Finset.mem_image.mp hvC with ⟨m₂, hm₂S, rfl⟩
        have hm12 : m₁ ≠ m₂ := fun h => huv (by rw [h])
        have hml_le : mlPairError W (enc m₁) (enc m₂) ≤ 2 * ((∑ m : Fin M, err m) / (M : ℝ)) := by
          have hp := pairwise_err_ge_mlPairError W enc dec hm12
          have h1 := hS'err m₁ hm₁S
          have h2 := hS'err m₂ hm₂S
          simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
          linarith
        -- `enc m₁` and `enc m₂` have the same type, so `E_R[Λ] = 0`
        have hsame_type : ∀ a : X, typeCount (enc m₁) a = typeCount (enc m₂) a := fun a => by
          have h1 := htype m₁ a; have h2 := htype m₂ a
          have : (typeCount (enc m₁) a : ℝ) = (typeCount (enc m₂) a : ℝ) := h1.trans h2.symm
          exact_mod_cast this
        have hmean0 := tilted_mean_zero_of_card_two W hpos hX (enc m₁) (enc m₂) hsame_type
        have hcheb := lem_sym_test W hpos hn1 (enc m₁) (enc m₂) hmean0
        -- Bound `∑_j f_W(colDist j) ≤ n * f_W(Qn n)` by concavity of `2 p (1 - p)`
        have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
        have hcol_avg : ∑ j : Fin n, (colDist C' hC'ne j).pmf x₀ = (n : ℝ) * (Qn n).pmf x₀ := by
          unfold colDist; dsimp only
          rw [← Finset.sum_div]
          have hsum_nat : ∑ j : Fin n, (C'.filter (fun x => x j = x₀)).card =
              ∑ x ∈ C', typeCount x x₀ := by
            calc ∑ j : Fin n, (C'.filter (fun x => x j = x₀)).card
                = ∑ j : Fin n, ∑ x ∈ C', if x j = x₀ then 1 else 0 := by
                  refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_boole]; rfl
              _ = ∑ x ∈ C', ∑ j : Fin n, if x j = x₀ then 1 else 0 := Finset.sum_comm
              _ = ∑ x ∈ C', typeCount x x₀ :=
                  Finset.sum_congr rfl fun x _ => by
                    rw [Finset.sum_boole, Nat.cast_id]; unfold typeCount
                    exact congrArg Finset.card (by ext j; simp)
          have hsum_real : ∑ j : Fin n, ((C'.filter (fun x => x j = x₀)).card : ℝ) =
              (C'.card : ℝ) * ((n : ℝ) * (Qn n).pmf x₀) := by
            have hcast : ∑ j : Fin n, ((C'.filter (fun x => x j = x₀)).card : ℝ) =
                ∑ x ∈ C', (typeCount x x₀ : ℝ) := by exact_mod_cast hsum_nat
            rw [hcast]
            have hconst : ∀ x ∈ C', (typeCount x x₀ : ℝ) = (n : ℝ) * (Qn n).pmf x₀ := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact htype m x₀
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_real, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hC'ne.card_pos.ne')]
        have hconc : ∑ j : Fin n, channelQuadForm W (colDist C' hC'ne j) ≤
            (n : ℝ) * channelQuadForm W (Qn n) := by
          simp_rw [hform]
          rw [← Finset.sum_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hd_nn
          have hsq : ∑ j : Fin n, 2 * (colDist C' hC'ne j).pmf x₀ * (1 - (colDist C' hC'ne j).pmf x₀) ≤
              (n : ℝ) * (2 * (Qn n).pmf x₀ * (1 - (Qn n).pmf x₀)) := by
            have hdiff : ∀ j : Fin n,
                2 * (Qn n).pmf x₀ * (1 - (Qn n).pmf x₀) -
                2 * (colDist C' hC'ne j).pmf x₀ * (1 - (colDist C' hC'ne j).pmf x₀) =
                2 * ((colDist C' hC'ne j).pmf x₀ - (Qn n).pmf x₀) ^ 2 +
                (2 - 4 * (Qn n).pmf x₀) * ((Qn n).pmf x₀ - (colDist C' hC'ne j).pmf x₀) := fun j => by ring
            have hsum_diff : ∑ j : Fin n,
                (2 * (Qn n).pmf x₀ * (1 - (Qn n).pmf x₀) -
                 2 * (colDist C' hC'ne j).pmf x₀ * (1 - (colDist C' hC'ne j).pmf x₀)) ≥ 0 := by
              simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcol_avg,
                sub_self, mul_zero, add_zero]
              exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _)
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul] at hsum_diff
            linarith
          linarith
        -- Combine Plotkin + concavity + `hM_ratio`
        have hC'1_pos : (0 : ℝ) < (C'.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast hC'2
          linarith
        have hdist_le : ∑ j : Fin n, channelBhattDist W (enc m₁ j) (enc m₂ j) ≤
            (n : ℝ) * (channelQuadForm W Q + δ) := by
          have h1 : ∑ j : Fin n, channelBhattDist W (enc m₁ j) (enc m₂ j) ≤
              ((C'.card : ℝ) / ((C'.card : ℝ) - 1)) * ((n : ℝ) * channelQuadForm W (Qn n)) :=
            le_trans hplotkin (mul_le_mul_of_nonneg_left hconc (by positivity))
          have hrat : (C'.card : ℝ) / ((C'.card : ℝ) - 1) = 1 + 1 / ((C'.card : ℝ) - 1) := by
            field_simp [hC'1_pos.ne']; ring
          have hC'ge : ((M / 2 : ℕ) : ℝ) ≤ (C'.card : ℝ) := by
            have : M / 2 ≤ C'.card := by omega
            exact_mod_cast this
          have hM2_pos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) - 1 := by
            have : (4 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ M / 2)
            linarith
          have hinv_le : 1 / ((C'.card : ℝ) - 1) ≤ 1 / (((M / 2 : ℕ) : ℝ) - 1) :=
            one_div_le_one_div_of_le hM2_pos (by linarith)
          have hf_nn : 0 ≤ channelQuadForm W (Qn n) := by
            rw [hform]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ((Qn n).nonneg x₀))
              (by have := (Qn n).sum_one; rw [huniv, Finset.sum_pair hne] at this; linarith [(Qn n).nonneg x₁])) hd_nn
          have h2 : (C'.card : ℝ) / ((C'.card : ℝ) - 1) * channelQuadForm W (Qn n) ≤
              channelQuadForm W Q + δ := by
            rw [hrat, add_mul, one_mul]
            have h3 : 1 / ((C'.card : ℝ) - 1) * channelQuadForm W (Qn n) ≤
                1 / (((M / 2 : ℕ) : ℝ) - 1) * (channelQuadForm W Q + δ / 2 + 1) :=
              mul_le_mul hinv_le (by linarith) hf_nn (by positivity)
            linarith
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
          nlinarith
        -- Product of Bhattacharyya coefficients `∏ BC = 2^(-∑ d_W) ≥ 2^(-n(f_W(Q) + δ))`
        have hbc_ge : (2 : ℝ) ^ (-(n : ℝ) * (channelQuadForm W Q + δ)) ≤
            ∏ j : Fin n, bhattCoeff W (enc m₁ j) (enc m₂ j) := by
          have hprod_eq : ∏ j : Fin n, bhattCoeff W (enc m₁ j) (enc m₂ j) =
              (2 : ℝ) ^ (-∑ j : Fin n, channelBhattDist W (enc m₁ j) (enc m₂ j)) := by
            have hlog : log2 (∏ j : Fin n, bhattCoeff W (enc m₁ j) (enc m₂ j)) =
                -∑ j : Fin n, channelBhattDist W (enc m₁ j) (enc m₂ j) := by
              rw [log2_prod Finset.univ _ (fun j _ => bhattCoeff_pos W hpos _ _)]
              simp [channelBhattDist, Finset.sum_neg_distrib]
            rw [← hlog, two_rpow_log2 (Finset.prod_pos fun j _ => bhattCoeff_pos W hpos _ _)]
          rw [hprod_eq]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        -- Combine `hcheb`, `hvW_le`, `hbc_ge`, `htail_le`
        have hlow_ml : (2 : ℝ) ^ (-(n : ℝ) * (channelQuadForm W Q + 2 * δ) + 1) ≤
            mlPairError W (enc m₁) (enc m₂) := by
          have h14 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
          have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2) *
              (2 : ℝ) ^ (-(n : ℝ) * (channelQuadForm W Q + δ)) ≤ mlPairError W (enc m₁) (enc m₂) := by
            refine le_trans ?_ hcheb
            refine mul_le_mul (mul_le_mul_of_nonneg_right h14 (by positivity)) hbc_ge (by positivity) (by positivity)
          refine le_trans ?_ h2
          have h14_eq : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
          rw [h14_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have htail' := (div_le_iff₀ hn_pos).mp htail_le
          linarith
        have hpow_div : (2 : ℝ) ^ (-(n : ℝ) * (channelQuadForm W Q + 2 * δ)) =
            (2 : ℝ) ^ (-(n : ℝ) * (channelQuadForm W Q + 2 * δ) + 1) / 2 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
        linarith
      · -- `enc` is not injective on `S'`: two distinct `m₁ ≠ m₂ ∈ S'` have `enc m₁ = enc m₂`
        unfold Set.InjOn at hinj; push Not at hinj
        obtain ⟨m₁, hm₁S, m₂, hm₂S, heq, hm12⟩ := hinj
        have hp := pairwise_err_ge_mlPairError W enc dec hm12
        have hml_half : mlPairError W (enc m₁) (enc m₂) = 1 / 2 := by
          unfold mlPairError
          rw [heq]
          simp_rw [min_self, (W.power n).sum_one, mul_one]
        have h1 := hS'err m₁ hm₁S
        have h2 := hS'err m₂ hm₂S
        simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
        have havg_ge : (1 / 4 : ℝ) ≤ (∑ m : Fin M, err m) / (M : ℝ) := by linarith
        refine le_trans ?_ havg_ge
        have h14_eq : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
        rw [h14_eq]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hqnn : 0 ≤ channelQuadForm W Q := by
          rw [hform]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Q.nonneg x₀))
            (by have := Q.sum_one; rw [huniv, Finset.sum_pair hne] at this; linarith [Q.nonneg x₁])) hd_nn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have htail' := (div_le_iff₀ hn_pos).mp htail_le
        have hn23_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        nlinarith
    -- Contradiction: `2^{-n(f_W(Q) + 2δ)} ≤ ccMinError ≤ 2^{-n(E - δ)}` while `E - δ = f_W(Q) + 3δ`!
    have hcontra := le_trans hlow hcc_le
    have hlog := log2_le_log2 (by positivity) hcontra
    rw [log2_two_rpow, log2_two_rpow] at hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hneS, Real.sSup_empty]
    rw [hform]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Q.nonneg x₀))
      (by have := Q.sum_one; rw [huniv, Finset.sum_pair hne] at this; linarith [Q.nonneg x₁])) hd_nn

/-! ### Theorem 1(a): Universal concave-envelope converse (general and binary) -/

/-- Helper: existence of a sequence of `n`-types `Q_n` converging to any distribution `Q`. -/
lemma exists_types_tendsto [DecidableEq X] [Nonempty X] (Q : ProbDist X) :
    ∃ Qn : ℕ → ProbDist X,
      (∀ n (hn : 0 < n), Qn n ∈ typesSet X hn) ∧
      (∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) := by
  have hex : ∀ n : ℕ, ∃ q : ProbDist X,
      (∀ hn : 0 < n, q ∈ typesSet X hn) ∧
      (0 < n → ∀ x : X, |q.pmf x - Q.pmf x| ≤ (Fintype.card X : ℝ) / (n : ℝ)) := by
    intro n
    by_cases hn : 0 < n
    · -- Quantize `n * Q.pmf x` using floors and put the remainder on `Classical.arbitrary X`
      let c₀ : X → ℕ := fun x => Nat.floor ((n : ℝ) * Q.pmf x)
      have hsum_le : ∑ x : X, c₀ x ≤ n := by
        have h1 : ∑ x : X, (c₀ x : ℝ) ≤ (n : ℝ) := by
          calc ∑ x : X, (c₀ x : ℝ) ≤ ∑ x : X, (n : ℝ) * Q.pmf x :=
                Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (Q.nonneg x))
            _ = (n : ℝ) := by rw [← Finset.mul_sum, Q.sum_one, mul_one]
        exact_mod_cast h1
      let rem : ℕ := n - ∑ x : X, c₀ x
      let xStar : X := Classical.arbitrary X
      let c : X → ℕ := fun x => if x = xStar then c₀ x + rem else c₀ x
      have hsum_c : ∑ x : X, c x = n := by
        have h1 : ∑ x : X, c x = (∑ x : X, c₀ x) + rem := by
          rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ xStar),
              ← Finset.add_sum_erase Finset.univ c₀ (Finset.mem_univ xStar)]
          simp only [c, ↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase xStar, (if x = xStar then c₀ x + rem else c₀ x) =
              ∑ x ∈ Finset.univ.erase xStar, c₀ x :=
            Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
          rw [hrest]; omega
        omega
      -- Construct a sequence `w : Fin n → X` with `typeCount w x = c x`
      let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
      let pref : Fin (Fintype.card X) → ℕ := fun k =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card X) => j.val < k.val), c (eX.symm j)
      have htot : ∑ j : Fin (Fintype.card X), c (eX.symm j) = n := by
        rw [Fintype.sum_equiv eX.symm (fun j => c (eX.symm j)) c (fun _ => rfl)]
        exact hsum_c
      -- For each `i : Fin n`, pick the unique `k` with `pref k ≤ i < pref k + c (eX.symm k)`
      have huniq : ∀ i : Fin n, ∃ k : Fin (Fintype.card X),
          pref k ≤ i.val ∧ i.val < pref k + c (eX.symm k) := by
        intro i
        -- Take the largest `k` with `pref k ≤ i.val`
        let S := Finset.univ.filter (fun k : Fin (Fintype.card X) => pref k ≤ i.val)
        have h0mem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card X)) ∈ S := by
          simp [S, pref]
        obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S Fin.val ⟨_, h0mem⟩
        refine ⟨k, (Finset.mem_filter.mp hkS).2, ?_⟩
        by_contra hge; push Not at hge
        by_cases hlast : k.val + 1 < Fintype.card X
        · let k' : Fin (Fintype.card X) := ⟨k.val + 1, hlast⟩
          have hpref' : pref k' = pref k + c (eX.symm k) := by
            dsimp only [pref, k']
            have hset : Finset.univ.filter (fun j : Fin (Fintype.card X) => j.val < k.val + 1) =
                insert k (Finset.univ.filter (fun j : Fin (Fintype.card X) => j.val < k.val)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hset, Finset.sum_insert (by simp), add_comm]
          have hk'S : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have := hkmax k' hk'S
          dsimp only [k'] at this; omega
        · have hset : insert k (Finset.univ.filter (fun j : Fin (Fintype.card X) => j.val < k.val)) =
              Finset.univ := by
            ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true, Fin.ext_iff]; have := j.isLt; omega
          have hsum_all : pref k + c (eX.symm k) = n := by
            rw [← htot, ← hset, Finset.sum_insert (by simp), add_comm]
          have := i.isLt; omega
      let w : Fin n → X := fun i => eX.symm (Classical.choose (huniq i))
      have hw_cnt : ∀ x : X, typeCount w x = c x := by
        intro x
        set k := eX x
        have hspec : ∀ i : Fin n, w i = x ↔ pref k ≤ i.val ∧ i.val < pref k + c x := by
          intro i
          set k' := Classical.choose (huniq i)
          have hk' : pref k' ≤ i.val ∧ i.val < pref k' + c (eX.symm k') := Classical.choose_spec (huniq i)
          have hdisj : ∀ a b : Fin (Fintype.card X), a.val < b.val →
              pref a + c (eX.symm a) ≤ pref b := fun a b hab => by
            dsimp only [pref]
            have hnotmem : a ∉ Finset.univ.filter (fun j : Fin (Fintype.card X) => j.val < a.val) := by simp
            rw [add_comm, ← Finset.sum_insert (f := fun j => c (eX.symm j)) hnotmem]
            refine Finset.sum_le_sum_of_subset fun j hj => ?_
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj').2 hab⟩
          constructor
          · intro hwi
            have hkk' : k' = k := by
              have : eX.symm k' = x := hwi
              rw [← eX.symm_apply_apply x] at this
              exact eX.symm.injective this
            rw [hkk'] at hk'; simpa [k] using hk'
          · intro ⟨hlo, hhi⟩
            have hkk' : k' = k := by
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have := hdisj k' k hlt; omega
              · have := hdisj k k' hgt; rw [eX.symm_apply_apply] at this; omega
            change eX.symm k' = x; rw [hkk']; exact eX.symm_apply_apply x
        unfold typeCount
        have hbij : (Finset.univ.filter (fun i : Fin n => w i = x)).card = c x := by
          have hbound : pref k + c x ≤ n := by
            rw [← htot]
            dsimp only [pref]
            have hnotmem : k ∉ Finset.univ.filter (fun j : Fin (Fintype.card X) => j.val < k.val) := by simp
            rw [add_comm, show c x = c (eX.symm k) by simp [k],
              ← Finset.sum_insert (f := fun j => c (eX.symm j)) hnotmem]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          let f : Fin (c x) → Fin n := fun t => ⟨pref k + t.val, by omega⟩
          have hf_mem : ∀ t : Fin (c x), f t ∈ Finset.univ.filter (fun i : Fin n => w i = x) := fun t =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec (f t)).mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩⟩
          have hcard_eq : (Finset.univ.filter (fun i : Fin n => w i = x)).card =
              (Finset.univ : Finset (Fin (c x))).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val - pref k, by
              have := (hspec i).mp (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 := (hspec i₁).mp (Finset.mem_filter.mp hi₁).2
              have h2 := (hspec i₂).mp (Finset.mem_filter.mp hi₂).2
              have hv : i₁.val - pref k = i₂.val - pref k := congrArg Fin.val heq
              exact Fin.ext (by omega)
            · intro t _
              exact ⟨f t, hf_mem t, Fin.ext (by dsimp [f]; omega)⟩
          simpa using hcard_eq
        rw [← hbij]
        exact congrArg Finset.card (by ext i; simp)
      refine ⟨empiricalType hn w, fun _ => Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩, fun _ x => ?_⟩
      change |(typeCount w x : ℝ) / (n : ℝ) - Q.pmf x| ≤ (Fintype.card X : ℝ) / (n : ℝ)
      rw [hw_cnt x]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrem_le : (rem : ℝ) ≤ (Fintype.card X : ℝ) := by
        have hdiff : ∀ y : X, (n : ℝ) * Q.pmf y - (c₀ y : ℝ) ≤ 1 := fun y => by
          have := Nat.lt_floor_add_one ((n : ℝ) * Q.pmf y); linarith
        have hsum_diff : (n : ℝ) - ∑ y : X, (c₀ y : ℝ) ≤ (Fintype.card X : ℝ) := by
          calc (n : ℝ) - ∑ y : X, (c₀ y : ℝ)
              = ∑ y : X, ((n : ℝ) * Q.pmf y - (c₀ y : ℝ)) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Q.sum_one, mul_one]
            _ ≤ ∑ _y : X, (1 : ℝ) := Finset.sum_le_sum fun y _ => hdiff y
            _ = (Fintype.card X : ℝ) := by simp
        have hrem_cast : (rem : ℝ) = (n : ℝ) - ∑ y : X, (c₀ y : ℝ) := by
          dsimp only [rem]; rw [Nat.cast_sub hsum_le, Nat.cast_sum]
        linarith
      have hc0_le : (c₀ x : ℝ) ≤ (n : ℝ) * Q.pmf x := Nat.floor_le (mul_nonneg hn_pos.le (Q.nonneg x))
      have hc0_gt : (n : ℝ) * Q.pmf x - 1 < (c₀ x : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) * Q.pmf x); linarith
      have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
      have hmul : |(c x : ℝ) - (n : ℝ) * Q.pmf x| ≤ (Fintype.card X : ℝ) := by
        dsimp only [c]; split_ifs
        · rw [Nat.cast_add, abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) rem]
        · rw [abs_le]; constructor <;> linarith
      have heq : |(c x : ℝ) / (n : ℝ) - Q.pmf x| = |(c x : ℝ) - (n : ℝ) * Q.pmf x| / (n : ℝ) := by
        rw [← abs_of_pos hn_pos, ← abs_div, abs_of_pos hn_pos]; congr 1; field_simp [hn_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hmul hn_pos.le
    · exact ⟨Q, fun hn' => absurd hn' hn, fun hn' => absurd hn' hn⟩
  refine ⟨fun n => Classical.choose (hex n), fun n hn => (Classical.choose_spec (hex n)).1 hn, fun x => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card X : ℝ) / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hle := (Classical.choose_spec (hex n)).2 hn1 x
  rw [Real.dist_eq]
  refine lt_of_le_of_lt hle ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_lt_iff₀ hn_pos]
  have hN' : (Fintype.card X : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have hmul := (div_lt_iff₀ hε).mp hN'
  linarith

/-- Helper: finite-sum limit on `ℕ → ℝ`. -/
lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `shannonEntropy` at any strictly positive distribution `Q`. -/
lemma tendsto_shannonEntropy_of_pos [Nonempty X] {Qn : ℕ → ProbDist X} {Q : ProbDist X}
    (hQpos : ∀ x : X, 0 < Q.pmf x)
    (hQn : ∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) :
    Filter.Tendsto (fun n => shannonEntropy (Qn n)) Filter.atTop (nhds (shannonEntropy Q)) := by
  unfold shannonEntropy
  refine tendsto_finset_sum_nat Finset.univ (fun x n => negPLogP ((Qn n).pmf x))
    (fun x => negPLogP (Q.pmf x)) fun x _ => ?_
  have hcont : ContinuousAt negPLogP (Q.pmf x) := by
    have heq : negPLogP =ᶠ[nhds (Q.pmf x)] fun p => -p * log2 p := by
      filter_upwards [lt_mem_nhds (hQpos x)] with p hp
      simp [negPLogP, not_le.mpr hp]
    refine ContinuousAt.congr ?_ heq.symm
    exact continuousAt_id.neg.mul ((Real.continuousAt_log (hQpos x).ne').div_const (Real.log 2))
  exact hcont.tendsto.comp (hQn x)

/-- Continuity of `klDivergence (·) R` at any strictly positive distribution `Q` when `R > 0`. -/
lemma tendsto_klDivergence_of_pos [Nonempty X] {Qn : ℕ → ProbDist X} {Q R : ProbDist X}
    (hQpos : ∀ x : X, 0 < Q.pmf x) (hRpos : ∀ x : X, 0 < R.pmf x)
    (hQn : ∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) :
    Filter.Tendsto (fun n => klDivergence (Qn n) R) Filter.atTop (nhds (klDivergence Q R)) := by
  unfold klDivergence
  refine tendsto_finset_sum_nat Finset.univ
    (fun x n => if (Qn n).pmf x ≤ 0 then 0 else (Qn n).pmf x * log2 ((Qn n).pmf x / R.pmf x))
    (fun x => if Q.pmf x ≤ 0 then 0 else Q.pmf x * log2 (Q.pmf x / R.pmf x)) fun x _ => ?_
  have hcont : ContinuousAt (fun p => if p ≤ 0 then 0 else p * log2 (p / R.pmf x)) (Q.pmf x) := by
    have heq : (fun p => if p ≤ 0 then 0 else p * log2 (p / R.pmf x)) =ᶠ[nhds (Q.pmf x)]
        fun p => p * log2 (p / R.pmf x) := by
      filter_upwards [lt_mem_nhds (hQpos x)] with p hp
      simp [not_le.mpr hp]
    refine ContinuousAt.congr ?_ heq.symm
    exact continuousAt_id.mul ((ContinuousAt.comp (g := Real.log) (f := fun p => p / R.pmf x)
      (Real.continuousAt_log (div_pos (hQpos x) (hRpos x)).ne')
      (continuousAt_id.div_const (R.pmf x))).div_const (Real.log 2))
  exact hcont.tendsto.comp (hQn x)

/-- **Theorem 1(a) (One-sided converse, general):**
    Conditional on `ZeroRateCCConverse (condChannelYgivenX P hpos) ProbDist.uniform`,
    `E_SI(P, R₁) ≤ Ê₁(P)` for every `0 ≤ R₁ < log₂ |X|`. -/
theorem thm1a_general_si [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    (hcc : ZeroRateCCConverse (condChannelYgivenX P hpos) ProbDist.uniform)
    {R₁ : ℝ} (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 (Fintype.card X : ℝ)) :
    siErrorExponent P R₁ ≤ hatE1 P := by
  have h2 := lem_envelope_equiv P hpos
  rw [h2.1]
  set W := condChannelYgivenX P hpos
  obtain ⟨Qn, hQn_mem, hQn_tend⟩ := exists_types_tendsto (ProbDist.uniform : ProbDist X)
  unfold siErrorExponent
  refine csSup_le ⟨0, zero_mem_siExpSet P R₁⟩ ?_
  intro E hE
  -- Show `E - D(U_X ‖ P_X) ≤ Ē_cc(W, U_X, r)` for `r = (log₂|X| - R₁) / 2 > 0`
  set r := (log2 (Fintype.card X : ℝ) - R₁) / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  have hmem_cc : E - klDivergence (ProbDist.uniform : ProbDist X) P.fst ≤
      upperCCReliability W ProbDist.uniform r := by
    -- We show `E - D(U_X ‖ P_X)` belongs to the `upperCCReliability` set!
    have hbdd_cc : BddAbove { E' : ℝ | ∃ (Qn' : ℕ → ProbDist X),
        (∀ x : X, Filter.Tendsto (fun n => (Qn' n).pmf x) Filter.atTop
          (nhds ((ProbDist.uniform : ProbDist X).pmf x))) ∧
        ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
          Qn' n ∈ typesSet X hn ∧
          ccMinError W n (Qn' n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤
            (2 : ℝ) ^ (-(n : ℝ) * (E' - ε)) } := by
      -- Bounded above by `-log₂(wMin W)` (every 2-message code has error ≥ `(wMin W)^n / 2`? Actually
      -- let's just note: `E' ≤ E_0` follows from `upperCCReliability` or we can prove `BddAbove` cleanly!)
      -- Actually, for any `Qn'`, `M = ⌈2^{nr}⌉ ≥ 2` for large `n`, and for any 2 distinct messages `m₁ ≠ m₂`,
      -- `err(m₁) + err(m₂) ≥ 2 * mlPairError ≥ (wMin W)^n`! So `avg ≥ (wMin W)^n / M`? Even simpler:
      -- `∀ m, err m ≥ (wMin W)^n` when `m ≠ dec(y₀)`! Since `M ≥ 2`, at most 1 message has `dec(y₀) = m`,
      -- so at least `M - 1 ≥ M / 2` messages misdecode `y₀`, giving `dmcAvgError ≥ (1/2) * (wMin W)^n`!
      refine ⟨-log2 (wMin W), ?_⟩
      rintro E' ⟨Qn', _, hE'⟩
      by_contra hgt; push Not at hgt
      set δ := (E' - (-log2 (wMin W))) / 2 with hδ_def
      have hδpos : 0 < δ := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / r) (1 / δ))
      obtain ⟨n, hnN, hn_pos_nat, hQn'_mem, hcc_le⟩ := hE' δ hδpos (max N 1)
      set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
      have hM2 : 2 ≤ M := by
        have hn_gt : 2 / r < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN)
          (by exact_mod_cast le_trans (le_max_left _ _) hnN)
        have hnr : 1 < (n : ℝ) * r := by
          have := (div_lt_iff₀ hr_pos).mp hn_gt; linarith
        have h2lt : (2 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r) := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hnr
        have : (2 : ℝ) < (M : ℝ) := lt_of_lt_of_le h2lt (Nat.le_ceil _)
        exact_mod_cast this.le
      have hlow_err : (1 / 2 : ℝ) * (wMin W) ^ n ≤ ccMinError W n (Qn' n) M := by
        have hne_code : ({ e : ℝ | ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
            (∀ m : Fin M, ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * (Qn' n).pmf a) ∧
            e = dmcAvgError W n M enc dec }).Nonempty := by
          rw [typesSet, Finset.mem_image] at hQn'_mem
          rcases hQn'_mem with ⟨x₀, _, hx₀_eq⟩
          refine ⟨dmcAvgError W n M (fun _ => x₀) (fun _ => ⟨0, by omega⟩),
            fun _ => x₀, fun _ => ⟨0, by omega⟩, fun _ a => ?_, rfl⟩
          have hpmf := congrArg (fun D : ProbDist X => D.pmf a) hx₀_eq
          change (typeCount x₀ a : ℝ) / (n : ℝ) = (Qn' n).pmf a at hpmf
          rw [← hpmf]; field_simp [Nat.cast_ne_zero.mpr hn_pos_nat.ne']
        unfold ccMinError
        refine le_csInf hne_code ?_
        rintro e ⟨enc, dec, _, rfl⟩
        unfold dmcAvgError
        simp only [show M ≠ 0 by omega, ↓reduceIte, one_div_mul_eq_div]
        let y₀ : Fin n → Y := fun _ => Classical.arbitrary Y
        have hsum_ge : ((M - 1 : ℕ) : ℝ) * (wMin W) ^ n ≤
            ∑ m : Fin M, ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0 := by
          have h1 : ∀ m ∈ Finset.univ.erase (dec y₀),
              (wMin W) ^ n ≤ ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0 := by
            intro m hm
            have hne_m : dec y₀ ≠ m := (Finset.ne_of_mem_erase hm).symm
            calc (wMin W) ^ n = ∏ _i : Fin n, wMin W := by simp
              _ ≤ ∏ i : Fin n, W.trans (enc m i) (y₀ i) :=
                  Finset.prod_le_prod₀ (fun _ _ => (wMin_pos W (fun x y => div_pos (hpos x y)
                    (probDist_fst_pos P hpos x))).le) fun i _ => wMin_le W _ _
              _ = (if dec y₀ ≠ m then (W.power n).trans (enc m) y₀ else 0) := by simp [hne_m, DMC.power]
              _ ≤ ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0 :=
                  Finset.single_le_sum
                    (f := fun y : Fin n → Y => if dec y ≠ m then (W.power n).trans (enc m) y else 0)
                    (fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl)
                    (Finset.mem_univ y₀)
          calc ((M - 1 : ℕ) : ℝ) * (wMin W) ^ n
              = ∑ _m ∈ Finset.univ.erase (dec y₀), (wMin W) ^ n := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ m ∈ Finset.univ.erase (dec y₀),
                  ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0 :=
                Finset.sum_le_sum h1
            _ ≤ ∑ m : Fin M, ∑ y : Fin n → Y,
                  if dec y ≠ m then (W.power n).trans (enc m) y else 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun m => Finset.sum_nonneg fun y _ => by
                  split_ifs; exact (W.power n).nonneg _ _; exact le_rfl
        have hM_half : (1 / 2 : ℝ) * (M : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
          linarith
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ hMpos]
        have hw_nn : 0 ≤ (wMin W) ^ n := pow_nonneg (wMin_pos W (fun x y => div_pos (hpos x y)
          (probDist_fst_pos P hpos x))).le n
        nlinarith
      have hcontra := le_trans hlow_err hcc_le
      have hwpos : 0 < wMin W := wMin_pos W (fun x y => div_pos (hpos x y) (probDist_fst_pos P hpos x))
      have hlog := log2_le_log2 (by positivity) hcontra
      rw [log2_mul (by norm_num) (pow_pos hwpos n), log2_pow, log2_two_rpow,
        log2_div one_pos two_pos, log2_two] at hlog
      have hlog1 : log2 1 = 0 := by simp [log2]
      rw [hlog1] at hlog
      have hn_gt : 1 / δ < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN)
        (by exact_mod_cast le_trans (le_max_left _ _) hnN)
      have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδpos).mp hn_gt
      have hEd : E' - δ = -log2 (wMin W) + δ := by dsimp only [δ]; ring
      rw [hEd] at hlog
      nlinarith
    refine le_csSup hbdd_cc ⟨Qn, hQn_tend, ?_⟩
    intro ε hε N
    have hUpos : ∀ x : X, 0 < (ProbDist.uniform : ProbDist X).pmf x := fun _ => by
      unfold ProbDist.uniform; positivity
    have hsu : shannonEntropy (ProbDist.uniform : ProbDist X) = log2 (Fintype.card X : ℝ) := by
      have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      unfold shannonEntropy negPLogP ProbDist.uniform
      have h1 : ¬ ((1 : ℝ) / (Fintype.card X : ℝ) ≤ 0) := not_le.mpr (by positivity)
      simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [log2_div one_pos hXpos]; simp only [log2, Real.log_one, zero_div]
      field_simp [hXpos.ne']; ring
    have hH_tend : Filter.Tendsto (fun n => shannonEntropy (Qn n)) Filter.atTop
        (nhds (log2 (Fintype.card X : ℝ))) :=
      hsu ▸ tendsto_shannonEntropy_of_pos hUpos hQn_tend
    have hD_tend : Filter.Tendsto (fun n => klDivergence (Qn n) P.fst) Filter.atTop
        (nhds (klDivergence (ProbDist.uniform : ProbDist X) P.fst)) :=
      tendsto_klDivergence_of_pos hUpos (probDist_fst_pos P hpos) hQn_tend
    -- Pick `n ≥ N` large enough for all asymptotic inequalities
    rcases hE (ε / 4) (by linarith) with ⟨N_E, hNE⟩
    have hH_ev : ∀ᶠ n : ℕ in Filter.atTop, log2 (Fintype.card X : ℝ) - r / 2 ≤ shannonEntropy (Qn n) :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hH_tend (r / 2) (by linarith))).mono fun n hn => by
        rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).1]
    have hD_ev : ∀ᶠ n : ℕ in Filter.atTop,
        klDivergence (Qn n) P.fst ≤ klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 4 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hD_tend (ε / 4) (by linarith))).mono fun n hn => by
        rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).2]
    -- `log₂(2 * (n + 1)^|X|) / n → 0`
    have hpoly_ev : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧
        (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ Fintype.card X ≤ (2 : ℝ) ^ ((n : ℝ) * min (r / 2) (ε / 4)) := by
      set c := min (r / 2) (ε / 4)
      have hc : 0 < c := lt_min (by linarith) (by linarith)
      have hlim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ Fintype.card X / ((2 : ℝ) ^ c) ^ n)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ Fintype.card X) / ((2 : ℝ) ^ c) ^ n)
            Filter.atTop (nhds 0) := by
          have hb : 1 < (2 : ℝ) ^ c := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hc
          simpa using tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card X) hb
        have hshift := h1.comp (Filter.tendsto_add_atTop_nat 1)
        refine Filter.Tendsto.congr (fun n => ?_) (by simpa [mul_zero] using hshift.const_mul ((2 : ℝ) ^ c))
        · simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
          field_simp [(Real.rpow_pos_of_pos two_pos c).ne']
      have hlt := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num))).and
        (Filter.eventually_ge_atTop 1)
      refine hlt.mono fun n ⟨hn, hn1⟩ => ⟨hn1, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
      have hpow_eq : ((2 : ℝ) ^ c) ^ n = (2 : ℝ) ^ ((n : ℝ) * c) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      rw [hpow_eq, div_lt_iff₀ (by positivity)] at hn
      linarith
    rcases Filter.eventually_atTop.mp (hH_ev.and (hD_ev.and hpoly_ev)) with ⟨N₀, hN₀⟩
    set n := max N (max N_E N₀)
    have hnN : N ≤ n := le_max_left _ _
    have hnNE : N_E ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    rcases hN₀ n hnN₀ with ⟨hH_ge, hD_le, ⟨hn1, hpoly_le⟩⟩
    have hn_pos_nat : 0 < n := by omega
    refine ⟨n, hnN, hn_pos_nat, hQn_mem n hn_pos_nat, ?_⟩
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set Mmin := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hMmin_pos : 1 ≤ Mmin := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    -- Verify `2 * M₁ * (Mmin - 1) ≤ |T_n(Qn n)|`
    have hsize : 2 * M₁ * (Mmin - 1) ≤ (typeClass hn_pos_nat (Qn n)).card := by
      have hT_ge := typeClass_card_ge hn_pos_nat (hQn_mem n hn_pos_nat)
      have hM₁_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
          Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hR₁_nonneg)
        have h2 : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
          Nat.floor_le (by positivity)
        have : (M₁ : ℝ) = max (1 : ℝ) (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) := by
          simp [M₁, Nat.cast_max]
        rw [this]; exact max_le h1 h2
      have hMmin_sub : ((Mmin - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := by
        rw [Nat.cast_sub hMmin_pos, Nat.cast_one]
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r))
        linarith
      have hprod_le : ((2 * M₁ * (Mmin - 1) : ℕ) : ℝ) ≤ ((typeClass hn_pos_nat (Qn n)).card : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        calc (2 : ℝ) * (M₁ : ℝ) * ((Mmin - 1 : ℕ) : ℝ)
            ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * r) := by
              have : (M₁ : ℝ) * ((Mmin - 1 : ℕ) : ℝ) ≤
                  (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * r) :=
                mul_le_mul hM₁_le hMmin_sub (by positivity) (by positivity)
              linarith
          _ = 2 * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r)) := by
              rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (Qn n)) / ((n + 1 : ℕ) : ℝ) ^ Fintype.card X := by
              rw [le_div_iff₀ (by positivity)]
              have hpoly1 : 2 * ((n + 1 : ℕ) : ℝ) ^ Fintype.card X ≤ (2 : ℝ) ^ ((n : ℝ) * (r / 2)) :=
                le_trans hpoly_le (Real.rpow_le_rpow_of_exponent_le one_le_two
                  (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n)))
              calc 2 * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r)) * ((n + 1 : ℕ) : ℝ) ^ Fintype.card X
                  = (2 * ((n + 1 : ℕ) : ℝ) ^ Fintype.card X) * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r)) := by ring
                _ ≤ (2 : ℝ) ^ ((n : ℝ) * (r / 2)) * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r)) :=
                    mul_le_mul_of_nonneg_right hpoly1 (by positivity)
                _ = (2 : ℝ) ^ ((n : ℝ) * (R₁ + r + r / 2)) := by
                    rw [← Real.rpow_add two_pos]; congr 1; ring
                _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (Qn n)) := by
                    refine Real.rpow_le_rpow_of_exponent_le one_le_two
                      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
                    dsimp only [r] at hH_ge ⊢; linarith
          _ ≤ ((typeClass hn_pos_nat (Qn n)).card : ℝ) := by
              simpa [div_eq_inv_mul, Nat.cast_add, Nat.cast_one] using hT_ge
      exact_mod_cast hprod_le
    have hbin := siMinError_ge_typeClass_ccMinError P hpos hn_pos_nat (hQn_mem n hn_pos_nat)
      hM₁_pos hMmin_pos hsize
    have hsi_up := hNE n hnNE
    dsimp only at hsi_up
    have hPT_ge := typeClass_prob_ge hn_pos_nat (hQn_mem n hn_pos_nat) P.fst
      (fun a h => absurd h (probDist_fst_pos P hpos a).ne')
    have hPT_ge' : (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst) /
        ((n + 1 : ℕ) : ℝ) ^ Fintype.card X ≤
        ∑ x ∈ typeClass hn_pos_nat (Qn n), ∏ i : Fin n, P.fst.pmf (x i) := by
      simpa [div_eq_inv_mul, neg_mul, Nat.cast_add, Nat.cast_one, iidDist] using hPT_ge
    have hfac_ge : (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 2)) ≤
        (1 / 2 : ℝ) * ∑ x ∈ typeClass hn_pos_nat (Qn n), ∏ i : Fin n, P.fst.pmf (x i) := by
      have hpoly2 : 2 * ((n + 1 : ℕ) : ℝ) ^ Fintype.card X ≤ (2 : ℝ) ^ ((n : ℝ) * (ε / 4)) :=
        le_trans hpoly_le (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hPT_ge' (by norm_num))
      rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 2)) *
            (((n + 1 : ℕ) : ℝ) ^ Fintype.card X * 2)
          = (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 2)) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ Fintype.card X) := by ring
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 2)) *
            (2 : ℝ) ^ ((n : ℝ) * (ε / 4)) :=
            mul_le_mul_of_nonneg_left hpoly2 (by positivity)
        _ = (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 4)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hcc_nn : 0 ≤ ccMinError W n (Qn n) Mmin := by
      unfold ccMinError
      by_cases hne : ({ e : ℝ | ∃ (enc : Fin Mmin → Fin n → X) (dec : (Fin n → Y) → Fin Mmin),
          (∀ m : Fin Mmin, ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * (Qn n).pmf a) ∧
          e = dmcAvgError W n Mmin enc dec }).Nonempty
      · exact le_csInf hne (by rintro e ⟨enc, dec, _, rfl⟩; exact dmcAvgError_nonneg W n Mmin enc dec)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    have hmul_le : (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 2)) *
        ccMinError W n (Qn n) Mmin ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε / 4)) :=
      le_trans (mul_le_mul_of_nonneg_right hfac_ge hcc_nn) (le_trans hbin hsi_up)
    have hdiv_le := (le_div_iff₀' (by positivity : (0 : ℝ) <
      (2 : ℝ) ^ (-(n : ℝ) * (klDivergence (ProbDist.uniform : ProbDist X) P.fst + ε / 2)))).mpr hmul_le
    refine le_trans hdiv_le ?_
    rw [← Real.rpow_sub two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hle_env := hcc.bound r hr_pos
  linarith

/-- **Theorem 1(a) (Two-encoder converse, general):**
    Conditional on `ZeroRateCCConverse` on both sides, `E_SW(P, R₁, R₂) ≤ min(Ê₁(P), Ê₂(P))`
    and `E_↗(P) ≤ min(Ê₁(P), Ê₂(P))`. -/
theorem thm1a_general_sw [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    (hX : 2 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y)
    (hccX : ZeroRateCCConverse (condChannelYgivenX P hpos) ProbDist.uniform)
    (hccY : ZeroRateCCConverse (condChannelXgivenY P hpos) ProbDist.uniform) :
    (∀ R₁ R₂ : ℝ, 0 ≤ R₁ → R₁ < log2 (Fintype.card X : ℝ) →
      0 ≤ R₂ → R₂ < log2 (Fintype.card Y : ℝ) →
      slepianWolfErrorExponent P R₁ R₂ ≤ min (hatE1 P) (hatE2 P)) ∧
    swCornerLimit P ≤ min (hatE1 P) (hatE2 P) := by
  have hpt : ∀ R₁ R₂ : ℝ, 0 ≤ R₁ → R₁ < log2 (Fintype.card X : ℝ) →
      0 ≤ R₂ → R₂ < log2 (Fintype.card Y : ℝ) →
      slepianWolfErrorExponent P R₁ R₂ ≤ min (hatE1 P) (hatE2 P) := by
    intro R₁ R₂ h10 h1lt h20 h2lt
    refine le_min ?_ ?_
    · exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hpos h10 h1lt)
        (thm1a_general_si P hpos hccX h10 h1lt)
    · rw [← slepianWolfErrorExponent_swap P R₁ R₂]
      exact le_trans (slepianWolfErrorExponent_le_siErrorExponent (swapDist P) (fun y x => hpos x y) h20 h2lt)
        (thm1a_general_si (swapDist P) (fun y x => hpos x y) hccY h20 h2lt)
  refine ⟨hpt, ?_⟩
  unfold swCornerLimit
  have hlogX : 0 < log2 (Fintype.card X : ℝ) := by
    simpa [log2] using log2_lt_log2 one_pos (show (1 : ℝ) < (Fintype.card X : ℝ) by exact_mod_cast (by omega : 1 < Fintype.card X))
  have hlogY : 0 < log2 (Fintype.card Y : ℝ) := by
    simpa [log2] using log2_lt_log2 one_pos (show (1 : ℝ) < (Fintype.card Y : ℝ) by exact_mod_cast (by omega : 1 < Fintype.card Y))
  refine csSup_le ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, hlogX, le_rfl, hlogY, rfl⟩ ?_
  rintro E ⟨R₁, R₂, h10, h1lt, h20, h2lt, rfl⟩
  exact hpt R₁ R₂ h10 h1lt h20 h2lt

/-- **Theorem 1(a) (Self-contained binary converse, unconditional):**
    When `|X| = 2`, `E_SW(P, R₁, R₂) ≤ E_SI(P, R₁) ≤ E₁*(P) = Ê₁(P)` holds unconditionally
    without any cited input. -/
theorem thm1a_binary_si [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y)) (hX : Fintype.card X = 2)
    {R₁ : ℝ} (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 (Fintype.card X : ℝ)) :
    haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    siErrorExponent P R₁ ≤ E1Star P := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hWpos : ∀ x y, 0 < (condChannelYgivenX P hpos).trans x y :=
    fun x y => div_pos (hpos x y) (probDist_fst_pos P hpos x)
  have hcc := zeroRateCCConverse_of_card_two (condChannelYgivenX P hpos) hWpos hX ProbDist.uniform
  have hle := thm1a_general_si P hpos hcc hR₁_nonneg hR₁_lt
  rwa [hatE1_eq_E1Star_of_card_two P hpos hX] at hle

theorem thm1a_binary_sw [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y)) (hX : Fintype.card X = 2)
    {R₁ R₂ : ℝ} (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 (Fintype.card X : ℝ)) :
    haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    slepianWolfErrorExponent P R₁ R₂ ≤ E1Star P := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hpos hR₁_nonneg hR₁_lt)
    (thm1a_binary_si P hpos hX hR₁_nonneg hR₁_lt)

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
