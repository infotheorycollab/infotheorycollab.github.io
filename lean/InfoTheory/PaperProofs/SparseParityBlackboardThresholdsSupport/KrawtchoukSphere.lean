import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.SublinearUpper

/-! Theorem 3(2): Non-asymptotic Krawtchouk sphere-code lower bound
`ln F_b(n, k) ≥ G(2A, k) - ln max(ℓ, 1) - 6`. -/

open Finset Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Part 1: Hamming sphere and Krawtchouk symmetry -/

/-- The radius-`t` Hamming sphere in `Fin d → Bool` (vectors with exactly `t` `true` coordinates). -/
def hammingSphere (d t : ℕ) : Finset (Fin d → Bool) :=
  univ.filter (fun e => (univ.filter (fun i : Fin d => e i = true)).card = t)

/-- The cardinality of the radius-`t` Hamming sphere is `C(d, t)`. -/
theorem hammingSphere_card (d t : ℕ) : (hammingSphere d t).card = d.choose t := by
  classical
  have h : d.choose t = ((univ : Finset (Fin d)).powersetCard t).card := by simp
  rw [h]
  refine Finset.card_bij (fun e _ => univ.filter (fun i : Fin d => e i = true)) ?_ ?_ ?_
  · intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp he).2⟩
  · intro e₁ _ e₂ _ h
    ext i
    have hi : i ∈ univ.filter (fun j : Fin d => e₁ j = true) ↔
        i ∈ univ.filter (fun j : Fin d => e₂ j = true) := by rw [h]
    simp only [mem_filter, mem_univ, true_and] at hi
    cases h1 : e₁ i <;> cases h2 : e₂ i <;> simp_all
  · intro S hS
    refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
    · simp only [hammingSphere, mem_filter, mem_univ, true_and]
      have hfilt : univ.filter (fun i : Fin d => decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [hfilt]
      exact (mem_powersetCard.mp hS).2
    · ext i; simp

/-- Normalized Krawtchouk average `q_j` on the radius-`t` Hamming sphere. -/
def qSphere (d t j : ℕ) : ℝ :=
  (∑ e ∈ hammingSphere d t, walsh (univ.filter (fun i : Fin d => i.val < j)) e) / (d.choose t : ℝ)

private theorem card_filter_fin_lt {d m : ℕ} (hm : m ≤ d) :
    (univ.filter (fun i : Fin d => i.val < m)).card = m := by
  have h : m = (univ : Finset (Fin m)).card := by simp
  conv_rhs => rw [h]
  refine Finset.card_bij
    (fun (i : Fin d) (hi : i ∈ univ.filter (fun i : Fin d => i.val < m)) =>
      (⟨i.val, (mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    refine ⟨⟨j.val, j.isLt.trans_le hm⟩, ?_, by ext; rfl⟩
    simp [j.isLt]

/-- Coordinate symmetry: for any `j`-subset `T ⊆ Fin d`, the Walsh sum over `hammingSphere d t`
equals `C(d, t) * qSphere d t j`. -/
theorem hammingSphere_walsh_sum {d t : ℕ} (ht : t ≤ d) (T : Finset (Fin d)) :
    ∑ e ∈ hammingSphere d t, walsh T e = (d.choose t : ℝ) * qSphere d t T.card := by
  classical
  have hpos : (0 : ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos ht
  unfold qSphere
  rw [mul_div_cancel₀ _ hpos.ne']
  let U : Finset (Fin d) := univ.filter (fun i : Fin d => i.val < T.card)
  have hUcard : U.card = T.card :=
    card_filter_fin_lt ((card_le_univ T).trans (by simp))
  -- Construct permutation σ mapping T to U
  have hcomp_card : (univ \ T).card = (univ \ U).card := by
    simp [Finset.card_sdiff, hUcard]
  let eTU : ↥T ≃ ↥U := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hUcard.symm)
  let eComp : ↥(univ \ T) ≃ ↥(univ \ U) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp_card)
  let σ : Equiv.Perm (Fin d) :=
    { toFun := fun i => if h : i ∈ T then (eTU ⟨i, h⟩).1
        else (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1
      invFun := fun j => if h : j ∈ U then (eTU.symm ⟨j, h⟩).1
        else (eComp.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ T
        · simp only [h, ↓reduceDIte, (eTU ⟨i, h⟩).2]
          exact congrArg Subtype.val (eTU.symm_apply_apply ⟨i, h⟩)
        · have hnotU : (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1 ∉ U :=
            (mem_sdiff.mp (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).2).2
          simp only [h, ↓reduceDIte, hnotU]
          exact congrArg Subtype.val (eComp.symm_apply_apply ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
      right_inv := fun j => by
        by_cases h : j ∈ U
        · simp only [h, ↓reduceDIte, (eTU.symm ⟨j, h⟩).2]
          exact congrArg Subtype.val (eTU.apply_symm_apply ⟨j, h⟩)
        · have hnotT : (eComp.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).1 ∉ T :=
            (mem_sdiff.mp (eComp.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).2).2
          simp only [h, ↓reduceDIte, hnotT]
          exact congrArg Subtype.val (eComp.apply_symm_apply ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩) }
  have hσT : T.map σ.toEmbedding = U := by
    ext j
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      exact (eTU ⟨i, hi⟩).2
    · intro hj
      refine ⟨(eTU.symm ⟨j, hj⟩).1, (eTU.symm ⟨j, hj⟩).2, ?_⟩
      simp only [σ, Equiv.coe_fn_mk, (eTU.symm ⟨j, hj⟩).2, ↓reduceDIte]
      exact congrArg Subtype.val (eTU.apply_symm_apply ⟨j, hj⟩)
  refine Finset.sum_bij (fun e _ => fun j => e (σ.symm j)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [hammingSphere, mem_filter, mem_univ, true_and] at he ⊢
    rw [← he]
    refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ h; exact σ.symm.injective h
    · intro i hi
      refine ⟨σ i, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; simpa using hi
  · intro e₁ _ e₂ _ h
    ext i
    have := congrFun h (σ i)
    simpa using this
  · intro e' he'
    refine ⟨fun i => e' (σ i), ?_, by ext j; simp⟩
    simp only [hammingSphere, mem_filter, mem_univ, true_and] at he' ⊢
    rw [← he']
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; simpa using hj
  · intro e _
    change walsh T e = walsh U (fun j => e (σ.symm j))
    rw [← hσT]
    unfold walsh
    rw [Finset.prod_map]
    apply prod_congr rfl
    intro i _
    simp

@[simp] theorem qSphere_zero {d t : ℕ} (ht : t ≤ d) : qSphere d t 0 = 1 := by
  unfold qSphere
  have hpos : (0 : ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos ht
  have hemp : (univ.filter (fun i : Fin d => i.val < 0)) = ∅ := by ext i; simp
  rw [hemp]
  simp only [walsh, prod_empty, sum_const, hammingSphere_card, nsmul_eq_mul, mul_one]
  exact div_self hpos.ne'

/-! ### Part 2: Krawtchouk 3-term recurrence and ratio induction -/

/-- Normalized symmetric Krawtchouk sequence `v_j = √C(d, j) * q_j`. -/
def vSphere (d t j : ℕ) : ℝ := Real.sqrt (d.choose j : ℝ) * qSphere d t j

/-- Recurrence coefficient `a_j = √(j * (d - j + 1))`. -/
def aSphere (d j : ℕ) : ℝ := Real.sqrt ((j : ℝ) * ((d : ℝ) - j + 1))

/-- Three-term Krawtchouk recurrence for `qSphere`:
`(d - 2t) q_{j-1} = (d - j + 1) q_j + (j - 1) q_{j-2}` for `1 ≤ j ≤ d`. -/
theorem qSphere_recurrence {d t j : ℕ} (ht : t ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    ((d : ℝ) - 2 * t) * qSphere d t (j - 1) =
      ((d : ℝ) - j + 1) * qSphere d t j + ((j : ℝ) - 1) * qSphere d t (j - 2) := by
  classical
  have hpos : (0 : ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos ht
  let U : Finset (Fin d) := univ.filter (fun i : Fin d => i.val < j - 1)
  have hUcard : U.card = j - 1 := card_filter_fin_lt (by omega)
  have hsum_sign : ∀ e ∈ hammingSphere d t, ∑ i : Fin d, sign (e i) = (d : ℝ) - 2 * t := by
    intro e he
    have hcard_t : (univ.filter (fun i : Fin d => e i = true)).card = t := (mem_filter.mp he).2
    have hdisj : Disjoint (univ.filter (fun i : Fin d => e i = true))
        (univ.filter (fun i : Fin d => e i = false)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
    have hunion : univ.filter (fun i : Fin d => e i = true) ∪
        univ.filter (fun i : Fin d => e i = false) = univ := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases e i <;> simp
    have hsplit : ∑ i : Fin d, sign (e i) =
        (∑ _i ∈ univ.filter (fun i : Fin d => e i = true), (-1 : ℝ)) +
        (∑ _i ∈ univ.filter (fun i : Fin d => e i = false), (1 : ℝ)) := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · apply sum_congr rfl; intro i hi; simp [sign, (mem_filter.mp hi).2]
      · apply sum_congr rfl; intro i hi; simp [sign, (mem_filter.mp hi).2]
    rw [hsplit]
    have hcard_f : (univ.filter (fun i : Fin d => e i = false)).card = d - t := by
      have htot : (univ.filter (fun i : Fin d => e i = true)).card +
          (univ.filter (fun i : Fin d => e i = false)).card = d := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
      omega
    simp only [sum_const, nsmul_eq_mul, hcard_t, hcard_f, mul_neg_one, mul_one]
    rw [Nat.cast_sub ht]; ring
  have hmul_pt (e : Fin d → Bool) (he : e ∈ hammingSphere d t) :
      ((d : ℝ) - 2 * t) * walsh U e =
        (∑ i ∈ univ \ U, walsh (insert i U) e) + ∑ i ∈ U, walsh (U.erase i) e := by
    rw [← hsum_sign e he, sum_mul]
    have hunion : (univ \ U) ∪ U = univ := Finset.sdiff_union_of_subset (subset_univ U)
    conv_lhs => rw [← hunion, Finset.sum_union disjoint_sdiff_self_left]
    congr 1
    · apply sum_congr rfl; intro i hi
      have hni : i ∉ U := (mem_sdiff.mp hi).2
      unfold walsh
      rw [Finset.prod_insert hni]
    · apply sum_congr rfl; intro i hi
      unfold walsh
      rw [← Finset.mul_prod_erase U (fun x => sign (e x)) hi, ← mul_assoc, ← sq, sign_sq, one_mul]
  have htot :
      ((d : ℝ) - 2 * t) * ∑ e ∈ hammingSphere d t, walsh U e =
        (∑ i ∈ univ \ U, ∑ e ∈ hammingSphere d t, walsh (insert i U) e) +
        (∑ i ∈ U, ∑ e ∈ hammingSphere d t, walsh (U.erase i) e) := by
    rw [mul_sum]
    calc
      ∑ e ∈ hammingSphere d t, ((d : ℝ) - 2 * t) * walsh U e
          = ∑ e ∈ hammingSphere d t,
              ((∑ i ∈ univ \ U, walsh (insert i U) e) + ∑ i ∈ U, walsh (U.erase i) e) :=
        sum_congr rfl fun e he => hmul_pt e he
      _ = _ := by rw [sum_add_distrib, sum_comm, sum_comm (s := hammingSphere d t)]
  rw [hammingSphere_walsh_sum ht U, hUcard] at htot
  have hterm1 : ∑ i ∈ univ \ U, ∑ e ∈ hammingSphere d t, walsh (insert i U) e =
      ((d : ℝ) - j + 1) * ((d.choose t : ℝ) * qSphere d t j) := by
    have heach : ∀ i ∈ univ \ U, ∑ e ∈ hammingSphere d t, walsh (insert i U) e =
        (d.choose t : ℝ) * qSphere d t j := by
      intro i hi
      rw [hammingSphere_walsh_sum ht (insert i U), Finset.card_insert_of_notMem (mem_sdiff.mp hi).2,
        hUcard, Nat.sub_add_cancel hj1]
    rw [sum_congr rfl heach, sum_const, Finset.card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin,
      hUcard, nsmul_eq_mul]
    have hsub : ((d - (j - 1) : ℕ) : ℝ) = (d : ℝ) - j + 1 := by
      rw [Nat.cast_sub (by omega : j - 1 ≤ d), Nat.cast_sub hj1, Nat.cast_one]; ring
    rw [hsub]
  have hterm2 : ∑ i ∈ U, ∑ e ∈ hammingSphere d t, walsh (U.erase i) e =
      ((j : ℝ) - 1) * ((d.choose t : ℝ) * qSphere d t (j - 2)) := by
    have heach : ∀ i ∈ U, ∑ e ∈ hammingSphere d t, walsh (U.erase i) e =
        (d.choose t : ℝ) * qSphere d t (j - 2) := by
      intro i hi
      rw [hammingSphere_walsh_sum ht (U.erase i), Finset.card_erase_of_mem hi, hUcard]
      rfl
    rw [sum_congr rfl heach, sum_const, hUcard, nsmul_eq_mul, Nat.cast_sub hj1, Nat.cast_one]
  rw [hterm1, hterm2] at htot
  have hcancel : (d.choose t : ℝ) * (((d : ℝ) - 2 * t) * qSphere d t (j - 1)) =
      (d.choose t : ℝ) * (((d : ℝ) - j + 1) * qSphere d t j + ((j : ℝ) - 1) * qSphere d t (j - 2)) := by
    linarith
  exact mul_left_cancel₀ hpos.ne' hcancel

/-- Symmetric Krawtchouk recurrence for `vSphere`:
`(d - 2t) v_{j-1} = a_j v_j + a_{j-1} v_{j-2}` for `1 ≤ j ≤ d`. -/
theorem vSphere_recurrence {d t j : ℕ} (ht : t ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    ((d : ℝ) - 2 * t) * vSphere d t (j - 1) =
      aSphere d j * vSphere d t j + aSphere d (j - 1) * vSphere d t (j - 2) := by
  have hq := qSphere_recurrence ht hj1 hjd
  have hmul := congrArg (fun x => Real.sqrt (d.choose (j - 1) : ℝ) * x) hq
  -- Simplify RHS terms using choose identities
  have h1 : Real.sqrt (d.choose (j - 1) : ℝ) * (((d : ℝ) - j + 1) * qSphere d t j) =
      aSphere d j * vSphere d t j := by
    unfold aSphere vSphere
    have hnat : d.choose j * j = d.choose (j - 1) * (d - (j - 1)) := by
      have := Nat.choose_succ_right_eq d (j - 1)
      rwa [Nat.sub_add_cancel hj1] at this
    have hreal : (d.choose j : ℝ) * (j : ℝ) = (d.choose (j - 1) : ℝ) * ((d : ℝ) - j + 1) := by
      have hcast : ((d.choose j * j : ℕ) : ℝ) = ((d.choose (j - 1) * (d - (j - 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j - 1 ≤ d), Nat.cast_sub hj1,
        Nat.cast_one] at hcast
      linarith
    have hdj_nn : 0 ≤ (d : ℝ) - j + 1 := by
      have : (j : ℝ) ≤ d := by exact_mod_cast hjd
      linarith
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    -- √C(d, j-1) * (d-j+1) = √(j*(d-j+1)) * √C(d, j)
    have hsqrt : Real.sqrt (d.choose (j - 1) : ℝ) * ((d : ℝ) - j + 1) =
        Real.sqrt ((j : ℝ) * ((d : ℝ) - j + 1)) * Real.sqrt (d.choose j : ℝ) := by
      conv_lhs => rw [← Real.sqrt_sq hdj_nn]
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
      congr 1
      calc
        (d.choose (j - 1) : ℝ) * ((d : ℝ) - j + 1) ^ 2
            = ((d.choose (j - 1) : ℝ) * ((d : ℝ) - j + 1)) * ((d : ℝ) - j + 1) := by ring
        _ = ((d.choose j : ℝ) * (j : ℝ)) * ((d : ℝ) - j + 1) := by rw [← hreal]
        _ = (j : ℝ) * ((d : ℝ) - j + 1) * (d.choose j : ℝ) := by ring
    calc
      Real.sqrt (d.choose (j - 1) : ℝ) * (((d : ℝ) - j + 1) * qSphere d t j)
          = (Real.sqrt (d.choose (j - 1) : ℝ) * ((d : ℝ) - j + 1)) * qSphere d t j := by ring
      _ = (Real.sqrt ((j : ℝ) * ((d : ℝ) - j + 1)) * Real.sqrt (d.choose j : ℝ)) * qSphere d t j := by
        rw [hsqrt]
      _ = _ := by ring
  have h2 : Real.sqrt (d.choose (j - 1) : ℝ) * (((j : ℝ) - 1) * qSphere d t (j - 2)) =
      aSphere d (j - 1) * vSphere d t (j - 2) := by
    by_cases hj2 : j = 1
    · subst hj2; simp [aSphere]
    · have hj_ge2 : 2 ≤ j := by omega
      unfold aSphere vSphere
      have hnat : d.choose (j - 1) * (j - 1) = d.choose (j - 2) * (d - (j - 2)) := by
        have := Nat.choose_succ_right_eq d (j - 2)
        rwa [show j - 2 + 1 = j - 1 by omega] at this
      have hreal : (d.choose (j - 1) : ℝ) * ((j : ℝ) - 1) =
          (d.choose (j - 2) : ℝ) * ((d : ℝ) - ((j - 1 : ℕ) : ℝ) + 1) := by
        have hcast : ((d.choose (j - 1) * (j - 1) : ℕ) : ℝ) =
            ((d.choose (j - 2) * (d - (j - 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
        have h1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        have h2 : ((d - (j - 2) : ℕ) : ℝ) = (d : ℝ) - ((j - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : j - 2 ≤ d), Nat.cast_sub (by omega : 2 ≤ j), h1]; push_cast; ring
        rw [Nat.cast_mul, Nat.cast_mul, h1, h2] at hcast
        exact hcast
      have hjm1_nn : 0 ≤ (j : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj1)
      have hdj_nn : 0 ≤ (d : ℝ) - ((j - 1 : ℕ) : ℝ) + 1 := by
        have : ((j - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : j - 1 ≤ d)
        linarith
      have hsqrt : Real.sqrt (d.choose (j - 1) : ℝ) * ((j : ℝ) - 1) =
          Real.sqrt (((j - 1 : ℕ) : ℝ) * ((d : ℝ) - ((j - 1 : ℕ) : ℝ) + 1)) *
            Real.sqrt (d.choose (j - 2) : ℝ) := by
        rw [← Real.sqrt_sq hjm1_nn, ← Real.sqrt_mul (Nat.cast_nonneg _),
          ← Real.sqrt_mul (by positivity), Nat.cast_sub hj1, Nat.cast_one]
        congr 1
        rw [Nat.cast_sub hj1, Nat.cast_one] at hreal
        calc
          (d.choose (j - 1) : ℝ) * ((j : ℝ) - 1) ^ 2
              = ((d.choose (j - 1) : ℝ) * ((j : ℝ) - 1)) * ((j : ℝ) - 1) := by ring
          _ = ((d.choose (j - 2) : ℝ) * ((d : ℝ) - ((j : ℝ) - 1) + 1)) * ((j : ℝ) - 1) := by rw [hreal]
          _ = ((j : ℝ) - 1) * ((d : ℝ) - ((j : ℝ) - 1) + 1) * (d.choose (j - 2) : ℝ) := by ring
      calc
        Real.sqrt (d.choose (j - 1) : ℝ) * (((j : ℝ) - 1) * qSphere d t (j - 2))
            = (Real.sqrt (d.choose (j - 1) : ℝ) * ((j : ℝ) - 1)) * qSphere d t (j - 2) := by ring
        _ = _ := by rw [hsqrt]; ring
  unfold vSphere at hmul ⊢
  rw [mul_add] at hmul
  dsimp only [vSphere] at h1 h2
  linarith [hmul, h1, h2]

/-- Ratio induction for `vSphere`: for `1 ≤ j ≤ ⌊A⌋` where `A = (d - 2t)² / (4d)`,
`v_j > 0` and `v_j ≥ exp(arcosh √(A/j)) * v_{j-1}`. -/
theorem krawtchouk_ratio_induction {d t : ℕ} (hd : 1 ≤ d) (ht : 2 * t < d) :
    let L : ℝ := (d : ℝ) - 2 * t
    let A : ℝ := L ^ 2 / (4 * d)
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ A →
      0 < vSphere d t j ∧
        Real.exp (Real.arcosh (Real.sqrt (A / j))) * vSphere d t (j - 1) ≤ vSphere d t j := by
  intro L A
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hL_pos : 0 < L := by
    dsimp [L]
    have : (2 * t : ℝ) < d := by exact_mod_cast ht
    linarith
  have hA_lt_d : A < d := by
    dsimp [A, L]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * d)]
    have hL_le : (d : ℝ) - 2 * t ≤ d := by linarith [show (0 : ℝ) ≤ 2 * t by positivity]
    nlinarith [hL_pos, hd_pos]
  have hR_eq (j : ℕ) (hj1 : 1 ≤ j) (hjA : (j : ℝ) ≤ A) :
      Real.exp (Real.arcosh (Real.sqrt (A / j))) =
        Real.sqrt (A / j) + Real.sqrt (A / j - 1) := by
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hge1 : 1 ≤ Real.sqrt (A / j) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hj_pos]; exact hjA
    unfold Real.arcosh
    rw [Real.sq_sqrt (by positivity), Real.exp_log (by positivity)]
  have hR_sum (j : ℕ) (hj1 : 1 ≤ j) (hjA : (j : ℝ) ≤ A) :
      Real.exp (Real.arcosh (Real.sqrt (A / j))) +
        (Real.exp (Real.arcosh (Real.sqrt (A / j))))⁻¹ = L / Real.sqrt ((j : ℝ) * d) := by
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [hR_eq j hj1 hjA]
    have hinv : (Real.sqrt (A / j) + Real.sqrt (A / j - 1))⁻¹ =
        Real.sqrt (A / j) - Real.sqrt (A / j - 1) := by
      apply inv_eq_of_mul_eq_one_right
      have hsq1 : Real.sqrt (A / j) ^ 2 = A / j := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (A / j - 1) ^ 2 = A / j - 1 :=
        Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hj_pos).2 hjA))
      nlinarith [hsq1, hsq2]
    rw [hinv]
    have h2 : 2 * Real.sqrt (A / j) = L / Real.sqrt ((j : ℝ) * d) := by
      dsimp [A]
      rw [div_div, Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL_pos.le,
        show 4 * (d : ℝ) * j = 2 ^ 2 * ((j : ℝ) * d) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      field_simp [(Real.sqrt_pos.mpr (mul_pos hj_pos hd_pos)).ne']
    linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1 hjA
    have hjd : j ≤ d := by
      have : (j : ℝ) < d := hjA.trans_lt hA_lt_d
      exact_mod_cast this.le
    have ht_le : t ≤ d := by omega
    have hrec := vSphere_recurrence ht_le hj1 hjd
    have hR_pos : 0 < Real.exp (Real.arcosh (Real.sqrt (A / j))) := Real.exp_pos _
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      simp only [Nat.sub_self, aSphere, Nat.cast_zero, zero_mul, Real.sqrt_zero,
        add_zero, Nat.cast_one, div_one, sub_self, one_mul, sub_add_cancel] at hrec ⊢
      have hv0 : vSphere d t 0 = 1 := by unfold vSphere; simp [qSphere_zero ht_le]
      rw [hv0, mul_one] at hrec
      have hv1_eq : vSphere d t 1 = L / Real.sqrt (d : ℝ) := by
        rw [eq_div_iff (Real.sqrt_pos.mpr hd_pos).ne', mul_comm]; exact hrec.symm
      have hsum1 := hR_sum 1 le_rfl (by simpa using hjA)
      simp only [Nat.cast_one, div_one, one_mul] at hsum1
      have hR1_pos : 0 < Real.exp (Real.arcosh (Real.sqrt A)) := Real.exp_pos _
      have hinv_pos : 0 < (Real.exp (Real.arcosh (Real.sqrt A)))⁻¹ := inv_pos.mpr hR1_pos
      rw [hv0, mul_one, hv1_eq, ← hsum1]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hmA : (m : ℝ) ≤ A := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        exact this.trans hjA
      obtain ⟨hvm_pos, hvm_ratio⟩ := ih m (Nat.lt_succ_self m) hm1 hmA
      have hR_decr : Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))) ≤
          Real.exp (Real.arcosh (Real.sqrt (A / m))) := by
        rw [hR_eq (m + 1) hj1 hjA, hR_eq m hm1 hmA]
        have hdiv_le : A / ((m + 1 : ℕ) : ℝ) ≤ A / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hm1)
            (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
        have h1 : Real.sqrt (A / (m + 1 : ℕ)) ≤ Real.sqrt (A / m) := Real.sqrt_le_sqrt hdiv_le
        have h2 : Real.sqrt (A / (m + 1 : ℕ) - 1) ≤ Real.sqrt (A / m - 1) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      -- Therefore v_{m-1} ≤ R_{m+1}⁻¹ * v_m
      have hprev_le : vSphere d t (m - 1) ≤
          (Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))))⁻¹ * vSphere d t m := by
        have hvm1_nn : 0 ≤ vSphere d t (m - 1) := by
          by_cases hm2 : m = 1
          · subst hm2; unfold vSphere; simp [qSphere_zero ht_le]
          · exact (ih (m - 1) (by omega) (by omega) (by
              have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
              exact this.trans hmA)).1.le
        have h1 : Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))) * vSphere d t (m - 1) ≤
            vSphere d t m :=
          (mul_le_mul_of_nonneg_right hR_decr hvm1_nn).trans hvm_ratio
        rw [inv_mul_eq_div, le_div_iff₀ hR_pos, mul_comm]
        exact h1
      -- Bounds on a_{m+1} and a_m: both ≤ √((m+1) * d)
      have hjm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * d := by positivity
      have ha_succ_pos : 0 < aSphere d (m + 1) := by
        unfold aSphere
        apply Real.sqrt_pos.mpr
        have : ((m + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hjd
        nlinarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity]
      have ha_succ_le : aSphere d (m + 1) ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * d) := by
        unfold aSphere
        apply Real.sqrt_le_sqrt
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hj1
        nlinarith
      have ha_m_le : aSphere d m ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * d) := by
        unfold aSphere
        apply Real.sqrt_le_sqrt
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      have ha_m_nn : 0 ≤ aSphere d m := Real.sqrt_nonneg _
      have hsum_succ := hR_sum (m + 1) hj1 hjA
      have hL_eq : L = Real.sqrt (((m + 1 : ℕ) : ℝ) * d) *
          (Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))) +
            (Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))))⁻¹) := by
        rw [hsum_succ, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hjm_pos).ne']
      -- From hrec: a_{m+1} * v_{m+1} = L * v_m - a_m * v_{m-1} ≥ √((m+1)d) * R_{m+1} * v_m ≥ a_{m+1} * R_{m+1} * v_m
      simp only [Nat.add_sub_cancel] at hrec ⊢
      have h1 : aSphere d m * vSphere d t (m - 1) ≤
          Real.sqrt (((m + 1 : ℕ) : ℝ) * d) *
            ((Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))))⁻¹ * vSphere d t m) := by
        calc
          aSphere d m * vSphere d t (m - 1)
              ≤ aSphere d m * ((Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))))⁻¹ * vSphere d t m) :=
            mul_le_mul_of_nonneg_left hprev_le ha_m_nn
          _ ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * d) *
                ((Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))))⁻¹ * vSphere d t m) :=
            mul_le_mul_of_nonneg_right ha_m_le (by positivity)
      have h2 : Real.sqrt (((m + 1 : ℕ) : ℝ) * d) *
            Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))) * vSphere d t m ≤
          aSphere d (m + 1) * vSphere d t (m + 1) := by
        have : aSphere d (m + 1) * vSphere d t (m + 1) =
            L * vSphere d t m - aSphere d m * vSphere d t (m - 1) := by
          have : m + 1 - 2 = m - 1 := by omega
          rw [this] at hrec; linarith
        rw [this, hL_eq]
        nlinarith [h1]
      have h3 : aSphere d (m + 1) *
            (Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))) * vSphere d t m) ≤
          aSphere d (m + 1) * vSphere d t (m + 1) := by
        have := mul_le_mul_of_nonneg_right ha_succ_le (mul_nonneg hR_pos.le hvm_pos.le)
        nlinarith [h2]
      have hratio : Real.exp (Real.arcosh (Real.sqrt (A / (m + 1 : ℕ)))) * vSphere d t m ≤
          vSphere d t (m + 1) := (mul_le_mul_iff_right₀ ha_succ_pos).mp h3
      exact ⟨(mul_pos hR_pos hvm_pos).trans_le hratio, hratio⟩

/-- Telescoped log lower bound on `vSphere d t ℓ ^ 2` for `1 ≤ ℓ ≤ ⌊A⌋`. -/
theorem vSphere_sq_log_lower {d t ℓ : ℕ} (hd : 1 ≤ d) (ht : 2 * t < d) (hℓ1 : 1 ≤ ℓ)
    (hℓA : (ℓ : ℝ) ≤ (((d : ℝ) - 2 * t) ^ 2 / (4 * d))) :
    2 * ∑ j ∈ Finset.Icc 1 ℓ,
      Real.arcosh (Real.sqrt ((((d : ℝ) - 2 * t) ^ 2 / (4 * d)) / j)) ≤
      log (vSphere d t ℓ ^ 2) := by
  let A : ℝ := ((d : ℝ) - 2 * t) ^ 2 / (4 * d)
  have hprod : ∀ m : ℕ, (m : ℝ) ≤ A →
      0 < vSphere d t m ∧
        Real.exp (∑ j ∈ Finset.Icc 1 m, Real.arcosh (Real.sqrt (A / j))) ≤ vSphere d t m := by
    intro m
    induction m with
    | zero =>
      intro _
      have hv0 : vSphere d t 0 = 1 := by
        have ht_le : t ≤ d := by omega
        unfold vSphere; simp [qSphere_zero ht_le]
      simp [hv0]
    | succ r ih =>
      intro hrA
      obtain ⟨hvr_pos, hvr_le⟩ := ih ((by exact_mod_cast Nat.le_succ r : (r : ℝ) ≤ (r + 1 : ℕ)).trans hrA)
      obtain ⟨hv1_pos, hv1_ratio⟩ := krawtchouk_ratio_induction hd ht (r + 1) (Nat.succ_pos r) hrA
      refine ⟨hv1_pos, ?_⟩
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Real.exp_add]
      calc
        Real.exp (Real.arcosh (Real.sqrt (A / (r + 1 : ℕ)))) *
            Real.exp (∑ j ∈ Finset.Icc 1 r, Real.arcosh (Real.sqrt (A / j)))
            ≤ Real.exp (Real.arcosh (Real.sqrt (A / (r + 1 : ℕ)))) * vSphere d t r :=
          mul_le_mul_of_nonneg_left hvr_le (Real.exp_pos _).le
        _ ≤ vSphere d t (r + 1) := by simpa using hv1_ratio
  obtain ⟨hv_pos, hv_le⟩ := hprod ℓ hℓA
  rw [Real.log_pow, Nat.cast_ofNat]
  have hlog : ∑ j ∈ Finset.Icc 1 ℓ, Real.arcosh (Real.sqrt (A / j)) ≤ log (vSphere d t ℓ) :=
    (Real.le_log_iff_exp_le hv_pos).mpr hv_le
  linarith

/-! ### Part 3: Probabilistic sphere-code construction for `F n k b` -/

private local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
private local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

private theorem sign_fold_xor {n : ℕ} (J : Finset (Fin n)) (x : Fin n → Bool) :
    sign (J.fold xor false (fun i => x i)) = walsh J x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [walsh, sign]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, walsh, Finset.prod_insert ha]
    have hxor : ∀ u v : Bool, sign (xor u v) = sign u * sign v := by
      intro u v; cases u <;> cases v <;> norm_num [sign]
    rw [hxor, ih]
    rfl

/-- Sphere-code energy lower bound:
`F_b(n, k) ≥ (1 - e^{-1/4}) * vSphere(d, t, ℓ)^2` whenever `b ≥ 2`, `1 ≤ d ≤ n`,
`t ≤ d`, `C(d, t) / 2^d ≥ 2^{-b}`, `ℓ ≤ d`, `ℓ ≤ k`, and `k - ℓ ≤ n - d`. -/
theorem sphere_code_F_lower {n k b d t ℓ : ℕ}
    (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : t ≤ d)
    (hp_ge : (1 : ℝ) / (2 : ℝ) ^ b ≤ (d.choose t : ℝ) / (2 : ℝ) ^ d)
    (hℓd : ℓ ≤ d) (hℓk : ℓ ≤ k) (hkl : k - ℓ ≤ n - d) :
    (1 - Real.exp (-(1 / 4 : ℝ))) * vSphere d t ℓ ^ 2 ≤ F n k b := by
  classical
  -- Choose D ⊆ Fin n of size d and J ⊆ univ \ D of size k - ℓ
  obtain ⟨D, _, hDcard⟩ := Finset.exists_subset_card_eq (show d ≤ (univ : Finset (Fin n)).card by simpa using hdn)
  have hcomp_card : k - ℓ ≤ (univ \ D).card := by
    rw [Finset.card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hDcard]; exact hkl
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcomp_card
  have hJD_disj : Disjoint J D := Finset.disjoint_of_subset_left hJsub disjoint_sdiff_self_left
  let eD : Fin d ≃ ↥D := (Fintype.equivFinOfCardEq (by simp [hDcard])).symm
  let K : ℕ := 2 ^ (b - 1) - 1
  have hK1 : 1 ≤ K := by
    have : 2 ≤ 2 ^ (b - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hK_card : (K + 1) * 2 = 2 ^ b := by
    have : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : K + 1 = 2 ^ (b - 1) := by omega
    rw [h1, ← pow_succ, show b - 1 + 1 = b by omega]
  let eB : Option (Fin K) × Bool ≃ Fin (2 ^ b) :=
    Fintype.equivFinOfCardEq (by simp [hK_card])
  -- Helper: Hamming distance on Fin d → Bool
  let inSphere (x c : Fin d → Bool) : Bool :=
    decide ((univ.filter (fun i : Fin d => xor (x i) (c i) = true)).card = t)
  let xD (z : Example n) : Fin d → Bool := fun i => z.1 (eD i)
  let wBit (z : Example n) : Bool := xor z.2 (J.fold xor false (fun i => z.1 i))
  let M_C (C : Fin K → (Fin d → Bool)) (z : Example n) : Option (Fin K) × Bool :=
    ((List.finRange K).find? (fun r => inSphere (xD z) (C r)), wBit z)
  -- Null probability p = C(d, t) / 2^d
  let p : ℝ := (d.choose t : ℝ) / (2 : ℝ) ^ d
  have hp_pos : 0 < p := div_pos (by exact_mod_cast Nat.choose_pos ht) (by positivity)
  have hp_le1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (by positivity)]
    have := hammingSphere_card d t
    rw [← this]
    have h1 : (hammingSphere d t).card ≤ Fintype.card (Fin d → Bool) := card_le_univ _
    simpa using (Nat.cast_le (α := ℝ)).mpr h1
  -- Average over all C : Fin K → (Fin d → Bool) of fourierEnergy k (M_C C)
  let cardC : ℝ := (Fintype.card (Fin K → (Fin d → Bool)) : ℝ)
  have hcardC_pos : 0 < cardC := by dsimp [cardC]; exact_mod_cast Fintype.card_pos
  have havg_le_F : (∑ C : Fin K → (Fin d → Bool), (1 / cardC) * fourierEnergy k (M_C C)) ≤ F n k b := by
    calc
      ∑ C, (1 / cardC) * fourierEnergy k (M_C C)
          ≤ ∑ _C : Fin K → (Fin d → Bool), (1 / cardC) * F n k b := by
            refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← fourierEnergy_relabel k (M_C C) eB.toEmbedding]
            exact fourierEnergy_le_F n k b (eB.toEmbedding ∘ M_C C)
      _ = F n k b := by
            rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
            dsimp [cardC]; field_simp [hcardC_pos.ne']
  -- For each T ⊆ D of size ℓ, let S_T = J ∪ T ∈ secrets n k
  let Tset : Finset (Finset (Fin n)) := D.powersetCard ℓ
  have hT_sub : Tset.image (fun T => J ∪ T) ⊆ secrets n k := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    obtain ⟨hTD, hTcard⟩ := mem_powersetCard.mp hT
    have hdisj : Disjoint J T := Finset.disjoint_of_subset_right hTD hJD_disj
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [Finset.card_union_of_disjoint hdisj, hJcard, hTcard, Nat.sub_add_cancel hℓk]⟩
  have hT_inj : Set.InjOn (fun T => J ∪ T) (Tset : Set (Finset (Fin n))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 : Disjoint J T₁ := Finset.disjoint_of_subset_right (mem_powersetCard.mp hT₁).1 hJD_disj
    have h2 : Disjoint J T₂ := Finset.disjoint_of_subset_right (mem_powersetCard.mp hT₂).1 hJD_disj
    ext x
    constructor
    · intro hx
      have hx' : x ∈ J ∪ T₂ := by rw [← heq]; exact mem_union_right J hx
      rcases mem_union.mp hx' with hJ | hT₂'
      · exact absurd hx (Finset.disjoint_left.mp h1 hJ)
      · exact hT₂'
    · intro hx
      have hx' : x ∈ J ∪ T₁ := by rw [heq]; exact mem_union_right J hx
      rcases mem_union.mp hx' with hJ | hT₁'
      · exact absurd hx (Finset.disjoint_left.mp h2 hJ)
      · exact hT₁'
  -- For each T ∈ Tset, lower bound the C-average of messageEnergy (labeledWalsh (J ∪ T)) (M_C C)
  have hT_bound (T : Finset (Fin n)) (hT : T ∈ Tset) :
      (1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2 ≤
        ∑ C : Fin K → (Fin d → Bool),
          (1 / cardC) * messageEnergy (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) := by
    obtain ⟨hTD, hTcard⟩ := mem_powersetCard.mp hT
    -- Pull T back to Fin d via eD
    let Td : Finset (Fin d) := univ.filter (fun i : Fin d => (eD i).1 ∈ T)
    have hTd_card : Td.card = ℓ := by
      rw [← hTcard]
      refine Finset.card_bij (fun i _ => (eD i).1) ?_ ?_ ?_
      · intro i hi; exact (mem_filter.mp hi).2
      · intro a _ b _ h; exact eD.injective (Subtype.ext h)
      · intro x hx
        refine ⟨eD.symm ⟨x, hTD hx⟩, ?_, by simp⟩
        simp [Td, hx]
    have hwalsh_JT (z : Example n) :
        labeledWalsh (J ∪ T) z = sign (wBit z) * walsh Td (xD z) := by
      have hdisj : Disjoint J T := Finset.disjoint_of_subset_right hTD hJD_disj
      have hxor : sign (wBit z) = sign z.2 * walsh J z.1 := by
        dsimp [wBit]
        have hx : ∀ u v : Bool, sign (xor u v) = sign u * sign v := by
          intro u v; cases u <;> cases v <;> norm_num [sign]
        rw [hx, sign_fold_xor]
      have hT_eq : walsh T z.1 = walsh Td (xD z) := by
        unfold walsh xD
        refine (Finset.prod_bij (fun i _ => (eD i).1) ?_ ?_ ?_ ?_).symm
        · intro i hi; exact (mem_filter.mp hi).2
        · intro a _ b _ h; exact eD.injective (Subtype.ext h)
        · intro x hx; exact ⟨eD.symm ⟨x, hTD hx⟩, by simp [Td, hx], by simp⟩
        · intro i _; rfl
      unfold labeledWalsh walsh
      rw [Finset.prod_union hdisj, hxor]
      change sign z.2 * (walsh J z.1 * walsh T z.1) = sign z.2 * walsh J z.1 * walsh Td (xD z)
      rw [hT_eq]; ring
    -- Apply Cauchy-Schwarz over C with C r = c for each (r, c, w)
    -- For fixed (r, w) and c : Fin d → Bool:
    let Cr (r : Fin K) (c : Fin d → Bool) : Finset (Fin K → (Fin d → Bool)) :=
      univ.filter (fun C => C r = c)
    have hterm_rcw (r : Fin K) (c : Fin d → Bool) (w : Bool) :
        let mass := ∑ C ∈ Cr r c, (1 / cardC) * messageMass (nullMass n) (M_C C) (some r, w)
        let mom := ∑ C ∈ Cr r c, (1 / cardC) *
          messageMoment (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w)
        mass = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p ∧
        mom = mass * (sign w * walsh Td c * qSphere d t ℓ) := by
      -- First: for any x0, the set of u with inSphere x0 u = true has cardinality C(d, t)
      have hcard_sphere (x0 : Fin d → Bool) :
          (univ.filter (fun u : Fin d → Bool => inSphere x0 u = true)).card = d.choose t := by
        rw [← hammingSphere_card d t]
        refine Finset.card_bij (fun u _ => fun i => xor (x0 i) (u i)) ?_ ?_ ?_
        · intro u hu
          simp only [inSphere, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hu
          simp only [hammingSphere, mem_filter, mem_univ, true_and]; exact hu
        · intro u₁ _ u₂ _ h
          ext i
          have hi := congrFun h i
          cases h1 : x0 i <;> cases h2 : u₁ i <;> cases h3 : u₂ i <;> simp_all
        · intro e he
          refine ⟨fun i => xor (x0 i) (e i), ?_, by ext i; dsimp; cases x0 i <;> cases e i <;> rfl⟩
          simp only [hammingSphere, mem_filter, mem_univ, true_and] at he
          simp only [inSphere, mem_filter, mem_univ, true_and, decide_eq_true_eq]
          convert he using 2
          ext i
          simp only [mem_filter, mem_univ, true_and]
          cases x0 i <;> cases e i <;> simp
      -- Second: for any x0 with inSphere x0 c = true, compute the normalized count of C ∈ Cr r c
      have hcount_C (x0 : Fin d → Bool) (hx0 : inSphere x0 c = true) :
          (((Cr r c).filter (fun C => (List.finRange K).find? (fun j => inSphere x0 (C j)) = some r)).card : ℝ) /
            cardC = (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) := by
        let Sj (j : Fin K) : Finset (Fin d → Bool) :=
          if j.val < r.val then univ.filter (fun u => inSphere x0 u = false)
          else if j = r then {c} else univ
        have hfind_iff (C : Fin K → (Fin d → Bool)) :
            (C ∈ (Cr r c).filter (fun C => (List.finRange K).find? (fun j => inSphere x0 (C j)) = some r)) ↔
              C ∈ Fintype.piFinset Sj := by
          simp only [Cr, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hCr, hfind⟩ j
            dsimp [Sj]
            split_ifs with hlt heq
            · simp only [mem_filter, mem_univ, true_and]
              rw [List.find?_eq_some_iff_getElem] at hfind
              obtain ⟨_, i, hi, hir, hprev⟩ := hfind
              have hi_eq : i = r.val := by
                have := congrArg Fin.val hir
                simpa using this
              have hj_lt : j.val < i := hi_eq ▸ hlt
              have hj_eq : (List.finRange K)[j.val]'(hj_lt.trans hi) = j := by simp
              have hnot := hprev j.val hj_lt
              rw [hj_eq] at hnot
              cases h : inSphere x0 (C j) <;> simp_all
            · subst heq; simp [hCr]
            · exact mem_univ _
          · intro hpi
            have hCr : C r = c := by
              have hr := hpi r
              simp only [Sj, lt_irrefl, ↓reduceIte, mem_singleton] at hr
              exact hr
            refine ⟨hCr, ?_⟩
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by rw [hCr]; exact hx0, r.val, by simp, by simp, ?_⟩
            intro j hj
            have hjK : j < K := hj.trans r.isLt
            have hmem := hpi ⟨j, hjK⟩
            simp only [Sj, hj, ↓reduceIte, mem_filter, mem_univ, true_and] at hmem
            simp [hmem]
        have hset_eq : (Cr r c).filter (fun C => (List.finRange K).find? (fun j => inSphere x0 (C j)) = some r) =
            Fintype.piFinset Sj := by ext C; exact hfind_iff C
        rw [hset_eq, Fintype.card_piFinset, Nat.cast_prod]
        have hcardC_eq : cardC = ∏ _j : Fin K, (2 : ℝ) ^ d := by
          dsimp [cardC]; simp [Fintype.card_fun]
        rw [hcardC_eq, ← Finset.prod_div_distrib]
        have hfac (j : Fin K) :
            ((Sj j).card : ℝ) / (2 : ℝ) ^ d =
              if j.val < r.val then 1 - p else if j = r then 1 / (2 : ℝ) ^ d else 1 := by
          dsimp [Sj]
          split_ifs with hlt heq
          · have hcomp : (univ.filter (fun u : Fin d → Bool => inSphere x0 u = false)).card =
                2 ^ d - d.choose t := by
              have hdisj : Disjoint (univ.filter (fun u : Fin d → Bool => inSphere x0 u = true))
                  (univ.filter (fun u : Fin d → Bool => inSphere x0 u = false)) := by
                rw [Finset.disjoint_filter]; intro u _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
              have hunion : univ.filter (fun u : Fin d → Bool => inSphere x0 u = true) ∪
                  univ.filter (fun u : Fin d → Bool => inSphere x0 u = false) = univ := by
                ext u; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; cases inSphere x0 u <;> simp
              have htot : (univ.filter (fun u : Fin d → Bool => inSphere x0 u = true)).card +
                  (univ.filter (fun u : Fin d → Bool => inSphere x0 u = false)).card = 2 ^ d := by
                rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ]; simp
              rw [hcard_sphere x0] at htot; omega
            have hle : d.choose t ≤ 2 ^ d := by
              rw [← hcard_sphere x0]
              calc _ ≤ (univ : Finset (Fin d → Bool)).card := card_le_univ _
                _ = 2 ^ d := by simp
            rw [hcomp, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, sub_div,
              div_self (by positivity : (2 : ℝ) ^ d ≠ 0)]
          · simp
          · simp [div_self (by positivity : (2 : ℝ) ^ d ≠ 0)]
        simp_rw [hfac]
        -- Product over j : Fin K
        have hsplit : (∏ j : Fin K, if j.val < r.val then (1 - p) else if j = r then 1 / (2 : ℝ) ^ d else 1) =
            (∏ _j ∈ univ.filter (fun j : Fin K => j.val < r.val), (1 - p)) * (1 / (2 : ℝ) ^ d) := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ r)]
          simp only [lt_irrefl, ↓reduceIte, mul_comm (1 / (2 : ℝ) ^ d)]
          congr 1
          rw [← Finset.prod_subset (s₁ := univ.filter (fun j : Fin K => j.val < r.val))
            (s₂ := univ.erase r)]
          · apply prod_congr rfl; intro j hj; rw [if_pos (mem_filter.mp hj).2]
          · intro j hj; exact mem_erase.mpr ⟨fun h => by subst h; simp at hj, mem_univ _⟩
          · intro j hj hnot
            have hne : j ≠ r := (mem_erase.mp hj).1
            have hnl : ¬ j.val < r.val := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
            simp [hnl, hne]
        rw [hsplit, prod_const]
        have hcard_lt : (univ.filter (fun j : Fin K => j.val < r.val)).card = r.val :=
          card_filter_fin_lt r.isLt.le
        rw [hcard_lt]
      -- Third: if inSphere x0 c = false, the filter is empty
      have hcount_zero (x0 : Fin d → Bool) (hx0 : inSphere x0 c = false) :
          (Cr r c).filter (fun C => (List.finRange K).find? (fun j => inSphere x0 (C j)) = some r) = ∅ := by
        ext C
        simp only [Cr, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hCr hfind
        have htrue := List.find?_some hfind
        rw [hCr, hx0] at htrue
        exact Bool.false_ne_true htrue
      -- Fourth: general weighted sum over z : Example n with weight g (xD z)
      have hsum_general (g : (Fin d → Bool) → ℝ) :
          (∑ C ∈ Cr r c, (1 / cardC) *
            ∑ z ∈ univ.filter (fun z : Example n => M_C C z = (some r, w)),
              nullMass n z * g (xD z)) =
          (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val *
            ((1 / (2 : ℝ) ^ d) * ∑ x0 ∈ univ.filter (fun x0 : Fin d → Bool => inSphere x0 c = true), g x0) := by
        simp_rw [mul_sum, sum_filter]
        rw [sum_comm]
        -- For each z, sum over C ∈ Cr r c
        have hz_term (z : Example n) :
            (∑ C ∈ Cr r c, if M_C C z = (some r, w) then (1 / cardC) * (nullMass n z * g (xD z)) else 0) =
            if wBit z = w ∧ inSphere (xD z) c = true then
              (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * (nullMass n z * g (xD z))
            else 0 := by
          by_cases hw : wBit z = w
          · by_cases hs : inSphere (xD z) c = true
            · rw [if_pos ⟨hw, hs⟩]
              have hfilt_eq : (Cr r c).filter (fun C => M_C C z = (some r, w)) =
                  (Cr r c).filter (fun C => (List.finRange K).find? (fun j => inSphere (xD z) (C j)) = some r) := by
                ext C; simp [M_C, hw]
              rw [← sum_filter, hfilt_eq, sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div,
                hcount_C (xD z) hs]
            · have hsf : inSphere (xD z) c = false := Bool.eq_false_iff.mpr hs
              rw [if_neg (by simp [hs])]
              have hfilt_eq : (Cr r c).filter (fun C => M_C C z = (some r, w)) = ∅ := by
                have h1 : (Cr r c).filter (fun C => M_C C z = (some r, w)) =
                    (Cr r c).filter (fun C => (List.finRange K).find? (fun j => inSphere (xD z) (C j)) = some r) := by
                  ext C; simp [M_C, hw]
                rw [h1, hcount_zero (xD z) hsf]
              rw [← sum_filter, hfilt_eq, sum_empty]
          · rw [if_neg (by simp [hw])]
            apply sum_eq_zero; intro C _
            simp [M_C, hw]
        simp_rw [hz_term]
        -- Sum over z = (x, y) : Example n: for each x, unique y has wBit (x, y) = w
        rw [Fintype.sum_prod_type]
        have hx_sum (x : Fin n → Bool) :
            (∑ y : Bool, if wBit (x, y) = w ∧ inSphere (xD (x, y)) c = true then
                (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * (nullMass n (x, y) * g (xD (x, y))) else 0) =
            if inSphere (fun i => x (eD i)) c = true then
              (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * ((1 / (2 : ℝ) ^ (n + 1)) * g (fun i => x (eD i)))
            else 0 := by
          rw [Fintype.sum_bool]
          dsimp [wBit, xD, nullMass]
          by_cases hs : inSphere (fun i => x (eD i)) c = true
          · by_cases hb0 : J.fold xor false (fun i => x i) = true
            · cases w <;> simp [hs, hb0]
            · have hb0' : J.fold xor false (fun i => x i) = false := Bool.eq_false_iff.mpr hb0
              cases w <;> simp [hs, hb0']
          · simp [hs]
        simp_rw [hx_sum]
        -- Split x : Fin n → Bool into xD : Fin d → Bool and xRest : ↥(univ \ D) → Bool
        let splitX : (Fin n → Bool) ≃ ((Fin d → Bool) × (↥(univ \ D) → Bool)) :=
          { toFun := fun x => (fun i => x (eD i), fun j => x j.1)
            invFun := fun q i => if h : i ∈ D then q.1 (eD.symm ⟨i, h⟩)
              else q.2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
            left_inv := fun x => by
              ext i; by_cases h : i ∈ D <;> simp [h]
            right_inv := fun q => by
              ext i
              · simp [(eD i).2]
              · have hni : i.1 ∉ D := (mem_sdiff.mp i.2).2
                simp [hni] }
        rw [Fintype.sum_equiv splitX
          (fun x => if inSphere (fun i => x (eD i)) c = true then
            (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * ((1 / (2 : ℝ) ^ (n + 1)) * g (fun i => x (eD i)))
          else 0)
          (fun q => if inSphere q.1 c = true then
            (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * ((1 / (2 : ℝ) ^ (n + 1)) * g q.1)
          else 0) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        simp_rw [sum_const, card_univ, nsmul_eq_mul]
        have hcard_rest : (Fintype.card (↥(univ \ D) → Bool) : ℝ) = (2 : ℝ) ^ (n - d) := by
          simp [Finset.card_sdiff_of_subset (subset_univ D), hDcard]
        rw [hcard_rest]
        simp_rw [mul_ite, mul_zero]
        conv_lhs => rw [← sum_filter]
        have h2pow : (2 : ℝ) ^ (n - d) * (1 / (2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) := by
          have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d * 2 := by
            rw [← pow_add, ← pow_succ, Nat.sub_add_cancel hdn]
          rw [hpow]; field_simp
        conv_rhs => rw [← sum_filter]
        apply sum_congr rfl; intro x0 _
        calc
          (2 : ℝ) ^ (n - d) * ((1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * ((1 / (2 : ℝ) ^ (n + 1)) * g x0))
              = (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ (n - d) * (1 / (2 : ℝ) ^ (n + 1))) * g x0 := by ring
          _ = (1 - p) ^ r.val * (1 / (2 : ℝ) ^ d) * ((1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d)) * g x0 := by rw [h2pow]
          _ = _ := by ring
      -- Apply hsum_general to g = 1 (mass) and g = sign w * walsh Td (mom)
      have hmass_eq :
          (∑ C ∈ Cr r c, (1 / cardC) * messageMass (nullMass n) (M_C C) (some r, w)) =
          (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p := by
        have h := hsum_general (fun _ => 1)
        simp only [mul_one, sum_const, nsmul_eq_mul] at h
        have hcard_c : (univ.filter (fun x0 : Fin d → Bool => inSphere x0 c = true)).card = d.choose t := by
          have hsymm : ∀ x0, inSphere x0 c = inSphere c x0 := fun x0 => by
            dsimp [inSphere]; congr 3; ext i; simp [Bool.xor_comm]
          simp_rw [hsymm]; exact hcard_sphere c
        rw [hcard_c] at h
        unfold messageMass
        rw [h]; dsimp [p]; ring
      have hmom_eq :
          (∑ C ∈ Cr r c, (1 / cardC) *
            messageMoment (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w)) =
          ((1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p) *
            (sign w * walsh Td c * qSphere d t ℓ) := by
        have hrew : (∑ C ∈ Cr r c, (1 / cardC) *
            messageMoment (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w)) =
          ∑ C ∈ Cr r c, (1 / cardC) *
            ∑ z ∈ univ.filter (fun z : Example n => M_C C z = (some r, w)),
              nullMass n z * (sign w * walsh Td (xD z)) := by
          apply sum_congr rfl; intro C _
          congr 1
          unfold messageMoment messageMass
          apply sum_congr rfl; intro z hz
          have hwz : wBit z = w := by
            have := (mem_filter.mp hz).2
            exact congrArg Prod.snd this
          dsimp only
          rw [hwalsh_JT, hwz]
        rw [hrew, hsum_general (fun x0 => sign w * walsh Td x0)]
        have hwalsh_sphere :
            ∑ x0 ∈ univ.filter (fun x0 : Fin d → Bool => inSphere x0 c = true), sign w * walsh Td x0 =
              sign w * walsh Td c * ((d.choose t : ℝ) * qSphere d t ℓ) := by
          rw [← mul_sum, mul_assoc]
          congr 1
          rw [← hTd_card, ← hammingSphere_walsh_sum ht Td, mul_sum]
          refine Finset.sum_bij (fun (x0 : Fin d → Bool) _ => fun i => xor (x0 i) (c i)) ?_ ?_ ?_ ?_
          · intro x0 hx0
            simp only [inSphere, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hx0
            simp only [hammingSphere, mem_filter, mem_univ, true_and]; exact hx0
          · intro a _ b _ h; ext i; have hi := congrFun h i
            cases h1 : a i <;> cases h2 : b i <;> cases h3 : c i <;> simp_all
          · intro e he
            refine ⟨fun i => xor (e i) (c i), ?_, by ext i; dsimp; cases e i <;> cases c i <;> rfl⟩
            simp only [hammingSphere, mem_filter, mem_univ, true_and] at he
            simp only [inSphere, mem_filter, mem_univ, true_and, decide_eq_true_eq]
            convert he using 2
            ext i
            simp only [mem_filter, mem_univ, true_and]
            cases e i <;> cases c i <;> simp
          · intro x0 _
            unfold walsh
            rw [← Finset.prod_mul_distrib]
            apply prod_congr rfl; intro i _
            cases h1 : x0 i <;> cases h2 : c i <;> simp [h1, h2, sign]
        rw [hwalsh_sphere]; dsimp [p]; ring
      exact ⟨hmass_eq, by rw [hmass_eq]; exact hmom_eq⟩
    -- Combine hterm_rcw via Cauchy-Schwarz over C ∈ Cr r c
    have hstep1 :
        ∑ C : Fin K → (Fin d → Bool),
          (1 / cardC) * messageEnergy (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) ≥
        ∑ r : Fin K, ∑ w : Bool, ∑ c : Fin d → Bool,
          ∑ C ∈ Cr r c, (1 / cardC) *
            (messageMass (nullMass n) (M_C C) (some r, w) *
              messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2) := by
      -- Drop none terms and group C by C r = c
      have hdrop (C : Fin K → (Fin d → Bool)) :
          messageEnergy (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) ≥
            ∑ r : Fin K, ∑ w : Bool,
              messageMass (nullMass n) (M_C C) (some r, w) *
                messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2 := by
        unfold messageEnergy
        rw [Fintype.sum_prod_type, Fintype.sum_option]
        have hnn : 0 ≤ ∑ w : Bool, messageMass (nullMass n) (M_C C) (none, w) *
            messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (none, w) ^ 2 :=
          sum_nonneg fun w _ => mul_nonneg (messageMass_nonneg (nullMass_nonneg n) _ _) (sq_nonneg _)
        linarith
      calc
        ∑ C, (1 / cardC) * messageEnergy (nullMass n) (labeledWalsh (J ∪ T)) (M_C C)
            ≥ ∑ C, (1 / cardC) * ∑ r : Fin K, ∑ w : Bool,
                messageMass (nullMass n) (M_C C) (some r, w) *
                  messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2 :=
          sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hdrop C) (by positivity)
        _ = ∑ r : Fin K, ∑ w : Bool, ∑ C, (1 / cardC) *
              (messageMass (nullMass n) (M_C C) (some r, w) *
                messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2) := by
          simp_rw [mul_sum]; rw [sum_comm]
          apply sum_congr rfl; intro r _; rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl; intro r _
          apply sum_congr rfl; intro w _
          exact (Finset.sum_fiberwise_of_maps_to (g := fun C : Fin K → (Fin d → Bool) => C r)
            (fun _ _ => mem_univ _) _).symm
    -- For each (r, c, w), apply Cauchy-Schwarz on Cr r c
    have hcs_rcw (r : Fin K) (c : Fin d → Bool) (w : Bool) :
        (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p * qSphere d t ℓ ^ 2 ≤
          ∑ C ∈ Cr r c, (1 / cardC) *
            (messageMass (nullMass n) (M_C C) (some r, w) *
              messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2) := by
      obtain ⟨hmass, hmom⟩ := hterm_rcw r c w
      let wt (C : Fin K → (Fin d → Bool)) : ℝ :=
        (1 / cardC) * messageMass (nullMass n) (M_C C) (some r, w)
      let mn (C : Fin K → (Fin d → Bool)) : ℝ :=
        messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w)
      have hwt_nn : ∀ C, 0 ≤ wt C := fun C =>
        mul_nonneg (by positivity) (messageMass_nonneg (nullMass_nonneg n) _ _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Cr r c)
        (fun C => Real.sqrt (wt C)) (fun C => Real.sqrt (wt C) * mn C)
      have h1 : (∑ C ∈ Cr r c, Real.sqrt (wt C) * (Real.sqrt (wt C) * mn C)) =
          ∑ C ∈ Cr r c, (1 / cardC) * messageMoment (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) := by
        apply sum_congr rfl; intro C _
        rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn C)]
        dsimp [wt, mn]
        rw [mul_assoc, messageMass_mul_mean (nullMass_nonneg n) _ _ (labeledWalsh_bounds _)]
      have h2 : (∑ C ∈ Cr r c, Real.sqrt (wt C) ^ 2) =
          ∑ C ∈ Cr r c, (1 / cardC) * messageMass (nullMass n) (M_C C) (some r, w) := by
        apply sum_congr rfl; intro C _; exact Real.sq_sqrt (hwt_nn C)
      have h3 : (∑ C ∈ Cr r c, (Real.sqrt (wt C) * mn C) ^ 2) =
          ∑ C ∈ Cr r c, (1 / cardC) *
            (messageMass (nullMass n) (M_C C) (some r, w) *
              messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2) := by
        apply sum_congr rfl; intro C _
        rw [mul_pow, Real.sq_sqrt (hwt_nn C)]; dsimp [wt, mn]; ring
      rw [h1, h2, h3, hmom, hmass] at hcs
      have hsq1 : (sign w * walsh Td c * qSphere d t ℓ) ^ 2 = qSphere d t ℓ ^ 2 := by
        rw [mul_pow, mul_pow, sign_sq, walsh_sq, one_mul, one_mul]
      let M0 := (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p
      have hM0_nn : 0 ≤ M0 := by dsimp [M0]; exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) hp_pos.le
      rcases hM0_nn.eq_or_lt with hM0_0 | hM0_pos
      · change M0 * qSphere d t ℓ ^ 2 ≤ _
        rw [← hM0_0, zero_mul]
        exact sum_nonneg fun C _ => mul_nonneg (by positivity)
          (mul_nonneg (messageMass_nonneg (nullMass_nonneg n) _ _) (sq_nonneg _))
      · have hsq_eq : (M0 * (sign w * walsh Td c * qSphere d t ℓ)) ^ 2 = M0 * (M0 * qSphere d t ℓ ^ 2) := by
          rw [mul_pow, hsq1]; ring
        rw [hsq_eq] at hcs
        exact (mul_le_mul_iff_right₀ hM0_pos).mp hcs
    have hsum_rcw :
        (∑ r : Fin K, ∑ w : Bool, ∑ c : Fin d → Bool,
          (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p * qSphere d t ℓ ^ 2) =
        (1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]
      have hterm (r : Fin K) :
          (2 : ℝ) * ((2 : ℝ) ^ d * ((1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p * qSphere d t ℓ ^ 2)) =
          (1 - p) ^ r.val * p * qSphere d t ℓ ^ 2 := by
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [h2d]
      simp_rw [hterm, ← sum_mul]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r => (1 - p) ^ r) K]
      have hgeom := geom_sum_mul (1 - p) K
      linarith
    calc
      (1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2
          = ∑ r : Fin K, ∑ w : Bool, ∑ c : Fin d → Bool,
              (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) * (1 - p) ^ r.val * p * qSphere d t ℓ ^ 2 := hsum_rcw.symm
      _ ≤ ∑ r : Fin K, ∑ w : Bool, ∑ c : Fin d → Bool,
            ∑ C ∈ Cr r c, (1 / cardC) *
              (messageMass (nullMass n) (M_C C) (some r, w) *
                messageMean (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) (some r, w) ^ 2) :=
          sum_le_sum fun r _ => sum_le_sum fun w _ => sum_le_sum fun c _ => hcs_rcw r c w
      _ ≤ _ := hstep1
  -- Bound 1 - (1 - p)^K ≥ 1 - exp(-1/4)
  have hprob_ge : 1 - Real.exp (-(1 / 4 : ℝ)) ≤ 1 - (1 - p) ^ K := by
    have h1mp : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p); linarith
    have hpow : (1 - p) ^ K ≤ Real.exp (-(K : ℝ) * p) := by
      calc
        (1 - p) ^ K ≤ (Real.exp (-p)) ^ K := pow_le_pow_left₀ (by linarith) h1mp K
        _ = Real.exp (-(K : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hKp : (1 / 4 : ℝ) ≤ (K : ℝ) * p := by
      have hK_ge : (2 : ℝ) ^ b / 4 ≤ (K : ℝ) := by
        have h1 : 4 ≤ 2 ^ b := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        have h2 : 2 ^ b ≤ 4 * K := by
          have : 2 ^ (b - 1) * 2 = 2 ^ b := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          omega
        have h2r : (2 : ℝ) ^ b ≤ 4 * (K : ℝ) := by exact_mod_cast h2
        linarith
      calc
        (1 / 4 : ℝ) = ((2 : ℝ) ^ b / 4) * (1 / (2 : ℝ) ^ b) := by
          have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
          field_simp [h2b]
        _ ≤ (K : ℝ) * p := mul_le_mul hK_ge hp_ge (by positivity) (Nat.cast_nonneg _)
    have hexp_le : Real.exp (-(K : ℝ) * p) ≤ Real.exp (-(1 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  -- Sum hT_bound over all T ∈ Tset and compare to havg_le_F
  have hsum_T :
      (d.choose ℓ : ℝ) * ((1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2) ≤ F n k b := by
    have hT_card_eq : Tset.card = d.choose ℓ := by simp [Tset, card_powersetCard, hDcard]
    calc
      (d.choose ℓ : ℝ) * ((1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2)
          = ∑ _T ∈ Tset, (1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2 := by
            rw [sum_const, hT_card_eq, nsmul_eq_mul]
      _ ≤ ∑ T ∈ Tset, ∑ C : Fin K → (Fin d → Bool),
            (1 / cardC) * messageEnergy (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) :=
            sum_le_sum fun T hT => hT_bound T hT
      _ = ∑ C : Fin K → (Fin d → Bool), (1 / cardC) *
            ∑ T ∈ Tset, messageEnergy (nullMass n) (labeledWalsh (J ∪ T)) (M_C C) := by
            rw [sum_comm]; apply sum_congr rfl; intro C _; rw [← mul_sum]
      _ ≤ ∑ C : Fin K → (Fin d → Bool), (1 / cardC) * fourierEnergy k (M_C C) := by
            refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold fourierEnergy
            rw [← Finset.sum_image (f := fun S => messageEnergy (nullMass n) (labeledWalsh S) (M_C C))
              (fun T₁ hT₁ T₂ hT₂ heq => hT_inj hT₁ hT₂ heq)]
            exact sum_le_sum_of_subset_of_nonneg hT_sub (fun S _ _ =>
              sum_nonneg fun a _ => mul_nonneg (messageMass_nonneg (nullMass_nonneg n) _ _) (sq_nonneg _))
      _ ≤ F n k b := havg_le_F
  have hv_sq : vSphere d t ℓ ^ 2 = (d.choose ℓ : ℝ) * qSphere d t ℓ ^ 2 := by
    unfold vSphere; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hv_sq]
  calc
    (1 - Real.exp (-(1 / 4 : ℝ))) * ((d.choose ℓ : ℝ) * qSphere d t ℓ ^ 2)
        = (d.choose ℓ : ℝ) * ((1 - Real.exp (-(1 / 4 : ℝ))) * qSphere d t ℓ ^ 2) := by ring
    _ ≤ (d.choose ℓ : ℝ) * ((1 - (1 - p) ^ K) * qSphere d t ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprob_ge (sq_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ F n k b := hsum_T

/-! ### Part 4: Riemann-sum comparison and Theorem 3(2) -/

/-- Numerical constant bound: `1 + 2 ln 2 + 2 ln(1 + √2) - ln(1 - e^{-1/4}) < 6`. -/
private theorem sphere_constant_lt_six :
    1 + 2 * log 2 + 2 * log (1 + Real.sqrt 2) - log (1 - Real.exp (-(1 / 4 : ℝ))) < 6 := by
  -- 1) log 2 < 0.70 via exp(0.70) > 2
  have hlog2 : log 2 < (0.70 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (0.70 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  -- 2) log(1 + √2) < 0.90 via 1 + √2 < 2.42 < exp(0.90)
  have hlog_sq2 : log (1 + Real.sqrt 2) < (0.90 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hsq2 : Real.sqrt 2 < (1.42 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h := Real.sum_le_exp_of_nonneg (x := (0.90 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  -- 3) -log(1 - exp(-1/4)) < 1.52 via 1 - exp(-1/4) > 0.22 > exp(-1.52)
  have hlog_exp : -log (1 - Real.exp (-(1 / 4 : ℝ))) < (1.52 : ℝ) := by
    have hexp_pos : Real.exp (1 / 4 : ℝ) > (1.283 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (1 / 4 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hexp_neg : Real.exp (-(1 / 4 : ℝ)) < (0.78 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have h1m : (0.22 : ℝ) < 1 - Real.exp (-(1 / 4 : ℝ)) := by linarith
    have hexp152 : (100 / 22 : ℝ) < Real.exp (1.52 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (1.52 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hinv : Real.exp (-(1.52 : ℝ)) < (0.22 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hlt : Real.exp (-(1.52 : ℝ)) < 1 - Real.exp (-(1 / 4 : ℝ)) := hinv.trans h1m
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    linarith
  linarith

/-- Riemann-sum comparison between `G(2A, k)` and `∑_{j=1}^ℓ 2 arcosh(√(A/j))`
(Appendix A of the manuscript). -/
theorem riemann_sum_G_bound {A : ℝ} {k ℓ : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hℓ : ℓ = min k (Nat.floor A)) :
    G (2 * A) k - ∑ j ∈ Finset.Icc 1 ℓ, 2 * Real.arcosh (Real.sqrt (A / j)) ≤
      log (ℓ : ℝ) + 1 + 2 * log 2 + 2 * log (1 + Real.sqrt 2) := by
  have hApos : 0 < A := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfl1 : 1 ≤ Nat.floor A := Nat.le_floor (by exact_mod_cast hA)
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact le_min hk hfl1
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hℓ_le_k : ℓ ≤ k := by rw [hℓ]; exact min_le_left _ _
  have hℓ_le_A : (ℓ : ℝ) ≤ A := by
    have : ℓ ≤ Nat.floor A := by rw [hℓ]; exact min_le_right _ _
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hApos.le)
  let f : ℝ → ℝ := fun x => 2 * Real.arcosh (Real.sqrt (A / x))
  have hf_eq (x : ℝ) (hx : 0 < x) (hxA : x ≤ A) :
      f x = log (A / x) + 2 * log (1 + Real.sqrt (1 - x / A)) := by
    dsimp [f]
    rw [two_arcosh_sqrt_eq_log hApos hx hxA]
    have h1 : 1 - x / A = (A - x) / A := by field_simp [hApos.ne']
    have h2 : (1 + Real.sqrt (1 - x / A)) ^ 2 = (2 * A - x + Real.sqrt (4 * A * (A - x))) / A := by
      have hnn : 0 ≤ 1 - x / A := by rw [sub_nonneg, div_le_one hApos]; exact hxA
      rw [add_sq, Real.sq_sqrt hnn, one_pow, mul_one]
      have hsq : 2 * Real.sqrt (1 - x / A) = Real.sqrt (4 * A * (A - x)) / A := by
        rw [h1, Real.sqrt_div (by linarith), show 4 * A * (A - x) = (2 ^ 2 * A) * (A - x) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
        field_simp [(Real.sqrt_pos.mpr hApos).ne', hApos.ne']
        rw [Real.sq_sqrt hApos.le, mul_comm]
      rw [hsq]
      field_simp [hApos.ne']; ring
    rw [show (2 : ℝ) * log (1 + Real.sqrt (1 - x / A)) = log ((1 + Real.sqrt (1 - x / A)) ^ 2) by
      rw [Real.log_pow]; norm_num, h2, ← Real.log_mul (by positivity) (by
        have hnn := Real.sqrt_nonneg (4 * A * (A - x)); exact (div_pos (by linarith) hApos).ne')]
    congr 1; field_simp [hApos.ne']
  -- f is integrable on [0, min k A] (from G_integral_identity's proof: dominated by log(4A) - log x)
  have hf_int_on : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ min (k : ℝ) A →
      IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b ha hab hb
    have hdom : IntervalIntegrable (fun x => log (4 * A) - log x) MeasureTheory.volume a b :=
      intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hdom ⊢
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn f (Set.Ioc a b) := by
        have heq : Set.EqOn f (fun x => log ((2 * A - x + Real.sqrt (4 * A * (A - x))) / x)) (Set.Ioc a b) :=
          fun x hx => two_arcosh_sqrt_eq_log hApos (ha.trans_lt hx.1) (hx.2.trans (hb.trans (min_le_right _ _)))
        refine ContinuousOn.congr ?_ heq
        refine ContinuousOn.log ?_ ?_
        · refine ((continuousOn_const.sub continuousOn_id).add
            ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sqrt)).div
            continuousOn_id (fun x hx => (ha.trans_lt hx.1).ne')
        · intro x hx
          have hnn := Real.sqrt_nonneg (4 * A * (A - x))
          exact (div_pos (by linarith [ha.trans_lt hx.1, hx.2.trans (hb.trans (min_le_right _ _))])
            (ha.trans_lt hx.1)).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := ha.trans_lt hx.1
      have hxA : x ≤ A := hx.2.trans (hb.trans (min_le_right _ _))
      have harcosh_nn : 0 ≤ Real.arcosh (Real.sqrt (A / x)) := by
        unfold Real.arcosh
        have hge1 : 1 ≤ Real.sqrt (A / x) := by
          rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hx0]; exact hxA
        exact Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.sqrt (A / x) ^ 2 - 1)])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) harcosh_nn),
        two_arcosh_sqrt_eq_log hApos hx0 hxA,
        Real.log_div (by have := Real.sqrt_nonneg (4 * A * (A - x)); linarith) hx0.ne']
      have hsqrt_le : Real.sqrt (4 * A * (A - x)) ≤ 2 * A := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      linarith [Real.log_le_log (by have := Real.sqrt_nonneg (4 * A * (A - x)); linarith)
        (show 2 * A - x + Real.sqrt (4 * A * (A - x)) ≤ 4 * A by linarith)]
  -- Split ∫₀^{min k A} f = ∑_{j=1}^ℓ ∫_{j-1}^j f + ∫_ℓ^{min k A} f
  have hℓ_le_min : (ℓ : ℝ) ≤ min (k : ℝ) A := le_min (by exact_mod_cast hℓ_le_k) hℓ_le_A
  have hsplit_top : G (2 * A) k = (∫ x in (0 : ℝ)..(ℓ : ℝ), f x) + ∫ x in (ℓ : ℝ)..min (k : ℝ) A, f x := by
    rw [G_integral_identity hApos hkpos,
      intervalIntegral.integral_add_adjacent_intervals
        (hf_int_on 0 ℓ le_rfl hℓ_pos.le hℓ_le_min)
        (hf_int_on ℓ (min (k : ℝ) A) hℓ_pos.le hℓ_le_min le_rfl)]
  have hsplit_sum : ∀ m : ℕ, (m : ℝ) ≤ min (k : ℝ) A →
      ∫ x in (0 : ℝ)..(m : ℝ), f x = ∑ j ∈ Finset.Icc 1 m, ∫ x in ((j : ℝ) - 1)..(j : ℝ), f x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr' : (r : ℝ) ≤ min (k : ℝ) A := (by exact_mod_cast Nat.le_succ r : (r : ℝ) ≤ (r + 1 : ℕ)).trans hr
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih hr',
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_int_on 0 r le_rfl (Nat.cast_nonneg _) hr')
          (hf_int_on r (r + 1 : ℕ) (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ r) hr)]
      simp [Nat.cast_add, add_comm]
  -- Bound each cell ∫_{j-1}^j (f x - f j) dx
  have hcell (j : ℕ) (hj : j ∈ Finset.Icc 1 ℓ) :
      (∫ x in ((j : ℝ) - 1)..(j : ℝ), f x) - f j ≤
        (if j = 1 then 1 else log ((j : ℝ) / ((j : ℝ) - 1))) +
          2 * (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) -
               log (1 + Real.sqrt (1 - (j : ℝ) / A))) := by
    obtain ⟨hj1, hjℓ⟩ := mem_Icc.mp hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hj_le_A : (j : ℝ) ≤ A := (Nat.cast_le.mpr hjℓ).trans hℓ_le_A
    have hj_le_min : (j : ℝ) ≤ min (k : ℝ) A := (Nat.cast_le.mpr hjℓ).trans hℓ_le_min
    have hjm1_nn : 0 ≤ (j : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj1)
    have hf_sub : (∫ x in ((j : ℝ) - 1)..(j : ℝ), f x) - f j =
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (f x - f j) := by
      rw [intervalIntegral.integral_sub (hf_int_on ((j : ℝ) - 1) j hjm1_nn (by linarith) hj_le_min)
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp
    rw [hf_sub]
    -- On (j-1, j], f x - f j = log(j/x) + 2*(log(1 + √(1 - x/A)) - log(1 + √(1 - j/A)))
    have hconst2 := 2 * (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) -
      log (1 + Real.sqrt (1 - (j : ℝ) / A)))
    have hdom_pt : ∀ x ∈ Set.Ioc ((j : ℝ) - 1) (j : ℝ),
        f x - f j ≤ (log (j : ℝ) - log x) +
          2 * (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) -
               log (1 + Real.sqrt (1 - (j : ℝ) / A))) := by
      intro x hx
      have hx0 : 0 < x := hjm1_nn.trans_lt hx.1
      have hxA : x ≤ A := hx.2.trans hj_le_A
      rw [hf_eq x hx0 hxA, hf_eq j hj_pos hj_le_A,
        Real.log_div hApos.ne' hx0.ne', Real.log_div hApos.ne' hj_pos.ne']
      have hsq_le : Real.sqrt (1 - x / A) ≤ Real.sqrt (1 - ((j : ℝ) - 1) / A) :=
        Real.sqrt_le_sqrt (by linarith [div_le_div_of_nonneg_right hx.1.le hApos.le])
      have hlog_le : log (1 + Real.sqrt (1 - x / A)) ≤
          log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hint_diff : IntervalIntegrable (fun x => f x - f j) MeasureTheory.volume ((j : ℝ) - 1) j :=
      (hf_int_on ((j : ℝ) - 1) j hjm1_nn (by linarith) hj_le_min).sub intervalIntegrable_const
    have hint_rhs : IntervalIntegrable
        (fun x => (log (j : ℝ) - log x) +
          2 * (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) -
               log (1 + Real.sqrt (1 - (j : ℝ) / A))))
        MeasureTheory.volume ((j : ℝ) - 1) j :=
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').add intervalIntegrable_const
    have hmono_int : (∫ x in ((j : ℝ) - 1)..(j : ℝ), (f x - f j)) ≤
        ∫ x in ((j : ℝ) - 1)..(j : ℝ),
          ((log (j : ℝ) - log x) +
            2 * (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) -
                 log (1 + Real.sqrt (1 - (j : ℝ) / A)))) := by
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) hint_diff hint_rhs ?_
      rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      exact hdom_pt x hx
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
      intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_const, integral_log] at hmono_int
    simp only [sub_sub_cancel, one_smul] at hmono_int
    have hlog_part : log (j : ℝ) - ((j : ℝ) * log (j : ℝ) - (j : ℝ) -
        (((j : ℝ) - 1) * log ((j : ℝ) - 1) - ((j : ℝ) - 1))) ≤
        if j = 1 then 1 else log ((j : ℝ) / ((j : ℝ) - 1)) := by
      by_cases hj_eq1 : j = 1
      · subst hj_eq1; simp
      · rw [if_neg hj_eq1]
        have hjm1_pos : 0 < (j : ℝ) - 1 := by
          have : 2 ≤ j := by omega
          have : (2 : ℝ) ≤ j := by exact_mod_cast this
          linarith
        rw [Real.log_div hj_pos.ne' hjm1_pos.ne']
        -- Need: 1 - (j - 1) * log(j / (j - 1)) ≤ log(j / (j - 1))? Wait:
        -- LHS = 1 - (j - 1) * (log j - log (j - 1)) = 1 - (j - 1) * log(1 + 1/(j - 1))
        -- Actually, even simpler: on [j-1, j], log(j/x) ≤ log(j/(j-1)) directly!
        -- Wait: we already evaluated the exact integral = 1 - (j-1) * log(j/(j-1))!
        -- Is 1 - (j-1) * log(j/(j-1)) ≤ log(j/(j-1))?
        -- That's 1 ≤ j * log(j/(j-1)) = j * (-log(1 - 1/j)) ≥ j * (1/j) = 1! YES!
        have hlog_ge : 1 / (j : ℝ) ≤ log (j : ℝ) - log ((j : ℝ) - 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hjm1_pos hj_pos)
          rw [Real.log_div hjm1_pos.ne' hj_pos.ne'] at h
          have h1 : ((j : ℝ) - 1) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by field_simp [hj_pos.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hj_pos.le
        rw [mul_one_div_cancel hj_pos.ne'] at hmul
        linarith
    linarith
  -- Sum hcell over j ∈ Icc 1 ℓ (telescoping!)
  have hsum_cells :
      (∑ j ∈ Finset.Icc 1 ℓ, ((∫ x in ((j : ℝ) - 1)..(j : ℝ), f x) - f j)) ≤
        1 + log (ℓ : ℝ) + 2 * log 2 := by
    have htele1 : ∀ m : ℕ, 1 ≤ m →
        (∑ j ∈ Finset.Icc 1 m, if j = 1 then (1 : ℝ) else log ((j : ℝ) / ((j : ℝ) - 1))) =
          1 + log (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih hr1, if_neg (by omega)]
          have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.log_div (by positivity) hr_pos.ne']
          ring
    have htele2 : ∀ m : ℕ, (m : ℝ) ≤ A →
        (∑ j ∈ Finset.Icc 1 m,
          (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) - log (1 + Real.sqrt (1 - (j : ℝ) / A)))) =
        log 2 - log (1 + Real.sqrt (1 - (m : ℝ) / A)) := by
      intro m
      induction m with
      | zero => intro _; simp [show (1 : ℝ) + 1 = 2 by norm_num]
      | succ r ih =>
        intro hr
        have hr' : (r : ℝ) ≤ A := (by exact_mod_cast Nat.le_succ r : (r : ℝ) ≤ (r + 1 : ℕ)).trans hr
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hr']
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        ring
    calc
      ∑ j ∈ Finset.Icc 1 ℓ, ((∫ x in ((j : ℝ) - 1)..(j : ℝ), f x) - f j)
          ≤ ∑ j ∈ Finset.Icc 1 ℓ,
              ((if j = 1 then (1 : ℝ) else log ((j : ℝ) / ((j : ℝ) - 1))) +
                2 * (log (1 + Real.sqrt (1 - ((j : ℝ) - 1) / A)) -
                     log (1 + Real.sqrt (1 - (j : ℝ) / A)))) :=
        sum_le_sum fun j hj => hcell j hj
      _ = (1 + log (ℓ : ℝ)) + 2 * (log 2 - log (1 + Real.sqrt (1 - (ℓ : ℝ) / A))) := by
        rw [sum_add_distrib, ← mul_sum, htele1 ℓ hℓ1, htele2 ℓ hℓ_le_A]
      _ ≤ 1 + log (ℓ : ℝ) + 2 * log 2 := by
        have hnn : 0 ≤ log (1 + Real.sqrt (1 - (ℓ : ℝ) / A)) :=
          Real.log_nonneg (by linarith [Real.sqrt_nonneg (1 - (ℓ : ℝ) / A)])
        linarith
  -- Bound the tail ∫_ℓ^{min k A} f x dx ≤ 2 * log (1 + √2)
  have htail : ∫ x in (ℓ : ℝ)..min (k : ℝ) A, f x ≤ 2 * log (1 + Real.sqrt 2) := by
    by_cases hcase : k ≤ Nat.floor A
    · have hℓk : ℓ = k := by rw [hℓ, min_eq_left hcase]
      have hkA : (k : ℝ) ≤ A := (Nat.cast_le.mpr hcase).trans (Nat.floor_le hApos.le)
      rw [hℓk, min_eq_left hkA, intervalIntegral.integral_same]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.sqrt_nonneg 2]))
    · push Not at hcase
      have hℓfl : ℓ = Nat.floor A := by rw [hℓ, min_eq_right hcase.le]
      have hdiff_le1 : min (k : ℝ) A - (ℓ : ℝ) ≤ 1 := by
        have h1 : A < (Nat.floor A : ℝ) + 1 := Nat.lt_floor_add_one A
        have h2 : min (k : ℝ) A ≤ A := min_le_right _ _
        rw [hℓfl]; linarith
      have hA_le_2ℓ : A ≤ 2 * (ℓ : ℝ) := by
        have h1 : A < (Nat.floor A : ℝ) + 1 := Nat.lt_floor_add_one A
        have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
        rw [hℓfl] at h2 ⊢; linarith
      have hf_tail_le : ∀ x ∈ Set.Ioc (ℓ : ℝ) (min (k : ℝ) A), f x ≤ 2 * log (1 + Real.sqrt 2) := by
        intro x hx
        have hx0 : 0 < x := hℓ_pos.trans hx.1
        have hxA : x ≤ A := hx.2.trans (min_le_right _ _)
        have hAx_le2 : A / x ≤ 2 := by
          rw [div_le_iff₀ hx0]
          linarith [hx.1, hA_le_2ℓ]
        dsimp [f]
        unfold Real.arcosh
        rw [Real.sq_sqrt (by positivity)]
        have h1 : Real.sqrt (A / x) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hAx_le2
        have h2 : Real.sqrt (A / x - 1) ≤ 1 := by
          rw [Real.sqrt_le_one]; linarith
        have hlog := Real.log_le_log (by positivity) (show Real.sqrt (A / x) + Real.sqrt (A / x - 1) ≤ 1 + Real.sqrt 2 by linarith)
        linarith
      calc
        ∫ x in (ℓ : ℝ)..min (k : ℝ) A, f x
            ≤ ∫ _x in (ℓ : ℝ)..min (k : ℝ) A, (2 * log (1 + Real.sqrt 2)) := by
          refine intervalIntegral.integral_mono_ae_restrict hℓ_le_min
            (hf_int_on ℓ (min (k : ℝ) A) hℓ_pos.le hℓ_le_min le_rfl) intervalIntegrable_const ?_
          rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
          exact hf_tail_le x hx
        _ = (min (k : ℝ) A - (ℓ : ℝ)) * (2 * log (1 + Real.sqrt 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * (2 * log (1 + Real.sqrt 2)) := by
          refine mul_le_mul_of_nonneg_right hdiff_le1 ?_
          exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.sqrt_nonneg 2]))
        _ = 2 * log (1 + Real.sqrt 2) := one_mul _
  -- Combine hsplit_top, hsplit_sum, hsum_cells, htail
  rw [hsplit_top, hsplit_sum ℓ hℓ_le_min]
  rw [show (∑ j ∈ Finset.Icc 1 ℓ, ∫ x in ((j : ℝ) - 1)..(j : ℝ), f x) +
        (∫ x in (ℓ : ℝ)..min (k : ℝ) A, f x) - ∑ j ∈ Finset.Icc 1 ℓ, f j =
      (∑ j ∈ Finset.Icc 1 ℓ, ((∫ x in ((j : ℝ) - 1)..(j : ℝ), f x) - f j)) +
        (∫ x in (ℓ : ℝ)..min (k : ℝ) A, f x) by
    rw [sum_sub_distrib]; ring]
  linarith [hsum_cells, htail]

/-- Theorem 3(2): Non-asymptotic Krawtchouk sphere-code lower bound:
`ln F_b(n, k) ≥ G(2A, k) - ln max(ℓ, 1) - 6`. -/
theorem log_F_ge_G_sub {n k b d t : ℕ}
    (hb : 2 ≤ b) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) (ht : 2 * t < d)
    (hp_ge : (1 : ℝ) / (2 : ℝ) ^ b ≤ (d.choose t : ℝ) / (2 : ℝ) ^ d)
    (hkl : k - min k (Nat.floor (((d : ℝ) - 2 * t) ^ 2 / (4 * d))) ≤ n - d) :
    G (2 * (((d : ℝ) - 2 * t) ^ 2 / (4 * d))) k -
      log ((max (min k (Nat.floor (((d : ℝ) - 2 * t) ^ 2 / (4 * d)))) 1 : ℕ) : ℝ) - 6 ≤
      log (F n k b) := by
  let L : ℝ := (d : ℝ) - 2 * t
  let A : ℝ := L ^ 2 / (4 * d)
  let ℓ : ℕ := min k (Nat.floor A)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hL_pos : 0 < L := by
    dsimp [L]
    have hlt : (2 * t : ℝ) < (d : ℝ) := by exact_mod_cast ht
    linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hF_ge1 : (1 : ℝ) ≤ F n k b := one_le_F hkn (by omega)
  have hlogF_nn : 0 ≤ log (F n k b) := Real.log_nonneg hF_ge1
  by_cases hA1 : A < 1
  · -- When A < 1: G(2A, k) ≤ 2A < 2, log(max ℓ 1) ≥ 0, so LHS < 2 - 0 - 6 = -4 < 0 ≤ log F
    have hG_le : G (2 * A) k ≤ 2 * A := G_le_B (by linarith) hk_pos
    have hmax1 : (1 : ℝ) ≤ (max ℓ 1 : ℕ) := by exact_mod_cast le_max_right ℓ 1
    have hlogm_nn : 0 ≤ log ((max ℓ 1 : ℕ) : ℝ) := Real.log_nonneg hmax1
    linarith
  · push Not at hA1
    have hfl1 : 1 ≤ Nat.floor A := Nat.le_floor (by exact_mod_cast hA1)
    have hℓ1 : 1 ≤ ℓ := le_min hk1 hfl1
    have hmax_eq : max ℓ 1 = ℓ := max_eq_left hℓ1
    have hℓ_le_A : (ℓ : ℝ) ≤ A :=
      (Nat.cast_le.mpr (min_le_right k (Nat.floor A))).trans (Nat.floor_le hA_pos.le)
    have hA_lt_d : A < d := by
      dsimp [A, L]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * d)]
      have hL_le : (d : ℝ) - 2 * t ≤ d := by linarith [show (0 : ℝ) ≤ 2 * t by positivity]
      nlinarith [hL_pos, hd_pos]
    have hℓd : ℓ ≤ d := by
      have : (ℓ : ℝ) < d := hℓ_le_A.trans_lt hA_lt_d
      exact_mod_cast this.le
    have hF_lb := sphere_code_F_lower hb hd1 hdn (by omega : t ≤ d) hp_ge hℓd (min_le_left _ _) hkl
    have hv_log := vSphere_sq_log_lower hd1 ht hℓ1 hℓ_le_A
    have hriem := riemann_sum_G_bound hA1 hk1 rfl
    have hc_lt6 := sphere_constant_lt_six
    have h1m_pos : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := by
      have : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hv_pos : 0 < vSphere d t ℓ ^ 2 := by
      have := (krawtchouk_ratio_induction hd1 ht ℓ hℓ1 hℓ_le_A).1
      positivity
    have hlog_mono : log ((1 - Real.exp (-(1 / 4 : ℝ))) * vSphere d t ℓ ^ 2) ≤ log (F n k b) :=
      Real.log_le_log (mul_pos h1m_pos hv_pos) hF_lb
    rw [Real.log_mul h1m_pos.ne' hv_pos.ne'] at hlog_mono
    rw [hmax_eq]
    have hsum_eq : ∑ j ∈ Finset.Icc 1 ℓ, 2 * Real.arcosh (Real.sqrt (A / j)) =
        2 * ∑ j ∈ Finset.Icc 1 ℓ, Real.arcosh (Real.sqrt (A / j)) := by rw [← mul_sum]
    linarith [hlog_mono, hv_log, hriem, hc_lt6, hsum_eq]

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds

