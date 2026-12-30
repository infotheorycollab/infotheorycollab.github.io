/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamEntropy

/-!
# Small-`r` and Large-`r` Crossover Asymptotics of `G(r)` (Theorem 2, Step 4)

This module proves the sign-reversal crossover of `G_skellam d i lam r`:
- `skellamEntropy_le_log2`: `0 ≤ skellamEntropy α β ≤ O(log₂(α + β + 2))`.
- `G_skellam_large_r`: `G(r) = lam r (d + i) log₂(1/lam) + O(log₂ r)` as `r → ∞`.
- `G_skellam_small_r`: `G(r) = -2 d i lam (1 - lam) r^2 log₂(1/r) + O(r^2)` as `r ↓ 0`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Problems.InsertionDeletionChannel
open scoped BigOperators

/-! ## Large-`r` upper bound on `skellamEntropy` -/

lemma skellamEntropy_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ skellamEntropy α β :=
  tsum_nonneg (fun z => negPLogP_nonneg_of_mem_Icc (skellamPMF_nonneg hα hβ z) (skellamPMF_le_one hα hβ z))

lemma skellamPMF_sum_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (S : Finset ℤ) :
    ∑ z ∈ S, skellamPMF α β z ≤ 1 := by
  set Z : ℕ := S.sup Int.natAbs
  have hfin : ∀ M : ℕ,
      ∑ z ∈ S, (if 0 ≤ z then ∑ k ∈ Finset.range M, poisPMF α k * poisPMF β (k + z.toNat)
                else ∑ k ∈ Finset.range M, poisPMF α (k + (-z).toNat) * poisPMF β k) ≤ 1 := by
    intro M
    let f : ℤ × ℕ → ℕ × ℕ := fun p =>
      if 0 ≤ p.1 then (p.2, p.2 + p.1.toNat) else (p.2 + (-p.1).toNat, p.2)
    have hfinj : Function.Injective f := by
      intro ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ h
      have hdiff : ∀ p : ℤ × ℕ, ((f p).2 : ℤ) - ((f p).1 : ℤ) = p.1 := by
        intro ⟨z, k⟩; simp only [f]; split_ifs <;> omega
      have hz : z₁ = z₂ := by
        calc z₁ = ((f (z₁, k₁)).2 : ℤ) - ((f (z₁, k₁)).1 : ℤ) := (hdiff (z₁, k₁)).symm
          _ = ((f (z₂, k₂)).2 : ℤ) - ((f (z₂, k₂)).1 : ℤ) := by rw [h]
          _ = z₂ := hdiff (z₂, k₂)
      subst hz
      simp only [f] at h
      split_ifs at h with h0
      · have := congrArg Prod.fst h; exact Prod.ext rfl this
      · have := congrArg Prod.snd h; exact Prod.ext rfl this
    have hfsub : (S ×ˢ Finset.range M).image f ⊆ Finset.range (M + Z) ×ˢ Finset.range (M + Z) := by
      intro q hq
      obtain ⟨⟨z, k⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hzS, hkM⟩ := Finset.mem_product.mp hmem
      have hk : k < M := Finset.mem_range.mp hkM
      have hzZ : z.natAbs ≤ Z := Finset.le_sup (f := Int.natAbs) hzS
      simp only [f, Finset.mem_product, Finset.mem_range]
      split_ifs <;> omega
    have hinj : ∑ z ∈ S, (if 0 ≤ z then ∑ k ∈ Finset.range M, poisPMF α k * poisPMF β (k + z.toNat)
                else ∑ k ∈ Finset.range M, poisPMF α (k + (-z).toNat) * poisPMF β k) ≤
        ∑ p ∈ Finset.range (M + Z) ×ˢ Finset.range (M + Z), poisPMF α p.1 * poisPMF β p.2 := by
      have h1 : ∑ z ∈ S, (if 0 ≤ z then ∑ k ∈ Finset.range M, poisPMF α k * poisPMF β (k + z.toNat)
                  else ∑ k ∈ Finset.range M, poisPMF α (k + (-z).toNat) * poisPMF β k) =
          ∑ p ∈ S ×ˢ Finset.range M, poisPMF α (f p).1 * poisPMF β (f p).2 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        split_ifs with hz <;> simp [f, hz]
      rw [h1, ← Finset.sum_image (f := fun q : ℕ × ℕ => poisPMF α q.1 * poisPMF β q.2) (fun a _ b _ h => hfinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hfsub
        (fun q _ _ => mul_nonneg (poisPMF_nonneg hα q.1) (poisPMF_nonneg hβ q.2))
    have hprod : ∑ p ∈ Finset.range (M + Z) ×ˢ Finset.range (M + Z), poisPMF α p.1 * poisPMF β p.2 =
        (∑ k ∈ Finset.range (M + Z), poisPMF α k) * (∑ l ∈ Finset.range (M + Z), poisPMF β l) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hA : ∑ k ∈ Finset.range (M + Z), poisPMF α k ≤ 1 := by
      rw [← poisPMF_tsum_one α]
      exact Summable.sum_le_tsum _ (fun k _ => poisPMF_nonneg hα k) (poisPMF_summable α)
    have hB : ∑ l ∈ Finset.range (M + Z), poisPMF β l ≤ 1 := by
      rw [← poisPMF_tsum_one β]
      exact Summable.sum_le_tsum _ (fun l _ => poisPMF_nonneg hβ l) (poisPMF_summable β)
    have hB_nn : 0 ≤ ∑ l ∈ Finset.range (M + Z), poisPMF β l :=
      Finset.sum_nonneg (fun l _ => poisPMF_nonneg hβ l)
    calc _ ≤ (∑ k ∈ Finset.range (M + Z), poisPMF α k) * (∑ l ∈ Finset.range (M + Z), poisPMF β l) := by
            rw [← hprod]; exact hinj
      _ ≤ 1 * 1 := mul_le_mul hA hB hB_nn (by norm_num)
      _ = 1 := one_mul 1
  have htend : ∀ T : Finset ℤ, Filter.Tendsto
      (fun M : ℕ => ∑ z ∈ T, (if 0 ≤ z then ∑ k ∈ Finset.range M, poisPMF α k * poisPMF β (k + z.toNat)
                else ∑ k ∈ Finset.range M, poisPMF α (k + (-z).toNat) * poisPMF β k))
      Filter.atTop (nhds (∑ z ∈ T, skellamPMF α β z)) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert z₀ S' hz₀ ih =>
      simp_rw [Finset.sum_insert hz₀]
      refine Filter.Tendsto.add ?_ ih
      by_cases hz : 0 ≤ z₀
      · simp only [skellamPMF, hz, ↓reduceIte]
        exact (skellamTerm_summable_nonneg hα hβ z₀.toNat).hasSum.tendsto_sum_nat
      · simp only [skellamPMF, hz, ↓reduceIte]
        exact (skellamTerm_summable_neg hα hβ (-z₀).toNat).hasSum.tendsto_sum_nat
  exact le_of_tendsto (htend S) (Filter.Eventually.of_forall hfin)

/-- Finite sum of `negPLogP` over nonnegative reals summing to `≤ 1` is at most `log₂ |S| + 2`. -/
lemma sum_negPLogP_le_log2_card {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ S, 0 ≤ p i) (hsum : ∑ i ∈ S, p i ≤ 1) (hS : S.Nonempty) :
    ∑ i ∈ S, negPLogP (p i) ≤ Real.logb 2 (S.card : ℝ) + 2 := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hpt : ∀ i ∈ S, negPLogP (p i) ≤ p i * Real.logb 2 (S.card : ℝ) + (1 / (S.card : ℝ)) / Real.log 2 := by
    intro i hi
    unfold negPLogP
    split_ifs with h
    · have hlog_nn : 0 ≤ Real.logb 2 (S.card : ℝ) := Real.logb_nonneg (by norm_num) hcard_ge1
      have : 0 ≤ p i * Real.logb 2 (S.card : ℝ) := mul_nonneg (hp0 i hi) hlog_nn
      positivity
    · have hpi_pos : 0 < p i := not_le.mp h
      have h1 : Real.log (1 / ((S.card : ℝ) * p i)) ≤ 1 / ((S.card : ℝ) * p i) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : -(p i * Real.log (p i)) = p i * Real.log (S.card : ℝ) + p i * Real.log (1 / ((S.card : ℝ) * p i)) := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt hpi_pos)]; ring
      have h3 : p i * Real.log (1 / ((S.card : ℝ) * p i)) ≤ 1 / (S.card : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hpi_pos)
        have hsimp : p i * (1 / ((S.card : ℝ) * p i) - 1) = 1 / (S.card : ℝ) - p i := by
          field_simp [ne_of_gt hcard_pos, ne_of_gt hpi_pos]
        linarith
      rw [log2_eq_logb', Real.logb, Real.logb, neg_mul, mul_div_assoc', ← neg_div, mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
  calc ∑ i ∈ S, negPLogP (p i)
      ≤ ∑ i ∈ S, (p i * Real.logb 2 (S.card : ℝ) + (1 / (S.card : ℝ)) / Real.log 2) :=
        Finset.sum_le_sum hpt
    _ = (∑ i ∈ S, p i) * Real.logb 2 (S.card : ℝ) + (S.card : ℝ) * ((1 / (S.card : ℝ)) / Real.log 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ i ∈ S, p i) * Real.logb 2 (S.card : ℝ) + 1 / Real.log 2 := by
        field_simp [ne_of_gt hcard_pos]
    _ ≤ 1 * Real.logb 2 (S.card : ℝ) + 2 := by
        have hlog_nn : 0 ≤ Real.logb 2 (S.card : ℝ) := Real.logb_nonneg (by norm_num) hcard_ge1
        have h1 : (∑ i ∈ S, p i) * Real.logb 2 (S.card : ℝ) ≤ 1 * Real.logb 2 (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hsum hlog_nn
        have h2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
        linarith
    _ = Real.logb 2 (S.card : ℝ) + 2 := by ring

/-- Upper bound `skellamEntropy α β ≤ log₂(32 * (α + β + 2) + 3) + 10` for all `α, β ≥ 0`. -/
theorem skellamEntropy_le_log2 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    skellamEntropy α β ≤ Real.logb 2 (32 * (α + β + 2) + 3) + 10 := by
  set M : ℕ := Nat.ceil (16 * (α + β + 1)) + 1
  have hM_ge : 16 * (α + β + 1) ≤ (M : ℝ) := by
    have := Nat.le_ceil (16 * (α + β + 1)); push_cast [M]; linarith
  have hM_le : (M : ℝ) ≤ 16 * (α + β + 1) + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * (α + β + 1) by linarith)
    push_cast [M]; linarith
  set S_M : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit : skellamEntropy α β =
      (∑ z ∈ S_M, negPLogP (skellamPMF α β z)) +
      (∑' z : {z : ℤ // z ∉ S_M}, negPLogP (skellamPMF α β z.val)) := by
    unfold skellamEntropy
    exact ((skellamEntropy_summable hα hβ).sum_add_tsum_compl (s := S_M)).symm
  -- Center bound `≤ log₂(2M + 1) + 2 ≤ log₂(32(α+β+2) + 3) + 2`.
  have hcenter : ∑ z ∈ S_M, negPLogP (skellamPMF α β z) ≤ Real.logb 2 (32 * (α + β + 2) + 3) + 2 := by
    have hne : S_M.Nonempty := ⟨0, by simp [S_M]⟩
    have h1 := sum_negPLogP_le_log2_card S_M (skellamPMF α β)
      (fun z _ => skellamPMF_nonneg hα hβ z) (skellamPMF_sum_le_one hα hβ S_M) hne
    have hcard : (S_M.card : ℝ) = 2 * (M : ℝ) + 1 := by
      have hc : S_M.card = 2 * M + 1 := by simp only [S_M, Int.card_Icc]; omega
      rw [hc]; push_cast; ring
    rw [hcard] at h1
    have hlog_le : Real.logb 2 (2 * (M : ℝ) + 1) ≤ Real.logb 2 (32 * (α + β + 2) + 3) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    linarith
  -- Tail bound: for `r ≥ M + 1`, `(α + β)^r / r! ≤ (1/4)^r`, so `2 √((α+β)^r/r!) ≤ 2 * (1/2)^r`.
  have htail_r : ∀ r : ℕ, M ≤ r → (α + β) ^ r / (r.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ r := by
    intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 1 ≤ r := le_trans (by omega : 1 ≤ M) hr
      exact_mod_cast this
    have hexp_le4 : Real.exp 1 ≤ 4 := exp_one_le_four
    -- `poisPMF r r ≤ 1` gives `r^r / r! ≤ exp r = (exp 1)^r`.
    have hstirl : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
      have h1 := poisPMF_le_one (Nat.cast_nonneg r) r
      unfold poisPMF at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (r : ℝ)))
      rw [mul_one, mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
      rw [← Real.exp_nat_mul, mul_one]; exact h2
    have hratio : (α + β) * Real.exp 1 / (r : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hr_pos]
      have hMr : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc (α + β) ^ r / (r.factorial : ℝ)
        = ((α + β) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
          rw [div_pow, div_mul_div_comm, mul_comm ((α + β) ^ r), mul_div_mul_left _ _ (ne_of_gt (pow_pos hr_pos r))]
      _ ≤ ((α + β) / (r : ℝ)) ^ r * (Real.exp 1) ^ r :=
          mul_le_mul_of_nonneg_left hstirl (by positivity)
      _ = ((α + β) * Real.exp 1 / (r : ℝ)) ^ r := by rw [← mul_pow, div_mul_eq_mul_div]
      _ ≤ (1 / 4 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hratio r
  have htail : (∑' z : {z : ℤ // z ∉ S_M}, negPLogP (skellamPMF α β z.val)) ≤ 8 := by
    have hgeom : Summable (fun r : ℕ => 2 * (1 / 2 : ℝ) ^ r) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    have hgeom_val : ∑' r : ℕ, 2 * (1 / 2 : ℝ) ^ r = 4 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hbound_z : ∀ z : {z : ℤ // z ∉ S_M},
        negPLogP (skellamPMF α β z.val) ≤ 2 * (1 / 2 : ℝ) ^ (z.val.natAbs - (M + 1)) := by
      intro z
      have hz : M + 1 ≤ z.val.natAbs := by
        have := z.property; simp only [S_M, Finset.mem_Icc] at this; omega
      have h1 := negPLogP_le_two_sqrt (skellamPMF_nonneg hα hβ z.val) (skellamPMF_le_one hα hβ z.val)
      have h2 := Real.sqrt_le_sqrt (le_trans (skellamPMF_le_div_factorial hα hβ z.val) (htail_r z.val.natAbs (by omega)))
      have hq : Real.sqrt ((1 / 4 : ℝ) ^ z.val.natAbs) = (1 / 2 : ℝ) ^ z.val.natAbs := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ z.val.natAbs)]
        congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hq] at h2
      have h3 : (1 / 2 : ℝ) ^ z.val.natAbs ≤ (1 / 2 : ℝ) ^ (z.val.natAbs - (M + 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
      linarith
    have hsplit_pos := ((skellamEntropy_summable hα hβ).subtype (· ∉ S_M)).tsum_subtype_add_tsum_subtype_compl
      (s := {z : {z : ℤ // z ∉ S_M} | 0 ≤ z.val})
    dsimp only [Function.comp_def] at hsplit_pos
    rw [← hsplit_pos]
    let ePos : ℕ ≃ {z : {z : ℤ // z ∉ S_M} // 0 ≤ z.val} :=
      { toFun := fun r => ⟨⟨(r : ℤ) + (M : ℤ) + 1, by simp only [S_M, Finset.mem_Icc]; omega⟩, by dsimp; omega⟩
        invFun := fun z => (z.val.val - ((M : ℤ) + 1)).toNat
        left_inv := fun r => by dsimp; omega
        right_inv := fun z => by
          have hz := z.val.property; have h0 := z.property
          simp only [S_M, Finset.mem_Icc] at hz
          apply Subtype.ext; apply Subtype.ext; dsimp; omega }
    let eNeg : ℕ ≃ {z : {z : ℤ // z ∉ S_M} // ¬ (0 ≤ z.val)} :=
      { toFun := fun r => ⟨⟨-((r : ℤ) + (M : ℤ) + 1), by simp only [S_M, Finset.mem_Icc]; omega⟩, by dsimp; omega⟩
        invFun := fun z => (-z.val.val - ((M : ℤ) + 1)).toNat
        left_inv := fun r => by dsimp; omega
        right_inv := fun z => by
          have hz := z.val.property; have h0 := z.property
          simp only [S_M, Finset.mem_Icc] at hz
          apply Subtype.ext; apply Subtype.ext; dsimp; omega }
    have hL : (∑' z : {z : {z : ℤ // z ∉ S_M} // 0 ≤ z.val}, negPLogP (skellamPMF α β z.val.val)) ≤ 4 := by
      rw [← ePos.tsum_eq, ← hgeom_val]
      refine Summable.tsum_le_tsum (fun r => ?_)
        ((ePos.summable_iff).mpr (((skellamEntropy_summable hα hβ).subtype _).subtype _)) hgeom
      have hnat : (ePos r).val.val.natAbs - (M + 1) = r := by dsimp [ePos]; omega
      simpa [hnat] using hbound_z (ePos r).val
    have hR : (∑' z : {z : {z : ℤ // z ∉ S_M} // ¬ (0 ≤ z.val)}, negPLogP (skellamPMF α β z.val.val)) ≤ 4 := by
      rw [← eNeg.tsum_eq, ← hgeom_val]
      refine Summable.tsum_le_tsum (fun r => ?_)
        ((eNeg.summable_iff).mpr (((skellamEntropy_summable hα hβ).subtype _).subtype _)) hgeom
      have hnat : (eNeg r).val.val.natAbs - (M + 1) = r := by dsimp [eNeg]; omega
      simpa [hnat] using hbound_z (eNeg r).val
    change (∑' z : {z : {z : ℤ // z ∉ S_M} // 0 ≤ z.val}, _) +
           (∑' z : {z : {z : ℤ // z ∉ S_M} // ¬ (0 ≤ z.val)}, _) ≤ 8
    linarith
  linarith

/-- **Theorem 2 (Large-`r` asymptotic of `G(r)`, eq. (18)).**
For any `d, i > 0` and `lam ∈ (0, 1)`, `G(r) = lam r (d + i) log₂(1/lam) + O(log₂ r)` as `r → ∞`. -/
theorem G_skellam_large_r (d i lam : ℝ) (hd : 0 < d) (hi : 0 < i) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 2 ≤ r →
      |G_skellam d i lam r - lam * r * (d + i) * Real.logb 2 (1 / lam)| ≤ C * Real.logb 2 r := by
  set K : ℝ := Real.logb 2 (32 * (d + i + 3) + 3) + 12
  have hK_nn : 0 ≤ K := by
    have : (1 : ℝ) ≤ 32 * (d + i + 3) + 3 := by linarith
    have := Real.logb_nonneg (b := 2) (by norm_num) this
    linarith
  refine ⟨2 * K + 2, by positivity, fun r hr => ?_⟩
  have hr_pos : 0 < r := by linarith
  have hlogr_ge1 : 1 ≤ Real.logb 2 r := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr
  -- Exact algebra for the non-Skellam terms in `G_skellam`:
  have hneg_pos : ∀ x : ℝ, 0 < x → -negPLogP x = x * Real.logb 2 x := by
    intro x hx; unfold negPLogP; rw [if_neg (not_le.mpr hx), log2_eq_logb']; ring
  have halg : G_skellam d i lam r - lam * r * (d + i) * Real.logb 2 (1 / lam) =
      lam * skellamEntropy (r * d) (r * i) - skellamEntropy (lam * r * d) (lam * r * i) := by
    unfold G_skellam F_skellam
    have h1 : -negPLogP (r * d) = r * d * Real.logb 2 (r * d) := hneg_pos _ (by positivity)
    have h2 : -negPLogP (r * i) = r * i * Real.logb 2 (r * i) := hneg_pos _ (by positivity)
    have h3 : -negPLogP (lam * r * d) = lam * r * d * Real.logb 2 (lam * r * d) := hneg_pos _ (by positivity)
    have h4 : -negPLogP (lam * r * i) = lam * r * i * Real.logb 2 (lam * r * i) := hneg_pos _ (by positivity)
    have hlogd : Real.logb 2 (lam * r * d) = Real.logb 2 lam + Real.logb 2 (r * d) := by
      rw [mul_assoc, Real.logb_mul (ne_of_gt hlam0) (by positivity)]
    have hlogi : Real.logb 2 (lam * r * i) = Real.logb 2 lam + Real.logb 2 (r * i) := by
      rw [mul_assoc, Real.logb_mul (ne_of_gt hlam0) (by positivity)]
    have hloginv : Real.logb 2 (1 / lam) = -Real.logb 2 lam := by rw [one_div, Real.logb_inv]
    rw [hloginv]
    have hneg1 : negPLogP (r * d) = -(r * d * Real.logb 2 (r * d)) := by linarith
    have hneg2 : negPLogP (r * i) = -(r * i * Real.logb 2 (r * i)) := by linarith
    have hneg3 : negPLogP (lam * r * d) = -(lam * r * d * Real.logb 2 (lam * r * d)) := by linarith
    have hneg4 : negPLogP (lam * r * i) = -(lam * r * i * Real.logb 2 (lam * r * i)) := by linarith
    rw [hneg1, hneg2, hneg3, hneg4, hlogd, hlogi]
    ring
  rw [halg]
  have hH1_nn : 0 ≤ skellamEntropy (r * d) (r * i) := skellamEntropy_nonneg (by positivity) (by positivity)
  have hH2_nn : 0 ≤ skellamEntropy (lam * r * d) (lam * r * i) := skellamEntropy_nonneg (by positivity) (by positivity)
  have hH_ub : ∀ s : ℝ, 0 ≤ s → s ≤ r → skellamEntropy (s * d) (s * i) ≤ (K + 1) * Real.logb 2 r := by
    intro s hs0 hsr
    have h1 := skellamEntropy_le_log2 (show 0 ≤ s * d by positivity) (show 0 ≤ s * i by positivity)
    have harg : 32 * (s * d + s * i + 2) + 3 ≤ r * (32 * (d + i + 3) + 3) := by nlinarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg
    rw [Real.logb_mul (ne_of_gt hr_pos) (by positivity)] at hlog
    simp only [K]
    nlinarith
  have h1 := hH_ub r (le_of_lt hr_pos) le_rfl
  have h2 := hH_ub (lam * r) (by positivity) (by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Small-`r` expansion of `skellamEntropy` and `G_skellam` -/

/-- Elementary bound `|exp(-x) - (1 - x)| ≤ x^2` for `x ∈ [0, 1]`. -/
lemma exp_neg_sub_one_sub_abs {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 := by
  rw [abs_le]
  have hlb : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have hub : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    have h1 := Real.add_one_le_exp x
    -- `exp(-x) = 1 / exp(x) ≤ 1 / (1 + x)` and `1 / (1 + x) ≤ 1 - x + x^2` (since `(1+x)(1-x+x^2) = 1 + x^3 ≥ 1`)!
    have hpos : 0 < 1 + x := by linarith
    have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hpos (by linarith)
    have h3 : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  constructor <;> linarith

/-- Elementary bound `|Real.log (1 + u)| ≤ 2 * |u|` for `|u| ≤ 1 / 2`. -/
lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu1 : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu2 : u ≤ 1 / 2 := (abs_le.mp hu).2
  have hpos : 0 < 1 + u := by linarith
  rw [abs_le]
  have hub : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlb : -2 * |u| ≤ Real.log (1 + u) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 + u)⁻¹ - 1 = -u / (1 + u) := by field_simp [ne_of_gt hpos]; ring
    rw [h2] at h1
    have h3 : -u / (1 + u) ≤ 2 * |u| := by
      rw [div_le_iff₀ hpos]
      have : -u ≤ |u| := neg_le_abs u
      nlinarith [abs_nonneg u]
    linarith
  constructor <;> linarith [le_abs_self u]

set_option maxHeartbeats 2400000 in
/-- Small-`r` expansion of `skellamEntropy (r * d) (r * i)`:
`skellamEntropy (r*d) (r*i) = r*(d+i)*log₂ e - r*d*log₂(r*d) - r*i*log₂(r*i) - 2*d*i*r^2*log₂(1/r) + O(r^2)`. -/
lemma skellamEntropy_small_r (d i : ℝ) (hd : 0 < d) (hi : 0 < i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
      |skellamEntropy (r * d) (r * i) -
        (r * (d + i) * Real.logb 2 (Real.exp 1) -
          r * d * Real.logb 2 (r * d) - r * i * Real.logb 2 (r * i) -
          2 * d * i * r ^ 2 * Real.logb 2 (1 / r))| ≤ C * r ^ 2 := by
  set s := d + i
  have hs_pos : 0 < s := by positivity
  set r0 : ℝ := min (1 / (4 * s)) (min (1 / (4 * (d + 1) * (i + 1))) (1 / 4))
  have hr0_pos : 0 < r0 := by positivity
  -- Split `skellamEntropy (r*d) (r*i)` into `S2 = {-2, -1, 0, 1, 2}` and `|z| ≥ 3`.
  set S2 : Finset ℤ := Finset.Icc (-2 : ℤ) 2
  -- We bound each term in `S2` and the tail `|z| ≥ 3` uniformly for `r ∈ (0, r0]`.
  -- Let's choose a generous explicit constant `C` at the end via `∃ C`.
  -- First prove each of the 6 pieces with explicit constants!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_inv : 1 / Real.log 2 ≤ 2 := by
    have := half_le_log_two; rw [div_le_iff₀ hlog2_pos]; linarith
  -- Helper for `z = 0`: `|negPLogP (p0) - r*s*log₂ e| ≤ C0 * r^2`.
  have hz0_bound : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
      |negPLogP (skellamPMF (r * d) (r * i) 0) - r * s * Real.logb 2 (Real.exp 1)| ≤ C0 * r ^ 2 := by
    refine ⟨20 * s ^ 2 + 8 * d * i + 4, by positivity, fun r hr hrr0 => ?_⟩
    have hrs : r * s ≤ 1 / 4 := by
      have h1 : r ≤ 1 / (4 * s) := le_trans hrr0 (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
      have h3 : 1 / (4 * s) * s = 1 / 4 := by field_simp [ne_of_gt hs_pos]
      linarith
    -- `p0 = ∑'_k poisPMF (rd) k * poisPMF (ri) k = exp(-rs) + ∑'_{k≥1} ...`
    have hp0_ge : Real.exp (-(r * s)) ≤ skellamPMF (r * d) (r * i) 0 := by
      unfold skellamPMF; rw [if_pos le_rfl]
      have h0 : poisPMF (r * d) 0 * poisPMF (r * i) 0 = Real.exp (-(r * s)) := by
        unfold poisPMF; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        rw [← Real.exp_add]; congr 1; simp only [s]; ring
      rw [← h0]
      exact Summable.le_tsum (skellamTerm_summable_nonneg (by positivity) (by positivity) 0) 0
        (fun k _ => mul_nonneg (poisPMF_nonneg (by positivity) k) (poisPMF_nonneg (by positivity) _))
    have hp0_le : skellamPMF (r * d) (r * i) 0 ≤ Real.exp (-(r * s)) + 2 * d * i * r ^ 2 := by
      unfold skellamPMF; rw [if_pos le_rfl]
      change (∑' k : ℕ, poisPMF (r * d) k * poisPMF (r * i) (k + 0)) ≤ _
      have hsplit := (skellamTerm_summable_nonneg (show 0 ≤ r * d by positivity) (show 0 ≤ r * i by positivity) 0).sum_add_tsum_nat_add 1
      rw [← hsplit, Finset.sum_range_one]
      have h0 : poisPMF (r * d) 0 * poisPMF (r * i) 0 = Real.exp (-(r * s)) := by
        unfold poisPMF; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        rw [← Real.exp_add]; congr 1; simp only [s]; ring
      rw [h0]
      have htail1 : ∑' k : ℕ, poisPMF (r * d) (k + 1) * poisPMF (r * i) (k + 1 + 0) ≤ 2 * d * i * r ^ 2 := by
        have hdom : ∀ k : ℕ, poisPMF (r * d) (k + 1) * poisPMF (r * i) (k + 1 + 0) ≤
            (d * i * r ^ 2) * (1 / 2 : ℝ) ^ k := by
          intro k
          have h1 := poisPMF_add_le (by positivity : 0 ≤ r * d) k 1
          have h2 := poisPMF_add_le (by positivity : 0 ≤ r * i) k 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1 h2
          have h3 : poisPMF (r * d) k ≤ (1 / 2 : ℝ) ^ k := by
            have hle := poisPMF_le_div_factorial (by positivity : 0 ≤ r * d) k
            have hrd : r * d ≤ 1 / 2 := by nlinarith
            have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
            calc poisPMF (r * d) k ≤ (r * d) ^ k / (k.factorial : ℝ) := hle
              _ ≤ (r * d) ^ k / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hfac
              _ = (r * d) ^ k := div_one _
              _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hrd k
          have h4 : poisPMF (r * i) k ≤ 1 := poisPMF_le_one (by positivity) k
          simp only [add_zero]
          calc poisPMF (r * d) (k + 1) * poisPMF (r * i) (k + 1)
              ≤ (poisPMF (r * d) k * (r * d)) * (poisPMF (r * i) k * (r * i)) :=
                mul_le_mul h1 h2 (poisPMF_nonneg (by positivity) _)
                  (mul_nonneg (poisPMF_nonneg (by positivity) k) (by positivity))
            _ ≤ ((1 / 2 : ℝ) ^ k * (r * d)) * (1 * (r * i)) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity))
                  (mul_le_mul_of_nonneg_right h4 (by positivity))
                  (mul_nonneg (poisPMF_nonneg (by positivity) k) (by positivity)) (by positivity)
            _ = (d * i * r ^ 2) * (1 / 2 : ℝ) ^ k := by ring
        have hgeom : Summable (fun k : ℕ => (d * i * r ^ 2) * (1 / 2 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        calc ∑' k : ℕ, poisPMF (r * d) (k + 1) * poisPMF (r * i) (k + 1 + 0)
            ≤ ∑' k : ℕ, (d * i * r ^ 2) * (1 / 2 : ℝ) ^ k :=
              Summable.tsum_le_tsum hdom
                ((summable_nat_add_iff 1).mpr (skellamTerm_summable_nonneg (by positivity) (by positivity) 0)) hgeom
          _ = (d * i * r ^ 2) * 2 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          _ = 2 * d * i * r ^ 2 := by ring
      linarith
    set p0 := skellamPMF (r * d) (r * i) 0
    have hp0_le1 : p0 ≤ 1 := skellamPMF_le_one (by positivity) (by positivity) 0
    have hexp_diff := exp_neg_sub_one_sub_abs (show 0 ≤ r * s by positivity) (by linarith)
    have hu_diff : |(1 - p0) - r * s| ≤ (s ^ 2 + 2 * d * i) * r ^ 2 := by
      have h1 := (abs_le.mp hexp_diff).1
      have h2 := (abs_le.mp hexp_diff).2
      rw [abs_le]; constructor <;> nlinarith
    set u := 1 - p0
    have hu0 : 0 ≤ u := by linarith
    have hu_half : u ≤ 1 / 2 := by
      have h1 : 1 - r * s ≤ Real.exp (-(r * s)) := by linarith [Real.add_one_le_exp (-(r * s))]
      linarith
    have hp0_pos : 0 < p0 := by linarith
    -- `negPLogP (1 - u) = -(1 - u) log(1 - u) / log 2`, and `|-(1-u) log(1-u) - u| ≤ 2 u^2` for `u ∈ [0, 1/2]`!
    have hlog_u : |-(p0 * Real.log p0) - u| ≤ 2 * u ^ 2 := by
      have h1 : Real.log p0 ≤ -u := by
        have := Real.log_le_sub_one_of_pos hp0_pos; linarith
      have h2 : -(u + 2 * u ^ 2) ≤ Real.log p0 := by
        have ha := Real.log_le_sub_one_of_pos (div_pos one_pos hp0_pos)
        rw [one_div, Real.log_inv] at ha
        have hb : p0⁻¹ - 1 = u / p0 := by simp only [u]; field_simp [ne_of_gt hp0_pos]
        rw [hb] at ha
        have hc : u / p0 ≤ u + 2 * u ^ 2 := by rw [div_le_iff₀ hp0_pos]; simp only [u]; nlinarith
        linarith
      rw [abs_le]
      have h3 : -(p0 * Real.log p0) ≥ p0 * u := by nlinarith
      have h4 : -(p0 * Real.log p0) ≤ p0 * (u + 2 * u ^ 2) := by nlinarith
      constructor <;> nlinarith [show p0 = 1 - u by simp only [u]; ring]
    have hneg_eq : negPLogP p0 = -(p0 * Real.log p0) / Real.log 2 := by
      unfold negPLogP; rw [if_neg (not_le.mpr hp0_pos), log2_eq_logb', Real.logb]; ring
    have hloge : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
      rw [Real.logb, Real.log_exp]
    rw [hneg_eq, hloge, mul_one_div, ← sub_div, abs_div, abs_of_pos hlog2_pos]
    have hu_le : u ≤ 2 * s * r := by
      have h1 : 1 - r * s ≤ Real.exp (-(r * s)) := by linarith [Real.add_one_le_exp (-(r * s))]
      linarith
    have hu2_le : u ^ 2 ≤ 4 * s ^ 2 * r ^ 2 := by nlinarith
    have hnum : |-(p0 * Real.log p0) - r * s| ≤ (9 * s ^ 2 + 2 * d * i) * r ^ 2 := by
      calc |-(p0 * Real.log p0) - r * s|
          = |(-(p0 * Real.log p0) - u) + (u - r * s)| := by ring_nf
        _ ≤ |-(p0 * Real.log p0) - u| + |u - r * s| := abs_add_le _ _
        _ ≤ 2 * u ^ 2 + (s ^ 2 + 2 * d * i) * r ^ 2 := add_le_add hlog_u hu_diff
        _ ≤ 2 * (4 * s ^ 2 * r ^ 2) + (s ^ 2 + 2 * d * i) * r ^ 2 := by linarith
        _ = (9 * s ^ 2 + 2 * d * i) * r ^ 2 := by ring
    calc |-(p0 * Real.log p0) - r * s| / Real.log 2
        ≤ ((9 * s ^ 2 + 2 * d * i) * r ^ 2) * (1 / Real.log 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hnum (le_of_lt hlog2_pos)
      _ ≤ ((9 * s ^ 2 + 2 * d * i) * r ^ 2) * 2 := mul_le_mul_of_nonneg_left hlog2_inv (by positivity)
      _ ≤ (20 * s ^ 2 + 8 * d * i + 4) * r ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg s]
  -- Helper for `z = 1` (and symmetrically `z = -1`):
  -- For any `a, b > 0` with `s = a + b`, `p_1(r*a, r*b) = r*b*(1 - r*s) + O(r^3)`, so
  -- `negPLogP (p_1(r*a, r*b)) = -r*b*log₂(r*b) - b*s*r^2*log₂(1/r) + O(r^2)`.
  have hz1_aux : ∀ a b : ℝ, 0 < a → 0 < b → a + b = s →
      ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
        |negPLogP (∑' k : ℕ, poisPMF (r * a) k * poisPMF (r * b) (k + 1)) -
          (-r * b * Real.logb 2 (r * b) - b * s * r ^ 2 * Real.logb 2 (1 / r))| ≤ C1 * r ^ 2 := by
    intro a b ha hb hab
    set K1 : ℝ := b * (s ^ 2 + 2 * a * b)
    refine ⟨4 * K1 + 4 * b * s * (|Real.logb 2 b| + 4) + 16 * b * s ^ 2 + 4 * K1 * (|Real.logb 2 b| + 4) + 4, by positivity,
      fun r hr hrr0 => ?_⟩
    have hrs : r * s ≤ 1 / 4 := by
      have h1 : r ≤ 1 / (4 * s) := le_trans hrr0 (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
      have h3 : 1 / (4 * s) * s = 1 / 4 := by field_simp [ne_of_gt hs_pos]
      linarith
    have hr1 : r ≤ 1 / 4 := le_trans hrr0 (le_trans (min_le_right _ _) (min_le_right _ _))
    set p1 := ∑' k : ℕ, poisPMF (r * a) k * poisPMF (r * b) (k + 1)
    have hsplit := (skellamTerm_summable_nonneg (show 0 ≤ r * a by positivity) (show 0 ≤ r * b by positivity) 1).sum_add_tsum_nat_add 1
    have h0_eq : poisPMF (r * a) 0 * poisPMF (r * b) 1 = r * b * Real.exp (-(r * s)) := by
      unfold poisPMF; simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
      have hexp : Real.exp (-(r * a)) * Real.exp (-(r * b)) = Real.exp (-(r * s)) := by
        rw [← Real.exp_add]; congr 1; rw [← hab]; ring
      calc Real.exp (-(r * a)) * (Real.exp (-(r * b)) * (r * b))
          = r * b * (Real.exp (-(r * a)) * Real.exp (-(r * b))) := by ring
        _ = r * b * Real.exp (-(r * s)) := by rw [hexp]
    have htail_le : ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1) ≤ 2 * a * b ^ 2 * r ^ 3 := by
      have hdom : ∀ k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1) ≤
          (a * b ^ 2 * r ^ 3) * (1 / 2 : ℝ) ^ k := by
        intro k
        have h1 := poisPMF_add_le (show 0 ≤ r * a by positivity) k 1
        have h2 := poisPMF_add_le (show 0 ≤ r * b by positivity) k 2
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
        have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [hfac2] at h2
        have h3 : poisPMF (r * a) k ≤ (1 / 2 : ℝ) ^ k := by
          have hle := poisPMF_le_div_factorial (show 0 ≤ r * a by positivity) k
          have hra : r * a ≤ 1 / 2 := by nlinarith
          have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          calc poisPMF (r * a) k ≤ (r * a) ^ k / (k.factorial : ℝ) := hle
            _ ≤ (r * a) ^ k / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hfac
            _ = (r * a) ^ k := div_one _
            _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hra k
        have h4 : poisPMF (r * b) k ≤ 1 := poisPMF_le_one (by positivity) k
        have hadd : k + 1 + 1 = k + 2 := by omega
        rw [hadd]
        calc poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 2)
            ≤ (poisPMF (r * a) k * (r * a)) * (poisPMF (r * b) k * ((r * b) ^ 2 / 2)) :=
              mul_le_mul h1 h2 (poisPMF_nonneg (by positivity) _)
                (mul_nonneg (poisPMF_nonneg (by positivity) k) (by positivity))
          _ ≤ ((1 / 2 : ℝ) ^ k * (r * a)) * (1 * ((r * b) ^ 2 / 2)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity))
                (mul_le_mul_of_nonneg_right h4 (by positivity))
                (mul_nonneg (poisPMF_nonneg (by positivity) k) (by positivity)) (by positivity)
          _ ≤ (a * b ^ 2 * r ^ 3) * (1 / 2 : ℝ) ^ k := by
              have : ((1 / 2 : ℝ) ^ k * (r * a)) * (1 * ((r * b) ^ 2 / 2)) =
                  (1 / 2) * ((a * b ^ 2 * r ^ 3) * (1 / 2 : ℝ) ^ k) := by ring
              rw [this]; nlinarith [show 0 ≤ (a * b ^ 2 * r ^ 3) * (1 / 2 : ℝ) ^ k by positivity]
      have hgeom : Summable (fun k : ℕ => (a * b ^ 2 * r ^ 3) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1)
          ≤ ∑' k : ℕ, (a * b ^ 2 * r ^ 3) * (1 / 2 : ℝ) ^ k :=
            Summable.tsum_le_tsum hdom
              ((summable_nat_add_iff 1).mpr (skellamTerm_summable_nonneg (by positivity) (by positivity) 1)) hgeom
        _ = 2 * a * b ^ 2 * r ^ 3 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have htail_nn : 0 ≤ ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1) :=
      tsum_nonneg (fun k => mul_nonneg (poisPMF_nonneg (by positivity) _) (poisPMF_nonneg (by positivity) _))
    have hp1_eq : p1 = r * b * Real.exp (-(r * s)) + ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1) := by
      simp only [p1]; rw [← hsplit, Finset.sum_range_one, h0_eq]
    have hp1_diff : |p1 - r * b * (1 - r * s)| ≤ K1 * r ^ 3 := by
      have hexp := exp_neg_sub_one_sub_abs (show 0 ≤ r * s by positivity) (by linarith)
      have h1 : |r * b * Real.exp (-(r * s)) - r * b * (1 - r * s)| ≤ b * s ^ 2 * r ^ 3 := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < r * b)]
        calc r * b * |Real.exp (-(r * s)) - (1 - r * s)|
            ≤ r * b * (r * s) ^ 2 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = b * s ^ 2 * r ^ 3 := by ring
      rw [hp1_eq]
      have h2 : r * b * Real.exp (-(r * s)) + (∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1)) -
          r * b * (1 - r * s) =
          (r * b * Real.exp (-(r * s)) - r * b * (1 - r * s)) +
          (∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1)) := by ring
      rw [h2]
      calc _ ≤ |r * b * Real.exp (-(r * s)) - r * b * (1 - r * s)| +
              |∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 1)| := abs_add_le _ _
        _ ≤ b * s ^ 2 * r ^ 3 + 2 * a * b ^ 2 * r ^ 3 := by rw [abs_of_nonneg htail_nn]; linarith
        _ = K1 * r ^ 3 := by simp only [K1]; ring
    -- Write `p1 = r * b * (1 + u)` where `|u| ≤ 2 * r * s ≤ 1 / 2`!
    set u := p1 / (r * b) - 1
    have hrb_pos : 0 < r * b := by positivity
    have hp1_u : p1 = r * b * (1 + u) := by simp only [u]; field_simp [ne_of_gt hrb_pos]; ring
    have hu_abs : |u| ≤ 2 * s * r := by
      have h1 : |u + r * s| ≤ (s ^ 2 + 2 * a * b) * r ^ 2 := by
        have heq : u + r * s = (p1 - r * b * (1 - r * s)) / (r * b) := by
          simp only [u]; field_simp [ne_of_gt hrb_pos]; ring
        rw [heq, abs_div, abs_of_pos hrb_pos]
        calc |p1 - r * b * (1 - r * s)| / (r * b)
            ≤ (K1 * r ^ 3) / (r * b) := div_le_div_of_nonneg_right hp1_diff (le_of_lt hrb_pos)
          _ = (s ^ 2 + 2 * a * b) * r ^ 2 := by simp only [K1]; field_simp [ne_of_gt hr, ne_of_gt hb]
      have h2 : (s ^ 2 + 2 * a * b) * r ^ 2 ≤ s * r := by
        have h3 : s ^ 2 + 2 * a * b ≤ 2 * s ^ 2 := by rw [← hab]; nlinarith [sq_nonneg (a - b)]
        calc (s ^ 2 + 2 * a * b) * r ^ 2 ≤ 2 * s ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg r)
          _ = (2 * (r * s)) * (s * r) := by ring
          _ ≤ (1 / 2) * (s * r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ s * r := by linarith [show 0 ≤ s * r by positivity]
      calc |u| = |(u + r * s) - r * s| := by ring_nf
        _ ≤ |u + r * s| + |r * s| := abs_sub _ _
        _ ≤ s * r + r * s := by rw [abs_of_pos (mul_pos hr hs_pos)]; linarith
        _ = 2 * s * r := by ring
    have hu_half : |u| ≤ 1 / 2 := by linarith
    have h1pu_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_half).1]
    have hp1_pos : 0 < p1 := by rw [hp1_u]; positivity
    have hneg_p1 : negPLogP p1 = -p1 * Real.logb 2 (r * b) - p1 * Real.logb 2 (1 + u) := by
      unfold negPLogP; rw [if_neg (not_le.mpr hp1_pos), log2_eq_logb']
      conv_lhs => rw [hp1_u]
      rw [Real.logb_mul (ne_of_gt hrb_pos) (ne_of_gt h1pu_pos), ← hp1_u]; ring
    have hlog_rb : Real.logb 2 (r * b) = -Real.logb 2 (1 / r) + Real.logb 2 b := by
      rw [Real.logb_mul (ne_of_gt hr) (ne_of_gt hb), one_div, Real.logb_inv]; ring
    have hlog1u : |Real.logb 2 (1 + u)| ≤ 8 * s * r := by
      rw [Real.logb, abs_div, abs_of_pos hlog2_pos]
      calc |Real.log (1 + u)| / Real.log 2
          ≤ (2 * |u|) * (1 / Real.log 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (abs_log_one_add_le hu_half) (le_of_lt hlog2_pos)
        _ ≤ (2 * (2 * s * r)) * 2 := mul_le_mul (by linarith) hlog2_inv (by positivity) (by positivity)
        _ = 8 * s * r := by ring
    have hp1_le : p1 ≤ 2 * r * b := by
      rw [hp1_u]; have := (abs_le.mp hu_half).2; nlinarith
    have hrlog : r * Real.logb 2 (1 / r) ≤ 4 := by
      have hlog_nn : 0 ≤ Real.logb 2 (1 / r) := Real.logb_nonneg (by norm_num) (by rw [one_le_div hr]; linarith)
      have h1 : Real.log (1 / r) ≤ 1 / r := by linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hr)]
      have h2 : r * Real.log (1 / r) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hr)
        rwa [mul_one_div_cancel (ne_of_gt hr)] at this
      rw [Real.logb, mul_div_assoc']
      calc r * Real.log (1 / r) / Real.log 2 ≤ 1 * (1 / Real.log 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 (le_of_lt hlog2_pos)
        _ ≤ 4 := by linarith
    have hlog_nn : 0 ≤ Real.logb 2 (1 / r) := Real.logb_nonneg (by norm_num) (by rw [one_le_div hr]; linarith)
    -- Expand `negPLogP p1 - (-r*b*log₂(r*b) - b*s*r^2*log₂(1/r))`
    have hexpand : negPLogP p1 - (-r * b * Real.logb 2 (r * b) - b * s * r ^ 2 * Real.logb 2 (1 / r)) =
        -(p1 - r * b * (1 - r * s)) * Real.logb 2 (r * b) +
        b * s * r ^ 2 * Real.logb 2 b - p1 * Real.logb 2 (1 + u) := by
      rw [hneg_p1, hlog_rb]; ring
    rw [hexpand]
    have hT1 : |-(p1 - r * b * (1 - r * s)) * Real.logb 2 (r * b)| ≤ K1 * (|Real.logb 2 b| + 4) * r ^ 2 := by
      rw [abs_mul, abs_neg]
      have hlog_abs : |Real.logb 2 (r * b)| ≤ Real.logb 2 (1 / r) + |Real.logb 2 b| := by
        rw [hlog_rb]
        calc |-Real.logb 2 (1 / r) + Real.logb 2 b| ≤ |-Real.logb 2 (1 / r)| + |Real.logb 2 b| := abs_add_le _ _
          _ = Real.logb 2 (1 / r) + |Real.logb 2 b| := by rw [abs_neg, abs_of_nonneg hlog_nn]
      calc |p1 - r * b * (1 - r * s)| * |Real.logb 2 (r * b)|
          ≤ (K1 * r ^ 3) * (Real.logb 2 (1 / r) + |Real.logb 2 b|) :=
            mul_le_mul hp1_diff hlog_abs (abs_nonneg _) (by positivity)
        _ = K1 * r ^ 2 * (r * Real.logb 2 (1 / r)) + K1 * |Real.logb 2 b| * r ^ 3 := by ring
        _ ≤ K1 * r ^ 2 * 4 + K1 * |Real.logb 2 b| * r ^ 2 := by
            have h3 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
            have h4 := mul_le_mul_of_nonneg_left hrlog (show 0 ≤ K1 * r ^ 2 by positivity)
            have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ K1 * |Real.logb 2 b| by positivity)
            linarith
        _ = K1 * (|Real.logb 2 b| + 4) * r ^ 2 := by ring
    have hT2 : |b * s * r ^ 2 * Real.logb 2 b| ≤ b * s * |Real.logb 2 b| * r ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < b * s * r ^ 2)]; ring_nf; exact le_rfl
    have hT3 : |p1 * Real.logb 2 (1 + u)| ≤ 16 * b * s * r ^ 2 := by
      rw [abs_mul, abs_of_pos hp1_pos]
      calc p1 * |Real.logb 2 (1 + u)| ≤ (2 * r * b) * (8 * s * r) :=
            mul_le_mul hp1_le hlog1u (abs_nonneg _) (by positivity)
        _ = 16 * b * s * r ^ 2 := by ring
    -- Note `16 * b * s` vs `16 * b * s^2`? Wait: `16 * b * s ≤ 4 * b * s * 4`! Yes, `4 * b * s * (|logb 2 b| + 4)` already has `16 * b * s`!
    have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := by
      intro x y z
      calc |x + y - z| ≤ |x + y| + |z| := abs_sub _ _
        _ ≤ |x| + |y| + |z| := by linarith [abs_add_le x y]
    have hsum := htri (-(p1 - r * b * (1 - r * s)) * Real.logb 2 (r * b))
      (b * s * r ^ 2 * Real.logb 2 b) (p1 * Real.logb 2 (1 + u))
    have hbd1 : 0 ≤ K1 * r ^ 2 := by positivity
    have hbd2 : 0 ≤ K1 * |Real.logb 2 b| * r ^ 2 := by positivity
    have hbd3 : 0 ≤ b * s * |Real.logb 2 b| * r ^ 2 := by positivity
    have hbd4 : 0 ≤ b * s ^ 2 * r ^ 2 := by positivity
    have hbd5 : 0 ≤ r ^ 2 := sq_nonneg r
    linarith only [hsum, hT1, hT2, hT3, hbd1, hbd2, hbd3, hbd4, hbd5]
  -- Helper for `z = 2` (and symmetrically `z = -2`):
  -- `p_2(r*a, r*b) = (b^2/2) r^2 + O(r^3)`, so `negPLogP (p_2) = b^2 r^2 log₂(1/r) + O(r^2)`.
  have hz2_aux : ∀ a b : ℝ, 0 < a → 0 < b → a + b = s →
      ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
        |negPLogP (∑' k : ℕ, poisPMF (r * a) k * poisPMF (r * b) (k + 2)) -
          b ^ 2 * r ^ 2 * Real.logb 2 (1 / r)| ≤ C2 * r ^ 2 := by
    intro a b ha hb hab
    set K2 : ℝ := b ^ 2 * (s + a * b)
    refine ⟨8 * K2 + 2 * b ^ 2 * (|Real.logb 2 (b ^ 2 / 2)| + 4) + 4, by positivity, fun r hr hrr0 => ?_⟩
    have hrs : r * s ≤ 1 / 4 := by
      have h1 : r ≤ 1 / (4 * s) := le_trans hrr0 (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
      have h3 : 1 / (4 * s) * s = 1 / 4 := by field_simp [ne_of_gt hs_pos]
      linarith
    have hr1 : r ≤ 1 / 4 := le_trans hrr0 (le_trans (min_le_right _ _) (min_le_right _ _))
    set p2 := ∑' k : ℕ, poisPMF (r * a) k * poisPMF (r * b) (k + 2)
    have hsplit := (skellamTerm_summable_nonneg (show 0 ≤ r * a by positivity) (show 0 ≤ r * b by positivity) 2).sum_add_tsum_nat_add 1
    have h0_eq : poisPMF (r * a) 0 * poisPMF (r * b) 2 = (b ^ 2 / 2) * r ^ 2 * Real.exp (-(r * s)) := by
      unfold poisPMF
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfac2, mul_pow]
      have hexp : Real.exp (-(r * a)) * Real.exp (-(r * b)) = Real.exp (-(r * s)) := by
        rw [← Real.exp_add]; congr 1; rw [← hab]; ring
      calc Real.exp (-(r * a)) * (Real.exp (-(r * b)) * (r ^ 2 * b ^ 2) / 2)
          = (b ^ 2 / 2) * r ^ 2 * (Real.exp (-(r * a)) * Real.exp (-(r * b))) := by ring
        _ = (b ^ 2 / 2) * r ^ 2 * Real.exp (-(r * s)) := by rw [hexp]
    have htail_le : ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2) ≤ a * b ^ 3 * r ^ 4 := by
      have hdom : ∀ k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2) ≤
          (a * b ^ 3 * r ^ 4 / 2) * (1 / 2 : ℝ) ^ k := by
        intro k
        have h1 := poisPMF_add_le (show 0 ≤ r * a by positivity) k 1
        have h2 := poisPMF_add_le (show 0 ≤ r * b by positivity) k 3
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
        have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
        rw [hfac3] at h2
        have h3 : poisPMF (r * a) k ≤ (1 / 2 : ℝ) ^ k := by
          have hle := poisPMF_le_div_factorial (show 0 ≤ r * a by positivity) k
          have hra : r * a ≤ 1 / 2 := by nlinarith
          have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          calc poisPMF (r * a) k ≤ (r * a) ^ k / (k.factorial : ℝ) := hle
            _ ≤ (r * a) ^ k / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hfac
            _ = (r * a) ^ k := div_one _
            _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hra k
        have h4 : poisPMF (r * b) k ≤ 1 := poisPMF_le_one (by positivity) k
        have hadd : k + 1 + 2 = k + 3 := by omega
        rw [hadd]
        calc poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 3)
            ≤ (poisPMF (r * a) k * (r * a)) * (poisPMF (r * b) k * ((r * b) ^ 3 / 6)) :=
              mul_le_mul h1 h2 (poisPMF_nonneg (by positivity) _)
                (mul_nonneg (poisPMF_nonneg (by positivity) k) (by positivity))
          _ ≤ ((1 / 2 : ℝ) ^ k * (r * a)) * (1 * ((r * b) ^ 3 / 6)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity))
                (mul_le_mul_of_nonneg_right h4 (by positivity))
                (mul_nonneg (poisPMF_nonneg (by positivity) k) (by positivity)) (by positivity)
          _ ≤ (a * b ^ 3 * r ^ 4 / 2) * (1 / 2 : ℝ) ^ k := by
              have : ((1 / 2 : ℝ) ^ k * (r * a)) * (1 * ((r * b) ^ 3 / 6)) =
                  (1 / 3) * ((a * b ^ 3 * r ^ 4 / 2) * (1 / 2 : ℝ) ^ k) := by ring
              rw [this]; nlinarith [show 0 ≤ (a * b ^ 3 * r ^ 4 / 2) * (1 / 2 : ℝ) ^ k by positivity]
      have hgeom : Summable (fun k : ℕ => (a * b ^ 3 * r ^ 4 / 2) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2)
          ≤ ∑' k : ℕ, (a * b ^ 3 * r ^ 4 / 2) * (1 / 2 : ℝ) ^ k :=
            Summable.tsum_le_tsum hdom
              ((summable_nat_add_iff 1).mpr (skellamTerm_summable_nonneg (by positivity) (by positivity) 2)) hgeom
        _ = a * b ^ 3 * r ^ 4 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have htail_nn : 0 ≤ ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2) :=
      tsum_nonneg (fun k => mul_nonneg (poisPMF_nonneg (by positivity) _) (poisPMF_nonneg (by positivity) _))
    have hp2_eq : p2 = (b ^ 2 / 2) * r ^ 2 * Real.exp (-(r * s)) +
        ∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2) := by
      simp only [p2]; rw [← hsplit, Finset.sum_range_one, h0_eq]
    set q2 := (b ^ 2 / 2) * r ^ 2
    have hq2_pos : 0 < q2 := by positivity
    have hrs_nn : 0 ≤ r * s := by positivity
    have hp2_diff : |p2 - q2| ≤ K2 * r ^ 3 := by
      have hexp1 : |Real.exp (-(r * s)) - 1| ≤ r * s := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
        linarith [Real.add_one_le_exp (-(r * s))]
      rw [hp2_eq]
      have h1 : q2 * Real.exp (-(r * s)) + (∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2)) - q2 =
          q2 * (Real.exp (-(r * s)) - 1) + (∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2)) := by ring
      rw [h1]
      calc _ ≤ |q2 * (Real.exp (-(r * s)) - 1)| + |∑' k : ℕ, poisPMF (r * a) (k + 1) * poisPMF (r * b) (k + 1 + 2)| :=
            abs_add_le _ _
        _ ≤ q2 * (r * s) + a * b ^ 3 * r ^ 4 := by
            rw [abs_mul, abs_of_pos hq2_pos, abs_of_nonneg htail_nn]
            exact add_le_add (mul_le_mul_of_nonneg_left hexp1 (le_of_lt hq2_pos)) htail_le
        _ ≤ K2 * r ^ 3 := by
            have hr4 : r ^ 4 ≤ r ^ 3 := by
              have : 0 ≤ r ^ 3 := by positivity
              calc r ^ 4 = r ^ 3 * r := by ring
                _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith) this
                _ = r ^ 3 := by ring
            have hab3 : a * b ^ 3 * r ^ 4 ≤ a * b ^ 3 * r ^ 3 :=
              mul_le_mul_of_nonneg_left hr4 (by positivity)
            have hq2s : q2 * (r * s) = (b ^ 2 * s / 2) * r ^ 3 := by simp only [q2]; ring
            have hpos_b2s : 0 ≤ b ^ 2 * s * r ^ 3 := by positivity
            simp only [K2]; linarith
    -- Bounds `q2 / 2 ≤ p2 ≤ 2 * q2`.
    have hp2_ge : q2 / 2 ≤ p2 := by
      have h1 : 1 / 2 ≤ Real.exp (-(r * s)) := by linarith [Real.add_one_le_exp (-(r * s))]
      rw [hp2_eq]; nlinarith
    have hp2_le : p2 ≤ 2 * q2 := by
      have h1 : Real.exp (-(r * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : a * b ^ 3 * r ^ 4 ≤ q2 := by
        have hra : r * a ≤ 1 / 4 := by nlinarith
        have hrb : r * b ≤ 1 / 4 := by nlinarith
        have hprod_ab : (r * a) * (r * b) ≤ 1 / 2 := by
          have := mul_le_mul hra hrb (by positivity) (by norm_num)
          linarith
        simp only [q2]
        have heq : a * b ^ 3 * r ^ 4 = ((r * a) * (r * b)) * (b ^ 2 * r ^ 2) := by ring
        rw [heq]
        have := mul_le_mul_of_nonneg_right hprod_ab (show 0 ≤ b ^ 2 * r ^ 2 by positivity)
        linarith
      rw [hp2_eq]
      have hq2_exp : q2 * Real.exp (-(r * s)) ≤ q2 := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hq2_pos)
        simpa only [mul_one] using this
      linarith
    have hp2_pos : 0 < p2 := by linarith
    have hlog_rat : |Real.logb 2 (p2 / q2)| ≤ 1 := by
      rw [abs_le]
      have hlo : (1 / 2 : ℝ) ≤ p2 / q2 := by rw [div_le_div_iff₀ (by norm_num) hq2_pos]; linarith
      have hhi : p2 / q2 ≤ 2 := by rw [div_le_iff₀ hq2_pos]; linarith
      have h1 : Real.logb 2 (1 / 2 : ℝ) ≤ Real.logb 2 (p2 / q2) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlo
      have h2 : Real.logb 2 (p2 / q2) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hhi
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at h1
      rw [Real.logb_self_eq_one (by norm_num)] at h2
      exact ⟨h1, h2⟩
    have hneg_p2 : negPLogP p2 = p2 * (2 * Real.logb 2 (1 / r) - Real.logb 2 (b ^ 2 / 2) - Real.logb 2 (p2 / q2)) := by
      unfold negPLogP; rw [if_neg (not_le.mpr hp2_pos), log2_eq_logb']
      have hprod : p2 = (b ^ 2 / 2) * (p2 / q2) * r ^ 2 := by
        simp only [q2]; field_simp [ne_of_gt hr, ne_of_gt hb]
      have hlog : Real.logb 2 p2 = Real.logb 2 (b ^ 2 / 2) + Real.logb 2 (p2 / q2) - 2 * Real.logb 2 (1 / r) := by
        conv_lhs => rw [hprod]
        rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by positivity) (by positivity),
            Real.logb_pow, one_div, Real.logb_inv]
        ring
      rw [hlog]; ring
    have hexp2 : negPLogP p2 - b ^ 2 * r ^ 2 * Real.logb 2 (1 / r) =
        (p2 - q2) * (2 * Real.logb 2 (1 / r)) - p2 * Real.logb 2 (b ^ 2 / 2) - p2 * Real.logb 2 (p2 / q2) := by
      rw [hneg_p2]; simp only [q2]; ring
    rw [hexp2]
    have hlog_nn : 0 ≤ Real.logb 2 (1 / r) := Real.logb_nonneg (by norm_num) (by rw [one_le_div hr]; linarith)
    have hrlog : r * Real.logb 2 (1 / r) ≤ 4 := by
      have h1 : Real.log (1 / r) ≤ 1 / r := by linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hr)]
      have h2 : r * Real.log (1 / r) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hr)
        rwa [mul_one_div_cancel (ne_of_gt hr)] at this
      rw [Real.logb, mul_div_assoc']
      calc r * Real.log (1 / r) / Real.log 2 ≤ 1 * (1 / Real.log 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 (le_of_lt hlog2_pos)
        _ ≤ 4 := by linarith
    have hT1 : |(p2 - q2) * (2 * Real.logb 2 (1 / r))| ≤ 8 * K2 * r ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hlog_nn)]
      calc |p2 - q2| * (2 * Real.logb 2 (1 / r))
          ≤ (K2 * r ^ 3) * (2 * Real.logb 2 (1 / r)) := mul_le_mul_of_nonneg_right hp2_diff (mul_nonneg (by norm_num) hlog_nn)
        _ = 2 * K2 * r ^ 2 * (r * Real.logb 2 (1 / r)) := by ring
        _ ≤ 2 * K2 * r ^ 2 * 4 := mul_le_mul_of_nonneg_left hrlog (by positivity)
        _ = 8 * K2 * r ^ 2 := by ring
    have hT2 : |p2 * Real.logb 2 (b ^ 2 / 2)| ≤ b ^ 2 * |Real.logb 2 (b ^ 2 / 2)| * r ^ 2 := by
      rw [abs_mul, abs_of_pos hp2_pos]
      have : p2 ≤ b ^ 2 * r ^ 2 := by simp only [q2] at hp2_le; linarith
      calc p2 * |Real.logb 2 (b ^ 2 / 2)| ≤ (b ^ 2 * r ^ 2) * |Real.logb 2 (b ^ 2 / 2)| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = b ^ 2 * |Real.logb 2 (b ^ 2 / 2)| * r ^ 2 := by ring
    have hT3 : |p2 * Real.logb 2 (p2 / q2)| ≤ b ^ 2 * r ^ 2 := by
      rw [abs_mul, abs_of_pos hp2_pos]
      have : p2 ≤ b ^ 2 * r ^ 2 := by simp only [q2] at hp2_le; linarith
      calc p2 * |Real.logb 2 (p2 / q2)| ≤ (b ^ 2 * r ^ 2) * 1 :=
            mul_le_mul this hlog_rat (abs_nonneg _) (by positivity)
        _ = b ^ 2 * r ^ 2 := by ring
    have htri : ∀ x y z : ℝ, |x - y - z| ≤ |x| + |y| + |z| := by
      intro x y z
      calc |x - y - z| ≤ |x - y| + |z| := abs_sub _ _
        _ ≤ |x| + |y| + |z| := by linarith [abs_sub x y]
    have hsum := htri ((p2 - q2) * (2 * Real.logb 2 (1 / r)))
      (p2 * Real.logb 2 (b ^ 2 / 2)) (p2 * Real.logb 2 (p2 / q2))
    have hbd1 : 0 ≤ b ^ 2 * |Real.logb 2 (b ^ 2 / 2)| * r ^ 2 := by positivity
    have hbd2 : 0 ≤ b ^ 2 * r ^ 2 := by positivity
    have hbd3 : 0 ≤ r ^ 2 := sq_nonneg r
    linarith only [hsum, hT1, hT2, hT3, hbd1, hbd2, hbd3]
  -- Tail `|z| ≥ 3`: for `|z| = 3, 4` bound `negPLogP p ≤ 2 * (p^(3/4))` or directly `≤ p * log₂(1/p)` with `p ≤ (rs)^3`;
  -- for `|z| ≥ 5`, `2 √p ≤ 2 (rs)^{|z|/2} ≤ 2 (rs)^{5/2} (1/2)^{|z|-5}`!
  have htail_bound : ∃ Ctail : ℝ, 0 ≤ Ctail ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
      (∑' z : {z : ℤ // z ∉ S2}, negPLogP (skellamPMF (r * d) (r * i) z.val)) ≤ Ctail * r ^ 2 := by
    refine ⟨32 * (s ^ 3 + s ^ 2 + 1), by positivity, fun r hr hrr0 => ?_⟩
    have hrs : r * s ≤ 1 / 4 := by
      have h1 : r ≤ 1 / (4 * s) := le_trans hrr0 (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
      have h3 : 1 / (4 * s) * s = 1 / 4 := by field_simp [ne_of_gt hs_pos]
      linarith
    -- Notice: for ANY `z` with `|z| ≥ 3`, `skellamPMF (rd) (ri) z ≤ (rs)^|z| / |z|! ≤ (rs)^3 * (1/4)^(|z|-3)`.
    -- Wait: for `|z| ≥ 5`, `2 * √((rs)^|z| / |z|!) ≤ 2 * (rs)^{5/2} * (1/2)^{|z|-5} ≤ 2 * s^2 * r^2 * (1/2)^{|z|-5}`!
    -- For `|z| = 3` or `4`, `p ≤ (rs)^3 ≤ 1/64`, and `negPLogP p` is increasing on `[0, 1/e]`,
    -- or simply `negPLogP p = p * log₂(1/p)` and `√(rs) ≤ 1/2`, wait:
    -- `negPLogP p ≤ 2 * √p` gives `(rs)^{3/2}` (not `r^2`) for `|z| = 3`!
    -- Instead for `p ∈ [0, 1]`: `-p log₂ p ≤ 2 * p^(3/4)`? Even simpler:
    -- `-(p log p) = (4/3) * p^(3/4) * (-(p^(1/4) * log (p^(1/4))))`? No, `-(p log p) = 4 * p^(3/4) * (-(p^(1/4) * log(p^(1/4)))) ≤ 4 * p^(3/4) / e ≤ 4 * p^(3/4) * log 2`!
    -- Let's check: for `|z| = 3`, `(p)^(3/4) ≤ ((rs)^3)^(3/4) = (rs)^(9/4) ≤ (rs)^2 = s^2 * r^2`!
    -- AND for ALL `|z| ≥ 3`, `p^(3/4) ≤ ((rs)^|z|)^(3/4) = (rs)^(3|z|/4) ≤ (rs)^2 * (1/4)^((|z|-3)/2)`!
    -- EVEN SIMPLER: `-(p log p) = 3 * p^(2/3) * (-(p^(1/3) log(p^(1/3)))) ≤ 3 * p^(2/3) / e ≤ 3 * p^(2/3) * log 2`,
    -- so `negPLogP p ≤ 3 * p^(2/3)`!
    -- Then for `|z| ≥ 3`, `p ≤ (rs)^|z| = (rs)^3 * (rs)^(|z|-3) ≤ (rs)^3 * (1/4)^(|z|-3)` (since `|z|! ≥ 1`),
    -- and `p^(2/3) ≤ ((rs)^3)^(2/3) * ((1/4)^(|z|-3))^(2/3) = (rs)^2 * (1/2)^(|z|-3)`!!
    -- OMG!! `(p)^(2/3)` works uniformly for ALL `|z| ≥ 3` in ONE SHOT with ZERO case split!!
    have hneg_rpow : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → negPLogP p ≤ 3 * p ^ ((2 : ℝ) / 3) := by
      intro p hp0 hp1
      unfold negPLogP
      split_ifs with h
      · positivity
      · have hp_pos : 0 < p := not_le.mp h
        have h3_pos : 0 < p ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hp_pos _
        have hexp : Real.exp (-1) ≤ 1 / 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h1
        have hbound : -(p ^ ((1 : ℝ) / 3) * Real.log (p ^ ((1 : ℝ) / 3))) ≤ Real.log 2 :=
          le_trans (mul_neg_log_le_inv_exp h3_pos) (le_trans hexp half_le_log_two)
        have hpow_eq : p ^ ((2 : ℝ) / 3) * p ^ ((1 : ℝ) / 3) = p := by
          rw [← Real.rpow_add hp_pos]; norm_num
        have hlog_eq : -(p * Real.log p) = 3 * p ^ ((2 : ℝ) / 3) * (-(p ^ ((1 : ℝ) / 3) * Real.log (p ^ ((1 : ℝ) / 3)))) := by
          rw [Real.log_rpow hp_pos]
          have : p ^ ((2 : ℝ) / 3) * (p ^ ((1 : ℝ) / 3) * ((1 / 3 : ℝ) * Real.log p)) = (1 / 3 : ℝ) * (p * Real.log p) := by
            rw [← mul_assoc, hpow_eq]; ring
          linarith
        rw [log2_eq_logb', Real.logb, neg_mul, mul_div_assoc', ← neg_div, div_le_iff₀ hlog2_pos]
        have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 3 * p ^ ((2 : ℝ) / 3))
        linarith
    have hdom_z : ∀ z : {z : ℤ // z ∉ S2},
        negPLogP (skellamPMF (r * d) (r * i) z.val) ≤ 3 * (s ^ 2 * r ^ 2) * (1 / 2 : ℝ) ^ (z.val.natAbs - 3) := by
      intro z
      have hz3 : 3 ≤ z.val.natAbs := by
        have := z.property; simp only [S2, Finset.mem_Icc] at this; omega
      have hp_nn : 0 ≤ skellamPMF (r * d) (r * i) z.val := skellamPMF_nonneg (by positivity) (by positivity) z.val
      have hp_le1 : skellamPMF (r * d) (r * i) z.val ≤ 1 := skellamPMF_le_one (by positivity) (by positivity) z.val
      have hp_fac : skellamPMF (r * d) (r * i) z.val ≤ (r * s) ^ 3 * (1 / 4 : ℝ) ^ (z.val.natAbs - 3) := by
        have h1 := skellamPMF_le_div_factorial (show 0 ≤ r * d by positivity) (show 0 ≤ r * i by positivity) z.val
        have hfac1 : (1 : ℝ) ≤ (z.val.natAbs.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hsum_rs : r * d + r * i = r * s := by simp only [s]; ring
        rw [hsum_rs] at h1
        have h2 : (r * s) ^ z.val.natAbs / (z.val.natAbs.factorial : ℝ) ≤ (r * s) ^ z.val.natAbs := by
          rw [div_le_iff₀ (by positivity)]
          exact le_mul_of_one_le_right (by positivity) hfac1
        have hsplit_pow : (r * s) ^ z.val.natAbs = (r * s) ^ 3 * (r * s) ^ (z.val.natAbs - 3) := by
          rw [← pow_add, Nat.add_sub_of_le hz3]
        have h3 : (r * s) ^ (z.val.natAbs - 3) ≤ (1 / 4 : ℝ) ^ (z.val.natAbs - 3) :=
          pow_le_pow_left₀ (by positivity) hrs _
        calc skellamPMF (r * d) (r * i) z.val ≤ (r * s) ^ z.val.natAbs := le_trans h1 h2
          _ = (r * s) ^ 3 * (r * s) ^ (z.val.natAbs - 3) := hsplit_pow
          _ ≤ (r * s) ^ 3 * (1 / 4 : ℝ) ^ (z.val.natAbs - 3) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hrpow_le : (skellamPMF (r * d) (r * i) z.val) ^ ((2 : ℝ) / 3) ≤
          (s ^ 2 * r ^ 2) * (1 / 2 : ℝ) ^ (z.val.natAbs - 3) := by
        have h1 := Real.rpow_le_rpow hp_nn hp_fac (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by positivity) (by positivity)] at h1
        have h2 : ((r * s) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = s ^ 2 * r ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num; ring
        have h3 : ((1 / 4 : ℝ) ^ (z.val.natAbs - 3)) ^ ((2 : ℝ) / 3) ≤ (1 / 2 : ℝ) ^ (z.val.natAbs - 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have h4 : ((1 / 4 : ℝ) ^ (((z.val.natAbs - 3 : ℕ) : ℝ) * (2 / 3))) =
              (((1 / 4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (z.val.natAbs - 3)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
          rw [h4]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          -- `(1/4)^(2/3) ≤ 1/2` since `(1/4)^2 = 1/16 ≤ 1/8 = (1/2)^3`!
          have hpow3 : ((1 / 4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by norm_num) hpow3
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
      exact le_trans (hneg_rpow _ hp_nn hp_le1) (by linarith [mul_le_mul_of_nonneg_left hrpow_le (by norm_num : (0 : ℝ) ≤ 3)])
    -- Sum over `z ∉ S2` by splitting on `0 ≤ z.val`:
    have hgeom : Summable (fun k : ℕ => 3 * (s ^ 2 * r ^ 2) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hgeom_val : ∑' k : ℕ, 3 * (s ^ 2 * r ^ 2) * (1 / 2 : ℝ) ^ k = 6 * s ^ 2 * r ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsplit_pos := ((skellamEntropy_summable (show 0 ≤ r * d by positivity) (show 0 ≤ r * i by positivity)).subtype (· ∉ S2)).tsum_subtype_add_tsum_subtype_compl
      (s := {z : {z : ℤ // z ∉ S2} | 0 ≤ z.val})
    dsimp only [Function.comp_def] at hsplit_pos
    rw [← hsplit_pos]
    let ePos : ℕ ≃ {z : {z : ℤ // z ∉ S2} // 0 ≤ z.val} :=
      { toFun := fun k => ⟨⟨(k : ℤ) + 3, by simp only [S2, Finset.mem_Icc]; omega⟩, by dsimp; omega⟩
        invFun := fun z => (z.val.val - 3).toNat
        left_inv := fun k => by dsimp; omega
        right_inv := fun z => by
          have hz := z.val.property; have h0 := z.property
          simp only [S2, Finset.mem_Icc] at hz
          apply Subtype.ext; apply Subtype.ext; dsimp; omega }
    let eNeg : ℕ ≃ {z : {z : ℤ // z ∉ S2} // ¬ (0 ≤ z.val)} :=
      { toFun := fun k => ⟨⟨-((k : ℤ) + 3), by simp only [S2, Finset.mem_Icc]; omega⟩, by dsimp; omega⟩
        invFun := fun z => (-z.val.val - 3).toNat
        left_inv := fun k => by dsimp; omega
        right_inv := fun z => by
          have hz := z.val.property; have h0 := z.property
          simp only [S2, Finset.mem_Icc] at hz
          apply Subtype.ext; apply Subtype.ext; dsimp; omega }
    have hL : (∑' z : {z : {z : ℤ // z ∉ S2} // 0 ≤ z.val}, negPLogP (skellamPMF (r * d) (r * i) z.val.val)) ≤ 6 * s ^ 2 * r ^ 2 := by
      rw [← ePos.tsum_eq, ← hgeom_val]
      refine Summable.tsum_le_tsum (fun k => ?_)
        ((ePos.summable_iff).mpr (((skellamEntropy_summable (by positivity) (by positivity)).subtype _).subtype _)) hgeom
      have hnat : (ePos k).val.val.natAbs - 3 = k := by dsimp [ePos]; omega
      simpa [hnat] using hdom_z (ePos k).val
    have hR' : (∑' z : {z : {z : ℤ // z ∉ S2} // ¬ (0 ≤ z.val)}, negPLogP (skellamPMF (r * d) (r * i) z.val.val)) ≤ 6 * s ^ 2 * r ^ 2 := by
      rw [← eNeg.tsum_eq, ← hgeom_val]
      refine Summable.tsum_le_tsum (fun k => ?_)
        ((eNeg.summable_iff).mpr (((skellamEntropy_summable (by positivity) (by positivity)).subtype _).subtype _)) hgeom
      have hnat : (eNeg k).val.val.natAbs - 3 = k := by dsimp [eNeg]; omega
      simpa [hnat] using hdom_z (eNeg k).val
    change (∑' z : {z : {z : ℤ // z ∉ S2} // 0 ≤ z.val}, _) +
           (∑' z : {z : {z : ℤ // z ∉ S2} // ¬ (0 ≤ z.val)}, _) ≤ _
    have hpos3 : 0 ≤ s ^ 3 * r ^ 2 := by positivity
    nlinarith [sq_nonneg r, sq_nonneg s, hpos3]
  -- Combine all 6 pieces (`z = 0, 1, -1, 2, -2` and `|z| ≥ 3`)!
  obtain ⟨C0, hC0_nn, h0⟩ := hz0_bound
  obtain ⟨C1p, hC1p_nn, h1p⟩ := hz1_aux d i hd hi rfl
  obtain ⟨C1m, hC1m_nn, h1m⟩ := hz1_aux i d hi hd (add_comm i d)
  obtain ⟨C2p, hC2p_nn, h2p⟩ := hz2_aux d i hd hi rfl
  obtain ⟨C2m, hC2m_nn, h2m⟩ := hz2_aux i d hi hd (add_comm i d)
  obtain ⟨Ctail, hCtail_nn, htail⟩ := htail_bound
  refine ⟨C0 + C1p + C1m + C2p + C2m + Ctail, by positivity, r0, hr0_pos, fun r hr hrr0 => ?_⟩
  have hsplit : skellamEntropy (r * d) (r * i) =
      (∑ z ∈ S2, negPLogP (skellamPMF (r * d) (r * i) z)) +
      (∑' z : {z : ℤ // z ∉ S2}, negPLogP (skellamPMF (r * d) (r * i) z.val)) := by
    unfold skellamEntropy
    exact ((skellamEntropy_summable (by positivity) (by positivity)).sum_add_tsum_compl (s := S2)).symm
  have hS2_eq : S2 = {-2, -1, 0, 1, 2} := by decide
  have hsum5 : ∑ z ∈ S2, negPLogP (skellamPMF (r * d) (r * i) z) =
      negPLogP (skellamPMF (r * d) (r * i) (-2)) +
      negPLogP (skellamPMF (r * d) (r * i) (-1)) +
      negPLogP (skellamPMF (r * d) (r * i) 0) +
      negPLogP (skellamPMF (r * d) (r * i) 1) +
      negPLogP (skellamPMF (r * d) (r * i) 2) := by
    rw [hS2_eq]; simp [Finset.sum_insert, Finset.sum_singleton]; ring
  -- Identify `skellamPMF (r*d) (r*i)` at `1, -1, 2, -2` with `hz1_aux`, `hz2_aux`:
  have hp1_id : skellamPMF (r * d) (r * i) 1 = ∑' k : ℕ, poisPMF (r * d) k * poisPMF (r * i) (k + 1) := by
    unfold skellamPMF; simp
  have hpm1_id : skellamPMF (r * d) (r * i) (-1) = ∑' k : ℕ, poisPMF (r * i) k * poisPMF (r * d) (k + 1) := by
    unfold skellamPMF; rw [if_neg (by omega)]
    congr 1; ext k; rw [mul_comm]; rfl
  have hp2_id : skellamPMF (r * d) (r * i) 2 = ∑' k : ℕ, poisPMF (r * d) k * poisPMF (r * i) (k + 2) := by
    unfold skellamPMF; simp
  have hpm2_id : skellamPMF (r * d) (r * i) (-2) = ∑' k : ℕ, poisPMF (r * i) k * poisPMF (r * d) (k + 2) := by
    unfold skellamPMF; rw [if_neg (by omega)]
    congr 1; ext k; rw [mul_comm]; rfl
  have hb0 := h0 r hr hrr0
  have hb1p := h1p r hr hrr0; rw [← hp1_id] at hb1p
  have hb1m := h1m r hr hrr0; rw [← hpm1_id] at hb1m
  have hb2p := h2p r hr hrr0; rw [← hp2_id] at hb2p
  have hb2m := h2m r hr hrr0; rw [← hpm2_id] at hb2m
  have hbt := htail r hr hrr0
  have hbt_nn : 0 ≤ ∑' z : {z : ℤ // z ∉ S2}, negPLogP (skellamPMF (r * d) (r * i) z.val) :=
    tsum_nonneg (fun z => negPLogP_nonneg_of_mem_Icc (skellamPMF_nonneg (by positivity) (by positivity) z.val)
      (skellamPMF_le_one (by positivity) (by positivity) z.val))
  rw [hsplit, hsum5]
  -- Algebraic cancellation: `d^2 + i^2 - d*(d+i) - i*(d+i) = -2*d*i`!
  have halg : (r * s * Real.logb 2 (Real.exp 1)) +
      (-r * i * Real.logb 2 (r * i) - i * s * r ^ 2 * Real.logb 2 (1 / r)) +
      (-r * d * Real.logb 2 (r * d) - d * s * r ^ 2 * Real.logb 2 (1 / r)) +
      (i ^ 2 * r ^ 2 * Real.logb 2 (1 / r)) +
      (d ^ 2 * r ^ 2 * Real.logb 2 (1 / r)) =
      r * (d + i) * Real.logb 2 (Real.exp 1) - r * d * Real.logb 2 (r * d) -
        r * i * Real.logb 2 (r * i) - 2 * d * i * r ^ 2 * Real.logb 2 (1 / r) := by
    simp only [s]; ring
  rw [← halg]
  rw [abs_le] at hb0 hb1p hb1m hb2p hb2m ⊢
  constructor <;> linarith

/-- **Theorem 2 (Small-`r` asymptotic of `G(r)`, eq. (17)).**
For any `d, i > 0` and `lam ∈ (0, 1)`, `G(r) = -2 d i lam (1 - lam) r^2 log₂(1/r) + O(r^2)` as `r ↓ 0`. -/
theorem G_skellam_small_r (d i lam : ℝ) (hd : 0 < d) (hi : 0 < i) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
      |G_skellam d i lam r - (-2 * d * i * lam * (1 - lam) * r ^ 2 * Real.logb 2 (1 / r))| ≤ C * r ^ 2 := by
  obtain ⟨C1, hC1_nn, r0, hr0_pos, h1⟩ := skellamEntropy_small_r d i hd hi
  refine ⟨2 * C1 + 2 * d * i * lam ^ 2 * |Real.logb 2 lam| + 1, by positivity, r0, hr0_pos, fun r hr hrr0 => ?_⟩
  have hF_small : ∀ s : ℝ, 0 < s → s ≤ r0 →
      |F_skellam (s * d) (s * i) - (s * (d + i) * (c_const - 1) - 2 * d * i * s ^ 2 * Real.logb 2 (1 / s))| ≤
        C1 * s ^ 2 := by
    intro s hs hsr0
    have hS := h1 s hs hsr0
    have hneg_d : negPLogP (s * d) = -(s * d * Real.logb 2 (s * d)) := by
      unfold negPLogP; rw [if_neg (not_le.mpr (by positivity : 0 < s * d)), log2_eq_logb']; ring
    have hneg_i : negPLogP (s * i) = -(s * i * Real.logb 2 (s * i)) := by
      unfold negPLogP; rw [if_neg (not_le.mpr (by positivity : 0 < s * i)), log2_eq_logb']; ring
    have heq : F_skellam (s * d) (s * i) - (s * (d + i) * (c_const - 1) - 2 * d * i * s ^ 2 * Real.logb 2 (1 / s)) =
        skellamEntropy (s * d) (s * i) -
          (s * (d + i) * Real.logb 2 (Real.exp 1) - s * d * Real.logb 2 (s * d) -
            s * i * Real.logb 2 (s * i) - 2 * d * i * s ^ 2 * Real.logb 2 (1 / s)) := by
      unfold F_skellam; rw [hneg_d, hneg_i]; ring
    rw [heq]; exact hS
  have hFr := hF_small r hr hrr0
  have hFlr := hF_small (lam * r) (by positivity) (by nlinarith)
  have hlog_lam : Real.logb 2 (1 / (lam * r)) = Real.logb 2 (1 / r) - Real.logb 2 lam := by
    rw [one_div, one_div, Real.logb_inv, Real.logb_inv, Real.logb_mul (ne_of_gt hlam0) (ne_of_gt hr)]; ring
  have halg : G_skellam d i lam r - (-2 * d * i * lam * (1 - lam) * r ^ 2 * Real.logb 2 (1 / r)) =
      lam * (F_skellam (r * d) (r * i) - (r * (d + i) * (c_const - 1) - 2 * d * i * r ^ 2 * Real.logb 2 (1 / r))) -
      (F_skellam (lam * r * d) (lam * r * i) - (lam * r * (d + i) * (c_const - 1) -
        2 * d * i * (lam * r) ^ 2 * Real.logb 2 (1 / (lam * r)))) -
      2 * d * i * lam ^ 2 * r ^ 2 * Real.logb 2 lam := by
    unfold G_skellam; rw [hlog_lam]; ring
  rw [halg]
  rw [abs_le] at hFr hFlr ⊢
  have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith
  have hterm3 : |2 * d * i * lam ^ 2 * r ^ 2 * Real.logb 2 lam| = 2 * d * i * lam ^ 2 * |Real.logb 2 lam| * r ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * d * i * lam ^ 2 * r ^ 2)]; ring
  have h3a := (abs_le.mp (le_of_eq hterm3)).1
  have h3b := (abs_le.mp (le_of_eq hterm3)).2
  constructor <;> nlinarith [sq_nonneg r]

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
