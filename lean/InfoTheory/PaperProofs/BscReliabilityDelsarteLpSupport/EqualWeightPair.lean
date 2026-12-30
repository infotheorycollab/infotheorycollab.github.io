import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.PairOverlap

/-!
# Equal-weight pair likelihoods on the original channel

Reindex the channel coordinates into the two disagreement classes and the
agreement class. The agreement class factors out with total mass one.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private abbrev ZeroOne {n : ℕ} (x x' : Fin n → Bool) :=
  {i : Fin n // x i = false ∧ x' i = true}

private abbrev OneZero {n : ℕ} (x x' : Fin n → Bool) :=
  {i : Fin n // x i = true ∧ x' i = false}

private abbrev Agreement {n : ℕ} (x x' : Fin n → Bool) :=
  {i : Fin n // x i = x' i}

private def splitPairCoordinates {n : ℕ} (x x' : Fin n → Bool) :
    ZeroOne x x' ⊕ (OneZero x x' ⊕ Agreement x x') ≃ Fin n where
  toFun
    | Sum.inl i => i.val
    | Sum.inr (Sum.inl i) => i.val
    | Sum.inr (Sum.inr i) => i.val
  invFun i :=
    if h01 : x i = false ∧ x' i = true then Sum.inl ⟨i, h01⟩
    else if h10 : x i = true ∧ x' i = false then Sum.inr (Sum.inl ⟨i, h10⟩)
    else Sum.inr (Sum.inr ⟨i, by
      cases hx : x i <;> cases hx' : x' i <;> simp_all⟩)
  left_inv := by
    rintro (⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩))
    · simp [hi]
    · simp [hi.1, hi.2]
    · cases hx : x i <;> cases hx' : x' i <;> simp_all
  right_inv := by
    intro i
    cases hx : x i <;> cases hx' : x' i <;> simp [hx, hx']

private def assembleOutputs {A B E : Type*} {n : ℕ} (e : A ⊕ (B ⊕ E) ≃ Fin n) (Y : Type*) :
    ((A → Y) × ((B → Y) × (E → Y))) ≃ (Fin n → Y) :=
  (Equiv.prodCongr (Equiv.refl (A → Y)) (Equiv.sumArrowEquivProdArrow B E Y).symm).trans
    ((Equiv.sumArrowEquivProdArrow A (B ⊕ E) Y).symm.trans (Equiv.arrowCongr e (Equiv.refl Y)))

private theorem assembleOutputs_apply {A B E Y : Type*} {n : ℕ} (e : A ⊕ (B ⊕ E) ≃ Fin n)
    (u : A → Y) (v : B → Y) (r : E → Y) (i : A ⊕ (B ⊕ E)) :
    assembleOutputs e Y (u, v, r) (e i) = Sum.elim u (Sum.elim v r) i := by
  rcases i with a | (b | k) <;> simp [assembleOutputs, Equiv.arrowCongr, Function.comp_def]

private theorem prodTrans_assembleOutputs {A B E Y : Type*} [Fintype A] [Fintype B] [Fintype E]
    [Fintype Y] {n : ℕ} (W : BinaryDMC Y) (e : A ⊕ (B ⊕ E) ≃ Fin n) (x : Fin n → Bool)
    {b₀ b₁ : Bool} (h₀ : ∀ a, x (e (Sum.inl a)) = b₀)
    (h₁ : ∀ b, x (e (Sum.inr (Sum.inl b))) = b₁)
    (u : A → Y) (v : B → Y) (r : E → Y) :
    W.prodTrans x (assembleOutputs e Y (u, v, r)) =
      (∏ a, W.trans b₀ (u a)) * ((∏ b, W.trans b₁ (v b)) *
        (∏ k, W.trans (x (e (Sum.inr (Sum.inr k)))) (r k))) := by
  unfold BinaryDMC.prodTrans
  rw [← Equiv.prod_comp e (fun i => W.trans (x i) (assembleOutputs e Y (u, v, r) i))]
  simp only [Fintype.prod_sum_type, assembleOutputs_apply, Sum.elim_inl, Sum.elim_inr, h₀, h₁]

/-- Equal-weight words have pair overlap at least their Bhattacharyya
coefficient divided by the polynomial histogram factor. -/
theorem equal_weight_pair_overlap_lower {Y : Type*} [Fintype Y] [DecidableEq Y]
    (W : BinaryDMC Y) (anchor : Y) {n : ℕ} (x x' : Fin n → Bool)
    (hWeight : hammingWeight x = hammingWeight x') (hz : 0 < W.zCoeff) :
    W.zCoeff ^ hammingDist x x' / (((n / 2 : ℕ) : ℝ) + 1) ^ (Fintype.card Y - 1) ≤
      ∑ y : Fin n → Y, min (W.prodTrans x y) (W.prodTrans x' y) := by
  let m := Fintype.card (ZeroOne x x')
  have hcounts := equal_weight_disagreement_counts hWeight
  have hcard : Fintype.card (OneZero x x') = m := by
    simpa only [m, ZeroOne, OneZero, Fintype.card_subtype] using hcounts.1.symm
  have hd : hammingDist x x' = 2 * m := by
    simpa only [m, ZeroOne, Fintype.card_subtype] using hcounts.2
  let e₀ : Fin m ≃ ZeroOne x x' := (Fintype.equivFin _).symm
  let e₁ : Fin m ≃ OneZero x x' := (Fintype.equivFinOfCardEq hcard).symm
  let e := (Equiv.sumCongr e₀ (Equiv.sumCongr e₁ (Equiv.refl (Agreement x x')))).trans
    (splitPairCoordinates x x')
  have h₀ (i : Fin m) : x (e (Sum.inl i)) = false := (e₀ i).property.1
  have h₀' (i : Fin m) : x' (e (Sum.inl i)) = true := (e₀ i).property.2
  have h₁ (i : Fin m) : x (e (Sum.inr (Sum.inl i))) = true := (e₁ i).property.1
  have h₁' (i : Fin m) : x' (e (Sum.inr (Sum.inl i))) = false := (e₁ i).property.2
  let agree (r : Agreement x x' → Y) := ∏ k, W.trans (x k.val) (r k)
  have hAgree₀ (r : Agreement x x' → Y) : 0 ≤ agree r := by
    apply Finset.prod_nonneg
    intro k _
    unfold BinaryDMC.trans
    split_ifs
    · exact W.P1_nonneg _
    · exact W.P0_nonneg _
  have hAgreeSum : ∑ r, agree r = 1 := by
    unfold agree
    rw [← Fintype.prod_sum (fun (k : Agreement x x') (y : Y) => W.trans (x k.val) y)]
    apply Finset.prod_eq_one
    intro k _
    cases x k.val <;> simp only [BinaryDMC.trans, Bool.false_eq_true, ↓reduceIte,
      W.P0_sum, W.P1_sum]
  have hCommon (r : Agreement x x' → Y) :
      (∏ k, W.trans (x' (e (Sum.inr (Sum.inr k)))) (r k)) = agree r := by
    exact Finset.prod_congr rfl fun k _ => congrArg (fun b => W.trans b (r k)) k.property.symm
  have hSplit (u v : Fin m → Y) (r : Agreement x x' → Y) :
      min (W.prodTrans x (assembleOutputs e Y (u, v, r)))
        (W.prodTrans x' (assembleOutputs e Y (u, v, r))) =
        min ((∏ i, W.P0 (u i)) * ∏ i, W.P1 (v i))
          ((∏ i, W.P1 (u i)) * ∏ i, W.P0 (v i)) * agree r := by
    rw [prodTrans_assembleOutputs W e x h₀ h₁, prodTrans_assembleOutputs W e x' h₀' h₁', hCommon]
    change min ((∏ i, W.P0 (u i)) * ((∏ i, W.P1 (v i)) * agree r))
      ((∏ i, W.P1 (u i)) * ((∏ i, W.P0 (v i)) * agree r)) = _
    rw [← mul_assoc, ← mul_assoc, ← min_mul_of_nonneg _ _ (hAgree₀ r)]
  have hSum :
      (∑ y : Fin n → Y, min (W.prodTrans x y) (W.prodTrans x' y)) =
        ∑ u : Fin m → Y, ∑ v : Fin m → Y,
          min ((∏ i, W.P0 (u i)) * ∏ i, W.P1 (v i))
            ((∏ i, W.P1 (u i)) * ∏ i, W.P0 (v i)) := by
    rw [← Equiv.sum_comp (assembleOutputs e Y)
      (fun y => min (W.prodTrans x y) (W.prodTrans x' y))]
    simp only [Fintype.sum_prod_type, hSplit]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, hAgreeSum, mul_one]
  have hd_le : hammingDist x x' ≤ n := by
    simpa only [hammingDist, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => x i ≠ x' i)
  have hm : m ≤ n / 2 := by omega
  rw [hd, hSum]
  refine le_trans ?_ (paired_product_overlap_lower W anchor m hz)
  apply div_le_div_of_nonneg_left (pow_nonneg hz.le _) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1) _

/-- Sum the equal-weight overlap bound over the unordered pairs of an indexed codebook. -/
theorem equal_weight_pair_sum_lower {Y : Type*} [Fintype Y] [DecidableEq Y]
    (W : BinaryDMC Y) (anchor : Y) {n M : ℕ} (C : Codebook n M)
    (hWeight : ∀ i j, hammingWeight (C i) = hammingWeight (C j)) (hz : 0 < W.zCoeff) :
    (1 / (((n / 2 : ℕ) : ℝ) + 1) ^ (Fintype.card Y - 1)) * Sz W.zCoeff C ≤
      (∑ y : Fin n → Y, T2val Finset.univ (fun i => W.prodTrans (C i) y)) / (M : ℝ) := by
  let pairs := (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2)
  let denominator := (((n / 2 : ℕ) : ℝ) + 1) ^ (Fintype.card Y - 1)
  have hTotal : (∑ y : Fin n → Y, T2val Finset.univ (fun i => W.prodTrans (C i) y)) =
      ∑ p ∈ pairs, ∑ y : Fin n → Y, min (W.prodTrans (C p.1) y) (W.prodTrans (C p.2) y) := by
    unfold T2val pairs
    rw [Finset.univ_product_univ, Finset.sum_comm]
  calc
    _ = (1 / (M : ℝ)) * (∑ p ∈ pairs, (W.zCoeff ^ hammingDist (C p.1) (C p.2) / denominator)) := by
      unfold Sz denominator pairs
      simp only [div_eq_mul_inv, one_mul, ← Finset.sum_mul]
      ring
    _ ≤ (1 / (M : ℝ)) * ∑ p ∈ pairs, ∑ y : Fin n → Y,
        min (W.prodTrans (C p.1) y) (W.prodTrans (C p.2) y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun p _ => equal_weight_pair_overlap_lower W anchor _ _ (hWeight _ _) hz
    _ = _ := by rw [hTotal, one_div, div_eq_mul_inv, mul_comm]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
