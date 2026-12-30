import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Identities
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Lemma 5(b): the exact hypergeometric reweighting of the conditional swap energy. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-! ### The hypergeometric law -/

/-- Expectation of `f(H)`, where `H` counts the successes in `q` draws without replacement from
a population with `a` successes and `b` failures. -/
noncomputable def hypExp (a b q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ p ∈ antidiagonal q, (a.choose p.1 : ℝ) * b.choose p.2 * f p.1) / (a + b).choose q

section hyp
variable {a b q : ℕ}

theorem hypExp_one (hq : q ≤ a + b) : hypExp a b q (fun _ => 1) = 1 := by
  unfold hypExp
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_choose_eq a b q)
  push_cast at h
  simp only [mul_one]
  rw [← h, div_self]
  exact_mod_cast (Nat.choose_pos hq).ne'

theorem hypExp_add (f g : ℕ → ℝ) :
    hypExp a b q (fun h => f h + g h) = hypExp a b q f + hypExp a b q g := by
  simp only [hypExp, mul_add, Finset.sum_add_distrib, add_div]

theorem hypExp_const_mul (c : ℝ) (f : ℕ → ℝ) :
    hypExp a b q (fun h => c * f h) = c * hypExp a b q f := by
  simp only [hypExp, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem hypExp_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) : hypExp a b q f ≤ hypExp a b q g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (h _) (by positivity)) (Nat.cast_nonneg _)

theorem sum_antidiagonal_mul_fst (a b q : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ antidiagonal (q + 1), ((a + 1).choose p.1 : ℝ) * b.choose p.2 * (p.1 * f p.1) =
      (a + 1) * ∑ p ∈ antidiagonal q, (a.choose p.1 : ℝ) * b.choose p.2 * f (p.1 + 1) := by
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq a p.1)
  push_cast at h
  simp only [Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  linear_combination (-(b.choose p.2 : ℝ) * f (p.1 + 1)) * h

theorem hypExp_mul_fst (hq : q ≤ a + b) (f : ℕ → ℝ) :
    hypExp (a + 1) b (q + 1) (fun h => h * f h) =
      ((q : ℝ) + 1) * (a + 1) / (a + 1 + b) * hypExp a b q (fun h => f (h + 1)) := by
  unfold hypExp
  rw [sum_antidiagonal_mul_fst]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (a + b) q)
  push_cast at h
  have c0 : ((a + b).choose q : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  have c1 : ((a + 1 + b).choose (q + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have c2 : (a : ℝ) + 1 + b ≠ 0 := by positivity
  rw [show a + b + 1 = a + 1 + b by ring] at h
  field_simp
  linear_combination (∑ p ∈ antidiagonal q, (a.choose p.1 : ℝ) * b.choose p.2 * f (p.1 + 1)) * h

theorem hypExp_zero_draws (f : ℕ → ℝ) : hypExp a b 0 f = f 0 := by simp [hypExp]

theorem hypExp_zero_successes (hq : q ≤ b) (f : ℕ → ℝ) : hypExp 0 b q f = f 0 := by
  have h1 : hypExp 0 b q f = hypExp 0 b q (fun _ => f 0 * 1) := by
    unfold hypExp
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h]; ring
    · rw [Nat.choose_eq_zero_of_lt h]; simp
  rw [h1, hypExp_const_mul, hypExp_one (by omega), mul_one]

/-- The hypergeometric mean. -/
theorem hypExp_mean (hq : q ≤ a + b) :
    hypExp a b q (fun h => (h : ℝ)) = (q : ℝ) * a / (a + b) := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; rw [hypExp_zero_draws]; simp
  rcases Nat.eq_zero_or_pos a with h' | h'
  · subst h'; rw [hypExp_zero_successes (by omega)]; simp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h'
  have := hypExp_mul_fst (a := a) (b := b) (q := q) (by omega) (fun _ => 1)
  simp only [mul_one] at this
  rw [this, hypExp_one (by omega)]
  push_cast
  ring

/-- The hypergeometric second factorial moment is at most the squared mean. -/
theorem hypExp_factorial_le (hq : q ≤ a + b) :
    hypExp a b q (fun h => (h : ℝ) * ((h : ℝ) - 1)) ≤ ((q : ℝ) * a / (a + b)) ^ 2 := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; rw [hypExp_zero_draws]; simp
  rcases Nat.eq_zero_or_pos a with h' | h'
  · subst h'; rw [hypExp_zero_successes (by omega)]; simp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h'
  have := hypExp_mul_fst (a := a) (b := b) (q := q) (by omega) (fun h => (h : ℝ) - 1)
  rw [this]
  have e : (fun h : ℕ => (((h + 1 : ℕ) : ℝ) - 1)) = fun h : ℕ => (h : ℝ) := by
    funext h; push_cast; ring
  rw [e, hypExp_mean (by omega)]
  push_cast
  rw [pow_two]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp only [Nat.cast_zero, mul_zero, add_zero, div_zero, zero_div]
    positivity
  · have h1 : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast h0
    rw [div_le_div_iff₀ h1 (by linarith)]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith [mul_nonneg hq0 hb, mul_nonneg this hb, mul_nonneg this this, mul_nonneg hq0 this]

theorem hypExp_abs_sub_le (hq : q ≤ a + b) (c : ℝ) :
    hypExp a b q (fun h => |(h : ℝ) - c|) ≤
      |(q : ℝ) * a / (a + b) - c| + √((q : ℝ) * a / (a + b)) := by
  set μ := (q : ℝ) * a / (a + b) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hvar : hypExp a b q (fun h => ((h : ℝ) - μ) ^ 2) ≤ μ := by
    have e : (fun h : ℕ => ((h : ℝ) - μ) ^ 2) =
        fun h : ℕ => (h : ℝ) * ((h : ℝ) - 1) + ((1 - 2 * μ) * (h : ℝ) + μ ^ 2 * 1) := by
      funext h; ring
    rw [e, hypExp_add, hypExp_add, hypExp_const_mul, hypExp_const_mul, hypExp_mean hq,
      hypExp_one hq, ← hμ]
    have := hypExp_factorial_le (a := a) (b := b) (q := q) hq
    rw [← hμ] at this
    nlinarith
  have hdev : hypExp a b q (fun h => |(h : ℝ) - μ|) ≤ √μ := by
    rcases hμ0.eq_or_lt with h0 | h0
    · rw [← h0] at hvar ⊢
      rw [sqrt_zero]
      refine le_trans (hypExp_mono fun h => ?_) hvar
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg h)]
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp
      · have : (1 : ℝ) ≤ h := by exact_mod_cast h'
        nlinarith
    · have hs := sqrt_pos.mpr h0
      have h1 := hypExp_mono (a := a) (b := b) (q := q)
        (f := fun h => |(h : ℝ) - μ|)
        (g := fun h => (1 / (2 * √μ)) * ((h : ℝ) - μ) ^ 2 + (√μ / 2) * 1) fun h => by
          have h2 : 0 ≤ (|(h : ℝ) - μ| - √μ) ^ 2 := sq_nonneg _
          have h3 := sq_abs ((h : ℝ) - μ)
          have h4 : (1 / (2 * √μ)) * ((h : ℝ) - μ) ^ 2 + √μ / 2 * 1 =
              (((h : ℝ) - μ) ^ 2 + √μ ^ 2) / (2 * √μ) := by field_simp
          rw [h4, le_div_iff₀ (by positivity)]
          nlinarith
      rw [hypExp_add, hypExp_const_mul, hypExp_const_mul, hypExp_one hq] at h1
      have h5 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 1 / (2 * √μ) by positivity)
      have h6 : 1 / (2 * √μ) * μ = √μ / 2 := by
        nth_rewrite 2 [← mul_self_sqrt hμ0]
        field_simp
      linarith
  have h1 := hypExp_mono (a := a) (b := b) (q := q) (f := fun h => |(h : ℝ) - c|)
    (g := fun h => |(h : ℝ) - μ| + |μ - c| * 1) fun h => by
      rw [mul_one]; exact abs_sub_le _ _ _
  rw [hypExp_add, hypExp_const_mul, hypExp_one hq] at h1
  linarith

end hyp

/-! ### Counting the unseen sets containing both swapped sites -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem count_unseen (S : SliceOn ι k) {i j : ι} (hi : i ∈ S.val) (hj : j ∉ S.val) {m : ℕ}
    (hm : 2 ≤ m) (g : ℕ → ℝ) :
    (∑ U ∈ powersetCard m univ, if i ∈ U ∧ j ∈ U then g (S.val ∩ U).card else 0) =
      ∑ p ∈ antidiagonal (m - 2), ((k - 1).choose p.1 : ℝ) *
        (Fintype.card ι - k - 1).choose p.2 * g (1 + p.1) := by
  set A := S.val.erase i with hA
  set B := (S.val)ᶜ.erase j with hB
  have hAc : A.card = k - 1 := by rw [hA, Finset.card_erase_of_mem hi, S.property]
  have hBc : B.card = Fintype.card ι - k - 1 := by
    rw [hB, Finset.card_erase_of_mem (Finset.mem_compl.mpr hj), Finset.card_compl, S.property]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.mem_compl.mp (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hx)
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hiA : i ∉ A := Finset.notMem_erase _ _
  have hjB : j ∉ B := Finset.notMem_erase _ _
  have hjA : j ∉ A := fun h => hj (Finset.mem_of_mem_erase h)
  have hiB : i ∉ B := fun h => Finset.mem_compl.mp (Finset.mem_of_mem_erase h) hi
  have hcard1 (U : Finset ι) (hiU : i ∈ U) : (S.val ∩ U).card = 1 + (U ∩ A).card := by
    have : S.val ∩ U = insert i (U ∩ A) := by
      ext x
      simp only [hA, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hx : x = i <;> simp [*]
      · rintro (rfl | ⟨h1, _, h2⟩); exacts [⟨hi, hiU⟩, ⟨h2, h1⟩]
    rw [this, Finset.card_insert_of_notMem (by simp [hiA])]; ring
  have hdecomp (U : Finset ι) (hiU : i ∈ U) (hjU : j ∈ U) :
      U = insert i (insert j (U ∩ A ∪ U ∩ B)) := by
    ext x
    simp only [hA, hB, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
      Finset.mem_compl]
    constructor
    · intro h
      by_cases h1 : x = i <;> by_cases h2 : x = j <;> by_cases h3 : x ∈ S.val <;> simp [*]
    · rintro (rfl | rfl | h | h); exacts [hiU, hjU, h.1, h.1]
  have hins (V W : Finset ι) (hV : V ⊆ A) (hW : W ⊆ B) :
      (insert i (insert j (V ∪ W))).card = 2 + V.card + W.card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hV
        (Finset.disjoint_of_subset_right hW hAB))]
    · ring
    · simp only [Finset.mem_union, not_or]; exact ⟨fun h => hjA (hV h), fun h => hjB (hW h)⟩
    · simp only [Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨hij, fun h => hiA (hV h), fun h => hiB (hW h)⟩
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun U => ((U ∩ A).card, (U ∩ B).card))
    (t := antidiagonal (m - 2))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    have h1 : ∀ U ∈ (((powersetCard m univ).filter fun U => i ∈ U ∧ j ∈ U).filter
        fun U => ((U ∩ A).card, (U ∩ B).card) = p), g (S.val ∩ U).card = g (1 + p.1) := by
      intro U hU
      simp only [Finset.mem_filter] at hU
      rw [hcard1 U hU.1.2.1, ← hU.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← hAc, ← hBc, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Nat.cast_mul,
      ← Finset.card_product]
    congr 1
    refine Finset.card_bij' (fun U _ => (U ∩ A, U ∩ B))
      (fun q _ => insert i (insert j (q.1 ∪ q.2))) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Prod.ext_iff] at hU
      simp only [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨Finset.inter_subset_right, hU.2.1⟩, ⟨Finset.inter_subset_right, hU.2.2⟩⟩
    · rintro ⟨V, W⟩ hq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hq
      have hVA : insert i (insert j (V ∪ W)) ∩ A = V := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | h | h, hx⟩
          exacts [(hiA hx).elim, (hjA hx).elim, h,
            (Finset.disjoint_left.mp hAB hx (hq.2.1 h)).elim]
        · exact fun h => ⟨Or.inr (Or.inr (Or.inl h)), hq.1.1 h⟩
      have hWB : insert i (insert j (V ∪ W)) ∩ B = W := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | h | h, hx⟩
          exacts [(hiB hx).elim, (hjB hx).elim,
            (Finset.disjoint_left.mp hAB (hq.1.1 h) hx).elim, h]
        · exact fun h => ⟨Or.inr (Or.inr (Or.inr h)), hq.2.1 h⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, true_or, or_true, and_true, hVA, hWB]
      refine ⟨?_, Prod.ext hq.1.2 hq.2.2⟩
      rw [hins V W hq.1.1 hq.2.1, hq.1.2, hq.2.2]
      omega
    · intro U hU
      simp only [Finset.mem_filter] at hU
      exact (hdecomp U hU.1.2.1 hU.1.2.2).symm
    · rintro ⟨V, W⟩ hq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hq
      refine Prod.ext ?_ ?_
      · ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | h | h, hx⟩
          exacts [(hiA hx).elim, (hjA hx).elim, h,
            (Finset.disjoint_left.mp hAB hx (hq.2.1 h)).elim]
        · exact fun h => ⟨Or.inr (Or.inr (Or.inl h)), hq.1.1 h⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | h | h, hx⟩
          exacts [(hiB hx).elim, (hjB hx).elim,
            (Finset.disjoint_left.mp hAB (hq.1.1 h) hx).elim, h]
        · exact fun h => ⟨Or.inr (Or.inr (Or.inr h)), hq.2.1 h⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU
    have h1 := hins (U ∩ A) (U ∩ B) Finset.inter_subset_right Finset.inter_subset_right
    rw [← hdecomp U hU.2.1 hU.2.2, hU.1.2] at h1
    rw [Finset.mem_antidiagonal]
    omega

/-! ### The energy identity -/

/-- Log-likelihood ratio across the transposition of two sites. -/
noncomputable def swapLog (P : ProbDist (SliceOn ι k)) (i j : ι) (S : SliceOn ι k) : ℝ :=
  log (P.pmf S / P.pmf (sliceSwap i j S))

theorem sliceSwap_eq_self (i j : ι) (S : SliceOn ι k) (h : i ∈ S.val ↔ j ∈ S.val) :
    sliceSwap i j S = S := by
  apply Subtype.ext
  ext x
  change x ∈ S.val.map (Equiv.swap i j).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne x i with rfl | hx
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne x j with rfl | hx'
  · rw [Equiv.swap_apply_right]; exact h
  · rw [Equiv.swap_apply_of_ne_of_ne hx hx']

section
variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s)
include hP

theorem swapLog_eq_zero (i j : ι) (S : SliceOn ι k) (h : i ∈ S.val ↔ j ∈ S.val) :
    swapLog P i j S = 0 := by
  rw [swapLog, sliceSwap_eq_self i j S h, div_self (hP S).ne', log_one]

omit hP in
theorem swapEnergy_eq_swapLog :
    2 * (Fintype.card ι : ℝ) * swapEnergy P = ∑ S, P.pmf S * ∑ i, ∑ j, swapLog P i j S := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · haveI := Fintype.card_eq_zero_iff.mp h
    simp
  have h0 : (2 * (Fintype.card ι : ℝ)) ≠ 0 := by positivity
  rw [swapEnergy, mul_div_cancel₀ _ h0]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (SliceOn ι k)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset (SliceOn ι k)))]
  rfl

theorem swapEnergy_condLaw (U : Finset ι) (S : SliceOn ι k) :
    swapEnergy (condLaw P hP U S) =
      condExp P U S fun S' => (∑ i ∈ U, ∑ j ∈ U, swapLog P i j S') / (2 * U.card) := by
  rw [condExp_avg]
  unfold swapEnergy
  simp_rw [klNats_condLaw_swapped, Fintype.card_coe]
  congr 1
  let f : ι → ι → ℝ := fun i j =>
    fib U S (fun S' => P.pmf S' * log (P.pmf S' / P.pmf (sliceSwap i j S'))) / histMass P U S
  change ∑ i : U, ∑ j : U, f i j = _
  rw [← Finset.sum_coe_sort U]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_coe_sort U fun j => f i j]
  have := condExp_avg P U U S (fun j => swapLog P i j) 1
  simp only [div_one] at this
  rw [this]
  rfl

/-- The expected number, weighted by `g`, of unseen sets containing two given sites. -/
theorem sum_unseen_swapLog (S : SliceOn ι k) {m : ℕ} (hm : 2 ≤ m) (g : ℕ → ℝ) :
    ∑ U ∈ powersetCard m univ, g (S.val ∩ U).card * ∑ i ∈ U, ∑ j ∈ U, swapLog P i j S =
      (∑ p ∈ antidiagonal (m - 2), ((k - 1).choose p.1 : ℝ) *
        (Fintype.card ι - k - 1).choose p.2 * g (1 + p.1)) * ∑ i, ∑ j, swapLog P i j S := by
  have h1 (U : Finset ι) : g (S.val ∩ U).card * ∑ i ∈ U, ∑ j ∈ U, swapLog P i j S =
      ∑ i, ∑ j, (if i ∈ U ∧ j ∈ U then g (S.val ∩ U).card else 0) * swapLog P i j S := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ U),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := univ.filter fun x => x ∉ U), add_zero]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ U),
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_eq_zero (s := univ.filter fun x => x ∉ U), add_zero]
      · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
      · intro j hj; simp [(Finset.mem_filter.mp hj).2]
    · intro i hi; simp [(Finset.mem_filter.mp hi).2]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
  · rw [swapLog_eq_zero hP i j S (by simp [hi, hj])]; simp
  · rw [count_unseen S hi hj hm]
  · have := count_unseen S hj hi hm g
    simp_rw [and_comm (a := j ∈ _)] at this
    rw [this]
  · rw [swapLog_eq_zero hP i j S (by simp [hi, hj])]; simp

/-- Lemma 5(b): the weighted Dirichlet energy identity. The law of `J_m - 1` is hypergeometric
with population `n - 2`, `k - 1` successes and `m - 2` draws. -/
theorem energy_reweight (hk : 0 < k) (hkn : k < Fintype.card ι) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card ι) (g : ℕ → ℝ) :
    (stageExp P m fun U S => swapEnergy (condLaw P hP U S) * g (S.val ∩ U).card) =
      ((m : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1) * swapEnergy P *
        hypExp (k - 1) (Fintype.card ι - k - 1) (m - 2) (fun h => g (1 + h)) := by
  set n := Fintype.card ι with hn
  have e1 : (stageExp P m fun U S => swapEnergy (condLaw P hP U S) * g (S.val ∩ U).card) =
      stageExp P m fun U S => (1 / (2 * (m : ℝ))) *
        (g (S.val ∩ U).card * ∑ i ∈ U, ∑ j ∈ U, swapLog P i j S) := by
    rw [← stageExp_condExp hP m fun U S => (1 / (2 * (m : ℝ))) *
        (g (S.val ∩ U).card * ∑ i ∈ U, ∑ j ∈ U, swapLog P i j S)]
    refine stageExp_congr P m fun U hU S => ?_
    rw [swapEnergy_condLaw, hU]
    unfold condExp fib
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun S' _ => ?_
    split_ifs with h
    · beta_reduce
      rw [card_inter_of_agree h]; ring
    · simp
  rw [e1, stageExp_const_mul]
  unfold stageExp
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_unseen_swapLog hP _ hm g]
  set G := ∑ p ∈ antidiagonal (m - 2), ((k - 1).choose p.1 : ℝ) *
        (Fintype.card ι - k - 1).choose p.2 * g (1 + p.1) with hG
  have e2 : ∑ S, P.pmf S * (G * ∑ i, ∑ j, swapLog P i j S) =
      G * (2 * (n : ℝ) * swapEnergy P) := by
    rw [hn, swapEnergy_eq_swapLog, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [e2]
  unfold hypExp
  rw [← hG, show k - 1 + (n - k - 1) = n - 2 by omega]
  have c0 : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
  have c1 : (0 : ℝ) < (n - 2).choose (m - 2) := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hch : ((n : ℝ)) * ((n : ℝ) - 1) * (n - 2).choose (m - 2) =
      n.choose m * ((m : ℝ) * ((m : ℝ) - 1)) := by
    have a1 := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (n' + 1) (m' + 1))
    have a2 := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n' m')
    rw [hn', hm']
    simp only [Nat.add_sub_cancel]
    push_cast at a1 a2 ⊢
    linear_combination ((n' : ℝ) + 2) * a2 + ((m' : ℝ) + 1) * a1
  have hnr : (0 : ℝ) < (n : ℝ) - 1 := by rw [hn']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n']
  have hmr : (0 : ℝ) < (m : ℝ) := by rw [hm']; push_cast; positivity
  rw [← hn]
  field_simp
  linear_combination (G * swapEnergy P) * hch

/-- The energy identity with constant weight. -/
theorem stage_energy (hk : 0 < k) (hkn : k < Fintype.card ι) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card ι) :
    (stageExp P m fun U S => swapEnergy (condLaw P hP U S)) =
      ((m : ℝ) - 1) / ((Fintype.card ι : ℝ) - 1) * swapEnergy P := by
  have h := energy_reweight hP hk hkn hm hmn (fun _ => 1)
  rw [hypExp_one (by omega)] at h
  simpa only [mul_one] using h

/-- Lemma 5(b), second display, first inequality. -/
theorem stage_marginalKL_le (hk : 0 < k) (hkn : k < Fintype.card ι) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card ι) :
    (stageExp P m fun U S => marginalKL (condLaw P hP U S) / m) ≤
      2 * ((m : ℝ) - 1) / (m * ((Fintype.card ι : ℝ) - 1)) * swapEnergy P := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  calc _ ≤ stageExp P m fun U S => (2 / (m : ℝ)) * swapEnergy (condLaw P hP U S) := by
        refine stageExp_mono P m fun U _ S => ?_
        have := marginalKL_le_two_swapEnergy' _ (condLaw_pos hP U S)
        rw [div_mul_eq_mul_div]
        gcongr
    _ = _ := by
        rw [stageExp_const_mul, stage_energy hP hk hkn hm hmn]
        have : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm.trans hmn
          linarith
        field_simp

/-- Lemma 5(b), second display, final inequality. -/
theorem stage_marginalKL_le' (hk : 0 < k) (hkn : k < Fintype.card ι) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card ι) :
    (stageExp P m fun U S => marginalKL (condLaw P hP U S) / m) ≤
      2 * swapEnergy P / Fintype.card ι := by
  refine (stage_marginalKL_le hP hk hkn hm hmn).trans ?_
  have hE := swapEnergy_nonneg P hP
  have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hmn
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg hE (sub_nonneg.mpr h2)]

/-- Lemma 5(c), final inequality: `∑ E[T_m] ≤ I_n / n`. -/
theorem sum_stage_cov_le (hk : 0 < k) (hkn : k < Fintype.card ι) :
    ∑ m ∈ Icc 2 (Fintype.card ι), (stageExp P m fun U S => covEnergy (condLaw P hP U S)) ≤
      swapEnergy P / Fintype.card ι := by
  have hE := swapEnergy_nonneg P hP
  have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
  rw [sum_stage_cov hP (by omega)]
  have hB : 0 ≤ marginalVar P := by unfold marginalVar; positivity
  have h1 : ∑ m ∈ Icc 2 (Fintype.card ι),
        (stageExp P m fun U S => marginalVar (condLaw P hP U S)) / ((m : ℝ) - 1) ^ 2 ≤
      ∑ m ∈ Icc 2 (Fintype.card ι), swapEnergy P / ((Fintype.card ι : ℝ) - 1) *
        (1 / ((m : ℝ) - 1) - 1 / m) := by
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hm2, hmn⟩ := Finset.mem_Icc.mp hm
    have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have h2 : (stageExp P m fun U S => marginalVar (condLaw P hP U S)) ≤
        ((m : ℝ) - 1) / (m * ((Fintype.card ι : ℝ) - 1)) * swapEnergy P := by
      have h3 : (stageExp P m fun U S => marginalVar (condLaw P hP U S)) ≤
          stageExp P m fun U S => (1 / 2 : ℝ) * (marginalKL (condLaw P hP U S) / m) := by
        refine stageExp_mono P m fun U hU S => ?_
        have := marginalVar_le' _ (condLaw_pos hP U S)
        rw [Fintype.card_coe, hU] at this
        linarith
      rw [stageExp_const_mul] at h3
      have h4 := stage_marginalKL_le hP hk hkn hm2 hmn
      have h5 : 2 * ((m : ℝ) - 1) / (m * ((Fintype.card ι : ℝ) - 1)) * swapEnergy P =
          2 * (((m : ℝ) - 1) / (m * ((Fintype.card ι : ℝ) - 1)) * swapEnergy P) := by ring
      linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hn1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
    calc _ ≤ ((m : ℝ) - 1) / (m * ((Fintype.card ι : ℝ) - 1)) * swapEnergy P /
          ((m : ℝ) - 1) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have h2 : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 2 n, (1 / ((m : ℝ) - 1) - 1 / m) = 1 - 1 / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [add_sub_cancel_right]; ring
  rw [← Finset.mul_sum, h2 _ (by omega)] at h1
  have h3 : swapEnergy P / ((Fintype.card ι : ℝ) - 1) * (1 - 1 / Fintype.card ι) =
      swapEnergy P / Fintype.card ι := by
    have : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    have : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    field_simp
  linarith

end

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
