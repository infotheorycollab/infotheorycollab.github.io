import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.Pochhammer
import Lean.Util.CollectAxioms

/-!
# Scalar fitting certificates for the sharp block-fitting sequence

The two rank bounds use the incidence factorization of binomial functions of intersection size.
The rational polynomial is evaluated after normalizing its diagonal to one.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Polynomial

private lemma sum_common_subsets {F : Type*} [CommSemiring F] {r k : ℕ}
    (i : ℕ) (U V : JohnsonVertex r k) :
    (∑ I : JohnsonVertex r i, if I.1 ⊆ U.1 ∩ V.1 then (1 : F) else 0) =
      (Nat.choose (U.1 ∩ V.1).card i : F) := by
  classical
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  congr 1
  rw [← Finset.card_powersetCard, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨I, hI⟩ => ⟨I.1, Finset.mem_powersetCard.mpr ⟨hI, I.2⟩⟩
      invFun := fun ⟨I, hI⟩ =>
        ⟨⟨I, (Finset.mem_powersetCard.mp hI).2⟩, (Finset.mem_powersetCard.mp hI).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma binomial_kernel_rank_le {F : Type*} [Field F] (r k i : ℕ) :
    Matrix.rank (fun U V : JohnsonVertex r k => (Nat.choose (U.1 ∩ V.1).card i : F)) ≤
      Nat.choose r i := by
  classical
  let A : Matrix (JohnsonVertex r k) (JohnsonVertex r i) F :=
    fun U I => if I.1 ⊆ U.1 then 1 else 0
  let B : Matrix (JohnsonVertex r i) (JohnsonVertex r k) F :=
    fun I V => if I.1 ⊆ V.1 then 1 else 0
  have hAB : (fun U V : JohnsonVertex r k => (Nat.choose (U.1 ∩ V.1).card i : F)
      : Matrix _ _ _) = A * B := by
    ext U V
    rw [Matrix.mul_apply, ← sum_common_subsets i U V]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hU : I.1 ⊆ U.1 <;> by_cases hV : I.1 ⊆ V.1 <;>
      simp [A, B, Finset.subset_inter_iff, hU, hV]
  rw [hAB, ← card_johnsonVertex]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

private lemma binomial_sum_kernel_rank_le (r k m : ℕ) (c : Fin (m + 1) → ℚ) :
    Matrix.rank (fun U V : JohnsonVertex r k =>
      ∑ i : Fin (m + 1), c i * (Nat.choose (U.1 ∩ V.1).card i : ℚ)) ≤
      ∑ i ∈ Finset.range (m + 1), Nat.choose r i := by
  classical
  let Idx := Σ i : Fin (m + 1), JohnsonVertex r i
  let A : Matrix (JohnsonVertex r k) Idx ℚ :=
    fun U I => if I.2.1 ⊆ U.1 then c I.1 else 0
  let B : Matrix Idx (JohnsonVertex r k) ℚ :=
    fun I V => if I.2.1 ⊆ V.1 then 1 else 0
  have hAB : (fun U V : JohnsonVertex r k =>
      ∑ i : Fin (m + 1), c i * (Nat.choose (U.1 ∩ V.1).card i : ℚ)
      : Matrix _ _ _) = A * B := by
    ext U V
    rw [Matrix.mul_apply]
    change _ = ∑ I : Σ i : Fin (m + 1), JohnsonVertex r i, A U I * B I V
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_common_subsets (F := ℚ) i U V, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hU : I.1 ⊆ U.1 <;> by_cases hV : I.1 ⊆ V.1 <;>
      simp [A, B, Finset.subset_inter_iff, hU, hV]
  rw [hAB, ← Fin.sum_univ_eq_sum_range]
  have hCard : Fintype.card Idx = ∑ i : Fin (m + 1), Nat.choose r i := by
    simp [Idx, Fintype.card_sigma, card_johnsonVertex]
  rw [← hCard]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

private lemma exists_binomial_eval_coefficients (P : Polynomial ℚ) (m : ℕ)
    (hDegree : P.natDegree ≤ m) :
    ∃ c : Fin (m + 1) → ℚ,
      ∀ t : ℕ, P.eval (t : ℚ) =
        ∑ i : Fin (m + 1), c i * (Nat.choose t i : ℚ) := by
  classical
  let S : Polynomial.Sequence ℚ :=
    { elems' := descPochhammer ℚ
      degree_eq' := fun i => by
        rw [Polynomial.degree_eq_natDegree (monic_descPochhammer ℚ i).ne_zero,
          descPochhammer_natDegree] }
  have hRange : Set.range (fun i : Fin (m + 1) => S i) = S '' Set.Iio (m + 1) := by
    ext Q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hSpan : P ∈ Submodule.span ℚ (Set.range (fun i : Fin (m + 1) => S i)) := by
    rw [hRange, S.span_degreeLT (fun i _ => by
      change IsUnit ((descPochhammer ℚ i).leadingCoeff)
      rw [(monic_descPochhammer ℚ i).leadingCoeff]
      exact isUnit_one)]
    apply Polynomial.mem_degreeLT.mpr
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < m + 1 by omega))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hSpan
  refine ⟨fun i => c i * (Nat.factorial i : ℚ), fun t => ?_⟩
  have ht := congrArg (Polynomial.eval (t : ℚ)) hc
  rw [← ht]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c i * (descPochhammer ℚ i).eval (t : ℚ) = _
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc]

private noncomputable def oneBlock {V F : Type*} (M : Matrix V V F) :
    Matrix (V × Fin 1) (V × Fin 1) F :=
  fun u v => M u.1 v.1

private lemma rank_oneBlock {V F : Type*} [Fintype V] [Field F]
    (M : Matrix V V F) : (oneBlock M).rank = M.rank := by
  classical
  exact Matrix.rank_reindex (Equiv.prodUnique V (Fin 1)).symm
    (Equiv.prodUnique V (Fin 1)).symm M

private lemma prime_binomial_congruence (p t : ℕ) [Fact p.Prime] :
    (Nat.choose t (p - 1) : ZMod p) = if t % p = p - 1 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hlt : p - 1 < p := by omega
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := t) (k := p - 1)
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
  rw [Nat.cast_mul, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at h
  rw [h]
  split_ifs with ht
  · rw [ht, Nat.choose_self, Nat.cast_one]
  · rw [Nat.choose_eq_zero_of_lt (by have := Nat.mod_lt t (by omega : 0 < p); omega),
      Nat.cast_zero]

/-- The scalar prime-field certificate on the sharp sequence, with diagonal one. -/
theorem prime_scalar_block_certificate (r p : ℕ) [Fact p.Prime] :
    let k := p ^ 2 - 1
    ∃ M : Matrix (JohnsonVertex r k × Fin 1) (JohnsonVertex r k × Fin 1) (ZMod p),
      IsBlockFittingMatrix (modIntGraph r k p) (ZMod p) 1 M ∧
      M.rank ≤ Nat.choose r (p - 1) := by
  intro k
  classical
  have hp := (Fact.out : p.Prime).two_le
  let A : Matrix (JohnsonVertex r k) (JohnsonVertex r k) (ZMod p) :=
    fun U V => (Nat.choose (U.1 ∩ V.1).card (p - 1) : ZMod p)
  have hkMod : k % p = p - 1 := by
    have hk : k = (p - 1) * p + (p - 1) := by
      dsimp [k]
      rw [Nat.sub_mul, one_mul, pow_two]
      have hmul : p ≤ p * p := by nlinarith
      omega
    rw [hk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨oneBlock A, ⟨?_, ?_⟩, ?_⟩
  · intro U i j
    rw [if_pos (Subsingleton.elim i j)]
    change (Nat.choose (U.1 ∩ U.1).card (p - 1) : ZMod p) = 1
    rw [Finset.inter_self, U.2, prime_binomial_congruence, if_pos hkMod]
  · intro U V hne hnonadj i j
    let t := (U.1 ∩ V.1).card
    have ht : t < k := by
      by_contra! h
      exact hne (Subtype.ext
        ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (U.2.trans_le h)).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (V.2.trans_le h))))
    have hmod : t % p ≠ p - 1 := by
      intro heq
      have hD : p ∣ k - t := (Nat.modEq_iff_dvd' ht.le).mp (by
        change t % p = k % p
        rw [heq, hkMod])
      exact hnonadj ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega, Nat.sub_le ..⟩, hD⟩⟩
    change (Nat.choose t (p - 1) : ZMod p) = 0
    rw [prime_binomial_congruence, if_neg hmod]
  · rw [rank_oneBlock]
    exact binomial_kernel_rank_le (F := ZMod p) r k (p - 1)

/-- The rational complement certificate, normalized to diagonal one and invariant under
intersection size. Its rank is at most the sum of the relevant binomial coefficients. -/
theorem rational_scalar_complement_certificate (r k p m : ℕ)
    (hp : 1 ≤ p) (hm : k / p = m) :
    ∃ M : Matrix (JohnsonVertex r k × Fin 1) (JohnsonVertex r k × Fin 1) ℚ,
      IsBlockFittingMatrix (modIntGraph r k p)ᶜ ℚ 1 M ∧
      IsIntersectionInvariant M ∧
      M.rank ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose r i := by
  classical
  let root := fun j : ℕ => k - p * (j + 1)
  let P : Polynomial ℚ := ∏ j ∈ Finset.range m, (X - C ((root j : ℕ) : ℚ))
  have hDegree : P.natDegree ≤ m := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
      Nat.nsmul_eq_mul, mul_one]
    <;> exact le_rfl
  have hP : P.eval (k : ℚ) ≠ 0 := by
    rw [show P.eval (k : ℚ) = ∏ j ∈ Finset.range m,
      ((k : ℚ) - (root j : ℚ)) by simp [P, Polynomial.eval_prod]]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    have hmul : 0 < p * (j + 1) := by positivity
    have hkle : p * (j + 1) ≤ k := by
      have h : j + 1 ≤ k / p := by rw [hm]; exact Finset.mem_range.mp hj
      simpa only [mul_comm p (j + 1)] using (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp h
    have hroot : root j < k := by dsimp [root]; omega
    exact ne_of_gt (by exact_mod_cast hroot)
  let A : Matrix (JohnsonVertex r k) (JohnsonVertex r k) ℚ :=
    fun U V => P.eval ((U.1 ∩ V.1).card : ℚ) / P.eval (k : ℚ)
  refine ⟨oneBlock A, ⟨?_, ?_⟩, ⟨fun t _ _ => P.eval (t : ℚ) / P.eval (k : ℚ),
    fun _ _ _ _ => rfl⟩, ?_⟩
  · intro U i j
    rw [if_pos (Subsingleton.elim i j)]
    change P.eval ((U.1 ∩ U.1).card : ℚ) / P.eval (k : ℚ) = 1
    rw [Finset.inter_self, U.2, div_self hP]
  · intro U V hne hnonadj i j
    have hadj : (modIntGraph r k p).Adj U V := by
      by_contra h
      exact hnonadj ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, h⟩)
    let t := (U.1 ∩ V.1).card
    obtain ⟨hrange, hdvd⟩ := Finset.mem_filter.mp hadj.2
    obtain ⟨hdist, hdk⟩ := Finset.mem_Icc.mp hrange
    obtain ⟨l, hl⟩ := hdvd
    have hlpos : 1 ≤ l := by
      by_contra! h
      have : l = 0 := by omega
      simp [this] at hl
      omega
    have hlm : l ≤ m := by
      rw [← hm, Nat.le_div_iff_mul_le (by omega : 0 < p), mul_comm, ← hl]
      exact hdk
    have hj : l - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hroot : root (l - 1) = t := by
      dsimp only [root]
      rw [Nat.sub_add_cancel hlpos, ← hl]
      omega
    have hEval : P.eval (t : ℚ) = 0 := by
      rw [show P.eval (t : ℚ) = ∏ j ∈ Finset.range m,
        ((t : ℚ) - (root j : ℚ)) by simp [P, Polynomial.eval_prod]]
      exact Finset.prod_eq_zero hj (by rw [hroot, sub_self])
    change P.eval (t : ℚ) / P.eval (k : ℚ) = 0
    rw [hEval, zero_div]
  · obtain ⟨c, hc⟩ := exists_binomial_eval_coefficients P m hDegree
    have hA : A = (fun U V : JohnsonVertex r k =>
        ∑ i : Fin (m + 1), (c i / P.eval (k : ℚ)) *
          (Nat.choose (U.1 ∩ V.1).card i : ℚ) : Matrix _ _ _) := by
      ext U V
      change P.eval ((U.1 ∩ V.1).card : ℚ) / P.eval (k : ℚ) = _
      rw [hc, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [rank_oneBlock, hA]
    exact binomial_sum_kernel_rank_le r k m _

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in #[``prime_scalar_block_certificate, ``rational_scalar_complement_certificate] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
