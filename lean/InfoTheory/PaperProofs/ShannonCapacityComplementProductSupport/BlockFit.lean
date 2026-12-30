import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Eberlein
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Theorem 6: All-Field Intersection-Invariant Block-Fitting Lower Bound (`thm:block-fit`)

Proves:
- Part (a): Division-free shift factorization `(E^p - 1)^m = (E - 1)^m (1 + E + ... + E^{p-1})^m`
  over `ℤ[X]` and explicit `L * M * R = 1` block-row compression yielding
  `rank_F(M) ≥ b * choose (r - k) (k / p)` over every field `F` and block size `b ≥ 1`.
- Part (b): Uniform `(2√2 - o(1)) T_2(N)` lower bound for `ln (R * Q)` across all `p ≥ 2, 1 ≤ k ≤ r/2`,
  and sharp attainment along `p` prime, `k = p^2 - 1`, `r = ⌈p^3 ln p⌉`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known Polynomial

/-! ## Division-Free Shift Operator Factorization -/

section ShiftOperator

variable {F : Type*} [Field F] {b : ℕ}

/-- Action of an integer polynomial `P ∈ ℤ[X]` via the forward shift operator `(E f)(t) = f(t + 1)`
on a sequence `f : ℕ → Matrix (Fin b) (Fin b) F`. -/
noncomputable def shiftEval (P : Polynomial ℤ) (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    Matrix (Fin b) (Fin b) F :=
  P.sum (fun s c => (c : F) • f (t + s))

lemma shiftEval_zero (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    shiftEval (0 : Polynomial ℤ) f t = 0 := by
  simp [shiftEval]

lemma shiftEval_add (P Q : Polynomial ℤ) (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    shiftEval (P + Q) f t = shiftEval P f t + shiftEval Q f t := by
  unfold shiftEval
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; rw [Int.cast_add, add_smul]

lemma shiftEval_monomial (n : ℕ) (c : ℤ) (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    shiftEval (Polynomial.monomial n c) f t = (c : F) • f (t + n) := by
  unfold shiftEval
  rw [Polynomial.sum_monomial_index]
  simp

lemma shiftEval_C_mul (c : ℤ) (P : Polynomial ℤ) (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    shiftEval (Polynomial.C c * P) f t = (c : F) • shiftEval P f t := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, shiftEval_add, shiftEval_add, smul_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial, shiftEval_monomial, shiftEval_monomial, Int.cast_mul, mul_smul]

/-- Composition law: `shiftEval (P * Q) f t = shiftEval P (shiftEval Q f) t`. -/
lemma shiftEval_mul (P Q : Polynomial ℤ) (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    shiftEval (P * Q) f t = shiftEval P (shiftEval Q f) t := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, shiftEval_add, shiftEval_add, ih₁, ih₂]
  | monomial n c =>
    rw [shiftEval_monomial]
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, shiftEval_add, shiftEval_add, smul_add, ih₁, ih₂]
    | monomial m a =>
      rw [Polynomial.monomial_mul_monomial, shiftEval_monomial, shiftEval_monomial,
        Int.cast_mul, mul_smul, Nat.add_assoc]

/-- Action of `(X^p - 1)^m` on `f` at `t`:
`shiftEval ((X^p - 1)^m) f t = ∑ j ∈ range (m+1), (-1)^(m-j) * choose m j • f (t + p * j)`. -/
lemma shiftEval_X_pow_sub_one_pow (p m : ℕ) (f : ℕ → Matrix (Fin b) (Fin b) F) (t : ℕ) :
    shiftEval ((X ^ p - 1 : Polynomial ℤ) ^ m) f t =
      ∑ j ∈ Finset.range (m + 1),
        ((((-1 : ℤ) ^ (m - j) * (Nat.choose m j : ℤ)) : ℤ) : F) • f (t + p * j) := by
  rw [sub_eq_add_neg, add_pow]
  have hsum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial ℤ),
      shiftEval (∑ j ∈ S, g j) f t = ∑ j ∈ S, shiftEval (g j) f t := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => simp [shiftEval_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, shiftEval_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : (X ^ p : Polynomial ℤ) ^ j * (-1 : Polynomial ℤ) ^ (m - j) * ↑(Nat.choose m j) =
      Polynomial.monomial (p * j) ((-1 : ℤ) ^ (m - j) * (Nat.choose m j : ℤ)) := by
    rw [← pow_mul]
    have h1 : (-1 : Polynomial ℤ) ^ (m - j) = Polynomial.C ((-1 : ℤ) ^ (m - j)) := by
      simp [map_pow]
    have h2 : (Nat.choose m j : Polynomial ℤ) = Polynomial.C (Nat.choose m j : ℤ) := by
      simp
    rw [h1, h2, mul_assoc, ← Polynomial.C_mul, mul_comm (X ^ (p * j)),
      Polynomial.C_mul_X_pow_eq_monomial]
  rw [hterm, shiftEval_monomial]

/-- Key integer polynomial factorization:
`(X^p - 1)^m = (X - 1)^m * (∑ r ∈ range p, X^r)^m`. -/
lemma X_pow_sub_one_pow_factor (p m : ℕ) :
    (X ^ p - 1 : Polynomial ℤ) ^ m =
      (X - 1 : Polynomial ℤ) ^ m * (∑ r ∈ Finset.range p, (X : Polynomial ℤ) ^ r) ^ m := by
  rw [← mul_pow]
  congr 1
  have hgeom := geom_sum_mul (X : Polynomial ℤ) p
  rw [mul_comm] at hgeom
  exact hgeom.symm

end ShiftOperator

/-! ## Theorem 6(a): All-Field Intersection-Invariant Block-Fitting Compression -/

/-- **Theorem 6(a) (`eq:block-rank-lb`)**: For every field `F`, block size `b ≥ 1`,
integer modulus `p ≥ 2`, `1 ≤ k ≤ r / 2`, and every intersection-invariant `b`-block fitting
matrix `M` for `G(r, k, p)ᶜ` over `F`,
`b * choose (r - k) (k / p) ≤ M.rank`. -/
theorem block_fitting_rank_lower_bound {F : Type*} [Field F]
    (r k p b : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hr : 2 * k ≤ r) (hb : 1 ≤ b)
    (M : Matrix (JohnsonVertex r k × Fin b) (JohnsonVertex r k × Fin b) F)
    (hfit : IsBlockFittingMatrix (modIntGraph r k p)ᶜ F b M)
    (hinv : IsIntersectionInvariant M) :
    b * Nat.choose (r - k) (k / p) ≤ M.rank := by
  classical
  set m := k / p with hm_def
  obtain ⟨f, hf⟩ := hinv
  -- Handle m = 0 separately: a single diagonal block I_b has rank b
  by_cases hm0 : m = 0
  · rw [hm0, Nat.choose_zero_right, mul_one]
    -- Pick any vertex U₀ ∈ JohnsonVertex r k
    have hcard_pos : 0 < Fintype.card (JohnsonVertex r k) := by
      rw [card_johnsonVertex]; exact Nat.choose_pos (by omega)
    obtain ⟨U₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    let L : Matrix (Fin b) (JohnsonVertex r k × Fin b) F :=
      fun i p => if p.1 = U₀ ∧ p.2 = i then 1 else 0
    let R : Matrix (JohnsonVertex r k × Fin b) (Fin b) F :=
      fun p j => if p.1 = U₀ ∧ p.2 = j then 1 else 0
    have hLMR : L * M * R = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.one_apply]
      simp only [L, R]
      have h1 : ∀ x : JohnsonVertex r k × Fin b,
          (∑ y : JohnsonVertex r k × Fin b,
            (if y.1 = U₀ ∧ y.2 = i then (1 : F) else 0) * M y x) = M (U₀, i) x := by
        intro x
        rw [Finset.sum_eq_single (U₀, i)]
        · simp
        · intro y _ hy
          have : ¬ (y.1 = U₀ ∧ y.2 = i) := fun ⟨h1, h2⟩ => hy (Prod.ext h1 h2)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum : (∑ x : JohnsonVertex r k × Fin b,
          (∑ y : JohnsonVertex r k × Fin b,
            (if y.1 = U₀ ∧ y.2 = i then (1 : F) else 0) * M y x) *
          if x.1 = U₀ ∧ x.2 = j then (1 : F) else 0) =
          ∑ x : JohnsonVertex r k × Fin b,
            M (U₀, i) x * if x.1 = U₀ ∧ x.2 = j then (1 : F) else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [h1 x]
      rw [hsum]
      rw [Finset.sum_eq_single (U₀, j)]
      · simp [hfit.1 U₀ i j]
      · intro x _ hx
        have : ¬ (x.1 = U₀ ∧ x.2 = j) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrank_one : (1 : Matrix (Fin b) (Fin b) F).rank = b := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc b = (1 : Matrix (Fin b) (Fin b) F).rank := hrank_one.symm
      _ = (L * M * R).rank := by rw [hLMR]
      _ ≤ (L * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  -- Main case: m ≥ 1
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hpm_le : p * m ≤ k := Nat.mul_div_le k p
  have hm_le_k : m ≤ k := by nlinarith
  -- Step 1: Verify f k = 1 and f (k - p * j) = 0 for 1 ≤ j ≤ m
  have hfk : f k = 1 := by
    have hcard_pos : 0 < Fintype.card (JohnsonVertex r k) := by
      rw [card_johnsonVertex]; exact Nat.choose_pos (by omega)
    obtain ⟨U₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    ext i j
    have h1 := hf U₀ U₀ i j
    have h2 := hfit.1 U₀ i j
    simp only [Finset.inter_self, U₀.2] at h1
    rw [← h1, h2, Matrix.one_apply]
  have hfj : ∀ j : ℕ, 1 ≤ j → j ≤ m → f (k - p * j) = 0 := by
    intro j hj1 hjm
    -- Construct two k-subsets U, V of Fin r with |U ∩ V| = k - p * j
    have hpj_le : p * j ≤ k := by nlinarith
    let U_set : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => x.1 < k)
    let V_set : Finset (Fin r) :=
      Finset.univ.filter (fun x : Fin r => x.1 < k - p * j ∨ (k ≤ x.1 ∧ x.1 < k + p * j))
    have hU_card : U_set.card = k := by
      have hbij : U_set.card = (Finset.range k).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; simp only [U_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_range.mpr hx
        · intro x₁ _ x₂ _ h; exact Fin.ext h
        · intro n hn
          have hn' := Finset.mem_range.mp hn
          refine ⟨⟨n, by omega⟩, ?_, rfl⟩
          simp [U_set, hn']
      simpa using hbij
    have hV_card : V_set.card = k := by
      have hsplit : V_set =
          (Finset.univ.filter (fun x : Fin r => x.1 < k - p * j)) ∪
          (Finset.univ.filter (fun x : Fin r => k ≤ x.1 ∧ x.1 < k + p * j)) := by
        ext x; simp [V_set]
      have hdisj : Disjoint
          (Finset.univ.filter (fun x : Fin r => x.1 < k - p * j))
          (Finset.univ.filter (fun x : Fin r => k ≤ x.1 ∧ x.1 < k + p * j)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun x : Fin r => x.1 < k - p * j)).card = k - p * j := by
        have hbij : (Finset.univ.filter (fun x : Fin r => x.1 < k - p * j)).card =
            (Finset.range (k - p * j)).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
          · intro x₁ _ x₂ _ h; exact Fin.ext h
          · intro n hn; have hn' := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, by simp [hn'], rfl⟩
        simpa using hbij
      have hc2 : (Finset.univ.filter (fun x : Fin r => k ≤ x.1 ∧ x.1 < k + p * j)).card = p * j := by
        have hbij : (Finset.univ.filter (fun x : Fin r => k ≤ x.1 ∧ x.1 < k + p * j)).card =
            (Finset.range (p * j)).card := by
          refine Finset.card_bij (fun x _ => x.1 - k) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter] at hx; exact Finset.mem_range.mpr (by omega)
          · intro x₁ hx₁ x₂ hx₂ h
            simp only [Finset.mem_filter] at hx₁ hx₂; exact Fin.ext (by omega)
          · intro n hn; have hn' := Finset.mem_range.mp hn
            refine ⟨⟨k + n, by omega⟩, ?_, by simp⟩
            simp; omega
        simpa using hbij
      rw [hc1, hc2]; omega
    have hinter_card : (U_set ∩ V_set).card = k - p * j := by
      have heq : U_set ∩ V_set = Finset.univ.filter (fun x : Fin r => x.1 < k - p * j) := by
        ext x; simp only [Finset.mem_inter, U_set, V_set, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [heq]
      have hbij : (Finset.univ.filter (fun x : Fin r => x.1 < k - p * j)).card =
          (Finset.range (k - p * j)).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
        · intro x₁ _ x₂ _ h; exact Fin.ext h
        · intro n hn; have hn' := Finset.mem_range.mp hn
          exact ⟨⟨n, by omega⟩, by simp [hn'], rfl⟩
      simpa using hbij
    let U : JohnsonVertex r k := ⟨U_set, hU_card⟩
    let V : JohnsonVertex r k := ⟨V_set, hV_card⟩
    have hUV_ne : U ≠ V := by
      intro h
      have hc : (U_set ∩ V_set).card = k := by
        have hset : U_set = V_set := congrArg Subtype.val h
        rw [hset, Finset.inter_self, hV_card]
      have : p * j = 0 := by omega
      nlinarith
    have hnadj : ¬ (modIntGraph r k p)ᶜ.Adj U V := by
      simp only [SimpleGraph.compl_adj, not_and, not_not]
      intro _
      refine ⟨hUV_ne, ?_⟩
      simp only [modDistSet, Finset.mem_filter, Finset.mem_Icc]
      dsimp only [U, V]
      have hdiff : k - (k - p * j) = p * j := by omega
      rw [hinter_card, hdiff]
      exact ⟨⟨by nlinarith, hpj_le⟩, dvd_mul_right p j⟩
    ext i l
    have h1 := hf U V i l
    have h2 := hfit.2 U V hUV_ne hnadj i l
    rw [hinter_card] at h1
    rw [← h1, h2, Matrix.zero_apply]
  -- Step 2: Evaluate (X^p - 1)^m on f at k - p * m: equals 1!
  have hshift_one : shiftEval ((X ^ p - 1 : Polynomial ℤ) ^ m) f (k - p * m) = 1 := by
    rw [shiftEval_X_pow_sub_one_pow]
    rw [Finset.sum_eq_single m]
    · simp [Nat.sub_self, Nat.choose_self, Nat.sub_add_cancel hpm_le, hfk]
    · intro j hj hjm
      have hlt : j < m := by
        have := Finset.mem_range.mp hj; omega
      have harg : k - p * m + p * j = k - p * (m - j) := by
        have h1 : p * j ≤ p * m := Nat.mul_le_mul_left p hlt.le
        have h2 : p * (m - j) = p * m - p * j := Nat.mul_sub_left_distrib p m j
        omega
      rw [harg, hfj (m - j) (by omega) (by omega), smul_zero]
    · intro hm_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
  -- Step 3: Partition Fin r into C (size k - m), markers a_ℓ (size m), and D (size r - k)
  let C : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => x.1 < k - m)
  let a : Fin m → Fin r := fun l => ⟨k - m + l.1, by omega⟩
  let D : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => k ≤ x.1)
  have hD_card : D.card = r - k := by
    have hbij : D.card = (Finset.range (r - k)).card := by
      refine Finset.card_bij (fun x _ => x.1 - k) ?_ ?_ ?_
      · intro x hx; simp only [D, Finset.mem_filter] at hx; exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [D, Finset.mem_filter] at hx₁ hx₂; exact Fin.ext (by omega)
      · intro n hn; have hn' := Finset.mem_range.mp hn
        exact ⟨⟨k + n, by omega⟩, by simp [D], by simp⟩
    simpa using hbij
  let Idx := { J : Finset (Fin r) // J ⊆ D ∧ J.card = m }
  have hIdx_card : Fintype.card Idx = Nat.choose (r - k) m := by
    have h1 : Fintype.card Idx = (D.powersetCard m).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨J, hJ⟩ => ⟨J, Finset.mem_powersetCard.2 hJ⟩
          invFun := fun ⟨J, hJ⟩ => ⟨J, Finset.mem_powersetCard.1 hJ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_powersetCard, hD_card]
  have hC_card : C.card = k - m := by
    have hbij : C.card = (Finset.range (k - m)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; simp only [C, Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro n hn; have hn' := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, by simp [C, hn'], rfl⟩
    simpa using hbij
  have hCD_disj : Disjoint C D := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [C, D, Finset.mem_filter] at h1 h2; omega
  let colMap : Idx → JohnsonVertex r k := fun J =>
    ⟨C ∪ J.1, by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right J.2.1 hCD_disj),
        hC_card, J.2.2]
      omega⟩
  -- For each I : Idx, fix an enumeration eI : Fin m ≃ I.1
  let eI : (I : Idx) → Fin m ≃ I.1 := fun I =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, I.2.2])).symm
  -- For each I : Idx and t ≤ k - m, choose K_{I,t} ⊆ C ∪ (D \ I) with |K ∩ C| = t, |K ∩ (D \ I)| = k - m - t
  have hK_exists : ∀ (I : Idx) (t : ℕ), t ≤ k - m →
      ∃ K : Finset (Fin r),
        K.card = k - m ∧
        (∀ x ∈ K, x.1 < t ∨ (k ≤ x.1 ∧ x ∉ I.1)) ∧
        (K ∩ C).card = t := by
    intro I t ht
    let K1 : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => x.1 < t)
    have hK1_card : K1.card = t := by
      have hbij : K1.card = (Finset.range t).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; simp only [K1, Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
        · intro x₁ _ x₂ _ h; exact Fin.ext h
        · intro n hn; have hn' := Finset.mem_range.mp hn
          exact ⟨⟨n, by omega⟩, by simp [K1, hn'], rfl⟩
      simpa using hbij
    have hDI_card : (D \ I.1).card = r - k - m := by
      rw [Finset.card_sdiff_of_subset I.2.1, hD_card, I.2.2]
    have hle_DI : k - m - t ≤ (D \ I.1).card := by rw [hDI_card]; omega
    obtain ⟨K2, hK2_sub, hK2_card⟩ := Finset.exists_subset_card_eq hle_DI
    have hK12_disj : Disjoint K1 K2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h2 := Finset.mem_sdiff.mp (hK2_sub hx2)
      simp only [K1, D, Finset.mem_filter] at hx1 h2; omega
    refine ⟨K1 ∪ K2, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hK12_disj, hK1_card, hK2_card]; omega
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · left; exact (Finset.mem_filter.mp hx1).2
      · right
        have h2 := Finset.mem_sdiff.mp (hK2_sub hx2)
        exact ⟨(Finset.mem_filter.mp h2.1).2, h2.2⟩
    · have hinter : (K1 ∪ K2) ∩ C = K1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, K1, C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx1 | hx2, hC⟩
          · exact hx1
          · have h2 := Finset.mem_sdiff.mp (hK2_sub hx2)
            have hD := (Finset.mem_filter.mp h2.1).2
            omega
        · intro hx1; exact ⟨Or.inl hx1, by omega⟩
      rw [hinter, hK1_card]
  let K_set : (I : Idx) → (t : ℕ) → t ≤ k - m → Finset (Fin r) :=
    fun I t ht => (hK_exists I t ht).choose
  -- Construct row vertex V(I, t, S) for S : Finset (Fin m)
  let rowVert : (I : Idx) → (t : ℕ) → (ht : t ≤ k - m) → Finset (Fin m) → JohnsonVertex r k :=
    fun I t ht S =>
      let K := K_set I t ht
      let A_S := S.image (fun l => (eI I l).1)
      let B_S := (Finset.univ \ S).image a
      ⟨K ∪ (A_S ∪ B_S), by
        have hK_spec := (hK_exists I t ht).choose_spec
        have hAB_disj : Disjoint A_S B_S := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨l₁, -, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨l₂, -, hl₂⟩ := Finset.mem_image.mp hx2
          have hD : (eI I l₁).1 ∈ D := I.2.1 (eI I l₁).2
          have h1 : k ≤ (eI I l₁).1.1 := (Finset.mem_filter.mp hD).2
          have h2 : (a l₂).1 = k - m + l₂.1 := rfl
          have h3 : (a l₂).1 = (eI I l₁).1.1 := congrArg Fin.val hl₂
          omega
        have hKAB_disj : Disjoint K (A_S ∪ B_S) := by
          rw [Finset.disjoint_left]; intro x hxK hxAB
          have hx_prop := hK_spec.2.1 x hxK
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hxA
            have hmem : (eI I l).1 ∈ I.1 := (eI I l).2
            have hD : (eI I l).1 ∈ D := I.2.1 hmem
            have hge : k ≤ (eI I l).1.1 := (Finset.mem_filter.mp hD).2
            rcases hx_prop with hlt | ⟨_, hnot⟩
            · omega
            · exact hnot hmem
          · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hxB
            have hval : (a l).1 = k - m + l.1 := rfl
            rcases hx_prop with hlt | ⟨hge, _⟩
            · omega
            · omega
        have hA_card : A_S.card = S.card :=
          Finset.card_image_of_injective S (fun l₁ l₂ h => (eI I).injective (Subtype.ext h))
        have hB_card : B_S.card = m - S.card := by
          have hinj : Function.Injective a := fun l₁ l₂ h => by
            have := congrArg Fin.val h; dsimp [a] at this; exact Fin.ext (by omega)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint hKAB_disj, Finset.card_union_of_disjoint hAB_disj,
          hK_spec.1, hA_card, hB_card]
        have hSm : S.card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ S
        omega⟩
  -- Key intersection properties of rowVert I t ht S with colMap J:
  -- (1) When I = J, |(rowVert I t ht S).1 ∩ (colMap I).1| = t + S.card
  have hinter_eq : ∀ (I : Idx) (t : ℕ) (ht : t ≤ k - m) (S : Finset (Fin m)),
      ((rowVert I t ht S).1 ∩ (colMap I).1).card = t + S.card := by
    intro I t ht S
    have hK_spec := (hK_exists I t ht).choose_spec
    let K := K_set I t ht
    let A_S := S.image (fun l => (eI I l).1)
    let B_S := (Finset.univ \ S).image a
    have hB_disj : Disjoint B_S (C ∪ I.1) := by
      rw [Finset.disjoint_left]; intro x hxB hxCI
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hxB
      rcases Finset.mem_union.mp hxCI with hxC | hxI
      · have h1 := (Finset.mem_filter.mp hxC).2; simp [a] at h1
      · have h1 := (Finset.mem_filter.mp (I.2.1 hxI)).2; simp [a] at h1; omega
    have hK_I_disj : Disjoint K I.1 := by
      rw [Finset.disjoint_left]; intro x hxK hxI
      have hD := (Finset.mem_filter.mp (I.2.1 hxI)).2
      rcases hK_spec.2.1 x hxK with hlt | ⟨_, hnot⟩
      · omega
      · exact hnot hxI
    have hA_sub : A_S ⊆ C ∪ I.1 := fun x hx => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right C (eI I l).2
    have hKA_disj : Disjoint (K ∩ C) A_S := by
      rw [Finset.disjoint_left]; intro x hxKC hxA
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hxA
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxKC).2).2
      have h2 := (Finset.mem_filter.mp (I.2.1 (eI I l).2)).2
      omega
    have heq : (rowVert I t ht S).1 ∩ (colMap I).1 = (K ∩ C) ∪ A_S := by
      ext x
      simp only [rowVert, colMap, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxK | hxA | hxB, hxC | hxI⟩
        · exact Or.inl ⟨hxK, hxC⟩
        · exact absurd hxI (Finset.disjoint_left.mp hK_I_disj hxK)
        · exact Or.inr hxA
        · exact Or.inr hxA
        · exact absurd (Finset.mem_union_left I.1 hxC) (Finset.disjoint_left.mp hB_disj hxB)
        · exact absurd (Finset.mem_union_right C hxI) (Finset.disjoint_left.mp hB_disj hxB)
      · rintro (⟨hxK, hxC⟩ | hxA)
        · exact ⟨Or.inl hxK, Or.inl hxC⟩
        · exact ⟨Or.inr (Or.inl hxA), Finset.mem_union.mp (hA_sub hxA)⟩
    rw [heq, Finset.card_union_of_disjoint hKA_disj, hK_spec.2.2,
      Finset.card_image_of_injective S (fun l₁ l₂ h => (eI I).injective (Subtype.ext h))]
  -- (2) When I ≠ J, toggling l₀ (where eI I l₀ ∉ J) preserves intersection size with colMap J
  have hinter_toggle : ∀ (I J : Idx) (hIJ : I ≠ J) (t : ℕ) (ht : t ≤ k - m),
      ∃ l₀ : Fin m, ∀ S : Finset (Fin m),
        ((rowVert I t ht (symmDiff S {l₀})).1 ∩ (colMap J).1).card =
        ((rowVert I t ht S).1 ∩ (colMap J).1).card := by
    intro I J hIJ t ht
    have hnot_sub : ¬ I.1 ⊆ J.1 := by
      intro hsub
      apply hIJ
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2.2, J.2.2]))
    obtain ⟨x₀, hx₀I, hx₀J⟩ := Finset.not_subset.mp hnot_sub
    let l₀ : Fin m := (eI I).symm ⟨x₀, hx₀I⟩
    have hl₀_eq : (eI I l₀).1 = x₀ := by simp [l₀]
    refine ⟨l₀, fun S => ?_⟩
    congr 1
    ext x
    simp only [rowVert, colMap, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    -- Show x ∈ C ∪ J.1 implies x ≠ x₀ and x ≠ a l₀
    have hne_x₀ : x ∈ C ∪ J.1 → x ≠ (eI I l₀).1 := by
      intro hx hEq
      rw [hEq, hl₀_eq] at hx
      rcases Finset.mem_union.mp hx with hxC | hxJ'
      · have h1 := (Finset.mem_filter.mp hxC).2
        have h2 := (Finset.mem_filter.mp (I.2.1 hx₀I)).2
        omega
      · exact hx₀J hxJ'
    have hne_a : x ∈ C ∪ J.1 → ∀ l : Fin m, x ≠ a l := by
      intro hx l hEq
      rw [hEq] at hx
      rcases Finset.mem_union.mp hx with hxC | hxJ'
      · have h1 := (Finset.mem_filter.mp hxC).2; simp [a] at h1
      · have h1 := (Finset.mem_filter.mp (J.2.1 hxJ')).2; simp [a] at h1; omega
    constructor
    · rintro ⟨hxK | ⟨l, hlS, rfl⟩ | ⟨l, _, rfl⟩, hxCJ⟩
      · exact ⟨Or.inl hxK, hxCJ⟩
      · have hll₀ : l ≠ l₀ := fun h => hne_x₀ (Finset.mem_union.mpr hxCJ) (by rw [h])
        have hlS' : l ∈ S := by
          rw [Finset.mem_symmDiff] at hlS
          simp [hll₀] at hlS
          exact hlS
        exact ⟨Or.inr (Or.inl ⟨l, hlS', rfl⟩), hxCJ⟩
      · exact absurd rfl (hne_a (Finset.mem_union.mpr hxCJ) l)
    · rintro ⟨hxK | ⟨l, hlS, rfl⟩ | ⟨l, _, rfl⟩, hxCJ⟩
      · exact ⟨Or.inl hxK, hxCJ⟩
      · have hll₀ : l ≠ l₀ := fun h => hne_x₀ (Finset.mem_union.mpr hxCJ) (by rw [h])
        have hlS' : l ∈ symmDiff S {l₀} := by
          rw [Finset.mem_symmDiff]; left; exact ⟨hlS, by simp [hll₀]⟩
        exact ⟨Or.inr (Or.inl ⟨l, hlS', rfl⟩), hxCJ⟩
      · exact absurd rfl (hne_a (Finset.mem_union.mpr hxCJ) l)
  -- Step 4: Construct L and R so that L * M * R = 1
  let Qpoly : Polynomial ℤ := (∑ r ∈ Finset.range p, (X : Polynomial ℤ) ^ r) ^ m
  have hQ_deg : ∀ s ∈ Qpoly.support, s ≤ m * (p - 1) := by
    intro s hs
    have hle : s ≤ Qpoly.natDegree := Polynomial.le_natDegree_of_mem_supp s hs
    have hdeg1 : (∑ r ∈ Finset.range p, (X : Polynomial ℤ) ^ r).natDegree ≤ p - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun r hr => ?_⟩
      have hr' := Finset.mem_range.mp hr
      simp only [Function.comp_apply, Polynomial.natDegree_X_pow]
      omega
    have hdeg2 : Qpoly.natDegree ≤ m * (p - 1) :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m hdeg1)
    exact hle.trans hdeg2
  have hs_bound : ∀ s : Fin (m * (p - 1) + 1), k - p * m + s.1 ≤ k - m := fun s => by
    have h1 : m * (p - 1) = p * m - m := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
    have h2 : m ≤ p * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  -- Define L' and R' (using Fin (m * (p - 1) + 1) so bounds are automatic)
  let L' : Matrix (Idx × Fin b) (JohnsonVertex r k × Fin b) F := fun p₁ p₂ =>
    if p₁.2 = p₂.2 then
      ∑ s : Fin (m * (p - 1) + 1),
        ((Qpoly.coeff s.1 : ℤ) : F) *
          ∑ S : Finset (Fin m),
            if rowVert p₁.1 (k - p * m + s.1) (hs_bound s) S = p₂.1 then ((-1 : F) ^ (m - S.card)) else 0
    else 0
  let R' : Matrix (JohnsonVertex r k × Fin b) (Idx × Fin b) F := fun p₁ p₂ =>
    if p₁.1 = colMap p₂.1 ∧ p₁.2 = p₂.2 then 1 else 0
  have hLMR : L' * M * R' = 1 := by
    ext ⟨I, i⟩ ⟨J, j⟩
    simp only [Matrix.mul_apply, Matrix.one_apply]
    -- Simplify the sum over R'
    have hR_collapse :
        ∑ x : JohnsonVertex r k × Fin b,
          (∑ y : JohnsonVertex r k × Fin b, L' (I, i) y * M y x) * R' x (J, j) =
        ∑ y : JohnsonVertex r k × Fin b, L' (I, i) y * M y (colMap J, j) := by
      rw [Finset.sum_eq_single (colMap J, j)]
      · simp [R']
      · intro x _ hx
        have : ¬ (x.1 = colMap J ∧ x.2 = j) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
        simp [R', this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hR_collapse]
    -- Simplify the sum over L'
    have hL_expand :
        ∑ y : JohnsonVertex r k × Fin b, L' (I, i) y * M y (colMap J, j) =
        ∑ s : Fin (m * (p - 1) + 1),
          ((Qpoly.coeff s.1 : ℤ) : F) *
            ∑ S : Finset (Fin m),
              ((-1 : F) ^ (m - S.card)) *
                f ((rowVert I (k - p * m + s.1) (hs_bound s) S).1 ∩ (colMap J).1).card i j := by
      -- Sum over y = (U, l) collapses l = i
      rw [Fintype.sum_prod_type]
      have hcollapse_l : ∀ U : JohnsonVertex r k,
          ∑ l : Fin b, L' (I, i) (U, l) * M (U, l) (colMap J, j) =
            L' (I, i) (U, i) * f (U.1 ∩ (colMap J).1).card i j := by
        intro U
        rw [Finset.sum_eq_single i]
        · rw [hf U (colMap J) i j]
        · intro l _ hli; simp [L', Ne.symm hli]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse_l]
      simp only [L', ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_eq_single (rowVert I (k - p * m + s.1) (hs_bound s) S)]
      · simp
      · intro U _ hU; rw [if_neg (Ne.symm hU), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL_expand]
    by_cases hIJ : I = J
    · -- Case I = J: evaluates to shiftEval ((X^p - 1)^m) f (k - p * m) i j = (1) i j
      subst hIJ
      have hinner : ∀ s : Fin (m * (p - 1) + 1),
          (∑ S : Finset (Fin m),
            ((-1 : F) ^ (m - S.card)) *
              f ((rowVert I (k - p * m + s.1) (hs_bound s) S).1 ∩ (colMap I).1).card i j) =
          shiftEval ((X - 1 : Polynomial ℤ) ^ m) f (k - p * m + s.1) i j := by
        intro s
        have hX1 := shiftEval_X_pow_sub_one_pow (F := F) (b := b) 1 m f (k - p * m + s.1)
        simp only [pow_one, one_mul] at hX1
        rw [hX1, Matrix.sum_apply]
        -- Group S by S.card = u
        have hgroup : ∀ S : Finset (Fin m),
            ((rowVert I (k - p * m + s.1) (hs_bound s) S).1 ∩ (colMap I).1).card = k - p * m + s.1 + S.card :=
          fun S => hinter_eq I (k - p * m + s.1) (hs_bound s) S
        simp_rw [hgroup]
        have hfiber := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin m))))
          (t := Finset.range (m + 1)) (g := fun S : Finset (Fin m) => S.card)
          (f := fun S : Finset (Fin m) => (-1 : F) ^ (m - S.card) * f (k - p * m + s.1 + S.card) i j)
          (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa [Fintype.card_fin] using Finset.card_le_univ S)))
        rw [← hfiber]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = u),
            (-1 : F) ^ (m - S.card) * f (k - p * m + s.1 + S.card) i j =
            ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = u),
              (-1 : F) ^ (m - u) * f (k - p * m + s.1 + u) i j :=
          Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_u : (Finset.univ.filter (fun S : Finset (Fin m) => S.card = u)).card =
            Nat.choose m u := by
          have heq : Finset.univ.filter (fun S : Finset (Fin m) => S.card = u) =
              Finset.powersetCard u (Finset.univ : Finset (Fin m)) := by
            ext S; simp [Finset.mem_powersetCard]
          rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hcard_u]
        simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast]
        ring
      simp_rw [hinner]
      -- Now sum over s equals shiftEval Qpoly (shiftEval ((X-1)^m) f) (k - p * m) i j
      have houter : (∑ s : Fin (m * (p - 1) + 1),
            ((Qpoly.coeff s.1 : ℤ) : F) *
              shiftEval ((X - 1 : Polynomial ℤ) ^ m) f (k - p * m + s.1) i j) =
          shiftEval Qpoly (shiftEval ((X - 1 : Polynomial ℤ) ^ m) f) (k - p * m) i j := by
        conv_rhs => rw [shiftEval, Polynomial.sum_def]
        rw [Matrix.sum_apply]
        simp_rw [Matrix.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_eq_sum_range (fun s =>
          ((Qpoly.coeff s : ℤ) : F) *
            shiftEval ((X - 1 : Polynomial ℤ) ^ m) f (k - p * m + s) i j)]
        symm
        refine Finset.sum_subset (fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (hQ_deg s hs)))
          (fun s _ hnot => ?_)
        have hz : Qpoly.coeff s = 0 := Polynomial.notMem_support_iff.mp hnot
        simp [hz]
      rw [houter, ← shiftEval_mul, mul_comm Qpoly, ← X_pow_sub_one_pow_factor, hshift_one]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · -- Case I ≠ J: inner sum over S cancels in pairs via toggling l₀!
      have hzero : ∀ s : Fin (m * (p - 1) + 1),
          (∑ S : Finset (Fin m),
            ((-1 : F) ^ (m - S.card)) *
              f ((rowVert I (k - p * m + s.1) (hs_bound s) S).1 ∩ (colMap J).1).card i j) = 0 := by
        intro s
        obtain ⟨l₀, hl₀⟩ := hinter_toggle I J hIJ (k - p * m + s.1) (hs_bound s)
        -- Split Finset (Fin m) into S containing l₀ and S not containing l₀
        let A := Finset.univ.filter (fun S : Finset (Fin m) => l₀ ∉ S)
        let B := Finset.univ.filter (fun S : Finset (Fin m) => l₀ ∈ S)
        have hunion : (Finset.univ : Finset (Finset (Fin m))) = A ∪ B := by
          ext S; simp only [Finset.mem_univ, Finset.mem_union, A, B, Finset.mem_filter, true_and]
          tauto
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro S hA hB
          exact (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
        rw [hunion, Finset.sum_union hdisj]
        have hB_eq : ∑ S ∈ B, ((-1 : F) ^ (m - S.card)) *
              f ((rowVert I (k - p * m + s.1) (hs_bound s) S).1 ∩ (colMap J).1).card i j =
            ∑ S ∈ A, -(((-1 : F) ^ (m - S.card)) *
              f ((rowVert I (k - p * m + s.1) (hs_bound s) S).1 ∩ (colMap J).1).card i j) := by
          refine Finset.sum_bij (fun S _ => symmDiff S {l₀}) ?_ ?_ ?_ ?_
          · intro S hS
            have hmem : l₀ ∈ S := (Finset.mem_filter.mp hS).2
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
              Finset.mem_singleton]
            tauto
          · intro S₁ _ S₂ _ h
            have := congrArg (fun T => symmDiff T {l₀}) h
            simpa [symmDiff_symmDiff_cancel_right] using this
          · intro S hS
            have hnot : l₀ ∉ S := (Finset.mem_filter.mp hS).2
            refine ⟨symmDiff S {l₀}, ?_, by simp [symmDiff_symmDiff_cancel_right]⟩
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
              Finset.mem_singleton]
            tauto
          · intro S hS
            have hmem : l₀ ∈ S := (Finset.mem_filter.mp hS).2
            rw [hl₀ S]
            have hcard_sd : (symmDiff S {l₀}).card + 1 = S.card := by
              have hsd : symmDiff S {l₀} = S.erase l₀ := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
                constructor
                · rintro (⟨hxS, hne⟩ | ⟨rfl, hnot⟩)
                  · exact ⟨hne, hxS⟩
                  · exact absurd hmem hnot
                · rintro ⟨hne, hxS⟩; exact Or.inl ⟨hxS, hne⟩
              rw [hsd, Finset.card_erase_add_one hmem]
            have hSm : S.card ≤ m := by
              simpa [Fintype.card_fin] using Finset.card_le_univ S
            have hexp : m - (symmDiff S {l₀}).card = (m - S.card) + 1 := by omega
            rw [hexp, pow_succ]
            ring
        rw [hB_eq, Finset.sum_neg_distrib, add_neg_cancel]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      have hne_pair : (I, i) ≠ (J, j) := fun h => hIJ (congrArg Prod.fst h)
      simp [hne_pair]
  have hrank_one : (1 : Matrix (Idx × Fin b) (Idx × Fin b) F).rank = b * Nat.choose (r - k) m := by
    rw [Matrix.rank_one, Fintype.card_prod, hIdx_card, Fintype.card_fin, mul_comm]
  calc b * Nat.choose (r - k) m = (1 : Matrix (Idx × Fin b) (Idx × Fin b) F).rank := hrank_one.symm
    _ = (L' * M * R').rank := by rw [hLMR]
    _ ≤ (L' * M).rank := Matrix.rank_mul_le_left _ _
    _ ≤ M.rank := Matrix.rank_mul_le_right _ _

/-! ## Theorem 6(b): Uniform `2√2` Lower Bound and Sharp Attainment -/

/-- Auxiliary: Fixing a common `(k - p + 1)`-subset gives an independent set of size
`choose (r - k + p - 1) (p - 1)` in `G(r, k, p)` for `2 ≤ p ≤ k ≤ r / 2`. -/
lemma indepNumber_modIntGraph_ge_choose (r k p : ℕ) (hp : 2 ≤ p) (hpk : p ≤ k) (hr : 2 * k ≤ r) :
    Nat.choose (r - k + p - 1) (p - 1) ≤ indepNumber (modIntGraph r k p) := by
  classical
  let core : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => x.1 < k - p + 1)
  let rest : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => k - p + 1 ≤ x.1)
  have hcore_card : core.card = k - p + 1 := by
    have hbij : core.card = (Finset.range (k - p + 1)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; simp only [core, Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro n hn; have hn' := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
    simpa using hbij
  have hrest_card : rest.card = r - k + p - 1 := by
    have hbij : rest.card = (Finset.range (r - k + p - 1)).card := by
      refine Finset.card_bij (fun x _ => x.1 - (k - p + 1)) ?_ ?_ ?_
      · intro x hx; simp only [rest, Finset.mem_filter] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [rest, Finset.mem_filter] at hx₁ hx₂; exact Fin.ext (by omega)
      · intro n hn; have hn' := Finset.mem_range.mp hn
        exact ⟨⟨k - p + 1 + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
    simpa using hbij
  have hdisj : Disjoint core rest := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [core, rest, Finset.mem_filter] at h1 h2; omega
  let fam : Finset (JohnsonVertex r k) :=
    (rest.powersetCard (p - 1)).attach.image fun ⟨A, hA⟩ =>
      ⟨core ∪ A, by
        have hA' := Finset.mem_powersetCard.mp hA
        rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hA'.1 hdisj),
          hcore_card, hA'.2]
        omega⟩
  have hfam_card : fam.card = Nat.choose (r - k + p - 1) (p - 1) := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_powersetCard, hrest_card]
    · rintro ⟨A, hA⟩ ⟨B, hB⟩ h
      have hU : core ∪ A = core ∪ B := congrArg Subtype.val h
      have hA' := Finset.mem_powersetCard.mp hA
      have hB' := Finset.mem_powersetCard.mp hB
      apply Subtype.ext
      ext x
      constructor
      · intro hxA
        have hx : x ∈ core ∪ B := hU ▸ Finset.mem_union_right core hxA
        rcases Finset.mem_union.mp hx with hxC | hxB
        · exact absurd (hA'.1 hxA) (Finset.disjoint_left.mp hdisj hxC)
        · exact hxB
      · intro hxB
        have hx : x ∈ core ∪ A := hU.symm ▸ Finset.mem_union_right core hxB
        rcases Finset.mem_union.mp hx with hxC | hxA
        · exact absurd (hB'.1 hxB) (Finset.disjoint_left.mp hdisj hxC)
        · exact hxA
  rw [← hfam_card]
  refine card_le_indepNumber ?_
  intro U hU V hV hadj
  obtain ⟨⟨A, hA⟩, -, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨⟨B, hB⟩, -, rfl⟩ := Finset.mem_image.mp hV
  have hA' := Finset.mem_powersetCard.mp hA
  have hB' := Finset.mem_powersetCard.mp hB
  rcases hadj with ⟨hne, hmem⟩
  simp only [modDistSet, Finset.mem_filter, Finset.mem_Icc] at hmem
  have hcore_sub : core ⊆ (core ∪ A) ∩ (core ∪ B) :=
    Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
  have hinter_ge : k - p + 1 ≤ ((core ∪ A) ∩ (core ∪ B)).card :=
    hcore_card ▸ Finset.card_le_card hcore_sub
  have hdist_lt : k - ((core ∪ A) ∩ (core ∪ B)).card < p := by omega
  have hdist_pos : 1 ≤ k - ((core ∪ A) ∩ (core ∪ B)).card := hmem.1.1
  have hdvd : p ∣ k - ((core ∪ A) ∩ (core ∪ B)).card := hmem.2
  have hle : p ≤ k - ((core ∪ A) ∩ (core ∪ B)).card := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Standard binomial bounds: `(u / v)^v ≤ choose u v` for `1 ≤ v ≤ u`. -/
lemma pow_div_le_choose (u v : ℕ) (hv : 1 ≤ v) (hvu : v ≤ u) :
    ((u : ℝ) / (v : ℝ)) ^ v ≤ (Nat.choose u v : ℝ) := by
  have hprod : (Nat.choose u v : ℝ) =
      ∏ a ∈ Finset.range v, ((u - a : ℕ) : ℝ) / ((v - a : ℕ) : ℝ) := by
    have h1 := choose_div_choose_eq_prod u v v le_rfl
    simpa [Nat.choose_self] using h1
  rw [hprod]
  have hconst : ((u : ℝ) / (v : ℝ)) ^ v = ∏ _a ∈ Finset.range v, ((u : ℝ) / (v : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  have hprod_le : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
      (∀ a ∈ S, 0 ≤ f a) → (∀ a ∈ S, f a ≤ g a) → ∏ a ∈ S, f a ≤ ∏ a ∈ S, g a := by
    intro S f g hf hfg
    induction S using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hx0 := hf x (Finset.mem_insert_self x t)
      have hxle := hfg x (Finset.mem_insert_self x t)
      have ht0 : ∀ y ∈ t, 0 ≤ f y := fun y hy => hf y (Finset.mem_insert_of_mem hy)
      have htle : ∀ y ∈ t, f y ≤ g y := fun y hy => hfg y (Finset.mem_insert_of_mem hy)
      exact mul_le_mul hxle (ih ht0 htle) (Finset.prod_nonneg ht0) (hx0.trans hxle)
  refine hprod_le _ _ _ (fun _ _ => by positivity) (fun a ha => ?_)
  have ha' : a < v := Finset.mem_range.mp ha
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
  have hnat : u * (v - a) ≤ (u - a) * v := by
    have h1 : u * (v - a) + u * a = u * v := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ha'.le]
    have h2 : (u - a) * v + a * v = u * v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  exact_mod_cast hnat

/-- Standard binomial upper bound: `choose u v ≤ (e * u / v)^v` for `1 ≤ v ≤ u`. -/
lemma choose_le_exp_mul_div_pow (u v : ℕ) (hv : 1 ≤ v) (hvu : v ≤ u) :
    (Nat.choose u v : ℝ) ≤ (Real.exp 1 * (u : ℝ) / (v : ℝ)) ^ v := by
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have h1 : (Nat.choose u v : ℝ) ≤ (u : ℝ) ^ v / (Nat.factorial v : ℝ) :=
    choose_le_pow_div_factorial u u v le_rfl
  -- Use v^v / v! ≤ exp v = (exp 1)^v (from Taylor series of exp)
  have hexp_term : (v : ℝ) ^ v / (Nat.factorial v : ℝ) ≤ Real.exp (v : ℝ) :=
    Real.pow_div_factorial_le_exp (v : ℝ) (by positivity) v
  have hexp_pow : Real.exp (v : ℝ) = (Real.exp 1) ^ v := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (Nat.choose u v : ℝ) ≤ (u : ℝ) ^ v / (Nat.factorial v : ℝ) := h1
    _ = ((v : ℝ) ^ v / (Nat.factorial v : ℝ)) * ((u : ℝ) / (v : ℝ)) ^ v := by
        rw [div_pow]; field_simp [hvpos.ne']
    _ ≤ (Real.exp 1) ^ v * ((u : ℝ) / (v : ℝ)) ^ v := by
        rw [← hexp_pow]
        exact mul_le_mul_of_nonneg_right hexp_term (by positivity)
    _ = (Real.exp 1 * (u : ℝ) / (v : ℝ)) ^ v := by
        rw [mul_div_assoc, mul_pow]

set_option maxHeartbeats 800000 in
/-- **Theorem 6(b) (Uniform lower bound `eq:block-prod-lb`)**:
For every `ε > 0`, there exists `N₀` such that for all `r, k, p` with `p ≥ 2`, `1 ≤ k ≤ r / 2`,
`N = choose r k ≥ N₀`, and any `R ≥ choose (r - k + p - 1) (p - 1)` (when `p ≤ k`) or `R ≥ N` (when `p > k`),
and `Q ≥ choose (r - k) (k / p)`,
`ln (R * Q) ≥ (2√2 - ε) T_2(N)`. -/
theorem block_fitting_uniform_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (r k p : ℕ) (R Q : ℝ),
      2 ≤ p → 1 ≤ k → 2 * k ≤ r → N₀ ≤ Nat.choose r k →
      (if p ≤ k then (Nat.choose (r - k + p - 1) (p - 1) : ℝ) ≤ R else (Nat.choose r k : ℝ) ≤ R) →
      (Nat.choose (r - k) (k / p) : ℝ) ≤ Q →
      (2 * Real.sqrt 2 - ε) * T2 (Nat.choose r k) ≤ Real.log (R * Q) := by
  intro ε hε
  have hev' : ∀ᶠ S : ℝ in Filter.atTop,
      Real.exp 10 ≤ S ∧
      2 * Real.sqrt 2 * Real.sqrt (S * Real.log S) ≤ S ∧
      30 * Real.sqrt (Real.log S / S) ≤ 1 / 2 ∧
      (Real.log (Real.log S) + 10) / Real.log S ≤ 1 / 4 ∧
      (2 * Real.sqrt 2 - ε) ≤
        4 * (1 - 30 * Real.sqrt (Real.log S / S)) ^ 2 *
          Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) := by
    have ha : Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hb : Filter.Tendsto (fun S : ℝ => (Real.log (Real.log S) + 10) / Real.log S) Filter.atTop (nhds 0) := by
      have hll : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h10 : Filter.Tendsto (fun x : ℝ => (10 : ℝ) / x) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hsum : Filter.Tendsto (fun x : ℝ => (Real.log x + 10) / x) Filter.atTop (nhds 0) := by
        simpa [add_div] using hll.add h10
      exact hsum.comp Real.tendsto_log_atTop
    have hc : Filter.Tendsto
        (fun S : ℝ =>
          4 * (1 - 30 * Real.sqrt (Real.log S / S)) ^ 2 *
            Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S))
        Filter.atTop (nhds (2 * Real.sqrt 2)) := by
      have hlim_eq : 4 * (1 - 30 * Real.sqrt 0) ^ 2 * Real.sqrt (1 / 2 - 0) = 2 * Real.sqrt 2 := by
        simp only [Real.sqrt_zero, mul_zero, sub_zero, one_pow, mul_one]
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        nlinarith [h2]
      rw [← hlim_eq]
      have hsq : Filter.Tendsto (fun S : ℝ => (1 - 30 * Real.sqrt (Real.log S / S)) ^ 2)
          Filter.atTop (nhds ((1 - 30 * Real.sqrt 0) ^ 2)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ha))).pow 2
      have hrt : Filter.Tendsto (fun S : ℝ => Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S))
          Filter.atTop (nhds (Real.sqrt (1 / 2 - 0))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub hb)
      exact (tendsto_const_nhds.mul hsq).mul hrt
    have h1 := Filter.eventually_ge_atTop (Real.exp 10)
    have h2 : ∀ᶠ S : ℝ in Filter.atTop, 2 * Real.sqrt 2 * Real.sqrt (S * Real.log S) ≤ S := by
      filter_upwards [ha.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
        Filter.eventually_gt_atTop (1 : ℝ)] with S hS hS1
      have hSpos : 0 < S := by linarith
      have hlog : Real.log S ≤ S / 8 := by rw [div_lt_iff₀ hSpos] at hS; linarith
      have hsq : (2 * Real.sqrt 2 * Real.sqrt (S * Real.log S)) ^ 2 ≤ S ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (mul_nonneg hSpos.le (Real.log_nonneg hS1.le))]
        nlinarith
      nlinarith [Real.sqrt_nonneg (S * Real.log S), Real.sqrt_nonneg 2]
    have h3 : ∀ᶠ S : ℝ in Filter.atTop, 30 * Real.sqrt (Real.log S / S) ≤ 1 / 2 := by
      have h3' := (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ha)).eventually
        (gt_mem_nhds (show (30 : ℝ) * Real.sqrt 0 < 1 / 2 by simp))
      filter_upwards [h3'] with S hS using hS.le
    have h4 : ∀ᶠ S : ℝ in Filter.atTop, (Real.log (Real.log S) + 10) / Real.log S ≤ 1 / 4 := by
      filter_upwards [hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with S hS using hS.le
    have h5 : ∀ᶠ S : ℝ in Filter.atTop, (2 * Real.sqrt 2 - ε) ≤
        4 * (1 - 30 * Real.sqrt (Real.log S / S)) ^ 2 *
          Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) := by
      filter_upwards [hc.eventually (lt_mem_nhds (by linarith : 2 * Real.sqrt 2 - ε < 2 * Real.sqrt 2))]
        with S hS using hS.le
    filter_upwards [h1, h2, h3, h4, h5] with S h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  rw [Filter.eventually_atTop] at hev'
  obtain ⟨S₀, hS₀⟩ := hev'
  refine ⟨Nat.ceil (Real.exp (max S₀ 100)) + 1, fun r k p R Q hp hk1 hr hN hR hQ => ?_⟩
  set N := Nat.choose r k
  set S := Real.log (N : ℝ)
  have hS_ge : max S₀ 100 ≤ S := by
    have h1 : Real.exp (max S₀ 100) ≤ (N : ℝ) := by
      have h2 : (Nat.ceil (Real.exp (max S₀ 100)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
      exact (Nat.le_ceil _).trans h2
    calc max S₀ 100 = Real.log (Real.exp (max S₀ 100)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hS_ge_S0 : S₀ ≤ S := (le_max_left _ _).trans hS_ge
  have hS_ge_100 : 100 ≤ S := (le_max_right _ _).trans hS_ge
  obtain ⟨hS_exp10, hS_T2, hS_sqrt, hS_loglog, hS_final⟩ := hS₀ S hS_ge_S0
  have hN_pos : (0 : ℝ) < N := by
    have : 1 ≤ N := by
      have := Nat.choose_pos (by omega : k ≤ r); omega
    exact_mod_cast this
  have hS_pos : 0 < S := by linarith
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith)
  have hT2_eq : T2 N = Real.sqrt (S * Real.log S) := rfl
  have hT2_pos : 0 < T2 N := Real.sqrt_pos.mpr (mul_pos hS_pos hlogS_pos)
  -- Case 1: p > k
  by_cases hpk : p ≤ k
  · -- Case 2: 2 ≤ p ≤ k
    simp only [hpk, ↓reduceIte] at hR
    set m := k / p with hm_def
    have hm_ge1 : 1 ≤ m := Nat.div_pos hpk (by omega)
    have hpm_le : p * m ≤ k := Nat.mul_div_le k p
    have hk_lt : k < p * (m + 1) := by
      have h1 := Nat.lt_mul_div_succ k (by omega : 0 < p)
      rw [← hm_def] at h1
      linarith [mul_comm p (m + 1)]
    have hk_le_2pm : k ≤ 2 * p * m := by nlinarith
    set A := Real.log (Nat.choose (r - k + p - 1) (p - 1) : ℝ)
    set B := Real.log (Nat.choose (r - k) m : ℝ)
    have hchA_pos : (0 : ℝ) < Nat.choose (r - k + p - 1) (p - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hm_le_k : m ≤ k := Nat.div_le_self k p
    have hchB_pos : (0 : ℝ) < Nat.choose (r - k) m :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hRQ_ge : A + B ≤ Real.log (R * Q) := by
      have hRpos : 0 < R := lt_of_lt_of_le hchA_pos hR
      have hQpos : 0 < Q := lt_of_lt_of_le hchB_pos hQ
      rw [Real.log_mul hRpos.ne' hQpos.ne']
      exact add_le_add (Real.log_le_log hchA_pos hR) (Real.log_le_log hchB_pos hQ)
    -- If A + B ≥ 2√2 * T2 N, done immediately!
    by_cases hbig : 2 * Real.sqrt 2 * T2 N ≤ A + B
    · have : (2 * Real.sqrt 2 - ε) * T2 N ≤ 2 * Real.sqrt 2 * T2 N := by nlinarith
      exact this.trans (hbig.trans hRQ_ge)
    push_neg at hbig
    -- Now A + B < 2√2 * T2 N ≤ 3 * T2 N
    have hAB_lt : A + B ≤ 3 * T2 N := by
      have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by
        have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      nlinarith
    set h : ℝ := (r : ℝ) / (k : ℝ)
    set x : ℝ := Real.log h
    have hh_ge2 : 2 ≤ h := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast hr
    have hx_ge : Real.log 2 ≤ x := Real.log_le_log (by norm_num) hh_ge2
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.log_pos one_lt_two) hx_ge
    -- Bound S ≤ k * (1 + x) ≤ 5 * p * m * x
    have hS_le_kx : S ≤ (k : ℝ) * (1 + x) := by
      have hch := choose_le_exp_mul_div_pow r k hk1 (by omega)
      have hlog := Real.log_le_log hN_pos hch
      rw [Real.log_pow,
        Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne' (Nat.cast_pos.mpr (by omega)).ne',
        Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at hlog
      have hx_eq : Real.log (r : ℝ) - Real.log (k : ℝ) = x :=
        (Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne').symm
      change S ≤ _ at hlog
      rw [add_sub_assoc, hx_eq] at hlog
      exact hlog
    have hS_le_5pmx : S ≤ 5 * (p : ℝ) * (m : ℝ) * x := by
      have h1x : 1 + x ≤ (5 / 2 : ℝ) * x := by
        have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        nlinarith
      have hk_leR : (k : ℝ) ≤ 2 * (p : ℝ) * (m : ℝ) := by exact_mod_cast hk_le_2pm
      nlinarith
    -- Bound A ≥ (p - 1) * (x + ln m - ln 2) and A ≥ p * x / 2
    have hA_pow := pow_div_le_choose (r - k + p - 1) (p - 1) (by omega) (by omega)
    have hA_log : ((p - 1 : ℕ) : ℝ) * Real.log (((r - k + p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ A := by
      have hpos : (0 : ℝ) < (((r - k + p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) :=
        pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) _
      have h := Real.log_le_log hpos hA_pow
      rwa [Real.log_pow] at h
    have hratioA_ge_h : h ≤ ((r - k + p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p - 1))]
      have h1 : (h - 1) * (m : ℝ) ≤ ((r - k : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p - 1))]
        have hrk : ((r - k : ℕ) : ℝ) = (h - 1) * (k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ r)]; dsimp only [h]
          field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']
        rw [hrk]
        have hpm_leR : (m : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          have : m * (p - 1) ≤ k := (Nat.mul_le_mul_left m (Nat.sub_le p 1)).trans (by rw [mul_comm]; exact hpm_le)
          exact_mod_cast this
        have hh1 : 0 ≤ h - 1 := by linarith
        calc (h - 1) * (m : ℝ) * ((p - 1 : ℕ) : ℝ) = (h - 1) * ((m : ℝ) * ((p - 1 : ℕ) : ℝ)) := by ring
          _ ≤ (h - 1) * (k : ℝ) := mul_le_mul_of_nonneg_left hpm_leR hh1
      have hrkp : ((r - k + p - 1 : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) + ((p - 1 : ℕ) : ℝ) := by
        have : r - k + p - 1 = (r - k) + (p - 1) := by omega
        exact_mod_cast this
      rw [hrkp]
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_ge1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      rw [le_div_iff₀ hp1_pos] at h1
      nlinarith
    have hA_ge_px2 : (p : ℝ) * x / 2 ≤ A := by
      have hp1_ge : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
        have : p ≤ 2 * (p - 1) := by omega
        have hR : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hlog_ge : x ≤ Real.log (((r - k + p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith) hratioA_ge_h
      nlinarith
    have hA_ge_full : ((p - 1 : ℕ) : ℝ) * (x + Real.log (m : ℝ) - Real.log 2) ≤ A := by
      refine le_trans ?_ hA_log
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hratio_ge : h * (m : ℝ) / 2 ≤ ((r - k + p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p - 1))]
        have hrk : ((r - k : ℕ) : ℝ) = (h - 1) * (k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ r)]; dsimp only [h]
          field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']
        have hrkp_ge : ((r - k : ℕ) : ℝ) ≤ ((r - k + p - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r - k ≤ r - k + p - 1)
        have hpm_leR : (m : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          have : m * (p - 1) ≤ k := (Nat.mul_le_mul_left m (Nat.sub_le p 1)).trans (by rw [mul_comm]; exact hpm_le)
          exact_mod_cast this
        have hhalf : h / 2 ≤ h - 1 := by linarith
        have hmul1 : h / 2 * (m : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (h - 1) * (k : ℝ) := by
          calc h / 2 * (m : ℝ) * ((p - 1 : ℕ) : ℝ)
              = (h / 2) * ((m : ℝ) * ((p - 1 : ℕ) : ℝ)) := by ring
            _ ≤ (h - 1) * (k : ℝ) := mul_le_mul hhalf hpm_leR (by positivity) (by linarith)
        linarith
      have hlog_eq : Real.log (h * (m : ℝ) / 2) = x + Real.log (m : ℝ) - Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by linarith) (Nat.cast_pos.mpr (by omega)).ne']
      rw [← hlog_eq]
      exact Real.log_le_log (by positivity) hratio_ge
    -- Bound B ≥ m * (x + ln p - ln 2) and B ≥ m * x
    have hB_pow := pow_div_le_choose (r - k) m hm_ge1 (by omega)
    have hB_log : (m : ℝ) * Real.log (((r - k : ℕ) : ℝ) / (m : ℝ)) ≤ B := by
      have hpos : (0 : ℝ) < (((r - k : ℕ) : ℝ) / (m : ℝ)) ^ m :=
        pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) m
      have h := Real.log_le_log hpos hB_pow
      rwa [Real.log_pow] at h
    have hratioB_ge : h * (p : ℝ) / 2 ≤ ((r - k : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m))]
      have hrk : ((r - k : ℕ) : ℝ) = (h - 1) * (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ r)]; dsimp only [h]
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']
      rw [hrk]
      have hpm_leR : (p : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpm_le
      nlinarith
    have hB_ge_mx : (m : ℝ) * x ≤ B := by
      refine le_trans ?_ hB_log
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hge : h ≤ ((r - k : ℕ) : ℝ) / (m : ℝ) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith
      exact Real.log_le_log (by linarith) hge
    have hB_ge_full : (m : ℝ) * (x + Real.log (p : ℝ) - Real.log 2) ≤ B := by
      refine le_trans ?_ hB_log
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hlog_eq : Real.log (h * (p : ℝ) / 2) = x + Real.log (p : ℝ) - Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by linarith) (Nat.cast_pos.mpr (by omega)).ne']
      rw [← hlog_eq]
      exact Real.log_le_log (by positivity) hratioB_ge
    -- Deduce lower bounds on p and m: p, m ≥ S / (30 * T2 N) = (1/30) * √(S / ln S)
    have hA_nn : 0 ≤ A := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))
    have hB_nn : 0 ≤ B := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))
    have hpx_le : (p : ℝ) * x ≤ 6 * T2 N := by linarith
    have hmx_le : (m : ℝ) * x ≤ 3 * T2 N := by linarith
    have hp_ge : S / (15 * T2 N) ≤ (p : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc S ≤ 5 * (p : ℝ) * ((m : ℝ) * x) := by linarith
        _ ≤ 5 * (p : ℝ) * (3 * T2 N) := mul_le_mul_of_nonneg_left hmx_le (by positivity)
        _ = (p : ℝ) * (15 * T2 N) := by ring
    have hm_ge : S / (30 * T2 N) ≤ (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc S ≤ 5 * (m : ℝ) * ((p : ℝ) * x) := by linarith
        _ ≤ 5 * (m : ℝ) * (6 * T2 N) := mul_le_mul_of_nonneg_left hpx_le (by positivity)
        _ = (m : ℝ) * (30 * T2 N) := by ring
    -- Note S / T2 N = √(S / ln S)
    have hST2 : S / T2 N = Real.sqrt (S / Real.log S) := by
      rw [hT2_eq, Real.sqrt_mul hS_pos.le, Real.sqrt_div hS_pos.le]
      have hsqS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_pos.le
      have hrtS : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
      have hrtL : Real.sqrt (Real.log S) ≠ 0 := (Real.sqrt_pos.mpr hlogS_pos).ne'
      field_simp [hrtS, hrtL]
      exact (Real.sq_sqrt hS_pos.le).symm
    have hinv_pm : 1 / (p : ℝ) ≤ 30 * Real.sqrt (Real.log S / S) ∧
        1 / (m : ℝ) ≤ 30 * Real.sqrt (Real.log S / S) := by
      have hrt_inv : (Real.sqrt (S / Real.log S))⁻¹ = Real.sqrt (Real.log S / S) := by
        rw [← Real.sqrt_inv, inv_div]
      have h30_le_p : Real.sqrt (S / Real.log S) / 30 ≤ (p : ℝ) := by
        calc Real.sqrt (S / Real.log S) / 30 = (S / T2 N) / 30 := by rw [← hST2]
          _ = S / (30 * T2 N) := by rw [div_div]; ring
          _ ≤ S / (15 * T2 N) := div_le_div_of_nonneg_left hS_pos.le (by positivity) (by linarith)
          _ ≤ (p : ℝ) := hp_ge
      have h30_le_m : Real.sqrt (S / Real.log S) / 30 ≤ (m : ℝ) := by
        rw [← hST2]; convert hm_ge using 1; ring
      have hpos_rt : 0 < Real.sqrt (S / Real.log S) / 30 := by positivity
      constructor
      · calc 1 / (p : ℝ) ≤ 1 / (Real.sqrt (S / Real.log S) / 30) :=
              one_div_le_one_div_of_le hpos_rt h30_le_p
          _ = 30 * (Real.sqrt (S / Real.log S))⁻¹ := by ring
          _ = 30 * Real.sqrt (Real.log S / S) := by rw [hrt_inv]
      · calc 1 / (m : ℝ) ≤ 1 / (Real.sqrt (S / Real.log S) / 30) :=
              one_div_le_one_div_of_le hpos_rt h30_le_m
          _ = 30 * (Real.sqrt (S / Real.log S))⁻¹ := by ring
          _ = 30 * Real.sqrt (Real.log S / S) := by rw [hrt_inv]
    -- Lower bound on ln p - ln 2 and ln m - ln 2: both ≥ (1/2) ln S - (1/2) ln ln S - 5
    have hlog_pm :
        (1 / 2) * Real.log S - (Real.log (Real.log S) + 9) ≤ Real.log (p : ℝ) - Real.log 2 ∧
        (1 / 2) * Real.log S - (Real.log (Real.log S) + 9) ≤ Real.log (m : ℝ) - Real.log 2 := by
      have h30_le_p : Real.sqrt (S / Real.log S) / 30 ≤ (p : ℝ) := by
        calc Real.sqrt (S / Real.log S) / 30 = (S / T2 N) / 30 := by rw [← hST2]
          _ = S / (30 * T2 N) := by rw [div_div]; ring
          _ ≤ S / (15 * T2 N) := div_le_div_of_nonneg_left hS_pos.le (by positivity) (by linarith)
          _ ≤ (p : ℝ) := hp_ge
      have h30_le_m : Real.sqrt (S / Real.log S) / 30 ≤ (m : ℝ) := by
        rw [← hST2]; convert hm_ge using 1; ring
      have hlog_rt : Real.log (Real.sqrt (S / Real.log S) / 30) =
          (1 / 2) * Real.log S - (1 / 2) * Real.log (Real.log S) - Real.log 30 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity),
          Real.log_div hS_pos.ne' hlogS_pos.ne']
        ring
      have hlog60 : Real.log 30 + Real.log 2 ≤ 9 := by
        have h1 : (60 : ℝ) ≤ Real.exp 9 := by
          have : (2 : ℝ) ^ 9 ≤ Real.exp 9 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by
              have := Real.add_one_le_exp (1 : ℝ); linarith
            calc (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h2e 9
              _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have h2 : Real.log 30 + Real.log 2 = Real.log 60 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        rw [h2]
        calc Real.log 60 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) h1
          _ = 9 := Real.log_exp 9
      have hll_nn : 0 ≤ Real.log (Real.log S) := Real.log_nonneg (by
        have h1 : (10 : ℝ) ≤ Real.log S := by
          calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
            _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 10) hS_exp10
        linarith)
      constructor
      · have := Real.log_le_log (by positivity) h30_le_p
        rw [hlog_rt] at this; linarith
      · have := Real.log_le_log (by positivity) h30_le_m
        rw [hlog_rt] at this; linarith
    -- Combine A + B ≥ (1 - η) (p + m) (x + (1/2) ln S - ln ln S - 9)
    set η := 30 * Real.sqrt (Real.log S / S)
    have hη_nn : 0 ≤ η := by positivity
    have hη_le : η ≤ 1 / 2 := hS_sqrt
    have hp1_ge : (1 - η) * (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [h1]
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p))).mp hinv_pm.1
      linarith
    have hpm_ge : (1 - η) * (k : ℝ) ≤ (p : ℝ) * (m : ℝ) := by
      have h1 : (k : ℝ) ≤ (p : ℝ) * (m : ℝ) + (p : ℝ) := by
        have : (k : ℝ) ≤ (p : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hk_lt.le
        linarith
      have h2 : (1 : ℝ) ≤ η * (m : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m))).mp hinv_pm.2
      have h3 : (p : ℝ) ≤ η * ((p : ℝ) * (m : ℝ)) := by
        calc (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
          _ ≤ (p : ℝ) * (η * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p)
          _ = η * ((p : ℝ) * (m : ℝ)) := by ring
      have h4 : (1 - η) * (k : ℝ) ≤ (1 - η) * ((p : ℝ) * (m : ℝ) + η * ((p : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h5 : (1 - η) * ((p : ℝ) * (m : ℝ) + η * ((p : ℝ) * (m : ℝ))) = (1 - η ^ 2) * ((p : ℝ) * (m : ℝ)) := by ring
      have h6 : (1 - η ^ 2) * ((p : ℝ) * (m : ℝ)) ≤ 1 * ((p : ℝ) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg η]) (by positivity)
      linarith
    -- Now assemble: A + B ≥ (1 - η) (p + m) * (x + (1/2) ln S - ln ln S - 9)
    set L := (1 / 2) * Real.log S - (Real.log (Real.log S) + 9)
    have hL_ge : (1 / 4) * Real.log S + 1 ≤ L := by
      have h1 := (div_le_iff₀ hlogS_pos).mp hS_loglog
      dsimp only [L]; linarith
    have hL_pos : 0 < L := by linarith
    have hAB_ge1 : (1 - η) * ((p : ℝ) + (m : ℝ)) * (x + L) ≤ A + B := by
      have hA1 : (1 - η) * (p : ℝ) * (x + L) ≤ A := by
        calc (1 - η) * (p : ℝ) * (x + L)
            ≤ ((p - 1 : ℕ) : ℝ) * (x + L) := mul_le_mul_of_nonneg_right hp1_ge (by linarith)
          _ ≤ ((p - 1 : ℕ) : ℝ) * (x + Real.log (m : ℝ) - Real.log 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hlog_pm.2]) (Nat.cast_nonneg _)
          _ ≤ A := hA_ge_full
      have hB1 : (1 - η) * (m : ℝ) * (x + L) ≤ B := by
        have hm1 : (1 - η) * (m : ℝ) ≤ (m : ℝ) := by
          calc (1 - η) * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
            _ = (m : ℝ) := one_mul _
        calc (1 - η) * (m : ℝ) * (x + L)
            ≤ (m : ℝ) * (x + L) := mul_le_mul_of_nonneg_right hm1 (by linarith)
          _ ≤ (m : ℝ) * (x + Real.log (p : ℝ) - Real.log 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hlog_pm.1]) (Nat.cast_nonneg _)
          _ ≤ B := hB_ge_full
      linarith
    -- AM-GM: p + m ≥ 2 √(pm) ≥ 2 (1 - η) √k ≥ 2 (1 - η) √(S / (1 + x))
    have hpm_amgm : 2 * (1 - η) * Real.sqrt (S / (1 + x)) ≤ (p : ℝ) + (m : ℝ) := by
      have h1 : 2 * Real.sqrt ((p : ℝ) * (m : ℝ)) ≤ (p : ℝ) + (m : ℝ) := by
        have hsq : 0 ≤ (Real.sqrt (p : ℝ) - Real.sqrt (m : ℝ)) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt (Nat.cast_nonneg m),
          mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg p)] at hsq
        linarith
      have h2 : (1 - η) * Real.sqrt (k : ℝ) ≤ Real.sqrt ((p : ℝ) * (m : ℝ)) := by
        have hsq : ((1 - η) * Real.sqrt (k : ℝ)) ^ 2 ≤ (p : ℝ) * (m : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          have h1e : (1 - η) ^ 2 ≤ 1 - η := by
            calc (1 - η) ^ 2 = (1 - η) * (1 - η) := sq _
              _ ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              _ = 1 - η := mul_one _
          exact (mul_le_mul_of_nonneg_right h1e (Nat.cast_nonneg k)).trans hpm_ge
        exact (Real.le_sqrt (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)).mpr hsq
      have h3 : Real.sqrt (S / (1 + x)) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt ((div_le_iff₀ (by linarith)).mpr (by linarith))
      calc 2 * (1 - η) * Real.sqrt (S / (1 + x))
          ≤ 2 * (1 - η) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = 2 * ((1 - η) * Real.sqrt (k : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt ((p : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ (p : ℝ) + (m : ℝ) := h1
    -- Second AM-GM: (x + L) / √(1 + x) = ((1 + x) + (L - 1)) / √(1 + x) ≥ 2 √(L - 1)
    have hxL_amgm : 2 * Real.sqrt (L - 1) ≤ (x + L) / Real.sqrt (1 + x) := by
      have h1x_pos : 0 < 1 + x := by linarith
      have hL1_pos : 0 < L - 1 := by linarith
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h1x_pos)]
      have hsq : 0 ≤ (Real.sqrt (1 + x) - Real.sqrt (L - 1)) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt h1x_pos.le, Real.sq_sqrt hL1_pos.le] at hsq
      linarith
    -- Combine both AM-GMs!
    have hAB_ge2 : 4 * (1 - η) ^ 2 * Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) *
        T2 N ≤ A + B := by
      have hL1_eq : L - 1 = (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) * Real.log S := by
        dsimp only [L]; field_simp [hlogS_pos.ne']; ring
      have h1x_pos : 0 < 1 + x := by linarith
      have hrt_prod : Real.sqrt (S / (1 + x)) * (x + L) ≥ 2 * Real.sqrt S * Real.sqrt (L - 1) := by
        rw [Real.sqrt_div hS_pos.le]
        have h1 : Real.sqrt S / Real.sqrt (1 + x) * (x + L) =
            Real.sqrt S * ((x + L) / Real.sqrt (1 + x)) := by ring
        rw [h1]
        have := mul_le_mul_of_nonneg_left hxL_amgm (Real.sqrt_nonneg S)
        linarith
      have hrt_T2 : Real.sqrt S * Real.sqrt (L - 1) =
          Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) * T2 N := by
        rw [hL1_eq, Real.sqrt_mul (by linarith : 0 ≤ 1 / 2 - (Real.log (Real.log S) + 10) / Real.log S),
          hT2_eq, Real.sqrt_mul hS_pos.le]
        ring
      calc 4 * (1 - η) ^ 2 * Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) * T2 N
          = 4 * (1 - η) ^ 2 * (Real.sqrt (1 / 2 - (Real.log (Real.log S) + 10) / Real.log S) * T2 N) := by ring
        _ = 2 * (1 - η) ^ 2 * (2 * Real.sqrt S * Real.sqrt (L - 1)) := by rw [← hrt_T2]; ring
        _ ≤ 2 * (1 - η) ^ 2 * (Real.sqrt (S / (1 + x)) * (x + L)) :=
            mul_le_mul_of_nonneg_left hrt_prod (by positivity)
        _ = (1 - η) * (2 * (1 - η) * Real.sqrt (S / (1 + x))) * (x + L) := by ring
        _ ≤ (1 - η) * ((p : ℝ) + (m : ℝ)) * (x + L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpm_amgm (by linarith)) (by linarith)
        _ ≤ A + B := hAB_ge1
    have hfinal : (2 * Real.sqrt 2 - ε) * T2 N ≤ A + B :=
      (mul_le_mul_of_nonneg_right hS_final hT2_pos.le).trans hAB_ge2
    exact hfinal.trans hRQ_ge
  · -- Case 1: p > k
    simp only [hpk, ↓reduceIte] at hR
    have hm0 : k / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hm0, Nat.choose_zero_right, Nat.cast_one] at hQ
    have hRQ : (N : ℝ) ≤ R * Q := by
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ R * Q := mul_le_mul hR hQ zero_le_one (le_trans hN_pos.le hR)
    have hlog : S ≤ Real.log (R * Q) := Real.log_le_log hN_pos hRQ
    have h1 : (2 * Real.sqrt 2 - ε) * T2 N ≤ 2 * Real.sqrt 2 * T2 N := by nlinarith
    exact h1.trans (hS_T2.trans hlog)


/-- The normalized form of Theorem 6(a). -/
theorem intersection_invariant_block_rank_normalized {F : Type*} [Field F]
    (r k p b : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hr : 2 * k ≤ r) (hb : 1 ≤ b)
    (M : Matrix (JohnsonVertex r k × Fin b) (JohnsonVertex r k × Fin b) F)
    (hFit : IsBlockFittingMatrix (modIntGraph r k p)ᶜ F b M)
    (hInv : IsIntersectionInvariant M) :
    (Nat.choose (r - k) (k / p) : ℝ) ≤ (M.rank : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (show 0 < b from hb))]
  have hRank := block_fitting_rank_lower_bound r k p b hp hk hr hb M hFit hInv
  rw [Nat.mul_comm] at hRank
  exact_mod_cast hRank

/-- The uniform lower bound of Theorem 6(b) for the stated pair of block-fitting matrices. -/
theorem block_fitting_pair_lower_bound (hHA : HaemersAlonBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (r k p : ℕ),
      2 ≤ p → 1 ≤ k → 2 * k ≤ r → N₀ ≤ Nat.choose r k →
      ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂] (b₁ b₂ : ℕ), 1 ≤ b₁ → 1 ≤ b₂ →
      ∀ (M₁ : Matrix (JohnsonVertex r k × Fin b₁) (JohnsonVertex r k × Fin b₁) F₁)
        (M₂ : Matrix (JohnsonVertex r k × Fin b₂) (JohnsonVertex r k × Fin b₂) F₂),
        IsBlockFittingMatrix (modIntGraph r k p) F₁ b₁ M₁ →
        IsBlockFittingMatrix (modIntGraph r k p)ᶜ F₂ b₂ M₂ →
        IsIntersectionInvariant M₂ →
        (2 * Real.sqrt 2 - ε) * T2 (Nat.choose r k) ≤
          Real.log (((M₁.rank : ℝ) / (b₁ : ℝ)) * ((M₂.rank : ℝ) / (b₂ : ℝ))) := by
  intro ε hε
  obtain ⟨N₀, h⟩ := block_fitting_uniform_lower_bound ε hε
  refine ⟨N₀, ?_⟩
  intro r k p hp hk hr hN F₁ F₂ _ _ b₁ b₂ hb₁ hb₂ M₁ M₂ hfit₁ hfit₂ hInv
  have hR : (indepNumber (modIntGraph r k p) : ℝ) ≤ (M₁.rank : ℝ) / (b₁ : ℝ) :=
    (le_shannonCapacity _).trans (hHA.shannon_le_block_rank F₁ _ b₁ hb₁ M₁ hfit₁)
  have hQ : (Nat.choose (r - k) (k / p) : ℝ) ≤ (M₂.rank : ℝ) / (b₂ : ℝ) :=
    intersection_invariant_block_rank_normalized r k p b₂ hp hk hr hb₂ M₂ hfit₂ hInv
  apply h r k p _ _ hp hk hr hN _ hQ
  split_ifs with hpk
  · have hCard : (Nat.choose (r - k + p - 1) (p - 1) : ℝ) ≤
        (indepNumber (modIntGraph r k p) : ℝ) := by
      exact_mod_cast indepNumber_modIntGraph_ge_choose r k p hp hpk hr
    exact hCard.trans hR
  · have hIndependent : IsIndepSet (modIntGraph r k p) (Finset.univ : Finset (JohnsonVertex r k)) := by
      intro u _ v _ hadj
      have hd : k - (u.1 ∩ v.1).card ∈ modDistSet k p := hadj.2
      obtain ⟨hrange, hdvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hrange
      exact hpk ((Nat.le_of_dvd hpos hdvd).trans hle)
    have hCard : Nat.choose r k ≤ indepNumber (modIntGraph r k p) := by
      simpa only [Finset.card_univ, card_johnsonVertex] using card_le_indepNumber hIndependent
    have hCardReal : (Nat.choose r k : ℝ) ≤ (indepNumber (modIntGraph r k p) : ℝ) := by
      exact_mod_cast hCard
    exact hCardReal.trans hR

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``intersection_invariant_block_rank_normalized, ``block_fitting_pair_lower_bound] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
