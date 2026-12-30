import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Roots

/-!
# Theorem 5: sharpness constructions from integer vectors and block designs

* `kVec_code`: integer vectors of squared norm `k` give a spherical code after scaling by `1/√k`,
  with inner products `⟨a,b⟩/k`.
* `subset_code`: the indicator vectors of the `k`-subsets of `[n]` form a
  `[-1,0] ∪ {1/k,…,(k-1)/k}`-code of size `C(n,k)` (cf. Lemma 4.1 of Balla–Dräxler–Keevash–Sudakov).
* `block_code3`, `block_code5`: a family of `k`-subsets meeting pairwise in at most one point,
  with all `2^k` sign patterns (`k = 3`) or the `16` patterns with an even number of minus signs
  (`k = 5`), is a `[-1,0] ∪ {1/k}`-code; `steiner_count` gives `|B| k(k-1) = n(n-1)` for a Steiner
  system `S(2,k,n)`.
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `(1/√k) ∑ a_i e_i`. -/
noncomputable def kVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) (a : Fin n → ℤ) : E :=
  (Real.sqrt k)⁻¹ • ∑ i, ((a i : ℤ) : ℝ) • e i

theorem inner_kVec {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} (hk : 0 < k)
    (a b : Fin n → ℤ) : ⟪kVec e k a, kVec e k b⟫ = ((∑ i, a i * b i : ℤ) : ℝ) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ = 1 / (k : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt hk'.le]; ring
  unfold kVec
  rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.inner_sum, ← mul_assoc, hs]
  push_cast
  simp only [conj_trivial]
  ring

theorem kVec_inj {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} (hk : 0 < k) {a b : Fin n → ℤ}
    (h : kVec e k a = kVec e k b) : a = b := by
  have hne : (Real.sqrt k)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
    positivity
  funext j
  have h1 := congrArg (fun v => ⟪e j, v⟫) h
  simp only [kVec, real_inner_smul_right] at h1
  rw [e.orthonormal.inner_right_sum _ (Finset.mem_univ j),
    e.orthonormal.inner_right_sum _ (Finset.mem_univ j)] at h1
  exact_mod_cast mul_left_cancel₀ hne h1

/-- Integer vectors of squared norm `k` whose pairwise values `⟨a,b⟩/k` lie in `L` form an
`L`-code of the same size. -/
theorem kVec_code [DecidableEq E] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} (hk : 0 < k)
    (L : Set ℝ) (S : Finset (Fin n → ℤ)) (hS : ∀ a ∈ S, ∑ i, a i * a i = k)
    (hL : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ((∑ i, a i * b i : ℤ) : ℝ) / k ∈ L) :
    IsSphCode L (S.image (kVec e k)) ∧ (S.image (kVec e k)).card = S.card := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injective _ fun a b h => kVec_inj e hk h⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    apply norm_eq_one_of_ip
    rw [inner_kVec e hk, hS a ha]
    push_cast
    exact div_self hk'
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [inner_kVec e hk]
    exact hL a ha b hb (fun h => hxy (by rw [h]))

/-! ### `k`-subsets -/

/-- Indicator vector of a subset. -/
def ind {n : ℕ} (A : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ A then 1 else 0

theorem ind_dot {n : ℕ} (A B : Finset (Fin n)) :
    ∑ i, ind A i * ind B i = ((A ∩ B).card : ℤ) := by
  have h : ∀ i, ind A i * ind B i = if i ∈ A ∩ B then 1 else 0 := by
    intro i
    simp only [ind, Finset.mem_inter]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_boole]
  congr 2
  ext i; simp

theorem ind_inj {n : ℕ} : Function.Injective (ind (n := n)) := by
  intro A B h
  ext i
  have := congrFun h i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all [ind]

/-- The set `[-1,0] ∪ {1/k, …, (k-1)/k}`. -/
noncomputable def Lmulti (k : ℕ) : Set ℝ :=
  Set.Icc (-1) 0 ∪ {t | ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ t = j / k}

/-- **Theorem 5(a).** For `k ≥ 1`, the normalized indicator vectors of the `k`-subsets of `[n]`
form a `[-1,0] ∪ {1/k,…,(k-1)/k}`-code of size `C(n,k)` in `ℝ^n`. -/
theorem subset_code (n k : ℕ) (hk : 0 < k) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lmulti k) C ∧ C.card = n.choose k := by
  classical
  set S := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).image ind with hS
  have hmem : ∀ a ∈ S, ∃ A : Finset (Fin n), A.card = k ∧ a = ind A := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨A, (Finset.mem_powersetCard.1 hA).2, rfl⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := kVec_code (EuclideanSpace.basisFun (Fin n) ℝ) hk (Lmulti k) S
    (fun a ha => by
      obtain ⟨A, hA, rfl⟩ := hmem a ha
      rw [ind_dot, Finset.inter_self, hA])
    (fun a ha b hb hab => by
      obtain ⟨A, hA, rfl⟩ := hmem a ha
      obtain ⟨B, hB, rfl⟩ := hmem b hb
      have hAB : A ≠ B := fun h => hab (by rw [h])
      rw [ind_dot]
      push_cast
      have hlt : (A ∩ B).card < k := by
        rcases (Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)).lt_or_eq with h | h
        · omega
        · exfalso
          have e1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [h])
          have e2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [h, hA, hB])
          exact hAB (e1.symm.trans e2)
      unfold Lmulti
      rcases Nat.eq_zero_or_pos (A ∩ B).card with h0 | hpos
      · left; rw [h0]; norm_num
      · right; exact ⟨(A ∩ B).card, hpos, hlt, rfl⟩)
  refine ⟨_, h1, ?_⟩
  rw [h2, hS, Finset.card_image_of_injective _ ind_inj, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-! ### Sign patterns on blocks -/

/-- All `±1` patterns supported on `A`. -/
def signs {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => if i ∈ A then ({1, -1} : Finset ℤ) else {0}

theorem mem_signs {n : ℕ} {A : Finset (Fin n)} {a : Fin n → ℤ} :
    a ∈ signs A ↔ ∀ i, (i ∈ A → (a i = 1 ∨ a i = -1)) ∧ (i ∉ A → a i = 0) := by
  simp only [signs, Fintype.mem_piFinset]
  constructor
  · intro h i
    have hi := h i
    constructor
    · intro hiA; rw [if_pos hiA] at hi; simpa using hi
    · intro hiA; rw [if_neg hiA] at hi; simpa using hi
  · intro h i
    by_cases hiA : i ∈ A
    · rw [if_pos hiA]; rcases (h i).1 hiA with h1 | h1 <;> simp [h1]
    · rw [if_neg hiA]; simp [(h i).2 hiA]

theorem card_signs {n : ℕ} (A : Finset (Fin n)) : (signs A).card = 2 ^ A.card := by
  have h : ∀ i, (if i ∈ A then ({1, -1} : Finset ℤ) else {0}).card =
      if i ∈ A then 2 else 1 := by
    intro i; split_ifs <;> decide
  rw [signs, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const]

theorem sign_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (x = y → x * y = 1) ∧ (x ≠ y → x * y = -1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Inner product of two patterns on the same block: `|A| - 2·#{i : a_i ≠ b_i}`. -/
theorem same_block_dot {n : ℕ} {A : Finset (Fin n)} {a b : Fin n → ℤ} (ha : a ∈ signs A)
    (hb : b ∈ signs A) :
    ∑ i, a i * b i = (A.card : ℤ) - 2 * (A.filter (fun i => a i ≠ b i)).card := by
  have ha' := mem_signs.1 ha
  have hb' := mem_signs.1 hb
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by rw [(ha' i).2 hi, zero_mul])]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => a i ≠ b i)]
  have e1 : ∑ i ∈ A.filter (fun i => a i ≠ b i), a i * b i =
      ∑ _i ∈ A.filter (fun i => a i ≠ b i), (-1 : ℤ) :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_filter.1 hi
      exact (sign_mul ((ha' i).1 hi'.1) ((hb' i).1 hi'.1)).2 hi'.2
  have e2 : ∑ i ∈ A.filter (fun i => ¬(a i ≠ b i)), a i * b i =
      ∑ _i ∈ A.filter (fun i => ¬(a i ≠ b i)), (1 : ℤ) :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_filter.1 hi
      exact (sign_mul ((ha' i).1 hi'.1) ((hb' i).1 hi'.1)).1 (not_not.1 hi'.2)
  rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_neg_one]
  have hc := Finset.card_filter_add_card_filter_not (s := A) (fun i => a i ≠ b i)
  have hc' : ((A.filter (fun i => a i ≠ b i)).card : ℤ) +
      ((A.filter (fun i => ¬(a i ≠ b i))).card : ℤ) = A.card := by exact_mod_cast hc
  linarith

theorem signs_ne_filter {n : ℕ} {A : Finset (Fin n)} {a b : Fin n → ℤ} (ha : a ∈ signs A)
    (hb : b ∈ signs A) (hab : a ≠ b) : 1 ≤ (A.filter (fun i => a i ≠ b i)).card := by
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h
  apply hab
  funext i
  by_cases hi : i ∈ A
  · exact not_not.1 (h hi)
  · rw [((mem_signs.1 ha) i).2 hi, ((mem_signs.1 hb) i).2 hi]

/-- Inner product of patterns on two blocks meeting in at most one point lies in `[-1,1]`. -/
theorem cross_block_dot {n : ℕ} {A B : Finset (Fin n)} {a b : Fin n → ℤ} (ha : a ∈ signs A)
    (hb : b ∈ signs B) (hAB : (A ∩ B).card ≤ 1) :
    -1 ≤ ∑ i, a i * b i ∧ ∑ i, a i * b i ≤ 1 := by
  have ha' := mem_signs.1 ha
  have hb' := mem_signs.1 hb
  rw [← Finset.sum_subset (Finset.subset_univ (A ∩ B)) (fun i _ hi => by
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with hi | hi
    · rw [(ha' i).2 hi, zero_mul]
    · rw [(hb' i).2 hi, mul_zero])]
  rcases (A ∩ B).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
  · rw [h0, Finset.sum_empty]; norm_num
  · have hs : A ∩ B = {j} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hj, fun x hx => Finset.card_le_one.1 hAB x hx j hj⟩
    rw [hs, Finset.sum_singleton]
    have hjA := (Finset.mem_inter.1 hj).1
    have hjB := (Finset.mem_inter.1 hj).2
    rcases (ha' j).1 hjA with h1 | h1 <;> rcases (hb' j).1 hjB with h2 | h2 <;>
      rw [h1, h2] <;> norm_num

theorem signs_support {n : ℕ} {A A' : Finset (Fin n)} {a : Fin n → ℤ} (ha : a ∈ signs A)
    (ha' : a ∈ signs A') : A = A' := by
  ext i
  constructor
  · intro hi
    by_contra hi'
    have h1 := ((mem_signs.1 ha) i).1 hi
    rw [((mem_signs.1 ha') i).2 hi'] at h1
    norm_num at h1
  · intro hi
    by_contra hi'
    have h1 := ((mem_signs.1 ha') i).1 hi
    rw [((mem_signs.1 ha) i).2 hi'] at h1
    norm_num at h1

/-- **Generic block construction.** Let `B` be a family of `k`-subsets of `[n]` meeting pairwise in
at most one point, and for each block a set `P A` of `±1` patterns supported on `A` whose distinct
members have inner product at most `1`. Then the normalized patterns form a `[-1,0] ∪ {1/k}`-code
of size `∑_{A ∈ B} |P A|`. -/
theorem block_code (n k : ℕ) (hk : 0 < k) (B : Finset (Finset (Fin n)))
    (hBk : ∀ A ∈ B, A.card = k) (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1)
    (P : Finset (Fin n) → Finset (Fin n → ℤ)) (hP : ∀ A ∈ B, P A ⊆ signs A)
    (hsame : ∀ A ∈ B, ∀ a ∈ P A, ∀ b ∈ P A, a ≠ b → ∑ i, a i * b i ≤ 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lob (1 / (k : ℝ))) C ∧
      C.card = ∑ A ∈ B, (P A).card := by
  classical
  set S := B.biUnion P with hS
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdisj : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → Disjoint (P A) (P A') := by
    intro A hA A' hA' hne
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact hne (signs_support (hP A hA h1) (hP A' hA' h2))
  obtain ⟨h1, h2⟩ := kVec_code (EuclideanSpace.basisFun (Fin n) ℝ) hk (Lob (1 / (k : ℝ))) S
    (fun a ha => by
      obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
      have hs := hP A hA haA
      rw [same_block_dot hs hs, hBk A hA]
      have : A.filter (fun i => a i ≠ a i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ h; exact h rfl
      rw [this, Finset.card_empty]; ring)
    (fun a ha b hb hab => by
      obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨A', hA', hbA'⟩ := Finset.mem_biUnion.1 hb
      have hm : -(k : ℤ) ≤ ∑ i, a i * b i ∧ ∑ i, a i * b i ≤ 1 := by
        by_cases hAA : A = A'
        · subst hAA
          refine ⟨?_, hsame A hA a haA b hbA' hab⟩
          rw [same_block_dot (hP A hA haA) (hP A hA hbA'), hBk A hA]
          have := Finset.card_filter_le A (fun i => a i ≠ b i)
          rw [hBk A hA] at this
          have : ((A.filter (fun i => a i ≠ b i)).card : ℤ) ≤ k := by exact_mod_cast this
          linarith
        · have hc := cross_block_dot (hP A hA haA) (hP A' hA' hbA') (hBint A hA A' hA' hAA)
          exact ⟨by linarith [hc.1, (by exact_mod_cast hk : (1 : ℤ) ≤ k)], hc.2⟩
      set m := ∑ i, a i * b i
      have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm.2
      have hm2 : -(k : ℝ) ≤ m := by exact_mod_cast hm.1
      unfold Lob
      rcases (show m ≤ 0 ∨ m = 1 by omega) with h | h
      · left
        have h' : (m : ℝ) ≤ 0 := by exact_mod_cast h
        constructor
        · rw [le_div_iff₀ hk']; linarith
        · exact div_nonpos_of_nonpos_of_nonneg h' hk'.le
      · right
        rw [h]; simp)
  refine ⟨_, h1, ?_⟩
  rw [h2, hS, Finset.card_biUnion hdisj]

/-- **Theorem 5(b), `s = 1/3`.** A family of triples meeting pairwise in at most one point gives
a `[-1,0] ∪ {1/3}`-code of size `8|B|`. -/
theorem block_code3 (n : ℕ) (B : Finset (Finset (Fin n))) (hB : ∀ A ∈ B, A.card = 3)
    (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lob (1 / 3)) C ∧ C.card = 8 * B.card := by
  obtain ⟨C, hC, hcard⟩ := block_code n 3 (by norm_num) B hB hBint signs
    (fun _ _ => subset_refl _) (fun A hA a ha b hb hab => by
      rw [same_block_dot ha hb, hB A hA]
      have := signs_ne_filter ha hb hab
      have : (1 : ℤ) ≤ (A.filter (fun i => a i ≠ b i)).card := by exact_mod_cast this
      push_cast; linarith)
  refine ⟨C, by simpa using hC, ?_⟩
  rw [hcard, Finset.sum_congr rfl fun A hA => by rw [card_signs, hB A hA], Finset.sum_const,
    smul_eq_mul]
  norm_num; ring

/-- Patterns with an even number of minus signs. -/
def esigns {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n → ℤ) :=
  (signs A).filter (fun a => ∏ i ∈ A, a i = 1)

theorem prod_signs {n : ℕ} {A : Finset (Fin n)} {a : Fin n → ℤ} (ha : a ∈ signs A) :
    ∏ i ∈ A, a i = 1 ∨ ∏ i ∈ A, a i = -1 := by
  have h : (∏ i ∈ A, a i) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i hi => by
      rcases ((mem_signs.1 ha) i).1 hi with h | h <;> rw [h] <;> norm_num
  have : (∏ i ∈ A, a i - 1) * (∏ i ∈ A, a i + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem card_esigns {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) :
    2 * (esigns A).card = 2 ^ A.card := by
  classical
  obtain ⟨i0, hi0⟩ := hA
  let φ : (Fin n → ℤ) → (Fin n → ℤ) := fun a => Function.update a i0 (-a i0)
  have hφφ : ∀ a, φ (φ a) = a := by
    intro a; funext j
    by_cases hj : j = i0
    · subst hj; simp [φ]
    · simp [φ, Function.update_apply, hj]
  have hφs : ∀ a ∈ signs A, φ a ∈ signs A := by
    intro a ha
    rw [mem_signs] at ha ⊢
    intro j
    by_cases hj : j = i0
    · subst hj
      refine ⟨fun _ => ?_, fun h => absurd hi0 h⟩
      simp only [φ, Function.update_self]
      rcases (ha j).1 hi0 with h | h <;> rw [h] <;> norm_num
    · simp only [φ, Function.update_apply, hj, if_false]
      exact ha j
  have hprod : ∀ a, ∏ i ∈ A, φ a i = -∏ i ∈ A, a i := by
    intro a
    rw [Finset.prod_update_of_mem hi0, Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase A a hi0]
    ring
  set O := (signs A).filter (fun a => ¬ ∏ i ∈ A, a i = 1)
  have hsplit : (esigns A).card + O.card = 2 ^ A.card := by
    rw [esigns, Finset.card_filter_add_card_filter_not, card_signs]
  have hbij : (esigns A).card = O.card := by
    apply Finset.card_nbij' φ φ
    · intro a ha
      rw [Finset.mem_coe, esigns, Finset.mem_filter] at ha
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hφs a ha.1, ?_⟩
      rw [hprod, ha.2]; norm_num
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, esigns, Finset.mem_filter]
      refine ⟨hφs a ha.1, ?_⟩
      rw [hprod]
      rcases prod_signs ha.1 with h | h
      · exact absurd h ha.2
      · rw [h]; norm_num
    · intro a _; exact hφφ a
    · intro a _; exact hφφ a
  omega

/-- Two even patterns on the same block differ in an even number of places. -/
theorem esigns_even {n : ℕ} {A : Finset (Fin n)} {a b : Fin n → ℤ} (ha : a ∈ esigns A)
    (hb : b ∈ esigns A) : Even (A.filter (fun i => a i ≠ b i)).card := by
  have ha' := Finset.mem_filter.1 ha
  have hb' := Finset.mem_filter.1 hb
  have h1 : ∏ i ∈ A, (a i * b i) = 1 := by rw [Finset.prod_mul_distrib, ha'.2, hb'.2]; norm_num
  have h2 : ∏ i ∈ A, (a i * b i) = (-1) ^ (A.filter (fun i => a i ≠ b i)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun i => a i ≠ b i)]
    have e1 : ∏ i ∈ A.filter (fun i => a i ≠ b i), (a i * b i) =
        ∏ _i ∈ A.filter (fun i => a i ≠ b i), (-1 : ℤ) :=
      Finset.prod_congr rfl fun i hi => by
        have hi' := Finset.mem_filter.1 hi
        exact (sign_mul (((mem_signs.1 ha'.1) i).1 hi'.1)
          (((mem_signs.1 hb'.1) i).1 hi'.1)).2 hi'.2
    have e2 : ∏ i ∈ A.filter (fun i => ¬(a i ≠ b i)), (a i * b i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hi' := Finset.mem_filter.1 hi
        exact (sign_mul (((mem_signs.1 ha'.1) i).1 hi'.1)
          (((mem_signs.1 hb'.1) i).1 hi'.1)).1 (not_not.1 hi'.2)
    rw [e1, e2, Finset.prod_const, mul_one]
  rw [h1] at h2
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 h2.symm

/-- **Theorem 5(b), `s = 1/5`.** A family of `5`-subsets meeting pairwise in at most one point,
with the `16` even sign patterns on each block, gives a `[-1,0] ∪ {1/5}`-code of size `16|B|`. -/
theorem block_code5 (n : ℕ) (B : Finset (Finset (Fin n))) (hB : ∀ A ∈ B, A.card = 5)
    (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lob (1 / 5)) C ∧
      C.card = 16 * B.card := by
  obtain ⟨C, hC, hcard⟩ := block_code n 5 (by norm_num) B hB hBint esigns
    (fun _ _ => Finset.filter_subset _ _) (fun A hA a ha b hb hab => by
      rw [same_block_dot (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb), hB A hA]
      have h1 := signs_ne_filter (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb) hab
      obtain ⟨r, hr⟩ := esigns_even ha hb
      have h2 : 2 ≤ (A.filter (fun i => a i ≠ b i)).card := by omega
      have : (2 : ℤ) ≤ (A.filter (fun i => a i ≠ b i)).card := by exact_mod_cast h2
      push_cast; linarith)
  refine ⟨C, by simpa using hC, ?_⟩
  rw [hcard, Finset.sum_congr rfl fun A hA => (show (esigns A).card = 16 by
    have h := card_esigns (A := A) (Finset.card_pos.1 (by rw [hB A hA]; norm_num))
    rw [hB A hA] at h; omega), Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Steiner count.** If every pair of distinct points of `[n]` lies in a block of a family `B`
of `k`-subsets meeting pairwise in at most one point (a Steiner system `S(2,k,n)`), then
`|B| k(k-1) = n(n-1)`. -/
theorem steiner_count (n k : ℕ) (B : Finset (Finset (Fin n))) (hBk : ∀ A ∈ B, A.card = k)
    (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1)
    (hcover : ∀ x y : Fin n, x ≠ y → ∃ A ∈ B, x ∈ A ∧ y ∈ A) :
    B.card * (k * (k - 1)) = n * (n - 1) := by
  classical
  have hU : B.biUnion Finset.offDiag = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, _, _, _, h⟩; exact h
    · intro h
      obtain ⟨A, hA, h1, h2⟩ := hcover p.1 p.2 h
      exact ⟨A, hA, h1, h2, h⟩
  have hdisj : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → Disjoint A.offDiag A'.offDiag := by
    intro A hA A' hA' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_offDiag] at hp hp'
    have : 1 < (A ∩ A').card := Finset.one_lt_card.2
      ⟨p.1, Finset.mem_inter.2 ⟨hp.1, hp'.1⟩, p.2, Finset.mem_inter.2 ⟨hp.2.1, hp'.2.1⟩, hp.2.2⟩
    have := hBint A hA A' hA' hne
    omega
  have h := congrArg Finset.card hU
  rw [Finset.card_biUnion hdisj, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Finset.sum_congr rfl fun A hA => by rw [Finset.offDiag_card, hBk A hA],
    Finset.sum_const, smul_eq_mul] at h
  rw [Nat.mul_sub_one, Nat.mul_sub_one, h]

/-- **Theorem 5(b), with Steiner systems.** If an `S(2,3,n)` exists then
`N(n; [-1,0] ∪ {1/3}) ≥ (4/3) n(n-1)`; if an `S(2,5,n)` exists then
`N(n; [-1,0] ∪ {1/5}) ≥ (4/5) n(n-1)`. In both cases `|C| = 4s·n(n-1)`. -/
theorem steiner_code3 (n : ℕ) (B : Finset (Finset (Fin n))) (hB : ∀ A ∈ B, A.card = 3)
    (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1)
    (hcover : ∀ x y : Fin n, x ≠ y → ∃ A ∈ B, x ∈ A ∧ y ∈ A) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lob (1 / 3)) C ∧
      3 * C.card = 4 * (n * (n - 1)) := by
  obtain ⟨C, hC, hc⟩ := block_code3 n B hB hBint
  have h := steiner_count n 3 B hB hBint hcover
  exact ⟨C, hC, by rw [hc, ← h]; ring⟩

theorem steiner_code5 (n : ℕ) (B : Finset (Finset (Fin n))) (hB : ∀ A ∈ B, A.card = 5)
    (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1)
    (hcover : ∀ x y : Fin n, x ≠ y → ∃ A ∈ B, x ∈ A ∧ y ∈ A) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lob (1 / 5)) C ∧
      5 * C.card = 4 * (n * (n - 1)) := by
  obtain ⟨C, hC, hc⟩ := block_code5 n B hB hBint
  have h := steiner_count n 5 B hB hBint hcover
  exact ⟨C, hC, by rw [hc, ← h]; ring⟩

/-- **Theorem 5(b), plain blocks.** For `k ≥ 1`, a family of `k`-subsets of `[n]` meeting pairwise
in at most one point gives a `[-1,0] ∪ {1/k}`-code of size `|B|` (normalized indicator vectors). -/
theorem block_code_plain (n k : ℕ) (hk : 0 < k) (B : Finset (Finset (Fin n)))
    (hBk : ∀ A ∈ B, A.card = k) (hBint : ∀ A ∈ B, ∀ A' ∈ B, A ≠ A' → (A ∩ A').card ≤ 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Lob (1 / (k : ℝ))) C ∧
      C.card = B.card := by
  obtain ⟨C, hC, hc⟩ := block_code n k hk B hBk hBint (fun A => {ind A})
    (fun A _ => by
      rw [Finset.singleton_subset_iff, mem_signs]
      intro i
      constructor
      · intro hi; left; simp [ind, hi]
      · intro hi; simp [ind, hi])
    (fun A _ a ha b hb hab => by
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab)
  refine ⟨C, hC, ?_⟩
  rw [hc, Finset.sum_congr rfl fun A _ => Finset.card_singleton (ind A), Finset.sum_const,
    smul_eq_mul, mul_one]

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
