import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Prior
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Degree2Cover
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearIdentities
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearMinimax

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 4.2: Closed-Form Nonlinear Adaptive Threshold on `(0, 1/4]` (Theorem 2) -/

/-! #### Part 1: Conditional moment closeness on `A_+` and `A_-` -/

lemma cond_slice_nonempty_and_moments {k n : ℕ}
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 48)
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ η) :
    let Ap := A.filter fun x => x i = false
    let Am := A.filter fun x => x i = true
    Ap.Nonempty ∧ Am.Nonempty ∧
    (∀ f : (Fin k → Bool) → ℝ, (∀ x ∈ A, |f x| ≤ 1) →
      |(∑ x ∈ A, bitSign (x i) * f x) / (A.card : ℝ)| ≤ η →
      |(∑ x ∈ Ap, f x) / (Ap.card : ℝ) - (∑ x ∈ A, f x) / (A.card : ℝ)| ≤ 3 * η ∧
      |(∑ x ∈ Am, f x) / (Am.card : ℝ) - (∑ x ∈ A, f x) / (A.card : ℝ)| ≤ 3 * η ∧
      |(∑ x ∈ Ap, f x) / (Ap.card : ℝ) - (∑ x ∈ Am, f x) / (Am.card : ℝ)| ≤ 4 * (2 * η)) := by
  intro Ap Am
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hpart : A = Ap ∪ Am := by
    ext x; simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
  have hdisj : Disjoint Ap Am := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have hcard_sum : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
    have : Ap.card + Am.card = A.card := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
    exact_mod_cast this
  set μZ : ℝ := (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)
  have hcard_diff : (Ap.card : ℝ) - (Am.card : ℝ) = μZ * (A.card : ℝ) := by
    have hsumZ : ∑ x ∈ A, bitSign (x i) = (Ap.card : ℝ) - (Am.card : ℝ) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      have hp : ∑ x ∈ Ap, bitSign (x i) = (Ap.card : ℝ) := by
        have hc : ∀ x ∈ Ap, bitSign (x i) = 1 := fun x hx => by rw [(Finset.mem_filter.mp hx).2, bitSign_false]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hm : ∑ x ∈ Am, bitSign (x i) = -(Am.card : ℝ) := by
        have hc : ∀ x ∈ Am, bitSign (x i) = -1 := fun x hx => by rw [(Finset.mem_filter.mp hx).2, bitSign_true]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hp, hm]; ring
    simp only [μZ, hsumZ, div_mul_cancel₀ _ hcard.ne']
  have hp_card : (Ap.card : ℝ) = (1 + μZ) / 2 * (A.card : ℝ) := by linarith
  have hm_card : (Am.card : ℝ) = (1 - μZ) / 2 * (A.card : ℝ) := by linarith
  have h1p : 1 / 2 ≤ 1 + μZ := by linarith [(abs_le.mp hZ).1]
  have h1m : 1 / 2 ≤ 1 - μZ := by linarith [(abs_le.mp hZ).2]
  have hAp_pos : (0 : ℝ) < (Ap.card : ℝ) := by nlinarith
  have hAm_pos : (0 : ℝ) < (Am.card : ℝ) := by nlinarith
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hAp_pos),
          Finset.card_pos.mp (by exact_mod_cast hAm_pos), ?_⟩
  intro f hf_le1 hfZ
  set mf := (∑ x ∈ A, f x) / (A.card : ℝ)
  set mfp := (∑ x ∈ Ap, f x) / (Ap.card : ℝ)
  set mfm := (∑ x ∈ Am, f x) / (Am.card : ℝ)
  have hmf_le1 : |mf| ≤ 1 := by
    simp only [mf, abs_div, abs_of_pos hcard, div_le_one hcard]
    calc |∑ x ∈ A, f x| ≤ ∑ x ∈ A, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum hf_le1
      _ = (A.card : ℝ) := by simp
  have hsum_f : (Ap.card : ℝ) * mfp + (Am.card : ℝ) * mfm = (A.card : ℝ) * mf := by
    simp only [mfp, mfm, mf, mul_div_cancel₀ _ hAp_pos.ne', mul_div_cancel₀ _ hAm_pos.ne',
      mul_div_cancel₀ _ hcard.ne']
    conv_rhs => rw [hpart]
    exact (Finset.sum_union hdisj).symm
  have hdiff_f : (Ap.card : ℝ) * mfp - (Am.card : ℝ) * mfm = ∑ x ∈ A, bitSign (x i) * f x := by
    simp only [mfp, mfm, mul_div_cancel₀ _ hAp_pos.ne', mul_div_cancel₀ _ hAm_pos.ne']
    conv_rhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hp : ∑ x ∈ Ap, bitSign (x i) * f x = ∑ x ∈ Ap, f x :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2, bitSign_false, one_mul]
    have hm : ∑ x ∈ Am, bitSign (x i) * f x = -∑ x ∈ Am, f x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2, bitSign_true]; ring
    rw [hp, hm]; ring
  set cf := (∑ x ∈ A, bitSign (x i) * f x) / (A.card : ℝ)
  have hcf_abs : |cf| ≤ η := hfZ
  have hlin1 : (1 + μZ) / 2 * mfp + (1 - μZ) / 2 * mfm = mf := by
    apply mul_left_cancel₀ hcard.ne'
    have hmul : (A.card : ℝ) * ((1 + μZ) / 2 * mfp + (1 - μZ) / 2 * mfm) =
        ((1 + μZ) / 2 * (A.card : ℝ)) * mfp + ((1 - μZ) / 2 * (A.card : ℝ)) * mfm := by ring
    rw [hmul, ← hp_card, ← hm_card, hsum_f]
  have hlin2 : (1 + μZ) / 2 * mfp - (1 - μZ) / 2 * mfm = cf := by
    apply mul_left_cancel₀ hcard.ne'
    have h1 : (A.card : ℝ) * cf = ∑ x ∈ A, bitSign (x i) * f x := mul_div_cancel₀ _ hcard.ne'
    have hmul : (A.card : ℝ) * ((1 + μZ) / 2 * mfp - (1 - μZ) / 2 * mfm) =
        ((1 + μZ) / 2 * (A.card : ℝ)) * mfp - ((1 - μZ) / 2 * (A.card : ℝ)) * mfm := by ring
    rw [hmul, ← hp_card, ← hm_card, hdiff_f, h1]
  -- Solve: (1 + μZ) (mfp - mf) = cf - μZ * mf, and (1 - μZ) (mfm - mf) = -(cf - μZ * mf)
  have h1p_eq : (1 + μZ) * (mfp - mf) = cf - μZ * mf := by linarith
  have h1m_eq : (1 - μZ) * (mfm - mf) = -(cf - μZ * mf) := by linarith
  have hnum_le : |cf - μZ * mf| ≤ 2 * η := by
    calc |cf - μZ * mf| ≤ |cf| + |μZ * mf| := abs_sub _ _
      _ = |cf| + |μZ| * |mf| := by rw [abs_mul]
      _ ≤ η + η * 1 := by gcongr
      _ = 2 * η := by ring
  have h1p_ge : 2 / 3 ≤ 1 + μZ := by linarith [(abs_le.mp hZ).1]
  have h1m_ge : 2 / 3 ≤ 1 - μZ := by linarith [(abs_le.mp hZ).2]
  have hbp : |mfp - mf| ≤ 3 * η := by
    have hmul : (1 + μZ) * |mfp - mf| = |cf - μZ * mf| := by
      rw [← abs_of_pos (by linarith : 0 < 1 + μZ), ← abs_mul, h1p_eq]
    nlinarith [abs_nonneg (mfp - mf)]
  have hbm : |mfm - mf| ≤ 3 * η := by
    have hmul : (1 - μZ) * |mfm - mf| = |cf - μZ * mf| := by
      rw [← abs_of_pos (by linarith : 0 < 1 - μZ), ← abs_mul, h1m_eq, abs_neg]
    nlinarith [abs_nonneg (mfm - mf)]
  have hbpm : |mfp - mfm| ≤ 4 * (2 * η) := by
    have htri : |mfp - mfm| ≤ |mfp - mf| + |mfm - mf| := by
      have : mfp - mfm = (mfp - mf) - (mfm - mf) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  exact ⟨hbp, hbm, hbpm⟩

/-! #### Part 2: Finite-sum `M`-auxiliary unanimous opposite-target adversary (`M ∈ {1, 2, 3}`) -/

/-- Flip probability `p_j(x, aux)` at coordinate `j` under `M`-auxiliary unanimous opposite-target
    flipping at rate `2^M * a` on `S^c` (and `0` on `S`, where `S` is overwritten to `false`). -/
noncomputable def unanFlipProb {k n M : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (S : Finset (Fin n)) (a : ℝ) (x : Fin k → Bool) (aux : Fin M → (Fin k → Bool)) (j : Fin n) : ℝ :=
  if j ∈ S then 0
  else if ∀ r : Fin M, F (aux r) j ≠ F x j then (2 : ℝ) ^ M * a else 0

/-- Product Bernoulli weight on `B : Fin n → Bool` given flip probabilities `p : Fin n → ℝ`. -/
def flipWeight {n : ℕ} (p : Fin n → ℝ) (B : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if B j then p j else 1 - p j

lemma flipWeight_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (B : Fin n → Bool) :
    0 ≤ flipWeight p B :=
  Finset.prod_nonneg fun j _ => by cases B j <;> simp <;> linarith [hp j]

lemma sum_flipWeight_mul_prod {n : ℕ} (p : Fin n → ℝ) (T : Finset (Fin n)) (g : Fin n → Bool → ℝ) :
    ∑ B : Fin n → Bool, flipWeight p B * (∏ j ∈ T, g j (B j)) =
    ∏ j ∈ T, (p j * g j true + (1 - p j) * g j false) := by
  let h : Fin n → Bool → ℝ := fun j b =>
    (if b then p j else 1 - p j) * (if j ∈ T then g j b else 1)
  have hrew : ∀ B : Fin n → Bool, flipWeight p B * (∏ j ∈ T, g j (B j)) = ∏ j : Fin n, h j (B j) := by
    intro B; unfold flipWeight; rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · exact Finset.prod_congr rfl fun j hj => by simp [hj]
    · intro j _ hj; simp [hj]
  simp_rw [hrew]; rw [← Fintype.prod_sum, ← Finset.prod_subset (Finset.subset_univ T)]
  · exact Finset.prod_congr rfl fun j hj => by rw [Fintype.sum_bool]; simp [h, hj]
  · intro j _ hj; rw [Fintype.sum_bool]; simp [h, hj]

lemma sum_flipWeight {n : ℕ} (p : Fin n → ℝ) : ∑ B : Fin n → Bool, flipWeight p B = 1 := by
  simpa using sum_flipWeight_mul_prod p ∅ (fun _ _ => 1)

/-- Corrupted word `Y(x, B)` overwriting `S` to `false` and flipping `j ∉ S` by `B j`. -/
def unanCorruptWord {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (S : Finset (Fin n)) (x : Fin k → Bool) (B : Fin n → Bool) (j : Fin n) : Bool :=
  if j ∈ S then false else xor (F x j) (B j)

/-- Helper: Walsh expansion of `P0 ± (t/8) ∏ bitSign` equals `tripleCondDist`. -/
lemma ideal_dist_eq_tripleCondDist (P0 : (Fin 3 → Bool) → ℝ) (hP0_sum : ∑ y : Fin 3 → Bool, P0 y = 1)
    (t : ℝ) (z : Bool) (y : Fin 3 → Bool) :
    let m0 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0)
    let m1 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 1)
    let m2 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 2)
    let m01 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0) * bitSign (x 1)
    let m02 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0) * bitSign (x 2)
    let m12 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 1) * bitSign (x 2)
    let m012 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)
    P0 y + bitSign z * (t / 8) * ∏ r : Fin 3, bitSign (y r) =
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z y := by
  intro m0 m1 m2 m01 m02 m12 m012
  unfold tripleCondDist
  have hsum : P0 ![false, false, false] + P0 ![false, false, true] +
      P0 ![false, true, false] + P0 ![false, true, true] +
      P0 ![true, false, false] + P0 ![true, false, true] +
      P0 ![true, true, false] + P0 ![true, true, true] = 1 := by
    rw [← sum_fin3_bool]; exact hP0_sum
  have hm0 : m0 = P0 ![false, false, false] + P0 ![false, false, true] +
      P0 ![false, true, false] + P0 ![false, true, true] -
      P0 ![true, false, false] - P0 ![true, false, true] -
      P0 ![true, true, false] - P0 ![true, true, true] := by
    simp only [m0]; rw [sum_fin3_bool]; simp [bitSign]; ring
  have hm1 : m1 = P0 ![false, false, false] + P0 ![false, false, true] -
      P0 ![false, true, false] - P0 ![false, true, true] +
      P0 ![true, false, false] + P0 ![true, false, true] -
      P0 ![true, true, false] - P0 ![true, true, true] := by
    simp only [m1]; rw [sum_fin3_bool]; simp [bitSign]; ring
  have hm2 : m2 = P0 ![false, false, false] - P0 ![false, false, true] +
      P0 ![false, true, false] - P0 ![false, true, true] +
      P0 ![true, false, false] - P0 ![true, false, true] +
      P0 ![true, true, false] - P0 ![true, true, true] := by
    simp only [m2]; rw [sum_fin3_bool]; simp [bitSign]; ring
  have hm01 : m01 = P0 ![false, false, false] + P0 ![false, false, true] -
      P0 ![false, true, false] - P0 ![false, true, true] -
      P0 ![true, false, false] - P0 ![true, false, true] +
      P0 ![true, true, false] + P0 ![true, true, true] := by
    simp only [m01]; rw [sum_fin3_bool]; simp [bitSign]; ring
  have hm02 : m02 = P0 ![false, false, false] - P0 ![false, false, true] +
      P0 ![false, true, false] - P0 ![false, true, true] -
      P0 ![true, false, false] + P0 ![true, false, true] -
      P0 ![true, true, false] + P0 ![true, true, true] := by
    simp only [m02]; rw [sum_fin3_bool]; simp [bitSign]; ring
  have hm12 : m12 = P0 ![false, false, false] - P0 ![false, false, true] -
      P0 ![false, true, false] + P0 ![false, true, true] +
      P0 ![true, false, false] - P0 ![true, false, true] -
      P0 ![true, true, false] + P0 ![true, true, true] := by
    simp only [m12]; rw [sum_fin3_bool]; simp [bitSign]; ring
  have hm012 : m012 = P0 ![false, false, false] - P0 ![false, false, true] -
      P0 ![false, true, false] + P0 ![false, true, true] -
      P0 ![true, false, false] + P0 ![true, false, true] +
      P0 ![true, true, false] - P0 ![true, true, true] := by
    simp only [m012]; rw [sum_fin3_bool]; simp [bitSign]; ring
  rw [hm0, hm1, hm2, hm01, hm02, hm12, hm012, Fin.prod_univ_three]
  have hy : y = ![y 0, y 1, y 2] := by ext r; fin_cases r <;> rfl
  conv_lhs => rw [hy]
  rw [sum_fin3_bool] at hP0_sum
  cases z <;> cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> simp [bitSign, h0, h1, h2] <;> linarith

/-- Helper: the `(M+1)`-fold product-law correlation of an idealized triple `(P0, t)`
    equals `unanimousTripleCorr M a m0 ... m012 t T`. -/
lemma ideal_triple_corr_eq (M : ℕ) (a : ℝ) (P0 : (Fin 3 → Bool) → ℝ)
    (hP0_sum : ∑ y : Fin 3 → Bool, P0 y = 1) (t : ℝ) (T : Finset (Fin 3)) :
    let m0 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0)
    let m1 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 1)
    let m2 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 2)
    let m01 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0) * bitSign (x 1)
    let m02 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0) * bitSign (x 2)
    let m12 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 1) * bitSign (x 2)
    let m012 := ∑ x : Fin 3 → Bool, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)
    (1 / 2 : ℝ) * ∑ y0 : Fin 3 → Bool, ∑ aux : Fin M → (Fin 3 → Bool),
      ((P0 y0 + (t / 8) * ∏ r : Fin 3, bitSign (y0 r)) *
        (∏ m : Fin M, (P0 (aux m) - (t / 8) * ∏ r : Fin 3, bitSign (aux m r))) -
       (P0 y0 - (t / 8) * ∏ r : Fin 3, bitSign (y0 r)) *
        (∏ m : Fin M, (P0 (aux m) + (t / 8) * ∏ r : Fin 3, bitSign (aux m r)))) *
      (∏ r ∈ T, bitSign (y0 r) *
        (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))) =
    unanimousTripleCorr M a m0 m1 m2 m01 m02 m12 m012 t T := by
  intro m0 m1 m2 m01 m02 m12 m012
  have hdist_f : ∀ y, P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r) =
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false y := fun y => by
    have h := ideal_dist_eq_tripleCondDist P0 hP0_sum t false y
    simp only [bitSign_false, one_mul] at h; exact h
  have hdist_t : ∀ y, P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r) =
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true y := fun y => by
    have h := ideal_dist_eq_tripleCondDist P0 hP0_sum t true y
    simp only [bitSign_true, neg_one_mul] at h; linarith
  have hprod_aux : ∀ (y0 : Fin 3 → Bool) (z' : Bool),
      ∑ aux : Fin M → (Fin 3 → Bool),
        (∏ m : Fin M, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z' (aux m)) *
        (∏ r ∈ T, (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))) =
      ∑ U ∈ T.powerset, (-2 * a) ^ U.card *
        (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U y0 z') ^ M := by
    intro y0 z'
    have h1 : ∀ aux : Fin M → (Fin 3 → Bool),
        ∏ r ∈ T, (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0)) =
        ∑ U ∈ T.powerset, (-2 * a) ^ U.card *
          ∏ m : Fin M, ∏ r ∈ U, (1 - bitSign (y0 r) * bitSign (aux m r)) := by
      intro aux
      have hterm : ∀ r : Fin 3,
          1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0) =
          (-2 * a) * (∏ m : Fin M, (1 - bitSign (y0 r) * bitSign (aux m r))) + 1 := by
        intro r
        by_cases hall : ∀ m : Fin M, aux m r ≠ y0 r
        · rw [if_pos hall]
          have h2 : ∀ m : Fin M, 1 - bitSign (y0 r) * bitSign (aux m r) = 2 := fun m => by
            have hne := hall m
            cases h1 : y0 r <;> cases h2 : aux m r <;> rw [h1, h2] at hne <;> simp [bitSign] at hne ⊢ <;> norm_num
          rw [Finset.prod_congr rfl (fun m _ => h2 m), Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
        · rw [if_neg hall]; push Not at hall; rcases hall with ⟨m0, hm0⟩
          have h0 : ∏ m : Fin M, (1 - bitSign (y0 r) * bitSign (aux m r)) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ m0)
            rw [hm0]; cases y0 r <;> simp [bitSign]
          rw [h0]; ring
      simp_rw [hterm]
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl; intro U _
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_comm]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro U _
    have hfactor : ∀ aux : Fin M → (Fin 3 → Bool),
        (∏ m : Fin M, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z' (aux m)) *
          ((-2 * a) ^ U.card * ∏ m : Fin M, ∏ r ∈ U, (1 - bitSign (y0 r) * bitSign (aux m r))) =
        (-2 * a) ^ U.card *
          ∏ m : Fin M, (tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z' (aux m) *
            ∏ r ∈ U, (1 - bitSign (y0 r) * bitSign (aux m r))) := by
      intro aux; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun (_ : Fin M) (y : Fin 3 → Bool) =>
        tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z' y * ∏ r ∈ U, (1 - bitSign (y0 r) * bitSign (y r))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  unfold unanimousTripleCorr
  rw [Fintype.sum_bool]
  simp only [bitSign_true, bitSign_false, one_mul, neg_one_mul, Bool.not_true, Bool.not_false]
  rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro y0 _
  simp_rw [hdist_f, hdist_t, Finset.prod_mul_distrib]
  have hsplit : ∑ aux : Fin M → (Fin 3 → Bool),
      (tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false y0 *
          (∏ m : Fin M, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true (aux m)) -
       tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true y0 *
          (∏ m : Fin M, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false (aux m))) *
      ((∏ r ∈ T, bitSign (y0 r)) *
        ∏ r ∈ T, (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))) =
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false y0 * (∏ r ∈ T, bitSign (y0 r)) *
        (∑ aux : Fin M → (Fin 3 → Bool),
          (∏ m : Fin M, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true (aux m)) *
          ∏ r ∈ T, (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))) -
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true y0 * (∏ r ∈ T, bitSign (y0 r)) *
        (∑ aux : Fin M → (Fin 3 → Bool),
          (∏ m : Fin M, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false (aux m)) *
          ∏ r ∈ T, (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro aux _; ring
  rw [hsplit, hprod_aux y0 true, hprod_aux y0 false]

/-- Helper: every valid idealized triple `(P0, t)` satisfies `|t| ≤ 1` and admits a probability
    distribution `q` on `Fin 3 → Bool` with `m_U = (1 - |t|) E_q[x_U]` for every nonempty `U`. -/
lemma ideal_triple_to_q (P0 : (Fin 3 → Bool) → ℝ) (t : ℝ)
    (hPbar_pos : ∀ y, 0 ≤ P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r))
    (hPbar_neg : ∀ y, 0 ≤ P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r))
    (hP0_sum : ∑ y : Fin 3 → Bool, P0 y = 1) :
    |t| ≤ 1 ∧ ∃ q : (Fin 3 → Bool) → ℝ, (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∑ x, P0 x * bitSign (x 0) = (1 - |t|) * ∑ x, q x * bitSign (x 0)) ∧
      (∑ x, P0 x * bitSign (x 1) = (1 - |t|) * ∑ x, q x * bitSign (x 1)) ∧
      (∑ x, P0 x * bitSign (x 2) = (1 - |t|) * ∑ x, q x * bitSign (x 2)) ∧
      (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) = (1 - |t|) * ∑ x, q x * bitSign (x 0) * bitSign (x 1)) ∧
      (∑ x, P0 x * bitSign (x 0) * bitSign (x 2) = (1 - |t|) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ∧
      (∑ x, P0 x * bitSign (x 1) * bitSign (x 2) = (1 - |t|) * ∑ x, q x * bitSign (x 1) * bitSign (x 2)) ∧
      (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2) =
        (1 - |t|) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) := by
  have hP0_ge : ∀ y : Fin 3 → Bool, |t| / 8 ≤ P0 y := by
    intro y
    have hp := hPbar_pos y
    have hm := hPbar_neg y
    have hs : ∏ r : Fin 3, bitSign (y r) = 1 ∨ ∏ r : Fin 3, bitSign (y r) = -1 := by
      rw [Fin.prod_univ_three]
      cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [bitSign]
    rcases hs with hs | hs <;> rw [hs] at hp hm
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8), abs_le]; constructor <;> linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8), abs_le]; constructor <;> linarith
  have ht_le1 : |t| ≤ 1 := by
    have hsum_ge : ∑ _y : Fin 3 → Bool, |t| / 8 ≤ ∑ y : Fin 3 → Bool, P0 y :=
      Finset.sum_le_sum fun y _ => hP0_ge y
    rw [hP0_sum, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool] at hsum_ge
    simp at hsum_ge; linarith
  refine ⟨ht_le1, ?_⟩
  by_cases h1 : |t| = 1
  · -- When |t| = 1, P0 y ≥ 1/8 for all y and ∑ P0 = 1 force P0 y = 1/8 for all y!
    have hP0_eq : ∀ y : Fin 3 → Bool, P0 y = 1 / 8 := by
      intro y
      by_contra hne
      have hgt : 1 / 8 < P0 y := lt_of_le_of_ne (by linarith [hP0_ge y]) (Ne.symm hne)
      have hsum_gt : ∑ _x : Fin 3 → Bool, (1 / 8 : ℝ) < ∑ x : Fin 3 → Bool, P0 x :=
        Finset.sum_lt_sum (fun x _ => by linarith [hP0_ge x]) ⟨y, Finset.mem_univ y, hgt⟩
      rw [hP0_sum, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool] at hsum_gt
      simp at hsum_gt
    refine ⟨fun _ => 1 / 8, fun _ => by norm_num, by rw [sum_fin3_bool]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [h1, sub_self, zero_mul, sum_fin3_bool]; simp [hP0_eq, bitSign])
  · have hpos : 0 < 1 - |t| := sub_pos.mpr (lt_of_le_of_ne ht_le1 h1)
    let q : (Fin 3 → Bool) → ℝ := fun y => (P0 y - |t| / 8) / (1 - |t|)
    have hq_nn : ∀ y, 0 ≤ q y := fun y => div_nonneg (sub_nonneg.mpr (hP0_ge y)) hpos.le
    have hq_sum : ∑ y : Fin 3 → Bool, q y = 1 := by
      simp only [q, ← Finset.sum_div, Finset.sum_sub_distrib, hP0_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpos.ne']; ring
    have hmom_eq : ∀ (f : (Fin 3 → Bool) → ℝ), (∑ x : Fin 3 → Bool, f x = 0) →
        ∑ x : Fin 3 → Bool, P0 x * f x = (1 - |t|) * ∑ x : Fin 3 → Bool, q x * f x := by
      intro f hf0
      simp only [q, Finset.mul_sum]
      have hterm : ∀ x, (1 - |t|) * ((P0 x - |t| / 8) / (1 - |t|) * f x) = P0 x * f x - (|t| / 8) * f x := by
        intro x; field_simp [hpos.ne']
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hf0, mul_zero, sub_zero]
    refine ⟨q, hq_nn, hq_sum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmom_eq (fun x => bitSign (x 0)) (by rw [sum_fin3_bool]; simp [bitSign])
    · exact hmom_eq (fun x => bitSign (x 1)) (by rw [sum_fin3_bool]; simp [bitSign])
    · exact hmom_eq (fun x => bitSign (x 2)) (by rw [sum_fin3_bool]; simp [bitSign])
    · simpa [mul_assoc] using hmom_eq (fun x => bitSign (x 0) * bitSign (x 1)) (by rw [sum_fin3_bool]; simp [bitSign])
    · simpa [mul_assoc] using hmom_eq (fun x => bitSign (x 0) * bitSign (x 2)) (by rw [sum_fin3_bool]; simp [bitSign])
    · simpa [mul_assoc] using hmom_eq (fun x => bitSign (x 1) * bitSign (x 2)) (by rw [sum_fin3_bool]; simp [bitSign])
    · simpa [mul_assoc] using hmom_eq (fun x => bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) (by rw [sum_fin3_bool]; simp [bitSign])

/-- Expectation operator for the `M`-auxiliary unanimous opposite-target adversary `C_M(a)`. -/
noncomputable def unanExpOver {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (i : Fin k) (S : Finset (Fin n)) (M : ℕ) (a : ℝ)
    (g : (Fin k → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  let Ap := A.filter fun x => x i = false
  let Am := A.filter fun x => x i = true
  let Aopp (x : Fin k → Bool) : Finset (Fin k → Bool) := if x i then Ap else Am
  (∑ x ∈ A,
    (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
      ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * g x B) /
    ((Aopp x).card : ℝ) ^ M) / (A.card : ℝ)

set_option maxHeartbeats 4000000 in
/-- Marginal flip rate, variance, Chebyshev overflow bound, and triple-correlation idealization
    for a single `M`-auxiliary unanimous opposite-target adversary `C_M(a)` (`M ∈ {1, 2, 3}`). -/
lemma unanimous_adversary_bounds {k n M : ℕ} (hn : 1 ≤ n)
    (hM1 : 1 ≤ M) (hM3 : M ≤ 3)
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) (S : Finset (Fin n))
    {a γ η χ : ℝ} (ha0 : 0 < a) (haM : (2 : ℝ) ^ M * a ≤ 1)
    (hγ0 : 0 < γ) (hη0 : 0 < η) (hη_le : η ≤ 1 / 48) (h6η : 6 * η ≤ γ / 4)
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ η)
    (hno_corr : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
      |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)| ≤ η)
    (hcov_avg : (∑ j : Fin n, ∑ l : Fin n, |covMat (fun x j => bitSign (F x j)) A j l|) / (n : ℝ) ^ 2 ≤ χ) :
    let Ap := A.filter fun x => x i = false
    let Am := A.filter fun x => x i = true
    let Aopp (x : Fin k → Bool) : Finset (Fin k → Bool) := if x i then Ap else Am
    -- (1) Overflow probability bound: P(∑_{j ∉ S} B_j > (a + γ/2) n) ≤ (4/n + 16 χ + 144 η + 576 η^2) / γ^2
    unanExpOver F A i S M a (fun _ B =>
      if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0 then 1 else 0) ≤
      (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 ∧
    -- (2) For any nonempty T ⊆ S^c with |T| ≤ 2, |E[Z Y_T]| ≤ 300 η
    (∀ T : Finset (Fin n), 1 ≤ T.card → T.card ≤ 2 → Disjoint T S →
      |unanExpOver F A i S M a (fun x B => bitSign (x i) * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j))| ≤ 300 * η) ∧
    -- (3) For any distinct triple j0, j1, j2 ∉ S and any idealized (P0, t) within TV ≤ 36 η of (Ppos, Pneg),
    --     |E[Z Y_J] - unanimousTripleCorr M a m0 ... m012 t univ| ≤ 300 η
    (∀ j0 j1 j2 : Fin n, j0 ∉ S → j1 ∉ S → j2 ∉ S → j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
      let Ppos : (Fin 3 → Bool) → ℝ := fun y =>
        ((Ap.filter fun x => ∀ r : Fin 3, F x (![j0, j1, j2] r) = y r).card : ℝ) / (Ap.card : ℝ)
      let Pneg : (Fin 3 → Bool) → ℝ := fun y =>
        ((Am.filter fun x => ∀ r : Fin 3, F x (![j0, j1, j2] r) = y r).card : ℝ) / (Am.card : ℝ)
      (∃ (P0 : (Fin 3 → Bool) → ℝ) (t : ℝ),
        (∀ y, 0 ≤ P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r)) ∧
        (∀ y, 0 ≤ P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r)) ∧
        (∑ y : Fin 3 → Bool, P0 y = 1) ∧
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Ppos y - (P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η ∧
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Pneg y - (P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η) ∧
      (∀ (P0 : (Fin 3 → Bool) → ℝ) (t : ℝ),
        (∀ y, 0 ≤ P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r)) →
        (∀ y, 0 ≤ P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r)) →
        (∑ y : Fin 3 → Bool, P0 y = 1) →
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Ppos y - (P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η →
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Pneg y - (P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η →
        |unanExpOver F A i S M a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
            bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2)) -
          unanimousTripleCorr M a
            (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
            (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
            (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
            (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ| ≤ 300 * η)) := by
  classical
  intro Ap Am Aopp
  let expOver (g : (Fin k → Bool) → (Fin n → Bool) → ℝ) : ℝ := unanExpOver F A i S M a g
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hAp_ne, hAm_ne, hmom⟩ := cond_slice_nonempty_and_moments F A hA i hη0 hη_le hZ
  have hAp_pos : (0 : ℝ) < (Ap.card : ℝ) := Nat.cast_pos.mpr hAp_ne.card_pos
  have hAm_pos : (0 : ℝ) < (Am.card : ℝ) := Nat.cast_pos.mpr hAm_ne.card_pos
  have hAopp_pos : ∀ x : Fin k → Bool, (0 : ℝ) < ((Aopp x).card : ℝ) := by
    intro x; simp only [Aopp]; cases x i <;> [exact hAm_pos; exact hAp_pos]
  have hp_bds : ∀ (x : Fin k → Bool) (aux : Fin M → (Fin k → Bool)) (j : Fin n),
      0 ≤ unanFlipProb F S a x aux j ∧ unanFlipProb F S a x aux j ≤ 1 := by
    intro x aux j; unfold unanFlipProb; split_ifs
    · exact ⟨le_refl 0, by norm_num⟩
    · exact ⟨by positivity, haM⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hpart : A = Ap ∪ Am := by
    ext x; simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
  have hdisj : Disjoint Ap Am := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  -- Helper: average of ∏_r h(aux r) over aux ∈ Aopp^M equals ((∑ y ∈ Aopp, h y) / |Aopp|)^M
  have hpi_prod : ∀ (D : Finset (Fin k → Bool)) (h : (Fin k → Bool) → ℝ),
      ∑ aux ∈ Fintype.piFinset (fun _ : Fin M => D), ∏ r : Fin M, h (aux r) =
      (∑ y ∈ D, h y) ^ M := by
    intro D h
    have hgen : ∀ (m : ℕ), ∑ aux ∈ Fintype.piFinset (fun _ : Fin m => D), ∏ r : Fin m, h (aux r) =
        (∑ y ∈ D, h y) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        let e : ((Fin k → Bool) × (Fin m → (Fin k → Bool))) ≃ (Fin (m + 1) → (Fin k → Bool)) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun f => (f 0, fun j => f j.succ)
            left_inv := fun ⟨_, _⟩ => by ext <;> simp
            right_inv := fun f => by ext r; refine Fin.cases ?_ ?_ r <;> simp }
        have hsum_eq : ∑ aux ∈ Fintype.piFinset (fun _ : Fin (m + 1) => D), ∏ r : Fin (m + 1), h (aux r) =
            ∑ p ∈ D ×ˢ Fintype.piFinset (fun _ : Fin m => D), h p.1 * ∏ r : Fin m, h (p.2 r) := by
          symm
          apply Finset.sum_bij (fun p _ => e p)
          · intro p hp
            rw [Finset.mem_product] at hp
            rw [Fintype.mem_piFinset] at hp ⊢
            intro r
            refine Fin.cases ?_ ?_ r
            · simpa [e] using hp.1
            · intro j; simpa [e] using hp.2 j
          · intro _ _ _ _ h; exact e.injective h
          · intro aux haux
            rw [Fintype.mem_piFinset] at haux
            refine ⟨e.symm aux, ?_, e.apply_symm_apply aux⟩
            rw [Finset.mem_product, Fintype.mem_piFinset]
            exact ⟨by simpa [e] using haux 0, fun j => by simpa [e] using haux j.succ⟩
          · intro p _
            rw [Fin.prod_univ_succ]; simp [e]
        rw [hsum_eq, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ih, pow_succ, mul_comm]
    exact hgen M
  -- Helper: conditional moments μ_j(z) = E_{A_z}[F_j] and C_{jl}(z) = Cov_{A_z}(F_j, F_l)
  let μ1 (D : Finset (Fin k → Bool)) (j : Fin n) : ℝ := (∑ x ∈ D, bitSign (F x j)) / (D.card : ℝ)
  let μ2 (D : Finset (Fin k → Bool)) (j l : Fin n) : ℝ :=
    (∑ x ∈ D, bitSign (F x j) * bitSign (F x l)) / (D.card : ℝ)
  let covD (D : Finset (Fin k → Bool)) (j l : Fin n) : ℝ := μ2 D j l - μ1 D j * μ1 D l
  have hμ1_le1 : ∀ (D : Finset (Fin k → Bool)), D.Nonempty → ∀ j, |μ1 D j| ≤ 1 := by
    intro D hD j; have hDc : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
    simp only [μ1, abs_div, abs_of_pos hDc, div_le_one hDc]
    calc |∑ x ∈ D, bitSign (F x j)| ≤ ∑ x ∈ D, |bitSign (F x j)| := Finset.abs_sum_le_sum_abs _ _
      _ = (D.card : ℝ) := by
        have h1 : ∀ x ∈ D, |bitSign (F x j)| = 1 := fun x _ => by cases F x j <;> simp [bitSign]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hμ1_close : ∀ j ∉ S, |μ1 Ap j - meanVec (fun x j => bitSign (F x j)) A j| ≤ 3 * η ∧ |μ1 Am j - meanVec (fun x j => bitSign (F x j)) A j| ≤ 3 * η := by
    intro j hj
    have h1 := hmom (fun x => bitSign (F x j)) (fun x _ => by cases F x j <;> simp [bitSign]) (by
      simpa using hno_corr {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hj))
    exact ⟨h1.1, h1.2.1⟩
  have hcov_close : ∀ j ∉ S, ∀ l ∉ S,
      |covD Ap j l - covMat (fun x j => bitSign (F x j)) A j l| ≤ 9 * η ∧ |covD Am j l - covMat (fun x j => bitSign (F x j)) A j l| ≤ 9 * η := by
    intro j hj l hl
    have h1j := hμ1_close j hj
    have h1l := hμ1_close l hl
    have h2 : |μ2 Ap j l - (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ)| ≤ 3 * η ∧
        |μ2 Am j l - (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ)| ≤ 3 * η := by
      by_cases hjl : j = l
      · subst hjl
        have hsq : ∀ (D : Finset (Fin k → Bool)), D.Nonempty →
            (∑ x ∈ D, bitSign (F x j) * bitSign (F x j)) / (D.card : ℝ) = 1 := by
          intro D hD; have hDc : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
          have h1 : ∀ x ∈ D, bitSign (F x j) * bitSign (F x j) = 1 := fun x _ => by cases F x j <;> simp [bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hDc.ne']
        simp only [μ2, hsq Ap hAp_ne, hsq Am hAm_ne, hsq A hA, sub_self, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · have h := hmom (fun x => bitSign (F x j) * bitSign (F x l))
          (fun x _ => by cases F x j <;> cases F x l <;> simp [bitSign]) (by
            have hdisj' : Disjoint ({j, l} : Finset (Fin n)) S := by
              rw [Finset.disjoint_left]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            have hcard2 : ({j, l} : Finset (Fin n)).card = 2 := Finset.card_pair hjl
            simpa [Finset.prod_pair hjl, mul_assoc] using hno_corr {j, l} (by omega) (by omega) hdisj')
        exact ⟨h.1, h.2.1⟩
    have hcov_eq : covMat (fun x j => bitSign (F x j)) A j l =
        (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ) - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l := by
      unfold covMat meanVec
      have hexp : ∑ x ∈ A, (bitSign (F x j) - (∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) *
          (bitSign (F x l) - (∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ)) =
          (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) -
          (A.card : ℝ) * (((∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) * ((∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ))) := by
        have h1 : ∀ x ∈ A,
            (bitSign (F x j) - (∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) *
            (bitSign (F x l) - (∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ)) =
            bitSign (F x j) * bitSign (F x l) -
            bitSign (F x j) * ((∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ)) -
            ((∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) * bitSign (F x l) +
            ((∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) * ((∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ)) :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hmul1 : (A.card : ℝ) * (((∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) *
            ((∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ))) =
            (∑ y ∈ A, bitSign (F y j)) * ((∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ)) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hcard.ne']
        have hmul2 : ((∑ y ∈ A, bitSign (F y j)) / (A.card : ℝ)) * (∑ y ∈ A, bitSign (F y l)) =
            (∑ y ∈ A, bitSign (F y j)) * ((∑ y ∈ A, bitSign (F y l)) / (A.card : ℝ)) := by ring
        rw [hmul1, hmul2]; ring
      rw [hexp, sub_div, mul_div_cancel_left₀ _ hcard.ne']
    have hm_le1 : ∀ r : Fin n, |meanVec (fun x j => bitSign (F x j)) A r| ≤ 1 := fun r => hμ1_le1 A hA r
    have hprod_diff : ∀ (u1 u2 v1 v2 : ℝ), |u1| ≤ 1 → |v2| ≤ 1 →
        |u1 - v1| ≤ 3 * η → |u2 - v2| ≤ 3 * η → |u1 * u2 - v1 * v2| ≤ 6 * η := by
      intro u1 u2 v1 v2 hu1 hv2 hd1 hd2
      have : u1 * u2 - v1 * v2 = u1 * (u2 - v2) + (u1 - v1) * v2 := by ring
      rw [this]
      calc |u1 * (u2 - v2) + (u1 - v1) * v2| ≤ |u1 * (u2 - v2)| + |(u1 - v1) * v2| := abs_add_le _ _
        _ = |u1| * |u2 - v2| + |u1 - v1| * |v2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (3 * η) + (3 * η) * 1 := by gcongr
        _ = 6 * η := by ring
    constructor
    · rw [hcov_eq]; simp only [covD]
      have hsub : μ2 Ap j l - μ1 Ap j * μ1 Ap l -
          ((∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ) - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l) =
          (μ2 Ap j l - (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ)) -
          (μ1 Ap j * μ1 Ap l - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l) := by ring
      rw [hsub]
      calc _ ≤ |μ2 Ap j l - (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ)| +
              |μ1 Ap j * μ1 Ap l - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l| := abs_sub _ _
        _ ≤ 3 * η + 6 * η := add_le_add h2.1 (hprod_diff _ _ _ _ (hμ1_le1 Ap hAp_ne j) (hm_le1 l) h1j.1 h1l.1)
        _ = 9 * η := by ring
    · rw [hcov_eq]; simp only [covD]
      have hsub : μ2 Am j l - μ1 Am j * μ1 Am l -
          ((∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ) - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l) =
          (μ2 Am j l - (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ)) -
          (μ1 Am j * μ1 Am l - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l) := by ring
      rw [hsub]
      calc _ ≤ |μ2 Am j l - (∑ x ∈ A, bitSign (F x j) * bitSign (F x l)) / (A.card : ℝ)| +
              |μ1 Am j * μ1 Am l - meanVec (fun x j => bitSign (F x j)) A j * meanVec (fun x j => bitSign (F x j)) A l| := abs_sub _ _
        _ ≤ 3 * η + 6 * η := add_le_add h2.2 (hprod_diff _ _ _ _ (hμ1_le1 Am hAm_ne j) (hm_le1 l) h1j.2 h1l.2)
        _ = 9 * η := by ring
  -- Part (1): Mean and variance of K = ∑_{j ∉ S} B_j, then Chebyshev
  have hpart1 : expOver (fun _ B =>
      if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0 then 1 else 0) ≤
      (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 := by
    -- Conditional expectation of B_j given x: a * (1 - F_j(x) * μ1(Aopp x, j))^M
    have hBj_given_x : ∀ (x : Fin k → Bool) (j : Fin n), j ∉ S →
        (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
          ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0)) /
        ((Aopp x).card : ℝ) ^ M =
        a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M := by
      intro x j hj
      have hinner : ∀ (aux : Fin M → (Fin k → Bool)), ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B *
          (if B j then (1 : ℝ) else 0) = unanFlipProb F S a x aux j := by
        intro aux
        simpa using sum_flipWeight_mul_prod (unanFlipProb F S a x aux) {j} (fun _ b => if b then (1 : ℝ) else 0)
      simp_rw [hinner]
      have hprob_prod : ∀ aux : Fin M → (Fin k → Bool),
          unanFlipProb F S a x aux j =
          a * ∏ r : Fin M, (1 - bitSign (F x j) * bitSign (F (aux r) j)) := by
        intro aux
        unfold unanFlipProb; rw [if_neg hj]
        by_cases hall : ∀ r : Fin M, F (aux r) j ≠ F x j
        · rw [if_pos hall]
          have h2 : ∀ r : Fin M, 1 - bitSign (F x j) * bitSign (F (aux r) j) = 2 := by
            intro r; have hne := hall r
            cases h1 : F x j <;> cases h2 : F (aux r) j <;> rw [h1, h2] at hne <;> simp [bitSign] at hne ⊢ <;> norm_num
          rw [Finset.prod_congr rfl (fun r _ => h2 r), Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
        · rw [if_neg hall]; push Not at hall; rcases hall with ⟨r0, hr0⟩
          symm; apply mul_eq_zero_of_right
          apply Finset.prod_eq_zero (Finset.mem_univ r0)
          rw [hr0]; cases F x j <;> simp [bitSign]
      simp_rw [hprob_prod, ← Finset.mul_sum]
      rw [hpi_prod (Aopp x) (fun y => 1 - bitSign (F x j) * bitSign (F y j)), mul_div_assoc, ← div_pow]
      congr 2
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
          sub_div, div_self (hAopp_pos x).ne', mul_div_assoc]
    -- Conditional expectation of B_j * B_l (j ≠ l) given x
    have hBjl_given_x : ∀ (x : Fin k → Bool) (j l : Fin n), j ∉ S → l ∉ S → j ≠ l →
        (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
          ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B *
            ((if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0))) /
        ((Aopp x).card : ℝ) ^ M =
        a ^ 2 * ((1 - bitSign (F x j) * μ1 (Aopp x) j) * (1 - bitSign (F x l) * μ1 (Aopp x) l) +
          bitSign (F x j) * bitSign (F x l) * covD (Aopp x) j l) ^ M := by
      intro x j l hj hl hjl
      have hinner : ∀ (aux : Fin M → (Fin k → Bool)), ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B *
          ((if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) =
          unanFlipProb F S a x aux j * unanFlipProb F S a x aux l := by
        intro aux
        have h1 := sum_flipWeight_mul_prod (unanFlipProb F S a x aux) {j, l} (fun _ b => if b then (1 : ℝ) else 0)
        simp_rw [Finset.prod_pair hjl] at h1
        simpa using h1
      simp_rw [hinner]
      have hprob_prod : ∀ aux : Fin M → (Fin k → Bool),
          unanFlipProb F S a x aux j * unanFlipProb F S a x aux l =
          a ^ 2 * ∏ r : Fin M, ((1 - bitSign (F x j) * bitSign (F (aux r) j)) *
            (1 - bitSign (F x l) * bitSign (F (aux r) l))) := by
        intro aux
        have hj_eq : unanFlipProb F S a x aux j = a * ∏ r : Fin M, (1 - bitSign (F x j) * bitSign (F (aux r) j)) := by
          unfold unanFlipProb; rw [if_neg hj]
          by_cases hall : ∀ r : Fin M, F (aux r) j ≠ F x j
          · rw [if_pos hall]
            have h2 : ∀ r : Fin M, 1 - bitSign (F x j) * bitSign (F (aux r) j) = 2 := fun r => by
              have hne := hall r
              cases h1 : F x j <;> cases h2 : F (aux r) j <;> rw [h1, h2] at hne <;> simp [bitSign] at hne ⊢ <;> norm_num
            rw [Finset.prod_congr rfl (fun r _ => h2 r), Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
          · rw [if_neg hall]; push Not at hall; rcases hall with ⟨r0, hr0⟩
            symm; apply mul_eq_zero_of_right; apply Finset.prod_eq_zero (Finset.mem_univ r0)
            rw [hr0]; cases F x j <;> simp [bitSign]
        have hl_eq : unanFlipProb F S a x aux l = a * ∏ r : Fin M, (1 - bitSign (F x l) * bitSign (F (aux r) l)) := by
          unfold unanFlipProb; rw [if_neg hl]
          by_cases hall : ∀ r : Fin M, F (aux r) l ≠ F x l
          · rw [if_pos hall]
            have h2 : ∀ r : Fin M, 1 - bitSign (F x l) * bitSign (F (aux r) l) = 2 := fun r => by
              have hne := hall r
              cases h1 : F x l <;> cases h2 : F (aux r) l <;> rw [h1, h2] at hne <;> simp [bitSign] at hne ⊢ <;> norm_num
            rw [Finset.prod_congr rfl (fun r _ => h2 r), Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
          · rw [if_neg hall]; push Not at hall; rcases hall with ⟨r0, hr0⟩
            symm; apply mul_eq_zero_of_right; apply Finset.prod_eq_zero (Finset.mem_univ r0)
            rw [hr0]; cases F x l <;> simp [bitSign]
        rw [hj_eq, hl_eq, Finset.prod_mul_distrib]; ring
      simp_rw [hprob_prod, ← Finset.mul_sum]
      rw [hpi_prod (Aopp x) (fun y => (1 - bitSign (F x j) * bitSign (F y j)) *
        (1 - bitSign (F x l) * bitSign (F y l))), mul_div_assoc, ← div_pow]
      congr 2
      have hexp : ∑ y ∈ Aopp x, (1 - bitSign (F x j) * bitSign (F y j)) * (1 - bitSign (F x l) * bitSign (F y l)) =
          ((Aopp x).card : ℝ) - bitSign (F x j) * ∑ y ∈ Aopp x, bitSign (F y j) -
          bitSign (F x l) * ∑ y ∈ Aopp x, bitSign (F y l) +
          bitSign (F x j) * bitSign (F x l) * ∑ y ∈ Aopp x, bitSign (F y j) * bitSign (F y l) := by
        have h1 : ∀ y ∈ Aopp x,
            (1 - bitSign (F x j) * bitSign (F y j)) * (1 - bitSign (F x l) * bitSign (F y l)) =
            1 - bitSign (F x j) * bitSign (F y j) - bitSign (F x l) * bitSign (F y l) +
            bitSign (F x j) * bitSign (F x l) * (bitSign (F y j) * bitSign (F y l)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hexp, add_div, sub_div, sub_div, div_self (hAopp_pos x).ne', mul_div_assoc, mul_div_assoc, mul_div_assoc]
      simp only [covD, μ1, μ2]; ring
    -- Mean of B_j on slice D (Ap or Am) is within 6 η of a * psiM M (meanVec (fun x j => bitSign (F x j)) A j) ≤ a
    let meanBj (D Dopp : Finset (Fin k → Bool)) (j : Fin n) : ℝ :=
      (∑ x ∈ D, a * (1 - bitSign (F x j) * μ1 Dopp j) ^ M) / (D.card : ℝ)
    have hmeanBj_close : ∀ (D Dopp : Finset (Fin k → Bool)),
        (D = Ap ∧ Dopp = Am ∨ D = Am ∧ Dopp = Ap) → ∀ j ∉ S,
        |meanBj D Dopp j - a * psiM M (meanVec (fun x j => bitSign (F x j)) A j)| ≤ 6 * η := by
      intro D Dopp hDD j hj
      have hD_ne : D.Nonempty := by rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hDopp_ne : Dopp.Nonempty := by rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hDc : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
      have h1D : |μ1 D j - meanVec (fun x j => bitSign (F x j)) A j| ≤ 3 * η := by
        rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hμ1_close j hj).1
        · exact (hμ1_close j hj).2
      have h1O : |μ1 Dopp j - meanVec (fun x j => bitSign (F x j)) A j| ≤ 3 * η := by
        rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hμ1_close j hj).2
        · exact (hμ1_close j hj).1
      -- Express meanBj D Dopp j = a * ((1 + μ1 D j)/2 * (1 - μ1 Dopp j)^M + (1 - μ1 D j)/2 * (1 + μ1 Dopp j)^M)
      have hmean_alg : meanBj D Dopp j =
          a * (((1 + μ1 D j) / 2) * (1 - μ1 Dopp j) ^ M + ((1 - μ1 D j) / 2) * (1 + μ1 Dopp j) ^ M) := by
        simp only [meanBj, ← Finset.mul_sum, mul_div_assoc]
        congr 1
        have hlin : ∀ x ∈ D, (1 - bitSign (F x j) * μ1 Dopp j) ^ M =
            ((1 + bitSign (F x j)) / 2) * (1 - μ1 Dopp j) ^ M +
            ((1 - bitSign (F x j)) / 2) * (1 + μ1 Dopp j) ^ M := by
          intro x _; cases F x j <;> simp [bitSign] <;> ring
        rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            add_div, mul_div_right_comm, mul_div_right_comm]
        have hsp : (∑ x ∈ D, (1 + bitSign (F x j)) / 2) / (D.card : ℝ) = (1 + μ1 D j) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              div_div, mul_comm 2, ← div_div, add_div, div_self hDc.ne']
        have hsm : (∑ x ∈ D, (1 - bitSign (F x j)) / 2) / (D.card : ℝ) = (1 - μ1 D j) / 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              div_div, mul_comm 2, ← div_div, sub_div, div_self hDc.ne']
        rw [hsp, hsm]
      rw [hmean_alg]; unfold psiM
      set u := μ1 D j; set v := μ1 Dopp j; set m0 := meanVec (fun x j => bitSign (F x j)) A j
      have hu_le : |u| ≤ 1 := hμ1_le1 D hD_ne j
      have hv_le : |v| ≤ 1 := hμ1_le1 Dopp hDopp_ne j
      have hm_le : |m0| ≤ 1 := hμ1_le1 A hA j
      -- Mean-value bound on [0, 2]: |x^M - y^M| ≤ M * 2^(M-1) * |x - y|
      have hpow_lip : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 →
          |x ^ M - y ^ M| ≤ (M : ℝ) * (2 : ℝ) ^ (M - 1) * |x - y| := by
        intro x y hx0 hx2 hy0 hy2
        interval_cases M
        · simp
        · have : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
          rw [this, abs_mul, abs_of_nonneg (by linarith)]; norm_num
          nlinarith [abs_nonneg (x - y)]
        · have : x ^ 3 - y ^ 3 = (x ^ 2 + x * y + y ^ 2) * (x - y) := by ring
          rw [this, abs_mul, abs_of_nonneg (by nlinarith)]; norm_num
          have h12 : x ^ 2 + x * y + y ^ 2 ≤ 12 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right h12 (abs_nonneg (x - y))
          linarith
      have hdiff1 : |((1 + u) / 2) * (1 - v) ^ M - ((1 + m0) / 2) * (1 - m0) ^ M| ≤
          ((2 : ℝ) ^ M / 2) * |u - m0| + (1 + m0) / 2 * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0|) := by
        have hsp : ((1 + u) / 2) * (1 - v) ^ M - ((1 + m0) / 2) * (1 - m0) ^ M =
            ((u - m0) / 2) * (1 - v) ^ M + ((1 + m0) / 2) * ((1 - v) ^ M - (1 - m0) ^ M) := by ring
        rw [hsp]
        have h1m0 : 0 ≤ (1 + m0) / 2 := by linarith [(abs_le.mp hm_le).1]
        have h1v : 0 ≤ (1 - v) ^ M := pow_nonneg (by linarith [(abs_le.mp hv_le).2]) M
        calc _ ≤ |((u - m0) / 2) * (1 - v) ^ M| + |((1 + m0) / 2) * ((1 - v) ^ M - (1 - m0) ^ M)| := abs_add_le _ _
          _ = |u - m0| / 2 * (1 - v) ^ M + (1 + m0) / 2 * |(1 - v) ^ M - (1 - m0) ^ M| := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_nonneg h1v, abs_of_nonneg h1m0]
          _ ≤ |u - m0| / 2 * (2 : ℝ) ^ M + (1 + m0) / 2 * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |(1 - v) - (1 - m0)|) := by
              have hp1 : (1 - v) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp hv_le).2])
                (by linarith [(abs_le.mp hv_le).1]) M
              have hp2 := hpow_lip (1 - v) (1 - m0) (by linarith [(abs_le.mp hv_le).2])
                (by linarith [(abs_le.mp hv_le).1]) (by linarith [(abs_le.mp hm_le).2])
                (by linarith [(abs_le.mp hm_le).1])
              gcongr
          _ = ((2 : ℝ) ^ M / 2) * |u - m0| + (1 + m0) / 2 * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0|) := by
              have : |(1 - v) - (1 - m0)| = |v - m0| := by
                rw [show (1 - v) - (1 - m0) = -(v - m0) by ring, abs_neg]
              rw [this]; ring
      have hdiff2 : |((1 - u) / 2) * (1 + v) ^ M - ((1 - m0) / 2) * (1 + m0) ^ M| ≤
          ((2 : ℝ) ^ M / 2) * |u - m0| + (1 - m0) / 2 * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0|) := by
        have hsp : ((1 - u) / 2) * (1 + v) ^ M - ((1 - m0) / 2) * (1 + m0) ^ M =
            (-(u - m0) / 2) * (1 + v) ^ M + ((1 - m0) / 2) * ((1 + v) ^ M - (1 + m0) ^ M) := by ring
        rw [hsp]
        have h1m0 : 0 ≤ (1 - m0) / 2 := by linarith [(abs_le.mp hm_le).2]
        have h1v : 0 ≤ (1 + v) ^ M := pow_nonneg (by linarith [(abs_le.mp hv_le).1]) M
        calc _ ≤ |(-(u - m0) / 2) * (1 + v) ^ M| + |((1 - m0) / 2) * ((1 + v) ^ M - (1 + m0) ^ M)| := abs_add_le _ _
          _ = |u - m0| / 2 * (1 + v) ^ M + (1 - m0) / 2 * |(1 + v) ^ M - (1 + m0) ^ M| := by
              rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_nonneg h1v, abs_of_nonneg h1m0]
          _ ≤ |u - m0| / 2 * (2 : ℝ) ^ M + (1 - m0) / 2 * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |(1 + v) - (1 + m0)|) := by
              have hp1 : (1 + v) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp hv_le).1])
                (by linarith [(abs_le.mp hv_le).2]) M
              have hp2 := hpow_lip (1 + v) (1 + m0) (by linarith [(abs_le.mp hv_le).1])
                (by linarith [(abs_le.mp hv_le).2]) (by linarith [(abs_le.mp hm_le).1])
                (by linarith [(abs_le.mp hm_le).2])
              gcongr
          _ = ((2 : ℝ) ^ M / 2) * |u - m0| + (1 - m0) / 2 * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0|) := by
              have : |(1 + v) - (1 + m0)| = |v - m0| := by congr 1; ring
              rw [this]; ring
      rw [← mul_sub, abs_mul, abs_of_pos ha0]
      have hre : ((1 + u) / 2 * (1 - v) ^ M + (1 - u) / 2 * (1 + v) ^ M) -
          ((1 + m0) / 2 * (1 - m0) ^ M + (1 - m0) / 2 * (1 + m0) ^ M) =
          ((u - m0) / 2) * ((1 - v) ^ M - (1 + v) ^ M) +
          ((1 + m0) / 2) * ((1 - v) ^ M - (1 - m0) ^ M) +
          ((1 - m0) / 2) * ((1 + v) ^ M - (1 + m0) ^ M) := by ring
      have hdiff_v : |(1 - v) ^ M - (1 + v) ^ M| ≤ (2 : ℝ) ^ M := by
        have h1 : 0 ≤ (1 - v) ^ M := pow_nonneg (by linarith [(abs_le.mp hv_le).2]) M
        have h2 : (1 - v) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp hv_le).2])
          (by linarith [(abs_le.mp hv_le).1]) M
        have h3 : 0 ≤ (1 + v) ^ M := pow_nonneg (by linarith [(abs_le.mp hv_le).1]) M
        have h4 : (1 + v) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp hv_le).1])
          (by linarith [(abs_le.mp hv_le).2]) M
        rw [abs_le]; constructor <;> linarith
      have htri : |((1 + u) / 2 * (1 - v) ^ M + (1 - u) / 2 * (1 + v) ^ M) -
          ((1 + m0) / 2 * (1 - m0) ^ M + (1 - m0) / 2 * (1 + m0) ^ M)| ≤
          ((2 : ℝ) ^ M / 2) * |u - m0| + (M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0| := by
        rw [hre]
        have ht1 : |((u - m0) / 2) * ((1 - v) ^ M - (1 + v) ^ M)| ≤ ((2 : ℝ) ^ M / 2) * |u - m0| := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 := mul_le_mul_of_nonneg_left hdiff_v (div_nonneg (abs_nonneg (u - m0)) (by norm_num : (0 : ℝ) ≤ 2))
          have h2 : |u - m0| / 2 * (2 : ℝ) ^ M = (2 : ℝ) ^ M / 2 * |u - m0| := by ring
          linarith only [h1, h2]
        have ht2 : |((1 + m0) / 2) * ((1 - v) ^ M - (1 - m0) ^ M)| ≤
            ((1 + m0) / 2) * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0|) := by
          have h1m0 : 0 ≤ (1 + m0) / 2 := by linarith [(abs_le.mp hm_le).1]
          rw [abs_mul, abs_of_nonneg h1m0]
          have hp := hpow_lip (1 - v) (1 - m0) (by linarith [(abs_le.mp hv_le).2])
            (by linarith [(abs_le.mp hv_le).1]) (by linarith [(abs_le.mp hm_le).2])
            (by linarith [(abs_le.mp hm_le).1])
          have hsub : |(1 - v) - (1 - m0)| = |v - m0| := by
            rw [show (1 - v) - (1 - m0) = -(v - m0) by ring, abs_neg]
          rw [hsub] at hp; exact mul_le_mul_of_nonneg_left hp h1m0
        have ht3 : |((1 - m0) / 2) * ((1 + v) ^ M - (1 + m0) ^ M)| ≤
            ((1 - m0) / 2) * ((M : ℝ) * (2 : ℝ) ^ (M - 1) * |v - m0|) := by
          have h1m0 : 0 ≤ (1 - m0) / 2 := by linarith [(abs_le.mp hm_le).2]
          rw [abs_mul, abs_of_nonneg h1m0]
          have hp := hpow_lip (1 + v) (1 + m0) (by linarith [(abs_le.mp hv_le).1])
            (by linarith [(abs_le.mp hv_le).2]) (by linarith [(abs_le.mp hm_le).1])
            (by linarith [(abs_le.mp hm_le).2])
          have hsub : |(1 + v) - (1 + m0)| = |v - m0| := by congr 1; ring
          rw [hsub] at hp; exact mul_le_mul_of_nonneg_left hp h1m0
        have habs1 := abs_add_le
          (((u - m0) / 2) * ((1 - v) ^ M - (1 + v) ^ M) + ((1 + m0) / 2) * ((1 - v) ^ M - (1 - m0) ^ M))
          (((1 - m0) / 2) * ((1 + v) ^ M - (1 + m0) ^ M))
        have habs2 := abs_add_le
          (((u - m0) / 2) * ((1 - v) ^ M - (1 + v) ^ M))
          (((1 + m0) / 2) * ((1 - v) ^ M - (1 - m0) ^ M))
        linarith only [habs1, habs2, ht1, ht2, ht3]
      have h2M : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ M / 2 := by
        have : M = (M - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]; ring
      calc a * |((1 + u) / 2 * (1 - v) ^ M + (1 - u) / 2 * (1 + v) ^ M) -
              ((1 + m0) / 2 * (1 - m0) ^ M + (1 - m0) / 2 * (1 + m0) ^ M)|
          ≤ a * (((2 : ℝ) ^ M / 2) * (3 * η) + (M : ℝ) * ((2 : ℝ) ^ M / 2) * (3 * η)) := by
            gcongr; rw [h2M] at htri
            exact le_trans htri (by gcongr)
        _ = (2 : ℝ) ^ M * a * ((3 / 2 : ℝ) * ((M : ℝ) + 1) * η) := by ring
        _ ≤ 1 * ((3 / 2 : ℝ) * (3 + 1) * η) := by
            have hM3' : (M : ℝ) ≤ 3 := by exact_mod_cast hM3
            have h1 : (3 / 2 : ℝ) * ((M : ℝ) + 1) * η ≤ (3 / 2 : ℝ) * (3 + 1) * η := by nlinarith
            exact mul_le_mul haM h1 (by positivity) (by norm_num)
        _ = 6 * η := by ring
    -- Consequently, on each slice D ∈ {Ap, Am}, meanBj D Dopp j ≤ a + 6 η, and |meanBj Ap Am j - meanBj Am Ap j| ≤ 12 η
    have hmeanBj_le : ∀ (D Dopp : Finset (Fin k → Bool)),
        (D = Ap ∧ Dopp = Am ∨ D = Am ∧ Dopp = Ap) → ∀ j ∉ S, meanBj D Dopp j ≤ a + 6 * η := by
      intro D Dopp hDD j hj
      have hc := hmeanBj_close D Dopp hDD j hj
      have hpsi : psiM M (meanVec (fun x j => bitSign (F x j)) A j) ≤ 1 := by
        interval_cases M
        · unfold psiM; nlinarith [sq_nonneg (meanVec (fun x j => bitSign (F x j)) A j)]
        · unfold psiM; nlinarith [sq_nonneg (meanVec (fun x j => bitSign (F x j)) A j)]
        · unfold psiM; nlinarith [sq_nonneg ((meanVec (fun x j => bitSign (F x j)) A j) ^ 2)]
      linarith [(abs_le.mp hc).2, mul_le_mul_of_nonneg_left hpsi ha0.le]
    have hmeanBj_diff : ∀ j ∉ S, |meanBj Ap Am j - meanBj Am Ap j| ≤ 12 * η := by
      intro j hj
      have h1 := hmeanBj_close Ap Am (Or.inl ⟨rfl, rfl⟩) j hj
      have h2 := hmeanBj_close Am Ap (Or.inr ⟨rfl, rfl⟩) j hj
      have hsub : meanBj Ap Am j - meanBj Am Ap j =
          (meanBj Ap Am j - a * psiM M (meanVec (fun x j => bitSign (F x j)) A j)) - (meanBj Am Ap j - a * psiM M (meanVec (fun x j => bitSign (F x j)) A j)) := by ring
      rw [hsub]; exact (abs_sub _ _).trans (by linarith)
    -- Slice covariance bound for distinct j, l ∉ S: |Cov(B_j, B_l | Z = z)| ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 η
    have hcovB_slice : ∀ (D Dopp : Finset (Fin k → Bool)),
        (D = Ap ∧ Dopp = Am ∨ D = Am ∧ Dopp = Ap) → ∀ j ∉ S, ∀ l ∉ S, j ≠ l →
        |(∑ x ∈ D, a ^ 2 * ((1 - bitSign (F x j) * μ1 Dopp j) * (1 - bitSign (F x l) * μ1 Dopp l) +
            bitSign (F x j) * bitSign (F x l) * covD Dopp j l) ^ M) / (D.card : ℝ) -
          meanBj D Dopp j * meanBj D Dopp l| ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η := by
      intro D Dopp hDD j hj l hl hjl
      have hD_ne : D.Nonempty := by rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hDopp_ne : Dopp.Nonempty := by rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hDc : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
      have hcov_D : |covD D j l| ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η := by
        have hc := hcov_close j hj l hl
        have h1 : |covD D j l - covMat (fun x j => bitSign (F x j)) A j l| ≤ 9 * η := by
          rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc.1; exact hc.2]
        have : covD D j l = covMat (fun x j => bitSign (F x j)) A j l + (covD D j l - covMat (fun x j => bitSign (F x j)) A j l) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      have hcov_O : |covD Dopp j l| ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η := by
        have hc := hcov_close j hj l hl
        have h1 : |covD Dopp j l - covMat (fun x j => bitSign (F x j)) A j l| ≤ 9 * η := by
          rcases hDD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc.2; exact hc.1]
        have : covD Dopp j l = covMat (fun x j => bitSign (F x j)) A j l + (covD Dopp j l - covMat (fun x j => bitSign (F x j)) A j l) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      -- Split into: (i) E_D[a^2((Aj Al + Fj Fl C_opp)^M - (Aj Al)^M)] ≤ a^2 M 4^(M-1) |C_opp|
      --             (ii) Cov_D(a Aj^M, a Al^M) ≤ a^2 4^(M-1) |C_D|
      let Aj (x : Fin k → Bool) : ℝ := 1 - bitSign (F x j) * μ1 Dopp j
      let Al (x : Fin k → Bool) : ℝ := 1 - bitSign (F x l) * μ1 Dopp l
      have hAj_bds : ∀ x, 0 ≤ Aj x ∧ Aj x ≤ 2 := fun x => by
        have h := hμ1_le1 Dopp hDopp_ne j
        simp only [Aj]; cases F x j <;> simp [bitSign] <;> constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
      have hAl_bds : ∀ x, 0 ≤ Al x ∧ Al x ≤ 2 := fun x => by
        have h := hμ1_le1 Dopp hDopp_ne l
        simp only [Al]; cases F x l <;> simp [bitSign] <;> constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
      have hsum_bds : ∀ x, 0 ≤ Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l ∧
          Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l ≤ 4 := by
        intro x
        have heq : Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l =
            (∑ y ∈ Dopp, (1 - bitSign (F x j) * bitSign (F y j)) * (1 - bitSign (F x l) * bitSign (F y l))) /
            (Dopp.card : ℝ) := by
          have hOc : (0 : ℝ) < (Dopp.card : ℝ) := Nat.cast_pos.mpr hDopp_ne.card_pos
          have hexp : ∑ y ∈ Dopp, (1 - bitSign (F x j) * bitSign (F y j)) * (1 - bitSign (F x l) * bitSign (F y l)) =
              (Dopp.card : ℝ) - bitSign (F x j) * ∑ y ∈ Dopp, bitSign (F y j) -
              bitSign (F x l) * ∑ y ∈ Dopp, bitSign (F y l) +
              bitSign (F x j) * bitSign (F x l) * ∑ y ∈ Dopp, bitSign (F y j) * bitSign (F y l) := by
            have h1 : ∀ y ∈ Dopp,
                (1 - bitSign (F x j) * bitSign (F y j)) * (1 - bitSign (F x l) * bitSign (F y l)) =
                1 - bitSign (F x j) * bitSign (F y j) - bitSign (F x l) * bitSign (F y l) +
                bitSign (F x j) * bitSign (F x l) * (bitSign (F y j) * bitSign (F y l)) := fun _ _ => by ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, add_div, sub_div, sub_div, div_self hOc.ne', mul_div_assoc, mul_div_assoc, mul_div_assoc]
          simp only [Aj, Al, covD, μ1, μ2]; ring
        rw [heq]
        have hOc : (0 : ℝ) < (Dopp.card : ℝ) := Nat.cast_pos.mpr hDopp_ne.card_pos
        constructor
        · apply div_nonneg _ hOc.le
          apply Finset.sum_nonneg; intro y _
          cases F x j <;> cases F y j <;> cases F x l <;> cases F y l <;> simp [bitSign] <;> norm_num
        · rw [div_le_iff₀ hOc]
          calc ∑ y ∈ Dopp, (1 - bitSign (F x j) * bitSign (F y j)) * (1 - bitSign (F x l) * bitSign (F y l))
              ≤ ∑ _y ∈ Dopp, (4 : ℝ) := Finset.sum_le_sum fun y _ => by
                cases F x j <;> cases F y j <;> cases F x l <;> cases F y l <;> simp [bitSign] <;> norm_num
            _ = 4 * (Dopp.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      -- Mean-value bound on [0, 4]: |u^M - v^M| ≤ M * 4^(M-1) * |u - v|
      have hpow4 : ∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 0 ≤ v → v ≤ 4 →
          |u ^ M - v ^ M| ≤ (M : ℝ) * (4 : ℝ) ^ (M - 1) * |u - v| := by
        intro u v hu0 hu4 hv0 hv4
        interval_cases M
        · simp
        · have : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
          rw [this, abs_mul, abs_of_nonneg (by linarith)]; norm_num; nlinarith [abs_nonneg (u - v)]
        · have : u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) := by ring
          rw [this, abs_mul, abs_of_nonneg (by nlinarith)]; norm_num
          have h48 : u ^ 2 + u * v + v ^ 2 ≤ 48 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right h48 (abs_nonneg (u - v))
          linarith only [hmul]
      have hpart_i : |(∑ x ∈ D, a ^ 2 * ((Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l) ^ M -
            (Aj x * Al x) ^ M)) / (D.card : ℝ)| ≤ a ^ 2 * (M : ℝ) * (4 : ℝ) ^ (M - 1) * |covD Dopp j l| := by
        rw [abs_div, abs_of_pos hDc, div_le_iff₀ hDc]
        calc |∑ x ∈ D, a ^ 2 * ((Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l) ^ M - (Aj x * Al x) ^ M)|
            ≤ ∑ x ∈ D, |a ^ 2 * ((Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l) ^ M - (Aj x * Al x) ^ M)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ D, (a ^ 2 * (M : ℝ) * (4 : ℝ) ^ (M - 1) * |covD Dopp j l|) := by
              apply Finset.sum_le_sum; intro x _
              rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
              have hp := hpow4 _ (Aj x * Al x) (hsum_bds x).1 (hsum_bds x).2
                (mul_nonneg (hAj_bds x).1 (hAl_bds x).1) (by nlinarith [(hAj_bds x).2, (hAl_bds x).2, (hAj_bds x).1, (hAl_bds x).1])
              have hsub : |(Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l) - Aj x * Al x| =
                  |covD Dopp j l| := by
                rw [add_sub_cancel_left, abs_mul, abs_mul]
                have h1 : |bitSign (F x j)| = 1 := by cases F x j <;> simp [bitSign]
                have h2 : |bitSign (F x l)| = 1 := by cases F x l <;> simp [bitSign]
                rw [h1, h2, one_mul, one_mul]
              rw [hsub] at hp; nlinarith [sq_nonneg a]
          _ = a ^ 2 * (M : ℝ) * (4 : ℝ) ^ (M - 1) * |covD Dopp j l| * (D.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      -- Part (ii): Cov_D(a * Aj^M, a * Al^M) = a^2 * sj * sl * covD D j l, with |sj|, |sl| ≤ 2^(M-1)
      have hpart_ii : |(∑ x ∈ D, a ^ 2 * (Aj x * Al x) ^ M) / (D.card : ℝ) - meanBj D Dopp j * meanBj D Dopp l| ≤
          a ^ 2 * (4 : ℝ) ^ (M - 1) * |covD D j l| := by
        let cj : ℝ := ((1 - μ1 Dopp j) ^ M + (1 + μ1 Dopp j) ^ M) / 2
        let sj : ℝ := ((1 - μ1 Dopp j) ^ M - (1 + μ1 Dopp j) ^ M) / 2
        let cl : ℝ := ((1 - μ1 Dopp l) ^ M + (1 + μ1 Dopp l) ^ M) / 2
        let sl : ℝ := ((1 - μ1 Dopp l) ^ M - (1 + μ1 Dopp l) ^ M) / 2
        have hAjM : ∀ x, (Aj x) ^ M = cj + sj * bitSign (F x j) := fun x => by
          simp only [Aj, cj, sj]; cases F x j <;> simp [bitSign] <;> ring
        have hAlM : ∀ x, (Al x) ^ M = cl + sl * bitSign (F x l) := fun x => by
          simp only [Al, cl, sl]; cases F x l <;> simp [bitSign] <;> ring
        have hcov_id : (∑ x ∈ D, a ^ 2 * (Aj x * Al x) ^ M) / (D.card : ℝ) - meanBj D Dopp j * meanBj D Dopp l =
            a ^ 2 * sj * sl * covD D j l := by
          have hm1 : meanBj D Dopp j = a * (cj + sj * μ1 D j) := by
            simp only [meanBj, ← Finset.mul_sum, mul_div_assoc]; congr 1
            have h1 : ∀ x ∈ D, (1 - bitSign (F x j) * μ1 Dopp j) ^ M = cj + sj * bitSign (F x j) :=
              fun x _ => hAjM x
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hDc.ne', mul_div_assoc]
          have hm2 : meanBj D Dopp l = a * (cl + sl * μ1 D l) := by
            simp only [meanBj, ← Finset.mul_sum, mul_div_assoc]; congr 1
            have h1 : ∀ x ∈ D, (1 - bitSign (F x l) * μ1 Dopp l) ^ M = cl + sl * bitSign (F x l) :=
              fun x _ => hAlM x
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hDc.ne', mul_div_assoc]
          have h12 : (∑ x ∈ D, a ^ 2 * (Aj x * Al x) ^ M) / (D.card : ℝ) =
              a ^ 2 * (cj * cl + cj * sl * μ1 D l + sj * cl * μ1 D j + sj * sl * μ2 D j l) := by
            rw [← Finset.mul_sum, mul_div_assoc]; congr 1
            have h1 : ∀ x ∈ D, (Aj x * Al x) ^ M =
                cj * cl + cj * sl * bitSign (F x l) + sj * cl * bitSign (F x j) +
                sj * sl * (bitSign (F x j) * bitSign (F x l)) := by
              intro x _; rw [mul_pow, hAjM x, hAlM x]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                add_div, add_div, add_div, mul_div_cancel_left₀ _ hDc.ne', mul_div_assoc, mul_div_assoc, mul_div_assoc]
          rw [h12, hm1, hm2]; simp only [covD]; ring
        rw [hcov_id, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
        have hsj : |sj| ≤ (2 : ℝ) ^ (M - 1) := by
          have h := hμ1_le1 Dopp hDopp_ne j
          have h1 : 0 ≤ (1 - μ1 Dopp j) ^ M := pow_nonneg (by linarith [(abs_le.mp h).2]) M
          have h2 : (1 - μ1 Dopp j) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp h).2])
            (by linarith [(abs_le.mp h).1]) M
          have h3 : 0 ≤ (1 + μ1 Dopp j) ^ M := pow_nonneg (by linarith [(abs_le.mp h).1]) M
          have h4 : (1 + μ1 Dopp j) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp h).1])
            (by linarith [(abs_le.mp h).2]) M
          have h2M : (2 : ℝ) ^ M / 2 = (2 : ℝ) ^ (M - 1) := by
            have : M = (M - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]; ring
          simp only [sj, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← h2M]
          rw [abs_le]; constructor <;> linarith
        have hsl : |sl| ≤ (2 : ℝ) ^ (M - 1) := by
          have h := hμ1_le1 Dopp hDopp_ne l
          have h1 : 0 ≤ (1 - μ1 Dopp l) ^ M := pow_nonneg (by linarith [(abs_le.mp h).2]) M
          have h2 : (1 - μ1 Dopp l) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp h).2])
            (by linarith [(abs_le.mp h).1]) M
          have h3 : 0 ≤ (1 + μ1 Dopp l) ^ M := pow_nonneg (by linarith [(abs_le.mp h).1]) M
          have h4 : (1 + μ1 Dopp l) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith [(abs_le.mp h).1])
            (by linarith [(abs_le.mp h).2]) M
          have h2M : (2 : ℝ) ^ M / 2 = (2 : ℝ) ^ (M - 1) := by
            have : M = (M - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]; ring
          simp only [sl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← h2M]
          rw [abs_le]; constructor <;> linarith
        have h4M : (2 : ℝ) ^ (M - 1) * (2 : ℝ) ^ (M - 1) = (4 : ℝ) ^ (M - 1) := by
          rw [← mul_pow]; norm_num
        have hprod : |sj| * |sl| ≤ (4 : ℝ) ^ (M - 1) := by
          rw [← h4M]; exact mul_le_mul hsj hsl (abs_nonneg _) (by positivity)
        have h1 : a ^ 2 * |sj| * |sl| ≤ a ^ 2 * (4 : ℝ) ^ (M - 1) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (sq_nonneg a)
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      -- Combine (i) and (ii) using a^2 * 4^(M-1) = (1/4) (2^M a)^2 ≤ 1/4 and M ≤ 3
      have hcoef : a ^ 2 * (4 : ℝ) ^ (M - 1) ≤ 1 / 4 := by
        have h1 : a ^ 2 * (4 : ℝ) ^ (M - 1) = ((2 : ℝ) ^ M * a) ^ 2 / 4 := by
          have h4 : (4 : ℝ) ^ (M - 1) * 4 = (2 : ℝ) ^ (2 * M) := by
            have hM : (M - 1) + 1 = M := by omega
            calc (4 : ℝ) ^ (M - 1) * 4 = (4 : ℝ) ^ ((M - 1) + 1) := by rw [pow_succ]
              _ = (4 : ℝ) ^ M := by rw [hM]
              _ = ((2 : ℝ) ^ 2) ^ M := by norm_num
              _ = (2 : ℝ) ^ (2 * M) := by rw [← pow_mul]
          rw [mul_pow, ← pow_mul, mul_comm M 2, ← h4]; ring
        rw [h1]
        have hnn : 0 ≤ (2 : ℝ) ^ M * a := by positivity
        have : ((2 : ℝ) ^ M * a) ^ 2 ≤ 1 := by nlinarith only [haM, hnn]
        linarith
      have hsplit : (∑ x ∈ D, a ^ 2 * ((Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l) ^ M)) / (D.card : ℝ) -
          meanBj D Dopp j * meanBj D Dopp l =
          (∑ x ∈ D, a ^ 2 * ((Aj x * Al x + bitSign (F x j) * bitSign (F x l) * covD Dopp j l) ^ M - (Aj x * Al x) ^ M)) / (D.card : ℝ) +
          ((∑ x ∈ D, a ^ 2 * (Aj x * Al x) ^ M) / (D.card : ℝ) - meanBj D Dopp j * meanBj D Dopp l) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]; ring
      rw [hsplit]
      have hM3' : (M : ℝ) ≤ 3 := by exact_mod_cast hM3
      calc _ ≤ a ^ 2 * (M : ℝ) * (4 : ℝ) ^ (M - 1) * |covD Dopp j l| + a ^ 2 * (4 : ℝ) ^ (M - 1) * |covD D j l| :=
            (abs_add_le _ _).trans (add_le_add hpart_i hpart_ii)
        _ ≤ (3 / 4 : ℝ) * (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η) + (1 / 4 : ℝ) * (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η) := by
            have h1 : a ^ 2 * (M : ℝ) * (4 : ℝ) ^ (M - 1) ≤ 3 / 4 := by
              have : a ^ 2 * (M : ℝ) * (4 : ℝ) ^ (M - 1) = (M : ℝ) * (a ^ 2 * (4 : ℝ) ^ (M - 1)) := by ring
              nlinarith
            have h2 := mul_le_mul h1 hcov_O (abs_nonneg _) (by norm_num)
            have h3 := mul_le_mul hcoef hcov_D (abs_nonneg _) (by norm_num)
            linarith
        _ = |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η := by ring
    -- Total mean & variance of K = ∑_{j ∉ S} B_j
    let Kof (B : Fin n → Bool) : ℝ := ∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0
    set μK := expOver (fun _ B => Kof B)
    have hμK_le : μK ≤ (a + 6 * η) * (n : ℝ) := by
      have hsum_j : μK = ∑ j ∈ Finset.univ \ S,
          ((Ap.card : ℝ) / (A.card : ℝ) * meanBj Ap Am j + (Am.card : ℝ) / (A.card : ℝ) * meanBj Am Ap j) := by
        simp only [μK, expOver, unanExpOver, Kof, Finset.mul_sum]
        have hswap : ∀ x ∈ A,
            (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
              ∑ B : Fin n → Bool, ∑ j ∈ Finset.univ \ S,
                flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0)) / ((Aopp x).card : ℝ) ^ M =
            ∑ j ∈ Finset.univ \ S, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M := by
          intro x _
          rw [Finset.sum_div]
          have h1 : ∀ (aux : Fin M → (Fin k → Bool)), ∑ B : Fin n → Bool, ∑ j ∈ Finset.univ \ S,
              flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0) =
              ∑ j ∈ Finset.univ \ S, ∑ B : Fin n → Bool,
                flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]
          rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j hj
          exact hBj_given_x x j (Finset.mem_sdiff.mp hj).2
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        rw [show ∑ x ∈ A, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M =
            ∑ x ∈ Ap ∪ Am, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M by rw [hpart]]
        rw [Finset.sum_union hdisj, add_div]
        have hp : (∑ x ∈ Ap, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M) / (A.card : ℝ) =
            (Ap.card : ℝ) / (A.card : ℝ) * meanBj Ap Am j := by
          have hc : ∀ x ∈ Ap, Aopp x = Am := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]
          simp only [meanBj]
          rw [div_mul_div_comm, mul_comm (Ap.card : ℝ), mul_div_mul_right _ _ hAp_pos.ne']
        have hm : (∑ x ∈ Am, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M) / (A.card : ℝ) =
            (Am.card : ℝ) / (A.card : ℝ) * meanBj Am Ap j := by
          have hc : ∀ x ∈ Am, Aopp x = Ap := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]
          simp only [meanBj]
          rw [div_mul_div_comm, mul_comm (Am.card : ℝ), mul_div_mul_right _ _ hAm_pos.ne']
        rw [hp, hm]
      rw [hsum_j]
      have hcard_sum : (Ap.card : ℝ) / (A.card : ℝ) + (Am.card : ℝ) / (A.card : ℝ) = 1 := by
        rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj, ← hpart, div_self hcard.ne']
      calc ∑ j ∈ Finset.univ \ S, ((Ap.card : ℝ) / (A.card : ℝ) * meanBj Ap Am j + (Am.card : ℝ) / (A.card : ℝ) * meanBj Am Ap j)
          ≤ ∑ _j ∈ Finset.univ \ S, (a + 6 * η) := by
            apply Finset.sum_le_sum; intro j hj
            have h1 := hmeanBj_le Ap Am (Or.inl ⟨rfl, rfl⟩) j (Finset.mem_sdiff.mp hj).2
            have h2 := hmeanBj_le Am Ap (Or.inr ⟨rfl, rfl⟩) j (Finset.mem_sdiff.mp hj).2
            have hp_nn : 0 ≤ (Ap.card : ℝ) / (A.card : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hm_nn : 0 ≤ (Am.card : ℝ) / (A.card : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith
        _ = ((Finset.univ \ S).card : ℝ) * (a + 6 * η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (a + 6 * η) := by
            gcongr; exact_mod_cast (Finset.card_le_univ _).trans (by simp)
        _ = (a + 6 * η) * (n : ℝ) := mul_comm _ _
    -- Variance bound: Var(K) ≤ n/4 + n^2 * (χ + 9 η + 36 η^2)
    have hVarK : expOver (fun _ B => (Kof B - μK) ^ 2) ≤
        (n : ℝ) / 4 + (n : ℝ) ^ 2 * (χ + 9 * η + 36 * η ^ 2) := by
      -- Law of total variance: E[(K - μK)^2] = ∑_{j, l ∉ S} Cov(B_j, B_l)
      -- For j = l: Cov(B_j, B_j) = p_j(1 - p_j) ≤ 1/4
      -- For j ≠ l: Cov(B_j, B_l) = p_+ Cov_+(B_j, B_l) + p_- Cov_-(B_j, B_l) + p_+ p_- (μ_{j,+} - μ_{j,-})(μ_{l,+} - μ_{l,-})
      --            ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 η + (1/4) * (12 η)^2 = |covMat (fun x j => bitSign (F x j)) A j l| + 9 η + 36 η^2!
      set pp := (Ap.card : ℝ) / (A.card : ℝ)
      set pm := (Am.card : ℝ) / (A.card : ℝ)
      have hppm : pp + pm = 1 := by
        simp only [pp, pm, ← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj, ← hpart, div_self hcard.ne']
      have hpp_nn : 0 ≤ pp := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpm_nn : 0 ≤ pm := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hppm_le : pp * pm ≤ 1 / 4 := by nlinarith [sq_nonneg (pp - 1 / 2)]
      let mj (j : Fin n) : ℝ := pp * meanBj Ap Am j + pm * meanBj Am Ap j
      have hvar_expand : expOver (fun _ B => (Kof B - μK) ^ 2) =
          ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
            (expOver (fun _ B => (if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) - mj j * mj l) := by
        have htot1 : expOver (fun _ _ => (1 : ℝ)) = 1 := by
          simp only [expOver, unanExpOver, mul_one, sum_flipWeight, Finset.sum_const, Fintype.card_piFinset,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          have h1 : ∀ x ∈ A, ((Aopp x).card : ℝ) ^ M / ((Aopp x).card : ℝ) ^ M = 1 :=
            fun x _ => div_self (pow_ne_zero M (hAopp_pos x).ne')
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hcard.ne']
        have hμK_eq : μK = ∑ j ∈ Finset.univ \ S, mj j := by
          simp only [μK, expOver, unanExpOver, Kof, Finset.mul_sum]
          have hswap : ∀ x ∈ A,
              (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
                ∑ B : Fin n → Bool, ∑ j ∈ Finset.univ \ S,
                  flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0)) / ((Aopp x).card : ℝ) ^ M =
              ∑ j ∈ Finset.univ \ S, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M := by
            intro x _
            have h1 : ∀ (aux : Fin M → (Fin k → Bool)), ∑ B : Fin n → Bool, ∑ j ∈ Finset.univ \ S,
                flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0) =
                ∑ j ∈ Finset.univ \ S, ∑ B : Fin n → Bool,
                  flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0) :=
              fun _ => Finset.sum_comm
            simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_div]
            apply Finset.sum_congr rfl; intro j hj
            exact hBj_given_x x j (Finset.mem_sdiff.mp hj).2
          rw [Finset.sum_congr rfl hswap, Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _
          rw [show ∑ x ∈ A, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M =
              ∑ x ∈ Ap ∪ Am, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M by rw [hpart]]
          rw [Finset.sum_union hdisj, add_div]
          have hp : (∑ x ∈ Ap, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M) / (A.card : ℝ) = pp * meanBj Ap Am j := by
            have hc : ∀ x ∈ Ap, Aopp x = Am := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
            rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]; simp only [pp, meanBj]
            rw [div_mul_div_comm, mul_comm (Ap.card : ℝ), mul_div_mul_right _ _ hAp_pos.ne']
          have hm : (∑ x ∈ Am, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M) / (A.card : ℝ) = pm * meanBj Am Ap j := by
            have hc : ∀ x ∈ Am, Aopp x = Ap := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
            rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]; simp only [pm, meanBj]
            rw [div_mul_div_comm, mul_comm (Am.card : ℝ), mul_div_mul_right _ _ hAm_pos.ne']
          rw [hp, hm]
        have hAopp_def : ∀ x : Fin k → Bool,
            (if x i = true then A.filter (fun y => y i = false) else A.filter (fun y => y i = true)) = Aopp x :=
          fun _ => rfl
        have hlin_var : expOver (fun _ B => (Kof B - μK) ^ 2) = expOver (fun _ B => (Kof B) ^ 2) - μK ^ 2 := by
          have hexp : ∀ B, (Kof B - μK) ^ 2 = (Kof B) ^ 2 - 2 * μK * Kof B + μK ^ 2 * 1 := fun _ => by ring
          dsimp only [expOver, unanExpOver]
          simp_rw [hAopp_def, hexp, mul_add, mul_sub]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div]
          have hpull1 : (∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
              ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * (2 * μK * Kof B)) /
              ((Aopp x).card : ℝ) ^ M) / (A.card : ℝ) = 2 * μK * μK := by
            have h1 : ∀ (x : Fin k → Bool) (aux : Fin M → (Fin k → Bool)) (B : Fin n → Bool),
                flipWeight (unanFlipProb F S a x aux) B * (2 * μK * Kof B) =
                2 * μK * (flipWeight (unanFlipProb F S a x aux) B * Kof B) := fun _ _ _ => by ring
            simp_rw [h1, ← Finset.mul_sum, mul_div_assoc]
            rw [← Finset.mul_sum, mul_div_assoc]; rfl
          have hpull2 : (∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
              ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * (μK ^ 2 * 1)) /
              ((Aopp x).card : ℝ) ^ M) / (A.card : ℝ) = μK ^ 2 * expOver (fun _ _ => 1) := by
            have h1 : ∀ (x : Fin k → Bool) (aux : Fin M → (Fin k → Bool)) (B : Fin n → Bool),
                flipWeight (unanFlipProb F S a x aux) B * (μK ^ 2 * 1) =
                μK ^ 2 * (flipWeight (unanFlipProb F S a x aux) B * 1) := fun _ _ _ => by ring
            simp_rw [h1, ← Finset.mul_sum, mul_div_assoc]
            rw [← Finset.mul_sum, mul_div_assoc]; rfl
          rw [hpull1, hpull2, htot1]; ring
        have hK2 : expOver (fun _ B => (Kof B) ^ 2) =
            ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
              expOver (fun _ B => (if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) := by
          have hsq : ∀ B : Fin n → Bool, (Kof B) ^ 2 =
              ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, (if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0) := by
            intro B; rw [sq]; simp only [Kof, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro l _; ring
          dsimp only [expOver, unanExpOver]
          simp_rw [hAopp_def, hsq, Finset.mul_sum]
          have h1 : ∀ (x : Fin k → Bool) (aux : Fin M → (Fin k → Bool)),
              ∑ B : Fin n → Bool, ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
              flipWeight (unanFlipProb F S a x aux) B * ((if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) =
              ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, ∑ B : Fin n → Bool,
                flipWeight (unanFlipProb F S a x aux) B * ((if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) := by
            intro x aux; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
          simp_rw [h1]
          have h2 : ∀ x, ∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
              ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, ∑ B : Fin n → Bool,
                flipWeight (unanFlipProb F S a x aux) B * ((if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) =
              ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, ∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
                ∑ B : Fin n → Bool,
                  flipWeight (unanFlipProb F S a x aux) B * ((if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) := by
            intro x; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
          simp_rw [h2, Finset.sum_div]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
        rw [hlin_var, hK2, hμK_eq, sq]
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hvar_expand]
      have hterm_le : ∀ j ∈ Finset.univ \ S, ∀ l ∈ Finset.univ \ S,
          expOver (fun _ B => (if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) - mj j * mj l ≤
          (if j = l then (1 / 4 : ℝ) else |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2) := by
        intro j hj l hl
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        have hlS : l ∉ S := (Finset.mem_sdiff.mp hl).2
        by_cases hjl : j = l
        · subst hjl; rw [if_pos rfl]
          have heq : expOver (fun _ B => (if B j then (1 : ℝ) else 0) * (if B j then (1 : ℝ) else 0)) = mj j := by
            have hsq : ∀ B : Fin n → Bool, (if B j then (1 : ℝ) else 0) * (if B j then (1 : ℝ) else 0) =
                if B j then (1 : ℝ) else 0 := fun B => by cases B j <;> simp
            simp only [expOver, unanExpOver, hsq]
            have h1 : ∀ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
                ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * (if B j then (1 : ℝ) else 0)) /
                ((Aopp x).card : ℝ) ^ M = a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M :=
              fun x _ => hBj_given_x x j hjS
            rw [Finset.sum_congr rfl h1]
            rw [show ∑ x ∈ A, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M =
                ∑ x ∈ Ap ∪ Am, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M by rw [hpart]]
            rw [Finset.sum_union hdisj, add_div]
            have hp : (∑ x ∈ Ap, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M) / (A.card : ℝ) = pp * meanBj Ap Am j := by
              have hc : ∀ x ∈ Ap, Aopp x = Am := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]; simp only [pp, meanBj]
              rw [div_mul_div_comm, mul_comm (Ap.card : ℝ), mul_div_mul_right _ _ hAp_pos.ne']
            have hm : (∑ x ∈ Am, a * (1 - bitSign (F x j) * μ1 (Aopp x) j) ^ M) / (A.card : ℝ) = pm * meanBj Am Ap j := by
              have hc : ∀ x ∈ Am, Aopp x = Ap := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]; simp only [pm, meanBj]
              rw [div_mul_div_comm, mul_comm (Am.card : ℝ), mul_div_mul_right _ _ hAm_pos.ne']
            rw [hp, hm]
          rw [heq]; nlinarith [sq_nonneg (mj j - 1 / 2)]
        · rw [if_neg hjl]
          have h12 : expOver (fun _ B => (if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) - mj j * mj l =
              pp * ((∑ x ∈ Ap, a ^ 2 * ((1 - bitSign (F x j) * μ1 Am j) * (1 - bitSign (F x l) * μ1 Am l) +
                bitSign (F x j) * bitSign (F x l) * covD Am j l) ^ M) / (Ap.card : ℝ) - meanBj Ap Am j * meanBj Ap Am l) +
              pm * ((∑ x ∈ Am, a ^ 2 * ((1 - bitSign (F x j) * μ1 Ap j) * (1 - bitSign (F x l) * μ1 Ap l) +
                bitSign (F x j) * bitSign (F x l) * covD Ap j l) ^ M) / (Am.card : ℝ) - meanBj Am Ap j * meanBj Am Ap l) +
              pp * pm * (meanBj Ap Am j - meanBj Am Ap j) * (meanBj Ap Am l - meanBj Am Ap l) := by
            simp only [expOver, unanExpOver]
            rw [Finset.sum_congr rfl (fun x _ => hBjl_given_x x j l hjS hlS hjl)]
            rw [show ∑ x ∈ A, a ^ 2 * ((1 - bitSign (F x j) * μ1 (Aopp x) j) * (1 - bitSign (F x l) * μ1 (Aopp x) l) +
                bitSign (F x j) * bitSign (F x l) * covD (Aopp x) j l) ^ M =
                ∑ x ∈ Ap ∪ Am, a ^ 2 * ((1 - bitSign (F x j) * μ1 (Aopp x) j) * (1 - bitSign (F x l) * μ1 (Aopp x) l) +
                bitSign (F x j) * bitSign (F x l) * covD (Aopp x) j l) ^ M by rw [hpart]]
            rw [Finset.sum_union hdisj, add_div]
            have hp : (∑ x ∈ Ap, a ^ 2 * ((1 - bitSign (F x j) * μ1 (Aopp x) j) * (1 - bitSign (F x l) * μ1 (Aopp x) l) +
                bitSign (F x j) * bitSign (F x l) * covD (Aopp x) j l) ^ M) / (A.card : ℝ) =
                pp * ((∑ x ∈ Ap, a ^ 2 * ((1 - bitSign (F x j) * μ1 Am j) * (1 - bitSign (F x l) * μ1 Am l) +
                bitSign (F x j) * bitSign (F x l) * covD Am j l) ^ M) / (Ap.card : ℝ)) := by
              have hc : ∀ x ∈ Ap, Aopp x = Am := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]; simp only [pp]
              rw [div_mul_div_comm, mul_comm (Ap.card : ℝ), mul_div_mul_right _ _ hAp_pos.ne']
            have hm : (∑ x ∈ Am, a ^ 2 * ((1 - bitSign (F x j) * μ1 (Aopp x) j) * (1 - bitSign (F x l) * μ1 (Aopp x) l) +
                bitSign (F x j) * bitSign (F x l) * covD (Aopp x) j l) ^ M) / (A.card : ℝ) =
                pm * ((∑ x ∈ Am, a ^ 2 * ((1 - bitSign (F x j) * μ1 Ap j) * (1 - bitSign (F x l) * μ1 Ap l) +
                bitSign (F x j) * bitSign (F x l) * covD Ap j l) ^ M) / (Am.card : ℝ)) := by
              have hc : ∀ x ∈ Am, Aopp x = Ap := fun x hx => by simp [Aopp, (Finset.mem_filter.mp hx).2]
              rw [Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]; simp only [pm]
              rw [div_mul_div_comm, mul_comm (Am.card : ℝ), mul_div_mul_right _ _ hAm_pos.ne']
            rw [hp, hm]; simp only [mj]
            have hpm_eq : pm = 1 - pp := by linarith
            rw [hpm_eq]; ring
          rw [h12]
          have hcp := (abs_le.mp (hcovB_slice Ap Am (Or.inl ⟨rfl, rfl⟩) j hjS l hlS hjl)).2
          have hcm := (abs_le.mp (hcovB_slice Am Ap (Or.inr ⟨rfl, rfl⟩) j hjS l hlS hjl)).2
          have hdj := hmeanBj_diff j hjS
          have hdl := hmeanBj_diff l hlS
          have hdiff_prod : (meanBj Ap Am j - meanBj Am Ap j) * (meanBj Ap Am l - meanBj Am Ap l) ≤ 144 * η ^ 2 := by
            calc _ ≤ |(meanBj Ap Am j - meanBj Am Ap j) * (meanBj Ap Am l - meanBj Am Ap l)| := le_abs_self _
              _ = |meanBj Ap Am j - meanBj Am Ap j| * |meanBj Ap Am l - meanBj Am Ap l| := abs_mul _ _
              _ ≤ (12 * η) * (12 * η) := mul_le_mul hdj hdl (abs_nonneg _) (by positivity)
              _ = 144 * η ^ 2 := by ring
          have h3 : pp * pm * (meanBj Ap Am j - meanBj Am Ap j) * (meanBj Ap Am l - meanBj Am Ap l) ≤ 36 * η ^ 2 := by
            rw [mul_assoc]
            have h1 := mul_le_mul_of_nonneg_left hdiff_prod (mul_nonneg hpp_nn hpm_nn)
            nlinarith only [h1, hppm_le, sq_nonneg η]
          have h1 := mul_le_mul_of_nonneg_left hcp hpp_nn
          have h2 := mul_le_mul_of_nonneg_left hcm hpm_nn
          have hsum12 : pp * (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η) +
              pm * (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η) =
              |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η := by
            rw [← add_mul, hppm, one_mul]
          linarith only [h1, h2, h3, hsum12]
      calc ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
            (expOver (fun _ B => (if B j then (1 : ℝ) else 0) * (if B l then (1 : ℝ) else 0)) - mj j * mj l)
          ≤ ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
              (if j = l then (1 / 4 : ℝ) else |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2) :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hterm_le j hj l hl
        _ ≤ ∑ j : Fin n, ∑ l : Fin n,
              ((if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2)) := by
            have hterm_nn : ∀ j l : Fin n,
                0 ≤ (if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2) := by
              intro j l
              have h1 : 0 ≤ (if j = l then (1 / 4 : ℝ) else 0) := by split_ifs <;> norm_num
              have h2 : 0 ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2 := by positivity
              linarith
            calc ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
                    (if j = l then (1 / 4 : ℝ) else |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2)
                ≤ ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
                    ((if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2)) := by
                  apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro l _
                  split_ifs
                  · have : 0 ≤ |covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2 := by positivity
                    linarith
                  · linarith
              _ ≤ ∑ j ∈ Finset.univ \ S, ∑ l : Fin n,
                    ((if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2)) := by
                  apply Finset.sum_le_sum; intro j _
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hterm_nn j l)
              _ ≤ ∑ j : Fin n, ∑ l : Fin n,
                    ((if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun j _ _ => Finset.sum_nonneg fun l _ => hterm_nn j l)
        _ = (n : ℝ) / 4 + ∑ j : Fin n, ∑ l : Fin n, |covMat (fun x j => bitSign (F x j)) A j l| + (n : ℝ) ^ 2 * (9 * η + 36 * η ^ 2) := by
            have hadd : ∑ j : Fin n, ∑ l : Fin n,
                ((if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2)) =
                (∑ j : Fin n, ∑ l : Fin n, (if j = l then (1 / 4 : ℝ) else 0)) +
                (∑ j : Fin n, ∑ l : Fin n, |covMat (fun x j => bitSign (F x j)) A j l|) +
                (∑ _j : Fin n, ∑ _l : Fin n, (9 * η + 36 * η ^ 2)) := by
              have h1 : ∀ j l : Fin n,
                  (if j = l then (1 / 4 : ℝ) else 0) + (|covMat (fun x j => bitSign (F x j)) A j l| + 9 * η + 36 * η ^ 2) =
                  ((if j = l then (1 / 4 : ℝ) else 0) + |covMat (fun x j => bitSign (F x j)) A j l|) + (9 * η + 36 * η ^ 2) :=
                fun _ _ => by ring
              simp_rw [h1, Finset.sum_add_distrib]
            rw [hadd]
            have hdiag : ∑ j : Fin n, ∑ l : Fin n, (if j = l then (1 / 4 : ℝ) else 0) = (n : ℝ) / 4 := by
              simp [Finset.sum_ite_eq]; ring
            have hconst : ∑ _j : Fin n, ∑ _l : Fin n, (9 * η + 36 * η ^ 2) = (n : ℝ) ^ 2 * (9 * η + 36 * η ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
            rw [hdiag, hconst]
        _ ≤ (n : ℝ) / 4 + (n : ℝ) ^ 2 * (χ + 9 * η + 36 * η ^ 2) := by
            have hcov_sum : ∑ j : Fin n, ∑ l : Fin n, |covMat (fun x j => bitSign (F x j)) A j l| ≤ (n : ℝ) ^ 2 * χ := by
              rwa [div_le_iff₀ (sq_pos_of_pos hn_pos), mul_comm] at hcov_avg
            nlinarith
    -- Chebyshev at distance (γ/2 - 6η) n ≥ γ n / 4
    have hdist_pos : 0 < γ * (n : ℝ) / 4 := by positivity
    have hpt_cheb : ∀ (x : Fin k → Bool) (B : Fin n → Bool),
        (γ * (n : ℝ) / 4) ^ 2 * (if (a + γ / 2) * (n : ℝ) < Kof B then (1 : ℝ) else 0) ≤
        (Kof B - μK) ^ 2 := by
      intro _ B; split_ifs with hK
      · rw [mul_one]
        have hdiff : γ * (n : ℝ) / 4 ≤ Kof B - μK := by nlinarith
        nlinarith
      · rw [mul_zero]; exact sq_nonneg _
    have hcheb : (γ * (n : ℝ) / 4) ^ 2 *
        expOver (fun _ B => if (a + γ / 2) * (n : ℝ) < Kof B then 1 else 0) ≤
        expOver (fun _ B => (Kof B - μK) ^ 2) := by
      dsimp only [expOver, unanExpOver]
      simp_rw [show ∀ x : Fin k → Bool,
        (if x i = true then A.filter (fun y => y i = false) else A.filter (fun y => y i = true)) = Aopp x from fun _ => rfl]
      rw [← mul_div_assoc ((γ * (n : ℝ) / 4) ^ 2)]
      apply div_le_div_of_nonneg_right _ hcard.le
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro x _
      rw [← mul_div_assoc ((γ * (n : ℝ) / 4) ^ 2)]
      apply div_le_div_of_nonneg_right _ (pow_nonneg (hAopp_pos x).le M)
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro aux _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro B _
      have hw := flipWeight_nonneg (hp_bds x aux) B
      have h1 := mul_le_mul_of_nonneg_left (hpt_cheb x B) hw
      linarith
    have hdiv_eq : ((n : ℝ) / 4 + (n : ℝ) ^ 2 * (χ + 9 * η + 36 * η ^ 2)) / (γ * (n : ℝ) / 4) ^ 2 =
        (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 := by
      field_simp [hn_pos.ne', hγ0.ne']; ring
    calc expOver (fun _ B => if (a + γ / 2) * (n : ℝ) < Kof B then 1 else 0)
        ≤ expOver (fun _ B => (Kof B - μK) ^ 2) / (γ * (n : ℝ) / 4) ^ 2 :=
          (le_div_iff₀' (sq_pos_of_pos hdist_pos)).mpr hcheb
      _ ≤ ((n : ℝ) / 4 + (n : ℝ) ^ 2 * (χ + 9 * η + 36 * η ^ 2)) / (γ * (n : ℝ) / 4) ^ 2 :=
          div_le_div_of_nonneg_right hVarK (sq_pos_of_pos hdist_pos).le
      _ = (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 := hdiv_eq
  -- Parts (2) & (3): Triple idealization via Lemma 7 (`lem_tv_ideal`) and Lemma 6 (`lem_M123_low_order_zero`)
  -- Helper: on any 3-tuple (j0, j1, j2) in S^c (not necessarily distinct for Part 2!),
  -- define the empirical triple laws Ppos, Pneg on Fin 3 → Bool and idealize them via lem_tv_ideal!
  have htriple_ideal : ∀ (j0 j1 j2 : Fin n), j0 ∉ S → j1 ∉ S → j2 ∉ S →
      let coords : Fin 3 → Fin n := ![j0, j1, j2]
      let Ppos : (Fin 3 → Bool) → ℝ := fun y =>
        ((Ap.filter fun x => ∀ r : Fin 3, F x (coords r) = y r).card : ℝ) / (Ap.card : ℝ)
      let Pneg : (Fin 3 → Bool) → ℝ := fun y =>
        ((Am.filter fun x => ∀ r : Fin 3, F x (coords r) = y r).card : ℝ) / (Am.card : ℝ)
      (∃ (P0 : (Fin 3 → Bool) → ℝ) (t : ℝ),
        (∀ y, 0 ≤ P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r)) ∧
        (∀ y, 0 ≤ P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r)) ∧
        (∑ y : Fin 3 → Bool, P0 y = 1) ∧
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Ppos y - (P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η ∧
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Pneg y - (P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η) ∧
      (∀ (P0 : (Fin 3 → Bool) → ℝ) (t : ℝ),
        (∀ y, 0 ≤ P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r)) →
        (∀ y, 0 ≤ P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r)) →
        (∑ y : Fin 3 → Bool, P0 y = 1) →
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Ppos y - (P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η →
        (1 / 2 : ℝ) * (∑ y : Fin 3 → Bool, |Pneg y - (P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r))|) ≤ 36 * η →
        ∀ T : Finset (Fin 3), 1 ≤ T.card →
          (∀ r1 ∈ T, ∀ r2 ∈ T, coords r1 = coords r2 → r1 = r2) →
          |expOver (fun x B => bitSign (x i) * ∏ r ∈ T, bitSign (unanCorruptWord F S x B (coords r))) -
            unanimousTripleCorr M a
              (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
              (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
              (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
              (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t T| ≤ 300 * η) := by
    intro j0 j1 j2 hj0 hj1 hj2 coords Ppos Pneg
    -- Verify Ppos, Pneg are probability laws on Fin 3 → Bool with 1- and 2-way moment diff ≤ 4 * (2 η)
    have hPpos_nn : ∀ y, 0 ≤ Ppos y := fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hPneg_nn : ∀ y, 0 ≤ Pneg y := fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hPpos_sum : ∑ y : Fin 3 → Bool, Ppos y = 1 := by
      simp only [Ppos, ← Finset.sum_div, ← Nat.cast_sum]
      have hfib : ∑ y : Fin 3 → Bool, (Ap.filter fun x => ∀ r : Fin 3, F x (coords r) = y r).card = Ap.card := by
        simpa [funext_iff] using Finset.sum_card_fiberwise_eq_card_filter (s := Ap) (t := Finset.univ)
          (g := fun x r => F x (coords r))
      rw [hfib, div_self hAp_pos.ne']
    have hPneg_sum : ∑ y : Fin 3 → Bool, Pneg y = 1 := by
      simp only [Pneg, ← Finset.sum_div, ← Nat.cast_sum]
      have hfib : ∑ y : Fin 3 → Bool, (Am.filter fun x => ∀ r : Fin 3, F x (coords r) = y r).card = Am.card := by
        simpa [funext_iff] using Finset.sum_card_fiberwise_eq_card_filter (s := Am) (t := Finset.univ)
          (g := fun x r => F x (coords r))
      rw [hfib, div_self hAm_pos.ne']
    have hP_expect : ∀ (D : Finset (Fin k → Bool)) (g : (Fin 3 → Bool) → ℝ),
        (∑ y : Fin 3 → Bool, ((D.filter fun x => ∀ r : Fin 3, F x (coords r) = y r).card : ℝ) / (D.card : ℝ) * g y) =
        (∑ x ∈ D, g (fun r => F x (coords r))) / (D.card : ℝ) := by
      intro D g
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x r => F x (coords r)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro y _
      have h1 : (D.filter fun x => (fun r => F x (coords r)) = y) =
          D.filter fun x => ∀ r : Fin 3, F x (coords r) = y r := by ext x; simp [funext_iff]
      rw [h1]
      have hc : ∀ x ∈ D.filter (fun x => ∀ r : Fin 3, F x (coords r) = y r),
          g (fun r => F x (coords r)) = g y := fun x hx => by congr 1; ext r; exact (Finset.mem_filter.mp hx).2 r
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hlow_diff : ∀ U : Finset (Fin 3), 1 ≤ U.card → U.card ≤ 2 →
        |∑ y : Fin 3 → Bool, Ppos y * ∏ r ∈ U, bitSign (y r) -
         ∑ y : Fin 3 → Bool, Pneg y * ∏ r ∈ U, bitSign (y r)| ≤ 4 * (2 * η) := by
      intro U hU1 hU2
      rw [hP_expect Ap, hP_expect Am]
      have hU_case : (fun x => ∏ r ∈ U, bitSign (F x (coords r))) = (fun _ => (1 : ℝ)) ∨
          ∃ V : Finset (Fin n), 1 ≤ V.card ∧ V.card ≤ 2 ∧ Disjoint V S ∧
            ∀ x, ∏ r ∈ U, bitSign (F x (coords r)) = ∏ j ∈ V, bitSign (F x j) := by
        interval_cases hUc : U.card
        · rcases Finset.card_eq_one.mp hUc with ⟨r, rfl⟩
          right; refine ⟨{coords r}, by simp, by simp, ?_, fun x => by simp⟩
          rw [Finset.disjoint_singleton_left]; fin_cases r <;> assumption
        · rcases Finset.card_eq_two.mp hUc with ⟨r1, r2, hne, rfl⟩
          by_cases hceq : coords r1 = coords r2
          · left; ext x; rw [Finset.prod_pair hne, hceq]; cases F x (coords r2) <;> simp [bitSign]
          · right; refine ⟨{coords r1, coords r2}, by rw [Finset.card_pair hceq]; omega,
              by rw [Finset.card_pair hceq], ?_, fun x => by rw [Finset.prod_pair hne, Finset.prod_pair hceq]⟩
            rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · fin_cases r1 <;> assumption
            · fin_cases r2 <;> assumption
      rcases hU_case with hconst | ⟨V, hV1, hV2, hVdisj, hVeq⟩
      · have hc : ∀ x, ∏ r ∈ U, bitSign (F x (coords r)) = 1 := fun x => congrFun hconst x
        simp_rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hAp_pos.ne', div_self hAm_pos.ne',
          sub_self, abs_zero]
        positivity
      · simp_rw [hVeq]
        have h := hmom (fun x => ∏ j ∈ V, bitSign (F x j))
          (fun x _ => by
            rw [Finset.abs_prod]
            have h1 : ∀ j ∈ V, |bitSign (F x j)| = 1 := fun j _ => by cases F x j <;> simp [bitSign]
            rw [Finset.prod_congr rfl h1, Finset.prod_const_one])
          (hno_corr V hV1 hV2 hVdisj)
        exact h.2.2
    -- Apply Lemma 7 (`lem_tv_ideal`) with η' = 2 η ≤ 1/24 for the existential part!
    refine ⟨?_, ?_⟩
    · obtain ⟨PbarPos, PbarNeg, hbp_nn, hbp_sum, hbn_nn, hbn_sum, hlow_eq, htv_p, htv_n⟩ :=
        lem_tv_ideal Ppos Pneg hPpos_nn hPpos_sum hPneg_nn hPneg_sum (η := 2 * η) (by positivity) (by linarith) hlow_diff
      let P0 : (Fin 3 → Bool) → ℝ := fun y => (PbarPos y + PbarNeg y) / 2
      let t : ℝ := (∑ y, PbarPos y * ∏ r : Fin 3, bitSign (y r) - ∑ y, PbarNeg y * ∏ r : Fin 3, bitSign (y r)) / 2
      have hdiff_eq : ∀ y : Fin 3 → Bool, PbarPos y - PbarNeg y = (t / 4) * ∏ r : Fin 3, bitSign (y r) := by
        -- Expand PbarPos - PbarNeg in the 8-element Walsh basis on Fin 3 → Bool
        have h0 : ∑ x : Fin 3 → Bool, (PbarPos x - PbarNeg x) = 0 := by
          rw [Finset.sum_sub_distrib, hbp_sum, hbn_sum, sub_self]
        have h1 : ∀ r : Fin 3, ∑ x : Fin 3 → Bool, (PbarPos x - PbarNeg x) * bitSign (x r) = 0 := by
          intro r
          have := hlow_eq {r} (by simp) (by simp)
          simp only [Finset.prod_singleton] at this
          simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
        have h2 : ∀ r1 r2 : Fin 3, r1 ≠ r2 →
            ∑ x : Fin 3 → Bool, (PbarPos x - PbarNeg x) * bitSign (x r1) * bitSign (x r2) = 0 := by
          intro r1 r2 hne
          have := hlow_eq {r1, r2} (by rw [Finset.card_pair hne]; omega) (by rw [Finset.card_pair hne])
          simp only [Finset.prod_pair hne] at this
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc] at this ⊢; linarith
        have h10 := h1 0; have h11 := h1 1; have h12 := h1 2
        have h201 := h2 0 1 (by decide); have h202 := h2 0 2 (by decide); have h212 := h2 1 2 (by decide)
        rw [sum_fin3_bool] at h0 h10 h11 h12 h201 h202 h212
        simp [bitSign] at h10 h11 h12 h201 h202 h212
        have ht_exp : t = (∑ x : Fin 3 → Bool, (PbarPos x - PbarNeg x) * (bitSign (x 0) * bitSign (x 1) * bitSign (x 2))) / 2 := by
          simp only [t, ← Finset.sum_sub_distrib, ← sub_mul, Fin.prod_univ_three]
        rw [sum_fin3_bool] at ht_exp
        simp [bitSign] at ht_exp
        intro y
        have hy : y = ![y 0, y 1, y 2] := by ext r; fin_cases r <;> rfl
        rw [hy, Fin.prod_univ_three]
        cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [bitSign] <;> linarith
      have hbp_eq : ∀ y, P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r) = PbarPos y := fun y => by
        have := hdiff_eq y; simp only [P0]; linarith
      have hbn_eq : ∀ y, P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r) = PbarNeg y := fun y => by
        have := hdiff_eq y; simp only [P0]; linarith
      have hP0_sum : ∑ y : Fin 3 → Bool, P0 y = 1 := by
        simp only [P0, ← Finset.sum_div, Finset.sum_add_distrib, hbp_sum, hbn_sum]; norm_num
      refine ⟨P0, t, fun y => by rw [hbp_eq y]; exact hbp_nn y, fun y => by rw [hbn_eq y]; exact hbn_nn y,
        hP0_sum, ?_, ?_⟩
      · simp_rw [hbp_eq]; linarith
      · simp_rw [hbn_eq]; linarith
    intro P0 t hPbar_pos hPbar_neg hP0_sum hTV_pos hTV_neg T hT1 hinj
    -- For each T ⊆ Fin 3, the adversary's correlation depends only on the (M+1)-fold product law
    -- of (Ppos, Pneg) vs (PbarPos, PbarNeg), plus the slight target bias |E_A[Z]| ≤ η!
    let PbarPos (y : Fin 3 → Bool) : ℝ := P0 y + (t / 8) * ∏ r : Fin 3, bitSign (y r)
    let PbarNeg (y : Fin 3 → Bool) : ℝ := P0 y - (t / 8) * ∏ r : Fin 3, bitSign (y r)
    have hPbarPos_sum : ∑ y : Fin 3 → Bool, PbarPos y = 1 := by
      simp only [PbarPos, Finset.sum_add_distrib, hP0_sum, ← Finset.mul_sum]
      have h0 : ∑ y : Fin 3 → Bool, ∏ r : Fin 3, bitSign (y r) = 0 := by
        have h1 : ∀ y : Fin 3 → Bool, ∏ r : Fin 3, bitSign (y r) = bitSign (y 0) * bitSign (y 1) * bitSign (y 2) :=
          fun y => by rw [Fin.prod_univ_three]
        simp_rw [h1]
        let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
          { toFun := fun p => ![p.1, p.2.1, p.2.2], invFun := fun f => (f 0, f 1, f 2),
            left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun f => by ext r; fin_cases r <;> rfl }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp [e, Fintype.sum_prod_type, Fintype.sum_bool, bitSign]
      rw [h0, mul_zero, add_zero]
    have hPbarNeg_sum : ∑ y : Fin 3 → Bool, PbarNeg y = 1 := by
      simp only [PbarNeg, Finset.sum_sub_distrib, hP0_sum, ← Finset.mul_sum]
      have h0 : ∑ y : Fin 3 → Bool, ∏ r : Fin 3, bitSign (y r) = 0 := by
        have h1 : ∀ y : Fin 3 → Bool, ∏ r : Fin 3, bitSign (y r) = bitSign (y 0) * bitSign (y 1) * bitSign (y 2) :=
          fun y => by rw [Fin.prod_univ_three]
        simp_rw [h1]
        let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
          { toFun := fun p => ![p.1, p.2.1, p.2.2], invFun := fun f => (f 0, f 1, f 2),
            left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun f => by ext r; fin_cases r <;> rfl }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp [e, Fintype.sum_prod_type, Fintype.sum_bool, bitSign]
      rw [h0, mul_zero, sub_zero]
    -- Kernel value g_T(y0, aux) ∈ [-1, 1]
    let gT (y0 : Fin 3 → Bool) (aux : Fin M → (Fin 3 → Bool)) : ℝ :=
      ∏ r ∈ T, bitSign (y0 r) * (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))
    have hgT_le1 : ∀ y0 aux, |gT y0 aux| ≤ 1 := by
      intro y0 aux; simp only [gT, Finset.abs_prod]
      have hle : ∀ r ∈ T, |bitSign (y0 r) * (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))| ≤ 1 := by
        intro r _
        rw [abs_mul]; have hbs : |bitSign (y0 r)| = 1 := by cases y0 r <;> simp [bitSign]
        rw [hbs, one_mul]; split_ifs
        · have hnn : 0 ≤ (2 : ℝ) ^ M * a := by positivity
          rw [abs_le]; constructor <;> linarith
        · norm_num
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hle
    -- Product-law L1 subadditivity: ∑_{y0, aux} |P y0 ∏_m Q (aux m) - P' y0 ∏_m Q' (aux m)| ≤ ∑ |P - P'| + M * ∑ |Q - Q'|
    have hprod_l1 : ∀ (P P' Q Q' : (Fin 3 → Bool) → ℝ),
        (∀ y, 0 ≤ P y) → (∀ y, 0 ≤ P' y) → (∀ y, 0 ≤ Q y) → (∀ y, 0 ≤ Q' y) →
        (∑ y, P y = 1) → (∑ y, P' y = 1) → (∑ y, Q y = 1) → (∑ y, Q' y = 1) →
        ∑ y0 : Fin 3 → Bool, ∑ aux : Fin M → (Fin 3 → Bool),
          |P y0 * (∏ m : Fin M, Q (aux m)) - P' y0 * (∏ m : Fin M, Q' (aux m))| ≤
        (∑ y, |P y - P' y|) + (M : ℝ) * (∑ y, |Q y - Q' y|) := by
      intro P P' Q Q' hP hP' hQ hQ' hPs hP's hQs hQ's
      -- First prove for M-fold product ∑_aux |∏_m Q(aux m) - ∏_m Q'(aux m)| ≤ M * ∑ |Q - Q'|
      have hM_l1 : ∀ (m : ℕ),
          ∑ aux : Fin m → (Fin 3 → Bool), |∏ r : Fin m, Q (aux r) - ∏ r : Fin m, Q' (aux r)| ≤
          (m : ℝ) * ∑ y, |Q y - Q' y| := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          let e : ((Fin 3 → Bool) × (Fin m → (Fin 3 → Bool))) ≃ (Fin (m + 1) → (Fin 3 → Bool)) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun f => (f 0, fun r => f r.succ)
              left_inv := fun ⟨_, _⟩ => by ext <;> simp
              right_inv := fun f => by ext r; refine Fin.cases ?_ ?_ r <;> simp }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have hstep : ∀ (y : Fin 3 → Bool) (f : Fin m → (Fin 3 → Bool)),
              |Q y * (∏ r : Fin m, Q (f r)) - Q' y * (∏ r : Fin m, Q' (f r))| ≤
              |Q y - Q' y| * (∏ r : Fin m, Q (f r)) + Q' y * |∏ r : Fin m, Q (f r) - ∏ r : Fin m, Q' (f r)| := by
            intro y f
            have hre : Q y * (∏ r : Fin m, Q (f r)) - Q' y * (∏ r : Fin m, Q' (f r)) =
                (Q y - Q' y) * (∏ r : Fin m, Q (f r)) + Q' y * (∏ r : Fin m, Q (f r) - ∏ r : Fin m, Q' (f r)) := by ring
            rw [hre]
            calc _ ≤ |(Q y - Q' y) * (∏ r : Fin m, Q (f r))| + |Q' y * (∏ r : Fin m, Q (f r) - ∏ r : Fin m, Q' (f r))| :=
                  abs_add_le _ _
              _ = |Q y - Q' y| * (∏ r : Fin m, Q (f r)) + Q' y * |∏ r : Fin m, Q (f r) - ∏ r : Fin m, Q' (f r)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ => hQ (f r)), abs_of_nonneg (hQ' y)]
          have hsumQ : ∑ f : Fin m → (Fin 3 → Bool), ∏ r : Fin m, Q (f r) = 1 := by
            rw [← Fintype.prod_sum (fun (_ : Fin m) y => Q y)]; simp [hQs]
          calc ∑ y : Fin 3 → Bool, ∑ f : Fin m → (Fin 3 → Bool),
                |Q y * (∏ r : Fin m, Q (f r)) - Q' y * (∏ r : Fin m, Q' (f r))|
              ≤ ∑ y : Fin 3 → Bool, ∑ f : Fin m → (Fin 3 → Bool),
                  (|Q y - Q' y| * (∏ r : Fin m, Q (f r)) + Q' y * |∏ r : Fin m, Q (f r) - ∏ r : Fin m, Q' (f r)|) :=
                Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun f _ => hstep y f
            _ = (∑ y, |Q y - Q' y|) * 1 + 1 * (∑ f : Fin m → (Fin 3 → Bool), |∏ r : Fin m, Q (f r) - ∏ r : Fin m, Q' (f r)|) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumQ, ← Finset.sum_mul, hQ's]
            _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ y, |Q y - Q' y| := by push_cast; linarith
      have hsumQ : ∑ aux : Fin M → (Fin 3 → Bool), ∏ m : Fin M, Q (aux m) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin M) y => Q y)]; simp [hQs]
      have hstep : ∀ (y0 : Fin 3 → Bool) (aux : Fin M → (Fin 3 → Bool)),
          |P y0 * (∏ m : Fin M, Q (aux m)) - P' y0 * (∏ m : Fin M, Q' (aux m))| ≤
          |P y0 - P' y0| * (∏ m : Fin M, Q (aux m)) + P' y0 * |∏ m : Fin M, Q (aux m) - ∏ m : Fin M, Q' (aux m)| := by
        intro y0 aux
        have hre : P y0 * (∏ m : Fin M, Q (aux m)) - P' y0 * (∏ m : Fin M, Q' (aux m)) =
            (P y0 - P' y0) * (∏ m : Fin M, Q (aux m)) + P' y0 * (∏ m : Fin M, Q (aux m) - ∏ m : Fin M, Q' (aux m)) := by ring
        rw [hre]
        calc _ ≤ |(P y0 - P' y0) * (∏ m : Fin M, Q (aux m))| + |P' y0 * (∏ m : Fin M, Q (aux m) - ∏ m : Fin M, Q' (aux m))| :=
              abs_add_le _ _
          _ = |P y0 - P' y0| * (∏ m : Fin M, Q (aux m)) + P' y0 * |∏ m : Fin M, Q (aux m) - ∏ m : Fin M, Q' (aux m)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun m _ => hQ (aux m)), abs_of_nonneg (hP' y0)]
      calc ∑ y0 : Fin 3 → Bool, ∑ aux : Fin M → (Fin 3 → Bool),
              |P y0 * (∏ m : Fin M, Q (aux m)) - P' y0 * (∏ m : Fin M, Q' (aux m))|
          ≤ ∑ y0 : Fin 3 → Bool, ∑ aux : Fin M → (Fin 3 → Bool),
              (|P y0 - P' y0| * (∏ m : Fin M, Q (aux m)) + P' y0 * |∏ m : Fin M, Q (aux m) - ∏ m : Fin M, Q' (aux m)|) :=
            Finset.sum_le_sum fun y0 _ => Finset.sum_le_sum fun aux _ => hstep y0 aux
        _ = (∑ y0 : Fin 3 → Bool, |P y0 - P' y0|) * 1 +
            1 * (∑ aux : Fin M → (Fin 3 → Bool), |∏ m : Fin M, Q (aux m) - ∏ m : Fin M, Q' (aux m)|) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumQ, ← Finset.sum_mul, hP's]
        _ ≤ (∑ y : Fin 3 → Bool, |P y - P' y|) + (M : ℝ) * (∑ y : Fin 3 → Bool, |Q y - Q' y|) := by
            linarith [hM_l1 M]
    -- Evaluate the inner B-sum for any x and aux
    have hcoords_notS : ∀ r : Fin 3, coords r ∉ S := fun r => by fin_cases r <;> assumption
    have hinner_B : ∀ (x : Fin k → Bool) (aux : Fin M → (Fin k → Bool)),
        ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B *
          (bitSign (x i) * ∏ r ∈ T, bitSign (unanCorruptWord F S x B (coords r))) =
        bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r)) := by
      intro x aux
      have hfactor : ∀ B : Fin n → Bool,
          flipWeight (unanFlipProb F S a x aux) B *
            (bitSign (x i) * ∏ r ∈ T, bitSign (unanCorruptWord F S x B (coords r))) =
          bitSign (x i) * (flipWeight (unanFlipProb F S a x aux) B *
            ∏ j ∈ T.image coords, bitSign (unanCorruptWord F S x B j)) := by
        intro B
        rw [Finset.prod_image hinj]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      have hsub : ∀ B : Fin n → Bool,
          ∏ j ∈ T.image coords, bitSign (unanCorruptWord F S x B j) =
          ∏ j ∈ T.image coords, (if B j then -bitSign (F x j) else bitSign (F x j)) := by
        intro B; apply Finset.prod_congr rfl; intro j hj
        rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
        unfold unanCorruptWord; rw [if_neg (hcoords_notS r)]
        cases F x (coords r) <;> cases B (coords r) <;> simp [bitSign]
      simp_rw [hsub]
      rw [sum_flipWeight_mul_prod (unanFlipProb F S a x aux) (T.image coords)
        (fun j b => if b then -bitSign (F x j) else bitSign (F x j))]
      rw [Finset.prod_image hinj]
      apply Finset.prod_congr rfl; intro r _
      unfold unanFlipProb; rw [if_neg (hcoords_notS r)]
      simp only [ite_true, ite_false, Bool.false_eq_true]; ring
    -- Push-forward helper: averaging over (x ∈ D, aux ∈ Dopp^M) equals expectation under empirical laws
    have hpush : ∀ (D Dopp : Finset (Fin k → Bool)), D.Nonempty → Dopp.Nonempty →
        (∑ x ∈ D, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp),
          gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Dopp.card : ℝ) ^ M) / (D.card : ℝ) =
        ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
          (((D.filter fun x => ∀ r : Fin 3, F x (coords r) = y0 r).card : ℝ) / (D.card : ℝ)) *
          (∏ m : Fin M, ((Dopp.filter fun z => ∀ r : Fin 3, F z (coords r) = yaux m r).card : ℝ) / (Dopp.card : ℝ)) *
          gT y0 yaux := by
      intro D Dopp hD hDopp
      have hDc : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
      have hDoppc : (0 : ℝ) < (Dopp.card : ℝ) := Nat.cast_pos.mpr hDopp.card_pos
      have haux_push : ∀ (y0 : Fin 3 → Bool),
          (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp), gT y0 (fun m r => F (aux m) (coords r))) / (Dopp.card : ℝ) ^ M =
          ∑ yaux : Fin M → (Fin 3 → Bool),
            (∏ m : Fin M, ((Dopp.filter fun z => ∀ r : Fin 3, F z (coords r) = yaux m r).card : ℝ) / (Dopp.card : ℝ)) *
            gT y0 yaux := by
        intro y0
        have hfib : ∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp), gT y0 (fun m r => F (aux m) (coords r)) =
            ∑ yaux : Fin M → (Fin 3 → Bool),
              ((Fintype.piFinset (fun m : Fin M => Dopp.filter fun z => ∀ r : Fin 3, F z (coords r) = yaux m r)).card : ℝ) *
              gT y0 yaux := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := fun (aux : Fin M → (Fin k → Bool)) (m : Fin M) (r : Fin 3) => F (aux m) (coords r))
            (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro yaux _
          have hfilt : (Fintype.piFinset (fun _ : Fin M => Dopp)).filter
              (fun aux => (fun m r => F (aux m) (coords r)) = yaux) =
              Fintype.piFinset (fun m : Fin M => Dopp.filter fun z => ∀ r : Fin 3, F z (coords r) = yaux m r) := by
            ext aux; simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
            constructor
            · rintro ⟨h1, h2⟩ m; exact ⟨h1 m, fun r => h2 m r⟩
            · intro h; exact ⟨fun m => (h m).1, fun m r => (h m).2 r⟩
          rw [hfilt]
          have hcongr : ∀ aux ∈ Fintype.piFinset (fun m : Fin M => Dopp.filter fun z => ∀ r : Fin 3, F z (coords r) = yaux m r),
              gT y0 (fun m r => F (aux m) (coords r)) = gT y0 yaux := by
            intro aux haux; congr 1; ext m r
            exact ((Finset.mem_filter.mp ((Fintype.mem_piFinset.mp haux) m)).2 r)
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hfib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro yaux _
        rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, mul_div_right_comm]
      have hfibx : ∑ x ∈ D, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp),
            gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Dopp.card : ℝ) ^ M =
          ∑ y0 : Fin 3 → Bool,
            ((D.filter fun x => ∀ r : Fin 3, F x (coords r) = y0 r).card : ℝ) *
            ((∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp),
              gT y0 (fun m r => F (aux m) (coords r))) / (Dopp.card : ℝ) ^ M) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
          (g := fun (x : Fin k → Bool) (r : Fin 3) => F x (coords r)) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro y0 _
        have hfilt : D.filter (fun x => (fun r => F x (coords r)) = y0) =
            D.filter (fun x => ∀ r : Fin 3, F x (coords r) = y0 r) := by
          ext x; simp [funext_iff]
        rw [hfilt]
        have hcongr : ∀ x ∈ D.filter (fun x => ∀ r : Fin 3, F x (coords r) = y0 r),
            (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp),
              gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Dopp.card : ℝ) ^ M =
            (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Dopp),
              gT y0 (fun m r => F (aux m) (coords r))) / (Dopp.card : ℝ) ^ M := by
          intro x hx
          have hfx : (fun r => F x (coords r)) = y0 := funext (Finset.mem_filter.mp hx).2
          rw [hfx]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hfibx, Finset.sum_div]
      apply Finset.sum_congr rfl; intro y0 _
      rw [haux_push y0, mul_div_right_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro yaux _; ring
    -- Split expOver into Ap and Am
    let Epos := ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
      Ppos y0 * (∏ m : Fin M, Pneg (yaux m)) * gT y0 yaux
    let Eneg := ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
      Pneg y0 * (∏ m : Fin M, Ppos (yaux m)) * gT y0 yaux
    let EbarPos := ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
      PbarPos y0 * (∏ m : Fin M, PbarNeg (yaux m)) * gT y0 yaux
    let EbarNeg := ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
      PbarNeg y0 * (∏ m : Fin M, PbarPos (yaux m)) * gT y0 yaux
    let pp : ℝ := (Ap.card : ℝ) / (A.card : ℝ)
    let pm : ℝ := (Am.card : ℝ) / (A.card : ℝ)
    have hexp_eq : expOver (fun x B => bitSign (x i) * ∏ r ∈ T, bitSign (unanCorruptWord F S x B (coords r))) =
        pp * Epos - pm * Eneg := by
      simp only [expOver, unanExpOver]
      simp_rw [hinner_B]
      rw [show ∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
            bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) /
            ((Aopp x).card : ℝ) ^ M =
          ∑ x ∈ Ap ∪ Am, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
            bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) /
            ((Aopp x).card : ℝ) ^ M by rw [hpart]]
      rw [Finset.sum_union hdisj, add_div]
      have hAp_term : (∑ x ∈ Ap, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
            bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) /
            ((Aopp x).card : ℝ) ^ M) / (A.card : ℝ) = pp * Epos := by
        have hcongr : ∀ x ∈ Ap,
            (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
              bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) /
              ((Aopp x).card : ℝ) ^ M =
            (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Am),
              gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Am.card : ℝ) ^ M := by
          intro x hx
          have hxi : x i = false := (Finset.mem_filter.mp hx).2
          simp [Aopp, hxi, bitSign]
        rw [Finset.sum_congr rfl hcongr]
        have hp := hpush Ap Am hAp_ne hAm_ne
        simp only [pp, Epos, Ppos, Pneg]
        calc _ = ((Ap.card : ℝ) / (A.card : ℝ)) *
              ((∑ x ∈ Ap, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Am),
                gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Am.card : ℝ) ^ M) / (Ap.card : ℝ)) := by
              rw [div_mul_div_comm, mul_comm (Ap.card : ℝ), mul_div_mul_right _ _ hAp_pos.ne']
          _ = _ := by rw [hp]
      have hAm_term : (∑ x ∈ Am, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
            bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) /
            ((Aopp x).card : ℝ) ^ M) / (A.card : ℝ) = -(pm * Eneg) := by
        have hcongr : ∀ x ∈ Am,
            (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
              bitSign (x i) * gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) /
              ((Aopp x).card : ℝ) ^ M =
            -((∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Ap),
              gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Ap.card : ℝ) ^ M) := by
          intro x hx
          have hxi : x i = true := (Finset.mem_filter.mp hx).2
          simp [Aopp, hxi, bitSign, Finset.sum_neg_distrib, neg_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib, neg_div]
        have hm := hpush Am Ap hAm_ne hAp_ne
        simp only [pm, Eneg, Ppos, Pneg]
        congr 1
        calc _ = ((Am.card : ℝ) / (A.card : ℝ)) *
              ((∑ x ∈ Am, (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Ap),
                gT (fun r => F x (coords r)) (fun m r => F (aux m) (coords r))) / (Ap.card : ℝ) ^ M) / (Am.card : ℝ)) := by
              rw [div_mul_div_comm, mul_comm (Am.card : ℝ), mul_div_mul_right _ _ hAm_pos.ne']
          _ = _ := by rw [hm]
      rw [hAp_term, hAm_term]; ring
    -- Bound |Epos| ≤ 1, |Eneg| ≤ 1
    have hEpos_le1 : |Epos| ≤ 1 := by
      calc |Epos| ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
              |Ppos y0 * (∏ m : Fin M, Pneg (yaux m)) * gT y0 yaux| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool), Ppos y0 * (∏ m : Fin M, Pneg (yaux m)) := by
            apply Finset.sum_le_sum; intro y0 _; apply Finset.sum_le_sum; intro yaux _
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hPpos_nn y0) (Finset.prod_nonneg fun m _ => hPneg_nn _))]
            exact mul_le_of_le_one_right (mul_nonneg (hPpos_nn y0) (Finset.prod_nonneg fun m _ => hPneg_nn _)) (hgT_le1 y0 yaux)
        _ = 1 := by
            simp_rw [← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun (_ : Fin M) y => Pneg y)]; simp [hPneg_sum, hPpos_sum]
    have hEneg_le1 : |Eneg| ≤ 1 := by
      calc |Eneg| ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
              |Pneg y0 * (∏ m : Fin M, Ppos (yaux m)) * gT y0 yaux| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool), Pneg y0 * (∏ m : Fin M, Ppos (yaux m)) := by
            apply Finset.sum_le_sum; intro y0 _; apply Finset.sum_le_sum; intro yaux _
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hPneg_nn y0) (Finset.prod_nonneg fun m _ => hPpos_nn _))]
            exact mul_le_of_le_one_right (mul_nonneg (hPneg_nn y0) (Finset.prod_nonneg fun m _ => hPpos_nn _)) (hgT_le1 y0 yaux)
        _ = 1 := by
            simp_rw [← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun (_ : Fin M) y => Ppos y)]; simp [hPpos_sum, hPneg_sum]
    -- Bound |pp - 1/2| ≤ η/2 and |pm - 1/2| ≤ η/2
    have hpp_pm_sum : pp + pm = 1 := by
      simp only [pp, pm, ← add_div]
      have hc : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj] : Ap.card + Am.card = A.card)
      rw [hc, div_self hcard.ne']
    have hpp_pm_diff : |pp - pm| ≤ η := by
      have hZeq : (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ) = pp - pm := by
        rw [show ∑ x ∈ A, bitSign (x i) = ∑ x ∈ Ap ∪ Am, bitSign (x i) by rw [hpart]]
        rw [Finset.sum_union hdisj, add_div]
        have hp : ∑ x ∈ Ap, bitSign (x i) = (Ap.card : ℝ) := by
          have h1 : ∀ x ∈ Ap, bitSign (x i) = 1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hm : ∑ x ∈ Am, bitSign (x i) = -(Am.card : ℝ) := by
          have h1 : ∀ x ∈ Am, bitSign (x i) = -1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hp, hm, neg_div]; simp only [pp, pm]; ring
      rwa [← hZeq]
    have hpp_half : |pp - 1 / 2| ≤ η / 2 := by
      have : pp - 1 / 2 = (pp - pm) / 2 := by linarith
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hpp_pm_diff (by norm_num)
    have hpm_half : |pm - 1 / 2| ≤ η / 2 := by
      have : pm - 1 / 2 = -(pp - pm) / 2 := by linarith
      rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hpp_pm_diff (by norm_num)
    -- Bound |Epos - EbarPos| ≤ 288 η and |Eneg - EbarNeg| ≤ 288 η via hprod_l1
    have hL1_pos : ∑ y : Fin 3 → Bool, |Ppos y - PbarPos y| ≤ 72 * η := by
      have h := hTV_pos; linarith
    have hL1_neg : ∑ y : Fin 3 → Bool, |Pneg y - PbarNeg y| ≤ 72 * η := by
      have h := hTV_neg; linarith
    have hM_cast : (M : ℝ) ≤ 3 := by exact_mod_cast hM3
    have hdiff_pos : |Epos - EbarPos| ≤ 288 * η := by
      have hsub : Epos - EbarPos = ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
          (Ppos y0 * (∏ m : Fin M, Pneg (yaux m)) - PbarPos y0 * (∏ m : Fin M, PbarNeg (yaux m))) * gT y0 yaux := by
        simp only [Epos, EbarPos, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y0 _
        apply Finset.sum_congr rfl; intro yaux _; ring
      rw [hsub]
      calc _ ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
              |(Ppos y0 * (∏ m : Fin M, Pneg (yaux m)) - PbarPos y0 * (∏ m : Fin M, PbarNeg (yaux m))) * gT y0 yaux| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
              |Ppos y0 * (∏ m : Fin M, Pneg (yaux m)) - PbarPos y0 * (∏ m : Fin M, PbarNeg (yaux m))| := by
            apply Finset.sum_le_sum; intro y0 _; apply Finset.sum_le_sum; intro yaux _
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hgT_le1 y0 yaux)
        _ ≤ (∑ y : Fin 3 → Bool, |Ppos y - PbarPos y|) + (M : ℝ) * (∑ y : Fin 3 → Bool, |Pneg y - PbarNeg y|) :=
            hprod_l1 Ppos PbarPos Pneg PbarNeg hPpos_nn hPbar_pos hPneg_nn hPbar_neg
              hPpos_sum hPbarPos_sum hPneg_sum hPbarNeg_sum
        _ ≤ 72 * η + 3 * (72 * η) := by
            have hM3' : (M : ℝ) ≤ 3 := by exact_mod_cast hM3
            have h1 := mul_le_mul_of_nonneg_left hTV_neg (Nat.cast_nonneg M)
            have h2 := mul_le_mul_of_nonneg_right hM3' (by positivity : (0 : ℝ) ≤ 72 * η)
            linarith only [hTV_pos, h1, h2]
        _ = 288 * η := by ring
    have hdiff_neg : |Eneg - EbarNeg| ≤ 288 * η := by
      have hsub : Eneg - EbarNeg = ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
          (Pneg y0 * (∏ m : Fin M, Ppos (yaux m)) - PbarNeg y0 * (∏ m : Fin M, PbarPos (yaux m))) * gT y0 yaux := by
        simp only [Eneg, EbarNeg, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y0 _
        apply Finset.sum_congr rfl; intro yaux _; ring
      rw [hsub]
      calc _ ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
              |(Pneg y0 * (∏ m : Fin M, Ppos (yaux m)) - PbarNeg y0 * (∏ m : Fin M, PbarPos (yaux m))) * gT y0 yaux| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ y0 : Fin 3 → Bool, ∑ yaux : Fin M → (Fin 3 → Bool),
              |Pneg y0 * (∏ m : Fin M, Ppos (yaux m)) - PbarNeg y0 * (∏ m : Fin M, PbarPos (yaux m))| := by
            apply Finset.sum_le_sum; intro y0 _; apply Finset.sum_le_sum; intro yaux _
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hgT_le1 y0 yaux)
        _ ≤ (∑ y : Fin 3 → Bool, |Pneg y - PbarNeg y|) + (M : ℝ) * (∑ y : Fin 3 → Bool, |Ppos y - PbarPos y|) :=
            hprod_l1 Pneg PbarNeg Ppos PbarPos hPneg_nn hPbar_neg hPpos_nn hPbar_pos
              hPneg_sum hPbarNeg_sum hPpos_sum hPbarPos_sum
        _ ≤ 72 * η + 3 * (72 * η) := by
            have hM3' : (M : ℝ) ≤ 3 := by exact_mod_cast hM3
            have h1 := mul_le_mul_of_nonneg_left hTV_pos (Nat.cast_nonneg M)
            have h2 := mul_le_mul_of_nonneg_right hM3' (by positivity : (0 : ℝ) ≤ 72 * η)
            linarith only [hTV_neg, h1, h2]
        _ = 288 * η := by ring
    -- Combine: |(pp Epos - pm Eneg) - (1/2)(EbarPos - EbarNeg)| ≤ 289 η ≤ 300 η
    have htarget_eq : (1 / 2 : ℝ) * ∑ y0 : Fin 3 → Bool, ∑ aux : Fin M → (Fin 3 → Bool),
        ((P0 y0 + (t / 8) * ∏ r : Fin 3, bitSign (y0 r)) *
          (∏ m : Fin M, (P0 (aux m) - (t / 8) * ∏ r : Fin 3, bitSign (aux m r))) -
         (P0 y0 - (t / 8) * ∏ r : Fin 3, bitSign (y0 r)) *
          (∏ m : Fin M, (P0 (aux m) + (t / 8) * ∏ r : Fin 3, bitSign (aux m r)))) *
        (∏ r ∈ T, bitSign (y0 r) *
          (1 - 2 * (if ∀ m : Fin M, aux m r ≠ y0 r then (2 : ℝ) ^ M * a else 0))) =
        (1 / 2 : ℝ) * (EbarPos - EbarNeg) := by
      simp only [EbarPos, EbarNeg, PbarPos, PbarNeg, gT, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro y0 _
      apply Finset.sum_congr rfl; intro yaux _; ring
    rw [← ideal_triple_corr_eq M a P0 hP0_sum t T]
    rw [hexp_eq, htarget_eq]
    have hdecomp : pp * Epos - pm * Eneg - 1 / 2 * (EbarPos - EbarNeg) =
        (pp - 1 / 2) * Epos - (pm - 1 / 2) * Eneg + (1 / 2) * (Epos - EbarPos) - (1 / 2) * (Eneg - EbarNeg) := by ring
    rw [hdecomp]
    have h1 : |(pp - 1 / 2) * Epos| ≤ η / 2 := by
      rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hEpos_le1 (abs_nonneg _)) (by linarith)
    have h2 : |(pm - 1 / 2) * Eneg| ≤ η / 2 := by
      rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hEneg_le1 (abs_nonneg _)) (by linarith)
    have h3 : |(1 / 2 : ℝ) * (Epos - EbarPos)| ≤ 144 * η := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have h4 : |(1 / 2 : ℝ) * (Eneg - EbarNeg)| ≤ 144 * η := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have htri := abs_sub_le ((pp - 1 / 2) * Epos - (pm - 1 / 2) * Eneg + (1 / 2) * (Epos - EbarPos)) 0
      ((1 / 2) * (Eneg - EbarNeg))
    have htri2 := abs_add_le ((pp - 1 / 2) * Epos - (pm - 1 / 2) * Eneg) ((1 / 2) * (Epos - EbarPos))
    have htri3 := abs_sub_le ((pp - 1 / 2) * Epos) 0 ((pm - 1 / 2) * Eneg)
    simp only [sub_zero, zero_sub, abs_neg] at htri htri3
    linarith
  -- Now assemble Parts (1), (2), (3)!
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part (2): |T| ∈ {1, 2}, Disjoint T S → |E[Z Y_T]| ≤ 300 η (using lem_M123_low_order_zero)
    intro T hT1 hT2 hTdisj
    have hcard_cases : T.card = 1 ∨ T.card = 2 := by omega
    rcases hcard_cases with hc1 | hc2
    · rcases Finset.card_eq_one.mp hc1 with ⟨j0, rfl⟩
      have hj0 : j0 ∉ S := Finset.disjoint_singleton_left.mp hTdisj
      obtain ⟨⟨P0, t, hPbar_pos, hPbar_neg, hP0_sum, htv1, htv2⟩, hbound⟩ := htriple_ideal j0 j0 j0 hj0 hj0 hj0
      have hb := hbound P0 t hPbar_pos hPbar_neg hP0_sum htv1 htv2 {0} (by simp)
        (by intro r1 hr1 r2 hr2 _; simp at hr1 hr2; rw [hr1, hr2])
      have hzero := lem_M123_low_order_zero M a
        (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t {0} (by simp) (by simp)
      rw [hzero, sub_zero] at hb
      simpa only [Finset.prod_singleton, Matrix.cons_val_zero] using hb
    · rcases Finset.card_eq_two.mp hc2 with ⟨j0, j1, hne, rfl⟩
      have hj0 : j0 ∉ S := Finset.disjoint_left.mp hTdisj (by simp)
      have hj1 : j1 ∉ S := Finset.disjoint_left.mp hTdisj (by simp)
      obtain ⟨⟨P0, t, hPbar_pos, hPbar_neg, hP0_sum, htv1, htv2⟩, hbound⟩ := htriple_ideal j0 j1 j0 hj0 hj1 hj0
      have hb := hbound P0 t hPbar_pos hPbar_neg hP0_sum htv1 htv2 {0, 1} (by simp) (by
        intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
        rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl
        · rfl
        · exact absurd heq hne
        · exact absurd heq.symm hne
        · rfl)
      have hzero := lem_M123_low_order_zero M a
        (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t {0, 1} (by simp) (by simp)
      rw [hzero, sub_zero] at hb
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      simpa only [Finset.prod_pair h01, Finset.prod_pair hne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hb
  · -- Part (3): distinct triple j0, j1, j2 ∉ S → idealization within 300 η of unanimousTripleCorr
    intro j0 j1 j2 hj0 hj1 hj2 h01 h02 h12
    obtain ⟨hex, hbound⟩ := htriple_ideal j0 j1 j2 hj0 hj1 hj2
    refine ⟨hex, ?_⟩
    intro P0 t hPbar_pos hPbar_neg hP0_sum htv1 htv2
    have hb := hbound P0 t hPbar_pos hPbar_neg hP0_sum htv1 htv2 Finset.univ (by simp) (by
      intro r1 _ r2 _ heq
      fin_cases r1 <;> fin_cases r2
      · rfl
      · exact absurd heq h01
      · exact absurd heq h02
      · exact absurd heq.symm h01
      · rfl
      · exact absurd heq h12
      · exact absurd heq.symm h02
      · exact absurd heq.symm h12
      · rfl)
    have hprod_eq : ∀ x B,
        bitSign (x i) * ∏ r : Fin 3, bitSign (unanCorruptWord F S x B (![j0, j1, j2] r)) =
        bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
          bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2) := by
      intro x B; rw [Fin.prod_univ_three]; simp [mul_assoc]
    simp_rw [hprod_eq] at hb
    exact hb

/-- Helper: `unanimousTripleCorr` for `M ∈ {1, 2, 3}` is an odd function of `t`. -/
lemma unanimousTripleCorr_neg_t (M : ℕ) (hM : M = 1 ∨ M = 2 ∨ M = 3)
    (a m0 m1 m2 m01 m02 m12 m012 t : ℝ) :
    unanimousTripleCorr M a m0 m1 m2 m01 m02 m12 m012 (-t) Finset.univ =
      -unanimousTripleCorr M a m0 m1 m2 m01 m02 m12 m012 t Finset.univ := by
  rcases hM with rfl | rfl | rfl
  · rw [lem_M1_id, lem_M1_id]; ring
  · rw [lem_M2_id, lem_M2_id]; ring
  · rw [lem_M3_id, lem_M3_id]; ring

/-- Helper: `hammingDist (F x) (unanCorruptWord F S x B)` is at most `S.card` plus the
    number of flips `B j` on `S^c`. -/
lemma hammingDist_unanCorruptWord_le {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (S : Finset (Fin n)) (x : Fin k → Bool) (B : Fin n → Bool) :
    (hammingDist (F x) (unanCorruptWord F S x B) : ℝ) ≤
      (S.card : ℝ) + ∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0 := by
  have hsub : (Finset.univ.filter fun j : Fin n => F x j ≠ unanCorruptWord F S x B j) ⊆
      S ∪ ((Finset.univ \ S).filter fun j : Fin n => B j = true) := by
    intro j hj
    have hne := (Finset.mem_filter.mp hj).2
    by_cases hjS : j ∈ S
    · exact Finset.mem_union_left _ hjS
    · apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨hjS, ?_⟩
      unfold unanCorruptWord at hne; rw [if_neg hjS] at hne
      cases hB : B j
      · rw [hB, Bool.xor_false] at hne; exact absurd rfl hne
      · rfl
  have hcard_le : hammingDist (F x) (unanCorruptWord F S x B) ≤
      S.card + ((Finset.univ \ S).filter fun j : Fin n => B j = true).card := by
    unfold hammingDist
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum_eq : ∑ j ∈ Finset.univ \ S, (if B j then (1 : ℝ) else 0) =
      (((Finset.univ \ S).filter fun j : Fin n => B j = true).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum_eq]; exact_mod_cast hcard_le

/-- Helper: single-`M` or `(1-θ) C_1 + θ C_2` adversary decoding upper bound via Lemma 4. -/
lemma unan_decoder_bound {k n : ℕ} (hn : 1 ≤ n)
    (F : (Fin k → Bool) → (Fin n → Bool)) (D : RandAdaptiveDecoder k n 3)
    {δ s a η χ β : ℝ} (hLDC : AdaptiveLDC F D δ s) (hs_le1 : s ≤ 1)
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) (S : Finset (Fin n)) (hScard : (S.card : ℝ) ≤ (δ - a) / 2 * (n : ℝ))
    (ha0 : 0 < a) (haδ : a < δ)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / 48) (h6η : 6 * η ≤ (δ - a) / 4)
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ η)
    (hno_corr : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
      |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)| ≤ η)
    (hcov_avg : (∑ j : Fin n, ∑ l : Fin n, |covMat (fun x j => bitSign (F x j)) A j l|) / (n : ℝ) ^ 2 ≤ χ)
    (hβ0 : 0 ≤ β)
    (hregime : (a ≤ 1 / 8 ∧ β = beta3 a) ∨ (1 / 8 ≤ a ∧ a ≤ 1 / 4 ∧ β = beta12 a)) :
    s - (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / (δ - a) ^ 2 ≤
      (1 + β) / 2 + 1051 * η := by
  classical
  set γ := δ - a
  have hγ0 : 0 < γ := sub_pos.mpr haδ
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨hAp_ne, hAm_ne, _⟩ := cond_slice_nonempty_and_moments F A hA i hη0 hη_le hZ
  let Ap := A.filter fun x => x i = false
  let Am := A.filter fun x => x i = true
  let Aopp (x : Fin k → Bool) : Finset (Fin k → Bool) := if x i then Ap else Am
  have hAopp_pos : ∀ x : Fin k → Bool, (0 : ℝ) < ((Aopp x).card : ℝ) := by
    intro x; simp only [Aopp]; cases x i
    · exact Nat.cast_pos.mpr hAm_ne.card_pos
    · exact Nat.cast_pos.mpr hAp_ne.card_pos
  -- Helper: package a single M-adversary as a finite weighted space α_M with weight w_M
  let wM (M : ℕ) (p : (Fin k → Bool) × (Fin M → (Fin k → Bool)) × (Fin n → Bool)) : ℝ :=
    if p.1 ∈ A ∧ p.2.1 ∈ Fintype.piFinset (fun _ : Fin M => Aopp p.1) then
      flipWeight (unanFlipProb F S a p.1 p.2.1) p.2.2 / (((Aopp p.1).card : ℝ) ^ M * (A.card : ℝ))
    else 0
  have hwM_sum_g : ∀ (M : ℕ) (g : (Fin k → Bool) → (Fin n → Bool) → ℝ),
      ∑ p : (Fin k → Bool) × (Fin M → (Fin k → Bool)) × (Fin n → Bool), wM M p * g p.1 p.2.2 =
      unanExpOver F A i S M a g := by
    intro M g
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold unanExpOver
    rw [Finset.sum_div]
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · apply Finset.sum_congr rfl; intro x hx
      rw [Finset.sum_div]
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset (fun _ : Fin M => Aopp x)))]
      · rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro aux haux
        rw [Finset.sum_div, Finset.sum_div]
        apply Finset.sum_congr rfl; intro B _
        simp only [wM, hx, haux, and_self, ↓reduceIte]
        ring
      · intro aux _ haux; apply Finset.sum_eq_zero; intro B _
        simp only [wM, haux, and_false, ↓reduceIte, zero_mul]
    · intro x _ hx; apply Finset.sum_eq_zero; intro aux _; apply Finset.sum_eq_zero; intro B _
      simp only [wM, hx, false_and, ↓reduceIte, zero_mul]
  have hwM_nn : ∀ (M : ℕ), (2 : ℝ) ^ M * a ≤ 1 → ∀ p, 0 ≤ wM M p := by
    intro M haM p; simp only [wM]; split_ifs
    · apply div_nonneg _ (mul_nonneg (pow_nonneg (hAopp_pos p.1).le M) hcard.le)
      apply flipWeight_nonneg; intro j; unfold unanFlipProb; split_ifs
      · exact ⟨le_refl 0, by norm_num⟩
      · exact ⟨by positivity, haM⟩
      · exact ⟨le_refl 0, by norm_num⟩
    · exact le_refl 0
  have hwM_sum1 : ∀ (M : ℕ), ∑ p, wM M p = 1 := by
    intro M
    have h := hwM_sum_g M (fun _ _ => 1)
    simp only [mul_one] at h; rw [h]; unfold unanExpOver
    simp_rw [mul_one, sum_flipWeight, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    have h1 : ∀ x ∈ A, ((Aopp x).card : ℝ) ^ M / ((Aopp x).card : ℝ) ^ M = 1 := fun x _ =>
      div_self (pow_ne_zero M (hAopp_pos x).ne')
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hcard.ne']
  have hwM_Z : ∀ (M : ℕ), ∑ p, wM M p * bitSign (p.1 i) = (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ) := by
    intro M
    have h := hwM_sum_g M (fun x _ => bitSign (x i))
    rw [h]; unfold unanExpOver
    have h1 : ∀ x ∈ A,
        (∑ aux ∈ Fintype.piFinset (fun _ : Fin M => Aopp x),
          ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * bitSign (x i)) /
        ((Aopp x).card : ℝ) ^ M = bitSign (x i) := by
      intro x _
      have hinner : ∀ aux : Fin M → (Fin k → Bool),
          ∑ B : Fin n → Bool, flipWeight (unanFlipProb F S a x aux) B * bitSign (x i) = bitSign (x i) := by
        intro aux; rw [← Finset.sum_mul, sum_flipWeight, one_mul]
      simp_rw [hinner, Finset.sum_const, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_div_cancel_left₀ _ (pow_ne_zero M (hAopp_pos x).ne')
    exact congrArg (· / (A.card : ℝ)) (Finset.sum_congr rfl h1)
  -- Helper: from any probability distribution (w, X, Y) with Y = unanCorruptWord F S X B,
  -- overflow probability ≤ p_over, and correlation bounds (η, 300 η, 300 η, β + 300 η),
  -- deduce s - p_over ≤ (1 + β)/2 + 1051 η!
  have htree_combine : ∀ {α : Type} [Fintype α] (w : α → ℝ) (X : α → Fin k → Bool) (B : α → Fin n → Bool),
      (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
      (∑ ω, w ω * (if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B ω j then (1 : ℝ) else 0 then 1 else 0)) ≤
        (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 →
      |∑ ω, w ω * bitSign (X ω i)| ≤ η →
      (∀ j, j ∉ S → |∑ ω, w ω * bitSign (X ω i) * bitSign (unanCorruptWord F S (X ω) (B ω) j)| ≤ 300 * η) →
      (∀ T : Finset (Fin n), T ⊆ Sᶜ → T.card = 2 →
        |∑ ω, w ω * bitSign (X ω i) * ∏ j ∈ T, bitSign (unanCorruptWord F S (X ω) (B ω) j)| ≤ 300 * η) →
      (∀ T : Finset (Fin n), T ⊆ Sᶜ → T.card = 3 →
        |∑ ω, w ω * bitSign (X ω i) * ∏ j ∈ T, bitSign (unanCorruptWord F S (X ω) (B ω) j)| ≤ β + 300 * η) →
      s - (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 ≤ (1 + β) / 2 + 1051 * η := by
    intro α _ w X B hw_nn hw_sum hover h0 h1 h2 h3
    have hupper := lem_tree_bound D i w hw_sum (fun ω => X ω i) (fun ω => unanCorruptWord F S (X ω) (B ω))
      S (fun _ => false) (fun ω _ j hj => by unfold unanCorruptWord; rw [if_pos hj])
      η (300 * η) (300 * η) (β + 300 * η) hη0.le (by positivity) (by positivity) (by positivity)
      h0 h1 h2 h3
    have hlower : s - ∑ ω, w ω *
        (if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B ω j then (1 : ℝ) else 0 then 1 else 0) ≤
        ∑ ω, w ω * D.successProb i (unanCorruptWord F S (X ω) (B ω)) (X ω i) := by
      have hpt : ∀ ω, w ω * (s - if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B ω j then (1 : ℝ) else 0 then 1 else 0) ≤
          w ω * D.successProb i (unanCorruptWord F S (X ω) (B ω)) (X ω i) := by
        intro ω; apply mul_le_mul_of_nonneg_left _ (hw_nn ω)
        split_ifs with hK
        · have hsp_nn : 0 ≤ D.successProb i (unanCorruptWord F S (X ω) (B ω)) (X ω i) := by
            unfold RandAdaptiveDecoder.successProb
            exact Finset.sum_nonneg fun o _ => mul_nonneg (D.weight_nonneg i o) (by split_ifs <;> norm_num)
          linarith
        · rw [sub_zero]
          apply hLDC i (X ω) (unanCorruptWord F S (X ω) (B ω))
          have hhd := hammingDist_unanCorruptWord_le F S (X ω) (B ω)
          have hsym : hammingDist (unanCorruptWord F S (X ω) (B ω)) (F (X ω)) =
              hammingDist (F (X ω)) (unanCorruptWord F S (X ω) (B ω)) := by
            unfold hammingDist; congr 1; ext j; simp [ne_comm]
          rw [hsym]
          have hnotK : ∑ j ∈ Finset.univ \ S, (if B ω j then (1 : ℝ) else 0) ≤ (a + γ / 2) * (n : ℝ) := not_lt.mp hK
          have hδeq : δ = a + γ := by simp only [γ]; ring
          rw [hδeq]; linarith
      have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul] at hsum
      exact hsum
    linarith
  -- Now split on Regime I (M = 3, a ≤ 1/8) vs Regimes II–IV (mixture of M = 1, 2, 1/8 ≤ a ≤ 1/4)!
  rcases hregime with ⟨ha8, rfl⟩ | ⟨h8a, ha4, rfl⟩
  · -- Regime I: M = 3
    have ha3 : (2 : ℝ) ^ 3 * a ≤ 1 := by norm_num; linarith
    obtain ⟨hover, hlow, htri⟩ := unanimous_adversary_bounds (M := 3) hn (by omega) (by omega)
      F A hA i S ha0 ha3 hγ0 hη0 hη_le h6η hZ hno_corr hcov_avg
    apply htree_combine (wM 3) (fun p => p.1) (fun p => p.2.2) (hwM_nn 3 ha3) (hwM_sum1 3)
    · rw [hwM_sum_g 3 (fun _ B => if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0 then 1 else 0)]
      exact hover
    · rw [hwM_Z]; exact hZ
    · intro j hj
      have h := hlow {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hj)
      rw [← hwM_sum_g] at h
      simpa [mul_assoc] using h
    · intro T hTsub hTcard
      have hdisj : Disjoint T S := Finset.disjoint_right.mpr fun j hjS hjT => (Finset.mem_compl.mp (hTsub hjT)) hjS
      have h := hlow T (by omega) (by omega) hdisj
      rw [← hwM_sum_g] at h
      simpa [mul_assoc] using h
    · intro T hTsub hTcard
      rcases Finset.card_eq_three.mp hTcard with ⟨j0, j1, j2, h01, h02, h12, rfl⟩
      have hj0 : j0 ∉ S := Finset.mem_compl.mp (hTsub (by simp))
      have hj1 : j1 ∉ S := Finset.mem_compl.mp (hTsub (by simp))
      have hj2 : j2 ∉ S := Finset.mem_compl.mp (hTsub (by simp))
      obtain ⟨⟨P0, t, hPp, hPm, hP0s, htv1, htv2⟩, hbound⟩ := htri j0 j1 j2 hj0 hj1 hj2 h01 h02 h12
      have hb := hbound P0 t hPp hPm hP0s htv1 htv2
      obtain ⟨ht_le1, q, hq_nn, hq_sum, hm0, hm1, hm2, hm01, hm02, hm12, hm012⟩ :=
        ideal_triple_to_q P0 t hPp hPm hP0s
      have hmin := minimax_regime1 ha0 ha8 (abs_nonneg t) ht_le1 q hq_nn hq_sum
      have habs_t : |unanimousTripleCorr 3 a
          (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
          (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
          (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
          (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ| ≤ beta3 a := by
        rw [hm0, hm1, hm2, hm01, hm02, hm12, hm012]
        by_cases ht0 : 0 ≤ t
        · rw [abs_of_nonneg ht0] at hmin ⊢; exact hmin
        · push Not at ht0
          rw [abs_of_neg ht0] at hmin
          have hneg := unanimousTripleCorr_neg_t 3 (Or.inr (Or.inr rfl)) a
            ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t
          rw [abs_of_neg ht0]
          have hmin' : |unanimousTripleCorr 3 a
              ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
              ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
              ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
              ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) (-t) Finset.univ| ≤ beta3 a := hmin
          rw [hneg, abs_neg] at hmin'
          exact hmin'
      have hprod_eq : ∑ p, wM 3 p * bitSign (p.1 i) * ∏ j ∈ ({j0, j1, j2} : Finset (Fin n)), bitSign (unanCorruptWord F S p.1 p.2.2 j) =
          unanExpOver F A i S 3 a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
            bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2)) := by
        rw [← hwM_sum_g]; apply Finset.sum_congr rfl; intro p _
        rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12]; ring
      rw [hprod_eq]
      have htri_ineq := abs_sub_abs_le_abs_sub
        (unanExpOver F A i S 3 a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
          bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2)))
        (unanimousTripleCorr 3 a
          (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
          (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
          (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
          (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ)
      linarith
  · -- Regimes II–IV: convex mixture (1 - θ) C_1(a) + θ C_2(a) with θ = thetaStar a ∈ [0, 1]
    set θ := thetaStar a
    have hθ_bds : 0 ≤ θ ∧ θ ≤ 1 := by
      by_cases h2 : a ≤ aBreak2
      · rw [show θ = 1 from thetaStar_eq_one_of_le ha0 h2]; exact ⟨by norm_num, le_refl 1⟩
      · exact (thetaStar_eq_formula_of_ge ha0 (le_of_not_ge h2) ha4).2
    have ha1 : (2 : ℝ) ^ 1 * a ≤ 1 := by norm_num; linarith
    have ha2 : (2 : ℝ) ^ 2 * a ≤ 1 := by norm_num; linarith
    obtain ⟨hover1, hlow1, htri1⟩ := unanimous_adversary_bounds (M := 1) hn (by omega) (by omega)
      F A hA i S ha0 ha1 hγ0 hη0 hη_le h6η hZ hno_corr hcov_avg
    obtain ⟨hover2, hlow2, htri2⟩ := unanimous_adversary_bounds (M := 2) hn (by omega) (by omega)
      F A hA i S ha0 ha2 hγ0 hη0 hη_le h6η hZ hno_corr hcov_avg
    let αMix := ((Fin k → Bool) × (Fin 1 → (Fin k → Bool)) × (Fin n → Bool)) ⊕
                ((Fin k → Bool) × (Fin 2 → (Fin k → Bool)) × (Fin n → Bool))
    let wMix (ω : αMix) : ℝ := Sum.elim (fun p => (1 - θ) * wM 1 p) (fun p => θ * wM 2 p) ω
    let XMix (ω : αMix) : Fin k → Bool := Sum.elim (fun p => p.1) (fun p => p.1) ω
    let BMix (ω : αMix) : Fin n → Bool := Sum.elim (fun p => p.2.2) (fun p => p.2.2) ω
    have hwMix_g : ∀ g : (Fin k → Bool) → (Fin n → Bool) → ℝ,
        ∑ ω : αMix, wMix ω * g (XMix ω) (BMix ω) =
        (1 - θ) * unanExpOver F A i S 1 a g + θ * unanExpOver F A i S 2 a g := by
      intro g
      rw [Fintype.sum_sum_type]
      simp only [wMix, XMix, BMix, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
      rw [hwM_sum_g 1 g, hwM_sum_g 2 g]
    have hwMix_nn : ∀ ω : αMix, 0 ≤ wMix ω := by
      rintro (p | p)
      · exact mul_nonneg (by linarith [hθ_bds.2]) (hwM_nn 1 ha1 p)
      · exact mul_nonneg hθ_bds.1 (hwM_nn 2 ha2 p)
    have hwMix_sum1 : ∑ ω : αMix, wMix ω = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [wMix, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hwM_sum1 1, hwM_sum1 2]
      ring
    apply htree_combine wMix XMix BMix hwMix_nn hwMix_sum1
    · rw [hwMix_g (fun _ B => if (a + γ / 2) * (n : ℝ) < ∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0 then 1 else 0)]
      have h1 := mul_le_mul_of_nonneg_left hover1 (by linarith [hθ_bds.2] : 0 ≤ 1 - θ)
      have h2 := mul_le_mul_of_nonneg_left hover2 hθ_bds.1
      linarith
    · have hZmix : ∑ ω : αMix, wMix ω * bitSign (XMix ω i) = (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ) := by
        rw [Fintype.sum_sum_type]
        simp only [wMix, XMix, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, hwM_Z 1, hwM_Z 2]
        ring
      rw [hZmix]; exact hZ
    · intro j hj
      have h1 := hlow1 {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hj)
      have h2 := hlow2 {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hj)
      set e1 := unanExpOver F A i S 1 a (fun x B => bitSign (x i) * ∏ u ∈ ({j} : Finset (Fin n)), bitSign (unanCorruptWord F S x B u))
      set e2 := unanExpOver F A i S 2 a (fun x B => bitSign (x i) * ∏ u ∈ ({j} : Finset (Fin n)), bitSign (unanCorruptWord F S x B u))
      have heq : ∑ ω : αMix, wMix ω * bitSign (XMix ω i) * bitSign (unanCorruptWord F S (XMix ω) (BMix ω) j) =
          (1 - θ) * e1 + θ * e2 := by
        rw [← hwMix_g]; apply Finset.sum_congr rfl; intro ω _; simp [mul_assoc]
      rw [heq]
      calc |(1 - θ) * e1 + θ * e2| ≤ |(1 - θ) * e1| + |θ * e2| := abs_add_le _ _
        _ = (1 - θ) * |e1| + θ * |e2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ_bds.2]), abs_of_nonneg hθ_bds.1]
        _ ≤ (1 - θ) * (300 * η) + θ * (300 * η) := by
            have ha := mul_le_mul_of_nonneg_left h1 (by linarith [hθ_bds.2] : 0 ≤ 1 - θ)
            have hb := mul_le_mul_of_nonneg_left h2 hθ_bds.1
            linarith
        _ = 300 * η := by ring
    · intro T hTsub hTcard
      have hdisj : Disjoint T S := Finset.disjoint_right.mpr fun j hjS hjT => (Finset.mem_compl.mp (hTsub hjT)) hjS
      have h1 := hlow1 T (by omega) (by omega) hdisj
      have h2 := hlow2 T (by omega) (by omega) hdisj
      set e1 := unanExpOver F A i S 1 a (fun x B => bitSign (x i) * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j))
      set e2 := unanExpOver F A i S 2 a (fun x B => bitSign (x i) * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j))
      have heq : ∑ ω : αMix, wMix ω * bitSign (XMix ω i) * ∏ j ∈ T, bitSign (unanCorruptWord F S (XMix ω) (BMix ω) j) =
          (1 - θ) * e1 + θ * e2 := by
        rw [← hwMix_g]; apply Finset.sum_congr rfl; intro ω _; ring
      rw [heq]
      calc |(1 - θ) * e1 + θ * e2| ≤ |(1 - θ) * e1| + |θ * e2| := abs_add_le _ _
        _ = (1 - θ) * |e1| + θ * |e2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ_bds.2]), abs_of_nonneg hθ_bds.1]
        _ ≤ (1 - θ) * (300 * η) + θ * (300 * η) := by
            have ha := mul_le_mul_of_nonneg_left h1 (by linarith [hθ_bds.2] : 0 ≤ 1 - θ)
            have hb := mul_le_mul_of_nonneg_left h2 hθ_bds.1
            linarith
        _ = 300 * η := by ring
    · intro T hTsub hTcard
      rcases Finset.card_eq_three.mp hTcard with ⟨j0, j1, j2, h01, h02, h12, rfl⟩
      have hj0 : j0 ∉ S := Finset.mem_compl.mp (hTsub (by simp))
      have hj1 : j1 ∉ S := Finset.mem_compl.mp (hTsub (by simp))
      have hj2 : j2 ∉ S := Finset.mem_compl.mp (hTsub (by simp))
      obtain ⟨⟨P0, t, hPp, hPm, hP0s, htv1, htv2⟩, hbound1⟩ := htri1 j0 j1 j2 hj0 hj1 hj2 h01 h02 h12
      obtain ⟨_, hbound2⟩ := htri2 j0 j1 j2 hj0 hj1 hj2 h01 h02 h12
      have hb1 := hbound1 P0 t hPp hPm hP0s htv1 htv2
      have hb2 := hbound2 P0 t hPp hPm hP0s htv1 htv2
      obtain ⟨ht_le1, q, hq_nn, hq_sum, hm0, hm1, hm2, hm01, hm02, hm12, hm012⟩ :=
        ideal_triple_to_q P0 t hPp hPm hP0s
      have hmin := minimax_regimes234 h8a ha4 (abs_nonneg t) ht_le1 q hq_nn hq_sum
      set E1 := unanimousTripleCorr 1 a
        (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ
      set E2 := unanimousTripleCorr 2 a
        (∑ x, P0 x * bitSign (x 0)) (∑ x, P0 x * bitSign (x 1)) (∑ x, P0 x * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1)) (∑ x, P0 x * bitSign (x 0) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 1) * bitSign (x 2))
        (∑ x, P0 x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ
      have habs_mix : |(1 - θ) * E1 + θ * E2| ≤ beta12 a := by
        simp only [E1, E2, hm0, hm1, hm2, hm01, hm02, hm12, hm012]
        by_cases ht0 : 0 ≤ t
        · rw [abs_of_nonneg ht0] at hmin ⊢; exact hmin
        · push Not at ht0
          rw [abs_of_neg ht0] at hmin ⊢
          have hneg1 := unanimousTripleCorr_neg_t 1 (Or.inl rfl) a
            ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t
          have hneg2 := unanimousTripleCorr_neg_t 2 (Or.inr (Or.inl rfl)) a
            ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t
          have hmin' : |(1 - θ) * unanimousTripleCorr 1 a
              ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
              ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
              ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
              ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) (-t) Finset.univ +
              θ * unanimousTripleCorr 2 a
              ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
              ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
              ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
              ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) (-t) Finset.univ| ≤ beta12 a := hmin
          rw [hneg1, hneg2] at hmin'
          set u1 := unanimousTripleCorr 1 a
            ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ
          set u2 := unanimousTripleCorr 2 a
            ((1 - -t) * ∑ x, q x * bitSign (x 0)) ((1 - -t) * ∑ x, q x * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 2)) ((1 - -t) * ∑ x, q x * bitSign (x 1) * bitSign (x 2))
            ((1 - -t) * ∑ x, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) t Finset.univ
          have hrew : (1 - θ) * -u1 + θ * -u2 = -((1 - θ) * u1 + θ * u2) := by ring
          rw [hrew, abs_neg] at hmin'
          exact hmin'
      have heq : ∑ ω : αMix, wMix ω * bitSign (XMix ω i) *
            ∏ j ∈ ({j0, j1, j2} : Finset (Fin n)), bitSign (unanCorruptWord F S (XMix ω) (BMix ω) j) =
          (1 - θ) * unanExpOver F A i S 1 a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
            bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2)) +
          θ * unanExpOver F A i S 2 a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
            bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2)) := by
        rw [← hwMix_g]; apply Finset.sum_congr rfl; intro ω _
        rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12]; ring
      rw [heq]
      set R1 := unanExpOver F A i S 1 a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
        bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2))
      set R2 := unanExpOver F A i S 2 a (fun x B => bitSign (x i) * bitSign (unanCorruptWord F S x B j0) *
        bitSign (unanCorruptWord F S x B j1) * bitSign (unanCorruptWord F S x B j2))
      have hdiff : |(1 - θ) * R1 + θ * R2 - ((1 - θ) * E1 + θ * E2)| ≤ 300 * η := by
        have hre : (1 - θ) * R1 + θ * R2 - ((1 - θ) * E1 + θ * E2) =
            (1 - θ) * (R1 - E1) + θ * (R2 - E2) := by ring
        rw [hre]
        calc _ ≤ |(1 - θ) * (R1 - E1)| + |θ * (R2 - E2)| := abs_add_le _ _
          _ = (1 - θ) * |R1 - E1| + θ * |R2 - E2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ_bds.2]), abs_of_nonneg hθ_bds.1]
          _ ≤ (1 - θ) * (300 * η) + θ * (300 * η) := by
              have ha := mul_le_mul_of_nonneg_left hb1 (by linarith [hθ_bds.2] : 0 ≤ 1 - θ)
              have hb := mul_le_mul_of_nonneg_left hb2 hθ_bds.1
              linarith
          _ = 300 * η := by ring
      have htri_ineq := abs_sub_abs_le_abs_sub ((1 - θ) * R1 + θ * R2) ((1 - θ) * E1 + θ * E2)
      linarith

/-- **Theorem 2** (Closed-Form Nonlinear Adaptive Threshold on `(0, 1/4]`):
For every `δ ∈ (0, 1/4]` and `s > P_nl(δ)`, every binary (possibly nonlinear) code
`C : (Fin k → Bool) → (Fin n → Bool)` with an adaptive randomized 3-query decoder achieving
worst-case correctness at least `s` at corruption radius `δ` satisfies `n ≥ 2 ^ (c * k)` for
constants `c > 0` and `k0 : ℕ` depending only on `(δ, s)`.
(Continuity, monotonicity, strict improvement over `P_GM`, and exact values at `1/8`, `1/5`, `1/4`
are proved in `NonlinearMinimax.lean`.) -/
theorem thm_nonlinear_curve (δ s : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hs : Pnl δ < s) :
    ∃ (c : ℝ) (k0 : ℕ), 0 < c ∧
      ∀ (k n : ℕ) (C : (Fin k → Bool) → (Fin n → Bool)) (D : RandAdaptiveDecoder k n 3),
        k0 ≤ k → AdaptiveLDC C D δ s → (2 : ℝ) ^ (c * (k : ℝ)) ≤ (n : ℝ) := by
  classical
  set Δ := s - Pnl δ
  have hΔ : 0 < Δ := sub_pos.mpr hs
  -- Step 1: Choose a ∈ (0, δ) and β ≥ 0 in either Regime I (a ≤ 1/8) or Regimes II–IV (1/8 ≤ a ≤ 1/4)
  -- such that (1 + β) / 2 ≤ Pnl δ + Δ / 4
  have hbeta3_nn : ∀ x, 0 < x → x ≤ 1 / 8 → 0 ≤ beta3 x := by
    intro x hx0 hx8; unfold beta3
    have : 1 - 6 * x + 12 * x ^ 2 - 64 * x ^ 3 = 5 / 16 + (1 / 8 - x) * (11 / 2 - 4 * x + 64 * x ^ 2) := by ring
    nlinarith [sq_nonneg x]
  have hbeta12_nn : ∀ x, 0 < x → x ≤ 1 / 4 → 0 ≤ beta12 x := by
    intro x hx0 hx4; unfold beta12
    have hord := breakpoints_order
    have hs2 := sqrt2_bounds
    split_ifs with h1 h2
    · have : 1 - 6 * x + 12 * x ^ 2 - 32 * x ^ 3 = (1 - 2 * x) ^ 3 - 24 * x ^ 3 := by ring
      have hc0 : (1 - 2 * x) ^ 3 ≥ (3 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hx3 : x ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hx0.le (by linarith) 3
      norm_num at hc0 hx3; linarith
    · positivity
    · have hc0d : (2 * x) ^ 3 ≤ (1 - 2 * x) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      exact mul_nonneg (by linarith) (by linarith)
  have hbetaNL_nn : 0 ≤ betaNL δ := by
    unfold betaNL
    exact le_min (hbeta3_nn (min δ (1 / 8)) (lt_min hδ0 (by norm_num)) (min_le_right _ _)) (hbeta12_nn δ hδ0 hδ4)
  have hs_gt_half : (1 : ℝ) / 2 < s := by unfold Pnl at hs; linarith
  have hex_a : ∃ (a β : ℝ), 0 < a ∧ a < δ ∧ 0 ≤ β ∧
      ((a ≤ 1 / 8 ∧ β = beta3 a) ∨ (1 / 8 ≤ a ∧ a ≤ 1 / 4 ∧ β = beta12 a)) ∧
      (1 + β) / 2 ≤ Pnl δ + Δ / 4 := by
    by_cases hδ8 : δ ≤ 1 / 8
    · -- δ ≤ 1/8: betaNL x = beta3 x on (0, 1/8]
      have hcont := (Metric.continuousOn_iff.mp Pnl_continuousOn) δ ⟨hδ0, hδ4⟩ (Δ / 4) (by positivity)
      rcases hcont with ⟨r, hr, hball⟩
      set a := max (δ / 2) (δ - r / 2)
      have ha0 : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have haδ : a < δ := max_lt (by linarith) (by linarith)
      have ha8 : a ≤ 1 / 8 := le_trans haδ.le hδ8
      have hdist : dist a δ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr haδ)]; have : δ - r / 2 ≤ a := le_max_right _ _; linarith
      have hPclose := hball a ⟨ha0, le_trans ha8 (by norm_num)⟩ hdist
      rw [Real.dist_eq] at hPclose
      have hba : betaNL a = beta3 a := by
        unfold betaNL; rw [min_eq_left ha8]; apply min_eq_left
        unfold beta12 beta3; rw [if_pos (by linarith [breakpoints_order.1, breakpoints_order.2.1, breakpoints_order.2.2.1])]
        have : 0 < a ^ 3 := by positivity
        linarith
      refine ⟨a, beta3 a, ha0, haδ, hbeta3_nn a ha0 ha8, Or.inl ⟨ha8, rfl⟩, ?_⟩
      have hPa : Pnl a = (1 + beta3 a) / 2 := by unfold Pnl; rw [hba]
      linarith [(abs_lt.mp hPclose).2]
    · push Not at hδ8
      by_cases hreg : beta3 (1 / 8) ≤ beta12 δ
      · -- 1/8 < δ and beta3 (1/8) ≤ beta12 δ: pick a = 1/8!
        have hbd : betaNL δ = beta3 (1 / 8) := by
          unfold betaNL; rw [min_eq_right hδ8.le]; exact min_eq_left hreg
        refine ⟨1 / 8, beta3 (1 / 8), by norm_num, hδ8, hbeta3_nn (1 / 8) (by norm_num) (le_refl _),
          Or.inl ⟨le_refl _, rfl⟩, ?_⟩
        unfold Pnl; rw [hbd]; linarith
      · push Not at hreg
        -- 1/8 < δ and beta12 δ < beta3 (1/8): pick a ∈ (1/8, δ) close to δ
        set eps := min (Δ / 4) ((beta3 (1 / 8) - beta12 δ) / 4)
        have heps : 0 < eps := lt_min (by positivity) (by linarith)
        have hcont := (Metric.continuousOn_iff.mp Pnl_continuousOn) δ ⟨hδ0, hδ4⟩ eps heps
        rcases hcont with ⟨r, hr, hball⟩
        set a := max ((1 / 8 + δ) / 2) (δ - r / 2)
        have h8a : 1 / 8 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have haδ : a < δ := max_lt (by linarith) (by linarith)
        have ha0 : 0 < a := by linarith
        have ha4 : a ≤ 1 / 4 := le_trans haδ.le hδ4
        have hdist : dist a δ < r := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr haδ)]; have : δ - r / 2 ≤ a := le_max_right _ _; linarith
        have hPclose := hball a ⟨ha0, ha4⟩ hdist
        rw [Real.dist_eq] at hPclose
        have hPδ : Pnl δ = (1 + beta12 δ) / 2 := by
          unfold Pnl betaNL; rw [min_eq_right hδ8.le, min_eq_right hreg.le]
        have hPa_lt : betaNL a < beta3 (1 / 8) := by
          have h1 : Pnl a < Pnl δ + eps := by linarith [(abs_lt.mp hPclose).2]
          have h2 : eps ≤ (beta3 (1 / 8) - beta12 δ) / 4 := min_le_right _ _
          rw [hPδ] at h1; unfold Pnl at h1; linarith
        have hba : betaNL a = beta12 a := by
          unfold betaNL at hPa_lt ⊢
          rw [min_eq_right h8a.le] at hPa_lt ⊢
          exact min_eq_right (le_of_lt (by
            by_contra hge; push Not at hge; rw [min_eq_left hge] at hPa_lt; exact lt_irrefl _ hPa_lt))
        refine ⟨a, beta12 a, ha0, haδ, hbeta12_nn a ha0 ha4, Or.inr ⟨h8a.le, ha4, rfl⟩, ?_⟩
        have hPa : Pnl a = (1 + beta12 a) / 2 := by unfold Pnl; rw [hba]
        have h2 : eps ≤ Δ / 4 := min_le_left _ _
        linarith [(abs_lt.mp hPclose).2]
  rcases hex_a with ⟨a, β, ha0, haδ, hβ0, hregime, hβ_close⟩
  set γ := δ - a
  have hγ0 : 0 < γ := sub_pos.mpr haδ
  -- Step 2: Choose η, λ > 0 small enough
  set η : ℝ := min (min (γ / 24) (1 / 48)) (min (Δ / 8408) (γ ^ 2 * Δ / 23040))
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hη_le : η ≤ 1 / 48 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h6η : 6 * η ≤ γ / 4 := by
    have : η ≤ γ / 24 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have h1051η : 1051 * η ≤ Δ / 8 := by
    have : η ≤ Δ / 8408 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hη_over : (144 * η + 576 * η ^ 2) / γ ^ 2 ≤ Δ / 32 := by
    have hη1 : η ≤ 1 := by linarith
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hηb : η ≤ γ ^ 2 * Δ / 23040 := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [div_le_iff₀ (sq_pos_of_pos hγ0)]
    nlinarith
  set lam : ℝ := min (1 / 4) ((γ ^ 2 * Δ / 512) ^ 2 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos (sq_pos_of_pos (by positivity)) hlog2_pos)
  have hlam_le : lam ≤ 1 / 4 := min_le_left _ _
  set χ : ℝ := Real.sqrt (lam * Real.log 2)
  have hχ_over : 16 * χ / γ ^ 2 ≤ Δ / 32 := by
    have h1 : lam * Real.log 2 ≤ (γ ^ 2 * Δ / 512) ^ 2 := by
      have hle : lam ≤ (γ ^ 2 * Δ / 512) ^ 2 / Real.log 2 := min_le_right _ _
      rwa [le_div_iff₀ hlog2_pos] at hle
    have h2 : χ ≤ γ ^ 2 * Δ / 512 := by
      calc χ ≤ Real.sqrt ((γ ^ 2 * Δ / 512) ^ 2) := Real.sqrt_le_sqrt h1
        _ = γ ^ 2 * Δ / 512 := Real.sqrt_sq (by positivity)
    rw [div_le_iff₀ (sq_pos_of_pos hγ0)]; linarith
  -- Step 3: Set explicit exponential-rate constants c > 0 and k0 : ℕ
  set C1 : ℝ := 64 / (γ ^ 2 * η ^ 2)
  set C2 : ℝ := (10 / lam + 2 * Real.pi) / η ^ 2
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by apply div_pos _ (sq_pos_of_pos hη0); linarith [Real.pi_pos, div_pos (by norm_num : (0 : ℝ) < 10) hlam0]
  set c : ℝ := 1 / (4 * C1 * Real.log 2)
  have hc_pos : 0 < c := by positivity
  set k0 : ℕ := max 1 (max (Nat.ceil (128 / (γ ^ 2 * Δ)) + 1)
    (Nat.ceil (2 * C2 + 4 * C1 * Real.log 4) + 1))
  refine ⟨c, k0, hc_pos, ?_⟩
  intro k n C D hk0 hLDC
  have hk_ge1 : 1 ≤ k := le_trans (le_max_left _ _) hk0
  -- Note s ≤ 1 from AdaptiveLDC at 0 errors
  have hs_le1 : s ≤ 1 := by
    have h0 := hLDC ⟨0, hk_ge1⟩ (fun _ => false) (C (fun _ => false))
      (by simp [hammingDist]; positivity)
    have hsp_le1 : D.successProb ⟨0, hk_ge1⟩ (C (fun _ => false)) false ≤ 1 := by
      unfold RandAdaptiveDecoder.successProb
      calc ∑ o : D.Ω, D.weight ⟨0, hk_ge1⟩ o * (if (D.tree ⟨0, hk_ge1⟩ o).eval (C (fun _ => false)) = false then 1 else 0)
          ≤ ∑ o : D.Ω, D.weight ⟨0, hk_ge1⟩ o * 1 := by
            apply Finset.sum_le_sum; intro o _
            apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg _ o); split_ifs <;> norm_num
        _ = 1 := by simp [D.weight_sum]
    linarith
  -- By Lemma 1 (injectivity), k ≤ n
  have hkn : k ≤ n := (lem_injectivity hδ0.le hs_gt_half hLDC).2
  have hn_ge1 : 1 ≤ n := le_trans hk_ge1 hkn
  have hn_large : 128 / (γ ^ 2 * Δ) ≤ (n : ℝ) := by
    have hk_large : (Nat.ceil (128 / (γ ^ 2 * Δ)) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk0)))
    exact le_trans (Nat.le_ceil _) (le_trans hk_large (by exact_mod_cast hkn))
  have h4n_over : 4 / (n : ℝ) / γ ^ 2 ≤ Δ / 32 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    rw [div_div, div_le_iff₀ (mul_pos hn_pos (sq_pos_of_pos hγ0))]
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hγ0) hΔ)] at hn_large
    linarith
  -- Step 4: Apply Lemma 2(2) (`lem_prior_part2`) to get A with divKL A ≤ 1/lam and average |covMat| ≤ χ
  let Csign : (Fin k → Bool) → (Fin n → ℝ) := fun x j => bitSign (C x j)
  have hCsign : ∀ x j, Csign x j = 1 ∨ Csign x j = -1 := fun x j => by
    simp only [Csign]; cases C x j <;> simp [bitSign]
  obtain ⟨A, hA_ne, hDA, hfrob, _, _⟩ := lem_prior_part2 (by omega : 0 < n) Csign hCsign hlam0
  have hcov_avg : (∑ j : Fin n, ∑ l : Fin n, |covMat Csign A j l|) / (n : ℝ) ^ 2 ≤ χ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    have hcs : (∑ j : Fin n, ∑ l : Fin n, |covMat Csign A j l|) ^ 2 ≤
        (n : ℝ) ^ 2 * frobNormSq (covMat Csign A) := by
      unfold frobNormSq
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
        (f := fun p : Fin n × Fin n => |covMat Csign A p.1 p.2|)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul, ← sq] at h1
      simpa only [sq_abs] using h1
    have hsq_le : ((∑ j : Fin n, ∑ l : Fin n, |covMat Csign A j l|) / (n : ℝ) ^ 2) ^ 2 ≤ lam * Real.log 2 := by
      rw [div_pow, show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
      rw [div_le_iff₀ (pow_pos hn_pos 4)]
      calc (∑ j : Fin n, ∑ l : Fin n, |covMat Csign A j l|) ^ 2
          ≤ (n : ℝ) ^ 2 * frobNormSq (covMat Csign A) := hcs
        _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * lam * Real.log 2) := mul_le_mul_of_nonneg_left hfrob (sq_nonneg _)
        _ = lam * Real.log 2 * (n : ℝ) ^ 4 := by ring
    calc (∑ j : Fin n, ∑ l : Fin n, |covMat Csign A j l|) / (n : ℝ) ^ 2
        = Real.sqrt (((∑ j : Fin n, ∑ l : Fin n, |covMat Csign A j l|) / (n : ℝ) ^ 2) ^ 2) :=
          (Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _))).symm
      _ ≤ Real.sqrt (lam * Real.log 2) := Real.sqrt_le_sqrt hsq_le
  -- Step 5: Show k ≤ C1 * ln(4n) + C2 by contradiction with Lemma 3 (`lem_t2_cover`) + `unan_decoder_bound`!
  have hk_bound : (k : ℝ) ≤ C1 * Real.log (4 * (n : ℝ)) + C2 := by
    by_contra hgt; push Not at hgt
    have hg_lt1 : γ / 2 < 1 := by
      have : γ < 1 / 4 := by simp only [γ]; linarith
      linarith
    have hcov_hyp : 16 * Real.log (4 * (n : ℝ)) / ((γ / 2) ^ 2 * η ^ 2) +
        (10 * divKL A + 2 * Real.pi) / η ^ 2 < (k : ℝ) := by
      have h1 : 16 * Real.log (4 * (n : ℝ)) / ((γ / 2) ^ 2 * η ^ 2) = C1 * Real.log (4 * (n : ℝ)) := by
        simp only [C1]; ring
      have h2 : (10 * divKL A + 2 * Real.pi) / η ^ 2 ≤ C2 := by
        simp only [C2]; apply div_le_div_of_nonneg_right _ (sq_nonneg η)
        have h10 : 10 * divKL A ≤ 10 / lam := by
          calc 10 * divKL A ≤ 10 * (1 / lam) := by linarith
            _ = 10 / lam := by ring
        linarith
      linarith
    have hex_cov : ∃ (i : Fin k) (S : Finset (Fin n)),
        (S.card : ℝ) ≤ γ / 2 * (n : ℝ) ∧
        |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ η ∧
        ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
          |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (C x j)) / (A.card : ℝ)| ≤ η := by
      by_contra hno
      push Not at hno
      have hno' : ∀ i : Fin k, |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ η →
          ∀ S : Finset (Fin n), (S.card : ℝ) ≤ γ / 2 * (n : ℝ) →
            ∃ U : Finset (Fin n), 1 ≤ U.card ∧ U.card ≤ 2 ∧ Disjoint U S ∧
              η < |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (C x j)) / (A.card : ℝ)| := by
        intro i hi S hS; exact hno i S hS hi
      have hlt := lem_t2_cover hk_ge1 hn_ge1 C A hA_ne (by positivity) hg_lt1 hη0 (by linarith) hno'
      linarith
    obtain ⟨i, S, hScard, hZ, hno_corr⟩ := hex_cov
    have hdec := unan_decoder_bound hn_ge1 C D hLDC hs_le1 A hA_ne i S (by simpa [γ] using hScard)
      ha0 haδ hη0 hη_le h6η hZ hno_corr hcov_avg hβ0 hregime
    have hover_tot : (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 ≤ Δ / 8 := by
      have hsplit : (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 =
          4 / (n : ℝ) / γ ^ 2 + 16 * χ / γ ^ 2 + (144 * η + 576 * η ^ 2) / γ ^ 2 := by ring
      rw [hsplit]; linarith
    have hdec' : s - (4 / (n : ℝ) + 16 * χ + 144 * η + 576 * η ^ 2) / γ ^ 2 ≤ (1 + β) / 2 + 1051 * η := hdec
    linarith
  -- Step 6: Deduce 2^(c * k) ≤ n from k ≤ C1 * ln(4n) + C2 and k ≥ k0!
  have hk_ge_C2 : 2 * C2 + 4 * C1 * Real.log 4 ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (2 * C2 + 4 * C1 * Real.log 4) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk0)))
    exact le_trans (Nat.le_ceil _) h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
  have hlog4n : Real.log (4 * (n : ℝ)) = Real.log 4 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) hn_pos.ne'
  rw [hlog4n] at hk_bound
  have hlog_n : (k : ℝ) / (4 * C1) ≤ Real.log (n : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * C1)]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    nlinarith
  have hexp_n : Real.exp ((k : ℝ) / (4 * C1)) ≤ (n : ℝ) := by
    calc Real.exp ((k : ℝ) / (4 * C1)) ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_n
      _ = (n : ℝ) := Real.exp_log hn_pos
  have h2pow : (2 : ℝ) ^ (c * (k : ℝ)) = Real.exp ((k : ℝ) / (4 * C1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; simp only [c]; field_simp [hC1_pos.ne', hlog2_pos.ne']
  rw [h2pow]; exact hexp_n

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

