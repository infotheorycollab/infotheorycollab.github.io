import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Subcube

/-!
# Elementary level-one facts

* `avg_pos_sq`: `E[S₊²] = ‖m‖²/2` for a Rademacher sum `S`.
* Lemma 2 (`W_le_half`, `fwy_eq`): `W(A) ≤ a/2` with equality only for subcubes of
  codimension one or two.
* Lemma 3 (`stoploss`): `a (v - t) ≤ E[(|S| - t)₊]/2`.
* The Hölder case (`holder_case`): `a v² < 3/2`, hence `a(v-1) < 1/4 - (v²-6v+6)/(4v²)`.
-/

open scoped BigOperators
open InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

theorem avg_pos_sq {n : ℕ} (m : Fin n → ℝ) :
    avg (fun x => max (rsum m x) 0 ^ 2) = (∑ i, m i ^ 2) / 2 := by
  have hsym := avg_negPt (fun x => max (rsum m x) 0 ^ 2)
  simp only [rsum_negPt] at hsym
  have hpt : ∀ x, max (rsum m x) 0 ^ 2 + max (-rsum m x) 0 ^ 2 = rsum m x ^ 2 := by
    intro x
    rcases le_total 0 (rsum m x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have := avg_add (fun x => max (rsum m x) 0 ^ 2) (fun x => max (-rsum m x) 0 ^ 2)
  simp only [hpt, avg_rsum_sq] at this
  linarith

theorem coef_empty {n : ℕ} (i : Fin n) : coef (∅ : Finset (Cube n)) i = 0 := by
  simp [coef, ind, avg]

theorem W_empty {n : ℕ} : W (∅ : Finset (Cube n)) = 0 := by simp [W, coef_empty]

theorem mass_empty {n : ℕ} : mass (∅ : Finset (Cube n)) = 0 := by simp [mass, ind, avg]

/-- The Cauchy–Schwarz step shared by Lemma 2 and its equality case. -/
theorem fwy_chain {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) :
    W A / mass A ≤ avg (fun x => ind A x * max (rsum (centroid A) x) 0) ∧
    avg (fun x => ind A x * max (rsum (centroid A) x) 0) ≤
      Real.sqrt (mass A) * Real.sqrt (W A / mass A ^ 2 / 2) := by
  constructor
  · rw [← avg_ind_rsum_centroid]
    exact avg_mono fun x => mul_le_mul_of_nonneg_left (le_max_left _ _) (ind_nonneg A x)
  · have h2 := avg_cauchy (ind A) (fun x => max (rsum (centroid A) x) 0)
    simp only [ind_sq] at h2
    rwa [avg_pos_sq, sum_centroid_sq] at h2

/-- **Lemma 2 (inequality).** `W(A) ≤ a/2`, i.e. `a v ≤ 1/2`. -/
theorem W_le_half {n : ℕ} (A : Finset (Cube n)) : W A ≤ mass A / 2 := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA; rw [W_empty, mass_empty]; norm_num
  · have ha := mass_pos hA
    have hW := W_nonneg A
    obtain ⟨h1, h2⟩ := fwy_chain hA
    have h3 := h1.trans h2
    have h4 : (W A / mass A) ^ 2 ≤ mass A * (W A / mass A ^ 2 / 2) := by
      have := pow_le_pow_left₀ (div_nonneg hW ha.le) h3 2
      rwa [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)] at this
    have e : mass A * (W A / mass A ^ 2 / 2) = (W A / mass A) / 2 := by
      field_simp
    rw [e] at h4
    have ht : W A / mass A ≤ 1 / 2 := by
      nlinarith [div_nonneg hW ha.le]
    rw [div_le_iff₀ ha] at ht
    linarith

/-- The sign point of a vector: `c_i * sgn(σ_i) = |c_i|`. -/
noncomputable def signPt {n : ℕ} (c : Fin n → ℝ) : Cube n := fun i => if 0 ≤ c i then 0 else 1

theorem mul_sgn_signPt {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    c i * sgn (signPt c i) = |c i| := by
  unfold signPt
  split_ifs with h
  · simp [sgn, abs_of_nonneg h]
  · simp [sgn, abs_of_neg (not_le.mp h)]

theorem mul_sgn_le_abs (c : ℝ) (b : Fin 2) : c * sgn b ≤ |c| := by
  rcases sgn_eq_one_or b with h | h <;> rw [h]
  · simp [le_abs_self]
  · simp [neg_le_abs]

/-- Points where every nonzero coefficient is aligned are exactly where `S = ∑ |c_i|`. -/
theorem rsum_eq_sum_abs_iff {n : ℕ} (c : Fin n → ℝ) (x : Cube n) :
    rsum c x = ∑ i, |c i| ↔ ∀ i, c i ≠ 0 → x i = signPt c i := by
  have hdiff : ∑ i, |c i| - rsum c x = ∑ i, (|c i| - c i * sgn (x i)) := by
    rw [rsum, ← Finset.sum_sub_distrib]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ |c i| - c i * sgn (x i) :=
    fun i _ => sub_nonneg.mpr (mul_sgn_le_abs _ _)
  constructor
  · intro h i hi
    have h0 : ∑ i, (|c i| - c i * sgn (x i)) = 0 := by rw [← hdiff, h, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
    by_contra hne
    have hsx : sgn (x i) = - sgn (signPt c i) := by
      revert hne; generalize x i = b; generalize signPt c i = s
      fin_cases b <;> fin_cases s <;> simp [sgn]
    have h1 := mul_sgn_signPt c i
    rw [hsx, mul_neg, h1] at this
    have : |c i| = 0 := by linarith
    exact hi (abs_eq_zero.mp this)
  · intro h
    have : ∀ i ∈ Finset.univ, |c i| - c i * sgn (x i) = 0 := by
      intro i _
      by_cases hi : c i = 0
      · simp [hi]
      · rw [h i hi, mul_sgn_signPt, sub_self]
    have h0 := Finset.sum_eq_zero this
    linarith

private theorem two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- **Lemma 2 (equality).** `W(A) = a/2` forces a subcube of codimension one or two. -/
theorem fwy_eq {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) (hEq : W A = mass A / 2) :
    ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 1 ∨ I.card = 2) ∧ A = subcube I σ := by
  classical
  have ha := mass_pos hA
  set a := mass A with ha_def
  set c := centroid A with hc_def
  set S := rsum c with hS_def
  set v := ∑ i, c i ^ 2 with hv_def
  have hv : v = W A / a ^ 2 := sum_centroid_sq A
  have hva : v * a = 1 / 2 := by rw [hv, hEq]; field_simp
  have hvpos : 0 < v := by nlinarith
  obtain ⟨h1, h2⟩ := fwy_chain hA
  rw [← hc_def, ← hS_def] at h1 h2
  rw [← hv] at h2
  have hsq : Real.sqrt a * Real.sqrt (v / 2) = 1 / 2 := by
    rw [← Real.sqrt_mul ha.le, show a * (v / 2) = (1/2) ^ 2 by nlinarith,
      Real.sqrt_sq (by norm_num)]
  have hJ : avg (fun x => ind A x * max (S x) 0) = 1 / 2 := by
    have : W A / a = 1 / 2 := by rw [hEq]; field_simp
    linarith
  -- E[(S₊ - v 1_A)²] = 0
  have hvar : avg (fun x => (max (S x) 0 - v * ind A x) ^ 2) = 0 := by
    have hexp : (fun x => (max (S x) 0 - v * ind A x) ^ 2) = fun x =>
        max (S x) 0 ^ 2 - (2 * v) * (ind A x * max (S x) 0) + v ^ 2 * ind A x := by
      funext x
      have := ind_sq A x
      nlinarith [this]
    rw [hexp, avg_add, avg_sub, avg_mul_left, avg_mul_left, hJ, hS_def, avg_pos_sq]
    change v / 2 - 2 * v * (1 / 2) + v ^ 2 * a = 0
    nlinarith [hva]
  have hpt : ∀ x, max (S x) 0 = v * ind A x := by
    intro x
    have := eq_zero_of_avg_eq_zero (fun y => sq_nonneg (max (S y) 0 - v * ind A y)) hvar x
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have memA : ∀ x, x ∈ A ↔ S x = v := by
    intro x
    constructor
    · intro hx
      have h := hpt x
      simp only [ind, hx, ite_true, mul_one] at h
      rcases le_total (S x) 0 with hs | hs
      · rw [max_eq_right hs] at h; linarith
      · rwa [max_eq_left hs] at h
    · intro hx
      have h := hpt x
      rw [hx, max_eq_left hvpos.le] at h
      by_contra hn
      simp only [ind, hn, ite_false, mul_zero] at h
      linarith
  -- the sign point
  set σ := signPt c
  have hSσ : S σ = ∑ i, |c i| := by
    simp only [hS_def, rsum]
    exact Finset.sum_congr rfl fun i _ => mul_sgn_signPt c i
  obtain ⟨y, hy⟩ := hA
  have hge : v ≤ S σ := by
    rw [← (memA y).mp hy, hSσ]
    exact Finset.sum_le_sum fun i _ => mul_sgn_le_abs _ _
  have hSσv : S σ = v := by
    have h := hpt σ
    rw [max_eq_left (hvpos.le.trans hge)] at h
    unfold ind at h
    split_ifs at h with hm
    · linarith
    · linarith
  -- |c_i| = c_i²
  have hci : ∀ i, |c i| = c i ^ 2 := by
    have hle : ∀ i ∈ Finset.univ, 0 ≤ |c i| - c i ^ 2 := by
      intro i _
      have hb := abs_centroid_le_one ⟨y, hy⟩ i
      rw [← hc_def] at hb
      rw [← sq_abs]
      nlinarith [abs_nonneg (c i)]
    have hsum : ∑ i, (|c i| - c i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← hSσ, hSσv]; linarith [hv_def]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum i (Finset.mem_univ i)
    linarith
  set I := Finset.univ.filter (fun i => c i ≠ 0) with hI_def
  have hvI : v = I.card := by
    rw [hv_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => c i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ c i ≠ 0), c i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [Finset.mem_filter, not_not] at hi; simp [hi.2]
    have h1 : ∑ i ∈ I, c i ^ 2 = ∑ i ∈ I, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => by
        simp only [hI_def, Finset.mem_filter] at hi
        have h := hci i
        have hpos : 0 < |c i| := abs_pos.mpr hi.2
        have : |c i| = 1 := by
          rw [← sq_abs] at h; nlinarith
        rw [← sq_abs, this, one_pow]
    rw [h0, add_zero, h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hAeq : A = subcube I σ := by
    ext x
    rw [memA x]
    unfold subcube
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hI_def, ne_eq]
    rw [← hSσv, hSσ, rsum_eq_sum_abs_iff]
  refine ⟨I, σ, ?_, hAeq⟩
  have hmass : a = (1/2) ^ I.card := by rw [ha_def, hAeq, mass_subcube]
  have hk : (I.card : ℝ) * (1/2) ^ I.card = 1 / 2 := by rw [← hvI, ← hmass, hva]
  set k := I.card
  have hk2 : k * 2 = 2 ^ k := by
    have : (k : ℝ) * 2 = 2 ^ k := by
      have h2k : (2:ℝ) ^ k * (1/2) ^ k = 1 := by rw [← mul_pow]; norm_num
      nlinarith [h2k, pow_pos (show (0:ℝ) < 2 by norm_num) k]
    exact_mod_cast this
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · simp at hk2
    · left; rfl
    · right; rfl
  · have := two_mul_lt_two_pow hk3; omega

/-- **Lemma 3 (variable-threshold stop-loss).** For `t ≥ 0`,
`a (v - t) ≤ E[(|S| - t)₊] / 2` with `S = ⟨c(A), X⟩`. -/
theorem stoploss {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    mass A * (∑ i, centroid A i ^ 2 - t) ≤
      avg (fun x => max (|rsum (centroid A) x| - t) 0) / 2 := by
  have ha := mass_pos hA
  rw [← avg_pos_part_half _ ht]
  have hlin : avg (fun x => ind A x * (rsum (centroid A) x - t)) =
      mass A * (∑ i, centroid A i ^ 2 - t) := by
    have : (fun x => ind A x * (rsum (centroid A) x - t)) =
        fun x => ind A x * rsum (centroid A) x - t * ind A x := by funext x; ring
    rw [this, avg_sub, avg_mul_left, avg_ind_rsum_centroid, sum_centroid_sq]
    change W A / mass A - t * mass A = _
    field_simp
  rw [← hlin]
  refine avg_mono fun x => ?_
  unfold ind
  split_ifs
  · rw [one_mul]; exact le_max_left _ _
  · rw [zero_mul]; exact le_max_right _ _

/-- **Hölder case.** `a v² < 3/2` for nonempty `A` with `v > 0`. -/
theorem holder_case {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty)
    (hv : 0 < ∑ i, centroid A i ^ 2) :
    mass A * (∑ i, centroid A i ^ 2) ^ 2 < 3 / 2 := by
  have ha := mass_pos hA
  set a := mass A
  set c := centroid A
  set v := ∑ i, c i ^ 2 with hv_def
  set S := rsum c
  have hS4 : avg (fun x => max (S x) 0 ^ 4) < 3 / 2 * v ^ 2 := by
    have hsym := avg_negPt (fun x => max (S x) 0 ^ 4)
    simp only [S, rsum_negPt] at hsym
    have hpt : ∀ x, max (S x) 0 ^ 4 + max (-S x) 0 ^ 4 = S x ^ 4 := by
      intro x
      rcases le_total 0 (S x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have := avg_add (fun x => max (S x) 0 ^ 4) (fun x => max (-S x) 0 ^ 4)
    simp only [hpt, S, avg_rsum_four] at this
    have h4pos : 0 < ∑ i, c i ^ 4 := by
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra h; push_neg at h; simp [hv_def, h] at hv
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
        (fun j _ => by positivity : ∀ j ∈ Finset.univ, 0 ≤ c j ^ 4) (Finset.mem_univ i))
    simp only [S] at hsym ⊢
    rw [← hv_def] at this
    linarith
  -- Cauchy–Schwarz twice: (a v)^4 ≤ E[S₊⁴] a³
  have hJ : a * v ≤ avg (fun x => ind A x * max (S x) 0) := by
    have := avg_ind_rsum_centroid A
    rw [sum_centroid_sq] at hv_def
    have e : W A / a = a * v := by
      rw [hv_def]; change W A / mass A = mass A * (W A / mass A ^ 2); field_simp
    rw [← e, ← this]
    exact avg_mono fun x => mul_le_mul_of_nonneg_left (le_max_left _ _) (ind_nonneg A x)
  have hc1 := avg_cauchy (ind A) (fun x => ind A x * max (S x) 0 ^ 2)
  have hc2 := avg_cauchy (ind A) (fun x => max (S x) 0)
  -- E[1_A S₊] ≤ √a √E[1_A S₊²],  E[1_A S₊²] ≤ √a √E[S₊⁴]
  have hc2' : avg (fun x => ind A x * max (S x) 0) ≤
      Real.sqrt a * Real.sqrt (avg (fun x => ind A x * max (S x) 0 ^ 2)) := by
    have := avg_cauchy (ind A) (fun x => ind A x * max (S x) 0)
    simp only [ind_sq] at this
    have e1 : (fun x => ind A x * (ind A x * max (S x) 0)) = fun x => ind A x * max (S x) 0 := by
      funext x; rw [← mul_assoc, ← sq, ind_sq]
    have e2 : (fun x => (ind A x * max (S x) 0) ^ 2) = fun x => ind A x * max (S x) 0 ^ 2 := by
      funext x; rw [mul_pow, ind_sq]
    rw [e1, e2] at this
    exact this
  have hc1' : avg (fun x => ind A x * max (S x) 0 ^ 2) ≤
      Real.sqrt a * Real.sqrt (avg (fun x => max (S x) 0 ^ 4)) := by
    have := avg_cauchy (ind A) (fun x => max (S x) 0 ^ 2)
    simp only [ind_sq] at this
    have e : (fun x => (max (S x) 0 ^ 2) ^ 2) = fun x => max (S x) 0 ^ 4 := by
      funext x; ring
    rwa [e] at this
  have hav : 0 < a * v := by positivity
  have hQ : 0 ≤ avg (fun x => ind A x * max (S x) 0 ^ 2) :=
    avg_nonneg fun x => mul_nonneg (ind_nonneg A x) (sq_nonneg _)
  have hR : 0 ≤ avg (fun x => max (S x) 0 ^ 4) := avg_nonneg fun x => by positivity
  -- square the chain
  have s1 : (a * v) ^ 2 ≤ a * avg (fun x => ind A x * max (S x) 0 ^ 2) := by
    have := pow_le_pow_left₀ hav.le (hJ.trans hc2') 2
    rwa [mul_pow (Real.sqrt a), Real.sq_sqrt ha.le, Real.sq_sqrt hQ] at this
  have s2 : (avg (fun x => ind A x * max (S x) 0 ^ 2)) ^ 2 ≤ a * avg (fun x => max (S x) 0 ^ 4) := by
    have := pow_le_pow_left₀ hQ hc1' 2
    rwa [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hR] at this
  set Q := avg (fun x => ind A x * max (S x) 0 ^ 2)
  set R := avg (fun x => max (S x) 0 ^ 4)
  -- (a v)^4 ≤ a² Q² ≤ a³ R < a³ (3/2) v²
  have s3 : (a * v) ^ 4 ≤ a ^ 3 * R := by
    have : ((a * v) ^ 2) ^ 2 ≤ (a * Q) ^ 2 := pow_le_pow_left₀ (by positivity) s1 2
    nlinarith [mul_le_mul_of_nonneg_left s2 (sq_nonneg a)]
  have s4 : a ^ 3 * R < a ^ 3 * (3 / 2 * v ^ 2) := mul_lt_mul_of_pos_left hS4 (by positivity)
  have : a ^ 3 * v ^ 2 * (a * v ^ 2) < a ^ 3 * v ^ 2 * (3 / 2) := by nlinarith
  exact lt_of_mul_lt_mul_left this (by positivity)

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
