import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.LocalW

/-!
# Lemma 5 (Fourier rounding), codimension-two form

Let `G(x) = 1_A(x) - 1_A(-x)`, `L = G^{=1}` (coefficients `2 ŝ_i`), and `e = 2a - 4W`.
If `exp(-2π²δ) ≤ 1 - 2π² e`, `δ ≤ s²`, `δ < 4W < (1-s)²`, then rounding the coefficients of
`L` to `½ℤ` yields `R = ½(±x_a ± x_b)`, and `B = {R = 1}` is a codimension-two subcube with
`Pr(A Δ B) ≤ (e + δ)/2`.
-/

open scoped BigOperators
open Real InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- `G(x) = 1_A(x) - 1_A(-x)`. -/
noncomputable def Gf {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : ℝ := ind A x - ind A (negPt x)

/-- `u_A = Pr(A ∩ (-A))`. -/
noncomputable def uA {n : ℕ} (A : Finset (Cube n)) : ℝ := avg (fun x => ind A x * ind A (negPt x))

theorem Gf_vals {n : ℕ} (A : Finset (Cube n)) (x : Cube n) :
    Gf A x = -1 ∨ Gf A x = 0 ∨ Gf A x = 1 := by
  unfold Gf ind; split_ifs <;> norm_num

theorem Gf_neg {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : Gf A (negPt x) = - Gf A x := by
  unfold Gf; rw [negPt_negPt]; ring

theorem uA_nonneg {n : ℕ} (A : Finset (Cube n)) : 0 ≤ uA A :=
  avg_nonneg fun x => mul_nonneg (ind_nonneg A x) (ind_nonneg A _)

theorem sgn_negPt {n : ℕ} (x : Cube n) (i : Fin n) : sgn ((negPt x) i) = - sgn (x i) :=
  sgn_flip (x i)

theorem avg_Gf_sgn {n : ℕ} (A : Finset (Cube n)) (i : Fin n) :
    avg (fun x => Gf A x * sgn (x i)) = 2 * coef A i := by
  have h2 : avg (fun x => ind A (negPt x) * sgn (x i)) = - coef A i := by
    have := avg_negPt (fun y => ind A y * sgn (y i))
    rw [show (fun x => ind A (negPt x) * sgn (x i)) =
      fun x => - (ind A (negPt x) * sgn ((negPt x) i)) from
        funext fun x => by rw [sgn_negPt]; ring, avg_neg', this]
    rfl
  unfold Gf
  rw [show (fun x => (ind A x - ind A (negPt x)) * sgn (x i)) =
    fun x => ind A x * sgn (x i) - ind A (negPt x) * sgn (x i) from
      funext fun x => by ring, avg_sub, h2]
  change coef A i - - coef A i = _; ring

theorem avg_Gf_sq {n : ℕ} (A : Finset (Cube n)) :
    avg (fun x => Gf A x ^ 2) = 2 * mass A - 2 * uA A := by
  have hpt : ∀ x, Gf A x ^ 2 = ind A x + ind A (negPt x) - 2 * (ind A x * ind A (negPt x)) :=
    fun x => by
      unfold Gf; have h1 := ind_sq A x; have h2 := ind_sq A (negPt x); nlinarith
  simp_rw [hpt]
  rw [avg_sub, avg_add, avg_mul_left, avg_negPt (ind A)]
  unfold mass uA; ring

theorem avg_Gf_sub_rsum_sq {n : ℕ} (A : Finset (Cube n)) (r : Fin n → ℝ) :
    avg (fun x => (Gf A x - rsum r x) ^ 2) =
      2 * mass A - 2 * uA A - 4 * W A + ∑ i, (2 * coef A i - r i) ^ 2 := by
  have hpt : ∀ x, (Gf A x - rsum r x) ^ 2 =
      Gf A x ^ 2 - 2 * (Gf A x * rsum r x) + rsum r x ^ 2 := fun x => by ring
  simp_rw [hpt]
  rw [avg_add, avg_sub, avg_mul_left, avg_Gf_sq, avg_mul_rsum, avg_rsum_sq]
  simp_rw [avg_Gf_sgn]
  have : ∑ i, (2 * coef A i - r i) ^ 2 =
      4 * ∑ i, coef A i ^ 2 - 2 * ∑ i, r i * (2 * coef A i) + ∑ i, r i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; unfold W; ring

/-- `E cos(2π L) ≥ 1 - 2π² ‖G - L‖²`. -/
theorem prod_cos_ge {n : ℕ} (A : Finset (Cube n)) :
    1 - 2 * π ^ 2 * avg (fun x => (Gf A x - rsum (fun i => 2 * coef A i) x) ^ 2) ≤
      ∏ i, Real.cos (2 * π * (2 * coef A i)) := by
  rw [← avg_cos_rsum]
  have hpt : ∀ x, 1 - 2 * π ^ 2 * (Gf A x - rsum (fun i => 2 * coef A i) x) ^ 2 ≤
      Real.cos (2 * π * rsum (fun i => 2 * coef A i) x) := by
    intro x
    set L := rsum (fun i => 2 * coef A i) x
    have hc : Real.cos (2 * π * L) = Real.cos (2 * π * (L - Gf A x)) := by
      rcases Gf_vals A x with h | h | h <;> rw [h]
      · rw [show 2 * π * (L - -1) = 2 * π * L + 2 * π by ring, Real.cos_add_two_pi]
      · rw [sub_zero]
      · rw [show 2 * π * (L - 1) = 2 * π * L - 2 * π by ring, Real.cos_sub_two_pi]
    rw [hc]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (L - Gf A x))
    nlinarith
  calc 1 - 2 * π ^ 2 * avg (fun x => (Gf A x - rsum (fun i => 2 * coef A i) x) ^ 2)
      = avg (fun x => 1 - 2 * π ^ 2 * (Gf A x - rsum (fun i => 2 * coef A i) x) ^ 2) := by
        rw [avg_sub, avg_mul_left, avg_const]
    _ ≤ _ := avg_mono hpt

/-- The symmetric difference bound: if `R ∈ {-1,0,1}` is odd and `B = {R = 1}`, then
`Pr(A Δ B) ≤ u_A + ‖G - R‖²/2`. -/
theorem symmDiff_le_of_round {n : ℕ} (A B : Finset (Cube n)) (R : Cube n → ℝ)
    (hR : ∀ x, R x = -1 ∨ R x = 0 ∨ R x = 1) (hRneg : ∀ x, R (negPt x) = - R x)
    (hB : ∀ x, x ∈ B ↔ R x = 1) :
    symmDiff A B ≤ uA A + avg (fun x => (Gf A x - R x) ^ 2) / 2 := by
  classical
  let I1 : Cube n → ℝ := fun x =>
    ((if Gf A x = 1 then 1 else 0) - (if R x = 1 then 1 else 0)) ^ 2
  have P1 : ∀ x, (ind A x - ind B x) ^ 2 ≤ ind A x * ind A (negPt x) + I1 x := by
    intro x
    simp only [I1, Gf, ind]
    by_cases hxA : x ∈ A <;> by_cases hnA : negPt x ∈ A <;>
      rcases hR x with h | h | h <;> simp [hxA, hnA, h, hB x] <;> norm_num
  have P2 : ∀ x, I1 x + I1 (negPt x) ≤ (Gf A x - R x) ^ 2 := by
    intro x
    simp only [I1, Gf_neg, hRneg]
    rcases Gf_vals A x with h | h | h <;> rcases hR x with h' | h' | h' <;>
      simp [h, h'] <;> norm_num
  have hI : avg (fun x => I1 (negPt x)) = avg I1 := avg_negPt I1
  have h1 : symmDiff A B ≤ uA A + avg I1 := by
    unfold symmDiff uA
    rw [← avg_add]; exact avg_mono P1
  have h2 : avg I1 + avg (fun x => I1 (negPt x)) ≤ avg (fun x => (Gf A x - R x) ^ 2) := by
    rw [← avg_add]; exact avg_mono P2
  rw [hI] at h2
  linarith

/-- Integer classification: `∑ k_i² < 4`, an even number of odd entries, `k ≠ 0`. -/
theorem classify_two {n : ℕ} (k : Fin n → ℤ) (hsum : ∑ i, ((k i : ℝ)) ^ 2 < 4)
    (hpar : Even (Finset.univ.filter (fun i => k i ≠ 0)).card) (hne : ∃ i, k i ≠ 0) :
    ∃ a b, a ≠ b ∧ (k a = 1 ∨ k a = -1) ∧ (k b = 1 ∨ k b = -1) ∧
      ∀ i, i ≠ a → i ≠ b → k i = 0 := by
  classical
  have hk : ∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1 := by
    intro i
    have h1 : ((k i : ℝ)) ^ 2 ≤ ∑ j, ((k j : ℝ)) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((k j : ℝ))) (Finset.mem_univ i)
    have h2 : (k i) ^ 2 < 4 := by exact_mod_cast (lt_of_le_of_lt h1 hsum)
    have : -1 ≤ k i ∧ k i ≤ 1 := by constructor <;> nlinarith
    omega
  set O := Finset.univ.filter (fun i => k i ≠ 0)
  have hsq : ∀ i, ((k i : ℝ)) ^ 2 = if k i ≠ 0 then 1 else 0 := by
    intro i; rcases hk i with h | h | h <;> simp [h]
  have hcard : (O.card : ℝ) < 4 := by
    have : ∑ i, ((k i : ℝ)) ^ 2 = O.card := by
      simp_rw [hsq]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    linarith
  have hpos : 0 < O.card := by
    obtain ⟨i, hi⟩ := hne
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hc2 : O.card = 2 := by
    have : O.card < 4 := by exact_mod_cast hcard
    obtain ⟨m, hm⟩ := hpar
    omega
  obtain ⟨a, b, hab, hO⟩ := Finset.card_eq_two.mp hc2
  have haO : a ∈ O := by rw [hO]; simp
  have hbO : b ∈ O := by rw [hO]; simp
  have ha : k a ≠ 0 := (Finset.mem_filter.mp haO).2
  have hb : k b ≠ 0 := (Finset.mem_filter.mp hbO).2
  refine ⟨a, b, hab, ?_, ?_, fun i hia hib => ?_⟩
  · rcases hk a with h | h | h
    · exact Or.inr h
    · exact absurd h ha
    · exact Or.inl h
  · rcases hk b with h | h | h
    · exact Or.inr h
    · exact absurd h hb
    · exact Or.inl h
  by_contra hi
  have : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [hO] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h
  · exact hia h
  · exact hib h

/-- **Lemma 5 (rounding), codimension-two form.** -/
theorem rounding {n : ℕ} (A : Finset (Cube n)) {δ s : ℝ} (hδ0 : 0 ≤ δ) (hs0 : 0 ≤ s)
    (hδs : δ ≤ s ^ 2)
    (hpos : 0 < 1 - 2 * π ^ 2 * (2 * mass A - 4 * W A))
    (hexp : Real.exp (-(2 * π ^ 2 * δ)) ≤ 1 - 2 * π ^ 2 * (2 * mass A - 4 * W A))
    (hR0 : δ < 4 * W A) (hcod : 4 * W A < (1 - s) ^ 2) (hs1 : s < 1) :
    ∃ a b : Fin n, ∃ τ : Cube n, a ≠ b ∧
      symmDiff A (subcube {a, b} τ) ≤ (2 * mass A - 4 * W A + δ) / 2 := by
  classical
  have hpi := Real.pi_pos
  set e := 2 * mass A - 4 * W A with he
  set g : Fin n → ℝ := fun i => 2 * coef A i with hg
  set k : Fin n → ℤ := fun i => round (2 * g i) with hk
  set r : Fin n → ℝ := fun i => (k i : ℝ) / 2 with hr
  set D := ∑ i, (g i - r i) ^ 2 with hD
  have hgr : ∀ i, |g i - r i| ≤ 1 / 4 := fun i => by
    have := abs_sub_round (2 * g i)
    have e2 : g i - r i = (2 * g i - round (2 * g i)) / 2 := by simp only [r, k]; ring
    rw [e2, abs_div, abs_two]; linarith
  -- factorization of the product with signs
  set c : Fin n → ℝ := fun i => Real.cos (2 * π * (g i - r i))
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    apply Real.cos_nonneg_of_mem_Icc
    have := abs_le.mp (hgr i)
    constructor <;> nlinarith
  have hcexp : ∀ i, c i ≤ Real.exp (-(2 * π ^ 2 * (g i - r i) ^ 2)) := fun i => by
    have h : |2 * π * (g i - r i)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
      nlinarith [hgr i]
    have := cos_le_exp_neg_sq h
    simp only [c]
    rwa [show (2 * π * (g i - r i)) ^ 2 / 2 = 2 * π ^ 2 * (g i - r i) ^ 2 by ring] at this
  have hfac : ∀ i, Real.cos (2 * π * (2 * coef A i)) =
      (if Odd (k i) then -1 else 1) * c i := fun i => by
    have e1 : 2 * π * (2 * coef A i) = 2 * π * (g i - r i) + (k i : ℝ) * π := by
      simp only [g, r]; ring
    rw [e1, Real.cos_add_int_mul_pi]
    rcases Int.even_or_odd (k i) with h | h
    · rw [h.neg_one_zpow, if_neg (Int.not_odd_iff_even.mpr h)]
    · rw [h.neg_one_zpow, if_pos h]
  have hprod : ∏ i, Real.cos (2 * π * (2 * coef A i)) =
      (-1) ^ (Finset.univ.filter (fun i => Odd (k i))).card * ∏ i, c i := by
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one]
  have hc_prod : ∏ i, c i ≤ Real.exp (-(2 * π ^ 2 * D)) := by
    have e1 : -(2 * π ^ 2 * D) = ∑ i, -(2 * π ^ 2 * (g i - r i) ^ 2) := by
      rw [hD, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [e1, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hc0 i) (fun i _ => hcexp i)
  -- the lower bound
  have hlow := prod_cos_ge A
  have hGL : avg (fun x => (Gf A x - rsum (fun i => 2 * coef A i) x) ^ 2) ≤ e := by
    rw [avg_Gf_sub_rsum_sq]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    linarith [uA_nonneg A]
  have hlow' : 1 - 2 * π ^ 2 * e ≤ ∏ i, Real.cos (2 * π * (2 * coef A i)) := by
    have : 0 ≤ 2 * π ^ 2 := by positivity
    nlinarith
  rw [hprod] at hlow'
  have hcp0 : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => hc0 i
  -- parity
  have hpar : Even (Finset.univ.filter (fun i => Odd (k i))).card := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hlow'
    linarith
  rw [hpar.neg_one_pow, one_mul] at hlow'
  -- `D ≤ δ`
  have hDδ : D ≤ δ := by
    by_contra hlt; push_neg at hlt
    have : Real.exp (-(2 * π ^ 2 * D)) < Real.exp (-(2 * π ^ 2 * δ)) := by
      rw [Real.exp_lt_exp]; have : 0 < 2 * π ^ 2 := by positivity
      nlinarith
    linarith
  -- norms
  have hg2 : ∑ i, g i ^ 2 = 4 * W A := by
    simp only [g, mul_pow]; rw [← Finset.mul_sum]; unfold W; ring
  have hr2 : ∑ i, r i ^ 2 < 1 := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -g i) (fun i => g i - r i)
    simp only [neg_sq] at hcs
    have hsD : Real.sqrt D ≤ s := by
      rw [Real.sqrt_le_left hs0]; linarith
    set ℓ := Real.sqrt (∑ i, g i ^ 2)
    have hℓ : ℓ < 1 - s := by
      rw [show ℓ = Real.sqrt (∑ i, g i ^ 2) from rfl, hg2]
      rw [Real.sqrt_lt' (by linarith)]; exact hcod
    have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
    have hℓ2 : ℓ ^ 2 = ∑ i, g i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hexp2 : ∑ i, r i ^ 2 = ∑ i, g i ^ 2 + 2 * ∑ i, (-g i) * (g i - r i) + D := by
      rw [hD, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have : ∑ i, (-g i) * (g i - r i) ≤ ℓ * s :=
      hcs.trans (mul_le_mul_of_nonneg_left hsD hℓ0)
    have hDs : D ≤ s ^ 2 := hDδ.trans hδs
    nlinarith
  have hk2 : ∑ i, ((k i : ℝ)) ^ 2 < 4 := by
    have : ∑ i, ((k i : ℝ)) ^ 2 = 4 * ∑ i, r i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [r]; ring
    linarith
  have hne : ∃ i, k i ≠ 0 := by
    by_contra hall; push_neg at hall
    have : D = 4 * W A := by
      rw [hD, ← hg2]; exact Finset.sum_congr rfl fun i _ => by simp [r, hall i]
    linarith
  have hodd_eq : Finset.univ.filter (fun i => Odd (k i)) =
      Finset.univ.filter (fun i => k i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : ((k i : ℝ)) ^ 2 ≤ ∑ j, ((k j : ℝ)) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((k j : ℝ))) (Finset.mem_univ i)
    have h2 : (k i) ^ 2 < 4 := by exact_mod_cast (lt_of_le_of_lt h1 hk2)
    have : -1 ≤ k i ∧ k i ≤ 1 := by constructor <;> nlinarith
    rcases (by omega : k i = -1 ∨ k i = 0 ∨ k i = 1) with h | h | h <;> rw [h] <;> decide
  rw [hodd_eq] at hpar
  obtain ⟨a, b, hab, ha, hb, hrest⟩ := classify_two k hk2 hpar hne
  -- the rounded form and its level set
  set τ : Cube n := fun i => if k i = 1 then 0 else 1
  have hsgnτ : ∀ i, k i = 1 ∨ k i = -1 → sgn (τ i) = k i := fun i hi => by
    rcases hi with h | h <;> simp [τ, h, sgn]
  have hRform : ∀ x, rsum r x = ((k a : ℝ) * sgn (x a) + (k b : ℝ) * sgn (x b)) / 2 := by
    intro x
    unfold rsum
    rw [sum_split2 (fun i => r i * sgn (x i)) hab]
    rw [Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      simp [r, hrest i hi.2 hi.1]]
    simp only [r]; ring
  have hval : ∀ (kk : ℤ) (bb : Fin 2), kk = 1 ∨ kk = -1 →
      ((kk : ℝ) * sgn bb = 1 ∨ (kk : ℝ) * sgn bb = -1) := by
    intro kk bb hkk
    rcases hkk with h | h <;> rcases sgn_eq_one_or bb with h' | h' <;> simp [h, h']
  have hRvals : ∀ x, rsum r x = -1 ∨ rsum r x = 0 ∨ rsum r x = 1 := by
    intro x; rw [hRform]
    rcases hval (k a) (x a) ha with h1 | h1 <;> rcases hval (k b) (x b) hb with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hBmem : ∀ x, x ∈ subcube {a, b} τ ↔ rsum r x = 1 := by
    intro x
    rw [hRform]
    simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    have key : ∀ i, (k i = 1 ∨ k i = -1) → (x i = τ i ↔ (k i : ℝ) * sgn (x i) = 1) := by
      intro i hi
      constructor
      · intro hx; rw [hx, hsgnτ i hi]
        rcases hi with h | h <;> rw [h] <;> norm_num
      · intro hx
        have hs : sgn (x i) = sgn (τ i) := by
          rw [hsgnτ i hi]
          rcases hi with h | h <;> rw [h] at hx ⊢ <;> push_cast at hx ⊢ <;> linarith
        revert hs; generalize x i = u; generalize τ i = t
        fin_cases u <;> fin_cases t <;> simp [sgn] <;> norm_num
    rw [key a ha, key b hb]
    rcases hval (k a) (x a) ha with h1 | h1 <;> rcases hval (k b) (x b) hb with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hsd := symmDiff_le_of_round A (subcube {a, b} τ) (rsum r) hRvals
    (fun x => rsum_negPt r x) hBmem
  rw [avg_Gf_sub_rsum_sq] at hsd
  refine ⟨a, b, τ, hab, ?_⟩
  have hD' : ∑ i, (2 * coef A i - r i) ^ 2 = D := rfl
  rw [hD'] at hsd
  linarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
