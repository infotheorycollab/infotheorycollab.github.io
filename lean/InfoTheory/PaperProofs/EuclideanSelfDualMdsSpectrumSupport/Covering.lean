module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def count (T : Finset G) (k : ℕ) (g : G) :=
  ((T.powersetCard k).filter fun S => ∑ x ∈ S, x = g).card

def coeff (T : Finset G) (k : ℕ) (χ : AddChar G ℂ) :=
  ∑ S ∈ T.powersetCard k, χ (∑ x ∈ S, x)

theorem inversion (T : Finset G) (k : ℕ) (g : G) :
    (Fintype.card G : ℂ) * count T k g =
      ∑ χ : AddChar G ℂ, χ (-g) * coeff T k χ := by
  simp_rw [coeff, mul_sum, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite, neg_add_eq_sub, sub_eq_zero]
  unfold count
  rw [← sum_filter]
  simp [mul_comm]

theorem discrepancy (T : Finset G) (k : ℕ) (g : G) (B : ℝ)
    (hB : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖coeff T k χ‖ ≤ B) :
    |(Fintype.card G : ℝ) * count T k g - T.card.choose k| ≤
      ((Fintype.card G - 1 : ℕ) : ℝ) * B := by
  have he : (Fintype.card G : ℂ) * count T k g - T.card.choose k =
      ∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, χ (-g) * coeff T k χ := by
    rw [inversion, ← sum_erase_add _ _ (mem_univ (0 : AddChar G ℂ))]
    simp [coeff, card_powersetCard]
  have hb : ‖∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, χ (-g) * coeff T k χ‖ ≤
      ∑ _χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, B := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun χ hχ => ?_
    rw [norm_mul, χ.norm_apply, one_mul]
    exact hB χ (mem_erase.mp hχ).1
  rw [← he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    AddChar.card_eq] at hb
  have cast : ‖(Fintype.card G : ℂ) * count T k g - T.card.choose k‖ =
       |(Fintype.card G : ℝ) * count T k g - T.card.choose k| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simp
  rwa [cast] at hb

theorem covering_of_lt (T : Finset G) (k : ℕ) (g : G) (B : ℝ)
    (hB : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖coeff T k χ‖ ≤ B)
    (h : ((Fintype.card G - 1 : ℕ) : ℝ) * B < T.card.choose k) :
    ∃ S ∈ T.powersetCard k, ∑ x ∈ S, x = g := by
  have hpos : 0 < count T k g := by
    by_contra! hz
    have hb := (abs_le.mp (discrepancy T k g B hB)).1
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hb
    linarith
  obtain ⟨S,hs⟩ := card_pos.mp hpos
  exact ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2⟩

variable {ι : Type*} [LinearOrder ι]
def signProduct (T : Finset ι) (i : ι) : ℤ :=
  ∏ j ∈ T.erase i, if i < j then (1 : ℤ) else -1

theorem tournament (T : Finset ι) (h : 2 ≤ T.card) :
    ∃ i ∈ T, ∃ j ∈ T, signProduct T i ≠ signProduct T j := by
  have hT : T.Nonempty := card_pos.mp (by omega)
  let i := T.min' hT
  have hi : i ∈ T := min'_mem T hT
  have hU : (T.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  let j := (T.erase i).min' hU
  have hj := mem_erase.mp (show j ∈ T.erase i from min'_mem _ hU)
  have hlt (x : ι) (hx : x ∈ T.erase i) : i < x :=
    lt_of_le_of_ne (min'_le T x (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
  have si : signProduct T i = 1 :=
    prod_eq_one fun x hx => ite_eq_left (hlt x hx)
  have sj : signProduct T j = -1 := by
    have hmem : i ∈ T.erase j := mem_erase.mpr ⟨hj.1.symm,hi⟩
    unfold signProduct
    rw [← mul_prod_erase _ _ hmem, ite_eq_right (not_lt_of_ge (hlt j (mem_erase.mpr hj)).le)]
    have hone : (∏ x ∈ (T.erase j).erase i, if j < x then (1 : ℤ) else -1) = 1 := by
      refine prod_eq_one fun x hx => ?_
      obtain ⟨hxi,hx'⟩ := mem_erase.mp hx
      obtain ⟨hxj,hxt⟩ := mem_erase.mp hx'
      exact ite_eq_left (lt_of_le_of_ne (min'_le (T.erase i) x
        (mem_erase.mpr ⟨hxi,hxt⟩)) hxj.symm)
    rw [hone, mul_one]
  exact ⟨i,hi,j,hj.2,by rw [si,sj]; decide⟩

omit [Fintype G] in
/-- Orthogonality over a cyclic group slightly larger than the polynomial degree
extracts a single elementary symmetric coefficient. -/
theorem coeff_le (T : Finset G) (k : ℕ) (hk : k ≤ T.card) (χ : AddChar G ℂ)
    (B : ℝ) (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖∏ x ∈ T, (1 + χ x * z)‖ ≤ B) :
    ‖coeff T k χ‖ ≤ B := by
  let R := ZMod (T.card + 1)
  let f (ψ : AddChar R ℂ) := ψ (-(k : R)) * ∏ x ∈ T, (1 + χ x * ψ 1)
  have hf (ψ : AddChar R ℂ) : f ψ =
      ∑ S ∈ T.powerset, χ (∑ x ∈ S, x) * ψ ((S.card : R) - k) := by
    unfold f
    rw [prod_one_add, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    clear hS
    have hp : ∏ x ∈ S, χ x = χ (∑ x ∈ S, x) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]
    rw [prod_mul_distrib, hp, prod_const, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      mul_one, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  have hi : ∑ ψ : AddChar R ℂ, f ψ = (Fintype.card R : ℂ) * coeff T k χ := by
    simp_rw [hf]
    rw [sum_comm, coeff, powersetCard_eq_filter, sum_filter, mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have hS := card_le_card (mem_powerset.mp hs)
    have he : ((S.card : R) - k = 0) ↔ S.card = k := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [← mul_sum, AddChar.sum_apply_eq_ite, if_congr he rfl rfl]
    split <;> simp [mul_comm]
  have h : ‖∑ ψ : AddChar R ℂ, f ψ‖ ≤ ∑ _ψ : AddChar R ℂ, B := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun ψ _ => ?_
    unfold f
    rw [norm_mul, ψ.norm_apply, one_mul]
    exact hB _ (ψ.norm_apply _)
  rw [hi, norm_mul, Complex.norm_natCast, sum_const, nsmul_eq_mul, card_univ, AddChar.card_eq] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast Fintype.card_pos)

theorem product_le (T : Finset G) (hT : 0 < T.card) (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∏ x ∈ T, (1 + χ x * z)‖ ≤ (2 * (Fintype.card G : ℝ) / T.card) ^ ((T.card : ℝ) / 2) := by
  have hc : ‖∑ x ∈ T, χ x‖ ≤ (Fintype.card G : ℝ) - T.card := by
    have hs := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
    rw [← sum_add_sum_compl T] at hs
    rw [eq_neg_of_add_eq_zero_left hs, norm_neg]
    apply (norm_sum_le _ _).trans
    simp [χ.norm_apply, card_compl, Nat.cast_sub (card_le_univ T)]
  have hsq (x : G) : ‖1 + χ x * z‖ ^ 2 = 2 + 2 * (χ x * z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp [χ.norm_apply, hz]
    ring
  have hs : ∑ x ∈ T, ‖1 + χ x * z‖ ^ 2 ≤ 2 * (Fintype.card G : ℝ) := by
    simp_rw [hsq]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, ← sum_mul]
    have h := Complex.re_le_norm ((∑ x ∈ T, χ x) * z)
    rw [norm_mul, hz, mul_one] at h
    linarith
  have ha := Real.geom_mean_le_arith_mean T (fun _ => 1) (fun x => ‖1 + χ x * z‖ ^ 2)
    (by simp) (by simp [hT]) (by intro i _; positivity)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, prod_pow,
    ← norm_prod] at ha
  have hb := ha.trans (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _))
  have hp := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ (T.card : ℝ) / 2 by positivity)
  rw [← Real.rpow_mul (by positivity), inv_mul_eq_div, div_right_comm,
    div_self (by exact_mod_cast hT.ne' : (T.card : ℝ) ≠ 0), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] at hp
  exact hp


/-- Lemma 1, exact count inequality. -/
theorem count_lower (T : Finset G) (hT : 0 < T.card) (k : ℕ) (hk : k ≤ T.card) (g : G) :
    (T.card.choose k : ℝ) - ((Fintype.card G : ℝ) - 1) *
      (2 * (Fintype.card G : ℝ) / T.card) ^ ((T.card : ℝ) / 2) ≤
        Fintype.card G * (count T k g : ℝ) := by
  have hd := (abs_le.mp (discrepancy T k g _
    (fun χ hχ => coeff_le T k hk χ _ (product_le T hT χ hχ)))).1
  rw [Nat.cast_sub (show 1 ≤ Fintype.card G from Fintype.card_pos), Nat.cast_one] at hd
  linarith

theorem middle_lower (N : ℕ) :
    (2 : ℝ) ^ N ≤ ((N : ℝ) + 1) * N.choose (N / 2) := by
  have h : 2 ^ N ≤ (N + 1) * N.choose (N / 2) := by
    rw [← Nat.sum_range_choose]
    simpa using sum_le_sum (s := range (N+1)) (fun i _ => Nat.choose_le_middle i N)
  exact_mod_cast h

open Real in
theorem threshold (M : ℝ) (N : ℕ) (c : ℝ) (hm : 1 < M) (hn : 0 < N)
    (hNM : (N : ℝ) ≤ M) (hc : 0 < c)
    (h : M / 2 + 4 * log M + 2 * log c ≤ N) :
    (M - 1) * (2 * M / N) ^ ((N : ℝ) / 2) * c * (N + 1 : ℝ) < 2 ^ N := by
  have hM : 0 < M := by linarith
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have hB : 0 < (2 * M / N) ^ ((N : ℝ) / 2) := by positivity
  calc
    _ < M ^ 2 * c * (2 * M / N) ^ ((N : ℝ) / 2) := by
      have hm' : (M - 1) * (N + 1 : ℝ) < M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hNM)]
      convert mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm' hc) hB using 1
      ring
    _ ≤ 2 ^ N := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hc.ne',
        log_pow, log_rpow (by positivity), log_pow]
      have hu := log_le_sub_one_of_pos (show 0 < M / (2 * N) by positivity)
      have he : log (2 * M / N) = 2 * log 2 + log (M / (2 * N)) := by
        rw [show 2 * M / N = 2 ^ 2 * (M / (2 * N)) by ring, log_mul (by norm_num)
          (by positivity), log_pow]
        norm_num
      rw [he]
      have hb := mul_le_mul_of_nonneg_left hu hN.le
      rw [mul_sub, show (N : ℝ) * (M / (2 * N)) = M / 2 by field_simp] at hb
      norm_num
      linarith

open Real in
theorem covered (T : Finset G) (hm : 2 ≤ Fintype.card G) (hT : 0 < T.card)
    (k : ℕ) (hk : k ≤ T.card) (c : ℝ) (hc : 0 < c)
    (hk' : (T.card.choose (T.card / 2) : ℝ) ≤ c * T.card.choose k)
    (h : (Fintype.card G : ℝ) / 2 + 4 * log (Fintype.card G) + 2 * log c ≤ T.card)
    (g : G) : ∃ S ∈ T.powersetCard k, ∑ x ∈ S, x = g := by
  have ht := threshold _ _ _ (by exact_mod_cast show 1 < Fintype.card G from hm)
    hT (by exact_mod_cast card_le_univ T) hc h
  have hb := ht.trans_le ((middle_lower _).trans (mul_le_mul_of_nonneg_left hk' (by positivity)))
  have hp : 0 < count T k g := by
    by_contra! hz
    have hl := count_lower T hT k hk g
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hl
    have hu := mul_le_mul_of_nonneg_right (sub_nonpos.mp hl) (show 0 ≤ c * (T.card + 1 : ℝ) by positivity)
    linarith
  obtain ⟨S,hs⟩ := card_pos.mp hp
  exact ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2⟩


/-- Lemma 1(i). The two integer indices are the floor and ceiling of N/2. -/
theorem half_coverage (T : Finset G) (hm : 2 ≤ Fintype.card G) (hT : 0 < T.card)
    (h : (Fintype.card G : ℝ) / 2 + 4 * Real.log (Fintype.card G) ≤ T.card)
    (g : G) (k : ℕ) (hk : k = T.card / 2 ∨ k = (T.card + 1) / 2) :
    ∃ S ∈ T.powersetCard k, ∑ x ∈ S, x = g := by
  apply covered T hm hT k (by omega) 1 (by norm_num) _ _ g
  · rw [one_mul]
    rcases hk with rfl | rfl
    · exact le_rfl
    · rw [Nat.choose_symm_of_eq_add (show T.card = T.card / 2 + (T.card + 1) / 2 by omega)]
  · simpa using h

/-- Lemma 1(ii). -/
theorem next_coverage (T : Finset G) (hm : 2 ≤ Fintype.card G) (hT : 2 ≤ T.card)
    (he : Even T.card)
    (h : (Fintype.card G : ℝ) / 2 + 4 * Real.log (Fintype.card G) + 2 * Real.log 2 ≤ T.card)
    (g : G) : ∃ S ∈ T.powersetCard (T.card / 2 + 1), ∑ x ∈ S, x = g := by
  apply covered T hm (by omega) _ (by omega) 2 (by norm_num) _ h g
  have hn : T.card.choose (T.card / 2) ≤ 2 * T.card.choose (T.card / 2 + 1) := by
    obtain ⟨m,hm'⟩ := he
    apply le_of_mul_le_mul_right _ (show 0 < T.card - T.card / 2 by omega)
    rw [← Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast hn

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
