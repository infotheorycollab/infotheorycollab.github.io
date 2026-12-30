import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Fourier
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Theorem 1(1)–(3): the largest-class Fourier bound and its torsion refinements
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {a : ι → G} {U : Finset ι}

/-- Unweighted AM–GM: `∏ z_i ≤ ((∑ z_i)/|s|)^{|s|}` for nonnegative `z`. -/
theorem amgm_prod {κ : Type*} (s : Finset κ) (z : κ → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp [hs.card_pos]) hz
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have hP : 0 ≤ ∏ i ∈ s, z i := prod_nonneg hz
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ ((s.card : ℝ)⁻¹)) ^ s.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP, inv_mul_cancel₀ hn.ne', Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h _

theorem norm_sq_half {w : ℂ} (hw : ‖w‖ = 1) : ‖(1 + w) / 2‖ ^ 2 = (1 + w.re) / 2 := by
  have h1 : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw, one_pow]
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
    Complex.norm_ofNat]
  nlinarith [h1]

theorem re_char_bounds (χ : AddChar G ℂ) (g : G) : -1 ≤ (χ g).re ∧ (χ g).re ≤ 1 := by
  have := Complex.abs_re_le_norm (χ g)
  rw [AddChar.norm_apply] at this
  exact abs_le.1 this

theorem norm_muHat_sq (χ : AddChar G ℂ) :
    ‖muHat a U χ‖ ^ 2 = ∏ i ∈ U, (1 + (χ (a i)).re) / 2 := by
  rw [muHat, norm_prod, ← prod_pow]
  exact prod_congr rfl fun i _ => norm_sq_half (AddChar.norm_apply χ (a i))

/-- Pointwise bound `|μ̂(χ)| ≤ F(χ)^2 + (3/4)^{n/2}` for `n ≥ 36` (proof of Theorem 1(1)). -/
theorem norm_muHat_le (hn : 36 ≤ U.card) (χ : AddChar G ℂ) :
    ‖muHat a U χ‖ ≤ Ftest a U χ ^ 2 + (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) := by
  set n := U.card with hndef
  have hn' : (36 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set u := (charSum a U χ).re / n with hudef
  have hreS : (charSum a U χ).re = ∑ i ∈ U, (χ (a i)).re := by
    rw [charSum, Complex.re_sum]
  -- `|μ̂|^2 = ∏ (1 + Re χ(a_i))/2 ≤ ((1+u)/2)^n`
  have hsq := norm_muHat_sq (a := a) (U := U) χ
  have hamgm : ‖muHat a U χ‖ ^ 2 ≤ ((1 + u) / 2) ^ n := by
    rw [hsq]
    refine (amgm_prod U _ fun i _ => by linarith [(re_char_bounds χ (a i)).1]).trans ?_
    apply le_of_eq; congr 1
    rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← hreS, hudef]
    simp only [← hndef]
    field_simp
  have hu1 : -1 ≤ u ∧ u ≤ 1 := by
    rw [hudef, hreS, le_div_iff₀ hnpos, div_le_iff₀ hnpos]
    constructor
    · have := sum_le_sum fun i (_ : i ∈ U) => (re_char_bounds χ (a i)).1
      simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one] at this; linarith
    · have := sum_le_sum fun i (_ : i ∈ U) => (re_char_bounds χ (a i)).2
      simp only [sum_const, nsmul_eq_mul, mul_one] at this; linarith
  set w := (1 + u) / 2 with hwdef
  have hw0 : 0 ≤ w := by rw [hwdef]; linarith [hu1.1]
  have hmu : ‖muHat a U χ‖ ≤ w ^ ((n : ℝ) / 2) := by
    have h2 : (w ^ ((n : ℝ) / 2)) ^ 2 = w ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]; norm_num
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hw0 _) two_ne_zero, h2]
    exact hamgm
  have hc0 : 0 ≤ (3 / 4 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  by_cases hu : u ≤ 1 / 2
  · have : w ^ ((n : ℝ) / 2) ≤ (3 / 4 : ℝ) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow hw0 (by rw [hwdef]; linarith) (by positivity)
    nlinarith [sq_nonneg (Ftest a U χ)]
  · push Not at hu
    have hg := lemma3_sq n hn u hu.le hu1.2
    set g := ((n : ℝ) * u ^ 2 - 1) / ((n : ℝ) - 1) with hgdef
    have hg0 : 0 ≤ g := by rw [hgdef]; apply div_nonneg _ (by linarith); nlinarith
    have hgF : g ≤ Ftest a U χ := by
      have hS : ((n : ℝ) * u) ^ 2 ≤ ‖charSum a U χ‖ ^ 2 := by
        have : (n : ℝ) * u = (charSum a U χ).re := by rw [hudef]; field_simp
        rw [this]
        exact pow_le_pow_left₀ (by rw [← this]; nlinarith) (Complex.re_le_norm _) 2
      rw [Ftest, Nr, hgdef, ← hndef]
      rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
      nlinarith
    have : g ^ 2 ≤ Ftest a U χ ^ 2 := pow_le_pow_left₀ hg0 hgF 2
    linarith

/-- **Theorem 1(1).** For admissible `a` and `n ≥ 36`, every fiber density satisfies
`μ_a(s) ≤ L(a) + (3/4)^{n/2} ≤ (N + I(a) + 4n)/N^2 + (3/4)^{n/2}`, `L(a) = E(a)/N^2`. -/
theorem thm1_peak (hadm : Admissible a U) (hn : 36 ≤ U.card) (s : G) :
    mu a U s ≤ energy a U / Nr U ^ 2 + (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) ∧
      mu a U s ≤ (Nr U + invCount a U + 4 * U.card) / Nr U ^ 2 +
        (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : mu a U s ≤ energy a U / Nr U ^ 2 + (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) := by
    refine (mu_le_sum_norm s).trans ?_
    calc (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖muHat a U χ‖
        ≤ (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ,
            (Ftest a U χ ^ 2 + (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2)) := by
          gcongr with χ; exact norm_muHat_le hn χ
      _ = (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, Ftest a U χ ^ 2 +
            (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) := by
          rw [sum_add_distrib, mul_add, sum_const, card_univ, AddChar.card_eq, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]
      _ = energy a U / Nr U ^ 2 + (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) := by
          rw [parseval_F, pairCount_eq_energy hadm]
  refine ⟨h1, h1.trans ?_⟩
  gcongr
  have := lemma2_energy hadm
  have hN : ((arcs U).card : ℝ) = Nr U := by
    rw [card_arcs, Nr]; push_cast
    rcases Nat.eq_zero_or_pos U.card with h | h
    · simp [h]
    · rw [Nat.cast_sub h]; push_cast; ring
  have : (energy a U : ℝ) ≤ (arcs U).card + invCount a U + 4 * U.card := by
    rw [this.1]; push_cast
    have h2 : (piCount a U : ℝ) ≤ 2 * U.card := by exact_mod_cast this.2
    linarith
  rw [← hN]; exact this

theorem Admissible.apD_empty (hadm : Admissible a U) {d : G} (hd : 2 • d = 0) :
    apD a U d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  simp only [apD, apTriples, mem_filter, mem_product] at ht
  obtain ⟨⟨⟨hu, hv, hw⟩, huv, huw, hvw, hap⟩, hdv⟩ := ht
  apply huw
  apply hadm.inj hu hw
  rw [two_nsmul] at hap hd
  have : a t.2.2 - a t.1 = d + d := by
    calc a t.2.2 - a t.1 = (a t.1 + a t.2.2) - (a t.1 + a t.1) := by abel
      _ = (a t.2.1 + a t.2.1) - (a t.1 + a t.1) := by rw [hap]
      _ = (a t.2.1 - a t.1) + (a t.2.1 - a t.1) := by abel
      _ = d + d := by rw [hdv]
  rw [hd] at this
  exact (sub_eq_zero.1 this).symm

/-- **Theorem 1(2), torsion part (odd order).** If `|G|` is odd then `I(a) = 0`. -/
theorem invCount_odd (hodd : Odd (Fintype.card G)) : invCount a U = 0 := by
  unfold invCount
  apply sum_eq_zero
  intro d hd
  exfalso
  simp only [mem_filter, mem_univ, true_and] at hd
  have h2 : addOrderOf d = 2 := addOrderOf_eq_prime hd.2 hd.1
  have hdvd := addOrderOf_dvd_card (x := d)
  rw [h2] at hdvd
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)

/-- **Theorem 1(2), torsion part (cyclic).** If `G` is cyclic and `a` admissible then
`I(a) ≤ 2`. -/
theorem invCount_cyclic [IsAddCyclic G] (hadm : Admissible a U) : invCount a U ≤ 2 := by
  classical
  set T := univ.filter (fun d : G => d ≠ 0 ∧ 2 • d = 0)
  have hT : T.card ≤ 1 := by
    have h := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) two_pos
    have hsub : insert 0 T ⊆ univ.filter (fun d : G => 2 • d = 0) := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · simp
      · simp only [T, mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [T])] at this
    have h' : (univ.filter (fun d : G => 2 • d = 0)).card ≤ 2 := by convert h
    omega
  have hr : ∀ d ∈ T, rmult a U d ≤ 2 := by
    intro d hd
    have h := hadm.sq_rmult d
    simp only [T, mem_filter] at hd
    rw [if_pos hd.2.2, hadm.apD_empty hd.2.2, card_empty, mul_zero, add_zero] at h
    nlinarith [h]
  calc invCount a U = ∑ d ∈ T, rmult a U d := rfl
    _ ≤ ∑ d ∈ T, 2 := sum_le_sum hr
    _ = 2 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 := by omega

/-- `I(a) ≤ N` always. -/
theorem invCount_le_arcs (hadm : Admissible a U) : invCount a U ≤ (arcs U).card := by
  calc invCount a U ≤ ∑ d ∈ univ.erase (0 : G), rmult a U d := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd; simp only [mem_filter] at hd; simp [hd.2.1]
        · intros; exact Nat.zero_le _
    _ = (arcs U).card := sum_rmult hadm

/-- Largest number of labels in one coset `g + G[2]` of the 2-torsion subgroup. -/
noncomputable def cosetMax (a : ι → G) (U : Finset ι) : ℕ :=
  univ.sup fun g : G => (U.filter (fun i => 2 • (a i - g) = 0)).card

/-- `I(a) ≤ n (b_max - 1)`, where `b_max` is the largest number of labels in a coset of `G[2]`
(proof of Theorem 1(3)). -/
theorem invCount_le_cosetMax (hadm : Admissible a U) :
    invCount a U ≤ U.card * (cosetMax a U - 1) := by
  -- `I` counts ordered pairs `i ≠ j` with `2(a_i - a_j) = 0`
  have hI : invCount a U = ((arcs U).filter (fun p => 2 • adiff a p = 0)).card := by
    unfold invCount
    rw [card_eq_sum_card_fiberwise (f := adiff a)
      (t := univ.filter (fun d : G => d ≠ 0 ∧ 2 • d = 0))]
    · refine sum_congr rfl fun d hd => ?_
      simp only [mem_filter, mem_univ, true_and] at hd
      unfold rmult arcsD
      congr 1; ext p; simp only [mem_filter]
      constructor
      · rintro ⟨hp, rfl⟩; exact ⟨⟨hp, hd.2⟩, rfl⟩
      · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, h⟩
    · intro p hp
      simp only [mem_coe, mem_filter] at hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨hadm.adiff_ne_zero hp.1, hp.2⟩
  rw [hI]
  have hmaps : Set.MapsTo (fun p : ι × ι => p.1) ((arcs U).filter (fun p => 2 • adiff a p = 0)) U := by
    intro p hp; simp only [mem_coe, mem_filter, mem_offDiag] at hp; exact hp.1.1
  rw [card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  -- the fiber over `i` injects into `{j ∈ U : 2(a_j - a_i) = 0} \ {i}`
  have hsub : ((arcs U).filter (fun p => 2 • adiff a p = 0)).filter (fun p => p.1 = i) ⊆
      ((U.filter (fun j => 2 • (a j - a i) = 0)).erase i).image (fun j => (i, j)) := by
    intro p hp
    rw [mem_filter, mem_filter, arcs, mem_offDiag] at hp
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩ := hp
    simp only [adiff] at h4
    refine mem_image.2 ⟨p.2, mem_erase.2 ⟨Ne.symm h3, mem_filter.2 ⟨h2, ?_⟩⟩, rfl⟩
    rw [← neg_sub, smul_neg, h4, neg_zero]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem (mem_filter.2 ⟨hi, by simp⟩)]
  have : (U.filter (fun j => 2 • (a j - a i) = 0)).card ≤ cosetMax a U :=
    le_sup (f := fun g : G => (U.filter (fun j => 2 • (a j - g) = 0)).card) (mem_univ (a i))
  omega

/-- **Theorem 1(3), explicit form.** For admissible `a` and `n ≥ 36`:
`μ_a(s) ≤ (2N + 4n)/N^2 + (3/4)^{n/2}`, and
`n^2 μ_a(s) ≤ n(n + b_max + 2)/(n-1)^2 + n^2 (3/4)^{n/2}`. -/
theorem thm1_general (hadm : Admissible a U) (hn : 36 ≤ U.card) (s : G) :
    mu a U s ≤ (2 * Nr U + 4 * U.card) / Nr U ^ 2 + (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) ∧
      (U.card : ℝ) ^ 2 * mu a U s ≤
        U.card * (U.card + cosetMax a U + 2) / ((U.card : ℝ) - 1) ^ 2 +
          (U.card : ℝ) ^ 2 * (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2) := by
  have h := (thm1_peak hadm hn s).2
  have hn' : (36 : ℝ) ≤ U.card := by exact_mod_cast hn
  have hN : Nr U = U.card * ((U.card : ℝ) - 1) := rfl
  have hNa : ((arcs U).card : ℝ) = Nr U := by
    rw [card_arcs, Nr, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hNpos : 0 < Nr U := by rw [hN]; nlinarith
  constructor
  · refine h.trans ?_
    gcongr
    have := invCount_le_arcs hadm
    rw [← hNa]; push_cast
    have : (invCount a U : ℝ) ≤ (arcs U).card := by exact_mod_cast this
    linarith
  · have hI := invCount_le_cosetMax hadm
    have hM : 1 ≤ cosetMax a U := by
      obtain ⟨i, hi⟩ : U.Nonempty := card_pos.1 (by omega)
      have h1 : 0 < (U.filter (fun j => 2 • (a j - a i) = 0)).card :=
        card_pos.2 ⟨i, mem_filter.2 ⟨hi, by rw [sub_self]; exact nsmul_zero 2⟩⟩
      exact lt_of_lt_of_le h1
        (le_sup (f := fun g : G => (U.filter (fun j => 2 • (a j - g) = 0)).card) (mem_univ (a i)))
    have hI' : (invCount a U : ℝ) ≤ U.card * ((cosetMax a U : ℝ) - 1) := by
      have : (invCount a U : ℝ) ≤ ((U.card * (cosetMax a U - 1) : ℕ) : ℝ) := by exact_mod_cast hI
      rw [Nat.cast_mul, Nat.cast_sub hM] at this; simpa using this
    have key : (Nr U + invCount a U + 4 * U.card) / Nr U ^ 2 ≤
        (U.card + cosetMax a U + 2) / (U.card * ((U.card : ℝ) - 1) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by have : (0:ℝ) < U.card - 1 := by linarith
                                              positivity), hN]
      have h1 : (0 : ℝ) < U.card := by linarith
      have h2 : (0 : ℝ) < U.card - 1 := by linarith
      nlinarith [mul_pos h1 h2, mul_pos (mul_pos h1 h2) (mul_pos h1 h2)]
    have h1 : (0 : ℝ) < U.card := by linarith
    calc (U.card : ℝ) ^ 2 * mu a U s ≤ (U.card : ℝ) ^ 2 *
          ((U.card + cosetMax a U + 2) / (U.card * ((U.card : ℝ) - 1) ^ 2) +
            (3 / 4 : ℝ) ^ ((U.card : ℝ) / 2)) := by
          gcongr; linarith
      _ = _ := by field_simp

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
