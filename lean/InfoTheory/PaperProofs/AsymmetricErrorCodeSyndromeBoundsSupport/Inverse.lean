import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Peak
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Theorem 2(1): the sharp inverse equidistribution theorem
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {a : ι → G} {U : Finset ι}

/-- Quadratic dispersion `D(χ) = ∑_i (1 - Re χ(a_i))`. -/
noncomputable def disp (a : ι → G) (U : Finset ι) (χ : AddChar G ℂ) : ℝ :=
  ∑ i ∈ U, (1 - (χ (a i)).re)

theorem disp_nonneg (χ : AddChar G ℂ) : 0 ≤ disp a U χ :=
  sum_nonneg fun i _ => by linarith [(re_char_bounds χ (a i)).2]

/-- `|μ̂(χ)| ≤ exp(-D(χ)/4)`. -/
theorem norm_muHat_le_exp (χ : AddChar G ℂ) :
    ‖muHat a U χ‖ ≤ Real.exp (-disp a U χ / 4) := by
  have h2 : ‖muHat a U χ‖ ^ 2 ≤ (Real.exp (-disp a U χ / 4)) ^ 2 := by
    rw [norm_muHat_sq, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (-disp a U χ / 4) = ∑ i ∈ U, (-(1 - (χ (a i)).re) / 2) := by
      rw [disp, ← sum_div, ← sum_neg_distrib]; push_cast; ring
    rw [this, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _; linarith [(re_char_bounds χ (a i)).1]
    · intro i _; have := Real.add_one_le_exp (-(1 - (χ (a i)).re) / 2); linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h2

theorem norm_one_sub_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖1 - z‖ ^ 2 = 2 - 2 * z.re := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith [h1]

/-- Quasi-triangle inequality `D(χψ) ≤ 2D(χ) + 2D(ψ)`. -/
theorem disp_mul_le (χ ψ : AddChar G ℂ) :
    disp a U (χ * ψ) ≤ 2 * disp a U χ + 2 * disp a U ψ := by
  unfold disp
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  set z := χ (a i); set w := ψ (a i)
  have hz : ‖z‖ = 1 := AddChar.norm_apply χ (a i)
  have hw : ‖w‖ = 1 := AddChar.norm_apply ψ (a i)
  have hzw : ‖z * w‖ = 1 := by rw [norm_mul, hz, hw, one_mul]
  rw [AddChar.mul_apply]
  have htri : ‖1 - z * w‖ ≤ ‖1 - z‖ + ‖1 - w‖ := by
    calc ‖1 - z * w‖ = ‖(1 - z) + z * (1 - w)‖ := by ring_nf
      _ ≤ ‖1 - z‖ + ‖z * (1 - w)‖ := norm_add_le _ _
      _ = ‖1 - z‖ + ‖1 - w‖ := by rw [norm_mul, hz, one_mul]
  have e1 := norm_one_sub_sq hzw
  have e2 := norm_one_sub_sq hz
  have e3 := norm_one_sub_sq hw
  have : ‖1 - z * w‖ ^ 2 ≤ 2 * ‖1 - z‖ ^ 2 + 2 * ‖1 - w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖1 - z‖ - ‖1 - w‖), norm_nonneg (1 - z * w), norm_nonneg (1 - z),
      norm_nonneg (1 - w)]
  linarith

theorem disp_one : disp a U 1 = 0 := by simp [disp, AddChar.one_apply]

theorem disp_inv (χ : AddChar G ℂ) : disp a U χ⁻¹ = disp a U χ := by
  unfold disp
  refine sum_congr rfl fun i _ => ?_
  rw [AddChar.inv_apply, AddChar.map_neg_eq_conj, Complex.conj_re]

/-- For `D(χ) ≤ 16t < (n-1)/2`: `F(χ) ≥ 1 - 32t/(n-1)`. -/
theorem Ftest_ge (χ : AddChar G ℂ) {t : ℝ} (ht : 0 < t) (htn : 32 * t < (U.card : ℝ) - 1)
    (hD : disp a U χ ≤ 16 * t) :
    1 - 32 * t / ((U.card : ℝ) - 1) ≤ Ftest a U χ := by
  set n : ℝ := (U.card : ℝ) with hndef
  have hn1 : 0 < n - 1 := by linarith
  have hn : 0 < n := by linarith
  have hre : (charSum a U χ).re = n - disp a U χ := by
    rw [charSum, Complex.re_sum, disp, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    ring
  have hD0 := disp_nonneg (a := a) (U := U) χ
  have hS : (n - disp a U χ) ^ 2 ≤ ‖charSum a U χ‖ ^ 2 := by
    rw [← hre]; exact pow_le_pow_left₀ (by rw [hre]; linarith) (Complex.re_le_norm _) 2
  rw [Ftest, Nr]
  simp only [← hndef]
  rw [le_div_iff₀ (by positivity)]
  have e : (1 - 32 * t / (n - 1)) * (n * (n - 1)) = n * (n - 1) - 32 * t * n := by
    field_simp
  rw [e]
  nlinarith

/-- Small-doubling lemma: if `1 ∈ B`, `B⁻¹ = B` and `|B^4| < 2|B|`, then `B^4 ⊆ B^2`. -/
theorem small_doubling {M : Type*} [CommGroup M] [DecidableEq M] (B : Finset M)
    (h1 : (1 : M) ∈ B) (hinv : ∀ b ∈ B, b⁻¹ ∈ B) (hcard : (B * B * B * B).card < 2 * B.card) :
    B * B * B * B ⊆ B * B := by
  have h3 : B * B * B ⊆ B * B := by
    intro χ hχ
    have hB4 : B ⊆ B * B * B * B := by
      intro b hb
      simpa using mul_mem_mul (mul_mem_mul (mul_mem_mul h1 h1) h1) hb
    have hχB : B.image (χ * ·) ⊆ B * B * B * B := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      exact mul_mem_mul hχ hb
    have hcardχ : (B.image (χ * ·)).card = B.card :=
      card_image_of_injective _ (mul_right_injective χ)
    have hnd : ¬ Disjoint B (B.image (χ * ·)) := by
      intro hd
      have := card_le_card (union_subset hB4 hχB)
      rw [card_union_of_disjoint hd, hcardχ] at this
      omega
    rw [not_disjoint_iff] at hnd
    obtain ⟨y, hy, hy'⟩ := hnd
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy'
    have : χ = (χ * b) * b⁻¹ := by group
    rw [this]
    exact mul_mem_mul hy (hinv b hb)
  calc B * B * B * B ⊆ B * B * B := mul_subset_mul_right h3
    _ ⊆ B * B := h3

/-- The annihilator `{g : χ(g) = 1 ∀ χ ∈ H}` of a set of characters, as a subgroup. -/
def annih (H : Finset (AddChar G ℂ)) : AddSubgroup G where
  carrier := {g | ∀ χ ∈ H, χ g = 1}
  zero_mem' := by intro χ _; simp
  add_mem' := by
    intro g h hg hh χ hχ
    simp only [Set.mem_setOf_eq] at hg hh
    rw [AddChar.map_add_eq_mul, hg χ hχ, hh χ hχ, one_mul]
  neg_mem' := by
    intro g hg χ hχ
    simp only [Set.mem_setOf_eq] at hg
    rw [AddChar.map_neg_eq_inv, hg χ hχ, inv_one]

theorem mem_annih {H : Finset (AddChar G ℂ)} {g : G} : g ∈ annih H ↔ ∀ χ ∈ H, χ g = 1 :=
  Iff.rfl

open scoped Classical in
/-- Character sum over a multiplicatively closed set `H ∋ 1`:
`∑_{χ∈H} χ(g) = |H| [g ∈ H^⊥]`. -/
theorem sum_closed_apply (H : Finset (AddChar G ℂ)) [DecidableEq (AddChar G ℂ)]
    (hH : H * H ⊆ H) (g : G) :
    ∑ χ ∈ H, χ g = if g ∈ annih H then (H.card : ℂ) else 0 := by
  split_ifs with hg
  · rw [sum_congr rfl fun χ hχ => hg χ hχ, sum_const, nsmul_eq_mul, mul_one]
  · rw [mem_annih] at hg; push Not at hg
    obtain ⟨ψ, hψ, hψg⟩ := hg
    have himg : H.image (ψ * ·) = H := by
      apply eq_of_subset_of_card_le
      · intro x hx; obtain ⟨χ, hχ, rfl⟩ := mem_image.1 hx; exact hH (mul_mem_mul hψ hχ)
      · rw [card_image_of_injective _ (mul_right_injective ψ)]
    have : ∑ χ ∈ H, χ g = ψ g * ∑ χ ∈ H, χ g := by
      conv_lhs => rw [← himg]
      rw [sum_image (fun x _ y _ h => mul_right_injective ψ h), mul_sum]
      rfl
    have h0 : (1 - ψ g) * ∑ χ ∈ H, χ g = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h).symm hψg
    · exact h

open scoped Classical in
/-- Mass of the coset `s + H^⊥`: `#{x ⊆ U : syn x - s ∈ H^⊥}/2^n`. -/
noncomputable def cosetMass (a : ι → G) (U : Finset ι) (H : Finset (AddChar G ℂ)) (s : G) : ℝ :=
  (U.powerset.filter (fun x => syn a x - s ∈ annih H)).card / 2 ^ U.card

open scoped Classical in
/-- Coset approximation: `|μ(s) - (|H|/|G|) μ(s + H^⊥)| ≤ max_{χ ∉ H} |μ̂(χ)|`. -/
theorem coset_approx (H : Finset (AddChar G ℂ)) [DecidableEq (AddChar G ℂ)]
    (hH : H * H ⊆ H) (ε : ℝ) (hε : ∀ χ ∉ H, ‖muHat a U χ‖ ≤ ε) (hε0 : 0 ≤ ε) (s : G) :
    |mu a U s - (H.card / Fintype.card G : ℝ) * cosetMass a U H s| ≤ ε := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hGr : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- the `H` part of the inversion formula
  have hHpart : ∑ χ ∈ H, muHat a U χ * χ (-s) =
      (H.card : ℂ) * ((cosetMass a U H s : ℝ) : ℂ) := by
    simp_rw [muHat_eq_sum, div_mul_eq_mul_div, sum_mul]
    rw [← sum_div, sum_comm]
    simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, sum_closed_apply H hH]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, cosetMass]
    push_cast; ring
  have hinv := mu_inversion (a := a) (U := U) s
  rw [← sum_add_sum_compl H, hHpart, mul_add] at hinv
  have hdiff : ((mu a U s - (H.card / Fintype.card G : ℝ) * cosetMass a U H s : ℝ) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ Hᶜ, muHat a U χ * χ (-s) := by
    push_cast; rw [hinv]; field_simp; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card G : ℝ)⁻¹ * ‖∑ χ ∈ Hᶜ, muHat a U χ * χ (-s)‖
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ χ ∈ Hᶜ, ε := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
        rw [norm_mul, AddChar.norm_apply, mul_one]
        exact hε χ (mem_compl.1 hχ)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * (Fintype.card G * ε) := by
        gcongr
        rw [sum_const, nsmul_eq_mul]
        gcongr
        have := card_le_univ Hᶜ
        rw [AddChar.card_eq] at this
        exact_mod_cast this
    _ = ε := by field_simp

open scoped Classical in
/-- Toggling a coordinate whose label is outside `H^⊥` halves every coset mass. -/
theorem cosetMass_le_half (H : Finset (AddChar G ℂ)) {i0 : ι} (hi0 : i0 ∈ U)
    (hout : a i0 ∉ annih H) (s : G) : cosetMass a U H s ≤ 1 / 2 := by
  set S := U.powerset.filter (fun x => syn a x - s ∈ annih H)
  set f : Finset ι → Finset ι := fun x => if i0 ∈ x then x.erase i0 else insert i0 x
  have hf : ∀ x, f (f x) = x := by
    intro x; by_cases h : i0 ∈ x
    · simp [f, h, insert_erase h]
    · simp [f, h, erase_insert h]
  have hsyn : ∀ x, i0 ∉ x → syn a (insert i0 x) = syn a x + a i0 := by
    intro x h; simp [syn, sum_insert h, add_comm]
  have hmaps : Set.MapsTo f (S : Set (Finset ι)) ((U.powerset \ S : Finset (Finset ι)) : Set _) := by
    intro x hx
    rw [mem_coe] at hx ⊢
    simp only [S, mem_filter, mem_powerset] at hx
    simp only [S, mem_sdiff, mem_filter, mem_powerset, not_and]
    by_cases h : i0 ∈ x
    · simp only [f, h, if_true]
      refine ⟨(erase_subset _ _).trans hx.1, fun _ hm => hout ?_⟩
      have e := hsyn (x.erase i0) (notMem_erase _ _)
      rw [insert_erase h] at e
      have : a i0 = (syn a x - s) - (syn a (x.erase i0) - s) := by rw [e]; abel
      rw [this]; exact sub_mem hx.2 hm
    · simp only [f, h, if_false]
      refine ⟨insert_subset hi0 hx.1, fun _ hm => hout ?_⟩
      have : a i0 = (syn a (insert i0 x) - s) - (syn a x - s) := by rw [hsyn x h]; abel
      rw [this]; exact sub_mem hm hx.2
  have hinj : Set.InjOn f S := fun x _ y _ h => by rw [← hf x, h, hf y]
  have hle := card_le_card_of_injOn f hmaps hinj
  have hsd := card_sdiff_add_card_eq_card (show S ⊆ U.powerset from filter_subset _ _)
  rw [card_powerset] at hsd
  have : (2 * S.card : ℕ) ≤ 2 ^ U.card := by omega
  unfold cosetMass
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) * S.card ≤ 2 ^ U.card := by exact_mod_cast this
  linarith

/-- Characters trivial on `K = ⟨a_i⟩`. -/
noncomputable def perpK (a : ι → G) (U : Finset ι) : Finset (AddChar G ℂ) := by
  classical exact univ.filter (fun χ => ∀ g ∈ genSet a U, χ g = 1)

/-- `|K^⊥| · |K| = |G|`. -/
theorem card_perpK_mul : (perpK a U).card * (genSet a U).card = Fintype.card G := by
  classical
  have hK : ∀ χ : AddChar G ℂ, ∑ g ∈ genSet a U, χ g =
      if χ ∈ perpK a U then ((genSet a U).card : ℂ) else 0 := by
    intro χ
    split_ifs with hχ
    · simp only [perpK, mem_filter, mem_univ, true_and] at hχ
      rw [sum_congr rfl fun g hg => hχ g hg, sum_const, nsmul_eq_mul, mul_one]
    · simp only [perpK, mem_filter, mem_univ, true_and] at hχ; push Not at hχ
      obtain ⟨k, hk, hχk⟩ := hχ
      have himg : (genSet a U).image (k + ·) = genSet a U := by
        apply eq_of_subset_of_card_le
        · intro x hx; obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
          exact mem_genSet.2 (add_mem (mem_genSet.1 hk) (mem_genSet.1 hg))
        · rw [card_image_of_injective _ (add_right_injective k)]
      have : ∑ g ∈ genSet a U, χ g = χ k * ∑ g ∈ genSet a U, χ g := by
        conv_lhs => rw [← himg]
        rw [sum_image (fun x _ y _ h => add_right_injective k h), mul_sum]
        simp_rw [AddChar.map_add_eq_mul]
      have h0 : (1 - χ k) * ∑ g ∈ genSet a U, χ g = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h).symm hχk
      · exact h
  have h0 : (0 : G) ∈ genSet a U := mem_genSet.2 (zero_mem _)
  have key : ∑ χ : AddChar G ℂ, ∑ g ∈ genSet a U, χ g = Fintype.card G := by
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [sum_ite_eq' (genSet a U) 0, if_pos h0]
  simp_rw [hK] at key
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at key
  have : (((perpK a U).filter (fun χ => χ ∈ perpK a U)) : Finset _) = perpK a U := by
    ext; simp
  rw [filter_mem_eq_inter, univ_inter] at key
  exact_mod_cast key

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
