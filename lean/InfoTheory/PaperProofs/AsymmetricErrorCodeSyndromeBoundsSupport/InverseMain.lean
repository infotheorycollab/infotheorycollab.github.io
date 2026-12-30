import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Inverse

/-!
# Theorem 2(1): assembly
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {a : ι → G} {U : Finset ι}

theorem syn_mem_genSet (x : Finset ι) (hx : x ⊆ U) : syn a x ∈ genSet a U := by
  rw [syn]
  exact mem_genSet.2 (sum_mem fun i hi => mem_genSet.1 (label_mem_genSet (hx hi)))

/-- **Theorem 2(1) (inverse equidistribution).** Let `a` be admissible, `K = ⟨a_i⟩`,
`0 < t < (n-1)/32` and `β = (1 - 32t/(n-1))^{-2}`. If `P_*(a) > (β/2) L(a) + e^{-t/4}`, then
`|μ_a(s) - 1/|K|| ≤ e^{-t/4}` for every `s ∈ K`. -/
theorem thm2_inverse (hadm : Admissible a U) (t : ℝ) (ht : 0 < t)
    (htn : t < ((U.card : ℝ) - 1) / 32)
    (hP : ∃ s0, ((1 - 32 * t / ((U.card : ℝ) - 1)) ^ 2)⁻¹ / 2 * (energy a U / Nr U ^ 2) +
      Real.exp (-t / 4) < mu a U s0) :
    ∀ s ∈ genSet a U, |mu a U s - 1 / (genSet a U).card| ≤ Real.exp (-t / 4) := by
  classical
  obtain ⟨s0, hs0⟩ := hP
  set n : ℝ := (U.card : ℝ) with hndef
  have hn1 : 0 < n - 1 := by linarith
  have htn' : 32 * t < n - 1 := by linarith
  set x := 32 * t / (n - 1) with hxdef
  have hx1 : 0 < 1 - x := by rw [hxdef, sub_pos, div_lt_one hn1]; exact htn'
  set e := Real.exp (-t / 4)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hGr : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set L := energy a U / Nr U ^ 2
  set B : Finset (AddChar G ℂ) := univ.filter (fun χ => disp a U χ ≤ t) with hBdef
  have memB : ∀ χ, χ ∈ B ↔ disp a U χ ≤ t := by intro χ; simp [B]
  have h1B : (1 : AddChar G ℂ) ∈ B := by rw [memB, disp_one]; exact ht.le
  have hinvB : ∀ b ∈ B, b⁻¹ ∈ B := by intro b hb; rw [memB, disp_inv]; exact (memB b).1 hb
  -- characters in `4B` have dispersion at most `16t`
  have hB4 : ∀ χ ∈ B * B * B * B, disp a U χ ≤ 16 * t := by
    intro χ hχ
    obtain ⟨y, hy, b4, hb4, rfl⟩ := mem_mul.1 hχ
    obtain ⟨z, hz, b3, hb3, rfl⟩ := mem_mul.1 hy
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_mul.1 hz
    rw [memB] at hb1 hb2 hb3 hb4
    rw [mul_assoc (b1 * b2)]
    have h12 := disp_mul_le (a := a) (U := U) b1 b2
    have h34 := disp_mul_le (a := a) (U := U) b3 b4
    have := disp_mul_le (a := a) (U := U) (b1 * b2) (b3 * b4)
    linarith
  -- `|4B| (1-x)^2 ≤ |G| L`
  have hParse : (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, Ftest a U χ ^ 2 = L := by
    rw [parseval_F, pairCount_eq_energy hadm]
  have h4B : ((B * B * B * B).card : ℝ) * (1 - x) ^ 2 ≤ Fintype.card G * L := by
    rw [← hParse, ← mul_assoc, mul_inv_cancel₀ hGr.ne', one_mul]
    calc ((B * B * B * B).card : ℝ) * (1 - x) ^ 2 = ∑ χ ∈ B * B * B * B, (1 - x) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ B * B * B * B, Ftest a U χ ^ 2 := by
          apply sum_le_sum; intro χ hχ
          exact pow_le_pow_left₀ hx1.le (Ftest_ge χ ht htn' (hB4 χ hχ)) 2
      _ ≤ ∑ χ : AddChar G ℂ, Ftest a U χ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  -- `P_* ≤ |B|/|G| + e^{-t/4}`
  have hPB : mu a U s0 ≤ B.card / Fintype.card G + e := by
    refine (mu_le_sum_norm s0).trans ?_
    rw [← sum_add_sum_compl B]
    have hb : ∑ χ ∈ B, ‖muHat a U χ‖ ≤ B.card := by
      calc ∑ χ ∈ B, ‖muHat a U χ‖ ≤ ∑ χ ∈ B, (1 : ℝ) := by
            apply sum_le_sum; intro χ _
            refine (norm_muHat_le_exp χ).trans ?_
            rw [Real.exp_le_one_iff]; linarith [disp_nonneg (a := a) (U := U) χ]
        _ = B.card := by simp
    have hc : ∑ χ ∈ Bᶜ, ‖muHat a U χ‖ ≤ Fintype.card G * e := by
      calc ∑ χ ∈ Bᶜ, ‖muHat a U χ‖ ≤ ∑ χ ∈ Bᶜ, e := by
            apply sum_le_sum; intro χ hχ
            have : t < disp a U χ := by
              have := (mem_compl.1 hχ); rw [memB] at this; linarith
            refine (norm_muHat_le_exp χ).trans ?_
            exact Real.exp_le_exp.2 (by linarith)
        _ ≤ Fintype.card G * e := by
            rw [sum_const, nsmul_eq_mul]
            gcongr
            have := card_le_univ Bᶜ; rw [AddChar.card_eq] at this; exact_mod_cast this
    rw [mul_add]
    have : (Fintype.card G : ℝ)⁻¹ * (Fintype.card G * e) = e := by field_simp
    rw [← this, div_eq_inv_mul]
    gcongr
  -- hence `|4B| < 2|B|`
  have hβ : ((1 - x) ^ 2)⁻¹ = ((1 - 32 * t / ((U.card : ℝ) - 1)) ^ 2)⁻¹ := rfl
  have hlt : (B * B * B * B).card < 2 * B.card := by
    have h1 : ((1 - x) ^ 2)⁻¹ / 2 * L < B.card / Fintype.card G := by
      rw [← hβ] at hs0; linarith
    have h2 : ((B * B * B * B).card : ℝ) / (2 * Fintype.card G) ≤ ((1 - x) ^ 2)⁻¹ / 2 * L := by
      rw [div_le_iff₀ (by positivity)]
      have : ((1 - x) ^ 2)⁻¹ / 2 * L * (2 * Fintype.card G) =
          ((1 - x) ^ 2)⁻¹ * (Fintype.card G * L) := by ring
      rw [this, le_inv_mul_iff₀ (by positivity)]
      linarith [h4B]
    have h3 : ((B * B * B * B).card : ℝ) < 2 * B.card := by
      have := h2.trans_lt h1
      rw [div_lt_div_iff₀ (by positivity) hGr] at this
      nlinarith
    exact_mod_cast h3
  have hsd := small_doubling B h1B hinvB hlt
  set H := B * B with hHdef
  have hHH : H * H ⊆ H := by
    rw [hHdef, ← mul_assoc]; exact hsd
  have hBH : B ⊆ H := fun b hb => by
    have := mul_mem_mul h1B hb; rwa [one_mul] at this
  have hHcard : H.card = (B * B * B * B).card := by
    apply le_antisymm _ (card_le_card hsd)
    apply card_le_card
    intro h hh
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_mul.1 hh
    have := mul_mem_mul (mul_mem_mul (mul_mem_mul h1B h1B) hb1) hb2
    rwa [one_mul, one_mul] at this
  have hε : ∀ χ ∉ H, ‖muHat a U χ‖ ≤ e := by
    intro χ hχ
    have : t < disp a U χ := by
      have : χ ∉ B := fun h => hχ (hBH h)
      rw [memB] at this; linarith
    exact (norm_muHat_le_exp χ).trans (Real.exp_le_exp.2 (by linarith))
  have happrox := coset_approx H hHH e hε he0
  -- every label lies in `H^⊥`
  have hlab : ∀ i ∈ U, a i ∈ annih H := by
    by_contra hcon; push Not at hcon
    obtain ⟨i0, hi0, hout⟩ := hcon
    have hhalf := cosetMass_le_half H hi0 hout s0
    have hap := abs_le.1 (happrox s0)
    have hHG : (0 : ℝ) ≤ H.card / Fintype.card G := by positivity
    have hcm0 : 0 ≤ cosetMass a U H s0 := by unfold cosetMass; positivity
    have h1 : mu a U s0 ≤ (H.card / Fintype.card G : ℝ) * (1 / 2) + e := by
      nlinarith [mul_le_mul_of_nonneg_left hhalf hHG]
    have h2 : (H.card / Fintype.card G : ℝ) * (1 / 2) ≤ ((1 - x) ^ 2)⁻¹ / 2 * L := by
      rw [hHcard]
      have : ((B * B * B * B).card : ℝ) ≤ ((1 - x) ^ 2)⁻¹ * (Fintype.card G * L) := by
        rw [le_inv_mul_iff₀ (by positivity)]; linarith [h4B]
      rw [div_mul_eq_mul_div, div_le_iff₀ hGr]
      nlinarith
    rw [← hβ] at hs0
    linarith
  have hKle : AddSubgroup.closure (a '' (U : Set ι)) ≤ annih H := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩; exact hlab i hi
  -- `H = K^⊥`
  have hHperp : H = perpK a U := by
    ext χ; constructor
    · intro hχ
      simp only [perpK, mem_filter, mem_univ, true_and]
      intro g hg
      exact (mem_annih.1 (hKle (mem_genSet.1 hg))) χ hχ
    · intro hχ
      simp only [perpK, mem_filter, mem_univ, true_and] at hχ
      apply hBH; rw [memB]
      have : disp a U χ = 0 := by
        unfold disp
        apply sum_eq_zero; intro i hi
        rw [hχ (a i) (label_mem_genSet hi)]; simp
      rw [this]; exact ht.le
  intro s hs
  have hcm : cosetMass a U H s = 1 := by
    unfold cosetMass
    rw [filter_true_of_mem, card_powerset]
    · push_cast; field_simp
    · intro x hx
      exact hKle (mem_genSet.1 (by
        have := sub_mem (mem_genSet.1 (syn_mem_genSet x (mem_powerset.1 hx))) (mem_genSet.1 hs)
        exact mem_genSet.2 this))
  have hK := card_perpK_mul (a := a) (U := U)
  have hKpos : (0 : ℝ) < (genSet a U).card := by
    exact_mod_cast card_pos.2 ⟨0, mem_genSet.2 (zero_mem _)⟩
  have : (H.card / Fintype.card G : ℝ) = 1 / (genSet a U).card := by
    rw [hHperp, div_eq_div_iff hGr.ne' hKpos.ne', one_mul]
    exact_mod_cast hK.symm.trans (by ring) |>.symm
  have h := happrox s
  rw [hcm, mul_one, this] at h
  exact h

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
