import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Energy
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Scalar
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.MeanInequalities

/-!
# Finite Fourier analysis of syndrome fibers

`μ_a(s) = |C_s(a)|/2^n`, `μ̂_a(χ) = ∏_i (1+χ(a_i))/2`, Fourier inversion, the test function
`F(χ) = (|S(χ)|^2 - n)/N` and Parseval `|G|^{-1} ∑_χ F(χ)^2 = E(a)/N^2`.
-/

open Finset ComplexConjugate

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Fiber density `μ_a(s) = |C_s(a)|/2^n`. -/
noncomputable def mu (a : ι → G) (U : Finset ι) (s : G) : ℝ :=
  (fiber a U s).card / 2 ^ U.card

/-- Fourier transform `μ̂_a(χ) = E[χ(S_X)] = ∏_i (1 + χ(a_i))/2`. -/
noncomputable def muHat (a : ι → G) (U : Finset ι) (χ : AddChar G ℂ) : ℂ :=
  ∏ i ∈ U, (1 + χ (a i)) / 2

/-- Label character sum `S(χ) = ∑_i χ(a_i)`. -/
noncomputable def charSum (a : ι → G) (U : Finset ι) (χ : AddChar G ℂ) : ℂ := ∑ i ∈ U, χ (a i)

/-- `N = n(n-1)` as a real number. -/
noncomputable def Nr (U : Finset ι) : ℝ := (U.card : ℝ) * ((U.card : ℝ) - 1)

/-- Test function `F(χ) = (|S(χ)|^2 - n)/N` (real-valued). -/
noncomputable def Ftest (a : ι → G) (U : Finset ι) (χ : AddChar G ℂ) : ℝ :=
  (‖charSum a U χ‖ ^ 2 - U.card) / Nr U

/-- Number of ordered pairs of arcs with equal differences, `∑_d r(d)^2`. -/
def pairCount (a : ι → G) (U : Finset ι) : ℕ :=
  ((arcs U ×ˢ arcs U).filter (fun pq => adiff a pq.1 = adiff a pq.2)).card

variable {a : ι → G} {U : Finset ι}

theorem addChar_sum (χ : AddChar G ℂ) (t : Finset ι) :
    χ (∑ i ∈ t, a i) = ∏ i ∈ t, χ (a i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]

theorem mu_nonneg (s : G) : 0 ≤ mu a U s := by unfold mu; positivity

theorem muHat_eq_sum (χ : AddChar G ℂ) :
    muHat a U χ = (∑ x ∈ U.powerset, χ (syn a x)) / 2 ^ U.card := by
  unfold muHat syn
  rw [prod_div_distrib, prod_const, prod_one_add]
  simp_rw [addChar_sum]

/-- **Fourier inversion** for the fiber density. -/
theorem mu_inversion (s : G) :
    ((mu a U s : ℝ) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, muHat a U χ * χ (-s) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [muHat_eq_sum, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp_rw [← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_ite]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  unfold mu fiber
  have : (U.powerset.filter (fun x => syn a x + -s = 0)) =
      U.powerset.filter (fun x => syn a x = s) := by
    ext x; simp [add_neg_eq_zero]
  rw [this]; push_cast
  field_simp

/-- `μ_a(s) ≤ |G|^{-1} ∑_χ |μ̂_a(χ)|`. -/
theorem mu_le_sum_norm (s : G) :
    mu a U s ≤ (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖muHat a U χ‖ := by
  have h := congrArg (‖·‖) (mu_inversion (a := a) (U := U) s)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mu_nonneg s)] at h
  rw [h, norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_mul, AddChar.norm_apply]

/-- `|S(χ)|^2 - n = ∑_{i ≠ j} χ(a_i - a_j)`. -/
theorem normSq_charSum (χ : AddChar G ℂ) :
    ((‖charSum a U χ‖ ^ 2 : ℝ) : ℂ) - U.card = ∑ p ∈ arcs U, χ (adiff a p) := by
  have h1 : ((‖charSum a U χ‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ U ×ˢ U, χ (a p.1 - a p.2) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', charSum, map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  rw [h1, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  have h2 : ∑ p ∈ U.diag, χ (a p.1 - a p.2) = U.card := by
    rw [sum_congr rfl (fun p hp => by rw [(mem_diag.1 hp).2, sub_self, AddChar.map_zero_eq_one]),
      sum_const, diag_card, nsmul_eq_mul, mul_one]
  rw [h2]; simp [adiff]

/-- `∑_χ |∑_{i≠j} χ(a_i - a_j)|^2 = |G| · #{(p,q) : d_p = d_q}`. -/
theorem sum_norm_sq_arcs :
    ∑ χ : AddChar G ℂ, (‖∑ p ∈ arcs U, χ (adiff a p)‖ ^ 2 : ℝ) =
      Fintype.card G * pairCount a U := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm]
  have : ∀ p ∈ arcs U, ∑ q ∈ arcs U, ∑ χ : AddChar G ℂ, χ (adiff a p) * conj (χ (adiff a q)) =
      ∑ q ∈ arcs U, (if adiff a p = adiff a q then (Fintype.card G : ℂ) else 0) := by
    intro p _
    refine sum_congr rfl fun q _ => ?_
    simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [add_neg_eq_zero]
  rw [sum_congr rfl fun p _ => sum_comm]
  rw [sum_congr rfl this]
  simp_rw [← sum_product' (f := fun p q => if adiff a p = adiff a q then (Fintype.card G : ℂ) else 0)]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, pairCount, mul_comm]

/-- `Ftest` is the real form of `N^{-1} ∑_{i≠j} χ(a_i - a_j)`. -/
theorem Ftest_sq (χ : AddChar G ℂ) :
    Ftest a U χ ^ 2 = ‖∑ p ∈ arcs U, χ (adiff a p)‖ ^ 2 / Nr U ^ 2 := by
  rw [← normSq_charSum, Ftest, div_pow]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Parseval**: `|G|^{-1} ∑_χ F(χ)^2 = #{(p,q): d_p = d_q}/N^2`. -/
theorem parseval_F :
    (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, Ftest a U χ ^ 2 = pairCount a U / Nr U ^ 2 := by
  simp_rw [Ftest_sq, ← sum_div, sum_norm_sq_arcs]
  have : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- For an admissible tuple, `#{(p,q): d_p = d_q} = E(a)`. -/
theorem pairCount_eq_energy (hadm : Admissible a U) : pairCount a U = energy a U := by
  unfold pairCount energy
  rw [card_eq_sum_card_fiberwise (f := fun pq : (ι × ι) × (ι × ι) => adiff a pq.1)
    (t := univ.erase (0 : G))]
  · refine sum_congr rfl fun d _ => ?_
    rw [sq, rmult, ← card_product]
    congr 1; ext ⟨p, q⟩
    simp only [mem_filter, mem_product, arcsD]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, h⟩, rfl⟩; exact ⟨⟨hp, rfl⟩, hq, h.symm⟩
    · rintro ⟨⟨hp, rfl⟩, hq, h⟩; exact ⟨⟨⟨hp, hq⟩, h.symm⟩, rfl⟩
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq
    simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact hadm.adiff_ne_zero hpq.1.1

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
