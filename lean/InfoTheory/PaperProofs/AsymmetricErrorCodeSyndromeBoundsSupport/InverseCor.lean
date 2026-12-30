import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.InverseMain
import Mathlib.Analysis.Complex.Exponential

/-!
# Theorem 2(1), exponential corollary
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-- `L(a) ≥ 1/N` for admissible `a`. -/
theorem inv_Nr_le_L {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a : ι → G} {U : Finset ι} (hadm : Admissible a U) (hn : 2 ≤ U.card) :
    1 / Nr U ≤ energy a U / Nr U ^ 2 := by
  have hN : 0 < Nr U := by
    unfold Nr
    have : (2 : ℝ) ≤ U.card := by exact_mod_cast hn
    nlinarith
  have hE : Nr U ≤ energy a U := by
    have h := (lemma2_energy hadm).1
    have hc := card_arcs U
    have : (arcs U).card ≤ energy a U := by omega
    have h2 : ((arcs U).card : ℝ) = Nr U := by
      rw [hc, Nr, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h2]; exact_mod_cast this
  rw [div_le_div_iff₀ hN (by positivity)]
  nlinarith

/-- **Theorem 2(1), exponential form.** For every `δ > 0` there are `c > 0` and `N₀` such that for
every admissible tuple of length `n ≥ N₀` over any finite abelian group, `P_*(a) ≥ (1/2 + δ) L(a)`
implies `max_{s ∈ K} |μ_a(s) - 1/|K|| ≤ e^{-c n}`. -/
theorem thm2_exponential (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G]
      [DecidableEq G] (a : ι → G) (U : Finset ι), N0 ≤ U.card → Admissible a U →
      (∃ s0, (1 / 2 + δ) * (energy a U / Nr U ^ 2) ≤ mu a U s0) →
      ∀ s ∈ genSet a U, |mu a U s - 1 / (genSet a U).card| ≤ Real.exp (-c * U.card) := by
  set x : ℝ := min (1 / 2) (δ / 12) with hxdef
  have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
  have hx2 : x ≤ 1 / 2 := min_le_left _ _
  have hxδ : x ≤ δ / 12 := min_le_right _ _
  set M : ℝ := 16 * 128 ^ 3 / (δ * x ^ 3) with hMdef
  have hM0 : 0 ≤ M := by positivity
  refine ⟨x / 256, by positivity, ⌈M⌉₊ + 3, ?_⟩
  intro ι G _ _ _ _ a U hN hadm hP
  obtain ⟨s0, hs0⟩ := hP
  set n : ℝ := (U.card : ℝ) with hndef
  have hnM : M + 3 ≤ n := by
    have h1 : ((⌈M⌉₊ + 3 : ℕ) : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hN
    push_cast at h1
    linarith [Nat.le_ceil M]
  have hn3 : (3 : ℝ) ≤ n := by linarith
  have hn2 : 2 ≤ U.card := by
    have : (2 : ℝ) ≤ U.card := by linarith
    exact_mod_cast this
  set t := x * (n - 1) / 32 with htdef
  have ht : 0 < t := by rw [htdef]; apply div_pos _ (by norm_num); nlinarith
  have htn : t < (n - 1) / 32 := by
    rw [htdef]; apply div_lt_div_of_pos_right _ (by norm_num); nlinarith
  have hxt : 32 * t / (n - 1) = x := by
    have : n - 1 ≠ 0 := by linarith
    rw [htdef]; field_simp
  have hβ : ((1 - x) ^ 2)⁻¹ ≤ 1 + 6 * x := by
    rw [inv_le_comm₀ (by nlinarith) (by positivity), ← one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hx0.le (mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - x)
      (by linarith : (0:ℝ) ≤ 4 / 3 - x))]
  set L := energy a U / Nr U ^ 2
  have hNr : Nr U = n * (n - 1) := rfl
  have hL : 1 / (n * (n - 1)) ≤ L := by rw [← hNr]; exact inv_Nr_le_L hadm hn2
  have hNpos : 0 < n * (n - 1) := by nlinarith
  -- the exponential tail
  have hexp : Real.exp (-t / 4) < 3 * δ / 4 * (1 / (n * (n - 1))) := by
    set y := t / 4
    have hy : 0 < y := by positivity
    have hey : y ^ 3 / 6 ≤ Real.exp y := by
      have := Real.pow_div_factorial_le_exp (x := y) hy.le 3
      simpa [Nat.factorial] using this
    have hneg : Real.exp (-t / 4) = (Real.exp y)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    have hy3 : 0 < y ^ 3 / 6 := by positivity
    calc (Real.exp y)⁻¹ ≤ (y ^ 3 / 6)⁻¹ := inv_anti₀ hy3 hey
      _ < 3 * δ / 4 * (1 / (n * (n - 1))) := by
        rw [show (y ^ 3 / 6)⁻¹ = 6 / y ^ 3 by field_simp]
        rw [div_lt_iff₀ (by positivity)]
        have hyx : y = x * (n - 1) / 128 := by simp only [y, htdef]; ring
        rw [hyx]
        have hm : 16 * 128 ^ 3 < δ * x ^ 3 * (n - 1) := by
          have : M < n - 1 := by linarith
          rw [hMdef, div_lt_iff₀ (by positivity)] at this
          linarith
        have hn1 : 0 < n - 1 := by linarith
        have e : 3 * δ / 4 * (1 / (n * (n - 1))) * (x * (n - 1) / 128) ^ 3 =
            3 * δ * x ^ 3 * (n - 1) ^ 2 / (4 * 128 ^ 3 * n) := by
          field_simp
        rw [e, lt_div_iff₀ (by positivity)]
        have hn2' : n ≤ 2 * (n - 1) := by linarith
        nlinarith [mul_lt_mul_of_pos_right hm hn1, mul_le_mul_of_nonneg_left hn2'
          (by norm_num : (0:ℝ) ≤ 6 * 4 * 128 ^ 3)]
  have hmain := thm2_inverse hadm t ht htn ⟨s0, by
    rw [← hndef, hxt]
    have h1 : ((1 - x) ^ 2)⁻¹ / 2 * L ≤ (1 / 2 + δ / 4) * L := by
      have hL0 : 0 ≤ L := le_trans (by positivity) hL
      have : ((1 - x) ^ 2)⁻¹ / 2 ≤ 1 / 2 + δ / 4 := by linarith
      exact mul_le_mul_of_nonneg_right this hL0
    have h2 : 3 * δ / 4 * (1 / (n * (n - 1))) ≤ 3 * δ / 4 * L :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith⟩
  intro s hs
  refine (hmain s hs).trans (Real.exp_le_exp.2 ?_)
  rw [htdef]
  nlinarith

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
