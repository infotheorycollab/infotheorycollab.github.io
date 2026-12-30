import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm5LinearLb

/-!
# Theorem 7: Analytic Lower Bounds for Exact Small-Parameter Minimum Field Sizes

Formalizes the analytic lower-bound halves of Theorem 7(a)–(b) of
`paper/mr-lrc-field-size-bounds/main.tex` (the explicit finite-field witnesses,
rank-10 cubic / elliptic-curve-group checks, and symmetry-reduced exhaustive
nonexistence searches are certified `NUMERIC` via `code/verify_mr_lrc_bounds.py`):
- `q*(6, 3, 3, 1) = 2` and `q*_MDS(6, 3, 3, 1) = 3` (exact, from Prop. 1(c))
- `q*(9, 3, 3, 1) ≥ 7` (from Thm. 5(b))
- `q*(12, 3, 3, 1) ≥ 11` (from Thm. 5(b) + 10 is not a prime power)
- `q*(8, 4, 3, 1) ≥ 7` (from Thm. 5(a))
- `q*(15, 3, 3, 1) ≥ 13` (from Thm. 5(b))
- `q*(10, 5, 3, 1) ≥ 9` (from Thm. 5(a))
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

/-- `10` is not a prime power (divisible by both 2 and 5). -/
lemma not_isPrimePow_ten : ¬ IsPrimePow 10 := by
  rintro ⟨p, n, hp, _, heq⟩
  have hp_prime : Nat.Prime p := Nat.prime_iff.mpr hp
  have h2 : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rw [heq]; decide)
  have h5 : 5 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_five (by rw [heq]; decide)
  have hp2 : p = 2 := ((hp_prime.eq_one_or_self_of_dvd 2 h2).resolve_left (by decide)).symm
  rw [hp2] at h5
  omega

/-- **Theorem 7(a)–(b)** analytic lower bounds for all six small parameter sets. -/
theorem thm7_analytic_lower_bounds :
    (qStar 2 3 3 1 = 2 ∧ qStarMDS 2 3 3 1 = 3) ∧
    (∀ q, ExistsMRLRC q 3 3 3 1 → 7 ≤ q) ∧
    (∀ q, ExistsMRLRC q 4 3 3 1 → 11 ≤ q) ∧
    (∀ q, ExistsMRLRC q 2 4 3 1 → 7 ≤ q) ∧
    (∀ q, ExistsMRLRC q 5 3 3 1 → 13 ≤ q) ∧
    (∀ q, ExistsMRLRC q 2 5 3 1 → 9 ≤ q) := by
  refine ⟨prop1c_separation_6331, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(9, 3, 3, 1)`: `q ≥ 3*3 - 2 = 7`
    intro q hq
    exact thm5b_r3_mrlrc_lb (g := 3) le_rfl hq
  · -- `(12, 3, 3, 1)`: `q ≥ 3*4 - 2 = 10`, and `10` is not a prime power, so `q ≥ 11`
    intro q hq
    have h10 : 10 ≤ q := thm5b_r3_mrlrc_lb (g := 4) (by omega) hq
    have hpp := isPrimePow_of_existsMRLRC hq
    by_contra hlt
    have heq : q = 10 := by omega
    subst heq
    exact not_isPrimePow_ten hpp
  · -- `(8, 4, 3, 1)`: `q ≥ 6*2 - 5 = 7`
    intro q hq
    exact thm5a_r4_lb (g := 2) le_rfl hq
  · -- `(15, 3, 3, 1)`: `q ≥ 3*5 - 2 = 13`
    intro q hq
    exact thm5b_r3_mrlrc_lb (g := 5) (by omega) hq
  · -- `(10, 5, 3, 1)`: `q ≥ (2 - 2) * C(5, 2) + 3 * 5 - 6 = 9`
    intro q hq
    rcases hq with ⟨F, hF, hFin, rfl, L, G, hMR⟩
    have hlb := thm5a_doubled_linear_lb (g := 2) (r := 5) le_rfl (by omega) (by omega) hMR
    simpa using hlb

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
