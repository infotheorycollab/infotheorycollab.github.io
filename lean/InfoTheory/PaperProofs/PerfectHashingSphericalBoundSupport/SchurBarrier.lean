import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.LocalKernels
import Lean.Util.CollectAxioms

/-! A necessary condition on the pairs `(b, c)` of the local Schur inequality.

If `K ∘ K ⪰ b K + (3 - c V) J` holds on the whole balanced polytope with `b < 2`,
then `c ≥ 64/(2-b) - 8`. The test marginal is `(1/4+ε, 1/4-ε, 1/4, 1/4)` and the test
vector is `(1/4+sε, 1/4-sε, 1/4, 1/4)` with `s = 4/(2-b)`; the quadratic form equals
`2ε²(c + 8 - 64/(2-b) + 64 s² ε²)`, which is negative for small `ε` otherwise. -/

open scoped BigOperators Matrix
open Matrix InfoTheory.Solutions.PerfectHashingFourCapacitySupport

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- The quadratic form of the local gap along the two-symbol test direction. -/
theorem localGap_test_form (b c ε s : ℝ) :
    let p : Fin 4 → ℝ := ![1/4+ε, 1/4-ε, 1/4, 1/4]
    let z : Fin 4 → ℝ := ![1/4+s*ε, 1/4-s*ε, 1/4, 1/4]
    z ⬝ᵥ (localGap p b c *ᵥ z) =
      2*ε^2*(c+8+(8-4*b)*s^2-32*s+64*ε^2*s^2) := by
  intro p z
  simp only [p, z, localGap, kernel, localKernel, centered, marginalVariance, variance,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, smul_eq_mul]
  norm_num
  ring

/-- **Barrier for the local Schur inequality.** Every pair `(b, c)` with `b < 2` for
which the local inequality of Lemma 5(d) holds on the whole polytope satisfies
`c ≥ 64/(2-b) - 8`; in particular `c → ∞` as `b → 2`. -/
theorem schur_row_barrier {b c : ℝ} (hb : b < 2)
    (hpsd : ∀ p : Fin 4 → ℝ, AdmissibleMarginal p → (localGap p b c).PosSemidef) :
    64/(2-b) - 8 ≤ c := by
  by_contra! hc
  have h2b : 0 < 2-b := sub_pos.mpr hb
  set s : ℝ := 4/(2-b) with hs
  set δ : ℝ := 64/(2-b) - 8 - c with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set ε : ℝ := min (1/20) (δ/(64*s^2+1)) with hε
  have hden : 0 < 64*s^2+1 := by positivity
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hδpos hden)
  have hε1 : ε ≤ 1/20 := min_le_left _ _
  have hε2 : ε ≤ δ/(64*s^2+1) := min_le_right _ _
  have hadm : AdmissibleMarginal ![1/4+ε, 1/4-ε, 1/4, 1/4] := by
    refine ⟨by simp [Fin.sum_univ_four]; ring, fun a => ?_⟩
    fin_cases a <;> simp <;> linarith
  have hQ := (hpsd _ hadm).dotProduct_mulVec_nonneg ![1/4+s*ε, 1/4-s*ε, 1/4, 1/4]
  rw [star_trivial, localGap_test_form b c ε s] at hQ
  have hlin : (8-4*b)*s^2-32*s = -(64/(2-b)) := by
    rw [hs]; field_simp; ring
  have hsmall : 64*ε^2*s^2 < δ := by
    have hsq : ε^2 ≤ ε := by nlinarith
    have h1 : 64*s^2*ε^2 ≤ 64*s^2*ε := mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : 64*s^2*ε ≤ 64*s^2*(δ/(64*s^2+1)) := mul_le_mul_of_nonneg_left hε2 (by positivity)
    have h3 : 64*s^2*(δ/(64*s^2+1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    nlinarith
  have hneg : c+8+(8-4*b)*s^2-32*s+64*ε^2*s^2 < 0 := by
    have : c+8+(8-4*b)*s^2-32*s = -δ := by rw [hδ]; linarith
    linarith
  have hpos : 0 < 2*ε^2 := by positivity
  nlinarith

/-- The four rows of Table III clear the barrier, as they must. -/
theorem schurRow_clears_barrier {b c : ℝ} (h : SchurRow b c) : 64/(2-b) - 8 ≤ c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

run_cmd do
  for result in #[``localGap_test_form, ``schur_row_barrier, ``schurRow_clears_barrier] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
