import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyMultipoleRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact conversion of the bivariate kernel sum to multipoles and local coefficients. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The degree-indexed sum is exactly the square truncation used by the
multipole-to-local coefficient matrix. -/
theorem squareMultipolePolynomial_rectangular (p : ℕ) (a b : ℂ) :
    squareMultipolePolynomial p a b =
      ∑ r ∈ range p, ∑ s ∈ range p, a ^ r * b ^ s * ((r + s).choose r : ℂ) := by
  classical
  let grid := range p ×ˢ range p
  let deg (q : ℕ × ℕ) := q.1 + q.2
  let term (q : ℕ × ℕ) := a ^ q.1 * b ^ q.2 * ((deg q).choose q.1 : ℂ)
  have hMap (q : ℕ × ℕ) (hq : q ∈ grid) : deg q ∈ range (2 * p) := by
    have h := Finset.mem_product.mp hq
    have h₁ := Finset.mem_range.mp h.1
    have h₂ := Finset.mem_range.mp h.2
    change q.1 + q.2 ∈ range (2 * p)
    rw [Finset.mem_range]
    omega
  have hSum := Finset.sum_fiberwise_of_maps_to hMap term
  unfold squareMultipolePolynomial
  calc
    _ = ∑ n ∈ range (2 * p), ∑ q ∈ grid with deg q = n, term q := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ => (r,n - r)) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hr, hrp, hsp⟩ := Finset.mem_filter.mp hr
        have hrn := Finset.mem_range.mp hr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hrp, Finset.mem_range.mpr hsp⟩,
            by change r + (n - r) = n; omega⟩
      · intro r _ s _ he
        exact congrArg Prod.fst he
      · rintro ⟨r,s⟩ h
        obtain ⟨h, hd⟩ := Finset.mem_filter.mp h
        obtain ⟨hr,hs⟩ := Finset.mem_product.mp h
        have he : r + s = n := hd
        have hs' : n - r = s := by omega
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mp hr, by simpa only [hs'] using Finset.mem_range.mp hs⟩,
          Prod.ext rfl hs'⟩
      · intro r hr
        have hrn := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hn : r + (n - r) = n := by omega
        simp only [term, deg, hn]
    _ = ∑ q ∈ grid, term q := hSum
    _ = _ := by rw [show grid = range p ×ˢ range p from rfl, Finset.sum_product]

/-- The coefficient between a source multipole and a target local term. -/
noncomputable def multipoleTranslationCoefficient (D : ℂ) (r s : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * ((r + s).choose r : ℂ) / D ^ (r + s + 1)

theorem squareMultipoleKernel_rectangular (p : ℕ) (D u v : ℂ) (hD : D ≠ 0) :
    squareMultipoleKernel p D u v =
      ∑ r ∈ range p, ∑ s ∈ range p,
        u ^ r * (multipoleTranslationCoefficient D r s * v ^ s) := by
  unfold squareMultipoleKernel
  rw [squareMultipolePolynomial_rectangular, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [show -u = (-1 : ℂ) * u by ring]
  simp only [multipoleTranslationCoefficient, div_pow, mul_pow, pow_add, pow_one]
  field_simp [hD]

/-- The local expansion uses the source data only through the stated
multipole moments. This gives the exact matrix action of a separated pair. -/
theorem squareMultipole_box_action {I : Type*} [Fintype I] (p : ℕ) (D u : ℂ) (hD : D ≠ 0)
    (v w : I → ℂ) :
    (∑ j, w j * squareMultipoleKernel p D u (v j)) =
      ∑ r ∈ range p, u ^ r * ∑ s ∈ range p, multipoleTranslationCoefficient D r s *
        ∑ j, w j * v j ^ s := by
  simp_rw [squareMultipoleKernel_rectangular p D u _ hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
