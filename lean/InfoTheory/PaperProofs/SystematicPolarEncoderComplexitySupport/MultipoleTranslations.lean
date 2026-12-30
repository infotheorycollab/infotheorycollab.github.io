import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Exact coefficient translations for the upward and downward FMM passes. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Moving the source center by dz transforms its moments by the
lower-triangular binomial formula. -/
theorem multipole_moment_translate {I : Type*} [Fintype I] (v w : I → ℂ) (dz : ℂ) (s : ℕ) :
    (∑ j, w j * (v j + dz) ^ s) =
      ∑ r ∈ range (s + 1), ((s.choose r : ℂ) * dz ^ (s - r)) *
        ∑ j, w j * v j ^ r := by
  classical
  simp_rw [add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Moving a local expansion down to the child box is exact for every
polynomial of degree below its truncation order. -/
theorem multipole_local_translate {p : ℕ} (c : ℕ → ℂ) (z dz : ℂ) :
    (∑ n ∈ range p, c n * (z + dz) ^ n) =
      ∑ r ∈ range p, z ^ r *
        ∑ n ∈ range p, if r ≤ n then c n * (n.choose r : ℂ) * dz ^ (n - r) else 0 := by
  classical
  have hTerm (n : ℕ) (hn : n ∈ range p) :
      c n * (z + dz) ^ n =
        ∑ r ∈ range p, z ^ r * (if r ≤ n then c n * (n.choose r : ℂ) * dz ^ (n - r) else 0) := by
    rw [add_pow, Finset.mul_sum]
    have hSub : range (n + 1) ⊆ range p :=
      fun r hr => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) (Finset.mem_range.mp hn))
    rw [← Finset.sum_subset hSub]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      ring
    · intro r _ hr
      have hnr : ¬r ≤ n := fun h => hr (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
      rw [ite_eq_right hnr, mul_zero]
  calc
    _ = ∑ n ∈ range p, ∑ r ∈ range p, z ^ r *
        (if r ≤ n then c n * (n.choose r : ℂ) * dz ^ (n - r) else 0) :=
      Finset.sum_congr rfl hTerm
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
