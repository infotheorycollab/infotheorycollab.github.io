import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Defs

/-!
# Hahn-polynomial change of basis in the Johnson scheme: statements

Statements of the two triangular change-of-basis identities between the binomial basis
`C(s,r)` and Delsarte's normalized Hahn polynomials `q_j` (`qD`) of the Johnson scheme `J(n,w)`,
for all `n, w` with `2w ≤ n` (general objects, never the paper's candidate):

* `InclusionExpansion`: `C(s,r) = Σ_{i ≤ r} e_{ri} q_i(s)` with
  `e_{ri} = (C(n,i)-C(n,i-1)) C(w-i,r-i) C(n-r-i,w-r) / C(n,w)`.
* `HahnExpansion`: `q_j(s) = Σ_{r ≤ j} c_{jr} C(s,r)` with
  `c_{jr} = (-1)^{j-r} C(n,w)/((C(n,j)-C(n,j-1)) C(n-2j,w-j)) · C(w-r,j-r)^2 / C(n+1-j-r,j-r)`.

These were formerly cited inputs (hypotheses). Both are now **proved** in
`JohnsonLpTransitionSupport/HahnBasis.lean` (`inclusionExpansion_holds`, `hahnExpansion_holds`,
paper Appendix A), and the entry theorem `theorem1` is unconditional. Downstream lemmas still take
them as arguments `hI hH`; the entry module discharges these arguments.
The file name is kept for import stability.
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

/-- Binomial functions in the Hahn basis of `J(n,w)` (proved: `inclusionExpansion_holds`). -/
def InclusionExpansion : Prop :=
  ∀ n w r s : ℕ, 2 * w ≤ n → r ≤ w → s ≤ w →
    ch s r = ∑ i ∈ range (r + 1), ee n w r i * qD n w i s

/-- Delsarte's normalized Hahn polynomials in the binomial basis (proved: `hahnExpansion_holds`). -/
def HahnExpansion : Prop :=
  ∀ n w j s : ℕ, 2 * w ≤ n → j ≤ w → s ≤ w →
    qD n w j s = ∑ r ∈ range (j + 1), cc n w j r * ch s r

/-- Sanity check by direct computation: both identities hold in the Johnson scheme `J(4,2)`. -/
theorem citedInputs_instance :
    (∀ r s : ℕ, r ≤ 2 → s ≤ 2 → ch s r = ∑ i ∈ range (r + 1), ee 4 2 r i * qD 4 2 i s) ∧
    (∀ j s : ℕ, j ≤ 2 → s ≤ 2 → qD 4 2 j s = ∑ r ∈ range (j + 1), cc 4 2 j r * ch s r) := by
  refine ⟨fun r s hr hs => ?_, fun j s hj hs => ?_⟩
  · interval_cases r <;> interval_cases s <;>
      simp only [ch, ee, qD, mult, Finset.sum_range_succ, Finset.sum_range_zero] <;>
      norm_num [Nat.choose]
  · interval_cases j <;> interval_cases s <;>
      simp only [ch, cc, qD, mult, Finset.sum_range_succ, Finset.sum_range_zero] <;>
      norm_num [Nat.choose]

end InfoTheory.PaperProofs.JohnsonLpTransition
