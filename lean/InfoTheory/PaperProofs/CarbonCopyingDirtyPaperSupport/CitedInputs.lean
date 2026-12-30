import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Thm1

/-!
# Cited inputs, stated as explicit hypotheses

The operational theorems of the paper use one result that is not formalized here: the
achievability half of Theorem 1, i.e. the Gel'fand–Pinsker superposition scheme of the paper
(for `K = 2` with independent states this is the rate `R₋` of Khisti, Erez, Lapidoth and
Wornell, *Carbon copying onto dirty paper*, IEEE Trans. Inf. Theory 53(5), 2007, Thm. 4; the
`K`-receiver scheme is proved in the paper by finite-alphabet quantization and multivariate
covering, Appendix B). It enters as the hypothesis `Thm1Achievability`, never as an axiom.

The hypothesis is a true statement (it is the content of the cited and paper proofs); its
non-vacuity is checked on the instance `R = 0` (`thm1Achievability_zero_instance`), which is
proved here from the trivial one-message code.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- **Cited input (achievability of Theorem 1).** For the `K`-receiver channel (`K = K' + 1`)
with equal noise variances `N`, power `P` and statistically equivalent states
`Q[(1-β)I + βJ]`, every rate `0 ≤ R < F_K(d_K)` is achievable without common randomness. -/
def Thm1Achievability (K' : ℕ) (P N Q β : ℝ) : Prop :=
  ∀ R, 0 ≤ R →
    R < FK (K' + 1) P N ((((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * (Q * (1 - β))) →
    Achievable (K' + 1) P (eqCov (K' + 1) Q β) (fun _ => N.toNNReal) R

/-- Non-vacuity check of the cited input: its `R = 0` instance holds and is proved. -/
theorem thm1Achievability_zero_instance (K' : ℕ) {P : ℝ} (hP : 0 ≤ P) (N Q β : ℝ) :
    Achievable (K' + 1) P (eqCov (K' + 1) Q β) (fun _ => N.toNNReal) 0 :=
  achievable_zero _ hP _ _

/-- The cited input is consistent with the proved converse: every rate it asserts achievable
lies below `F_K(d_K)`, and `F_K(d_K) ≥ 0`, so the set of asserted rates is the nonempty interval
`[0, F_K(d_K))` (or empty when `F_K(d_K) = 0`). -/
theorem thm1Achievability_consistent {K' : ℕ} (hK' : 1 ≤ K') {P N Q β : ℝ} (hP : 0 < P)
    (hN : 0 < N) (hQ : 0 < Q) (hβ1 : -1 / (K' : ℝ) ≤ β) (hβ2 : β ≤ 1) :
    0 ≤ FK (K' + 1) P N ((((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * (Q * (1 - β))) :=
  thm1_converse hK' hP hN hQ hβ1 hβ2 (achievable_zero _ hP.le _ _)

/-- **Theorem 1** (`C₀ = F_K(d_K)`), operational form: the converse is proved, and the
achievability enters as the cited hypothesis `Thm1Achievability`. -/
theorem thm1_C0 {K' : ℕ} (hK' : 1 ≤ K') {P N Q β : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hQ : 0 < Q) (hβ1 : -1 / (K' : ℝ) ≤ β) (hβ2 : β ≤ 1)
    (hach : Thm1Achievability K' P N Q β) :
    C0 (K' + 1) P (eqCov (K' + 1) Q β) (fun _ => N.toNNReal) =
      FK (K' + 1) P N ((((K' + 1 : ℕ) : ℝ) - 1) / ((K' + 1 : ℕ) : ℝ) * (Q * (1 - β))) :=
  thm1_capacity hK' hP hN hQ hβ1 hβ2 hach

open Lean in
run_cmd do
  for decl in #[``thm1Achievability_zero_instance, ``thm1Achievability_consistent, ``thm1_C0] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
