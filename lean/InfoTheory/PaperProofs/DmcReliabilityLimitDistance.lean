import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.PairEnergyThm
import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.Perturb
import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.BscConstant

/-!
# Low-rate DMC reliability: pair energy, triple-overlap gain, channel perturbation

Lean backing for the manuscript `paper/dmc-reliability-limit-distance`.

* Theorem 1 (uniform triple-overlap strict gain): `triple_gain`.
* Proposition 1 (exact triple-overlap constant of `BSC(p)`, largest valid constant and
  `1/3 < a < 4/9`): `bsc_triple_constant`.
* Lemma 1 (rank-moment inequalities): `rank_moment`.
* Lemma 2 (uniform polynomial pairwise-overlap bound): `poly_overlap`.
* Theorem 2(a): `pair_energy_sandwich`; 2(b): `pair_energy_lowrate`, `pair_energy_limits`;
  2(c): `pair_energy_exact`.
* Proposition 2 (channel perturbation): `channel_perturbation`.
* Bridges: `reliabilityFunction_eq_liminf`, `upperReliabilityFunction_eq_limsup`.

Cited input (an explicit hypothesis, never an axiom): `TypeClassLowerBound` — the textbook
type-class size bound `|T_P| ≥ (N+1)^{-|𝒴|} exp(N H(P))` (Cover–Thomas, Ch. 11;
Csiszár–Körner, Ch. 2), with the non-vacuity check `typeClassLowerBound_instance`.
-/

open Filter

universe uα uβ

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory InfoTheory.Problems.DmcReliabilityLimitExistence

/-- **Theorem 2(a),(b) with the constant of Theorem 1 plugged in**: for a strictly positive DMC
with two distinct rows (`C(W) > 0`), there is `a > 1/3` such that, with `κ = 2 - 3a`, the
pair-energy sandwich holds for every `R > 0`, `n ≥ 1`, and `E_- = liminf F_n`, `E_+ = limsup F_n`
for `0 < R ≤ (1 - κ) G(W)`. -/
theorem pair_energy_reduction (hTC : TypeClassLowerBound.{0, uβ}) {α : Type uα} {β : Type uβ}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (W : DMC α β) (hW : W.IsPositive) (hne : ∃ x x' : α, W.trans x ≠ W.trans x') :
    ∃ a : ℝ, 1 / 3 < a ∧ a ≤ 1 / 2 ∧
      (∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n →
        Fn W R n ≤ en W R n ∧
          en W R n ≤ max (Fn W R n) ((2 - 3 * a) * (Fn W R n + R)) +
            (1 + (2 - 3 * a) + 2 * Real.logb 2 (1 / cn W n)) / n) ∧
      (∀ R : ℝ, 0 < R → R ≤ (1 - (2 - 3 * a)) * GW W →
        reliabilityFunction W R = liminf (Fn W R) atTop ∧
          upperReliabilityFunction W R = limsup (Fn W R) atTop) := by
  obtain ⟨a, ha1, ha2, hgain⟩ := triple_gain W hW hne
  refine ⟨a, ha1, ha2, fun R hR n hn => pair_energy_sandwich hTC W hW ha1 ha2 hgain hR hn,
    fun R hR hRG => ?_⟩
  have h := pair_energy_limits hTC W hW ha1 ha2 hgain hR hRG
  exact ⟨h.1, h.2.1⟩

open Lean in
run_cmd do
  for result in [
      ``reliabilityFunction_eq_liminf,
      ``upperReliabilityFunction_eq_limsup,
      ``typeClassLowerBound_instance,
      -- Lemma 1
      ``rank_moment,
      -- Lemma 2
      ``poly_overlap,
      -- Theorem 1
      ``triple_gain,
      -- Theorem 2
      ``T3_le,
      ``mlError_ge_of_bounds,
      ``pair_energy_sandwich,
      ``pair_energy_lowrate,
      ``pair_energy_limits,
      ``pair_energy_exact,
      ``pair_energy_reduction,
      -- Proposition 1
      ``bsc_triple_constant,
      ``aBSC_bounds,
      ``bsc_valid,
      -- Proposition 2
      ``channel_perturbation] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
