import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.PureBinary
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KappaProps
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KappaStrict
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.MixedExample
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KappaBin

/-!
# Exact subcritical reliability of binary-input cq channels — Lean backing

Lean backing for the manuscript `paper/cq-channel-low-rate-reliability` (binary package).

Cited input (stated in `Support/CitedInputs.lean` in published generality, with
proved instances `holevoSRM_one` (one codeword) and `holevoSRM_const` (one codeword repeated `M`
times)):
* `HolevoSRMBound` — Holevo (2000), Lemma, eq. (7) (square-root-measurement union bound).
Every theorem below that is marked "given Holevo (2000), eq. (7)" takes `HolevoSRMBound` as an
explicit hypothesis; nothing else is assumed.

Proved:
* Lemma 1 (Hilbert–Schmidt digraph inequality): `digraph_ineq`, `single_arc`; degree
  peeling `peeling_count`, `peeling_short_pair`.
* Proposition 1(a): `Nu_sq_le_Mu`, `Mu_ge`, `Nu_ge`, `kappaU_ge_half`;
  Proposition 1(b): `prop1b`; Proposition 1(c): `prop1c`;
  Proposition 1(d) (`κ_bin = κ_{1/3}`): `mom_third_le_interp`, `kappa_third_le_kappaU`,
  `kbin_eq_third`, `kbin_closed_form`.
* Printed hypotheses (the theorems below assume `0 < z` and `z < 1`): `zB_pos_iff` (nonorthogonal
  outputs), `zB_lt_one_iff` (distinct outputs), `zB_lt_one_of_not_commute`.
* Proposition 2 (`κ_bin = 1` iff `ρ_x ρ_{x̄} = z² ρ_x²` for some `x`):
  `kbin_eq_one_iff`, `kappa_third_eq_one_iff`, `commute_of_dominated`, `kbin_lt_one`.
* Corollary 1 (noncommuting outputs, given Holevo eq. (7)): `noncommuting_reduction`, and
  `noncommuting_reduction'` with the printed hypotheses.
* Binary pair and triple bounds: `pair_lower`, `triple_upper`.
* Theorem 1(a): `binary_short_pair` (finite `n`), `binary_short_pair_asymp`.
* Lemma 2(a) (every rate `R > 0`): `Fminus_ge_random`, `Fplus_le`, `F_finite`, `Fminus_anti`,
  `Fplus_anti`, `Fminus_cont_lower`, `Fplus_cont_lower`, `Fminus_continuousOn`,
  `Fplus_continuousOn`.
* Lemma 2(b) (every `R > 0`, given Holevo eq. (7)): `PeStar_le_four`, `Fminus_le_Eminus`,
  `Fplus_le_Eplus`, `Eminus_ge_random`.
* Theorem 1(b) (every `R > 0`, given Holevo eq. (7)): `binary_reduction`, `binary_E_eq_F`.
* Lemma 3: `kraw_finite` (finite `n`), `kraw_lemma` (asymptotic), `kraw_lemma_seq` (printed
  form); ingredients `delsarte`, `kraw_bound`, `coeff_bound`.
* Theorem 2: `binary_window_u`, `binary_window` (converse, every `R ≥ h(τ(v))`, no cited
  input); `binary_exact_window` (exact window, given Holevo eq. (7)).
* Proposition 3 (full-rank noncommuting qubit channel): `mixW_det`, `mixW_not_commute`, `mixW_z`,
  `mixW_mom_third`, `mixW_a`, `mixW_kappa`, `mixW_kbin`; `mixW_reduction` and `mixW_window`
  (given Holevo eq. (7)).
* Theorem 3(a), pure-state binary channels (`ρ_x² = ρ_x`): `kappaU_pure` (`κ_u = 1/2`), `kbin_pure`,
  `pure_exact_window` (`E_± = a - R` on `[h(τ(q)), a - d₀ q/2]`, given Holevo eq. (7)).
-/

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

open Lean in
run_cmd do
  for result in [
      -- bridges
      ``prodState_eq,
      ``prodState_eq_sum,
      ``sqrt_prodState,
      ``trace_sqrt_prodState,
      ``affProd_eq_pow,
      -- cited input, small instance
      ``holevoSRM_one,
      ``holevoSRM_const,
      -- Lemma 1
      ``digraph_ineq,
      ``single_arc,
      ``peeling_count,
      ``peeling_short_pair,
      -- Proposition 1
      ``Nu_sq_le_Mu,
      ``Mu_ge,
      ``Nu_ge,
      ``kappaU_ge_half,
      ``mom_mul_ge,
      ``prop1b,
      ``prop1c,
      ``mom_third_le_interp,
      ``kappa_third_le_kappaU,
      ``kbin_eq_third,
      ``kbin_closed_form,
      -- printed hypotheses
      ``zB_pos_iff,
      ``zB_lt_one_iff,
      ``zB_lt_one_of_not_commute,
      -- Proposition 2 and Corollary 1
      ``ratio_of_extremal,
      ``dominated_iff_ratio,
      ``one_le_kappaU,
      ``kappa_third_eq_one_iff,
      ``kbin_eq_one_iff,
      ``commute_of_dominated,
      ``kbin_lt_one,
      ``noncommuting_reduction,
      ``noncommuting_reduction',
      -- pair and triple bounds
      ``collision,
      ``pair_lower,
      ``tau_real,
      ``triple_upper,
      -- Theorem 1(a)
      ``binary_short_pair,
      ``binary_short_pair_asymp,
      -- Lemma 2
      ``Fminus_ge_random,
      ``Fplus_le,
      ``F_finite,
      ``Fminus_anti,
      ``Fplus_anti,
      ``Fminus_cont_lower,
      ``Fplus_cont_lower,
      ``Fminus_continuousOn,
      ``Fplus_continuousOn,
      ``PeStar_le_four,
      ``Fminus_le_Eminus,
      ``Fplus_le_Eplus,
      ``Eminus_ge_random,
      -- Theorem 1(b)
      ``binary_reduction,
      ``binary_E_eq_F,
      -- Lemma 3
      ``delsarte,
      ``kraw_bound,
      ``coeff_bound,
      ``kraw_finite,
      ``kraw_lemma,
      ``kraw_lemma_seq,
      -- Theorem 2
      ``binary_window_u,
      ``binary_window,
      ``q_identity,
      ``binary_exact_window,
      -- Proposition 3
      ``mixW_det,
      ``mixW_not_commute,
      ``mixW_z,
      ``mixW_mom_third,
      ``mixW_a,
      ``mixW_kappa,
      ``mixW_kbin,
      ``mixW_reduction,
      ``mixW_window,
      -- Theorem 3(a): pure-state binary channels
      ``eLam_proj,
      ``mom_pure,
      ``kappaU_pure,
      ``kbin_pure,
      ``pure_exact_window] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CqChannelLowRateReliability
