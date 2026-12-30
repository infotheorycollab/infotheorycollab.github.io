import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.BoxChannel
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CitedInstances
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseContinuation
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Lemmas
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformMain

/-!
# Finite optimal inputs for planar Gaussian channels with polygonal constraints

Entry module.  The plane is `ℝ × ℝ`, with the standard Gaussian noise `pl` built from two
independent copies of `gaussianReal 0 1`.  Mutual information is the relative entropy between the
joint law and the product law (`Noise.mi`).

| Result in the paper | Lean declaration |
|---|---|
| Existence and uniqueness of the optimal law (Section II) | `exists_unique_opt` |
| Support contained in the contacts, (4) | `support_subset_contacts` |
| Optimality conditions (Section II) | `Noise.opt_of_gap`, `Noise.gap_nonpos_of_opt` |
| Gradient of the gap (Section II) | `gap_deriv` |
| Theorem 1, finite contacts | `finite_contacts` |
| Theorem 1, polynomial boundaries | `finite_contacts_of_poly` |
| Corollary 1, box channel | `box_channel` |
| Theorem 2, discrete complex stationary set | `complex_stationary_discrete` |
| Theorem 2, the hull is a polygon | `PolygonSupport.hull_eq` |
| Theorem 3, uniform contact bound | `Uniform.uniform_contact_bound`, `Uniform.uniform_contact_card` |
| Theorem 3, regular polygons | `Uniform.contactBound_ge`, `Uniform.regular_polygon` |
| Lemma 1, contour decomposition | `strip_decomposition` |
| Lemma 1, index set and either tangent | `mem_edges_iff`, `pathI_reverse` |
| Lemma 2, residue expansion (with Lemma 1) | `strip_and_poles` |
| Proposition 1, binary criterion on ellipsoids | `binary_criterion` |
| Section VII, bounds, equality case, repeated longest axis | `test_bounds`, `equality_exists`, `equality_contacts`, `no_binary_of_repeated` |
| Proposition 2, entire continuation | `continuation`, `ext_exists_unique`, `residue_identity` |
| Section VII, growth and the two failed steps | `ext_growth`, `no_pointwise_log`, `proposed_bound_lt` |

The two propositions use `EuclideanSpace ℝ (Fin d)` with the standard Gaussian noise `eu d`.

## Published inputs

Both are defined in `CitedInputs` and appear as explicit hypotheses, never as axioms.

* `HolomorphicDiskTheorem`, the local parametrization of complex analytic curves, is a hypothesis of
  `finite_contacts`, `finite_contacts_of_poly`, `box_channel`, `complex_stationary_discrete` and the
  upper bound in Theorem 3.  `disk_cusp` and `disk_zero` prove two instances of its conclusion.
* `LocalZeroCount`, a consequence of Rouché's theorem in several variables, is a hypothesis of the
  upper bound in Theorem 3 only.  `localZeroCount_id` proves one instance.

The two lemmas, the two propositions, the lower bound in Theorem 3 and the results of Section II
use neither.
-/

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

run_cmd do
  for result in #[
      -- Section II
      ``exists_unique_opt,
      ``support_subset_contacts,
      ``Noise.opt_of_gap,
      ``Noise.gap_nonpos_of_opt,
      ``gap_deriv,
      -- Theorem 1 (`th:finite`)
      ``finite_contacts,
      ``finite_contacts_of_poly,
      -- Corollary 1 (`cor:box`)
      ``box_channel,
      -- Theorem 2 (`th:analytic`)
      ``complex_stationary_discrete,
      ``PolygonSupport.hull_eq,
      -- Lemmas 1 and 2 (`lem:strip`, `lem:poles`)
      ``strip_decomposition,
      ``mem_edges_iff,
      ``pathI_reverse,
      ``strip_and_poles,
      -- Theorem 3 (`th:uniform`)
      ``Uniform.uniform_contact_bound,
      ``Uniform.uniform_contact_card,
      ``Uniform.contactBound_ge,
      ``Uniform.regular_polygon,
      -- Proposition 1 (`pr:binary`) and the equality case
      ``binary_criterion,
      ``no_binary_of_repeated,
      ``test_bounds,
      ``equality_contacts,
      ``equality_exists,
      -- Proposition 2 (`pr:continuation`) and the failed steps
      ``ext_exists_unique,
      ``residue_identity,
      ``continuation,
      ``ext_growth,
      ``no_pointwise_log,
      ``proposed_bound_lt,
      -- Instances of the published inputs
      ``localZeroCount_id,
      ``disk_cusp,
      ``disk_zero
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PolygonalGaussianSupport
