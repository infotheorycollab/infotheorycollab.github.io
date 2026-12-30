import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Consequences
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Relaxation
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Poisson
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Plancherel
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Scalar
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Collapse
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Kernel
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Product
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Parseval
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Barrier
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Fourier
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.RandomLimit
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Universal
import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Uniform
import Lean.Util.CollectAxioms

/-!
Formal results for the aperiodic ambiguity manuscript.

Theorem 1. The moment P counts pairs of words that differ by a permutation.
Grouping pairs by the common multiset gives the squared multiplicities of
(Pr-def). The power comparison holds for every weight, without requiring
attainment of either minimax value. The two periodic liminf inequalities
are stated in the equivalent eventual-test form.

Corollary 1. Whole continuum supremum over nonnegative L² weights via
cell integrals and dominated convergence. Exact windows, cubic crossover,
polynomial hierarchy, and the high-density limit.

Theorems 2 and 3. Continuum transfer, parabolic tests, finite and continuous
Doppler inequalities, and the two Dirichlet moments. The top spectral
values and the free boundary are solved by symmetric integral forms.
SL.zero_mass uses two midpoint Green kernels. SL.leading reduces the
Rayleigh bound to that estimate, bypassing regularity arguments. SL.B and
SL.width parametrize the crossing by the odd angle. SL.small_alpha and
SL.large_K give explicit remainders, the latter using a cosine trial.
The separate finite numerical proof uses SL.positive_test and
SL.negative_test to certify decimal corollaries. Global optimality in
the unnumbered rearrangement remark is not part of this formal proof.

Theorem 4 and Proposition 1. Orthogonal block decomposition, both prescribed diagonals, the
least concave majorant, strict majorization comparison, the weighted Parseval
bound, its classification
for uniform weights, the finite arbitrary-support obstruction, the exact
Fourier maximum, L¹ norm, L² and sampled multipliers, and minimization
over the normalized fourth-moment relaxation. Gram positivity is encoded
by quadratic forms and the argument for the lower bounds uses only
permutation identities.

Theorem 5. Direct proof on a scaled complex strip via a single pole and
two exact recurrences, with initial values, Pell unrolling and 3.53 bound.

Theorem 6. Finite-to-infinite certificate implication and Fibonacci
witnesses. The external interval evaluations supply the numerical premises.

Theorem 7. Signed reductions, distinctness, explicit random bound and
its polynomial limit. The shifted construction uses the proved 3.53
estimate or the numerically certified 2.43 version and a prime distribution input. Distinct cubics use only the complete
Weil estimate as a premise, with real-frequency completion proved here.
-/

open Lean InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds in
run_cmd do
  for result in [
      ``row_energy, ``minimax_floor, ``spike, ``upgrade,
      ``walk, ``factorial_lower, ``P_one, ``P_two, ``P_three, ``P_four,
      ``finite_aperiodic, ``finite_periodic, ``cyclic_quartic, ``quartic_gap,
      ``alltop_exact, ``linear_limit, ``near_full_limit, ``crossover,
      ``normalized_constants,
      ``SL.zero_mass, ``SL.leading, ``SL.leading_even, ``SL.leading_odd,
      ``SL.even_root, ``SL.odd_root, ``SL.endpoint, ``SL.full_upper, ``SL.mirror_eigen,
      ``SL.principal_bound, ``SL.spectral_one, ``SL.level_iff, ``SL.threshold, ``SL.small_alpha,
      ``SL.touch_param, ``SL.crossing, ``SL.free_unique, ``SL.system_even,
      ``SL.branch_bijective, ``SL.branch_mono, ``SL.branch_smooth, ``SL.free_lower,
      ``SL.kkt, ``SL.large_K, ``SL.positive_test, ``SL.negative_test, ``SL.separation,
      ``SL.full_normalized, ``SL.dense_normalized, ``SL.extended_floor,
      ``fourth_feasible, ``scalar_optimum, ``energy_optimum,
      ``fixed_K, ``parabolic_closed, ``critical_growth, ``polynomial_growth,
      ``uniform_sup, ``cubic_crossover, ``exact_crossover, ``crossover_optimizer,
      ``peak_density, ``transfer_oversampled, ``finite_checks, ``parabolic_continuous,
      ``oversampled_quartic, ``oversampled_cubic, ``oversampled_crossover,
      ``sampled_moment, ``continuous_moment, ``fourth_count, ``sixth_count, ``penalty_limit,
      ``finite_barrier, ``cosine_max, ``symbol_pi, ``reduction, ``shiftChirp_bound,
      ``shiftChirp_atlas, ``random_finite, ``trials_positive, ``InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.singleton, ``random_polynomial,
      ``complete_quadratic, ``completed_bound, ``cubic_inj, ``cubic_below, ``cubic_atlas, ``shifted_limit, ``cubic_completion_limit,
      ``shift_fourier, ``convolution_bound, ``multiplier, ``scalar_floor, ``iid_scalar,
      ``extended_norm, ``angular_max, ``iid_energy, ``iid_spike, ``product_energy, ``energy_minimum,
      ``parseval_weighted, ``single_uniform, ``multiple_uniform, ``jump, ``shift_one,
      ``endpoint_bound, ``rectangle, ``arbitrary_sign, ``pairwise, ``gauss_recurs,
      ``tree_bound, ``cutoff_bound, ``initial_one, ``initial_two, ``initial_three, ``initial_four,
      ``analytic_universal, ``analytic_shift_bound, ``finite_certifies, ``finite_universal,
      ``witness_identity, ``fibonacci_witness, ``finite_bracket, ``certificate_shift_bound,
      ``analytic_strict, ``witness_endpoint, ``DSH.schur, ``DSH.block_psd, ``DSH.factor,
      ``DSH.disjoint, ``DSH.orthogonal, ``DSH.sum_power, ``DSH.zero_power, ``DSH.row_diag,
      ``DSH.col_diag, ``DSH.hull_feasible, ``DSH.hull_le, ``DSH.phi_eq, ``DSH.energy_lower,
      ``DSH.schur_bound, ``DSH.dominance, ``DSH.column_cap, ``DSH.uniform_result] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
