import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Optimality
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Transfer

/-!
# Uniform reverse comparison between sphere packings and spherical codes

Dimensions start at one. The joint Euclidean and spherical dimension convention is
`E n` and `H n = ℝ ×₂ E n`. The argument s of M and B is the half-chord. In
cross-section integrals and the optimization limit, m denotes n - 1.

* Proposition 1 uses periodic_eq with arbitrary radii and full-rank lattices.
* Lemma 1 uses normalization, cap_volume, cap_chain, cap_zero and cap_lt_half.
* Theorem 1 uses forward, finite_chain, penalty_bound, fixed_penalty and fixed_error.
* Theorem 2 uses fixed_angle, small_ratio, small_log, small_limits, existence,
  same_limit, criterion, exponent_limits, spherical_limits and acute_test.
* Theorem 3 uses lune_root, lune_limit, optimality and the three isAdmissible
  lemmas. Gap expresses liminf strictly above one via an eventual strict margin.
  The half-ball absorption weight is parametrized by the cutoff t itself.
* Lemma 2 uses slice_finite, slice_limits and second_bound.
* Theorem 4 uses vacuous_window, vacuous_degrees, kissing_bound and improved_window.
  KLPrior states the external 1978 upper bound and minimization. KLNumbers lists
  the separate certified rational interval comparisons in kl_transfer.py.
* Proposition 2 uses lune_volume, lune_limit, cap_limit and lune_ratio.
-/

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

theorem periodic_root (n : ℕ) [NeZero n] :
    (periodicDelta n) ^ ((n:ℝ)⁻¹) = D n ∧ (2*D n)^n = 2^n * periodicDelta n := by
  rw [periodic_eq, D, mul_pow,rpow_inv_natCast_pow Delta_nonneg (NeZero.ne n)]
  exact ⟨rfl,rfl⟩

theorem finite_chain {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : 0 < s) (hu : s < 1)
    {K : ℝ → ℝ} (hK : K = cap n ∨ K = elementary n) :
    B n s ≤ factor n s * sInf (costs n (D n) (shrink n*s) K) ∧
    factor n s * sInf (costs n (D n) (shrink n*s) K) ≤
      factor n s * (2:ℝ)^((n:ℝ)⁻¹) * F (D n) (shrink n*s) ∧
    factor n s * (2:ℝ)^((n:ℝ)⁻¹) * F (D n) (shrink n*s) <
      (4*(1+4*n))^((n:ℝ)⁻¹) / shrink n * F ((2:ℝ)^((n:ℝ)⁻¹)*D n) s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hh := reverse_cost (m:=m) hs hu K (by
    intro t ht ht'
    have h := cap_chain (m+1) ht ht'
    rcases hK with rfl | rfl
    · exact ⟨le_rfl,h.1.trans h.2⟩
    · exact h)
  exact ⟨hh.1,hh.2,strict_improvement hn minkowski_density hs⟩

theorem acute_test :
    -1 < liminf exponent atTop ↔
      ∃ s, 0 < s ∧ s < acute ∧ tau s < liminf (sphericalRate s) atTop := by
  rw [exponent_limits.1,minkowski fixed_angle.1 D_limits.1]
  constructor <;> rintro ⟨s,hs,ht,h⟩
  · exact ⟨s,hs,ht,by rwa [(spherical_limits hs (ht.trans acute_lt)).1]⟩
  · exact ⟨s,hs,ht,by rwa [(spherical_limits hs (ht.trans acute_lt)).1] at h⟩

open Lean in
run_cmd do
  for result in [``periodic_eq, ``periodic_root, ``normalization, ``cap_volume, ``cap_chain,
      ``cap_zero, ``cap_lt_half, ``forward, ``finite_chain, ``penalty_bound, ``fixed_penalty,
      ``fixed_error, ``fixed_angle, ``small_ratio, ``small_log, ``small_limits, ``existence,
      ``same_limit, ``criterion, ``exponent_limits, ``spherical_limits, ``acute_test,
      ``lune_root, ``lune_limit, ``optimality, ``cap_isAdmissible, ``elementary_isAdmissible,
      ``half_isAdmissible, ``slice_finite, ``slice_limits, ``second_bound, ``vacuous_window,
      ``vacuous_degrees, ``kissing_bound, ``improved_window, ``lune_volume, ``cap_limit,
      ``lune_ratio] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
