import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Instances
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CoordinateData
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.PairBounds
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.DiscreteStability
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.SeparationRefined
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.MomentTransport
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CoverStability

/-!
# Stability exponents of the entropic Brascamp–Lieb inequalities

The sharp stability form of Shearer's and Han's inequalities (`shearer_stability`,
`han_stability`) is about finite probability distributions and needs no hypotheses.

All other statements are about probability measures on finite-dimensional Euclidean spaces, their
differential entropies, and the relative-entropy, `L¹`, Hellinger and quadratic Wasserstein
distances to the set of admissible extremizers. Published theorems that are used without proof
are the four propositions of `Support/CitedInputs.lean`; they appear as explicit hypotheses.
The guard at the end allows only `propext`, `Classical.choice` and `Quot.sound`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

/-- **Example 2(1) as a datum.** For the `r` coordinate-hyperplane projections of `ℝ^r` with
weights `1/(r-1)`, the bound `D(X ‖ E) ≤ (r-1)² δ(X)` holds and is attained. -/
theorem loomisWhitney_sharp {r : ℕ} (hr : 2 ≤ r) :
    ∃ (A : Fin r → BlockSet r) (c : Fin r → ℝ) (hc : ∀ j, 0 < c j),
      (∀ j, A j = Finset.univ.erase j) ∧ (∀ j, c j = 1 / ((r : ℝ) - 1)) ∧
      (GeometricBrascampLieb (Fin r) (EuclideanSpace ℝ (Fin r))
          (fun j => EuclideanSpace ℝ (A j)) →
        (∀ μ, IsAdm μ → (coordDatum A c hc).klE μ ≤
          ENNReal.ofReal (((r : ℝ) - 1) ^ 2 * (coordDatum A c hc).deficit μ)) ∧
        ∃ X : ℝ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)),
          ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), IsAdm (X t) ∧ 0 < (coordDatum A c hc).deficit (X t) ∧
            (coordDatum A c hc).klE (X t) =
              ENNReal.ofReal (((r : ℝ) - 1) ^ 2 * (coordDatum A c hc).deficit (X t))) := by
  classical
  have hr' : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine ⟨fun j => Finset.univ.erase j, fun _ => 1 / ((r : ℝ) - 1), fun _ => by positivity,
    fun _ => rfl, fun _ => rfl, fun hBL => ?_⟩
  have hinc : ∀ i : Fin r, incident (fun j : Fin r => (Finset.univ.erase j : BlockSet r)) i =
      Finset.univ.erase i := fun i => by
    ext j; simp [incident, eq_comm]
  have hbal : ∀ i : Fin r, ∑ _j ∈ incident (fun j : Fin r => (Finset.univ.erase j : BlockSet r)) i,
      1 / ((r : ℝ) - 1) = 1 := fun i => by
    rw [hinc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hinj : Function.Injective
      (incident (fun j : Fin r => (Finset.univ.erase j : BlockSet r))) := fun i k h => by
    rw [hinc, hinc] at h
    by_contra hne
    have : i ∈ (Finset.univ.erase k : BlockSet r) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← h] at this
    exact (Finset.mem_erase.mp this).1 rfl
  have h := coord_sharp _ _ (fun _ => by positivity) hBL hbal hinj hr
  have hK : commutingConstant (fun j : Fin r => (Finset.univ.erase j : BlockSet r))
      (fun _ => 1 / ((r : ℝ) - 1)) hr = ((r : ℝ) - 1) ^ 2 := commutingConstant_loomisWhitney hr
  rw [hK] at h
  exact h

/-- **Example 2(2) as a datum.** For the blocks `{1,2}, {1,3}, {2,3}, {4}` with weights
`1/2, 1/2, 1/2, 1`, the bound `D(X ‖ E) ≤ 4 δ(X)` holds and is attained. -/
theorem properSubset_sharp :
    ∃ (A : Fin 4 → BlockSet 4) (c : Fin 4 → ℝ) (hc : ∀ j, 0 < c j),
      A = ![{0, 1}, {0, 2}, {1, 2}, {3}] ∧ c = ![1 / 2, 1 / 2, 1 / 2, 1] ∧
      (GeometricBrascampLieb (Fin 4) (EuclideanSpace ℝ (Fin 4))
          (fun j => EuclideanSpace ℝ (A j)) →
        (∀ μ, IsAdm μ → (coordDatum A c hc).klE μ ≤
          ENNReal.ofReal (4 * (coordDatum A c hc).deficit μ)) ∧
        ∃ X : ℝ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4)),
          ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), IsAdm (X t) ∧ 0 < (coordDatum A c hc).deficit (X t) ∧
            (coordDatum A c hc).klE (X t) =
              ENNReal.ofReal (4 * (coordDatum A c hc).deficit (X t))) := by
  let w : Fin 4 → ℚ := ![1 / 2, 1 / 2, 1 / 2, 1]
  have hw : ∀ j, 0 < w j := by decide +kernel
  have hc : ∀ j, (0 : ℝ) < (w j : ℝ) := fun j => by exact_mod_cast hw j
  refine ⟨![{0, 1}, {0, 2}, {1, 2}, {3}], fun j => (w j : ℝ), hc, rfl, ?_, fun hBL => ?_⟩
  · funext j
    fin_cases j <;> simp [w]
  obtain ⟨hbal, hinj, _⟩ := strictProperSubset_data_and_ratios
  have hK : commutingConstant (![{0, 1}, {0, 2}, {1, 2}, {3}] : Fin 4 → BlockSet 4)
      (fun j => (w j : ℝ)) (by decide) = 4 := commutingConstant_strictProperSubset.1
  have h := coord_sharp _ (fun j => (w j : ℝ)) hc hBL hbal hinj (by decide)
  rw [hK] at h
  exact h

run_cmd do
  for result in #[
      -- Lemma 1, Definition 1
      ``IsAdm.map_surjective, ``Datum.deficit_nonneg, ``Datum.stabExp_eq_top,
      -- Proposition 1
      ``Datum.deficit_identity, ``Datum.GLEquiv.deficit_map, ``Datum.GLEquiv.klE_map,
      ``Datum.GLEquiv.l1E_map, ``Datum.GLEquiv.w2E_map_le, ``Datum.GLEquiv.stabExp_kl,
      ``Datum.GLEquiv.stabExp_l1, ``Datum.GLEquiv.stabExp_w2, ``Datum.dep_eq_bot_iff_commute,
      ``Datum.dep_eq_bot_invariant, ``Datum.one_lt_sum_c, ``Datum.IsGeom.map_productLaw,
      ``Datum.IsGeom.blockForm, ``Datum.IsGeom.blockForm_mem_iff, ``Datum.IsGeom.blockForm_limit,
      -- Theorem 1, Example 1
      ``Datum.IsGeom.noncommuting_family, ``Datum.stabExp_kl_eq_zero, ``threeLine_example,
      ``threeLine_not_commute, ``threeLine_strictly_supercritical,
      -- Theorem 2, Example 2
      ``Datum.deficit_eq_zero_of_trivial, ``Datum.stabExp_eq_top_of_trivial,
      ``Datum.stabExp_kl_eq_one, ``Datum.klE_le_Kstar, ``Datum.IsGeom.klE_eq,
      ``Datum.IsGeom.klE_le, ``Datum.IsGeom.Kstar_pos, ``Datum.IsGeom.exists_sharp_family,
      ``commutingConstant_loomisWhitney, ``commutingConstant_strictProperSubset,
      ``strictProperSubset_data_and_ratios, ``coord_sharp, ``loomisWhitney_sharp, ``properSubset_sharp,
      -- Proposition 2
      ``commutingConstant_bounds, ``Datum.IsGeom.Kstar_bounds, ``loomisWhitney_separation,
      ``pair_constant, ``pair_sharp,
      -- Theorem 3
      ``Datum.stabExp_w2_eq_zero, ``Datum.IsGeom.liminf_w2E_noncommuting,
      ``Datum.IsGeom.liminf_w2E_commuting, ``commuting_transport_margin,
      -- Theorem 4, Corollary 1
      ``Datum.IsGeom.l1_sharp_noncommuting, ``Datum.IsGeom.l1_sharp_commuting,
      ``noncomm_l1_constant_gt, ``Datum.stabExp_l1_le_half, ``Datum.IsGeom.l1E_le,
      ``Datum.stabExp_l1_eq_half_of_commuting, ``Datum.IsGeom.hellE_le,
      ``Datum.IsGeom.l1E_le_of_hellinger, ``Datum.IsGeom.stabExp_l1_of_hellinger,
      ``Datum.stabExp_l1_eq_half, ``Datum.exponent_classification,
      -- Discrete Shearer and Han inequalities, comparison of constants
      ``blockTotalCorrelation_le_commutingConstant_deficit, ``commutingConstant_step_sharp,
      ``touchingWeight_gt_one, ``commutingConstant_pos, ``shearer_stability,
      ``shearer_stability_sharp, ``totalCorrelation_contraction, ``han_constant, ``han_stability,
      ``han_stability_sharp, ``han_three, ``pairs_three, ``path_three, ``path_three_sharp,
      ``commutingConstant_le_sum_blockSep, ``full_constant,
      -- Fractional covers (general form of Lemma 1 and Theorem 1)
      ``coverSeparates_iff_injective, ``coverSeparates_iff, ``cover_constant_pos, ``cover_bound,
      ``cover_step_sharp, ``shearer_cover_stability, ``shearer_cover_sharp,
      ``shearer_cover_necessary,
      -- Wasserstein stability under a higher moment
      ``w2Dist_sq_le, ``w2Dist_sq_le_moment, ``Datum.lintegral_margProd_le,
      ``Datum.IsGeom.w2E_sq_le_moment,
      -- One instance of each cited statement
      ``idDatum_geom, ``idDatum_reduction, ``idDatum_valdimarsson, ``idDatum_hellingerStable] do
    for ax in (← Lean.collectAxioms result) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard axiom {ax} used by {result}"

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
