import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.VO4Graph
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.Barriers
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.LieKleinPolarity
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.Subspaces
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.AsymmetricPeeling
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.RudnevLieKlein
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.MainRipTheorem
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.ExplicitFamilies
import Lean

/-!
# Explicit RIP Matrices via Field-Norm Subframes of `VO_4^-(p)` and Structural Barriers

Guarded entry module assembling the full Lean 4 formalization of all theorems and lemmas in
`paper/explicit-rip-matrices-barriers/main.tex`:

- `VO4Graph`: `VO_4^-(p)` strongly regular parameters, pencils, Gram matrix PSD & tight frame.
- `Barriers`: Theorem 3(a) (`barrier_phase_gap`), Theorem 3(b) (`barrier_ambient_cap`),
  Theorem 3(c) (`barrier_clique_ceiling`, `barrier_clique_ceiling_asymptotic`).
- `LieKleinPolarity`: Lie quadric counts (`card_lie_isotropic_nonzero`, `card_lie_tangent_cone`),
  Witt transitivity (`exists_lieOrtho_to_qInf`), Lie–Klein isometry (`lie_klein_isometry`),
  Heisenberg line coplanarity (`heisenbergLine_coplanar_iff`),
  Lemma 2 (`hermitian_null_polarity`).
- `Subspaces`: Field-norm anisotropic cubic (`exists_fieldNormCubic`), `|V'_T| = L p^3`,
  affine line bound `≤ 3L`, Lemma 1(b) (`totally_isotropic_two_bound`),
  Lemma 1(a) (`subspace_three_bound`).
- `AsymmetricPeeling`: Maximal complementary conics (`card_maxCompConic_inter_VPrimeT_le`),
  iterative conic peeling (`conic_peeling_decomp`), bichromatic partition
  (`exists_bichrom_partition`), Lemma 3 (`asymmetric_conic_peeling`).
- `RudnevLieKlein`: Heavy-line pruning (`heavy_line_pruning`), hypergeometric hitting
  (`hypergeom_hitting_card_ge`), Lemma 4 (`rudnev_lie_klein_rich_pencils`).
- `MainRipTheorem`: Dyadic block reduction (`dyadic_block_reduction`), Frobenius & Schur bounds,
  Branch 1 (`branch1_spectral_bound`), Branch 2 (`branch2_spectral_bound`),
  Theorem 1 (`main_decoupled_rip`).
- `ExplicitFamilies`: Submatrix RIP & rational rounding (`rational_rounding_rip_bound`),
  Regimes (a)–(c) (`explicit_family_regime_a`, `explicit_family_regime_b`,
  `explicit_family_regime_c`), existence form of Theorem 2 (`explicit_rational_rip_families`),
  Theorem 2 for the matrices themselves (`explicit_matrices_regime_a/b/c`), assembled below as
  `explicit_matrices_rip`.

Only explicitly cited published theorems (`ZahlThm18`, `ZahlLem32`, `RudnevThm1`,
`BennettPrimeInAP`, bundled in `UniformIncidenceBounds`) are passed as hypothesis structures.
The `run_cmd` guard below certifies that every listed theorem depends ONLY on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

/-- **Theorem 2 for the explicit matrices.** In each regime let `L(p)` be the size of
`T = {0, …, L(p) - 1}`, with any sufficiently small constants `c₁, c₂, c₃ > 0` in `L(p)` and `k(p)`,
and for every `n` let `P n` be the smallest prime `p ≡ 3 (mod 4)` with
`n ≤ p^3 L(p)`. Then the bounds hold for every anisotropic cubic form `N` over `F_p`, every choice
`ι` of `n` distinct columns of `Φ_T`, every real `m × n` matrix `Φ` with the Gram matrix of these
columns, `m = vo_m p = (p - 1)(p^2 + 1)`, and every rational matrix `Φ'` that agrees with `Φ`
entrywise within `1 / (100 m n)` (`IsRoundedSubframe ι Φ Φ'`). Such `N`, `ι`, `Φ`, `Φ'` exist for
every `n`. In particular the bounds hold for the output of any algorithm that computes such a `Φ'`.
The cited theorems of Zahl and Rudnev (`hunif`) and of Bennett et al. (`hben`) are hypotheses. -/
theorem explicit_matrices_rip (hunif : UniformIncidenceBounds) (hben : BennettPrimeInAP) :
    -- (a) fixed distortion
    -- all sufficiently small constants `c₁, c₂ ∈ (0, 1)` are admissible
    (∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₀ → 0 < c₂ → c₂ ≤ c₀ →
      ∃ (P : ℕ → ℕ) (_ : ∀ n, Fact (P n).Prime) (k : ℕ → ℕ) (N₀ : ℕ),
      -- `P n` is the smallest prime `p ≡ 3 (mod 4)` with `n ≤ p^3 L(p)`
      (∀ n, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ p ^ 3 * sliceSizeA c₁ p} (P n)) ∧
      (∀ n, k n = if N₀ ≤ n
        then max 1 (Nat.floor (c₂ * (P n : ℝ) ^ ((5 : ℝ) / 3))) else 1) ∧
      -- the bound for every cubic form, columns, real factor and rational approximation
      (∀ n, 1 ≤ n → 1 ≤ k n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeA c₁ (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k n) ≤ 1 / 2) ∧
      -- such choices exist for every `n`
      (∀ n, Nonempty (AnisotropicCubic (P n)) ∧ ∀ N : AnisotropicCubic (P n),
        Nonempty (Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeA c₁ (P n)))) ∧
        ∀ ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeA c₁ (P n))),
          ∃ Φ Φ', IsRoundedSubframe ι Φ Φ') ∧
      -- `m = vo_m (P n) = o(n)` and the scalings of `n` and `k`
      Filter.Tendsto (fun n => (vo_m (P n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m (P n) : ℝ)) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / Real.logb 2 (2 * (vo_m (P n) : ℝ)) ∧
          c_k * (vo_m (P n) : ℝ) ^ ((5 : ℝ) / 9) ≤ (k n : ℝ)) ∧
    -- (b) vanishing distortion
    (∃ (P : ℕ → ℕ) (_ : ∀ n, Fact (P n).Prime) (k : ℕ → ℕ) (N₀ : ℕ) (δ : ℕ → ℝ),
      -- `P n` is the smallest prime `p ≡ 3 (mod 4)` with `n ≤ p^3 L(p)`
      (∀ n, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ p ^ 3 * sliceSizeB p} (P n)) ∧
      (∀ n, k n = if N₀ ≤ n
        then max 1 (Nat.floor ((P n : ℝ) ^ ((5 : ℝ) / 3) / Real.logb 2 (2 * (P n : ℝ)))) else 1) ∧
      -- the bound for every cubic form, columns, real factor and rational approximation
      (∀ n, 1 ≤ n → 1 ≤ k n ∧ ∀ (N : AnisotropicCubic (P n))
        (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeB (P n))))
        (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
        IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k n) ≤ δ n) ∧
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      -- such choices exist for every `n`
      (∀ n, Nonempty (AnisotropicCubic (P n)) ∧ ∀ N : AnisotropicCubic (P n),
        Nonempty (Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeB (P n)))) ∧
        ∀ ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeB (P n))),
          ∃ Φ Φ', IsRoundedSubframe ι Φ Φ') ∧
      -- `m = vo_m (P n) = o(n)` and the scalings of `n` and `k`
      Filter.Tendsto (fun n => (vo_m (P n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∃ (c_lo c_hi c_k : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
        ∀ n, N₀ ≤ n →
          c_lo * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (vo_m (P n) : ℝ))) ^ 2 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ c_hi * (vo_m (P n) : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 (2 * (vo_m (P n) : ℝ))) ^ 2 ∧
          c_k * (vo_m (P n) : ℝ) ^ ((5 : ℝ) / 9) / Real.logb 2 (2 * (vo_m (P n) : ℝ)) ≤ (k n : ℝ)) ∧
    -- (c) polynomial tradeoff
    (∀ η : ℝ, 0 < η → η < 1 / 3 →
      -- all sufficiently small constants `c₃ ∈ (0, 1)` are admissible
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c₃ : ℝ, 0 < c₃ → c₃ ≤ c₀ →
        ∃ (P : ℕ → ℕ) (_ : ∀ n, Fact (P n).Prime) (k : ℕ → ℕ) (N₀ : ℕ),
        -- `P n` is the smallest prime `p ≡ 3 (mod 4)` with `n ≤ p^3 L(p)`
        (∀ n, IsLeast {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ n ≤ p ^ 3 * sliceSizeC η p} (P n)) ∧
        (∀ n, k n = if N₀ ≤ n
          then max 1 (Nat.floor (c₃ * (P n : ℝ) ^ (max (2 - 3 * η) ((5 : ℝ) / 3)))) else 1) ∧
        -- the bound for every cubic form, columns, real factor and rational approximation
        (∀ n, 1 ≤ n → 1 ≤ k n ∧ ∀ (N : AnisotropicCubic (P n))
          (ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeC η (P n))))
          (Φ : Matrix (Fin (vo_m (P n))) (Fin n) ℝ) (Φ' : Matrix (Fin (vo_m (P n))) (Fin n) ℚ),
          IsRoundedSubframe ι Φ Φ' → matRipConstant (Φ'.map Rat.cast) (k n) ≤ 1 / 2) ∧
        -- such choices exist for every `n`
        (∀ n, Nonempty (AnisotropicCubic (P n)) ∧ ∀ N : AnisotropicCubic (P n),
          Nonempty (Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeC η (P n)))) ∧
          ∀ ι : Fin n ↪ VPrimeT N (stdSlice (P n) (sliceSizeC η (P n))),
            ∃ Φ Φ', IsRoundedSubframe ι Φ Φ') ∧
        -- `m = vo_m (P n) = o(n)` and the scalings of `n` and `k`
        Filter.Tendsto (fun n => (vo_m (P n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
        ∃ (c_lo c_hi c_k : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_k ∧
          ∀ n, N₀ ≤ n →
            c_lo * (vo_m (P n) : ℝ) ^ (1 + η) ≤ (n : ℝ) ∧
            (n : ℝ) ≤ c_hi * (vo_m (P n) : ℝ) ^ (1 + η) ∧
            c_k * (vo_m (P n) : ℝ) ^ (max ((2 : ℝ) / 3 - η) ((5 : ℝ) / 9)) ≤ (k n : ℝ)) :=
  ⟨explicit_matrices_regime_a hunif hben, explicit_matrices_regime_b hunif hben,
   fun _ h0 h13 => explicit_matrices_regime_c hunif hben h0 h13⟩

open Lean in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    -- VO4Graph
    ``card_pencil,
    ``pencil_is_clique,
    ``exists_unique_pencil_of_adj,
    ``srg_degree,
    ``srg_lambda,
    ``srg_mu,
    ``voGramMat_sq,
    ``voGramMat_posSemidef,
    ``exists_vo_frame,
    -- Barriers (Theorem 3)
    ``barrier_phase_gap,
    ``barrier_ambient_cap,
    ``barrier_clique_ceiling,
    ``barrier_clique_ceiling_asymptotic,
    -- LieKleinPolarity (Lemma 2 & Lie-Klein geometry)
    ``exists_lieOrtho_to_qInf,
    ``card_lie_isotropic_nonzero,
    ``card_lie_tangent_cone,
    ``lie_klein_isometry,
    ``heisenbergLine_coplanar_iff,
    ``hermitian_null_polarity,
    -- Subspaces (Lemma 1)
    ``exists_fieldNormCubic,
    ``card_VPrimeT,
    ``card_affine_line_inter_VPrimeT_le,
    ``witt_index_two_mem,
    ``totally_isotropic_two_bound,
    ``subspace_three_bound,
    -- AsymmetricPeeling (Lemma 3)
    ``maxCompConic_sub_orth_three_space,
    ``card_maxCompConic_inter_VPrimeT_le,
    ``card_neighbors_in_maxCompConic_le_two,
    ``conic_peeling_decomp,
    ``exists_bichrom_partition,
    ``card_parallel_pencils_meeting_le,
    ``sum_ge3_pencil_occupancies_le,
    ``asymmetric_conic_peeling,
    -- RudnevLieKlein (Lemma 4)
    ``polarPlaneFinset_isAffinePlane,
    ``polarPlaneFinset_inj,
    ``pluckerOfLine_heisenberg,
    ``L_form_Fp2_phiInv_plucker_zero,
    ``finite_pencil_point,
    ``card_parallel_rich_pencils_le,
    ``heavy_line_pruning,
    ``hypergeom_hitting_card_ge,
    ``qEmbed_lieAffChart,
    ``card_maxCompConic_inter_lieImage_le,
    ``nonreal_two_roots_in_V,
    ``rudnev_lie_klein_rich_pencils,
    -- MainRipTheorem (Theorem 1)
    ``quadForm_le_frobenius,
    ``quadForm_le_schur,
    ``dyadic_block_reduction,
    ``sum_rP_sq_zahl,
    ``branch1_spectral_bound,
    ``branch2_pencil_moments,
    ``f_main_le_k35_add_L,
    ``branch2_spectral_bound,
    ``main_decoupled_rip,
    -- ExplicitFamilies (Theorem 2)
    ``ripConstant_submatrix_le,
    ``exists_rational_approx,
    ``rational_rounding_rip_bound,
    ``exists_indexed_prime,
    ``explicit_family_regime_a,
    ``explicit_family_regime_b,
    ``explicit_family_regime_c,
    ``explicit_rational_rip_families,
    ``matRipConstant_le_of_gram,
    ``exists_anisotropicCubic_eval_eq_norm,
    ``exists_isRoundedSubframe,
    ``isRoundedSubframe_rip_bound,
    ``exists_least_index_prime,
    ``exists_least_index_prime_bounds,
    ``explicit_matrices_regime_a,
    ``explicit_matrices_regime_b,
    ``explicit_matrices_regime_c,
    ``explicit_matrices_rip
  ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError s!"Declaration {decl} uses disallowed axioms: {extra.toList}"

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers
