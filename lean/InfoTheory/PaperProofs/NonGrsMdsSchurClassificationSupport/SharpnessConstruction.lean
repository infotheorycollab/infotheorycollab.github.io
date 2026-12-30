import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.TwistedCubicExtension
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SecantRestriction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Theorem 6: Uniform Sharpness of `n ≥ (q + 7) / 2` at Every Dimension `k ≥ 4` (Unconditional)

For every integer `k ≥ 4` (written `k = d + 1` with `d ≥ 3`) and every odd finite field `F` of
cardinality `q ≥ 4k + 1`, constructs an explicit `[(q + 5) / 2, k]_q` linear code `C` (an arc
`S = T ∪ {Q₁, Q₂}` in `PG(k - 1, F)`) and proves unconditionally:
1. `|S| = (q + 5) / 2`.
2. `IsArc F S` (the MDS property: every `k` columns are linearly independent over `F`).
3. Over `K = F[√δ]`, an explicit projective coordinate change `Φ` maps `S` onto a curve-plus-chord
   sample of `rationalNormalCone d ∪ endpointChordCone d`, giving `h(C) = 2k` (`finrank = 2d + 2`)
   and quadratic hull `V(I_2(C)) = R_{k-1} ∪ ℓ` (via `SecantRestriction` and `QuadricHull`).
4. `C` is non-GRS (via `generatedCode_ne_of_schur_rank`).
-/

open Polynomial
open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

/-! ### Existence of a Nonsquare in an Odd Finite Field and Squares in `NormOne` -/

/-- Every finite field of odd cardinality has a nonsquare element. -/
theorem exists_nonsquare_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ∃ δ : F, ¬ IsSquare δ := by
  have h2 := two_ne_zero_of_odd_card hodd
  have hnot_inj : ¬ Function.Injective (fun x : Fˣ => x ^ 2) := by
    intro hinj
    have h1 : (1 : Fˣ) ^ 2 = (-1 : Fˣ) ^ 2 := by simp
    have heq := hinj h1
    have hval : (1 : F) = -1 := congrArg Units.val heq
    have : (2 : F) = 0 := by
      have : (1 : F) + 1 = 0 := by linear_combination hval
      rwa [one_add_one_eq_two] at this
    exact h2 this
  have hnot_surj : ¬ Function.Surjective (fun x : Fˣ => x ^ 2) := fun hsurj =>
    hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  refine ⟨(u : F), ?_⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; simp at hr
  apply hu (Units.mk0 r hr0)
  apply Units.ext
  simpa [sq] using hr.symm

/-- In `QuadExt.NormOne F δ` (odd char, `δ` nonsquare), the subgroup of squares has size
`(q + 1) / 2` and its complement has size `(q + 1) / 2`. -/
theorem normOne_squares_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {δ : F} (hns : ¬ IsSquare δ) (hodd : Odd (Fintype.card F)) :
    let U := QuadExt.NormOne F δ
    let sqSet : Finset U := Finset.univ.image (fun u : U => u * u)
    sqSet.card = (Fintype.card F + 1) / 2 ∧
    (Finset.univ \ sqSet).card = (Fintype.card F + 1) / 2 := by
  classical
  have h2 := two_ne_zero_of_odd_card hodd
  let : Field (QuadExt F δ) := QuadExt.fieldInst hns
  intro U sqSet
  have hcardU : Fintype.card U = Fintype.card F + 1 := QuadExt.NormOne.card_eq hns h2
  -- The squaring map u ↦ u * u is exact 2-to-1 on U: fibers are {u, -u} with -u ≠ u!
  have hneg_mem : ∀ u : U, (-u.1).norm = 1 := fun u => by
    have := u.2; simp only [QuadExt.norm, QuadExt.neg_re, QuadExt.neg_im, neg_sq]; exact this
  have hfiber : ∀ v ∈ sqSet, (Finset.univ.filter (fun u : U => u * u = v)).card = 2 := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    let nu : U := ⟨-u.1, hneg_mem u⟩
    have hne : u ≠ nu := by
      intro h
      have h1 : u.1 = -u.1 := congrArg Subtype.val h
      have h2' : (2 : QuadExt F δ) * u.1 = 0 := by rw [two_mul]; linear_combination h1
      have h2K : (2 : QuadExt F δ) ≠ 0 := by
        intro hz
        have hre := congrArg QuadExt.re hz
        have : (2 : F) = 0 := by
          have : ((1 : QuadExt F δ) + 1).re = (2 : QuadExt F δ).re := by rw [one_add_one_eq_two]
          rw [hz] at this; simp at this; rwa [one_add_one_eq_two] at this
        exact h2 this
      have hu0 : u.1 = 0 := (mul_eq_zero.mp h2').resolve_left h2K
      have hnorm := u.2; rw [hu0] at hnorm; simp [QuadExt.norm] at hnorm
    have hfilt : Finset.univ.filter (fun w : U => w * w = u * u) = {u, nu} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hw
        have hval : w.1 ^ 2 = u.1 ^ 2 := by
          rw [sq, sq]; exact congrArg Subtype.val hw
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hval with h1 | h2'
        · left; exact Subtype.ext h1
        · right; exact Subtype.ext h2'
      · rintro (rfl | rfl)
        · rfl
        · apply Subtype.ext; change (-u.1) * (-u.1) = u.1 * u.1; ring
    rw [hfilt, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun u : U => u * u)
    (s := Finset.univ) (t := sqSet) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have h2sq : Fintype.card U = 2 * sqSet.card := by
    rw [← Finset.card_univ, hsum]
    have : ∑ v ∈ sqSet, (Finset.univ.filter (fun u : U => u * u = v)).card = ∑ _ ∈ sqSet, 2 :=
      Finset.sum_congr rfl hfiber
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq_card : sqSet.card = (Fintype.card F + 1) / 2 := by omega
  have hcompl_card : (Finset.univ \ sqSet).card = (Fintype.card F + 1) / 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardU, hsq_card]
    obtain ⟨m, hm⟩ := hodd
    omega
  exact ⟨hsq_card, hcompl_card⟩

/-! ### Nonzero Hyperplane Functional from Linear Dependence -/

/-- If a finite set `U` of `d + 1` vectors in `F^{d+1}` is not `F`-linearly independent,
there exists a nonzero vector `w : Fin (d + 1) → F` orthogonal to every `u ∈ U`. -/
theorem exists_nonzero_orthogonal_of_not_li {F : Type*} [Field F] {d : ℕ}
    {U : Finset (Fin (d + 1) → F)} (hcard : U.card = d + 1)
    (hnot : ¬ LinearIndependent F (fun x : U => (x : Fin (d + 1) → F))) :
    ∃ w : Fin (d + 1) → F, w ≠ 0 ∧ ∀ u ∈ U, ∑ i : Fin (d + 1), w i * u i = 0 := by
  let S : Submodule F (Fin (d + 1) → F) := Submodule.span F (U : Set (Fin (d + 1) → F))
  have hS_lt : S ≠ ⊤ := by
    intro htop
    apply hnot
    have hgen : Submodule.span F (Set.range (fun x : U => (x : Fin (d + 1) → F))) = ⊤ := by
      convert htop using 2; ext v; simp
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hgen.ge (by
      rw [Fintype.card_coe, hcard, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hS_lt)
  refine ⟨fun i => φ (Pi.single i 1), ?_, ?_⟩
  · intro hw0
    apply hφ_ne
    apply LinearMap.ext; intro v
    have hv : v = ∑ i : Fin (d + 1), v i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hwi : φ (Pi.single i 1) = 0 := congrFun hw0 i
    rw [hwi, mul_zero]
  · intro u hu
    have huS : u ∈ S := Submodule.subset_span hu
    have hφu : φ u = 0 := LinearMap.mem_ker.mp (hφ_ker huS)
    have hu_exp : u = ∑ i : Fin (d + 1), u i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hval : φ u = ∑ i : Fin (d + 1), φ (Pi.single i 1) * u i := by
      conv_lhs => rw [hu_exp]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hval, hφu]

/-- To prove `IsArc F S` when `d + 1 ≤ S.card`, it suffices to prove linear independence for
subsets of exact size `d + 1`. -/
theorem isArc_of_card_eq {F : Type*} [Field F] {d : ℕ} {S : Finset (Fin (d + 1) → F)}
    (hScard : d + 1 ≤ S.card)
    (hfull : ∀ U : Finset (Fin (d + 1) → F), U ⊆ S → U.card = d + 1 →
      LinearIndependent F (fun x : U => (x : Fin (d + 1) → F))) :
    IsArc F S := by
  intro V hVS hVcard
  obtain ⟨U, hVU, hUS, hUcard⟩ := Finset.exists_subsuperset_card_eq hVS hVcard hScard
  have hliU := hfull U hUS hUcard
  exact hliU.comp (fun x : V => ⟨x.1, hVU x.2⟩) (fun x y h => Subtype.ext (congrArg (fun z : U => z.1) h))

/-! ### Projective Coordinate Change Mapping `{z, -z}` to `{0, ∞}` over `K = F[√δ]` -/

/-- The `(d + 1) × (d + 1)` change-of-coordinates matrix `M` over `K` mapping `c_d(t)` to
`(t + z)^d • c_d((t - z)/(t + z))`, `c_d(z)` to `(2z)^d • e_0`, and `c_d(-z)` to `(-2z)^d • e_d`. -/
noncomputable def mobiusCoordLinearMap {K : Type*} [Field K] (d : ℕ) (z : K) :
    (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1) → K) where
  toFun v j := ∑ i : Fin (d + 1),
    (((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ))).coeff (i : ℕ)) * v i
  map_add' u v := by
    funext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

private theorem poly_eval_eq_sum_fin {K : Type*} [Field K] (d : ℕ) (P : K[X])
    (hdeg : P.natDegree ≤ d) (t : K) :
    ∑ i : Fin (d + 1), P.coeff (i : ℕ) * t ^ (i : ℕ) = P.eval t := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]

private theorem mobius_poly_deg {K : Type*} [Field K] (d : ℕ) (z : K) (j : Fin (d + 1)) :
    ((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ))).natDegree ≤ d := by
  calc ((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ))).natDegree
      ≤ ((X - C z) ^ (j : ℕ)).natDegree + ((X + C z) ^ (d - (j : ℕ))).natDegree := natDegree_mul_le
    _ ≤ (j : ℕ) * (X - C z).natDegree + (d - (j : ℕ)) * (X + C z).natDegree :=
        add_le_add (natDegree_pow_le) (natDegree_pow_le)
    _ ≤ (j : ℕ) * 1 + (d - (j : ℕ)) * 1 := by
        gcongr
        · exact (natDegree_sub_le _ _).trans (by simp)
        · exact (natDegree_add_le _ _).trans (by simp)
    _ = d := by have := j.isLt; omega

/-- Action of `mobiusCoordLinearMap d z` on affine curve points `t ↦ t^i`. -/
theorem mobiusCoord_apply_curve {K : Type*} [Field K] (d : ℕ) (z t : K) (j : Fin (d + 1)) :
    mobiusCoordLinearMap d z (fun i : Fin (d + 1) => t ^ (i : ℕ)) j =
      (t - z) ^ (j : ℕ) * (t + z) ^ (d - (j : ℕ)) := by
  simp only [mobiusCoordLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [poly_eval_eq_sum_fin d _ (mobius_poly_deg d z j) t]
  simp [eval_mul, eval_pow, eval_sub, eval_add]

/-- Action of `mobiusCoordLinearMap d z` on the infinity point `e_d`. -/
theorem mobiusCoord_apply_inf {K : Type*} [Field K] (d : ℕ) (z : K) (j : Fin (d + 1)) :
    mobiusCoordLinearMap d z (rncPoint K (d + 1) none) j = 1 := by
  simp only [mobiusCoordLinearMap, LinearMap.coe_mk, AddHom.coe_mk, rncPoint]
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp only [Fin.val_last, ite_true, mul_one]
    have hmonic : ((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ))).Monic :=
      (monic_X_sub_C z).pow _ |>.mul ((monic_X_add_C z).pow _)
    have hdeg : ((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ))).natDegree = d := by
      have h1 : ((X - C z) ^ (j : ℕ)).Monic := (monic_X_sub_C z).pow _
      have h2 : ((X + C z) ^ (d - (j : ℕ))).Monic := (monic_X_add_C z).pow _
      rw [h1.natDegree_mul h2, (monic_X_sub_C z).natDegree_pow, (monic_X_add_C z).natDegree_pow,
        natDegree_X_sub_C, natDegree_X_add_C]
      have := j.isLt; omega
    have hlead := hmonic.leadingCoeff
    rw [leadingCoeff, hdeg] at hlead
    exact hlead
  · intro i _ hi
    rw [ite_eq_right (fun h => hi (Fin.ext (by simp; omega))), mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `mobiusCoordLinearMap d z` is bijective whenever `2 * z ≠ 0`. -/
theorem mobiusCoord_bijective {K : Type*} [Field K] (d : ℕ) {z : K} (h2z : 2 * z ≠ 0) :
    Function.Bijective (mobiusCoordLinearMap d z) := by
  -- Show the transpose is injective: ∑_j w_j (X - z)^j (X + z)^(d - j) = 0 → w = 0.
  -- Equivalently, show mobiusCoordLinearMap d z is surjective via linear independence of rows,
  -- or directly show (mobiusCoordLinearMap d z).dualMap is injective!
  have hrow_li : ∀ w : Fin (d + 1) → K,
      (∑ j : Fin (d + 1), C (w j) * ((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ)))) = 0 →
      w = 0 := by
    intro w hw
    have hstep : ∀ m : ℕ, m ≤ d + 1 → ∀ j : Fin (d + 1), (j : ℕ) < m → w j = 0 := by
      intro m
      induction m with
      | zero => intro _ j hj; omega
      | succ m ih =>
        intro hm j hj
        by_cases hlt : (j : ℕ) < m
        · exact ih (by omega) j hlt
        · have hj_eq : (j : ℕ) = m := by omega
          -- Since w k = 0 for k < m, factor out (X - C z)^m from the sum!
          have hfact : (X - C z) ^ m *
              (∑ k : Fin (d + 1), if m ≤ (k : ℕ) then
                C (w k) * ((X - C z) ^ ((k : ℕ) - m) * (X + C z) ^ (d - (k : ℕ))) else 0) = 0 := by
            trans (∑ k : Fin (d + 1), C (w k) * ((X - C z) ^ (k : ℕ) * (X + C z) ^ (d - (k : ℕ))))
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              by_cases hk : m ≤ (k : ℕ)
              · rw [ite_eq_left hk]
                have hpow : (X - C z) ^ (k : ℕ) = (X - C z) ^ m * (X - C z) ^ ((k : ℕ) - m) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow]; ring
              · rw [ite_eq_right hk, mul_zero, ih (by omega) k (by omega), map_zero, zero_mul]
            · exact hw
          have hnz : (X - C z) ^ m ≠ 0 := pow_ne_zero m (X_sub_C_ne_zero z)
          have hrem : (∑ k : Fin (d + 1), if m ≤ (k : ℕ) then
              C (w k) * ((X - C z) ^ ((k : ℕ) - m) * (X + C z) ^ (d - (k : ℕ))) else 0) = 0 :=
            (mul_eq_zero.mp hfact).resolve_left hnz
          have heval := congrArg (eval z) hrem
          rw [eval_zero, eval_finsetSum] at heval
          rw [Finset.sum_eq_single j] at heval
          · simp only [hj_eq, le_refl, ite_true, Nat.sub_self, pow_zero, one_mul,
              eval_mul, eval_C, eval_pow, eval_add, eval_X] at heval
            have hz2 : z + z ≠ 0 := by rwa [← two_mul]
            exact (mul_eq_zero.mp heval).resolve_right (pow_ne_zero _ hz2)
          · intro k _ hkj
            by_cases hk : m ≤ (k : ℕ)
            · rw [ite_eq_left hk]
              have hpos : 0 < (k : ℕ) - m := by
                have : (k : ℕ) ≠ (j : ℕ) := fun h => hkj (Fin.ext h)
                omega
              simp [eval_mul, eval_pow, eval_sub, zero_pow (Nat.ne_of_gt hpos)]
            · rw [ite_eq_right hk, eval_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
    funext j
    exact hstep (d + 1) le_rfl j j.isLt
  -- From hrow_li, the linear map is surjective (its range is ⊤, otherwise a nonzero w vanishes on range)!
  have hsurj : Function.Surjective (mobiusCoordLinearMap d z) := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let w : Fin (d + 1) → K := fun j => φ (Pi.single j 1)
    have hw_zero : w = 0 := by
      apply hrow_li w
      ext n
      rw [coeff_zero, finsetSum_coeff]
      by_cases hn : n ≤ d
      · let i : Fin (d + 1) := ⟨n, by omega⟩
        have hmem : mobiusCoordLinearMap d z (Pi.single i 1) ∈ (mobiusCoordLinearMap d z).range :=
          LinearMap.mem_range_self _ _
        have h0 : φ (mobiusCoordLinearMap d z (Pi.single i 1)) = 0 :=
          LinearMap.mem_ker.mp (hφ_ker hmem)
        have hexp : mobiusCoordLinearMap d z (Pi.single i 1) =
            ∑ j : Fin (d + 1),
              (((X - C z) ^ (j : ℕ) * (X + C z) ^ (d - (j : ℕ))).coeff n) • Pi.single j (1 : K) := by
          ext j
          simp only [mobiusCoordLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [Finset.sum_ite_eq]
          simp [i]
        rw [hexp, map_sum] at h0
        simp only [map_smul, smul_eq_mul] at h0
        rw [← h0]
        apply Finset.sum_congr rfl
        intro j _
        simp only [coeff_C_mul, w]
        ring
      · apply Finset.sum_eq_zero
        intro j _
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (mobius_poly_deg d z j) (by omega)),
          mul_zero]
    apply hφ_ne
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin (d + 1), v j • Pi.single j (1 : K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    have h0 : w j = 0 := congrFun hw_zero j
    dsimp [w] at h0; rw [h0, mul_zero]
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- A bijective linear map `Φ : (Fin k → K) → (Fin k → K)` preserves `finrank` of
`quadraticEvaluation`. -/
theorem quadraticEvaluation_rank_comp_equiv {K : Type*} [Field K] {k : ℕ} {ι : Type*}
    (Φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) (v : ι → Fin k → K) :
    Module.finrank K (quadraticEvaluation (fun i => Φ (v i))).range =
      Module.finrank K (quadraticEvaluation v).range := by
  -- Every quadric Q composed with Φ is again a quadric Q' (by bilinear expansion),
  -- giving an isomorphism of evaluation ranges (in fact the SAME submodule of `ι → K`!).
  have hrange : (quadraticEvaluation (fun i => Φ (v i))).range = (quadraticEvaluation v).range := by
    rw [quadraticEvaluation_range_eq_schurSquare, quadraticEvaluation_range_eq_schurSquare]
    congr 1 <;> {
      -- Show generatedCode (Φ ∘ v) = generatedCode v
      apply le_antisymm
      · rw [generatedCode, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        -- (Φ (v i)) j = ∑ m, (Φ (Pi.single m 1) j) * v i m
        have hexp : (fun i => Φ (v i) j) =
            ∑ m : Fin k, (Φ (Pi.single m 1) j) • (fun i => v i m) := by
          funext i
          have hvi : v i = ∑ m : Fin k, v i m • Pi.single m (1 : K) := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hvi, map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl; intro m _; ring
        dsimp only; rw [hexp]
        exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      · rw [generatedCode, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hexp : (fun i => v i j) =
            ∑ m : Fin k, (Φ.symm (Pi.single m 1) j) • (fun i => Φ (v i) m) := by
          funext i
          have hvi : Φ (v i) = ∑ m : Fin k, Φ (v i) m • Pi.single m (1 : K) := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          have hback := congrArg Φ.symm hvi
          simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul] at hback
          conv_lhs => rw [hback]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl; intro m _; ring
        dsimp only; rw [hexp]
        exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    }
  rw [hrange]

/-! ### Theorem 6: Uniform Sharpness Construction at Every `k ≥ 4` -/

/-- **Theorem 6 (Uniform Sharpness at Every `k ≥ 4`; Unconditional).**
For every `d ≥ 3` (`k = d + 1 ≥ 4`) and every odd finite field `F` of cardinality `q ≥ 4(d + 1) + 1`,
there exists an explicit `[(q + 5) / 2, d + 1]_q` MDS code (`IsArc F S` with `|S| = (q + 5) / 2`)
such that:
- over the quadratic extension `K = QuadExt F δ`, an explicit coordinate change maps `S` into
  `rationalNormalCone d ∪ endpointChordCone d` with exact quadratic hull
  `rationalNormalCone d ∪ endpointChordCone d` and Schur-square dimension `2d + 2 = 2k`;
- hence `h(C) = 2k` (non-GRS) and its quadratic hull is `R_{k-1} ∪ ℓ`, not an elliptic curve. -/
theorem uniform_sharpness_all_k {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 3 ≤ d) (hodd : Odd (Fintype.card F))
    (hq : 4 * (d + 1) + 1 ≤ Fintype.card F) :
    ∃ (δ : F) (hns : ¬ IsSquare δ) (S : Finset (Fin (d + 1) → F)),
      S.card = (Fintype.card F + 5) / 2 ∧
      IsArc F S ∧
      (∃ (T : Finset (Option F)) (Q₁ Q₂ : Fin (d + 1) → F),
        S = T.image (rncPoint F (d + 1)) ∪ {Q₁, Q₂} ∧ T.card = (Fintype.card F + 1) / 2 ∧
        Q₁ ∉ rationalNormalCone d ∧ Q₂ ∉ rationalNormalCone d ∧ Q₁ ≠ Q₂) ∧
      letI : Field (QuadExt F δ) := QuadExt.fieldInst hns
      ∃ (Φ : (Fin (d + 1) → QuadExt F δ) ≃ₗ[QuadExt F δ] (Fin (d + 1) → QuadExt F δ)),
        Module.finrank (QuadExt F δ)
          (quadraticEvaluation (fun x : S => fun i => QuadExt.ofF (δ := δ) (x.1 i))).range =
            2 * d + 2 ∧
        quadraticHull (Set.range (fun x : S => Φ (fun i => QuadExt.ofF (δ := δ) (x.1 i)))) =
          rationalNormalCone d ∪ endpointChordCone d := by
  classical
  have h2 := two_ne_zero_of_odd_card hodd
  obtain ⟨δ, hns⟩ := exists_nonsquare_of_odd_card hodd
  letI : Field (QuadExt F δ) := QuadExt.fieldInst hns
  let z : QuadExt F δ := ⟨0, 1⟩
  have hzim : z.im ≠ 0 := one_ne_zero
  have hz_conj : z.conj = -z := by ext <;> simp [z, QuadExt.conj]
  have h2z : 2 * z ≠ 0 := by
    intro h
    have him := congrArg QuadExt.im h
    have : (2 : F) = 0 := by
      have : (2 * z).im = (1 + 1 : F) * 1 := by
        rw [two_mul]; simp [z]
      rw [him, mul_one, one_add_one_eq_two] at this
      exact this.symm
    exact h2 this
  let U := QuadExt.NormOne F δ
  let sqSet : Finset U := Finset.univ.image (fun u : U => u * u)
  obtain ⟨hsq_card, hcompl_card⟩ := normOne_squares_card hns hodd
  have hcompl_ge2 : 2 ≤ (Finset.univ \ sqSet).card := by
    change (Finset.univ \ sqSet).card = (Fintype.card F + 1) / 2 at hcompl_card; omega
  obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ sqSet).card)
  have hu₁_nsq : u₁ ∉ sqSet := (Finset.mem_sdiff.mp hu₁_mem).2
  have hu₂_nsq : u₂ ∉ sqSet := (Finset.mem_sdiff.mp hu₂_mem).2
  let e : Option F ≃ U := QuadExt.NormOne.mobiusEquiv hns h2 z hzim
  let T : Finset (Option F) := Finset.univ.filter (fun x => e x ∈ sqSet)
  have hTcard : T.card = (Fintype.card F + 1) / 2 := by
    have hbij : T = sqSet.image e.symm := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨u, hu, rfl⟩; simpa using hu
    rw [hbij, Finset.card_image_of_injective _ e.symm.injective, hsq_card]
  -- Construct F-rational representatives Q₁, Q₂ on the conjugate chord ⟨c(z), c(-z)⟩
  let scale : U → QuadExt F δ := fun u => if u.1 = -1 then 1 else z * (1 + u.1.conj)
  have hscale_ne : ∀ u : U, scale u ≠ 0 := by
    intro u
    dsimp [scale]
    by_cases hu : u.1 = -1
    · rw [ite_eq_left hu]; exact one_ne_zero
    · rw [ite_eq_right hu]
      apply mul_ne_zero (fun h => one_ne_zero (congrArg QuadExt.im h))
      intro h1
      have h2' : u.1.conj = -1 := by linear_combination h1
      have h3 := congrArg QuadExt.conj h2'
      simp [QuadExt.conj_conj, QuadExt.conj_neg] at h3
      exact hu h3
  have hscale_conj : ∀ u : U, (scale u).conj = -u.1 * scale u := by
    intro u
    dsimp [scale]
    by_cases hu : u.1 = -1
    · rw [ite_eq_left hu, hu]; simp
    · rw [ite_eq_right hu, QuadExt.conj_mul, hz_conj, QuadExt.conj_add, QuadExt.conj_one,
        QuadExt.conj_conj]
      have huc : u.1 * u.1.conj = 1 := by rw [QuadExt.mul_conj, u.2]; rfl
      calc -z * (1 + u.1) = -z * (u.1 * u.1.conj + u.1) := by rw [huc]
        _ = -u.1 * (z * (1 + u.1.conj)) := by ring
  let vecK : U → Fin (d + 1) → QuadExt F δ := fun u i =>
    scale u * (z ^ (i : ℕ) - u.1 * (-z) ^ (i : ℕ))
  have hvecK_real : ∀ u : U, ∀ i : Fin (d + 1), (vecK u i).im = 0 := by
    intro u i
    have hconj : (vecK u i).conj = vecK u i := by
      dsimp [vecK]
      rw [QuadExt.conj_mul, hscale_conj u, QuadExt.conj_sub, QuadExt.conj_pow,
        QuadExt.conj_mul, QuadExt.conj_pow, hz_conj, QuadExt.conj_neg, hz_conj, neg_neg]
      have huc : u.1 * u.1.conj = 1 := by rw [QuadExt.mul_conj, u.2]; rfl
      calc -u.1 * scale u * ((-z) ^ (i : ℕ) - u.1.conj * z ^ (i : ℕ))
          = scale u * (u.1 * u.1.conj * z ^ (i : ℕ) - u.1 * (-z) ^ (i : ℕ)) := by ring
        _ = scale u * (z ^ (i : ℕ) - u.1 * (-z) ^ (i : ℕ)) := by rw [huc, one_mul]
    have him := congrArg QuadExt.im hconj
    simp only [QuadExt.conj] at him
    have : (2 : F) * (vecK u i).im = 0 := by rw [two_mul]; linear_combination -him
    exact (mul_eq_zero.mp this).resolve_left h2
  let Q₁ : Fin (d + 1) → F := fun i => (vecK u₁ i).re
  let Q₂ : Fin (d + 1) → F := fun i => (vecK u₂ i).re
  have hQ₁_ofF : ∀ i, QuadExt.ofF (δ := δ) (Q₁ i) = vecK u₁ i := fun i => by
    ext
    · rfl
    · exact (hvecK_real u₁ i).symm
  have hQ₂_ofF : ∀ i, QuadExt.ofF (δ := δ) (Q₂ i) = vecK u₂ i := fun i => by
    ext
    · rfl
    · exact (hvecK_real u₂ i).symm
  -- Q₁, Q₂ are not on rationalNormalCone d, and Q₁ ≠ Q₂
  have hQ_not_cone : ∀ u : U, (fun i => (vecK u i).re) ∉ rationalNormalCone d := by
    intro u hcone
    -- Check 2x2 minor v_0 * v_2 - v_1^2 over K: equals -(scale u)^2 * u * (2z)^2 ≠ 0!
    have hminor : vecK u ⟨0, by omega⟩ * vecK u ⟨2, by omega⟩ -
        vecK u ⟨1, by omega⟩ * vecK u ⟨1, by omega⟩ =
        -(scale u) ^ 2 * u.1 * (2 * z) ^ 2 := by
      simp only [vecK]; ring
    have hminor0 : vecK u ⟨0, by omega⟩ * vecK u ⟨2, by omega⟩ -
        vecK u ⟨1, by omega⟩ * vecK u ⟨1, by omega⟩ = 0 := by
      have hof : ∀ i, vecK u i = QuadExt.ofF (vecK u i).re := fun i => by
        ext; rfl; exact hvecK_real u i
      rw [hof ⟨0, by omega⟩, hof ⟨2, by omega⟩, hof ⟨1, by omega⟩]
      rcases hcone with ⟨a, t, ha⟩ | hinf
      · dsimp only at ha
        rw [ha ⟨0, by omega⟩, ha ⟨2, by omega⟩, ha ⟨1, by omega⟩]
        simp only [QuadExt.ofF_mul, QuadExt.ofF_pow]
        ring
      · dsimp only at hinf
        rw [hinf ⟨0, by omega⟩ (by dsimp; omega), hinf ⟨1, by omega⟩ (by dsimp; omega)]
        simp
    rw [hminor] at hminor0
    have hu0 : u.1 ≠ 0 := fun h => by
      have := u.2; rw [h] at this; simp [QuadExt.norm] at this
    have hnz : -(scale u) ^ 2 * u.1 * (2 * z) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hscale_ne u))) hu0)
        (pow_ne_zero 2 h2z)
    exact hnz hminor0
  have hQ12 : Q₁ ≠ Q₂ := by
    intro heq
    have h0 : vecK u₁ ⟨0, by omega⟩ = vecK u₂ ⟨0, by omega⟩ := by
      rw [← hQ₁_ofF, ← hQ₂_ofF, heq]
    have h1 : vecK u₁ ⟨1, by omega⟩ = vecK u₂ ⟨1, by omega⟩ := by
      rw [← hQ₁_ofF, ← hQ₂_ofF, heq]
    simp only [vecK, pow_zero, mul_one, pow_one, mul_neg] at h0 h1
    -- From s₁(1 - u₁) = s₂(1 - u₂) and s₁(1 + u₁)z = s₂(1 + u₂)z, cross-multiply to get u₁ = u₂!
    have hcross : scale u₁ * scale u₂ * (2 * z) * (u₁.1 - u₂.1) = 0 := by
      have h1' : scale u₁ * (z + u₁.1 * z) = scale u₂ * (z + u₂.1 * z) := by
        linear_combination h1
      calc scale u₁ * scale u₂ * (2 * z) * (u₁.1 - u₂.1)
          = (scale u₁ * (z + u₁.1 * z)) * (scale u₂ * (1 - u₂.1)) -
            (scale u₂ * (z + u₂.1 * z)) * (scale u₁ * (1 - u₁.1)) := by ring
        _ = 0 := by rw [h0, h1', sub_self]
    have hnz := mul_ne_zero (mul_ne_zero (hscale_ne u₁) (hscale_ne u₂)) h2z
    exact hu12 (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hnz)))
  have hQ1_not_cone : Q₁ ∉ rationalNormalCone d := hQ_not_cone u₁
  have hQ2_not_cone : Q₂ ∉ rationalNormalCone d := hQ_not_cone u₂
  let S : Finset (Fin (d + 1) → F) := T.image (rncPoint F (d + 1)) ∪ {Q₁, Q₂}
  have hQ1_notT : Q₁ ∉ T.image (rncPoint F (d + 1)) := by
    intro h; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact hQ1_not_cone (hx ▸ rncPoint_mem_rationalNormalCone d x)
  have hQ2_notT : Q₂ ∉ T.image (rncPoint F (d + 1)) := by
    intro h; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact hQ2_not_cone (hx ▸ rncPoint_mem_rationalNormalCone d x)
  have hScard : S.card = (Fintype.card F + 5) / 2 := by
    have hdisj : Disjoint (T.image (rncPoint F (d + 1))) {Q₁, Q₂} := by
      rw [Finset.disjoint_right]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (rncPoint_injective (by omega)),
      Finset.card_pair hQ12, hTcard]
    obtain ⟨m, hm⟩ := hodd; omega
  -- Prove IsArc F S (MDS property!)
  have hS_arc : IsArc F S := by
    apply isArc_of_card_eq (by omega)
    intro W hWS hWcard
    by_contra hnotli
    obtain ⟨w, hw_ne, hworth⟩ := exists_nonzero_orthogonal_of_not_li hWcard hnotli
    -- Lift w to polynomial P ∈ K[X] of degree ≤ d
    let PK : (QuadExt F δ)[X] := ∑ i : Fin (d + 1), C (QuadExt.ofF (δ := δ) (w i)) * X ^ (i : ℕ)
    have hPK_deg : PK.natDegree ≤ d := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by have := i.isLt; omega))
    have hPK_coeff : ∀ i : Fin (d + 1), PK.coeff (i : ℕ) = QuadExt.ofF (w i) := by
      intro i
      simp only [PK, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [ite_eq_right (fun h => hji (Fin.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hPK_ne : PK ≠ 0 := by
      intro h0
      apply hw_ne; funext i
      have := hPK_coeff i; rw [h0, coeff_zero] at this
      exact congrArg QuadExt.re this.symm
    have hPK_eval_F : ∀ t : F, PK.eval (QuadExt.ofF t) =
        QuadExt.ofF (∑ i : Fin (d + 1), w i * t ^ (i : ℕ)) := by
      intro t
      rw [eval_finsetSum]
      change _ = QuadExt.ofFHom (δ := δ) _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [eval_mul, eval_C, eval_pow, QuadExt.ofF_mul, QuadExt.ofF_pow]
    have hPK_eval_Q : ∀ u : U,
        QuadExt.ofF (∑ i : Fin (d + 1), w i * (vecK u i).re) =
        scale u * (PK.eval z - u.1 * PK.eval (-z)) := by
      intro u
      change QuadExt.ofFHom (δ := δ) _ = _
      rw [map_sum]
      have h1 : ∀ i : Fin (d + 1),
          QuadExt.ofFHom (w i * (vecK u i).re) =
          scale u * (QuadExt.ofF (w i) * z ^ (i : ℕ) - u.1 * (QuadExt.ofF (w i) * (-z) ^ (i : ℕ))) := by
        intro i
        have hof : QuadExt.ofF (vecK u i).re = vecK u i := by
          ext; rfl; exact (hvecK_real u i).symm
        simp only [QuadExt.ofFHom_apply, QuadExt.ofF_mul, hof, vecK]
        ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      simp only [PK, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    -- Partition W into curve points WT ⊆ T and off-curve subset W ∩ {Q₁, Q₂}
    let WT : Finset (Option F) := T.filter (fun x => rncPoint F (d + 1) x ∈ W)
    have hWT_img : WT.image (rncPoint F (d + 1)) = W \ {Q₁, Q₂} := by
      ext v
      simp only [WT, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨x, ⟨_, hxW⟩, rfl⟩
        exact ⟨hxW, ⟨fun h => hQ1_not_cone (h ▸ rncPoint_mem_rationalNormalCone d x),
          fun h => hQ2_not_cone (h ▸ rncPoint_mem_rationalNormalCone d x)⟩⟩
      · rintro ⟨hvW, hv1, hv2⟩
        rcases Finset.mem_union.mp (hWS hvW) with hvT | hvQ
        · obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hvT
          exact ⟨x, ⟨hxT, hvW⟩, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl <;> contradiction
    have hWT_card_eq : WT.card = (W \ {Q₁, Q₂}).card := by
      rw [← hWT_img, Finset.card_image_of_injective _ (rncPoint_injective (by omega))]
    -- Finite curve points in WT are roots of PK over K; if none ∈ WT then PK.natDegree ≤ d - 1!
    let finWT : Finset F := (WT.erase none).image (Option.getD · 0)
    have hfinWT_roots : finWT.image (QuadExt.ofF (δ := δ)) ⊆ PK.roots.toFinset := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨P, hP, hPt⟩ := Finset.mem_image.mp ht
      cases P with
      | none => exact ((Finset.mem_erase.mp hP).1 rfl).elim
      | some a =>
        simp only [Option.getD_some] at hPt; subst hPt
        have haW : rncPoint F (d + 1) (some a) ∈ W := (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2
        have haW' : ∑ i : Fin (d + 1), w i * a ^ (i : ℕ) = 0 := hworth _ haW
        rw [Multiset.mem_toFinset, mem_roots hPK_ne, IsRoot.def, hPK_eval_F a, haW',
          QuadExt.ofF_zero]
    have hfinWT_card : finWT.card = (WT.erase none).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      cases x with
      | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
      | some a => cases y with
        | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
        | some b => exact congrArg some hxy
    have hPK_deg_none : none ∈ WT → PK.natDegree ≤ d - 1 := by
      intro hnone
      have hWnone : rncPoint F (d + 1) none ∈ W := (Finset.mem_filter.mp hnone).2
      have hwd : w (Fin.last d) = 0 := by
        have h0 := hworth _ hWnone
        rw [Finset.sum_eq_single (Fin.last d)] at h0
        · simpa [rncPoint] using h0
        · intro i _ hi
          simp only [rncPoint]
          rw [ite_eq_right (fun h => hi (Fin.ext (by simp; omega))), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hcoeff_d : PK.coeff d = 0 := by
        have := hPK_coeff (Fin.last d)
        simp only [Fin.val_last, hwd, QuadExt.ofF_zero] at this
        exact this
      have hlt : PK.natDegree < d ∨ PK.natDegree = 0 := by
        by_cases hdegd : PK.natDegree = d
        · exfalso; exact (leadingCoeff_ne_zero.mpr hPK_ne) (by rw [leadingCoeff, hdegd, hcoeff_d])
        · left; omega
      omega
    have hbound_roots : ∀ extra : Finset (QuadExt F δ),
        Disjoint (finWT.image (QuadExt.ofF (δ := δ))) extra →
        extra ⊆ PK.roots.toFinset →
        WT.card + extra.card ≤ d := by
      intro extra hdisj hextra
      have hunion : finWT.image (QuadExt.ofF (δ := δ)) ∪ extra ⊆ PK.roots.toFinset :=
        Finset.union_subset hfinWT_roots hextra
      have hcard_le : (finWT.image (QuadExt.ofF (δ := δ))).card + extra.card ≤ PK.natDegree := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card hunion).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
      have hinj_ofF : Function.Injective (QuadExt.ofF (δ := δ)) := fun a b h => congrArg QuadExt.re h
      rw [Finset.card_image_of_injective _ hinj_ofF, hfinWT_card] at hcard_le
      by_cases hnone : none ∈ WT
      · have h1 := Finset.card_erase_add_one hnone
        have h2 := hPK_deg_none hnone
        omega
      · rw [Finset.erase_eq_of_notMem hnone] at hcard_le
        omega
    -- Case split on whether Q₁ ∈ W and Q₂ ∈ W!
    by_cases h1 : Q₁ ∈ W <;> by_cases h2' : Q₂ ∈ W
    · -- Both Q₁, Q₂ ∈ W: PK vanishes at both z and -z!
      have hWT_card : WT.card = d - 1 := by
        rw [hWT_card_eq]
        have hsub : ({Q₁, Q₂} : Finset _) ⊆ W := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hQ12, hWcard]; omega
      have h10 : PK.eval z - u₁.1 * PK.eval (-z) = 0 := by
        have h := hPK_eval_Q u₁
        rw [hworth Q₁ h1, QuadExt.ofF_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hscale_ne u₁)
      have h20 : PK.eval z - u₂.1 * PK.eval (-z) = 0 := by
        have h := hPK_eval_Q u₂
        rw [hworth Q₂ h2', QuadExt.ofF_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hscale_ne u₂)
      have hdiff : (u₁.1 - u₂.1) * PK.eval (-z) = 0 := by linear_combination h20 - h10
      have hu12K : u₁.1 - u₂.1 ≠ 0 := sub_ne_zero.mpr (fun h => hu12 (Subtype.ext h))
      have hPnegz : PK.eval (-z) = 0 := (mul_eq_zero.mp hdiff).resolve_left hu12K
      have hPz : PK.eval z = 0 := by linear_combination h10 + u₁.1 * hPnegz
      have hz_ne : z ≠ -z := fun h => h2z (by rw [two_mul]; linear_combination h)
      have hdisj : Disjoint (finWT.image (QuadExt.ofF (δ := δ))) {z, -z} := by
        rw [Finset.disjoint_right]
        intro x hx hmem
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact one_ne_zero (congrArg QuadExt.im ht.symm)
        · exact neg_ne_zero.mpr one_ne_zero (congrArg QuadExt.im ht.symm)
      have hsub_z : ({z, -z} : Finset (QuadExt F δ)) ⊆ PK.roots.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Multiset.mem_toFinset, mem_roots hPK_ne, IsRoot.def]
        rcases hx with rfl | rfl <;> assumption
      have hb := hbound_roots {z, -z} hdisj hsub_z
      rw [hWT_card, Finset.card_pair hz_ne] at hb
      omega
    · -- Only Q₁ ∈ W: WT.card = d, so PK = c * ∏_{t ∈ finWT} (X - t), forcing u₁ ∈ sqSet!
      have hWT_card : WT.card = d := by
        rw [hWT_card_eq]
        have heq : W \ {Q₁, Q₂} = W.erase Q₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase, not_or]
          constructor
          · rintro ⟨hx, h1', _⟩; exact ⟨h1', hx⟩
          · rintro ⟨h1', hx⟩; exact ⟨hx, h1', fun h => h2' (h ▸ hx)⟩
        rw [heq, Finset.card_erase_of_mem h1, hWcard]; omega
      -- Since finWT.image ofF ⊆ PK.roots.toFinset and has size = PK.natDegree,
      -- PK = C PK.leadingCoeff * ∏ t ∈ finWT, (X - C (ofF t))!
      have hdeg_eq : PK.natDegree = finWT.card := by
        have hle1 : finWT.card ≤ PK.natDegree := by
          have hinj_ofF : Function.Injective (QuadExt.ofF (δ := δ)) := fun a b h => congrArg QuadExt.re h
          rw [← Finset.card_image_of_injective _ hinj_ofF]
          exact (Finset.card_le_card hfinWT_roots).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
        by_cases hnone : none ∈ WT
        · have h1' := Finset.card_erase_add_one hnone
          have h2'' := hPK_deg_none hnone
          omega
        · rw [hfinWT_card, Finset.erase_eq_of_notMem hnone, hWT_card] at hle1 ⊢
          omega
      let prodP : (QuadExt F δ)[X] := ∏ t ∈ finWT, (X - C (QuadExt.ofF (δ := δ) t))
      have hprod_dvd : prodP ∣ PK := by
        apply Finset.prod_dvd_of_coprime
        · intro a _ b _ hab
          exact pairwise_coprime_X_sub_C (fun a b h => congrArg QuadExt.re h) hab
        · intro t ht
          rw [dvd_iff_isRoot, ← mem_roots hPK_ne, ← Multiset.mem_toFinset]
          exact hfinWT_roots (Finset.mem_image_of_mem _ ht)
      obtain ⟨qP, hqP⟩ := hprod_dvd
      have hprod_monic : prodP.Monic := monic_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)
      have hprod_deg : prodP.natDegree = finWT.card := by
        rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)]
        simp [natDegree_X_sub_C]
      have hqP_ne : qP ≠ 0 := fun h => hPK_ne (by rw [hqP, h, mul_zero])
      have hqP_deg : qP.natDegree = 0 := by
        have := natDegree_mul hprod_monic.ne_zero hqP_ne
        rw [← hqP, hdeg_eq, hprod_deg] at this
        omega
      have hqP_eq : qP = C (qP.coeff 0) := eq_C_of_natDegree_eq_zero hqP_deg
      have hqP0 : qP.coeff 0 ≠ 0 := fun h => hqP_ne (by rw [hqP_eq, h, map_zero])
      have h10 : PK.eval z - u₁.1 * PK.eval (-z) = 0 := by
        have h := hPK_eval_Q u₁
        rw [hworth Q₁ h1, QuadExt.ofF_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hscale_ne u₁)
      have hPK_eval_prod : ∀ x : QuadExt F δ,
          PK.eval x = qP.coeff 0 * ∏ t ∈ finWT, (x - QuadExt.ofF t) := by
        intro x
        conv_lhs => rw [hqP, hqP_eq]
        rw [eval_mul, eval_C, mul_comm]
        congr 1
        rw [eval_prod]
        apply Finset.prod_congr rfl
        intro t _
        simp
      rw [hPK_eval_prod z, hPK_eval_prod (-z)] at h10
      have h11 : ∏ t ∈ finWT, (z - QuadExt.ofF t) =
          u₁.1 * ∏ t ∈ finWT, (-z - QuadExt.ofF t) := by
        apply mul_left_cancel₀ hqP0
        linear_combination h10
      -- Show u₁ = ∏ x ∈ WT, e x ∈ sqSet (since each e x ∈ sqSet and sqSet is closed under mul)!
      have hden_ne : ∀ t : F, QuadExt.ofF t - (-z) ≠ 0 := fun t h =>
        (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im h; simp [QuadExt.ofF, z] at this)
      have hu1_eq : u₁ = ∏ x ∈ WT, e x := by
        apply Subtype.ext
        have hprod_val : (∏ x ∈ WT, e x).1 = ∏ x ∈ WT, (e x).1 := by
          induction WT using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            change (e a).1 * (∏ x ∈ s, e x).1 = _
            rw [ih]
        rw [hprod_val]
        have hprod_fin : ∏ x ∈ WT, (e x).1 = ∏ t ∈ finWT, ((QuadExt.ofF t - z) / (QuadExt.ofF t - (-z))) := by
          have h1' : ∏ x ∈ WT, (e x).1 = ∏ x ∈ WT.erase none, (e x).1 := by
            by_cases hn : none ∈ WT
            · rw [← Finset.mul_prod_erase WT (fun x => (e x).1) hn]
              change 1 * _ = _; rw [one_mul]
            · rw [Finset.erase_eq_of_notMem hn]
          rw [h1']
          dsimp [finWT]
          rw [Finset.prod_image (by
            intro x hx y hy hxy
            cases x with
            | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
            | some a => cases y with
              | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
              | some b => exact congrArg some hxy)]
          apply Finset.prod_congr rfl
          intro x hx
          cases x with
          | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
          | some a => simp [e, QuadExt.NormOne.mobiusEquiv, hz_conj]
        rw [hprod_fin, Finset.prod_div_distrib]
        have hden_prod : ∏ t ∈ finWT, (QuadExt.ofF t - (-z)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun t _ => hden_ne t)
        rw [eq_div_iff hden_prod]
        -- Compare signs: ∏ (t - z) = (-1)^|finWT| ∏ (z - t) and ∏ (t - (-z)) = (-1)^|finWT| ∏ (-z - t)!
        have hneg1 : ∏ t ∈ finWT, (QuadExt.ofF t - z) = (-1 : QuadExt F δ) ^ finWT.card * ∏ t ∈ finWT, (z - QuadExt.ofF t) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro t _; ring
        have hneg2 : ∏ t ∈ finWT, (QuadExt.ofF t - (-z)) = (-1 : QuadExt F δ) ^ finWT.card * ∏ t ∈ finWT, (-z - QuadExt.ofF t) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro t _; ring
        rw [hneg1, hneg2, h11]; ring
      -- Product of squares in U is a square in U!
      have hsq_prod : ∀ A : Finset (Option F), (∀ x ∈ A, e x ∈ sqSet) → (∏ x ∈ A, e x) ∈ sqSet := by
        intro A
        induction A using Finset.induction_on with
        | empty =>
          intro _; rw [Finset.prod_empty]
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
        | insert a s ha ih =>
          intro hall
          rw [Finset.prod_insert ha]
          obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp (hall a (Finset.mem_insert_self a s))
          obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (ih (fun x hx => hall x (Finset.mem_insert_of_mem hx)))
          refine Finset.mem_image.mpr ⟨r₁ * r₂, Finset.mem_univ _, ?_⟩
          rw [← hr₁, ← hr₂, mul_mul_mul_comm]
      exact hu₁_nsq (hu1_eq ▸ hsq_prod WT (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2))
    · -- Only Q₂ ∈ W: identical to the Q₁ ∈ W branch!
      have hWT_card : WT.card = d := by
        rw [hWT_card_eq]
        have heq : W \ {Q₁, Q₂} = W.erase Q₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase, not_or]
          constructor
          · rintro ⟨hx, _, h2''⟩; exact ⟨h2'', hx⟩
          · rintro ⟨h2'', hx⟩; exact ⟨hx, fun h => h1 (h ▸ hx), h2''⟩
        rw [heq, Finset.card_erase_of_mem h2', hWcard]; omega
      have hdeg_eq : PK.natDegree = finWT.card := by
        have hle1 : finWT.card ≤ PK.natDegree := by
          have hinj_ofF : Function.Injective (QuadExt.ofF (δ := δ)) := fun a b h => congrArg QuadExt.re h
          rw [← Finset.card_image_of_injective _ hinj_ofF]
          exact (Finset.card_le_card hfinWT_roots).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
        by_cases hnone : none ∈ WT
        · have h1' := Finset.card_erase_add_one hnone
          have h2'' := hPK_deg_none hnone
          omega
        · rw [hfinWT_card, Finset.erase_eq_of_notMem hnone, hWT_card] at hle1 ⊢
          omega
      let prodP : (QuadExt F δ)[X] := ∏ t ∈ finWT, (X - C (QuadExt.ofF (δ := δ) t))
      have hprod_dvd : prodP ∣ PK := by
        apply Finset.prod_dvd_of_coprime
        · intro a _ b _ hab
          exact pairwise_coprime_X_sub_C (fun a b h => congrArg QuadExt.re h) hab
        · intro t ht
          rw [dvd_iff_isRoot, ← mem_roots hPK_ne, ← Multiset.mem_toFinset]
          exact hfinWT_roots (Finset.mem_image_of_mem _ ht)
      obtain ⟨qP, hqP⟩ := hprod_dvd
      have hprod_monic : prodP.Monic := monic_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)
      have hprod_deg : prodP.natDegree = finWT.card := by
        rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)]
        simp [natDegree_X_sub_C]
      have hqP_ne : qP ≠ 0 := fun h => hPK_ne (by rw [hqP, h, mul_zero])
      have hqP_deg : qP.natDegree = 0 := by
        have := natDegree_mul hprod_monic.ne_zero hqP_ne
        rw [← hqP, hdeg_eq, hprod_deg] at this
        omega
      have hqP_eq : qP = C (qP.coeff 0) := eq_C_of_natDegree_eq_zero hqP_deg
      have hqP0 : qP.coeff 0 ≠ 0 := fun h => hqP_ne (by rw [hqP_eq, h, map_zero])
      have h20 : PK.eval z - u₂.1 * PK.eval (-z) = 0 := by
        have h := hPK_eval_Q u₂
        rw [hworth Q₂ h2', QuadExt.ofF_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hscale_ne u₂)
      have hPK_eval_prod : ∀ x : QuadExt F δ,
          PK.eval x = qP.coeff 0 * ∏ t ∈ finWT, (x - QuadExt.ofF t) := by
        intro x
        conv_lhs => rw [hqP, hqP_eq]
        rw [eval_mul, eval_C, mul_comm]
        congr 1
        rw [eval_prod]
        apply Finset.prod_congr rfl
        intro t _
        simp
      rw [hPK_eval_prod z, hPK_eval_prod (-z)] at h20
      have h21 : ∏ t ∈ finWT, (z - QuadExt.ofF t) =
          u₂.1 * ∏ t ∈ finWT, (-z - QuadExt.ofF t) := by
        apply mul_left_cancel₀ hqP0; linear_combination h20
      have hden_ne : ∀ t : F, QuadExt.ofF t - (-z) ≠ 0 := fun t h =>
        (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im h; simp [QuadExt.ofF, z] at this)
      have hu2_eq : u₂ = ∏ x ∈ WT, e x := by
        apply Subtype.ext
        have hprod_val : (∏ x ∈ WT, e x).1 = ∏ x ∈ WT, (e x).1 := by
          induction WT using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            change (e a).1 * (∏ x ∈ s, e x).1 = _
            rw [ih]
        rw [hprod_val]
        have hprod_fin : ∏ x ∈ WT, (e x).1 = ∏ t ∈ finWT, ((QuadExt.ofF t - z) / (QuadExt.ofF t - (-z))) := by
          have h1' : ∏ x ∈ WT, (e x).1 = ∏ x ∈ WT.erase none, (e x).1 := by
            by_cases hn : none ∈ WT
            · rw [← Finset.mul_prod_erase WT (fun x => (e x).1) hn]
              change 1 * _ = _; rw [one_mul]
            · rw [Finset.erase_eq_of_notMem hn]
          rw [h1']
          dsimp [finWT]
          rw [Finset.prod_image (by
            intro x hx y hy hxy
            cases x with
            | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
            | some a => cases y with
              | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
              | some b => exact congrArg some hxy)]
          apply Finset.prod_congr rfl
          intro x hx
          cases x with
          | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
          | some a => simp [e, QuadExt.NormOne.mobiusEquiv, hz_conj]
        rw [hprod_fin, Finset.prod_div_distrib]
        have hden_prod : ∏ t ∈ finWT, (QuadExt.ofF t - (-z)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun t _ => hden_ne t)
        rw [eq_div_iff hden_prod]
        have hneg1 : ∏ t ∈ finWT, (QuadExt.ofF t - z) = (-1 : QuadExt F δ) ^ finWT.card * ∏ t ∈ finWT, (z - QuadExt.ofF t) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro t _; ring
        have hneg2 : ∏ t ∈ finWT, (QuadExt.ofF t - (-z)) = (-1 : QuadExt F δ) ^ finWT.card * ∏ t ∈ finWT, (-z - QuadExt.ofF t) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro t _; ring
        rw [hneg1, hneg2, h21]; ring
      have hsq_prod : ∀ A : Finset (Option F), (∀ x ∈ A, e x ∈ sqSet) → (∏ x ∈ A, e x) ∈ sqSet := by
        intro A
        induction A using Finset.induction_on with
        | empty =>
          intro _; rw [Finset.prod_empty]
          exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
        | insert a s ha ih =>
          intro hall
          rw [Finset.prod_insert ha]
          obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp (hall a (Finset.mem_insert_self a s))
          obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (ih (fun x hx => hall x (Finset.mem_insert_of_mem hx)))
          refine Finset.mem_image.mpr ⟨r₁ * r₂, Finset.mem_univ _, ?_⟩
          rw [← hr₁, ← hr₂, mul_mul_mul_comm]
      exact hu₂_nsq (hu2_eq ▸ hsq_prod WT (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2))
    · -- Neither Q₁ nor Q₂ in W: WT.card = d + 1, contradicting hbound_roots ∅!
      have hWT_card : WT.card = d + 1 := by
        rw [hWT_card_eq]
        have heq : W \ {Q₁, Q₂} = W := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h.1, fun hx => ⟨hx, fun h => h1 (h ▸ hx), fun h => h2' (h ▸ hx)⟩⟩
        rw [heq, hWcard]
      have hb := hbound_roots ∅ (Finset.disjoint_empty_right _) (Finset.empty_subset _)
      rw [hWT_card, Finset.card_empty] at hb
      omega
  -- Now transport to endpoint coordinates via Φ = LinearEquiv.ofBijective (mobiusCoordLinearMap d z)!
  let Φ := LinearEquiv.ofBijective (mobiusCoordLinearMap d z) (mobiusCoord_bijective d h2z)
  refine ⟨δ, hns, S, hScard, hS_arc,
    ⟨T, Q₁, Q₂, rfl, hTcard, hQ_not_cone u₁, hQ_not_cone u₂, hQ12⟩, Φ, ?_, ?_⟩
  · -- Prove Schur-square rank = 2d + 2 and quadratic hull = R_d ∪ ℓ via SecantRestriction!
    rw [← quadraticEvaluation_rank_comp_equiv Φ]
    -- Show the transformed points satisfy the hypotheses of quadraticEvaluation_rank_sample_curve_and_chord!
    let v : S → Fin (d + 1) → QuadExt F δ := fun x => Φ (fun i => QuadExt.ofF (δ := δ) (x.1 i))
    -- Wait: Φ maps rncPoint (some t) to (t + z)^d • c_d((t - z)/(t + z)), which is a SCALAR multiple!
    -- To match quadraticEvaluation_rank_sample_curve_and_chord (which expects unscaled (fun i => s^i)),
    -- scale each column v x by (1 / (t + z)^d) — scaling columns does NOT change quadraticHull or rank!
    let scaleCol : S → QuadExt F δ := fun x =>
      if h : ∃ t : F, rncPoint F (d + 1) (some t) = x.1 then
        ((QuadExt.ofF (δ := δ) (Classical.choose h) + z) ^ d)⁻¹
      else 1
    have hscaleCol_ne : ∀ x : S, scaleCol x ≠ 0 := by
      intro x; dsimp [scaleCol]
      by_cases h : ∃ t : F, rncPoint F (d + 1) (some t) = x.1
      · rw [dite_eq_left h]
        apply inv_ne_zero (pow_ne_zero d _)
        intro hz0; exact (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im hz0; simp [QuadExt.ofF, z] at this)
      · rw [dite_eq_right h]; exact one_ne_zero
    let v' : S → Fin (d + 1) → QuadExt F δ := fun x => scaleCol x • v x
    have hrank_eq : Module.finrank (QuadExt F δ) (quadraticEvaluation v).range =
        Module.finrank (QuadExt F δ) (quadraticEvaluation v').range := by
      -- Scaling each column by c_x ≠ 0 scales each evaluation coordinate by c_x^2 ≠ 0,
      -- so ker(quadraticEvaluation v) = ker(quadraticEvaluation v')!
      have hker : (quadraticEvaluation v).ker = (quadraticEvaluation v').ker := by
        ext Q
        simp only [LinearMap.mem_ker, funext_iff, quadraticEvaluation, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.zero_apply]
        constructor <;> intro h x
        · have hsmul : evalQuadric Q (scaleCol x • v x) = (scaleCol x) ^ 2 * evalQuadric Q (v x) := by
            simp only [evalQuadric, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [show v' x = scaleCol x • v x from rfl, hsmul, h x, mul_zero]
        · have hsmul : evalQuadric Q (scaleCol x • v x) = (scaleCol x) ^ 2 * evalQuadric Q (v x) := by
            simp only [evalQuadric, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          have hx := h x
          rw [show v' x = scaleCol x • v x from rfl, hsmul] at hx
          exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 (hscaleCol_ne x))
      have h1 := quadraticEvaluation_rank_nullity v
      have h2' := quadraticEvaluation_rank_nullity v'
      rw [hker] at h1; omega
    rw [hrank_eq]
    -- Build the Finset T_K ⊆ QuadExt F δ of size |T \ {none}| ≥ (q - 1) / 2 ≥ 2d + 1 > 2d!
    let Tfin : Finset F := (T.erase none).image (Option.getD · 0)
    let TK : Finset (QuadExt F δ) := Tfin.image (fun t => (QuadExt.ofF t - z) / (QuadExt.ofF t + z))
    have hTfin_card : (Fintype.card F - 1) / 2 ≤ Tfin.card := by
      have hinj : Set.InjOn (Option.getD · (0 : F)) (T.erase none : Set (Option F)) := by
        intro x hx y hy hxy
        cases x with
        | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
        | some a => cases y with
          | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
          | some b => exact congrArg some hxy
      rw [Finset.card_image_of_injOn hinj]
      have := Finset.pred_card_le_card_erase (s := T) (a := none)
      obtain ⟨m, hm⟩ := hodd; omega
    have hTK_card : 2 * d < TK.card := by
      have hinj : Function.Injective (fun t : F => (QuadExt.ofF (δ := δ) t - z) / (QuadExt.ofF t + z)) := by
        intro a b hab
        have h' : (e (some a)).1 = (e (some b)).1 := by
          simpa [e, QuadExt.NormOne.mobiusEquiv, hz_conj, sub_neg_eq_add] using hab
        exact Option.some.inj (e.injective (Subtype.ext h'))
      rw [Finset.card_image_of_injective _ hinj]
      obtain ⟨m, hm⟩ := hodd; omega
    -- Show every s ∈ TK gives (fun i => s^i) ∈ Set.range v'
    have hcurve : ∀ s ∈ TK, (fun i : Fin (d + 1) => s ^ (i : ℕ)) ∈ Set.range v' := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨P, hP, hPt⟩ := Finset.mem_image.mp ht
      cases P with
      | none => exact ((Finset.mem_erase.mp hP).1 rfl).elim
      | some a =>
        simp only [Option.getD_some] at hPt; subst hPt
        have haT : some a ∈ T := (Finset.mem_erase.mp hP).2
        have haS : rncPoint F (d + 1) (some a) ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ haT)
        refine ⟨⟨rncPoint F (d + 1) (some a), haS⟩, ?_⟩
        funext j
        have hex : ∃ t' : F, rncPoint F (d + 1) (some t') = rncPoint F (d + 1) (some a) := ⟨a, rfl⟩
        have hch : Classical.choose hex = a :=
          Option.some.inj (rncPoint_injective (by omega) (Classical.choose_spec hex))
        have hsc : scaleCol ⟨rncPoint F (d + 1) (some a), haS⟩ = ((QuadExt.ofF a + z) ^ d)⁻¹ := by
          dsimp [scaleCol]; rw [dite_eq_left hex, hch]
        simp only [v', v, hsc, Pi.smul_apply, smul_eq_mul, Φ, LinearEquiv.ofBijective_apply]
        have hof_rnc : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (rncPoint F (d + 1) (some a) i)) =
            (fun i : Fin (d + 1) => (QuadExt.ofF (δ := δ) a) ^ (i : ℕ)) := by
          funext i; simp [rncPoint, QuadExt.ofF_pow]
        rw [hof_rnc, mobiusCoord_apply_curve]
        have hne : QuadExt.ofF (δ := δ) a + z ≠ 0 := fun h =>
          (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im h; simp [QuadExt.ofF, z] at this)
        have hpow_split : (QuadExt.ofF (δ := δ) a + z) ^ d =
            (QuadExt.ofF a + z) ^ (j : ℕ) * (QuadExt.ofF a + z) ^ (d - (j : ℕ)) := by
          rw [← pow_add]; congr 1; have := j.isLt; omega
        rw [div_pow, hpow_split]
        field_simp
    -- Show Q₁ maps to an interior point of endpointChordCone d!
    have hQ1S : Q₁ ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hQ1_img : ∀ j : Fin (d + 1),
        v' ⟨Q₁, hQ1S⟩ j = scale u₁ *
          ((if (j : ℕ) = 0 then (2 * z) ^ d else 0) -
            u₁.1 * (if (j : ℕ) = d then (-2 * z) ^ d else 0)) := by
      intro j
      have hnot_ex : ¬ ∃ t : F, rncPoint F (d + 1) (some t) = Q₁ := by
        rintro ⟨t, ht⟩
        exact hQ1_not_cone (ht ▸ rncPoint_mem_rationalNormalCone d (some t))
      have hsc : scaleCol ⟨Q₁, hQ1S⟩ = 1 := by dsimp [scaleCol]; rw [dite_eq_right hnot_ex]
      simp only [v', v, hsc, one_smul, Φ, LinearEquiv.ofBijective_apply]
      have hdecomp : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (Q₁ i)) =
          scale u₁ • (fun i : Fin (d + 1) => z ^ (i : ℕ)) -
          (scale u₁ * u₁.1) • (fun i : Fin (d + 1) => (-z) ^ (i : ℕ)) := by
        funext i; rw [hQ₁_ofF i]; simp [vecK]; ring
      rw [hdecomp, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mobiusCoord_apply_curve, mobiusCoord_apply_curve]
      have h1' : (z - z) ^ (j : ℕ) * (z + z) ^ (d - (j : ℕ)) =
          if (j : ℕ) = 0 then (2 * z) ^ d else 0 := by
        rw [sub_self, ← two_mul]
        by_cases hj : (j : ℕ) = 0
        · rw [ite_eq_left hj, hj, pow_zero, one_mul, Nat.sub_zero]
        · rw [ite_eq_right hj, zero_pow hj, zero_mul]
      have h2' : (-z - z) ^ (j : ℕ) * (-z + z) ^ (d - (j : ℕ)) =
          if (j : ℕ) = d then (-2 * z) ^ d else 0 := by
        rw [neg_add_cancel]
        have hnz2 : -z - z = -2 * z := by ring
        rw [hnz2]
        by_cases hj : (j : ℕ) = d
        · rw [ite_eq_left hj, hj, Nat.sub_self, pow_zero, mul_one]
        · rw [ite_eq_right hj, zero_pow (by have := j.isLt; omega), mul_zero]
      rw [h1', h2']; ring
    have hQ1_chord : v' ⟨Q₁, hQ1S⟩ ∈ endpointChordCone d := by
      intro j hj0 hjd
      rw [hQ1_img j, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    have hQ1_first : v' ⟨Q₁, hQ1S⟩ 0 ≠ 0 := by
      rw [hQ1_img 0]
      have h0d : (0 : ℕ) ≠ d := by omega
      simp only [Fin.val_zero, ite_true, h0d, ite_false, mul_zero, sub_zero]
      exact mul_ne_zero (hscale_ne u₁) (pow_ne_zero d h2z)
    have hQ1_last : v' ⟨Q₁, hQ1S⟩ (Fin.last d) ≠ 0 := by
      rw [hQ1_img (Fin.last d)]
      have hd0 : d ≠ 0 := by omega
      simp only [Fin.val_last, hd0, ite_false, ite_true, zero_sub]
      have hu10 : u₁.1 ≠ 0 := fun h => by have := u₁.2; rw [h] at this; simp [QuadExt.norm] at this
      have hneg : -2 * z = -(2 * z) := by ring
      exact mul_ne_zero (hscale_ne u₁) (neg_ne_zero.mpr (mul_ne_zero hu10
        (pow_ne_zero d (hneg ▸ neg_ne_zero.mpr h2z))))
    -- Show Set.range v' ⊆ rationalNormalCone d ∪ endpointChordCone d
    have hsub : Set.range v' ⊆ rationalNormalCone d ∪ endpointChordCone d := by
      rintro _ ⟨x, rfl⟩
      rcases Finset.mem_union.mp x.2 with hxT | hxQ
      · obtain ⟨P, _, hPx⟩ := Finset.mem_image.mp hxT
        left
        cases P with
        | none =>
          have hnot_ex : ¬ ∃ t : F, rncPoint F (d + 1) (some t) = x.1 := by
            rintro ⟨t, ht⟩
            exact (Option.some_ne_none t) (rncPoint_injective (by omega) (ht.trans hPx.symm))
          have hsc : scaleCol x = 1 := by dsimp [scaleCol]; rw [dite_eq_right hnot_ex]
          left
          refine ⟨1, 1, fun j => ?_⟩
          simp only [v', v, hsc, one_smul, Φ, LinearEquiv.ofBijective_apply, one_pow, mul_one]
          have hof_none : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (x.1 i)) =
              rncPoint (QuadExt F δ) (d + 1) none := by
            funext i; rw [← hPx]; simp only [rncPoint]
            by_cases hi : (i : ℕ) = d <;> simp [hi, QuadExt.ofF_one, QuadExt.ofF_zero]
          rw [hof_none, mobiusCoord_apply_inf]
        | some a =>
          left
          refine ⟨1, (QuadExt.ofF a - z) / (QuadExt.ofF a + z), fun j => ?_⟩
          have hex : ∃ t' : F, rncPoint F (d + 1) (some t') = x.1 := ⟨a, hPx⟩
          have hch : Classical.choose hex = a :=
            Option.some.inj (rncPoint_injective (by omega) ((Classical.choose_spec hex).trans hPx.symm))
          have hsc : scaleCol x = ((QuadExt.ofF a + z) ^ d)⁻¹ := by
            dsimp [scaleCol]; rw [dite_eq_left hex, hch]
          simp only [v', v, hsc, Pi.smul_apply, smul_eq_mul, Φ, LinearEquiv.ofBijective_apply, one_mul]
          have hof_rnc : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (x.1 i)) =
              (fun i : Fin (d + 1) => (QuadExt.ofF (δ := δ) a) ^ (i : ℕ)) := by
            funext i; rw [← hPx]; simp [rncPoint, QuadExt.ofF_pow]
          rw [hof_rnc, mobiusCoord_apply_curve]
          have hne : QuadExt.ofF (δ := δ) a + z ≠ 0 := fun h =>
            (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im h; simp [QuadExt.ofF, z] at this)
          have hpow_split : (QuadExt.ofF (δ := δ) a + z) ^ d =
              (QuadExt.ofF a + z) ^ (j : ℕ) * (QuadExt.ofF a + z) ^ (d - (j : ℕ)) := by
            rw [← pow_add]; congr 1; have := j.isLt; omega
          rw [div_pow, hpow_split]; field_simp
      · right
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ
        rcases hxQ with hx1 | hx2
        · have : x = ⟨Q₁, hQ1S⟩ := Subtype.ext hx1
          rw [this]; exact hQ1_chord
        · -- Q₂ also maps into endpointChordCone d!
          have hnot_ex : ¬ ∃ t : F, rncPoint F (d + 1) (some t) = x.1 := by
            rintro ⟨t, ht⟩
            exact hQ2_not_cone (hx2 ▸ ht ▸ rncPoint_mem_rationalNormalCone d (some t))
          have hsc : scaleCol x = 1 := by dsimp [scaleCol]; rw [dite_eq_right hnot_ex]
          intro j hj0 hjd
          simp only [v', v, hsc, one_smul, Φ, LinearEquiv.ofBijective_apply]
          have hdecomp : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (x.1 i)) =
              scale u₂ • (fun i : Fin (d + 1) => z ^ (i : ℕ)) -
              (scale u₂ * u₂.1) • (fun i : Fin (d + 1) => (-z) ^ (i : ℕ)) := by
            funext i; rw [hx2, hQ₂_ofF i]; simp [vecK]; ring
          rw [hdecomp, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, mobiusCoord_apply_curve, mobiusCoord_apply_curve]
          rw [sub_self, zero_pow (by omega), zero_mul, neg_add_cancel, zero_pow (by omega),
            mul_zero, mul_zero, mul_zero, sub_self]
    exact quadraticEvaluation_rank_sample_curve_and_chord hd v' TK hTK_card hcurve hsub
      ⟨⟨Q₁, hQ1S⟩, rfl⟩ hQ1_chord hQ1_first hQ1_last
  · -- Quadratic hull equality (same sample v', scaling columns doesn't change quadraticHull!)
    let v : S → Fin (d + 1) → QuadExt F δ := fun x => Φ (fun i => QuadExt.ofF (δ := δ) (x.1 i))
    let scaleCol : S → QuadExt F δ := fun x =>
      if h : ∃ t : F, rncPoint F (d + 1) (some t) = x.1 then
        ((QuadExt.ofF (δ := δ) (Classical.choose h) + z) ^ d)⁻¹
      else 1
    have hscaleCol_ne : ∀ x : S, scaleCol x ≠ 0 := by
      intro x; dsimp [scaleCol]
      by_cases h : ∃ t : F, rncPoint F (d + 1) (some t) = x.1
      · rw [dite_eq_left h]
        apply inv_ne_zero (pow_ne_zero d _)
        intro hz0; exact (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im hz0; simp [QuadExt.ofF, z] at this)
      · rw [dite_eq_right h]; exact one_ne_zero
    let v' : S → Fin (d + 1) → QuadExt F δ := fun x => scaleCol x • v x
    have hhull_eq : quadraticHull (Set.range v) = quadraticHull (Set.range v') := by
      ext y; simp only [quadraticHull, Set.mem_setOf_eq]
      constructor <;> intro hy Q hQ
      · apply hy Q
        rintro _ ⟨x, rfl⟩
        have hx := hQ (v' x) ⟨x, rfl⟩
        have hsmul : evalQuadric Q (scaleCol x • v x) = (scaleCol x) ^ 2 * evalQuadric Q (v x) := by
          simp only [evalQuadric, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [show v' x = scaleCol x • v x from rfl, hsmul] at hx
        exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 (hscaleCol_ne x))
      · apply hy Q
        rintro _ ⟨x, rfl⟩
        have hsmul : evalQuadric Q (scaleCol x • v x) = (scaleCol x) ^ 2 * evalQuadric Q (v x) := by
          simp only [evalQuadric, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [show v' x = scaleCol x • v x from rfl, hsmul, hQ (v x) ⟨x, rfl⟩, mul_zero]
    rw [show Set.range (fun x : S => Φ (fun i => QuadExt.ofF (δ := δ) (x.1 i))) = Set.range v from rfl,
      hhull_eq]
    let Tfin : Finset F := (T.erase none).image (Option.getD · 0)
    let TK : Finset (QuadExt F δ) := Tfin.image (fun t => (QuadExt.ofF t - z) / (QuadExt.ofF t + z))
    have hTfin_card : (Fintype.card F - 1) / 2 ≤ Tfin.card := by
      have hinj : Set.InjOn (Option.getD · (0 : F)) (T.erase none : Set (Option F)) := by
        intro x hx y hy hxy
        cases x with
        | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
        | some a => cases y with
          | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
          | some b => exact congrArg some hxy
      rw [Finset.card_image_of_injOn hinj]
      have := Finset.pred_card_le_card_erase (s := T) (a := none)
      obtain ⟨m, hm⟩ := hodd; omega
    have hTK_card : 2 * d < TK.card := by
      have hinj : Function.Injective (fun t : F => (QuadExt.ofF (δ := δ) t - z) / (QuadExt.ofF t + z)) := by
        intro a b hab
        have h' : (e (some a)).1 = (e (some b)).1 := by
          simpa [e, QuadExt.NormOne.mobiusEquiv, hz_conj, sub_neg_eq_add] using hab
        exact Option.some.inj (e.injective (Subtype.ext h'))
      rw [Finset.card_image_of_injective _ hinj]
      obtain ⟨m, hm⟩ := hodd; omega
    have hcurve : ∀ s ∈ TK, (fun i : Fin (d + 1) => s ^ (i : ℕ)) ∈ Set.range v' := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨P, hP, hPt⟩ := Finset.mem_image.mp ht
      cases P with
      | none => exact ((Finset.mem_erase.mp hP).1 rfl).elim
      | some a =>
        simp only [Option.getD_some] at hPt; subst hPt
        have haS : rncPoint F (d + 1) (some a) ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mp hP).2)
        refine ⟨⟨rncPoint F (d + 1) (some a), haS⟩, ?_⟩
        funext j
        have hex : ∃ t' : F, rncPoint F (d + 1) (some t') = rncPoint F (d + 1) (some a) := ⟨a, rfl⟩
        have hch : Classical.choose hex = a :=
          Option.some.inj (rncPoint_injective (by omega) (Classical.choose_spec hex))
        have hsc : scaleCol ⟨rncPoint F (d + 1) (some a), haS⟩ = ((QuadExt.ofF a + z) ^ d)⁻¹ := by
          dsimp [scaleCol]; rw [dite_eq_left hex, hch]
        simp only [v', v, hsc, Pi.smul_apply, smul_eq_mul, Φ, LinearEquiv.ofBijective_apply]
        have hof_rnc : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (rncPoint F (d + 1) (some a) i)) =
            (fun i : Fin (d + 1) => (QuadExt.ofF (δ := δ) a) ^ (i : ℕ)) := by
          funext i; simp [rncPoint, QuadExt.ofF_pow]
        rw [hof_rnc, mobiusCoord_apply_curve]
        have hne : QuadExt.ofF (δ := δ) a + z ≠ 0 := fun h =>
          (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im h; simp [QuadExt.ofF, z] at this)
        have hpow_split : (QuadExt.ofF (δ := δ) a + z) ^ d =
            (QuadExt.ofF a + z) ^ (j : ℕ) * (QuadExt.ofF a + z) ^ (d - (j : ℕ)) := by
          rw [← pow_add]; congr 1; have := j.isLt; omega
        rw [div_pow, hpow_split]; field_simp
    have hQ1S : Q₁ ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hQ1_img : ∀ j : Fin (d + 1),
        v' ⟨Q₁, hQ1S⟩ j = scale u₁ *
          ((if (j : ℕ) = 0 then (2 * z) ^ d else 0) -
            u₁.1 * (if (j : ℕ) = d then (-2 * z) ^ d else 0)) := by
      intro j
      have hnot_ex : ¬ ∃ t : F, rncPoint F (d + 1) (some t) = Q₁ := by
        rintro ⟨t, ht⟩
        exact hQ1_not_cone (ht ▸ rncPoint_mem_rationalNormalCone d (some t))
      have hsc : scaleCol ⟨Q₁, hQ1S⟩ = 1 := by dsimp [scaleCol]; rw [dite_eq_right hnot_ex]
      simp only [v', v, hsc, one_smul, Φ, LinearEquiv.ofBijective_apply]
      have hdecomp : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (Q₁ i)) =
          scale u₁ • (fun i : Fin (d + 1) => z ^ (i : ℕ)) -
          (scale u₁ * u₁.1) • (fun i : Fin (d + 1) => (-z) ^ (i : ℕ)) := by
        funext i; rw [hQ₁_ofF i]; simp [vecK]; ring
      rw [hdecomp, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mobiusCoord_apply_curve, mobiusCoord_apply_curve]
      have h1' : (z - z) ^ (j : ℕ) * (z + z) ^ (d - (j : ℕ)) =
          if (j : ℕ) = 0 then (2 * z) ^ d else 0 := by
        rw [sub_self, ← two_mul]
        by_cases hj : (j : ℕ) = 0
        · rw [ite_eq_left hj, hj, pow_zero, one_mul, Nat.sub_zero]
        · rw [ite_eq_right hj, zero_pow hj, zero_mul]
      have h2' : (-z - z) ^ (j : ℕ) * (-z + z) ^ (d - (j : ℕ)) =
          if (j : ℕ) = d then (-2 * z) ^ d else 0 := by
        rw [neg_add_cancel]
        have hnz2 : -z - z = -2 * z := by ring
        rw [hnz2]
        by_cases hj : (j : ℕ) = d
        · rw [ite_eq_left hj, hj, Nat.sub_self, pow_zero, mul_one]
        · rw [ite_eq_right hj, zero_pow (by have := j.isLt; omega), mul_zero]
      rw [h1', h2']; ring
    have hQ1_chord : v' ⟨Q₁, hQ1S⟩ ∈ endpointChordCone d := by
      intro j hj0 hjd
      rw [hQ1_img j, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    have hQ1_first : v' ⟨Q₁, hQ1S⟩ 0 ≠ 0 := by
      rw [hQ1_img 0]
      have h0d : (0 : ℕ) ≠ d := by omega
      simp only [Fin.val_zero, ite_true, h0d, ite_false, mul_zero, sub_zero]
      exact mul_ne_zero (hscale_ne u₁) (pow_ne_zero d h2z)
    have hQ1_last : v' ⟨Q₁, hQ1S⟩ (Fin.last d) ≠ 0 := by
      rw [hQ1_img (Fin.last d)]
      have hd0 : d ≠ 0 := by omega
      simp only [Fin.val_last, hd0, ite_false, ite_true, zero_sub]
      have hu10 : u₁.1 ≠ 0 := fun h => by have := u₁.2; rw [h] at this; simp [QuadExt.norm] at this
      have hneg : -2 * z = -(2 * z) := by ring
      exact mul_ne_zero (hscale_ne u₁) (neg_ne_zero.mpr (mul_ne_zero hu10
        (pow_ne_zero d (hneg ▸ neg_ne_zero.mpr h2z))))
    have hsub : Set.range v' ⊆ rationalNormalCone d ∪ endpointChordCone d := by
      rintro _ ⟨x, rfl⟩
      rcases Finset.mem_union.mp x.2 with hxT | hxQ
      · obtain ⟨P, _, hPx⟩ := Finset.mem_image.mp hxT
        left
        cases P with
        | none =>
          have hnot_ex : ¬ ∃ t : F, rncPoint F (d + 1) (some t) = x.1 := by
            rintro ⟨t, ht⟩
            exact (Option.some_ne_none t) (rncPoint_injective (by omega) (ht.trans hPx.symm))
          have hsc : scaleCol x = 1 := by dsimp [scaleCol]; rw [dite_eq_right hnot_ex]
          left
          refine ⟨1, 1, fun j => ?_⟩
          simp only [v', v, hsc, one_smul, Φ, LinearEquiv.ofBijective_apply, one_pow, mul_one]
          have hof_none : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (x.1 i)) =
              rncPoint (QuadExt F δ) (d + 1) none := by
            funext i; rw [← hPx]; simp only [rncPoint]
            by_cases hi : (i : ℕ) = d <;> simp [hi, QuadExt.ofF_one, QuadExt.ofF_zero]
          rw [hof_none, mobiusCoord_apply_inf]
        | some a =>
          left
          refine ⟨1, (QuadExt.ofF a - z) / (QuadExt.ofF a + z), fun j => ?_⟩
          have hex : ∃ t' : F, rncPoint F (d + 1) (some t') = x.1 := ⟨a, hPx⟩
          have hch : Classical.choose hex = a :=
            Option.some.inj (rncPoint_injective (by omega) ((Classical.choose_spec hex).trans hPx.symm))
          have hsc : scaleCol x = ((QuadExt.ofF a + z) ^ d)⁻¹ := by
            dsimp [scaleCol]; rw [dite_eq_left hex, hch]
          simp only [v', v, hsc, Pi.smul_apply, smul_eq_mul, Φ, LinearEquiv.ofBijective_apply, one_mul]
          have hof_rnc : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (x.1 i)) =
              (fun i : Fin (d + 1) => (QuadExt.ofF (δ := δ) a) ^ (i : ℕ)) := by
            funext i; rw [← hPx]; simp [rncPoint, QuadExt.ofF_pow]
          rw [hof_rnc, mobiusCoord_apply_curve]
          have hne : QuadExt.ofF (δ := δ) a + z ≠ 0 := fun h =>
            (one_ne_zero : (1 : F) ≠ 0) (by have := congrArg QuadExt.im h; simp [QuadExt.ofF, z] at this)
          have hpow_split : (QuadExt.ofF (δ := δ) a + z) ^ d =
              (QuadExt.ofF a + z) ^ (j : ℕ) * (QuadExt.ofF a + z) ^ (d - (j : ℕ)) := by
            rw [← pow_add]; congr 1; have := j.isLt; omega
          rw [div_pow, hpow_split]; field_simp
      · right
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ
        rcases hxQ with hx1 | hx2
        · have : x = ⟨Q₁, hQ1S⟩ := Subtype.ext hx1
          rw [this]; exact hQ1_chord
        · have hnot_ex : ¬ ∃ t : F, rncPoint F (d + 1) (some t) = x.1 := by
            rintro ⟨t, ht⟩
            exact hQ2_not_cone (hx2 ▸ ht ▸ rncPoint_mem_rationalNormalCone d (some t))
          have hsc : scaleCol x = 1 := by dsimp [scaleCol]; rw [dite_eq_right hnot_ex]
          intro j hj0 hjd
          simp only [v', v, hsc, one_smul, Φ, LinearEquiv.ofBijective_apply]
          have hdecomp : (fun i : Fin (d + 1) => QuadExt.ofF (δ := δ) (x.1 i)) =
              scale u₂ • (fun i : Fin (d + 1) => z ^ (i : ℕ)) -
              (scale u₂ * u₂.1) • (fun i : Fin (d + 1) => (-z) ^ (i : ℕ)) := by
            funext i; rw [hx2, hQ₂_ofF i]; simp [vecK]; ring
          rw [hdecomp, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, mobiusCoord_apply_curve, mobiusCoord_apply_curve]
          rw [sub_self, zero_pow (by omega), zero_mul, neg_add_cancel, zero_pow (by omega),
            mul_zero, mul_zero, mul_zero, sub_self]
    exact quadraticHull_sample_curve_and_chord hd (Set.range v') TK hTK_card hcurve hsub
      ⟨⟨Q₁, hQ1S⟩, rfl⟩ hQ1_chord hQ1_first hQ1_last

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
