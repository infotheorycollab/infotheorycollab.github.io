import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PadeAndFirstReturn
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Toeplitz & Matrix Operator-Norm Toolkit

Self-contained Mathlib proofs eliminating `LowSnrDicodeInput` (converse side),
`ImmseUpperInput`, and `MarkovCollapseInput.first_return_pade_limit`:
- Schur row-sum `ℓ₁` spectral bound `∑_i (∑_j W_{ij} v_j)² ≤ R² ∑_j v_j²` for symmetric `W`;
- Exact trace formula for products of symmetric Toeplitz matrices;
- Matrix-trace form of Lemma 3 (`matrix_pade_cs_trace`) via `Matrix.IsHermitian.spectral_theorem`;
- `m → ∞` Toeplitz Padé–Cauchy–Schwarz limit (`toeplitz_pade_limit` and `toeplitz_pade_spectral_limit`);
- Elementary stationary-process moment bounds (`defectProb_mem`, `zero_defect_rate`,
  `modAutocorr_union_bound`, `modOutCorr_ge_one_sub_two_kp`, `rate_le_two_s2_one_sub_p`).
-/

noncomputable section

open scoped BigOperators Matrix
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Schur Row-Sum Spectral Bound & Matrix-Trace Inequalities -/

/-- Schur's bound for real symmetric matrices: if `Wᵀ = W` and every row has `ℓ₁`-norm at most `R`,
then `‖W v‖₂² ≤ R² ‖v‖₂²` for every vector `v : Fin m → ℝ`. -/
theorem symm_quad_le_rowNorm_sq {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : W.IsSymm) {R : ℝ} (hR : 0 ≤ R) (hrow : ∀ i : Fin m, ∑ j : Fin m, |W i j| ≤ R)
    (v : Fin m → ℝ) :
    ∑ i : Fin m, (∑ j : Fin m, W i j * v j) ^ 2 ≤ R ^ 2 * ∑ j : Fin m, (v j) ^ 2 := by
  have hcoord : ∀ i : Fin m,
      (∑ j : Fin m, W i j * v j) ^ 2 ≤ R * ∑ j : Fin m, |W i j| * (v j) ^ 2 := by
    intro i
    have hcs : (∑ j : Fin m, Real.sqrt |W i j| * (Real.sqrt |W i j| * |v j|)) ^ 2 ≤
        (∑ j : Fin m, (Real.sqrt |W i j|) ^ 2) *
          (∑ j : Fin m, (Real.sqrt |W i j| * |v j|) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h1 : |∑ j : Fin m, W i j * v j| ≤
        ∑ j : Fin m, Real.sqrt |W i j| * (Real.sqrt |W i j| * |v j|) := by
      calc |∑ j : Fin m, W i j * v j|
          ≤ ∑ j : Fin m, |W i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |W i j| * |v j| := by simp only [abs_mul]
        _ = ∑ j : Fin m, Real.sqrt |W i j| * (Real.sqrt |W i j| * |v j|) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hsq1 : (∑ j : Fin m, W i j * v j) ^ 2 ≤
        (∑ j : Fin m, Real.sqrt |W i j| * (Real.sqrt |W i j| * |v j|)) ^ 2 := by
      rw [← sq_abs (∑ j : Fin m, W i j * v j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hA : ∑ j : Fin m, (Real.sqrt |W i j|) ^ 2 = ∑ j : Fin m, |W i j| :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
    have hB : ∑ j : Fin m, (Real.sqrt |W i j| * |v j|) ^ 2 = ∑ j : Fin m, |W i j| * (v j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hA, hB] at hcs
    have hB_nn : 0 ≤ ∑ j : Fin m, |W i j| * (v j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow i) hB_nn))
  calc ∑ i : Fin m, (∑ j : Fin m, W i j * v j) ^ 2
      ≤ ∑ i : Fin m, R * ∑ j : Fin m, |W i j| * (v j) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = R * ∑ i : Fin m, ∑ j : Fin m, |W i j| * (v j) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = R * ∑ j : Fin m, (∑ i : Fin m, |W j i|) * (v j) ^ 2 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : W i j = W j i := by
          have := congr_fun (congr_fun hW j) i
          simpa [Matrix.transpose_apply] using this
        rw [hsym]
    _ ≤ R * ∑ j : Fin m, R * (v j) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hR
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
    _ = R ^ 2 * ∑ j : Fin m, (v j) ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- Row `ℓ₁`-norm bound for a finitely supported symmetric Toeplitz matrix `toeplitzMat m w`:
if `w k = 0` for `k > L`, then every row has `ℓ₁`-norm at most `|w 0| + 2 ∑_{k=1}^L |w k|`. -/
theorem toeplitz_row_l1_le {m L : ℕ} (w : ℕ → ℝ) (hsupp : ∀ k > L, w k = 0) (i : Fin m) :
    ∑ j : Fin m, |toeplitzMat m w i j| ≤ |w 0| + 2 * ∑ k ∈ Finset.Icc 1 L, |w k| := by
  -- Split j into j = i, j < i, and j > i
  have hsplit : ∑ j : Fin m, |toeplitzMat m w i j| =
      |w 0| + (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), |w (i.val - j.val)|) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val), |w (j.val - i.val)|) := by
    have hdisj1 : Disjoint ({i} : Finset (Fin m)) (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
      simp [Finset.disjoint_left]
    have hdisj2 : Disjoint ({i} ∪ Finset.univ.filter (fun j : Fin m => j.val < i.val))
        (Finset.univ.filter (fun j : Fin m => i.val < j.val)) := by
      simp [Finset.disjoint_left]; omega
    have hunion : ({i} : Finset (Fin m)) ∪
        Finset.univ.filter (fun j : Fin m => j.val < i.val) ∪
        Finset.univ.filter (fun j : Fin m => i.val < j.val) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy j.val i.val with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    congr 1
    · congr 1
      · simp [toeplitzMat]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
        simp only [toeplitzMat, Matrix.of_apply]
        have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = i.val - j.val := by omega
        rw [habs]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hgt : i.val < j.val := (Finset.mem_filter.mp hj).2
      simp only [toeplitzMat, Matrix.of_apply]
      have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.val - i.val := by omega
      rw [habs]
  have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), |w (i.val - j.val)| ≤
      ∑ k ∈ Finset.Icc 1 L, |w k| := by
    have hinj : Set.InjOn (fun j : Fin m => i.val - j.val)
        (Finset.univ.filter (fun j : Fin m => j.val < i.val) : Set (Fin m)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : a.val < i.val := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' : b.val < i.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      exact Fin.ext (by omega)
    rw [← Finset.sum_image (f := fun k => |w k|) (fun a ha b hb h => hinj ha hb h)]
    have hsub : ∀ k ∈ Finset.image (fun j : Fin m => i.val - j.val)
        (Finset.univ.filter (fun j : Fin m => j.val < i.val)),
        k ∉ Finset.Icc 1 L → |w k| = 0 := by
      intro k hk hnot
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hk1 : 1 ≤ i.val - j.val := by omega
      have hgt : i.val - j.val > L := by
        simp only [Finset.mem_Icc] at hnot; omega
      simp [hsupp _ hgt]
    calc ∑ k ∈ Finset.image (fun j : Fin m => i.val - j.val)
            (Finset.univ.filter (fun j : Fin m => j.val < i.val)), |w k|
        = ∑ k ∈ (Finset.image (fun j : Fin m => i.val - j.val)
            (Finset.univ.filter (fun j : Fin m => j.val < i.val))) ∩ Finset.Icc 1 L, |w k| := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_
            have : k ∉ Finset.Icc 1 L := fun h => hnot (Finset.mem_inter.mpr ⟨hk, h⟩)
            exact hsub k hk this
      _ ≤ ∑ k ∈ Finset.Icc 1 L, |w k| :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
  have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val), |w (j.val - i.val)| ≤
      ∑ k ∈ Finset.Icc 1 L, |w k| := by
    have hinj : Set.InjOn (fun j : Fin m => j.val - i.val)
        (Finset.univ.filter (fun j : Fin m => i.val < j.val) : Set (Fin m)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : i.val < a.val := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' : i.val < b.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      exact Fin.ext (by omega)
    rw [← Finset.sum_image (f := fun k => |w k|) (fun a ha b hb h => hinj ha hb h)]
    have hsub : ∀ k ∈ Finset.image (fun j : Fin m => j.val - i.val)
        (Finset.univ.filter (fun j : Fin m => i.val < j.val)),
        k ∉ Finset.Icc 1 L → |w k| = 0 := by
      intro k hk hnot
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hgt : i.val < j.val := (Finset.mem_filter.mp hj).2
      have hk1 : 1 ≤ j.val - i.val := by omega
      have hgtL : j.val - i.val > L := by
        simp only [Finset.mem_Icc] at hnot; omega
      simp [hsupp _ hgtL]
    calc ∑ k ∈ Finset.image (fun j : Fin m => j.val - i.val)
            (Finset.univ.filter (fun j : Fin m => i.val < j.val)), |w k|
        = ∑ k ∈ (Finset.image (fun j : Fin m => j.val - i.val)
            (Finset.univ.filter (fun j : Fin m => i.val < j.val))) ∩ Finset.Icc 1 L, |w k| := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_
            have : k ∉ Finset.Icc 1 L := fun h => hnot (Finset.mem_inter.mpr ⟨hk, h⟩)
            exact hsub k hk this
      _ ≤ ∑ k ∈ Finset.Icc 1 L, |w k| :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
  linarith

/-- Exact trace of the product of two symmetric Toeplitz matrices:
`tr(toep(w) * toep(c)) = m w_0 c_0 + 2 ∑_{k=1}^{m-1} (m - k) w_k c_k`. -/
theorem toeplitz_trace_mul (m : ℕ) (w c : ℕ → ℝ) :
    (toeplitzMat m w * toeplitzMat m c).trace =
      (m : ℝ) * (w 0 * c 0) +
        2 * ∑ k ∈ Finset.Icc 1 (m - 1), ((m - k : ℕ) : ℝ) * (w k * c k) := by
  have htr : (toeplitzMat m w * toeplitzMat m c).trace =
      ∑ i : Fin m, ∑ j : Fin m,
        w (Int.natAbs ((i : ℤ) - (j : ℤ))) * c (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, toeplitzMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [← Int.natAbs_neg]; ring_nf
  rw [htr]
  -- Group pairs (i, j) by d = |i - j| ∈ {0, ..., m - 1}
  have hgroup : ∀ (f : ℕ → ℝ),
      (∑ i : Fin m, ∑ j : Fin m, f (Int.natAbs ((i : ℤ) - (j : ℤ)))) =
        (m : ℝ) * f 0 + 2 * ∑ k ∈ Finset.Icc 1 (m - 1), ((m - k : ℕ) : ℝ) * f k := by
    intro f
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let S := (Finset.univ : Finset (Fin m × Fin m))
    have hpart : ∑ p ∈ S, f (Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) =
        ∑ k ∈ Finset.range m, ∑ p ∈ S.filter (fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) = k), f k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin m × Fin m => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)))
          (t := Finset.range m) (fun p _ => by simp only [Finset.mem_range]; omega)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    change ∑ p ∈ S, f (Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) = _
    rw [hpart]
    rcases m with _ | m'
    · simp
    · rw [Finset.sum_range_eq_add_Ico (f := fun k => ∑ p ∈ S.filter (fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) = k), f k) (by omega : 0 < m' + 1)]
      have hIco : Finset.Ico 1 (m' + 1) = Finset.Icc 1 m' := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have hsub : m' + 1 - 1 = m' := by omega
      rw [hIco, hsub, Finset.mul_sum]
      congr 1
      · -- k = 0: diagonal pairs (i, i), cardinality m' + 1
        have hcard0 : (S.filter (fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) = 0)).card = m' + 1 := by
          have hbij : S.filter (fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) = 0) =
              Finset.univ.image (fun i : Fin (m' + 1) => (i, i)) := by
            ext ⟨a, b⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h
              have hab : (a : ℤ) - (b : ℤ) = 0 := Int.natAbs_eq_zero.mp h
              have hab' : a = b := Fin.ext (by omega)
              exact ⟨a, Prod.ext rfl hab'⟩
            · rintro ⟨i, hi⟩; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
              Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_const, hcard0, nsmul_eq_mul]
      · -- k ∈ [1, m']: pairs with i - j = k or j - i = k, cardinality 2 * (m' + 1 - k)
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m' := (Finset.mem_Icc.mp hk).2
        have hcardk : (S.filter (fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) = k)).card =
            2 * (m' + 1 - k) := by
          let A := (Finset.univ : Finset (Fin (m' + 1 - k))).image (fun j =>
            ((⟨j.val + k, by omega⟩ : Fin (m' + 1)), (⟨j.val, by omega⟩ : Fin (m' + 1))))
          let B := (Finset.univ : Finset (Fin (m' + 1 - k))).image (fun j =>
            ((⟨j.val, by omega⟩ : Fin (m' + 1)), (⟨j.val + k, by omega⟩ : Fin (m' + 1))))
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro p hpA hpB
            rcases Finset.mem_image.mp hpA with ⟨j1, _, rfl⟩
            rcases Finset.mem_image.mp hpB with ⟨j2, _, h⟩
            have h1 := congr_arg Fin.val (Prod.mk.inj h).1
            have h2 := congr_arg Fin.val (Prod.mk.inj h).2
            dsimp at h1 h2; omega
          have heq : S.filter (fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) = k) = A ∪ B := by
            ext ⟨a, b⟩
            simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image]
            constructor
            · intro h
              by_cases hab : b.val ≤ a.val
              · left; refine ⟨⟨b.val, by omega⟩, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)⟩
              · right; refine ⟨⟨a.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
            · rintro (⟨j, h⟩ | ⟨j, h⟩)
              · have h1 := congr_arg Fin.val (Prod.mk.inj h).1
                have h2 := congr_arg Fin.val (Prod.mk.inj h).2
                dsimp at h1 h2 ⊢; omega
              · have h1 := congr_arg Fin.val (Prod.mk.inj h).1
                have h2 := congr_arg Fin.val (Prod.mk.inj h).2
                dsimp at h1 h2 ⊢; omega
          have hcardA : A.card = m' + 1 - k := by
            rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
            intro j1 _ j2 _ h
            have := congr_arg Fin.val (Prod.mk.inj h).2
            exact Fin.ext (by simpa using this)
          have hcardB : B.card = m' + 1 - k := by
            rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
            intro j1 _ j2 _ h
            have := congr_arg Fin.val (Prod.mk.inj h).1
            exact Fin.ext (by simpa using this)
          rw [heq, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]; omega
        rw [Finset.sum_const, hcardk, nsmul_eq_mul]
        push_cast; ring
  exact hgroup (fun k => w k * c k)

/-! ### 2. Matrix-Trace Form of Lemma 3 & `m → ∞` Toeplitz Padé Limit -/

private lemma trace_sq_mul_diagonal {m : ℕ} (Wt : Matrix (Fin m) (Fin m) ℝ)
    (hWt_symm : Wt.IsSymm) (d : Fin m → ℝ) :
    (Wt * Wt * Matrix.diagonal d).trace = ∑ i : Fin m, d i * ∑ j : Fin m, (Wt i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsym : Wt j i = Wt i j := by
    have := congr_fun (congr_fun hWt_symm i) j
    simpa [Matrix.transpose_apply] using this
  rw [hsym, sq]

/-- Eigenbasis trace identities for a real symmetric matrix `M = U diag(λ) Uᵀ` and symmetric `W`:
with `Wt = Uᵀ W U`,
1. `∑_i λ_i = tr(M)`
2. `∑_i Wt_{ii} λ_i = tr(W M)`
3. `∑_i (1 + (2/3) λ_i) ∑_j Wt_{ij}² = tr(W²) + (2/3) tr(W² M)`
4. `tr(W² M) ≤ R_W² tr(M)` when every row of `W` has `ℓ₁`-norm `≤ R_W`
5. `tr(W² M) ≤ R_M tr(W²)` when every row of `M` has `ℓ₁`-norm `≤ R_M`. -/
theorem hermitian_trace_identities {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (hM_psd : ∀ i, 0 ≤ hM.eigenvalues i)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.IsSymm) :
    let U : Matrix (Fin m) (Fin m) ℝ := (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    let Wt : Matrix (Fin m) (Fin m) ℝ := Uᵀ * W * U
    (∑ i : Fin m, hM.eigenvalues i = M.trace) ∧
    (∑ i : Fin m, Wt i i * hM.eigenvalues i = (W * M).trace) ∧
    (∑ i : Fin m, ∑ j : Fin m, (Wt i j) ^ 2 = (W * W).trace) ∧
    (∑ i : Fin m, hM.eigenvalues i * ∑ j : Fin m, (Wt i j) ^ 2 = (W * W * M).trace) ∧
    (∑ i : Fin m, (1 + (2 / 3 : ℝ) * hM.eigenvalues i) * ∑ j : Fin m, (Wt i j) ^ 2 =
      (W * W).trace + (2 / 3 : ℝ) * (W * W * M).trace) ∧
    (∀ R_W ≥ 0, (∀ i, ∑ j, |W i j| ≤ R_W) → (W * W * M).trace ≤ R_W ^ 2 * M.trace) ∧
    (∀ R_M ≥ 0, (∀ i, ∑ j, |M i j| ≤ R_M) → (W * W * M).trace ≤ R_M * (W * W).trace) := by
  intro U Wt
  have hU_ortho_l : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_ortho_r : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hWt_symm : Wt.IsSymm := by
    simp only [Matrix.IsSymm, Wt, Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc]
  have htrM : ∑ i : Fin m, hM.eigenvalues i = M.trace := by
    conv_rhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU_ortho_l, Matrix.one_mul, Matrix.trace_diagonal]
  have htrWM : ∑ i : Fin m, Wt i i * hM.eigenvalues i = (W * M).trace := by
    have h1 : (Wt * Matrix.diagonal hM.eigenvalues).trace = ∑ i : Fin m, Wt i i * hM.eigenvalues i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    rw [← h1]
    conv_rhs => rw [hspec]
    simp only [Wt, Matrix.mul_assoc]
    calc (Uᵀ * (W * (U * Matrix.diagonal hM.eigenvalues))).trace
        = (W * (U * Matrix.diagonal hM.eigenvalues) * Uᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (W * (U * (Matrix.diagonal hM.eigenvalues * Uᵀ))).trace := by simp [Matrix.mul_assoc]
  have htrW2 : ∑ i : Fin m, ∑ j : Fin m, (Wt i j) ^ 2 = (W * W).trace := by
    have h1 : (Wt * Wt).trace = ∑ i : Fin m, ∑ j : Fin m, (Wt i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : Wt j i = Wt i j := by
        have := congr_fun (congr_fun hWt_symm i) j
        simpa [Matrix.transpose_apply] using this
      rw [hsym, sq]
    rw [← h1]
    calc (Wt * Wt).trace
        = (Uᵀ * (W * (U * Uᵀ) * W * U)).trace := by simp only [Wt, Matrix.mul_assoc]
      _ = (Uᵀ * (W * W * U)).trace := by rw [hU_ortho_r, Matrix.mul_one]
      _ = (W * W * U * Uᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (W * W * (U * Uᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (W * W).trace := by rw [hU_ortho_r, Matrix.mul_one]
  have htrW2M : ∑ i : Fin m, hM.eigenvalues i * ∑ j : Fin m, (Wt i j) ^ 2 = (W * W * M).trace := by
    rw [← trace_sq_mul_diagonal Wt hWt_symm hM.eigenvalues]
    calc (Wt * Wt * Matrix.diagonal hM.eigenvalues).trace
        = (Uᵀ * (W * (U * Uᵀ) * W * U * Matrix.diagonal hM.eigenvalues)).trace := by
            simp only [Wt, Matrix.mul_assoc]
      _ = (Uᵀ * (W * W * U * Matrix.diagonal hM.eigenvalues)).trace := by
            rw [hU_ortho_r, Matrix.mul_one]
      _ = (W * W * U * Matrix.diagonal hM.eigenvalues * Uᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (W * W * M).trace := by
            conv_rhs => rw [hspec]
            simp only [Matrix.mul_assoc]
  have hcomb : ∑ i : Fin m, (1 + (2 / 3 : ℝ) * hM.eigenvalues i) * ∑ j : Fin m, (Wt i j) ^ 2 =
      (W * W).trace + (2 / 3 : ℝ) * (W * W * M).trace := by
    calc ∑ i : Fin m, (1 + (2 / 3 : ℝ) * hM.eigenvalues i) * ∑ j : Fin m, (Wt i j) ^ 2
        = (∑ i : Fin m, ∑ j : Fin m, (Wt i j) ^ 2) +
            (2 / 3 : ℝ) * (∑ i : Fin m, hM.eigenvalues i * ∑ j : Fin m, (Wt i j) ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (W * W).trace + (2 / 3 : ℝ) * (W * W * M).trace := by rw [htrW2, htrW2M]
  refine ⟨htrM, htrWM, htrW2, htrW2M, hcomb, ?_, ?_⟩
  · -- tr(W² M) ≤ R_W² tr(M)
    intro R_W hRW hrowW
    rw [← htrW2M, ← htrM, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (R_W ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (hM_psd i)
    -- ∑_j Wt_{ij}² = ‖W u_i‖₂² ≤ R_W² ‖u_i‖₂² = R_W²
    have hnorm_u : ∑ k : Fin m, (U k i) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hU_ortho_l i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hcol_norm : ∑ j : Fin m, (Wt i j) ^ 2 = ∑ k : Fin m, (∑ l : Fin m, W k l * U l i) ^ 2 := by
      have h1 : ∑ j : Fin m, (Wt i j) ^ 2 = (Wt * Wt) i i := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsym : Wt j i = Wt i j := by
          have := congr_fun (congr_fun hWt_symm i) j
          simpa [Matrix.transpose_apply] using this
        rw [hsym, sq]
      have h2 : Wt * Wt = Uᵀ * (W * W) * U := by
        calc Wt * Wt = Uᵀ * W * (U * Uᵀ) * W * U := by simp only [Wt, Matrix.mul_assoc]
          _ = Uᵀ * (W * W) * U := by rw [hU_ortho_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, h2]
      have h3 : (Uᵀ * (W * W) * U) i i = ∑ k : Fin m, (∑ l : Fin m, W k l * U l i) ^ 2 := by
        have hWu : Uᵀ * (W * W) * U = (W * U)ᵀ * (W * U) := by
          simp only [Matrix.transpose_mul, hW.eq, Matrix.mul_assoc]
        rw [hWu]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact h3
    rw [hcol_norm]
    have hschur := symm_quad_le_rowNorm_sq W hW hRW hrowW (fun k => U k i)
    rw [hnorm_u, mul_one] at hschur
    exact hschur
  · -- tr(W² M) ≤ R_M tr(W²)
    intro R_M hRM hrowM
    rw [← htrW2M, ← htrW2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun j _ => sq_nonneg _)
    -- λ_i ≤ R_M because λ_i² = ‖M u_i‖₂² ≤ R_M² ‖u_i‖₂² = R_M²
    have hM_symm : M.IsSymm := by
      simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
    have hnorm_u : ∑ k : Fin m, (U k i) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hU_ortho_l i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hMu : ∀ k : Fin m, ∑ l : Fin m, M k l * U l i = hM.eigenvalues i * U k i := by
      intro k
      have hMU : M * U = U * Matrix.diagonal hM.eigenvalues := by
        calc M * U = (U * Matrix.diagonal hM.eigenvalues * Uᵀ) * U := by conv_lhs => rw [hspec]
          _ = U * Matrix.diagonal hM.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal hM.eigenvalues := by rw [hU_ortho_l, Matrix.mul_one]
      have hk := congr_fun (congr_fun hMU k) i
      rw [Matrix.mul_diagonal] at hk
      simpa [Matrix.mul_apply, mul_comm] using hk
    have hsq_eq : ∑ k : Fin m, (∑ l : Fin m, M k l * U l i) ^ 2 = (hM.eigenvalues i) ^ 2 := by
      have h1 : ∑ k : Fin m, (∑ l : Fin m, M k l * U l i) ^ 2 =
          ∑ k : Fin m, (hM.eigenvalues i) ^ 2 * (U k i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by rw [hMu k, mul_pow]
      rw [h1, ← Finset.mul_sum, hnorm_u, mul_one]
    have hschur := symm_quad_le_rowNorm_sq M hM_symm hRM hrowM (fun k => U k i)
    rw [hsq_eq, hnorm_u, mul_one] at hschur
    nlinarith [hM_psd i]

/-! ### 3. Elementary Stationary-Process Moment Bounds -/

/-- `0 ≤ defectProb P ≤ 1` for every stationary process `P`. -/
theorem defectProb_mem (P : StationaryProcess) :
    0 ≤ defectProb P ∧ defectProb P ≤ 1 := by
  unfold defectProb statExp
  constructor
  · refine Finset.sum_nonneg fun x _ => mul_nonneg ((P.marginal 1).nonneg x) ?_
    dsimp only; split_ifs <;> norm_num
  · calc ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (if x 0 = x 1 then 1 else 0)
        ≤ ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * 1 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((P.marginal 1).nonneg x)
          split_ifs <;> norm_num
      _ = 1 := by simp [(P.marginal 1).sum_one]

/-- Marginalizing `x_0^n` to an adjacent pair `(x_j, x_{j+1})` gives `(P.marginal 1).prob`. -/
lemma stationary_adj_pair_prob (P : StationaryProcess) {n : ℕ} (j : Fin n) (a b : Bool) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) → Bool => x j.castSucc = a ∧ x j.succ = b),
      (P.marginal n).prob x = (P.marginal 1).prob ![a, b] := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    by_cases hjm : j.val < m
    · let j' : Fin m := ⟨j.val, hjm⟩
      have hsum_snoc : ∀ (f : (Fin (m + 2) → Bool) → ℝ),
          ∑ x : Fin (m + 2) → Bool, f x =
            ∑ y : Fin (m + 1) → Bool, (f (Fin.snoc y false) + f (Fin.snoc y true)) := by
        intro f
        let e : (Fin (m + 1) → Bool) × Bool ≃ (Fin (m + 2) → Bool) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun x => (Fin.init x, x (Fin.last (m + 1)))
            left_inv := fun ⟨y, c⟩ => by simp
            right_inv := fun x => Fin.snoc_init_self x }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => by simp [e, Fintype.sum_bool, add_comm]
      rw [Finset.sum_filter, hsum_snoc]
      have hsimp : ∑ y : Fin (m + 1) → Bool,
          ((if (Fin.snoc y false : Fin (m + 2) → Bool) j.castSucc = a ∧
               (Fin.snoc y false : Fin (m + 2) → Bool) j.succ = b
            then (P.marginal (m + 1)).prob (Fin.snoc y false) else 0) +
           (if (Fin.snoc y true : Fin (m + 2) → Bool) j.castSucc = a ∧
               (Fin.snoc y true : Fin (m + 2) → Bool) j.succ = b
            then (P.marginal (m + 1)).prob (Fin.snoc y true) else 0)) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin (m + 1) → Bool => y j'.castSucc = a ∧ y j'.succ = b),
            (P.marginal m).prob y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : ∀ c : Bool, (Fin.snoc y c : Fin (m + 2) → Bool) j.castSucc = y j'.castSucc := fun c => by
          have : j.castSucc = j'.castSucc.castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        have h2 : ∀ c : Bool, (Fin.snoc y c : Fin (m + 2) → Bool) j.succ = y j'.succ := fun c => by
          have : j.succ = j'.succ.castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        simp only [h1, h2]
        split_ifs
        · exact (P.consistent_right m y).symm
        · ring
      rw [hsimp]
      exact ih j'
    · rcases m with _ | m'
      · have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        have hfilt : Finset.univ.filter (fun x : Fin 2 → Bool => x (Fin.castSucc 0) = a ∧ x (Fin.succ 0) = b) = {![a, b]} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h0, h1⟩; ext i; fin_cases i
            · exact h0
            · exact h1
          · rintro rfl; simp
        rw [hfilt, Finset.sum_singleton]
      · let j' : Fin (m' + 1) := ⟨m', by omega⟩
        have hsum_cons : ∀ (f : (Fin (m' + 3) → Bool) → ℝ),
            ∑ x : Fin (m' + 3) → Bool, f x =
              ∑ y : Fin (m' + 2) → Bool, (f (Fin.cons false y) + f (Fin.cons true y)) := by
          intro f
          let e : Bool × (Fin (m' + 2) → Bool) ≃ (Fin (m' + 3) → Bool) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun x => (x 0, Fin.tail x)
              left_inv := fun ⟨c, y⟩ => by simp
              right_inv := fun x => Fin.cons_self_tail x }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun y _ => by simp [e, Fintype.sum_bool, add_comm]
        rw [Finset.sum_filter, hsum_cons]
        have hsimp : ∑ y : Fin (m' + 2) → Bool,
            ((if (Fin.cons false y : Fin (m' + 3) → Bool) j.castSucc = a ∧
                 (Fin.cons false y : Fin (m' + 3) → Bool) j.succ = b
              then (P.marginal (m' + 2)).prob (Fin.cons false y) else 0) +
             (if (Fin.cons true y : Fin (m' + 3) → Bool) j.castSucc = a ∧
                 (Fin.cons true y : Fin (m' + 3) → Bool) j.succ = b
              then (P.marginal (m' + 2)).prob (Fin.cons true y) else 0)) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin (m' + 2) → Bool => y j'.castSucc = a ∧ y j'.succ = b),
              (P.marginal (m' + 1)).prob y := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          have h1 : ∀ c : Bool, (Fin.cons c y : Fin (m' + 3) → Bool) j.castSucc = y j'.castSucc := fun c => by
            have : j.castSucc = j'.castSucc.succ := Fin.ext (by dsimp [j']; omega)
            rw [this, Fin.cons_succ]
          have h2 : ∀ c : Bool, (Fin.cons c y : Fin (m' + 3) → Bool) j.succ = y j'.succ := fun c => by
            have : j.succ = j'.succ.succ := Fin.ext (by dsimp [j']; omega)
            rw [this, Fin.cons_succ]
          simp only [h1, h2]
          split_ifs
          · exact (P.shift_invariant (m' + 1) y).symm
          · ring
        rw [hsimp]
        exact ih j'

/-- If `defectProb P = 0`, then `dicodeInfoRate σsq P = 0` (eliminates `zero_defect_rate`). -/
theorem zero_defect_rate_proved (G : GallagerBlockInput) {σsq : ℝ} (hσ : 0 < σsq)
    (P : StationaryProcess) (hp : defectProb P = 0) :
    dicodeInfoRate σsq P = 0 := by
  have hp_eq : ∀ a : Bool, (P.marginal 1).prob ![a, a] = 0 := by
    intro a
    unfold defectProb statExp at hp
    have hnn : ∀ x : Fin 2 → Bool,
        0 ≤ (P.marginal 1).prob x * (if x 0 = x 1 then 1 else 0) :=
      fun x => mul_nonneg ((P.marginal 1).nonneg x) (by split_ifs <;> norm_num)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hp ![a, a] (Finset.mem_univ _)
    simpa using h0
  have hmi_le : ∀ n : ℕ, blockMI (-1) σsq (P.marginal (n + 1)) ≤ Real.log 2 := by
    intro n
    let w1 : Fin (n + 2) → Bool := fun i => decide (i.val % 2 = 0)
    let w2 : Fin (n + 2) → Bool := fun i => decide (i.val % 2 = 1)
    apply G.blockMI_le_log2_of_two_words (-1) σsq (P.marginal (n + 1)) w1 w2 hσ
    intro x hx1 hx2
    have hex : ∃ j : Fin (n + 1), x j.castSucc = x j.succ := by
      by_contra hall
      push Not at hall
      have halt : ∀ (k : ℕ) (hk : k < n + 2), x ⟨k, hk⟩ = if k % 2 = 0 then x 0 else !(x 0) := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hne := hall ⟨k, by omega⟩
          change x ⟨k, by omega⟩ ≠ x ⟨k + 1, hk⟩ at hne
          by_cases hpar : k % 2 = 0
          · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
            simp only [hpar, ↓reduceIte] at hprev
            simp only [hpar1, ↓reduceIte]
            cases hxk1 : x ⟨k + 1, hk⟩ <;> cases hx0 : x 0 <;> simp [hxk1, hx0, hprev] at hne ⊢
          · have hpar1 : (k + 1) % 2 = 0 := by omega
            simp only [hpar, ↓reduceIte] at hprev
            simp only [hpar1, ↓reduceIte]
            cases hxk1 : x ⟨k + 1, hk⟩ <;> cases hx0 : x 0 <;> simp [hxk1, hx0, hprev] at hne ⊢
      cases hx0 : x 0
      · apply hx2; ext i; have := halt i.val i.isLt; rw [hx0] at this; simp only [w2]
        by_cases h0 : i.val % 2 = 0
        · have h1 : i.val % 2 ≠ 1 := by omega
          simpa [h0, h1] using this
        · have h1 : i.val % 2 = 1 := by omega
          simpa [h0, h1] using this
      · apply hx1; ext i; have := halt i.val i.isLt; rw [hx0] at this; simp only [w1]
        by_cases h0 : i.val % 2 = 0 <;> simpa [h0] using this
    rcases hex with ⟨j, hj⟩
    have hsum := stationary_adj_pair_prob P j (x j.castSucc) (x j.castSucc)
    rw [hp_eq (x j.castSucc)] at hsum
    have hmem : x ∈ Finset.univ.filter
        (fun y : Fin (n + 2) → Bool => y j.castSucc = x j.castSucc ∧ y j.succ = x j.castSucc) := by
      simp [hj]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (P.marginal (n + 1)).nonneg y)).mp hsum x hmem
  apply le_antisymm
  · have hbdd : BddBelow (Set.range (fun n : ℕ => blockMI (-1) σsq (P.marginal (n + 1)) / ((n + 1) : ℝ))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (G.blockMI_nonneg (-1) σsq _ hσ) (by positivity)⟩
    have hle : ∀ n : ℕ, dicodeInfoRate σsq P ≤ Real.log 2 / ((n + 1) : ℝ) := fun n =>
      (ciInf_le hbdd n).trans (div_le_div_of_nonneg_right (hmi_le n) (by positivity))
    have hlim : Tendsto (fun n : ℕ => Real.log 2 / ((n + 1) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (Real.log 2)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hle)
  · apply le_ciInf
    intro n
    exact div_nonneg (G.blockMI_nonneg (-1) σsq _ hσ) (by positivity)

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
