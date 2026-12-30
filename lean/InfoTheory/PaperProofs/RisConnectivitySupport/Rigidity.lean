import Mathlib
import InfoTheory.PaperProofs.RisConnectivitySupport.Defs
import InfoTheory.PaperProofs.RisConnectivitySupport.BinaryRank
import InfoTheory.PaperProofs.RisConnectivitySupport.UniformLoss
import InfoTheory.PaperProofs.RisConnectivitySupport.RigiditySurface

/-!
# Universal Equality and Generic Infinitesimal Rigidity (Theorem 2, Sections IV-B & IV-C)

This module proves:
1. `surfaceApprox_iff_genRank_eq` (Section IV-B): surface approximation is equivalent to
   equality of generic ranks of `Φ_U : C ↦ C U` on `G` and on `K_N`.
2. `genRank_eq_iff_genericallyRigid` (Section IV-C): eliminating the diagonal yields
   `rank Φ_U = N + rank R(p)`, proving the Gross–Sullivant rank correspondence directly.
3. `theorem2_exact_rigidity`: `∀ H0 F Gmat, C_G(P) = C_*(P) ↔ IsGenericallyRigid G q`.
4. `theorem2_finite_attainment`: any missing edge admits a realization where `C_*(P)` is
   finitely attained on `K_N` while no finite setting on `G` attains `C_*(P)`.
-/

open scoped Matrix ComplexOrder InnerProductSpace Classical
open Matrix

namespace InfoTheory.PaperProofs.RisConnectivity

attribute [local instance] Complex.partialOrder

/-! ### Part 4: Generic rank test including limiting settings (Section IV-B) -/

/-- Basis element of `GraphSymmSet G` indexed by `PhysicalIndex G`:
`e_a e_aᵀ` for a port `a`, and `e_a e_bᵀ + e_b e_aᵀ` for an oriented edge `(a, b)`. -/
def symmBasis {N : ℕ} (G : SimpleGraph (Fin N)) (idx : PhysicalIndex G) :
    Matrix (Fin N) (Fin N) ℝ :=
  match idx with
  | Sum.inl a => fun i j => if i = a ∧ j = a then 1 else 0
  | Sum.inr e => fun i j => if (i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1) then 1 else 0

lemma symmBasis_mem {N : ℕ} (G : SimpleGraph (Fin N)) (idx : PhysicalIndex G) :
    symmBasis G idx ∈ GraphSymmSet G := by
  cases idx with
  | inl a =>
    refine ⟨?_, fun i j hij _ => ?_⟩
    · rw [Matrix.IsSymm]; ext i j; rw [Matrix.transpose_apply]; simp [symmBasis, and_comm]
    · simp [symmBasis]; intro hi hj; exact hij (hi.trans hj.symm)
  | inr e =>
    refine ⟨?_, fun i j hij hnot => ?_⟩
    · rw [Matrix.IsSymm]; ext i j; rw [Matrix.transpose_apply]; simp [symmBasis, or_comm, and_comm]
    · simp only [symmBasis, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_and]
      refine ⟨fun hi hj => hnot (hi ▸ hj ▸ e.2.2), fun hi hj => hnot (hi ▸ hj ▸ e.2.2.symm)⟩

/-- Reconstruction coordinates of `C ∈ GraphSymmSet G` in `symmBasis G`. -/
def symmCoords {N : ℕ} (G : SimpleGraph (Fin N)) (C : Matrix (Fin N) (Fin N) ℝ)
    (idx : PhysicalIndex G) : ℝ :=
  match idx with
  | Sum.inl a => C a a
  | Sum.inr e => C e.1.1 e.1.2

lemma sum_symmCoords_smul_symmBasis {N : ℕ} (G : SimpleGraph (Fin N))
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C ∈ GraphSymmSet G) :
    ∑ idx : PhysicalIndex G, symmCoords G C idx • symmBasis G idx = C := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_sum_type]
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  simp only [symmBasis, symmCoords]
  by_cases hij : i = j
  · subst hij
    have h1 : ∑ a : Fin N, C a a * (if i = a ∧ i = a then (1 : ℝ) else 0) = C i i := by
      simp
    have h2 : ∑ e : OrientedEdge G,
        C e.1.1 e.1.2 * (if (i = e.1.1 ∧ i = e.1.2) ∨ (i = e.1.2 ∧ i = e.1.1) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
      split_ifs with h
      · exfalso
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
      · simp
    rw [h1, h2, add_zero]
  · have h1 : ∑ a : Fin N, C a a * (if i = a ∧ j = a then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij
      · simp
    rw [h1, zero_add]
    by_cases hadj : G.Adj i j
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · let e0 : OrientedEdge G := ⟨(i, j), hlt, hadj⟩
        rw [Finset.sum_eq_single e0]
        · simp [e0]
        · intro e _ hne
          split_ifs with h
          · exfalso; apply hne
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Subtype.ext (Prod.ext h1.symm h2.symm)
            · exact absurd (h1 ▸ h2 ▸ e.2.1) (not_lt.mpr hlt.le)
          · simp
        · intro h; exact absurd (Finset.mem_univ e0) h
      · let e0 : OrientedEdge G := ⟨(j, i), hgt, hadj.symm⟩
        rw [Finset.sum_eq_single e0]
        · simp only [e0, true_and, and_true, or_true, ↓reduceIte, mul_one]
          exact congrFun (congrFun hC.1 i) j
        · intro e _ hne
          split_ifs with h
          · exfalso; apply hne
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd (h1 ▸ h2 ▸ e.2.1) (not_lt.mpr hgt.le)
            · exact Subtype.ext (Prod.ext h2.symm h1.symm)
          · simp
        · intro h; exact absurd (Finset.mem_univ e0) h
    · rw [hC.2 i j hij hadj]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with h
      · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hadj (h1 ▸ h2 ▸ e.2.2)
        · exact hadj (h1 ▸ h2 ▸ e.2.2.symm)
      · simp

/-- Matrix representation of `Φ_U : C ↦ C * U` for `U : Matrix (Fin N) (Fin k) ℝ`. -/
def phiMat {N k : ℕ} (G : SimpleGraph (Fin N)) (U : Matrix (Fin N) (Fin k) ℝ) :
    Matrix (Fin N × Fin k) (PhysicalIndex G) ℝ :=
  fun ij idx => (symmBasis G idx * U) ij.1 ij.2

lemma phiMat_mulVec_eq {N k : ℕ} (G : SimpleGraph (Fin N)) (U : Matrix (Fin N) (Fin k) ℝ)
    (c : PhysicalIndex G → ℝ) (i : Fin N) (j : Fin k) :
    (phiMat G U).mulVec c (i, j) =
    ((∑ idx : PhysicalIndex G, c idx • symmBasis G idx) * U) i j := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul, phiMat, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro idx _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro l _
  ring

lemma mem_range_phiMat_iff {N k : ℕ} (G : SimpleGraph (Fin N)) (U : Matrix (Fin N) (Fin k) ℝ)
    (V : Matrix (Fin N) (Fin k) ℝ) :
    (∃ c, (phiMat G U).mulVec c = fun ij => V ij.1 ij.2) ↔
    ∃ C ∈ GraphSymmSet G, C * U = V := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨∑ idx, c idx • symmBasis G idx, ?_, ?_⟩
    · refine ⟨?_, fun i j hij hnot => ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_sum]
        apply Finset.sum_congr rfl; intro idx _
        rw [Matrix.transpose_smul, (symmBasis_mem G idx).1]
      · rw [Matrix.sum_apply]
        apply Finset.sum_eq_zero; intro idx _
        rw [Matrix.smul_apply, (symmBasis_mem G idx).2 i j hij hnot, smul_zero]
    · ext i j
      have := congrFun hc (i, j)
      rw [phiMat_mulVec_eq] at this
      exact this
  · rintro ⟨C, hC, rfl⟩
    refine ⟨symmCoords G C, ?_⟩
    ext ⟨i, j⟩
    rw [phiMat_mulVec_eq, sum_symmCoords_smul_symmBasis G hC]

/-- Canonical rank of `phiMat G U` independent of the `Fintype (PhysicalIndex G)` instance. -/
noncomputable def phiMatRank {N k : ℕ} (G : SimpleGraph (Fin N)) (U : Matrix (Fin N) (Fin k) ℝ) : ℕ :=
  (phiMat G U).rank

lemma phiMatRank_eq_rank {N k : ℕ} (G : SimpleGraph (Fin N)) [inst : Fintype (PhysicalIndex G)]
    (U : Matrix (Fin N) (Fin k) ℝ) :
    phiMatRank G U = (phiMat G U).rank := by
  unfold phiMatRank Matrix.rank
  apply congrArg (fun S : Submodule ℝ (Fin N × Fin k → ℝ) => Module.finrank ℝ S)
  ext v
  constructor <;> rintro ⟨c, rfl⟩ <;> refine ⟨c, ?_⟩ <;> ext ij <;>
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] <;>
    exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

/-- Generic (maximum) rank of `Φ_U` over all `U : Matrix (Fin N) (Fin k) ℝ`. -/
noncomputable def genRankPhi {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  sSup { r : ℕ | ∃ U : Matrix (Fin N) (Fin k) ℝ, phiMatRank G U = r }

lemma genRankPhi_bddAbove {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) :
    BddAbove { r : ℕ | ∃ U : Matrix (Fin N) (Fin k) ℝ, phiMatRank G U = r } := by
  refine ⟨N * k, ?_⟩
  rintro r ⟨U, rfl⟩
  have h : Module.finrank ℝ (LinearMap.range (phiMat G U).mulVecLin) ≤
      Module.finrank ℝ (Fin N × Fin k → ℝ) := Submodule.finrank_le _
  simpa [phiMatRank, Matrix.rank, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using h

lemma phiMat_rank_le_genRankPhi {N k : ℕ} (G : SimpleGraph (Fin N))
    (U : Matrix (Fin N) (Fin k) ℝ) : phiMatRank G U ≤ genRankPhi G k :=
  le_csSup (genRankPhi_bddAbove G k) ⟨U, rfl⟩

lemma exists_max_phiMat_rank {N k : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ U : Matrix (Fin N) (Fin k) ℝ, phiMatRank G U = genRankPhi G k := by
  have hne : { r : ℕ | ∃ U : Matrix (Fin N) (Fin k) ℝ, phiMatRank G U = r }.Nonempty :=
    ⟨phiMatRank G 0, 0, rfl⟩
  exact Nat.sSup_mem hne (genRankPhi_bddAbove G k)

/-- Polynomial entry of `phiMat G U` as a linear polynomial in the entries of `U`. -/
noncomputable def phiMatPoly {N k : ℕ} (G : SimpleGraph (Fin N)) :
    Matrix (Fin N × Fin k) (PhysicalIndex G) (MvPolynomial (Fin N × Fin k) ℝ) :=
  fun ij idx => ∑ a : Fin N, MvPolynomial.C (symmBasis G idx ij.1 a) * MvPolynomial.X (a, ij.2)

lemma eval_phiMatPoly {N k : ℕ} (G : SimpleGraph (Fin N)) (U : Matrix (Fin N) (Fin k) ℝ) :
    (phiMatPoly G).map (MvPolynomial.eval (fun p => U p.1 p.2)) = phiMat G U := by
  apply Matrix.ext; intro ij idx
  simp [phiMatPoly, phiMat, Matrix.mul_apply]

/-- Density of the non-vanishing locus of a nonzero multivariate polynomial on `ℝ^σ`:
given `P(U₀) ≠ 0`, arbitrarily close to any `U` there is `U'` with `P(U') ≠ 0`. -/
lemma exists_near_mvPoly_ne_zero {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (U₀ U : σ → ℝ) (hP : MvPolynomial.eval U₀ P ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U' : σ → ℝ, (∀ s, |U' s - U s| < ε) ∧ MvPolynomial.eval U' P ≠ 0 := by
  let q : Polynomial ℝ :=
    MvPolynomial.aeval (fun s => Polynomial.C (U s) + Polynomial.X * Polynomial.C (U₀ s - U s)) P
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (fun s => U s + t * (U₀ s - U s)) P := by
    intro t
    change (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℝ) q = _
    dsimp only [q]
    rw [← AlgHom.comp_apply]
    have h2 : (Polynomial.aeval t).comp
        (MvPolynomial.aeval (fun s => Polynomial.C (U s) + Polynomial.X * Polynomial.C (U₀ s - U s))) =
        MvPolynomial.aeval (fun s => U s + t * (U₀ s - U s)) := by
      ext s; simp
    exact congrArg (fun f : MvPolynomial σ ℝ →ₐ[ℝ] ℝ => f P) h2
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 := hq_eval 1
    rw [h0, Polynomial.eval_zero] at h1
    have hU0 : (fun s => U s + 1 * (U₀ s - U s)) = U₀ := by ext s; ring
    rw [hU0] at h1
    exact hP h1.symm
  let M : ℝ := ∑ s : σ, |U₀ s - U s| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hfin : (q.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, ht_mem, ht_nroot⟩ := (hinf.diff hfin).nonempty
  have hqt : q.eval t ≠ 0 := by
    intro h0
    exact ht_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))
  refine ⟨fun s => U s + t * (U₀ s - U s), fun s => ?_, ?_⟩
  · have hle : |U₀ s - U s| ≤ ∑ s' : σ, |U₀ s' - U s'| :=
      Finset.single_le_sum (f := fun s' => |U₀ s' - U s'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    calc |(U s + t * (U₀ s - U s)) - U s|
        = |t| * |U₀ s - U s| := by rw [add_sub_cancel_left, abs_mul]
      _ = t * |U₀ s - U s| := by rw [abs_of_pos ht_mem.1]
      _ < δ * M := by
            have h1 : t * |U₀ s - U s| ≤ t * M := mul_le_mul_of_nonneg_left (by linarith) ht_mem.1.le
            have h2 : t * M < δ * M := mul_lt_mul_of_pos_right ht_mem.2 hM
            linarith
      _ = ε := div_mul_cancel₀ ε hM.ne'
  · rw [← hq_eval t]; exact hqt

/-- Combine complex `N × m` matrix `W` into real `N × (2 * m)` matrix `[Re W | Im W]`. -/
def realImagMat {N m : ℕ} (W : Matrix (Fin N) (Fin m) ℂ) : Matrix (Fin N) (Fin (2 * m)) ℝ :=
  fun i j =>
    if h : j.1 < m then (W i ⟨j.1, h⟩).re
    else (W i ⟨j.1 - m, by omega⟩).im

/-- Inverse of `realImagMat`: assemble complex `N × m` matrix from real `N × (2 * m)` matrix. -/
def fromRealImagMat {N m : ℕ} (U : Matrix (Fin N) (Fin (2 * m)) ℝ) : Matrix (Fin N) (Fin m) ℂ :=
  fun i j => ⟨U i ⟨j.1, by omega⟩, U i ⟨j.1 + m, by omega⟩⟩

lemma realImagMat_fromRealImagMat {N m : ℕ} (U : Matrix (Fin N) (Fin (2 * m)) ℝ) :
    realImagMat (fromRealImagMat U) = U := by
  ext i j
  simp only [realImagMat, fromRealImagMat]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

lemma fromRealImagMat_realImagMat {N m : ℕ} (W : Matrix (Fin N) (Fin m) ℂ) :
    fromRealImagMat (realImagMat W) = W := by
  apply Matrix.ext; intro i j
  apply Complex.ext
  · simp [fromRealImagMat, realImagMat, j.2]
  · simp [fromRealImagMat, realImagMat, show ¬ (j.1 + m < m) by omega]

lemma realImagMat_mul_ofReal {N m : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (W : Matrix (Fin N) (Fin m) ℂ) :
    realImagMat (ofRealMat C * W) = C * realImagMat W := by
  ext i j
  simp only [realImagMat, Matrix.mul_apply, ofRealMat]
  split_ifs with h
  · rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro a _
    simp [Complex.mul_re]
  · rw [Complex.im_sum]; apply Finset.sum_congr rfl; intro a _
    simp [Complex.mul_im]

lemma scattering_mul_eq_of_real_mul_eq {N m : ℕ}
    {C B : Matrix (Fin N) (Fin N) ℝ} (hC : C.IsSymm) (hB : B.IsSymm)
    (W : Matrix (Fin N) (Fin m) ℂ) (hCW : ofRealMat C * W = ofRealMat B * W) :
    scattering C * ((1 + Complex.I • ofRealMat B) * W) = (1 - Complex.I • ofRealMat B) * W := by
  have h1 : (1 + Complex.I • ofRealMat C) * W = (1 + Complex.I • ofRealMat B) * W := by
    simp [Matrix.add_mul, Matrix.smul_mul, hCW]
  have h2 : (1 - Complex.I • ofRealMat C) * W = (1 - Complex.I • ofRealMat B) * W := by
    simp [Matrix.sub_mul, Matrix.smul_mul, hCW]
  rw [← h1, ← h2, scattering_eq_cayley hC, Matrix.mul_assoc,
      ← Matrix.mul_assoc (resolvent C) (1 + Complex.I • ofRealMat C) W,
      resolvent_mul_one_add_I hC, Matrix.one_mul]

private lemma tendsto_sum_finset_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuous rank-preserving projection lemma: if `phiMat G U_n` has a fixed `r`-column
submatrix `L(U_n)` whose limit `L(U)` has full column rank `r = genRankPhi G k`, and
`v_n = (phiMat G U_n).mulVec c_n → v`, then `v` lies in the column space of `phiMat G U`. -/
lemma limit_mem_range_phiMat_of_max_rank {N k : ℕ} (G : SimpleGraph (Fin N))
    (U : Matrix (Fin N) (Fin k) ℝ) (hU : phiMatRank G U = genRankPhi G k)
    (Useq : ℕ → Matrix (Fin N) (Fin k) ℝ)
    (hUseq : Filter.Tendsto Useq Filter.atTop (nhds U))
    (cseq : ℕ → PhysicalIndex G → ℝ)
    (v : Fin N × Fin k → ℝ)
    (hv : Filter.Tendsto (fun n => (phiMat G (Useq n)).mulVec (cseq n)) Filter.atTop (nhds v)) :
    ∃ c, (phiMat G U).mulVec c = v := by
  set r := genRankPhi G k
  have hge : r ≤ (phiMat G U).rank := by rw [← phiMatRank_eq_rank]; exact hU.symm.le
  obtain ⟨rowIdx, colIdx, hdet⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero' (phiMat G U) r).mp hge
  let L : Matrix (Fin N) (Fin k) ℝ → Matrix (Fin N × Fin k) (Fin r) ℝ :=
    fun U' => (phiMat G U').submatrix id colIdx
  have hLU_inj : Function.Injective (L U).mulVec := by
    intro w₁ w₂ hw
    suffices h0 : ∀ w, (L U).mulVec w = 0 → w = 0 by
      exact sub_eq_zero.mp (h0 (w₁ - w₂) (by rw [Matrix.mulVec_sub, hw, sub_self]))
    intro w hw0
    have hsub0 : ((phiMat G U).submatrix rowIdx colIdx).mulVec w = 0 := by
      ext i
      have := congrFun hw0 (rowIdx i)
      simpa [L, Matrix.mulVec, dotProduct] using this
    have hu := isUnit_iff_ne_zero.mpr hdet
    have h1 := congrArg ((phiMat G U).submatrix rowIdx colIdx)⁻¹.mulVec hsub0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hGram_det : ((L U)ᵀ * L U).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hnorm : dotProduct ((L U).mulVec w) ((L U).mulVec w) = 0 := by
      have h1 : dotProduct ((L U).mulVec w) ((L U).mulVec w) =
          dotProduct w (((L U)ᵀ * L U).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro a _
        ring
      rw [h1, hw0, dotProduct_zero]
    have hLw0 : (L U).mulVec w = 0 := by
      ext p
      have hsq : ∑ q : Fin N × Fin k, ((L U).mulVec w q) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hnorm
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq p (Finset.mem_univ p))
    exact hw_ne (hLU_inj (by rw [hLw0, Matrix.mulVec_zero]))
  have hL_cont : Continuous L := by
    change Continuous (fun U' => (fun ij j => L U' ij j : (Fin N × Fin k) → Fin r → ℝ))
    rw [continuous_pi_iff]; intro ij
    rw [continuous_pi_iff]; intro j
    simp only [L, Matrix.submatrix_apply, id_eq, phiMat, Matrix.mul_apply]
    have hent : ∀ a, Continuous (fun U' : Matrix (Fin N) (Fin k) ℝ => U' a ij.2) :=
      fun a => continuous_apply_apply a ij.2
    fun_prop
  have hGram_cont : Continuous (fun U' => (L U')ᵀ * L U') := by
    change Continuous (fun U' => (fun i j => ((L U')ᵀ * L U') i j : Fin r → Fin r → ℝ))
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hent : ∀ ab c, Continuous (fun U' : Matrix (Fin N) (Fin k) ℝ => L U' ab c) :=
      fun ab c => (continuous_apply_apply ab c).comp hL_cont
    fun_prop
  have hdet_cont : Continuous (fun U' => ((L U')ᵀ * L U').det) :=
    hGram_cont.matrix_det
  have hev_det : ∀ᶠ n in Filter.atTop, ((L (Useq n))ᵀ * L (Useq n)).det ≠ 0 := by
    have h1 : Filter.Tendsto (fun n => ((L (Useq n))ᵀ * L (Useq n)).det)
        Filter.atTop (nhds ((L U)ᵀ * L U).det) :=
      hdet_cont.continuousAt.tendsto.comp hUseq
    exact h1.eventually (isOpen_ne.mem_nhds hGram_det)
  let Pproj : Matrix (Fin N) (Fin k) ℝ → Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ :=
    fun U' => L U' * ((L U')ᵀ * L U')⁻¹ * (L U')ᵀ
  have hfix : ∀ᶠ n in Filter.atTop,
      (Pproj (Useq n)).mulVec ((phiMat G (Useq n)).mulVec (cseq n)) =
      (phiMat G (Useq n)).mulVec (cseq n) := by
    filter_upwards [hev_det] with n hn
    have hL_inj_n : Function.Injective (L (Useq n)).mulVec := by
      intro w₁ w₂ hw
      have h1 : ((L (Useq n))ᵀ * L (Useq n)).mulVec (w₁ - w₂) = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hw, sub_self, Matrix.mulVec_zero]
      have h2 := congrArg ((L (Useq n))ᵀ * L (Useq n))⁻¹.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact sub_eq_zero.mp h2
    let R_L := LinearMap.range (L (Useq n)).mulVecLin
    let R_phi := LinearMap.range (phiMat G (Useq n)).mulVecLin
    have hle_sub : R_L ≤ R_phi := by
      rintro x ⟨w, rfl⟩
      refine ⟨fun idx => ∑ j : Fin r, if colIdx j = idx then w j else 0, ?_⟩
      ext ij
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, L, Matrix.submatrix_apply, id_eq]
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp
    have hdim_L : Module.finrank ℝ R_L = r := by
      rw [LinearMap.finrank_range_of_inj hL_inj_n, Module.finrank_pi, Fintype.card_fin]
    have hdim_phi : Module.finrank ℝ R_phi ≤ r := by
      change (phiMat G (Useq n)).rank ≤ r
      rw [← phiMatRank_eq_rank]
      exact phiMat_rank_le_genRankPhi G (Useq n)
    have heq_sub : R_L = R_phi :=
      Submodule.eq_of_le_of_finrank_le hle_sub (by rw [hdim_L]; exact hdim_phi)
    have hmem : (phiMat G (Useq n)).mulVec (cseq n) ∈ R_L := by
      rw [heq_sub]; exact ⟨cseq n, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    simp only [Matrix.mulVecLin_apply] at hw
    rw [← hw]
    have hmat_id : Pproj (Useq n) * L (Useq n) = L (Useq n) := by
      simp only [Pproj]
      calc L (Useq n) * ((L (Useq n))ᵀ * L (Useq n))⁻¹ * (L (Useq n))ᵀ * L (Useq n)
          = L (Useq n) * (((L (Useq n))ᵀ * L (Useq n))⁻¹ * ((L (Useq n))ᵀ * L (Useq n))) := by
              simp only [Matrix.mul_assoc]
        _ = L (Useq n) * (1 : Matrix (Fin r) (Fin r) ℝ) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)]
        _ = L (Useq n) := Matrix.mul_one _
    rw [Matrix.mulVec_mulVec, hmat_id]
  have hPproj_contAt : ContinuousAt Pproj U := by
    have hinv_cont : ContinuousAt (fun U' => ((L U')ᵀ * L U')⁻¹) U := by
      have h1 : ∀ M : Matrix (Fin r) (Fin r) ℝ, M⁻¹ = (M.det)⁻¹ • M.adjugate := fun M => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp_rw [h1]
      change ContinuousAt (fun U' => (fun i j => (((L U')ᵀ * L U').det)⁻¹ * ((L U')ᵀ * L U').adjugate i j :
        Fin r → Fin r → ℝ)) U
      rw [continuousAt_pi]; intro i
      rw [continuousAt_pi]; intro j
      exact (hdet_cont.continuousAt.inv₀ hGram_det).mul
        ((continuous_apply_apply i j).comp hGram_cont.matrix_adjugate).continuousAt
    have hcont_mul1 : ContinuousAt (fun U' => L U' * ((L U')ᵀ * L U')⁻¹) U := by
      change ContinuousAt (fun U' => (fun ij j => (L U' * ((L U')ᵀ * L U')⁻¹) ij j : (Fin N × Fin k) → Fin r → ℝ)) U
      rw [continuousAt_pi]; intro ij
      rw [continuousAt_pi]; intro j
      simp only [Matrix.mul_apply]
      have hL_at : ∀ a, ContinuousAt (fun U' => L U' ij a) U :=
        fun a => ((continuous_apply_apply ij a).comp hL_cont).continuousAt
      have hinv_at : ∀ a, ContinuousAt (fun U' => ((L U')ᵀ * L U')⁻¹ a j) U :=
        fun a => (continuous_apply_apply a j).continuousAt.comp hinv_cont
      exact tendsto_sum_finset_real _ fun a _ => (hL_at a).mul (hinv_at a)
    change ContinuousAt (fun U' => (fun ij₁ ij₂ => (L U' * ((L U')ᵀ * L U')⁻¹ * (L U')ᵀ) ij₁ ij₂ :
      (Fin N × Fin k) → (Fin N × Fin k) → ℝ)) U
    rw [continuousAt_pi]; intro ij₁
    rw [continuousAt_pi]; intro ij₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h1_at : ∀ a, ContinuousAt (fun U' => (L U' * ((L U')ᵀ * L U')⁻¹) ij₁ a) U :=
      fun a => (continuous_apply_apply ij₁ a).continuousAt.comp hcont_mul1
    have h2_at : ∀ a, ContinuousAt (fun U' => L U' ij₂ a) U :=
      fun a => ((continuous_apply_apply ij₂ a).comp hL_cont).continuousAt
    exact tendsto_sum_finset_real _ fun a _ => (h1_at a).mul (h2_at a)
  have hlim_lhs : Filter.Tendsto
      (fun n => (Pproj (Useq n)).mulVec ((phiMat G (Useq n)).mulVec (cseq n)))
      Filter.atTop (nhds ((Pproj U).mulVec v)) := by
    have hP_tend : Filter.Tendsto (fun n => Pproj (Useq n)) Filter.atTop (nhds (Pproj U)) :=
      hPproj_contAt.tendsto.comp hUseq
    rw [tendsto_pi_nhds]; intro ij
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_sum_finset_real _ fun ab _ => ?_
    have h1 : Filter.Tendsto (fun n => Pproj (Useq n) ij ab) Filter.atTop (nhds (Pproj U ij ab)) :=
      (continuous_apply_apply ij ab).continuousAt.tendsto.comp hP_tend
    have h2 : Filter.Tendsto (fun n => (phiMat G (Useq n)).mulVec (cseq n) ab) Filter.atTop (nhds (v ab)) :=
      (continuous_apply ab).continuousAt.tendsto.comp hv
    exact h1.mul h2
  have hv_eq : (Pproj U).mulVec v = v :=
    tendsto_nhds_unique hlim_lhs (Filter.Tendsto.congr' (by filter_upwards [hfix] with n hn; exact hn.symm) hv)
  set w : Fin r → ℝ := (((L U)ᵀ * L U)⁻¹ * (L U)ᵀ).mulVec v
  refine ⟨fun idx => ∑ j : Fin r, if colIdx j = idx then w j else 0, ?_⟩
  rw [← hv_eq]
  ext ij
  have hLw : (Pproj U).mulVec v = (L U).mulVec w := by
    simp [Pproj, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hLw]
  simp only [Matrix.mulVec, dotProduct, L, Matrix.submatrix_apply, id_eq]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp

/-- Section IV-B: `SurfaceApprox G m ↔ genRankPhi G (2 * m) = genRankPhi ⊤ (2 * m)`. -/
lemma surfaceApprox_iff_genRank_eq {N m : ℕ} (G : SimpleGraph (Fin N)) :
    SurfaceApprox G m ↔ genRankPhi G (2 * m) = genRankPhi (⊤ : SimpleGraph (Fin N)) (2 * m) := by
  constructor
  · intro happrox
    apply le_antisymm
    · obtain ⟨U, hU⟩ := exists_max_phiMat_rank (k := 2 * m) G
      rw [← hU]
      have hle : phiMatRank G U ≤ phiMatRank (⊤ : SimpleGraph (Fin N)) U := by
        rw [phiMatRank_eq_rank, phiMatRank_eq_rank]
        apply Submodule.finrank_mono
        rintro v ⟨c, rfl⟩
        have hmem : ∃ C ∈ GraphSymmSet G, C * U = fun i j => (phiMat G U).mulVec c (i, j) :=
          (mem_range_phiMat_iff G U _).mp ⟨c, rfl⟩
        obtain ⟨C, hC, hCU⟩ := hmem
        have hCtop : C ∈ GraphSymmSet (⊤ : SimpleGraph (Fin N)) :=
          ⟨hC.1, fun i j hij h => absurd (by simp [hij]) h⟩
        obtain ⟨c', hc'⟩ := (mem_range_phiMat_iff (⊤ : SimpleGraph (Fin N)) U _).mpr ⟨C, hCtop, hCU⟩
        refine ⟨c', ?_⟩
        ext ⟨i, j⟩
        simp only [Matrix.mulVecLin_apply]
        rw [← congrFun hc' (i, j)]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
      exact le_trans hle (phiMat_rank_le_genRankPhi ⊤ U)
    · by_contra hlt
      push Not at hlt
      obtain ⟨U₁, hU₁⟩ := exists_max_phiMat_rank (k := 2 * m) G
      obtain ⟨U₂, hU₂⟩ := exists_max_phiMat_rank (k := 2 * m) (⊤ : SimpleGraph (Fin N))
      obtain ⟨r1, c1, hd1⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero' (phiMat G U₁) (genRankPhi G (2 * m))).mp
        (by rw [← phiMatRank_eq_rank]; exact hU₁.symm.le)
      obtain ⟨r2, c2, hd2⟩ := (rank_ge_iff_exists_submatrix_det_ne_zero' (phiMat (⊤ : SimpleGraph (Fin N)) U₂) (genRankPhi (⊤ : SimpleGraph (Fin N)) (2 * m))).mp
        (by rw [← phiMatRank_eq_rank]; exact hU₂.symm.le)
      let P1 : MvPolynomial (Fin N × Fin (2 * m)) ℝ := ((phiMatPoly G).submatrix r1 c1).det
      let P2 : MvPolynomial (Fin N × Fin (2 * m)) ℝ := ((phiMatPoly (⊤ : SimpleGraph (Fin N))).submatrix r2 c2).det
      have hP1 : MvPolynomial.eval (fun p => U₁ p.1 p.2) P1 ≠ 0 := by
        have h1 : MvPolynomial.eval (fun p => U₁ p.1 p.2) P1 = ((phiMat G U₁).submatrix r1 c1).det := by
          dsimp only [P1]; rw [← det_map_eq]; congr 1; ext i j
          exact congrFun (congrFun (eval_phiMatPoly G U₁) (r1 i)) (c1 j)
        rw [h1]; exact hd1
      have hP2 : MvPolynomial.eval (fun p => U₂ p.1 p.2) P2 ≠ 0 := by
        have h2 : MvPolynomial.eval (fun p => U₂ p.1 p.2) P2 = ((phiMat (⊤ : SimpleGraph (Fin N)) U₂).submatrix r2 c2).det := by
          dsimp only [P2]; rw [← det_map_eq]; congr 1; ext i j
          exact congrFun (congrFun (eval_phiMatPoly (⊤ : SimpleGraph (Fin N)) U₂) (r2 i)) (c2 j)
        rw [h2]; exact hd2
      have hP1_cont : Continuous (fun u : Fin N × Fin (2 * m) → ℝ => MvPolynomial.eval u P1) :=
        MvPolynomial.continuous_eval P1
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hP1_cont) (fun p => U₁ p.1 p.2) hP1
      obtain ⟨u0, hu0_close, hu0_P2⟩ := exists_near_mvPoly_ne_zero P2 (fun p => U₂ p.1 p.2) (fun p => U₁ p.1 p.2) hP2 hδ
      have hu0_P1 : MvPolynomial.eval u0 P1 ≠ 0 := by
        apply hδ_ball
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro p; simpa [Real.dist_eq] using hu0_close p
      let U : Matrix (Fin N) (Fin (2 * m)) ℝ := fun i j => u0 (i, j)
      have hrankG : phiMatRank G U = genRankPhi G (2 * m) := by
        apply le_antisymm (phiMat_rank_le_genRankPhi G U)
        rw [phiMatRank_eq_rank, rank_ge_iff_exists_submatrix_det_ne_zero']
        refine ⟨r1, c1, ?_⟩
        have h1 : MvPolynomial.eval u0 P1 = ((phiMat G U).submatrix r1 c1).det := by
          dsimp only [P1]; rw [← det_map_eq]; congr 1; ext i j
          exact congrFun (congrFun (eval_phiMatPoly G U) (r1 i)) (c1 j)
        rw [← h1]; exact hu0_P1
      have hrankTop : phiMatRank (⊤ : SimpleGraph (Fin N)) U = genRankPhi (⊤ : SimpleGraph (Fin N)) (2 * m) := by
        apply le_antisymm (phiMat_rank_le_genRankPhi ⊤ U)
        rw [phiMatRank_eq_rank, rank_ge_iff_exists_submatrix_det_ne_zero']
        refine ⟨r2, c2, ?_⟩
        have h2 : MvPolynomial.eval u0 P2 = ((phiMat (⊤ : SimpleGraph (Fin N)) U).submatrix r2 c2).det := by
          dsimp only [P2]; rw [← det_map_eq]; congr 1; ext i j
          exact congrFun (congrFun (eval_phiMatPoly (⊤ : SimpleGraph (Fin N)) U) (r2 i)) (c2 j)
        rw [← h2]; exact hu0_P2
      have hnot_le : ¬ LinearMap.range (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVecLin ≤
          LinearMap.range (phiMat G U).mulVecLin := by
        intro hle
        have hdim := Submodule.finrank_mono hle
        change (phiMat (⊤ : SimpleGraph (Fin N)) U).rank ≤ (phiMat G U).rank at hdim
        rw [← phiMatRank_eq_rank, ← phiMatRank_eq_rank] at hdim
        omega
      rw [SetLike.not_le_iff_exists] at hnot_le
      obtain ⟨v, ⟨cB, rfl⟩, hv_not⟩ := hnot_le
      obtain ⟨B, hB, hBU⟩ := (mem_range_phiMat_iff (⊤ : SimpleGraph (Fin N)) U
        (fun i j => (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVec cB (i, j))).mp
        ⟨cB, by
          ext ⟨i, j⟩
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)⟩
      let W : Matrix (Fin N) (Fin m) ℂ := fromRealImagMat U
      let X : Matrix (Fin N) (Fin m) ℂ := (1 + Complex.I • ofRealMat B) * W
      let Y : Matrix (Fin N) (Fin m) ℂ := (1 - Complex.I • ofRealMat B) * W
      have hTBX : scattering B * X = Y :=
        scattering_mul_eq_of_real_mul_eq hB.1 hB.1 W rfl
      have hseq : ∀ n : ℕ, ∃ C ∈ GraphSymmSet G,
          opNorm (scattering C * X - Y) < 1 / ((n : ℝ) + 1) := by
        intro n
        rw [← hTBX]
        exact happrox B hB.1 X (1 / ((n : ℝ) + 1)) (by positivity)
      choose Cseq hCseq hCnorm using hseq
      let Yseq : ℕ → Matrix (Fin N) (Fin m) ℂ := fun n => scattering (Cseq n) * X
      let Wseq : ℕ → Matrix (Fin N) (Fin m) ℂ := fun n => (1 / 2 : ℂ) • (X + Yseq n)
      let Useq : ℕ → Matrix (Fin N) (Fin (2 * m)) ℝ := fun n => realImagMat (Wseq n)
      have hY_tend : Filter.Tendsto Yseq Filter.atTop (nhds Y) := by
        refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hε
        refine ⟨N0, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 : ‖(Yseq n - Y) i j‖ ≤ opNorm (Yseq n - Y) := norm_entry_le_opNorm _ i j
        have h2 : opNorm (Yseq n - Y) < 1 / ((n : ℝ) + 1) := hCnorm n
        have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N0 : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact lt_of_le_of_lt (le_trans h1 h2.le) (lt_of_le_of_lt h3 hN0)
      have hW_eq : (1 / 2 : ℂ) • (X + Y) = W := by
        ext i j
        simp only [X, Y, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_apply,
          Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring
      have hW_tend : Filter.Tendsto Wseq Filter.atTop (nhds W) := by
        rw [← hW_eq]
        refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
        have hYij : Filter.Tendsto (fun n => Yseq n i j) Filter.atTop (nhds (Y i j)) :=
          (continuous_apply_apply i j).continuousAt.tendsto.comp hY_tend
        simpa [Wseq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add] using
          (hYij.const_add (X i j)).const_mul (1 / 2 : ℂ)
      have hcont_ri : Continuous (realImagMat (N := N) (m := m)) := by
        change Continuous (fun W' => (fun i j => realImagMat W' i j : Fin N → Fin (2 * m) → ℝ))
        rw [continuous_pi_iff]; intro i
        rw [continuous_pi_iff]; intro j
        simp only [realImagMat]
        split_ifs with h
        · exact Complex.continuous_re.comp (continuous_apply_apply i (⟨j.1, h⟩ : Fin m))
        · exact Complex.continuous_im.comp (continuous_apply_apply i (⟨j.1 - m, by omega⟩ : Fin m))
      have hU_tend : Filter.Tendsto Useq Filter.atTop (nhds U) := by
        have h1 : realImagMat W = U := realImagMat_fromRealImagMat U
        rw [← h1]
        exact hcont_ri.continuousAt.tendsto.comp hW_tend
      have hCW_eq : ∀ n, ofRealMat (Cseq n) * Wseq n = (-(Complex.I / 2)) • (X - Yseq n) := by
        intro n
        have hT := scattering_eq_cayley (hCseq n).1
        set Z : Matrix (Fin N) (Fin m) ℂ := resolvent (Cseq n) * X
        have hXZ : (1 + Complex.I • ofRealMat (Cseq n)) * Z = X := by
          rw [← Matrix.mul_assoc, one_add_I_mul_resolvent (hCseq n).1, Matrix.one_mul]
        have hYZ : (1 - Complex.I • ofRealMat (Cseq n)) * Z = Yseq n := by
          simp only [Yseq, Z, hT, Matrix.mul_assoc]
        have hW_is_Z : Wseq n = Z := by
          ext i j
          have h1 := congrFun (congrFun hXZ i) j
          have h2 := congrFun (congrFun hYZ i) j
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.add_apply,
            Matrix.sub_apply] at h1 h2
          simp only [Wseq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← h1, ← h2]
          ring
        rw [hW_is_Z]
        ext i j
        have h1 := congrFun (congrFun hXZ i) j
        have h2 := congrFun (congrFun hYZ i) j
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← h1, ← h2]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hBW_eq : (-(Complex.I / 2)) • (X - Y) = ofRealMat B * W := by
        ext i j
        simp only [X, Y, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hCU_tend : Filter.Tendsto (fun n => Cseq n * Useq n) Filter.atTop (nhds (B * U)) := by
        have h1 : ∀ n, Cseq n * Useq n = realImagMat ((-(Complex.I / 2)) • (X - Yseq n)) := by
          intro n; rw [← hCW_eq n, realImagMat_mul_ofReal]
        have h2 : B * U = realImagMat ((-(Complex.I / 2)) • (X - Y)) := by
          rw [hBW_eq, realImagMat_mul_ofReal, realImagMat_fromRealImagMat]
        simp_rw [h1]; rw [h2]
        have hsub_tend : Filter.Tendsto (fun n => (-(Complex.I / 2)) • (X - Yseq n)) Filter.atTop
            (nhds ((-(Complex.I / 2)) • (X - Y))) := by
          refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
          have hYij : Filter.Tendsto (fun n => Yseq n i j) Filter.atTop (nhds (Y i j)) :=
            (continuous_apply_apply i j).continuousAt.tendsto.comp hY_tend
          simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
            (hYij.const_sub (X i j)).const_mul (-(Complex.I / 2))
        exact hcont_ri.continuousAt.tendsto.comp hsub_tend
      let cseq : ℕ → PhysicalIndex G → ℝ := fun n => symmCoords G (Cseq n)
      have hv_tend : Filter.Tendsto (fun n => (phiMat G (Useq n)).mulVec (cseq n))
          Filter.atTop (nhds (fun ij : Fin N × Fin (2 * m) => (B * U) ij.1 ij.2)) := by
        have heq_fn : (fun n => (phiMat G (Useq n)).mulVec (cseq n)) =
            fun n ij => (Cseq n * Useq n) ij.1 ij.2 := by
          ext n ⟨i, j⟩
          rw [phiMat_mulVec_eq, sum_symmCoords_smul_symmBasis G (hCseq n)]
        rw [heq_fn, tendsto_pi_nhds]
        intro ⟨i, j⟩
        exact (continuous_apply_apply i j).continuousAt.tendsto.comp hCU_tend
      obtain ⟨c, hc⟩ := limit_mem_range_phiMat_of_max_rank G U hrankG Useq hU_tend cseq _ hv_tend
      apply hv_not
      refine ⟨c, ?_⟩
      ext ⟨i, j⟩
      have h1 := congrFun hc (i, j)
      have h2 := congrFun (congrFun hBU i) j
      simpa [Matrix.mulVecLin_apply] using h1.trans h2
  · intro hrank_eq B hB X ε hε
    obtain ⟨U₀, hU₀⟩ := exists_max_phiMat_rank (k := 2 * m) G
    obtain ⟨r1, c1, hd1⟩ :=
      (rank_ge_iff_exists_submatrix_det_ne_zero' (phiMat G U₀) (genRankPhi G (2 * m))).mp
        (by rw [← phiMatRank_eq_rank]; exact hU₀.symm.le)
    let P1 : MvPolynomial (Fin N × Fin (2 * m)) ℝ := ((phiMatPoly G).submatrix r1 c1).det
    have hP1 : MvPolynomial.eval (fun p => U₀ p.1 p.2) P1 ≠ 0 := by
      have h1 : MvPolynomial.eval (fun p => U₀ p.1 p.2) P1 = ((phiMat G U₀).submatrix r1 c1).det := by
        dsimp only [P1]; rw [← det_map_eq]; congr 1; ext i j
        exact congrFun (congrFun (eval_phiMatPoly G U₀) (r1 i)) (c1 j)
      rw [h1]; exact hd1
    let W : Matrix (Fin N) (Fin m) ℂ := resolvent B * X
    let U : Matrix (Fin N) (Fin (2 * m)) ℝ := realImagMat W
    have hX_eq : (1 + Complex.I • ofRealMat B) * W = X := by
      rw [← Matrix.mul_assoc, one_add_I_mul_resolvent hB, Matrix.one_mul]
    let Lnorm : ℝ := opNorm (1 + Complex.I • ofRealMat B)
    have hdenom : 0 < 2 * (Lnorm + 1) * (2 * ((N : ℝ) * (m : ℝ) + 1)) := by
      have : 0 ≤ Lnorm := opNorm_nonneg _
      positivity
    let δ : ℝ := ε / (2 * (Lnorm + 1) * (2 * ((N : ℝ) * (m : ℝ) + 1)))
    have hδ : 0 < δ := div_pos hε hdenom
    obtain ⟨u', hu'_close, hu'_P1⟩ := exists_near_mvPoly_ne_zero P1 (fun p => U₀ p.1 p.2) (fun p => U p.1 p.2) hP1 hδ
    let U' : Matrix (Fin N) (Fin (2 * m)) ℝ := fun i j => u' (i, j)
    have hrankG' : phiMatRank G U' = genRankPhi G (2 * m) := by
      apply le_antisymm (phiMat_rank_le_genRankPhi G U')
      rw [phiMatRank_eq_rank, rank_ge_iff_exists_submatrix_det_ne_zero']
      refine ⟨r1, c1, ?_⟩
      have h1 : MvPolynomial.eval u' P1 = ((phiMat G U').submatrix r1 c1).det := by
        dsimp only [P1]; rw [← det_map_eq]; congr 1; ext i j
        exact congrFun (congrFun (eval_phiMatPoly G U') (r1 i)) (c1 j)
      rw [← h1]; exact hu'_P1
    have hle_sub : LinearMap.range (phiMat G U').mulVecLin ≤
        LinearMap.range (phiMat (⊤ : SimpleGraph (Fin N)) U').mulVecLin := by
      rintro v ⟨c, rfl⟩
      obtain ⟨C, hC, hCU⟩ := (mem_range_phiMat_iff G U' (fun i j => (phiMat G U').mulVec c (i, j))).mp ⟨c, rfl⟩
      have hCtop : C ∈ GraphSymmSet (⊤ : SimpleGraph (Fin N)) :=
        ⟨hC.1, fun i j hij h => absurd (by simp [hij]) h⟩
      obtain ⟨c', hc'⟩ := (mem_range_phiMat_iff (⊤ : SimpleGraph (Fin N)) U' _).mpr ⟨C, hCtop, hCU⟩
      refine ⟨c', ?_⟩
      ext ⟨i, j⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← congrFun hc' (i, j)]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    have heq_sub : LinearMap.range (phiMat G U').mulVecLin =
        LinearMap.range (phiMat (⊤ : SimpleGraph (Fin N)) U').mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_le hle_sub
      change (phiMat (⊤ : SimpleGraph (Fin N)) U').rank ≤ (phiMat G U').rank
      rw [← phiMatRank_eq_rank, ← phiMatRank_eq_rank, hrankG', hrank_eq]
      exact phiMat_rank_le_genRankPhi ⊤ U'
    have hBtop : B ∈ GraphSymmSet (⊤ : SimpleGraph (Fin N)) :=
      ⟨hB, fun i j hij h => absurd (by simp [hij]) h⟩
    obtain ⟨cB, hcB⟩ := (mem_range_phiMat_iff (⊤ : SimpleGraph (Fin N)) U' (B * U')).mpr ⟨B, hBtop, rfl⟩
    have hmemG : (fun ij : Fin N × Fin (2 * m) => (B * U') ij.1 ij.2) ∈
        LinearMap.range (phiMat G U').mulVecLin := by
      rw [heq_sub]
      refine ⟨cB, ?_⟩
      ext ij
      rw [← congrFun hcB ij]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    obtain ⟨cC, hcC⟩ := hmemG
    obtain ⟨C, hC, hCU'⟩ := (mem_range_phiMat_iff G U' (B * U')).mp ⟨cC, hcC⟩
    let W' : Matrix (Fin N) (Fin m) ℂ := fromRealImagMat U'
    have hCW' : ofRealMat C * W' = ofRealMat B * W' := by
      have h1 : realImagMat (ofRealMat C * W') = realImagMat (ofRealMat B * W') := by
        rw [realImagMat_mul_ofReal, realImagMat_mul_ofReal, realImagMat_fromRealImagMat]
        exact hCU'
      rw [← fromRealImagMat_realImagMat (ofRealMat C * W'),
          ← fromRealImagMat_realImagMat (ofRealMat B * W'), h1]
    let X' : Matrix (Fin N) (Fin m) ℂ := (1 + Complex.I • ofRealMat B) * W'
    let Y' : Matrix (Fin N) (Fin m) ℂ := (1 - Complex.I • ofRealMat B) * W'
    have hTCX' : scattering C * X' = Y' :=
      scattering_mul_eq_of_real_mul_eq hC.1 hB W' hCW'
    have hTBX' : scattering B * X' = Y' :=
      scattering_mul_eq_of_real_mul_eq hB hB W' rfl
    refine ⟨C, hC, ?_⟩
    have hdiff_eq : scattering C * X - scattering B * X =
        scattering C * (X - X') + scattering B * (X' - X) := by
      have h1 : scattering C * X' - scattering B * X' = 0 := by rw [hTCX', hTBX', sub_self]
      calc scattering C * X - scattering B * X
          = (scattering C * X - scattering C * X') + (scattering B * X' - scattering B * X) := by
              rw [← sub_zero (scattering C * X - scattering B * X), ← h1]; abel
        _ = scattering C * (X - X') + scattering B * (X' - X) := by
              rw [Matrix.mul_sub, Matrix.mul_sub]
    have hXdiff_le : opNorm (X' - X) < ε / 2 := by
      have hWdiff : opNorm (W' - W) ≤ 2 * ((N : ℝ) * (m : ℝ)) * δ := by
        calc opNorm (W' - W)
            ≤ ∑ i : Fin N, ∑ j : Fin m, ‖(W' - W) i j‖ := opNorm_le_sum_norm _
          _ ≤ ∑ _i : Fin N, ∑ _j : Fin m, (2 * δ) := by
                apply Finset.sum_le_sum; intro i _
                apply Finset.sum_le_sum; intro j _
                have hre : |(W' i j - W i j).re| < δ := by
                  have := hu'_close (i, ⟨j.1, by omega⟩)
                  simpa [W', U', U, fromRealImagMat, realImagMat, j.2] using this
                have him : |(W' i j - W i j).im| < δ := by
                  have := hu'_close (i, ⟨j.1 + m, by omega⟩)
                  simpa [W', U', U, fromRealImagMat, realImagMat, show ¬ (j.1 + m < m) by omega] using this
                calc ‖W' i j - W i j‖
                    ≤ |(W' i j - W i j).re| + |(W' i j - W i j).im| := Complex.norm_le_abs_re_add_abs_im _
                  _ ≤ δ + δ := by linarith
                  _ = 2 * δ := by ring
          _ = 2 * ((N : ℝ) * (m : ℝ)) * δ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      have hXeq : X' - X = (1 + Complex.I • ofRealMat B) * (W' - W) := by
        rw [Matrix.mul_sub, hX_eq]
      rw [hXeq]
      calc opNorm ((1 + Complex.I • ofRealMat B) * (W' - W))
          ≤ Lnorm * opNorm (W' - W) := opNorm_mul_le _ _
        _ ≤ Lnorm * (2 * ((N : ℝ) * (m : ℝ)) * δ) :=
              mul_le_mul_of_nonneg_left hWdiff (opNorm_nonneg _)
        _ < (Lnorm + 1) * (2 * ((N : ℝ) * (m : ℝ) + 1) * δ) := by
              have hLnn : 0 ≤ Lnorm := opNorm_nonneg _
              have hpos : 0 < 2 * ((N : ℝ) * (m : ℝ) + 1) * δ := by positivity
              have h1 : Lnorm * (2 * ((N : ℝ) * (m : ℝ)) * δ) ≤
                  Lnorm * (2 * ((N : ℝ) * (m : ℝ) + 1) * δ) := by
                apply mul_le_mul_of_nonneg_left _ hLnn
                have h3 : 2 * ((N : ℝ) * (m : ℝ)) ≤ 2 * ((N : ℝ) * (m : ℝ) + 1) := by linarith
                exact mul_le_mul_of_nonneg_right h3 hδ.le
              have h2 : Lnorm * (2 * ((N : ℝ) * (m : ℝ) + 1) * δ) <
                  (Lnorm + 1) * (2 * ((N : ℝ) * (m : ℝ) + 1) * δ) :=
                mul_lt_mul_of_pos_right (lt_add_one Lnorm) hpos
              exact lt_of_le_of_lt h1 h2
        _ = ε / 2 := by
              have hL1 : Lnorm + 1 ≠ 0 := by
                have := opNorm_nonneg (1 + Complex.I • ofRealMat B)
                linarith
              have hNM1 : (N : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
              dsimp only [δ]
              field_simp [hL1, hNM1]
    have hnorm_neg : opNorm (X - X') = opNorm (X' - X) := by
      have hneg : X - X' = -(X' - X) := by abel
      rw [hneg, opNorm_neg]
    rw [hdiff_eq]
    calc opNorm (scattering C * (X - X') + scattering B * (X' - X))
        ≤ opNorm (scattering C * (X - X')) + opNorm (scattering B * (X' - X)) := opNorm_add_le _ _
      _ ≤ opNorm (scattering C) * opNorm (X - X') + opNorm (scattering B) * opNorm (X' - X) :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
      _ ≤ 1 * opNorm (X - X') + 1 * opNorm (X' - X) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (scattering_opNorm_le_one hC.1) (opNorm_nonneg _))
              (mul_le_mul_of_nonneg_right (scattering_opNorm_le_one hB) (opNorm_nonneg _))
      _ = 2 * opNorm (X' - X) := by rw [hnorm_neg]; ring
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring

/-! ### Part 5: Eliminating the diagonal & Gross–Sullivant rank identity (Section IV-C) -/

/-- Exact rank identity for normalized configurations: if `U₀ : Matrix (Fin N) (Fin (q + 1)) ℝ`
has nonzero first column (`∀ a, U₀ a 0 ≠ 0`), then for `p a k = U₀ a k.succ / U₀ a 0`,
`rank (phiMat G U₀) = N + rank (rigidityMatrix G q p)`. -/
lemma rank_phiMat_eq_add_rigidity_rank {N q : ℕ} (G : SimpleGraph (Fin N))
    (U₀ : Matrix (Fin N) (Fin (q + 1)) ℝ) (hU₀ : ∀ a : Fin N, U₀ a 0 ≠ 0) :
    (phiMat G U₀).rank =
      N + (rigidityMatrix G q (fun a k => U₀ a k.succ / U₀ a 0)).rank := by
  let p : Fin N → Fin q → ℝ := fun a k => U₀ a k.succ / U₀ a 0
  let d : Fin N → ℝ := fun a => U₀ a 0
  have hd : ∀ a, d a ≠ 0 := hU₀
  -- Invertible diagonal scaling on PhysicalIndex G → ℝ
  let scale : PhysicalIndex G → ℝ := fun idx =>
    match idx with
    | Sum.inl a => d a * d a
    | Sum.inr e => d e.1.1 * d e.1.2
  have hscale_ne : ∀ idx, scale idx ≠ 0 := fun idx => by
    cases idx with
    | inl a => exact mul_ne_zero (hd a) (hd a)
    | inr e => exact mul_ne_zero (hd e.1.1) (hd e.1.2)
  let domScaleInv : (PhysicalIndex G → ℝ) ≃ₗ[ℝ] (PhysicalIndex G → ℝ) :=
    { toFun := fun c idx => (scale idx)⁻¹ * c idx
      invFun := fun c idx => scale idx * c idx
      map_add' := fun c₁ c₂ => by ext idx; simp [mul_add]
      map_smul' := fun r c => by ext idx; simp [mul_left_comm]
      left_inv := fun c => by ext idx; simp [mul_inv_cancel_left₀ (hscale_ne idx)]
      right_inv := fun c => by ext idx; simp [inv_mul_cancel_left₀ (hscale_ne idx)] }
  let codEquiv : ((Fin N × Fin (q + 1)) → ℝ) ≃ₗ[ℝ] ((Fin N × Fin (q + 1)) → ℝ) :=
    { toFun := fun v ij =>
        Fin.cases (d ij.1 * v (ij.1, 0))
          (fun k => d ij.1 * v (ij.1, k.succ) - d ij.1 * v (ij.1, 0) * p ij.1 k) ij.2
      invFun := fun w ij =>
        Fin.cases ((d ij.1)⁻¹ * w (ij.1, 0))
          (fun k => (d ij.1)⁻¹ * (w (ij.1, k.succ) + w (ij.1, 0) * p ij.1 k)) ij.2
      map_add' := fun v₁ v₂ => by
        ext ⟨a, j⟩; refine Fin.cases ?_ (fun k => ?_) j <;> simp <;> ring
      map_smul' := fun r v => by
        ext ⟨a, j⟩; refine Fin.cases ?_ (fun k => ?_) j <;> simp <;> ring
      left_inv := fun v => by
        ext ⟨a, j⟩
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [inv_mul_cancel_left₀ (hd a)]
        · simp only [Fin.cases_succ, Fin.cases_zero]
          field_simp [hd a]; ring
      right_inv := fun w => by
        ext ⟨a, j⟩
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [mul_inv_cancel_left₀ (hd a)]
        · simp only [Fin.cases_succ, Fin.cases_zero]
          field_simp [hd a]; ring }
  let T : (PhysicalIndex G → ℝ) →ₗ[ℝ] ((Fin N × Fin (q + 1)) → ℝ) :=
    codEquiv.toLinearMap.comp ((phiMat G U₀).mulVecLin.comp domScaleInv.toLinearMap)
  have hrank_T : Module.finrank ℝ (LinearMap.range T) = (phiMat G U₀).rank := by
    change Module.finrank ℝ (LinearMap.range (codEquiv.toLinearMap.comp
      ((phiMat G U₀).mulVecLin.comp domScaleInv.toLinearMap))) =
      Module.finrank ℝ (LinearMap.range (phiMat G U₀).mulVecLin)
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact LinearEquiv.finrank_map_eq codEquiv _
  have hmul_inl : ∀ (a b : Fin N) (j : Fin (q + 1)),
      (symmBasis G (Sum.inl b) * U₀) a j = if a = b then U₀ a j else 0 := by
    intro a b j
    rw [Matrix.mul_apply]
    simp only [symmBasis]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
      apply Finset.sum_eq_zero; intro c _; simp [hab]
  have hmul_inr : ∀ (a : Fin N) (e : OrientedEdge G) (j : Fin (q + 1)),
      (symmBasis G (Sum.inr e) * U₀) a j =
      if a = e.1.1 then U₀ e.1.2 j else if a = e.1.2 then U₀ e.1.1 j else 0 := by
    intro a e j
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
    rw [Matrix.mul_apply]
    simp only [symmBasis]
    split_ifs with h1 h2
    · subst h1
      rw [Finset.sum_eq_single e.1.2]
      · simp
      · intro b _ hb; simp [hb, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · subst h2
      rw [Finset.sum_eq_single e.1.1]
      · simp
      · intro b _ hb; simp [hb, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero; intro b _; simp [h1, h2]
  have hT_zero : ∀ c (a : Fin N),
      T c (a, 0) = c (Sum.inl a) + ∑ e : OrientedEdge G,
        c (Sum.inr e) * (if a = e.1.1 ∨ a = e.1.2 then 1 else 0) := by
    intro c a
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, codEquiv, domScaleInv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, phiMat, Fintype.sum_sum_type, scale]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single a]
      · rw [hmul_inl a a 0, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        change d a * (d a * ((d a * d a)⁻¹ * c (Sum.inl a))) = c (Sum.inl a)
        field_simp [hd a]
      · intro b _ hba; rw [hmul_inl a b 0, ite_eq_right_iff.mpr (fun h => absurd h.symm hba)]; ring
      · intro h; exact absurd (Finset.mem_univ a) h
    · apply Finset.sum_congr rfl; intro e _
      rw [hmul_inr a e 0]
      by_cases h1 : a = e.1.1
      · subst h1
        simp only [↓reduceIte, true_or]
        change d e.1.1 * (d e.1.2 * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) = c (Sum.inr e) * 1
        field_simp [hd e.1.1, hd e.1.2]
      · by_cases h2 : a = e.1.2
        · subst h2
          simp only [h1, ↓reduceIte, or_true]
          change d e.1.2 * (d e.1.1 * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) = c (Sum.inr e) * 1
          field_simp [hd e.1.1, hd e.1.2]
        · simp [h1, h2]
  have hT_succ : ∀ c (a : Fin N) (k : Fin q),
      T c (a, k.succ) = - ((rigidityMatrix G q p)ᵀ.mulVec (fun e => c (Sum.inr e))) (a, k) := by
    intro c a k
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, codEquiv, domScaleInv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, phiMat, Fintype.sum_sum_type, scale,
      Matrix.transpose_apply, rigidityMatrix]
    rw [mul_add, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul]
    have hdiag :
        ∑ b : Fin N, d a * ((symmBasis G (Sum.inl b) * U₀) a k.succ * ((d b * d b)⁻¹ * c (Sum.inl b))) -
        ∑ b : Fin N, d a * ((symmBasis G (Sum.inl b) * U₀) a 0 * ((d b * d b)⁻¹ * c (Sum.inl b))) * p a k = 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro b _
      rw [hmul_inl a b k.succ, hmul_inl a b 0]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hp : d a * p a k = U₀ a k.succ := mul_div_cancel₀ _ (hd a)
        change d a * (U₀ a k.succ * ((d a * d a)⁻¹ * c (Sum.inl a))) -
          d a * (d a * ((d a * d a)⁻¹ * c (Sum.inl a))) * p a k = 0
        rw [← hp]; ring
      · simp [hab]
    have hrearr :
        (∑ b : Fin N, d a * ((symmBasis G (Sum.inl b) * U₀) a k.succ * ((d b * d b)⁻¹ * c (Sum.inl b))) +
         ∑ e : OrientedEdge G, d a * ((symmBasis G (Sum.inr e) * U₀) a k.succ * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e)))) -
        (∑ b : Fin N, d a * ((symmBasis G (Sum.inl b) * U₀) a 0 * ((d b * d b)⁻¹ * c (Sum.inl b))) * p a k +
         ∑ e : OrientedEdge G, d a * ((symmBasis G (Sum.inr e) * U₀) a 0 * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) * p a k) =
        (∑ b : Fin N, d a * ((symmBasis G (Sum.inl b) * U₀) a k.succ * ((d b * d b)⁻¹ * c (Sum.inl b))) -
         ∑ b : Fin N, d a * ((symmBasis G (Sum.inl b) * U₀) a 0 * ((d b * d b)⁻¹ * c (Sum.inl b))) * p a k) +
        ∑ e : OrientedEdge G, (d a * ((symmBasis G (Sum.inr e) * U₀) a k.succ * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) -
         d a * ((symmBasis G (Sum.inr e) * U₀) a 0 * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) * p a k) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrearr, hdiag, zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [hmul_inr a e k.succ, hmul_inr a e 0]
    split_ifs with h1 h2
    · subst h1
      have hU2 : U₀ e.1.2 k.succ = d e.1.2 * p e.1.2 k := (mul_div_cancel₀ _ (hd e.1.2)).symm
      rw [hU2]
      change d e.1.1 * (d e.1.2 * p e.1.2 k * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) -
        d e.1.1 * (d e.1.2 * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) * p e.1.1 k =
        -((p e.1.1 k - p e.1.2 k) * c (Sum.inr e))
      field_simp [hd e.1.1, hd e.1.2]; ring
    · subst h2
      have hU1 : U₀ e.1.1 k.succ = d e.1.1 * p e.1.1 k := (mul_div_cancel₀ _ (hd e.1.1)).symm
      rw [hU1]
      change d e.1.2 * (d e.1.1 * p e.1.1 k * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) -
        d e.1.2 * (d e.1.1 * ((d e.1.1 * d e.1.2)⁻¹ * c (Sum.inr e))) * p e.1.2 k =
        -((p e.1.2 k - p e.1.1 k) * c (Sum.inr e))
      field_simp [hd e.1.1, hd e.1.2]; ring
    · ring
  let splitCod : ((Fin N × Fin (q + 1)) → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin N × Fin q → ℝ) :=
    { toFun := fun w => (fun a => w (a, 0), fun ak => w (ak.1, ak.2.succ))
      invFun := fun vw ij => Fin.cases (vw.1 ij.1) (fun k => vw.2 (ij.1, k)) ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        ext ⟨a, j⟩; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
      right_inv := fun ⟨v, w⟩ => rfl }
  let Rneg : (OrientedEdge G → ℝ) →ₗ[ℝ] (Fin N × Fin q → ℝ) := -(rigidityMatrix G q p)ᵀ.mulVecLin
  have hrange_split :
      Submodule.map splitCod.toLinearMap (LinearMap.range T) =
      Submodule.prod (⊤ : Submodule ℝ (Fin N → ℝ)) (LinearMap.range Rneg) := by
    ext ⟨v, w⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hvw⟩
      refine ⟨fun e => c (Sum.inr e), ?_⟩
      have hw : (splitCod (T c)).2 = w := congrArg Prod.snd hvw
      rw [← hw]
      ext ⟨a, k⟩
      simp only [splitCod, Rneg, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.neg_apply, Pi.neg_apply, Matrix.mulVecLin_apply, hT_succ]
    · rintro ⟨cE, hcE⟩
      let c : PhysicalIndex G → ℝ := fun idx =>
        match idx with
        | Sum.inl a => v a - ∑ e : OrientedEdge G, cE e * (if a = e.1.1 ∨ a = e.1.2 then 1 else 0)
        | Sum.inr e => cE e
      refine ⟨T c, ⟨c, rfl⟩, Prod.ext ?_ ?_⟩
      · ext a; simp [splitCod, c, hT_zero]
      · rw [← hcE]; ext ⟨a, k⟩
        simp only [splitCod, Rneg, c, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.neg_apply, Pi.neg_apply, Matrix.mulVecLin_apply, hT_succ]
  -- Compute finrank of Submodule.prod ⊤ (range Rneg) via LinearEquiv to (Fin N → ℝ) × range Rneg
  let prodEquiv : ↥(Submodule.prod (⊤ : Submodule ℝ (Fin N → ℝ)) (LinearMap.range Rneg)) ≃ₗ[ℝ]
      (Fin N → ℝ) × ↥(LinearMap.range Rneg) :=
    { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1), Submodule.mem_top, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← hrank_T]
  have h1 := LinearEquiv.finrank_map_eq splitCod (LinearMap.range T)
  rw [← h1, hrange_split, LinearEquiv.finrank_eq prodEquiv, Module.finrank_prod,
      Module.finrank_pi, Fintype.card_fin]
  congr 1
  have hRneg : LinearMap.range Rneg = LinearMap.range (rigidityMatrix G q p)ᵀ.mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Rneg, LinearMap.neg_apply]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨-x, by rw [map_neg, hx]⟩
    · rintro ⟨x, hx⟩; exact ⟨-x, by rw [map_neg, neg_neg, hx]⟩
  rw [hRneg]
  exact Matrix.rank_transpose (rigidityMatrix G q p)

/-- Generic rank of `phiMat G` on `N × (q + 1)` matrices equals `N + genericRigidityRank G q`. -/
lemma genRankPhi_eq_add_genericRigidityRank {N q : ℕ} (G : SimpleGraph (Fin N)) :
    genRankPhi G (q + 1) = N + genericRigidityRank G q := by
  have hrig_bdd : BddAbove { r : ℕ | ∃ p : Fin N → Fin q → ℝ, (rigidityMatrix G q p).rank = r } := by
    refine ⟨N * q, ?_⟩
    rintro r ⟨p, rfl⟩
    have h : Module.finrank ℝ (LinearMap.range (rigidityMatrix G q p).mulVecLin) ≤
        Module.finrank ℝ (Fin N × Fin q → ℝ) := LinearMap.finrank_range_le _
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using h
  apply le_antisymm
  · obtain ⟨U₀, hU₀⟩ := exists_max_phiMat_rank (k := q + 1) G
    rw [← hU₀, phiMatRank_eq_rank]
    obtain ⟨r1, c1, hd1⟩ :=
      (rank_ge_iff_exists_submatrix_det_ne_zero' (phiMat G U₀) (phiMat G U₀).rank).mp le_rfl
    let P1 : MvPolynomial (Fin N × Fin (q + 1)) ℝ := ((phiMatPoly G).submatrix r1 c1).det
    have hP1 : MvPolynomial.eval (fun s => U₀ s.1 s.2) P1 ≠ 0 := by
      have h1 : MvPolynomial.eval (fun s => U₀ s.1 s.2) P1 = ((phiMat G U₀).submatrix r1 c1).det := by
        dsimp only [P1]; rw [← det_map_eq]; congr 1; ext i j
        exact congrFun (congrFun (eval_phiMatPoly G U₀) (r1 i)) (c1 j)
      rw [h1]; exact hd1
    let Pprod : MvPolynomial (Fin N × Fin (q + 1)) ℝ := ∏ a : Fin N, MvPolynomial.X (a, 0)
    have hPprod_one : MvPolynomial.eval (fun _ => (1 : ℝ)) Pprod ≠ 0 := by simp [Pprod]
    have hP1_cont : Continuous (fun u : Fin N × Fin (q + 1) → ℝ => MvPolynomial.eval u P1) :=
      MvPolynomial.continuous_eval P1
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hP1_cont) (fun s => U₀ s.1 s.2) hP1
    obtain ⟨u', hu'_close, hu'_prod⟩ :=
      exists_near_mvPoly_ne_zero Pprod (fun _ => (1 : ℝ)) (fun s => U₀ s.1 s.2) hPprod_one hδ
    have hu'_P1 : MvPolynomial.eval u' P1 ≠ 0 := by
      apply hδ_ball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro s; simpa [Real.dist_eq] using hu'_close s
    let U' : Matrix (Fin N) (Fin (q + 1)) ℝ := fun i j => u' (i, j)
    have hU'_nz : ∀ a : Fin N, U' a 0 ≠ 0 := by
      intro a h0
      apply hu'_prod
      simp only [Pprod, map_prod, MvPolynomial.eval_X]
      exact Finset.prod_eq_zero (Finset.mem_univ a) h0
    have hrank_le : (phiMat G U₀).rank ≤ (phiMat G U').rank := by
      rw [rank_ge_iff_exists_submatrix_det_ne_zero']
      refine ⟨r1, c1, ?_⟩
      have h1 : MvPolynomial.eval u' P1 = ((phiMat G U').submatrix r1 c1).det := by
        dsimp only [P1]; rw [← det_map_eq]; congr 1; ext i j
        exact congrFun (congrFun (eval_phiMatPoly G U') (r1 i)) (c1 j)
      rw [← h1]; exact hu'_P1
    rw [rank_phiMat_eq_add_rigidity_rank G U' hU'_nz] at hrank_le
    exact le_trans hrank_le (Nat.add_le_add_left (le_csSup hrig_bdd ⟨_, rfl⟩) N)
  · have hne : { r : ℕ | ∃ p : Fin N → Fin q → ℝ, (rigidityMatrix G q p).rank = r }.Nonempty :=
      ⟨(rigidityMatrix G q 0).rank, 0, rfl⟩
    obtain ⟨p, hp⟩ := Nat.sSup_mem hne hrig_bdd
    unfold genericRigidityRank
    rw [← hp]
    let U1 : Matrix (Fin N) (Fin (q + 1)) ℝ := fun a j => Fin.cases (1 : ℝ) (fun k => p a k) j
    have hU1_nz : ∀ a : Fin N, U1 a 0 ≠ 0 := fun _ => one_ne_zero
    have h1 := rank_phiMat_eq_add_rigidity_rank G U1 hU1_nz
    have hp_eq : (fun a k => U1 a k.succ / U1 a 0) = p := by ext a k; simp [U1]
    rw [hp_eq] at h1
    rw [← h1, ← phiMatRank_eq_rank]
    exact phiMat_rank_le_genRankPhi G U1

lemma card_lt_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  have h2 : 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsymm : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp [(Finset.mem_filter.mp hp).2]
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; exact ⟨(p.2, p.1), by simp [(Finset.mem_filter.mp hp).2], rfl⟩
    have hunion : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hcomp : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n * n := by
      rw [← Finset.card_union_of_disjoint]
      · have hu : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)) ∪
            (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) = Finset.univ := by
          ext p; simp [em']
        rw [hu]; simp [Fintype.card_prod]
      · rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      refine Finset.card_eq_of_equiv_fin ?_
      exact ⟨fun p => p.1.1, fun i => ⟨(i, i), by simp⟩,
        fun ⟨⟨a, b⟩, h⟩ => by
          have hab : a = b := (Finset.mem_filter.mp h).2
          subst hab; rfl,
        fun _ => rfl⟩
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hsymm] at this
    omega
  omega

/-- For the complete graph `⊤` and `r ≤ N`, `genRankPhi ⊤ r = N * r - r * (r - 1) / 2`. -/
lemma genRankPhi_top {N r : ℕ} (hr : r ≤ N) :
    genRankPhi (⊤ : SimpleGraph (Fin N)) r = N * r - r * (r - 1) / 2 := by
  have hcard_edges : Fintype.card (OrientedEdge (⊤ : SimpleGraph (Fin N))) = N * (N - 1) / 2 := by
    rw [← card_lt_pairs N, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.1⟩⟩,
      fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2, ne_of_lt (Finset.mem_filter.mp p.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcard_phys : Fintype.card (PhysicalIndex (⊤ : SimpleGraph (Fin N))) = N + N * (N - 1) / 2 := by
    unfold PhysicalIndex
    rw [Fintype.card_sum, Fintype.card_fin, hcard_edges]
  have harith : N + N * (N - 1) / 2 = ((N - r) + (N - r) * ((N - r) - 1) / 2) + (N * r - r * (r - 1) / 2) := by
    have heven : ∀ n : ℕ, 2 ∣ n * (n - 1) := by
      intro n
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 1), by rw [hk]; ring⟩
      · exact ⟨n * k, by rw [hk]; simp only [Nat.add_sub_cancel]; ring⟩
    obtain ⟨a, ha⟩ := heven N
    obtain ⟨b, hb⟩ := heven (N - r)
    obtain ⟨c, hc⟩ := heven r
    have hN1 : N * (N - 1) / 2 = a := by rw [ha]; omega
    have hd1 : (N - r) * ((N - r) - 1) / 2 = b := by rw [hb]; omega
    have hr1 : r * (r - 1) / 2 = c := by rw [hc]; omega
    rw [hN1, hd1, hr1]
    have hN_sq : 2 * a + N = N * N := by
      cases N with
      | zero => simp at ha; omega
      | succ n => simp [Nat.mul_succ] at ha ⊢; linarith
    have hd_sq : 2 * b + (N - r) = (N - r) * (N - r) := by
      cases h : N - r with
      | zero => rw [h] at hb; simp at hb; omega
      | succ n => rw [h] at hb; simp [Nat.mul_succ] at hb ⊢; linarith
    have hr_sq : 2 * c + r = r * r := by
      cases r with
      | zero => simp at hc; omega
      | succ n => simp [Nat.mul_succ] at hc ⊢; linarith
    have hrc_le : 2 * c ≤ 2 * (N * r) := by nlinarith
    have h2 : 2 * (N + a) = 2 * ((N - r) + b) + (2 * (N * r) - 2 * c) := by
      have hN_z : 2 * (a : ℤ) + (N : ℤ) = (N : ℤ) * (N : ℤ) := by exact_mod_cast hN_sq
      have hd_z : 2 * (b : ℤ) + ((N : ℤ) - (r : ℤ)) = ((N : ℤ) - (r : ℤ)) * ((N : ℤ) - (r : ℤ)) := by
        have := congrArg (Nat.cast (R := ℤ)) hd_sq
        push_cast [hr] at this
        exact this
      have hr_z : 2 * (c : ℤ) + (r : ℤ) = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr_sq
      zify [hrc_le, hr]; linarith
    omega
  apply le_antisymm
  · -- Upper bound
    apply csSup_le
    · exact ⟨phiMatRank (⊤ : SimpleGraph (Fin N)) (0 : Matrix (Fin N) (Fin r) ℝ), 0, rfl⟩
    rintro k ⟨U, rfl⟩
    rw [phiMatRank_eq_rank]
    let K : Submodule ℝ (Fin N → ℝ) := LinearMap.ker Uᵀ.mulVecLin
    have hK_dim : N - r ≤ Module.finrank ℝ K := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Uᵀ.mulVecLin
      have h2 : Module.finrank ℝ (LinearMap.range Uᵀ.mulVecLin) ≤ r := by
        have := Submodule.finrank_le (LinearMap.range Uᵀ.mulVecLin)
        simpa [Module.finrank_pi, Fintype.card_fin] using this
      simp only [Module.finrank_pi, Fintype.card_fin] at h1
      change N - r ≤ Module.finrank ℝ (LinearMap.ker Uᵀ.mulVecLin)
      omega
    let d := N - r
    let bK := Module.finBasis ℝ K
    let v : Fin d → (Fin N → ℝ) := fun i => (bK (Fin.castLE hK_dim i) : Fin N → ℝ)
    have hv_li : LinearIndependent ℝ v := by
      have h1 := bK.linearIndependent.comp (Fin.castLE hK_dim) (Fin.castLE_injective hK_dim)
      exact LinearIndependent.map' h1 K.subtype K.ker_subtype
    have hv_ker : ∀ i : Fin d, Uᵀ.mulVec (v i) = 0 := fun i => (bK (Fin.castLE hK_dim i)).2
    let Idx := { p : Fin d × Fin d // p.1 ≤ p.2 }
    let symMat : Idx → Matrix (Fin N) (Fin N) ℝ := fun p a b =>
      v p.1.1 a * v p.1.2 b + v p.1.2 a * v p.1.1 b
    have hsymMat_mem : ∀ p : Idx, symMat p ∈ GraphSymmSet (⊤ : SimpleGraph (Fin N)) := by
      intro p
      refine ⟨?_, fun a b hab h => absurd (by simp [hab]) h⟩
      rw [Matrix.IsSymm]; ext a b; rw [Matrix.transpose_apply]; dsimp only [symMat]; ring
    have hsymMat_ker : ∀ p : Idx, (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVec (symmCoords ⊤ (symMat p)) = 0 := by
      intro p
      ext ⟨a, j⟩
      have hsum_p : (∑ idx : PhysicalIndex (⊤ : SimpleGraph (Fin N)),
          symmCoords ⊤ (symMat p) idx • symmBasis ⊤ idx) = symMat p := by
        convert sum_symmCoords_smul_symmBasis ⊤ (hsymMat_mem p)
      have hphi := phiMat_mulVec_eq (⊤ : SimpleGraph (Fin N)) U (symmCoords ⊤ (symMat p)) a j
      rw [show (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVec (symmCoords ⊤ (symMat p)) (a, j) =
          (symMat p * U) a j from by
        rw [← hsum_p]; convert hphi]
      simp only [Matrix.mul_apply, symMat, Pi.zero_apply]
      have h1 : ∑ b : Fin N, v p.1.2 b * U b j = 0 := by
        have := congrFun (hv_ker p.1.2) j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
      have h2 : ∑ b : Fin N, v p.1.1 b * U b j = 0 := by
        have := congrFun (hv_ker p.1.1) j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
      calc ∑ b : Fin N, (v p.1.1 a * v p.1.2 b + v p.1.2 a * v p.1.1 b) * U b j
          = v p.1.1 a * (∑ b : Fin N, v p.1.2 b * U b j) +
            v p.1.2 a * (∑ b : Fin N, v p.1.1 b * U b j) := by
              simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        _ = 0 := by rw [h1, h2]; ring
    have hsymMat_li : LinearIndependent ℝ (fun p : Idx => symmCoords (⊤ : SimpleGraph (Fin N)) (symMat p)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmat0 : ∑ p : Idx, g p • symMat p = 0 := by
        have h1 : ∑ p : Idx, g p • (∑ idx, symmCoords (⊤ : SimpleGraph (Fin N)) (symMat p) idx • symmBasis ⊤ idx) = 0 := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro idx _
          rw [← Finset.sum_smul]
          have hidx := congrFun hg idx
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hidx
          rw [hidx, zero_smul]
        have hsum_p : ∀ p : Idx, (∑ idx, symmCoords (⊤ : SimpleGraph (Fin N)) (symMat p) idx • symmBasis ⊤ idx) = symMat p :=
          fun p => by convert sum_symmCoords_smul_symmBasis ⊤ (hsymMat_mem p)
        simp_rw [hsum_p] at h1
        exact h1
      have hdual : ∀ i : Fin d, ∃ w : Fin N → ℝ, ∀ j : Fin d, dotProduct w (v j) = if j = i then 1 else 0 := by
        intro i
        let spanV := Submodule.span ℝ (Set.range v)
        let bv : Module.Basis (Fin d) ℝ spanV := Module.Basis.span hv_li
        let f0 : spanV →ₗ[ℝ] ℝ := bv.coord i
        obtain ⟨f, hf⟩ := f0.exists_extend
        refine ⟨fun a => f (Pi.single a 1), fun j => ?_⟩
        have hsum : v j = ∑ a : Fin N, v j a • Pi.single a (1 : ℝ) := by
          ext a; simp [Pi.single_apply]
        have hdot : dotProduct (fun a => f (Pi.single a 1)) (v j) = f (v j) := by
          conv_rhs => rw [hsum]
          rw [map_sum]
          simp [dotProduct, map_smul, smul_eq_mul, mul_comm]
        rw [hdot]
        have hmem : v j ∈ spanV := Submodule.subset_span ⟨j, rfl⟩
        have hfv : f (v j) = f0 ⟨v j, hmem⟩ := congrArg (fun g : spanV →ₗ[ℝ] ℝ => g ⟨v j, hmem⟩) hf
        rw [hfv]
        have hbv : (⟨v j, hmem⟩ : spanV) = bv j := (Module.Basis.span_apply hv_li j).symm
        rw [hbv, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      choose w hw using hdual
      intro p
      have hquad : dotProduct (w p.1.1) ((∑ q : Idx, g q • symMat q).mulVec (w p.1.2)) = 0 := by
        rw [hmat0, Matrix.zero_mulVec, dotProduct_zero]
      have hterm : ∀ q : Idx,
          dotProduct (w p.1.1) ((symMat q).mulVec (w p.1.2)) =
          (if q.1.1 = p.1.1 then 1 else 0) * (if q.1.2 = p.1.2 then 1 else 0) +
          (if q.1.2 = p.1.1 then 1 else 0) * (if q.1.1 = p.1.2 then 1 else 0) := by
        intro q
        simp only [dotProduct, Matrix.mulVec, symMat]
        have h1 : ∀ a, ∑ b, (v q.1.1 a * v q.1.2 b + v q.1.2 a * v q.1.1 b) * w p.1.2 b =
            v q.1.1 a * dotProduct (w p.1.2) (v q.1.2) + v q.1.2 a * dotProduct (w p.1.2) (v q.1.1) := by
          intro a
          simp_rw [add_mul, Finset.sum_add_distrib, dotProduct]
          congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro b _ <;> ring
        simp_rw [h1, hw, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1; exact hw p.1.1 q.1.1
        · simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1; exact hw p.1.1 q.1.2
      have hsum_eval : dotProduct (w p.1.1) ((∑ q : Idx, g q • symMat q).mulVec (w p.1.2)) =
          (if p.1.1 = p.1.2 then 2 else 1) * g p := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        rw [Finset.sum_eq_single p]
        · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hterm p]
          by_cases h : p.1.1 = p.1.2
          · simp [h]; ring
          · simp [h, Ne.symm h]
        · intro q _ hqp
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hterm q]
          have h0 : (if q.1.1 = p.1.1 then (1 : ℝ) else 0) * (if q.1.2 = p.1.2 then 1 else 0) +
              (if q.1.2 = p.1.1 then 1 else 0) * (if q.1.1 = p.1.2 then 1 else 0) = 0 := by
            by_cases h1 : q.1.1 = p.1.1 <;> by_cases h2 : q.1.2 = p.1.2
            · exfalso; exact hqp (Subtype.ext (Prod.ext h1 h2))
            · by_cases h3 : q.1.2 = p.1.1 <;> by_cases h4 : q.1.1 = p.1.2
              · exfalso
                have heq1 : q.1.1 = q.1.2 := le_antisymm q.2 (by rw [h3, h4]; exact p.2)
                exact hqp (Subtype.ext (Prod.ext (heq1.trans h3) (heq1.symm.trans h4)))
              · simp [h1, h2, h3, h4, show p.1.1 ≠ p.1.2 from h3 ▸ h2]
              · simp [h1, h2, h3, h4]
              · simp [h1, h2, h3, h4]
            · by_cases h3 : q.1.2 = p.1.1 <;> by_cases h4 : q.1.1 = p.1.2
              · exfalso
                have heq1 : q.1.1 = q.1.2 := le_antisymm q.2 (by rw [h3, h4]; exact p.2)
                exact hqp (Subtype.ext (Prod.ext (heq1.trans h3) (heq1.symm.trans h4)))
              · simp [h1, h2, h3, h4]
              · simp [h1, h2, h3, h4, show p.1.2 ≠ p.1.1 from h4 ▸ h1]
              · simp [h1, h2, h3, h4]
            · by_cases h3 : q.1.2 = p.1.1 <;> by_cases h4 : q.1.1 = p.1.2
              · exfalso
                have heq1 : q.1.1 = q.1.2 := le_antisymm q.2 (by rw [h3, h4]; exact p.2)
                exact hqp (Subtype.ext (Prod.ext (heq1.trans h3) (heq1.symm.trans h4)))
              · simp [h1, h2, h3, h4]
              · simp [h1, h2, h3, h4]
              · simp [h1, h2, h3, h4]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hsum_eval] at hquad
      split_ifs at hquad with h <;> linarith
    have hker_ge : Fintype.card Idx ≤ Module.finrank ℝ (LinearMap.ker (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVecLin) := by
      let S := Submodule.span ℝ (Set.range (fun p : Idx => symmCoords (⊤ : SimpleGraph (Fin N)) (symMat p)))
      have hS_le : S ≤ LinearMap.ker (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVecLin := by
        rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hsymMat_ker p
      calc Fintype.card Idx
          = Module.finrank ℝ S := (finrank_span_eq_card hsymMat_li).symm
        _ ≤ Module.finrank ℝ (LinearMap.ker (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVecLin) :=
            Submodule.finrank_mono hS_le
    have hcard_Idx : Fintype.card Idx = d + d * (d - 1) / 2 := by
      have h1 : Fintype.card Idx = (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩,
          fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1]
      have hlt : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card =
          (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card +
          (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp [le_iff_lt_or_eq]
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
        refine Finset.card_eq_of_equiv_fin ?_
        exact ⟨fun p => p.1.1, fun i => ⟨(i, i), by simp⟩,
          fun ⟨⟨a, b⟩, h⟩ => by have hab : a = b := (Finset.mem_filter.mp h).2; subst hab; rfl,
          fun _ => rfl⟩
      rw [hlt, card_lt_pairs d, hdiag, add_comm]
    have hrn := LinearMap.finrank_range_add_finrank_ker (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVecLin
    simp only [Module.finrank_pi, hcard_phys] at hrn
    dsimp only [d] at hcard_Idx
    change Module.finrank ℝ (LinearMap.range (phiMat (⊤ : SimpleGraph (Fin N)) U).mulVecLin) ≤ _
    omega
  · -- Lower bound: evaluate at U₀ = [I_r; 0]
    let U₀ : Matrix (Fin N) (Fin r) ℝ := fun i j => if i.1 = j.1 then 1 else 0
    let kept : Finset (PhysicalIndex (⊤ : SimpleGraph (Fin N))) :=
      Finset.univ.filter fun idx =>
        match idx with
        | Sum.inl a => a.1 < r
        | Sum.inr e => e.1.1.1 < r ∨ e.1.2.1 < r
    have hli : LinearIndependent ℝ (fun idx : kept => fun ij : Fin N × Fin r => phiMat (⊤ : SimpleGraph (Fin N)) U₀ ij idx.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hC_eq : (∑ idx : kept, g idx • symmBasis (⊤ : SimpleGraph (Fin N)) idx.1) * U₀ = 0 := by
        ext a j
        have h1 := congrFun hg (a, j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, phiMat] at h1
        rw [Matrix.mul_apply, Matrix.zero_apply]
        simp_rw [Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        rw [← h1]
        apply Finset.sum_congr rfl; intro idx _
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        ring
      have hC_zero : ∀ a : Fin N, ∀ j : Fin r,
          (∑ idx : kept, g idx • symmBasis (⊤ : SimpleGraph (Fin N)) idx.1) a (Fin.castLE hr j) = 0 := by
        intro a j
        have h1 := congrFun (congrFun hC_eq a) j
        rw [Matrix.mul_apply, Matrix.zero_apply] at h1
        rw [Finset.sum_eq_single (Fin.castLE hr j)] at h1
        · simpa [U₀] using h1
        · intro b _ hb; simp [U₀, show b.1 ≠ j.1 from fun h => hb (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro ⟨idx, hidx⟩
      cases idx with
      | inl a =>
        have ha : a.1 < r := (Finset.mem_filter.mp hidx).2
        have h0 := hC_zero a ⟨a.1, ha⟩
        rw [Matrix.sum_apply, Finset.sum_eq_single ⟨Sum.inl a, hidx⟩] at h0
        · rw [Matrix.smul_apply, smul_eq_mul] at h0
          simpa [symmBasis, Fin.castLE_mk] using h0
        · intro ⟨idx', hidx'⟩ _ hne
          rw [Matrix.smul_apply, smul_eq_mul]
          cases idx' with
          | inl b =>
            have hba : a ≠ b := fun h => hne (Subtype.ext (congrArg Sum.inl h.symm))
            simp [symmBasis, Fin.castLE_mk, hba]
          | inr e =>
            have hne_e : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
            dsimp only [symmBasis, Fin.castLE_mk]
            split_ifs with h
            · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hne_e (h1.symm.trans h2)
              · exact hne_e (h2.symm.trans h1)
            · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr e =>
        have he : e.1.1.1 < r ∨ e.1.2.1 < r := (Finset.mem_filter.mp hidx).2
        have he1 : e.1.1.1 < r := by rcases he with h | h; exact h; exact lt_trans e.2.1 h
        have h0 := hC_zero e.1.2 ⟨e.1.1.1, he1⟩
        rw [Matrix.sum_apply, Finset.sum_eq_single ⟨Sum.inr e, hidx⟩] at h0
        · rw [Matrix.smul_apply, smul_eq_mul] at h0
          simpa [symmBasis, Fin.castLE_mk] using h0
        · intro ⟨idx', hidx'⟩ _ hne
          rw [Matrix.smul_apply, smul_eq_mul]
          cases idx' with
          | inl b =>
            dsimp only [symmBasis, Fin.castLE_mk]
            split_ifs with h
            · exfalso; exact ne_of_lt e.2.1 (h.2.trans h.1.symm)
            · simp
          | inr e' =>
            dsimp only [symmBasis, Fin.castLE_mk]
            split_ifs with h
            · exfalso; apply hne; apply Subtype.ext; dsimp only; congr 1; apply Subtype.ext
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h2' : e.1.1 = e'.1.2 := Fin.ext (congrArg Fin.val h2)
                exact absurd (h1 ▸ h2' ▸ e'.2.1) (not_lt.mpr e.2.1.le)
              · have h2' : e.1.1 = e'.1.1 := Fin.ext (congrArg Fin.val h2)
                exact Prod.ext h2'.symm h1.symm
            · simp
        · intro h; exact absurd (Finset.mem_univ _) h
    have hkept_card : kept.card = N * r - r * (r - 1) / 2 := by
      have hcompl_card : (Finset.univ \ kept).card = (N - r) + (N - r) * ((N - r) - 1) / 2 := by
        have hpart : (Finset.univ \ kept) =
            ((Finset.univ.filter (fun a : Fin N => ¬ a.1 < r)).image Sum.inl) ∪
            ((Finset.univ.filter (fun e : OrientedEdge (⊤ : SimpleGraph (Fin N)) =>
              ¬ (e.1.1.1 < r ∨ e.1.2.1 < r))).image Sum.inr) := by
          ext idx; cases idx <;> simp [kept]
        rw [hpart, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective, ← card_lt_pairs (N - r)]
          congr 1
          · refine Finset.card_eq_of_equiv_fin ?_
            exact ⟨fun ⟨a, ha⟩ => ⟨a.1 - r, by have := (Finset.mem_filter.mp ha).2; omega⟩,
              fun i => ⟨⟨r + i.1, by have hi := i.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
              fun ⟨a, ha⟩ => by have := (Finset.mem_filter.mp ha).2; ext; simp; omega,
              fun i => by ext; simp⟩
          · refine Finset.card_bij
              (fun e he => (⟨e.1.1.1 - r, by have := (Finset.mem_filter.mp he).2; omega⟩,
                ⟨e.1.2.1 - r, by have := (Finset.mem_filter.mp he).2; omega⟩)) ?_ ?_ ?_
            · intro e he
              have hge := (Finset.mem_filter.mp he).2
              have hlt := e.2.1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
              omega
            · intro e₁ he₁ e₂ he₂ h
              have hge₁ := (Finset.mem_filter.mp he₁).2
              have hge₂ := (Finset.mem_filter.mp he₂).2
              have h1 : e₁.1.1.1 - r = e₂.1.1.1 - r := congrArg (fun p => p.1.1) h
              have h2 : e₁.1.2.1 - r = e₂.1.2.1 - r := congrArg (fun p => p.2.1) h
              apply Subtype.ext; apply Prod.ext <;> ext <;> omega
            · intro p hp
              have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
              have hp1 : p.1.1 < N - r := p.1.2
              have hp2 : p.2.1 < N - r := p.2.2
              let e0 : OrientedEdge (⊤ : SimpleGraph (Fin N)) :=
                ⟨(⟨r + p.1.1, by omega⟩, ⟨r + p.2.1, by omega⟩),
                  by show r + p.1.1 < r + p.2.1; omega,
                  by intro h; have h' : r + p.1.1 = r + p.2.1 := congrArg Fin.val h; omega⟩
              refine ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e0]⟩, ?_⟩
              ext <;> simp [e0]
        · rw [Finset.disjoint_left]; rintro _ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨e, _, h⟩
          exact Sum.inl_ne_inr h.symm
      have htot : kept.card + (Finset.univ \ kept).card = N + N * (N - 1) / 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ kept)]
        have hle : kept.card ≤ Fintype.card (PhysicalIndex (⊤ : SimpleGraph (Fin N))) := Finset.card_le_univ kept
        rw [Finset.card_univ, hcard_phys]
        rw [hcard_phys] at hle
        omega
      omega
    have hge : kept.card ≤ (phiMat (⊤ : SimpleGraph (Fin N)) U₀).rank := by
      let S := Submodule.span ℝ (Set.range (fun idx : kept => fun ij : Fin N × Fin r => phiMat (⊤ : SimpleGraph (Fin N)) U₀ ij idx.1))
      have hS_le : S ≤ LinearMap.range (phiMat (⊤ : SimpleGraph (Fin N)) U₀).mulVecLin := by
        rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
        refine ⟨Pi.single idx.1 1, ?_⟩
        ext ij; simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      calc kept.card
          = Fintype.card kept := (Fintype.card_coe kept).symm
        _ = Module.finrank ℝ S := (finrank_span_eq_card hli).symm
        _ ≤ (phiMat (⊤ : SimpleGraph (Fin N)) U₀).rank := Submodule.finrank_mono hS_le
    rw [hkept_card, ← phiMatRank_eq_rank] at hge
    exact le_trans hge (phiMat_rank_le_genRankPhi ⊤ U₀)

/-- Generic rank on `k ≥ N` columns equals generic rank on `N` columns. -/
lemma genRankPhi_eq_of_ge {N k : ℕ} (G : SimpleGraph (Fin N)) (hk : N ≤ k) :
    genRankPhi G k = genRankPhi G N := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨phiMatRank G (0 : Matrix (Fin N) (Fin k) ℝ), 0, rfl⟩
    rintro r ⟨U, rfl⟩
    let L : ((Fin N × Fin N) → ℝ) →ₗ[ℝ] ((Fin N × Fin k) → ℝ) :=
      { toFun := fun v ij => ∑ a : Fin N, v (ij.1, a) * U a ij.2
        map_add' := fun v₁ v₂ => by ext ⟨i, j⟩; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by ext ⟨i, j⟩; simp [mul_assoc, ← Finset.mul_sum] }
    have hcomp : (phiMat G U).mulVecLin = L.comp (phiMat G (1 : Matrix (Fin N) (Fin N) ℝ)).mulVecLin := by
      apply LinearMap.ext; intro c; ext ⟨i, j⟩
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [phiMat_mulVec_eq]
      simp_rw [phiMat_mulVec_eq, Matrix.mul_one]
      rw [Matrix.mul_apply]
    have hle : phiMatRank G U ≤ phiMatRank G (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [phiMatRank_eq_rank, phiMatRank_eq_rank]
      change Module.finrank ℝ (LinearMap.range (phiMat G U).mulVecLin) ≤ _
      rw [hcomp, LinearMap.range_comp]
      exact Submodule.finrank_map_le L _
    exact le_trans hle (phiMat_rank_le_genRankPhi G 1)
  · obtain ⟨U₀, hU₀⟩ := exists_max_phiMat_rank (k := N) G
    rw [← hU₀]
    let U : Matrix (Fin N) (Fin k) ℝ := fun i j => if h : j.1 < N then U₀ i ⟨j.1, h⟩ else 0
    let proj : ((Fin N × Fin k) → ℝ) →ₗ[ℝ] ((Fin N × Fin N) → ℝ) :=
      { toFun := fun v ij => v (ij.1, Fin.castLE hk ij.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : (phiMat G U₀).mulVecLin = proj.comp (phiMat G U).mulVecLin := by
      apply LinearMap.ext; intro c; ext ⟨i, j⟩
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, proj, LinearMap.coe_mk, AddHom.coe_mk]
      rw [phiMat_mulVec_eq, phiMat_mulVec_eq, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _
      simp [U, j.2]
    have hle : phiMatRank G U₀ ≤ phiMatRank G U := by
      rw [phiMatRank_eq_rank, phiMatRank_eq_rank]
      change Module.finrank ℝ (LinearMap.range (phiMat G U₀).mulVecLin) ≤ _
      rw [hcomp, LinearMap.range_comp]
      exact Submodule.finrank_map_le proj _
    exact le_trans hle (phiMat_rank_le_genRankPhi G U)

/-- Section IV-C: Equality of generic ranks of `Φ_U` and `Ψ_U` on `2m` columns is equivalent
to generic infinitesimal rigidity in `ℝ^q`. -/
lemma genRank_eq_iff_genericallyRigid {N M N_R : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R)
    (G : SimpleGraph (Fin N)) :
    genRankPhi G (2 * min (D_dim M N_R) N) =
      genRankPhi (⊤ : SimpleGraph (Fin N)) (2 * min (D_dim M N_R) N) ↔
    IsGenericallyRigid G (q_rig N M N_R) := by
  set m := min (D_dim M N_R) N
  set q := q_rig N M N_R
  have hq_add : q + 1 = min N (2 * m) := q_rig_add_one_eq_min hN hM hNR
  have hq_le : q + 1 ≤ N := by rw [hq_add]; exact min_le_left _ _
  have hgen_eq : ∀ H : SimpleGraph (Fin N), genRankPhi H (2 * m) = genRankPhi H (q + 1) := by
    intro H
    by_cases hle : N ≤ 2 * m
    · have hq1 : q + 1 = N := by rw [hq_add, min_eq_left hle]
      rw [hq1, genRankPhi_eq_of_ge H hle]
    · push Not at hle
      have hq1 : q + 1 = 2 * m := by rw [hq_add, min_eq_right hle.le]
      rw [hq1]
  rw [hgen_eq G, hgen_eq ⊤, genRankPhi_eq_add_genericRigidityRank G, genRankPhi_top hq_le]
  unfold IsGenericallyRigid
  have hcomm : (q + 1) * q = q * (q + 1) := mul_comm _ _
  have hle1 : q * (q + 1) / 2 ≤ q * N := by
    have : q * (q + 1) ≤ 2 * (q * N) := by nlinarith
    omega
  have hmul : N * (q + 1) = q * N + N := by ring
  rw [Nat.add_sub_cancel, hcomm, hmul]
  constructor <;> intro h <;> omega

/-! ### Part 6: Theorem 2 (Universal equality ↔ Rigidity, and Finite Attainment) -/

/-- **Theorem 2 (Part 1 — Universal Equality ↔ Generic Infinitesimal Rigidity).**
At any fixed `P > 0` with continuous tuning, `C_G(P) = C_*(P)` for every channel realization
`(H0, F, Gmat)` if and only if `G` is generically infinitesimally rigid in `ℝ^q`. -/
theorem theorem2_exact_rigidity {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R)
    (G : SimpleGraph (Fin N)) {P : ℝ} (hP : 0 < P) :
    (∀ (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
       (Gmat : Matrix (Fin N) (Fin M) ℂ),
       C_cont user G H0 F Gmat P = C_star user H0 F Gmat P) ↔
    IsGenericallyRigid G (q_rig N M N_R) := by
  rw [universal_eq_iff_surfaceApprox user hN hM hNR G hP,
      surfaceApprox_iff_genRank_eq G,
      genRank_eq_iff_genericallyRigid hN hM hNR G]

/-- **Theorem 2 (Part 2 — Finite Attainment Requires Complete Connectivity).**
For any missing edge `ab` of `G` and any `P > 0`, there is a channel realization `(H0, F, Gmat)`
where `C_*(P)` is finitely attained on `K_N` (by a finite susceptance `B_*` and admissible `Q_*`),
while no finite setting `C ∈ ContinuousBSet G` and admissible `Q` attains `C_*(P)`. -/
theorem theorem2_finite_attainment {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R)
    (G : SimpleGraph (Fin N)) {a b : Fin N} (hab : a ≠ b) (hnot : ¬ G.Adj a b)
    {P : ℝ} (hP : 0 < P) :
    ∃ (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
      (Gmat : Matrix (Fin N) (Fin M) ℂ),
      (∃ Bstar ∈ ContinuousBSet (⊤ : SimpleGraph (Fin N)),
       ∃ Qstar, IsAdmissibleCov user P Qstar ∧
         capObj (effChannel H0 F Gmat Bstar) Qstar = C_star user H0 F Gmat P) ∧
      (∀ C ∈ ContinuousBSet G, ∀ Q, IsAdmissibleCov user P Q →
         capObj (effChannel H0 F Gmat C) Q < C_star user H0 F Gmat P) := by
  have hsymm_cont : ∀ (H : SimpleGraph (Fin N)) (B : Matrix (Fin N) (Fin N) ℝ),
      B ∈ ContinuousBSet H → B.IsSymm := fun H B hB => by
    rw [continuousBSet_eq_graphSymmSet H] at hB; exact hB.1
  let Bstar : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0
  have hBstar_symm : Bstar.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; rw [Matrix.transpose_apply]; simp [Bstar, or_comm, and_comm]
  have hBstar_mem : Bstar ∈ ContinuousBSet (⊤ : SimpleGraph (Fin N)) := by
    rw [continuousBSet_eq_graphSymmSet]
    exact ⟨hBstar_symm, fun i j hij h => absurd (by simp [hij]) h⟩
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2_ne : s2 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs2_sq : s2 * s2 = 2 := by
    dsimp only [s2]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  let X : Matrix (Fin N) (Fin 1) ℂ :=
    fun i _ => ((if i = a then (1 : ℂ) else 0) + (if i = b then Complex.I else 0)) / s2
  let Y : Matrix (Fin N) (Fin 1) ℂ :=
    fun i _ => ((if i = a then (1 : ℂ) else 0) - (if i = b then Complex.I else 0)) / s2
  let W : Matrix (Fin N) (Fin 1) ℂ :=
    fun i _ => (if i = a then (1 : ℂ) else 0) / s2
  have hBW : ofRealMat Bstar * W = fun i _ => (if i = b then (1 : ℂ) else 0) / s2 := by
    ext i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [ofRealMat, Matrix.map_apply]
      dsimp only [Bstar, W]
      by_cases hib : i = b
      · simp [hib, div_eq_mul_inv]
      · simp [hib, hab]
    · intro k _ hk; simp [W, hk]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hXW : (1 + Complex.I • ofRealMat Bstar) * W = X := by
    ext i j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hBW]
    change W i j + Complex.I * ((if i = b then (1 : ℂ) else 0) / s2) = X i j
    simp only [X, W]
    split_ifs <;> ring
  have hYW : (1 - Complex.I • ofRealMat Bstar) * W = Y := by
    ext i j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hBW]
    change W i j - Complex.I * ((if i = b then (1 : ℂ) else 0) / s2) = Y i j
    simp only [Y, W]
    split_ifs <;> ring
  have hTBX : scattering Bstar * X = Y := by
    rw [← hXW, ← hYW]
    exact scattering_mul_eq_of_real_mul_eq hBstar_symm hBstar_symm W rfl
  have hX_orth : Xᴴ * X = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply_eq]
    have hsum : ∑ k : Fin N, star (X k 0) * X k 0 =
        star (X a 0) * X a 0 + star (X b 0) * X b 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, star (X k 0) * X k 0 = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [X, hka, hkb]
      rw [hrest, add_zero]
    change ∑ k : Fin N, star (X k 0) * X k 0 = 1
    rw [hsum]
    have hXa : X a 0 = 1 / s2 := by simp [X, hab]
    have hXb : X b 0 = Complex.I / s2 := by simp [X, hab.symm]
    rw [hXa, hXb]
    have hstar_s2 : (starRingEnd ℂ) s2 = s2 := by simp [s2]
    simp only [map_div₀, Complex.star_def, map_one, Complex.conj_I, hstar_s2]
    field_simp [hs2_ne]
    ring_nf
    rw [Complex.I_sq]
    linear_combination -hs2_sq
  have hY_orth : Yᴴ * Y = 1 := by
    rw [← hTBX, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (scattering Bstar)ᴴ (scattering Bstar) X,
        scattering_conjTranspose_mul hBstar_symm, Matrix.one_mul, hX_orth]
  let H0 : Matrix (Fin N_R) (Fin M) ℂ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0
  let F : Matrix (Fin N_R) (Fin N) ℂ := fun i k => if i.1 = 0 then Yᴴ 0 k else 0
  let Gmat : Matrix (Fin N) (Fin M) ℂ := fun k j => if j.1 = 0 then X k 0 else 0
  have hcap_block : ∀ (T : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin N_R) (Fin N_R) ℂ),
      capObj (H0 + F * T * Gmat) Q =
      capObj (1 + Yᴴ * T * X) (Q.submatrix (Fin.castLE hNR) (Fin.castLE hNR)) := by
    intro T Q
    apply capObj_block_embed hM hNR (H0 + F * T * Gmat) (1 + Yᴴ * T * X) Q
    intro i j
    by_cases hi : i.1 < 1
    · have hi0 : i.1 = 0 := by omega
      by_cases hj : j.1 < 1
      · have hj0 : j.1 = 0 := by omega
        rw [dif_pos hi, dif_pos hj]
        have hi_eq : (⟨i.1, hi⟩ : Fin 1) = 0 := Fin.ext hi0
        have hj_eq : (⟨j.1, hj⟩ : Fin 1) = 0 := Fin.ext hj0
        rw [hi_eq, hj_eq]
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        congr 1
        · simp [H0, hi0, hj0]
        · apply Finset.sum_congr rfl; intro k _
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp [F, Gmat, hi0, hj0]
      · rw [dif_pos hi, dif_neg hj]
        rw [Matrix.add_apply, Matrix.mul_apply]
        have h0 : H0 i j = 0 := by simp [H0, show j.1 ≠ 0 by omega]
        rw [h0, zero_add]
        apply Finset.sum_eq_zero; intro k _; simp [Gmat, show j.1 ≠ 0 by omega]
    · rw [dif_neg hi]
      rw [Matrix.add_apply, Matrix.mul_apply]
      have h0 : H0 i j = 0 := by simp [H0, show i.1 ≠ 0 by omega]
      rw [h0, zero_add]
      apply Finset.sum_eq_zero; intro k _
      rw [Matrix.mul_apply]
      have h1 : ∑ l : Fin N, F i l * T l k = 0 := by
        apply Finset.sum_eq_zero; intro l _; simp [F, show i.1 ≠ 0 by omega]
      rw [h1, zero_mul]
  let Qstar : Matrix (Fin N_R) (Fin N_R) ℂ :=
    Matrix.diagonal (fun i => if i.1 = 0 then (P : ℂ) else 0)
  have hQstar_adm : IsAdmissibleCov user P Qstar := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]; intro i
      split_ifs
      · rw [Complex.le_def]; simp [hP.le]
      · exact le_rfl
    · intro i j hij
      have hne : i ≠ j := fun h => hij (congrArg user h)
      simp [Qstar, hne]
    · rw [Matrix.trace_diagonal, Complex.re_sum, Finset.sum_eq_single (⟨0, hNR⟩ : Fin N_R)]
      · simp
      · intro i _ hi; simp [show i.1 ≠ 0 from fun h => hi (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hval_star : capObj (effChannel H0 F Gmat Bstar) Qstar = Real.log (1 + 4 * P) := by
    rw [effChannel, hcap_block (scattering Bstar) Qstar]
    have hJ : 1 + Yᴴ * scattering Bstar * X = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [Matrix.mul_assoc, hTBX, hY_orth, two_smul]
    have hQ0 : Qstar.submatrix (Fin.castLE hNR) (Fin.castLE hNR) =
        (P : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Qstar]
    rw [hJ, hQ0]
    unfold capObj
    have hmat : (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
        ((P : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ((1 + 4 * P : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp; push_cast; ring
    rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one, Complex.ofReal_re]
  have hupper : ∀ C : Matrix (Fin N) (Fin N) ℝ, C.IsSymm →
      ∀ Q, IsAdmissibleCov user P Q →
        capObj (effChannel H0 F Gmat C) Q ≤ Real.log (1 + 4 * P) := by
    intro C hC Q hQ
    rw [effChannel, hcap_block (scattering C) Q]
    set J := 1 + Yᴴ * scattering C * X
    set Q0 := Q.submatrix (Fin.castLE hNR) (Fin.castLE hNR)
    have hJ_norm : opNorm J ≤ 2 := by
      calc opNorm J
          ≤ opNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) + opNorm (Yᴴ * scattering C * X) := opNorm_add_le _ _
        _ ≤ 1 + (opNorm Yᴴ * opNorm (scattering C)) * opNorm X := by
              have h1 : opNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ 1 := opNorm_one_le
              have h2 : opNorm (Yᴴ * scattering C * X) ≤ (opNorm Yᴴ * opNorm (scattering C)) * opNorm X :=
                le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
              linarith
        _ ≤ 1 + (1 * 1) * 1 := by
              have hY' : opNorm Yᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_orthonormal Y hY_orth
              have hT' : opNorm (scattering C) ≤ 1 := scattering_opNorm_le_one hC
              have hX' : opNorm X ≤ 1 := opNorm_le_one_of_orthonormal X hX_orth
              have hprod : (opNorm Yᴴ * opNorm (scattering C)) * opNorm X ≤ (1 * 1) * 1 :=
                mul_le_mul (mul_le_mul hY' hT' (opNorm_nonneg _) zero_le_one) hX' (opNorm_nonneg _) (by norm_num)
              linarith
        _ = 2 := by norm_num
    have hQ0_psd : Q0.PosSemidef := hQ.1.submatrix (Fin.castLE hNR)
    have hQ0_tr : (Q0.trace).re ≤ P := by
      have hle : (Q0.trace).re ≤ (Q.trace).re := by
        rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
        calc ∑ i : Fin 1, (Q (Fin.castLE hNR i) (Fin.castLE hNR i)).re
            = ∑ j ∈ Finset.univ.image (Fin.castLE hNR), (Q j j).re := by
                rw [Finset.sum_image (fun x _ y _ h => Fin.castLE_injective hNR h)]
          _ ≤ ∑ j : Fin N_R, (Q j j).re :=
                Finset.sum_le_univ_sum_of_nonneg fun j => psd_diag_re_nonneg hQ.1 j
      linarith [hQ.2.2]
    simpa using (active_block_bound_and_eq (m := 1) le_rfl hP J Q0 hJ_norm hQ0_psd hQ0_tr).1
  have hCstar_eq : C_star user H0 F Gmat P = Real.log (1 + 4 * P) := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨capObj (effChannel H0 F Gmat Bstar) Qstar, Bstar, hBstar_mem, Qstar, hQstar_adm, rfl⟩
      rintro _ ⟨C, hC, Q, hQ, rfl⟩
      rw [continuousBSet_eq_graphSymmSet] at hC
      exact hupper C hC.1 Q hQ
    · rw [← hval_star]
      apply le_csSup (capacity_bddAbove user H0 F Gmat hP.le (hsymm_cont ⊤))
      exact ⟨Bstar, hBstar_mem, Qstar, hQstar_adm, rfl⟩
  refine ⟨H0, F, Gmat, ⟨Bstar, hBstar_mem, Qstar, hQstar_adm, hval_star.trans hCstar_eq.symm⟩, ?_⟩
  intro C hC Q hQ
  rw [continuousBSet_eq_graphSymmSet] at hC
  rw [hCstar_eq]
  have hle := hupper C hC.1 Q hQ
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [effChannel, hcap_block (scattering C) Q] at heq
  set J := 1 + Yᴴ * scattering C * X
  set Q0 := Q.submatrix (Fin.castLE hNR) (Fin.castLE hNR)
  have hJ_norm : opNorm J ≤ 2 := by
    calc opNorm J
        ≤ opNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) + opNorm (Yᴴ * scattering C * X) := opNorm_add_le _ _
      _ ≤ 1 + (opNorm Yᴴ * opNorm (scattering C)) * opNorm X := by
            have h1 : opNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ 1 := opNorm_one_le
            have h2 : opNorm (Yᴴ * scattering C * X) ≤ (opNorm Yᴴ * opNorm (scattering C)) * opNorm X :=
              le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
            linarith
      _ ≤ 1 + (1 * 1) * 1 := by
            have hY' : opNorm Yᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_orthonormal Y hY_orth
            have hT' : opNorm (scattering C) ≤ 1 := scattering_opNorm_le_one hC.1
            have hX' : opNorm X ≤ 1 := opNorm_le_one_of_orthonormal X hX_orth
            have hprod : (opNorm Yᴴ * opNorm (scattering C)) * opNorm X ≤ (1 * 1) * 1 :=
              mul_le_mul (mul_le_mul hY' hT' (opNorm_nonneg _) zero_le_one) hX' (opNorm_nonneg _) (by norm_num)
            linarith
      _ = 2 := by norm_num
  have hQ0_psd : Q0.PosSemidef := hQ.1.submatrix (Fin.castLE hNR)
  have hQ0_tr : (Q0.trace).re ≤ P := by
    have hle' : (Q0.trace).re ≤ (Q.trace).re := by
      rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
      calc ∑ i : Fin 1, (Q (Fin.castLE hNR i) (Fin.castLE hNR i)).re
          = ∑ j ∈ Finset.univ.image (Fin.castLE hNR), (Q j j).re := by
              rw [Finset.sum_image (fun x _ y _ h => Fin.castLE_injective hNR h)]
        _ ≤ ∑ j : Fin N_R, (Q j j).re :=
              Finset.sum_le_univ_sum_of_nonneg fun j => psd_diag_re_nonneg hQ.1 j
    linarith [hQ.2.2]
  have hJ_eq : Jᴴ * J = (4 : ℂ) • 1 :=
    (active_block_bound_and_eq (m := 1) le_rfl hP J Q0 hJ_norm hQ0_psd hQ0_tr).2 (by simpa using heq)
  have hTCX : scattering C * X = Y :=
    unitary_action_eq_of_block_norm (scattering C) (scattering_conjTranspose_mul hC.1) X Y hX_orth hY_orth hJ_eq
  set Z : Matrix (Fin N) (Fin 1) ℂ := resolvent C * X
  have hXZ : (1 + Complex.I • ofRealMat C) * Z = X := by
    rw [← Matrix.mul_assoc, one_add_I_mul_resolvent hC.1, Matrix.one_mul]
  have hYZ : (1 - Complex.I • ofRealMat C) * Z = Y := by
    rw [← hTCX, scattering_eq_cayley hC.1, Matrix.mul_assoc]
  have hZ_eq_W : Z = W := by
    ext i j
    have h1 := congrFun (congrFun hXZ i) j
    have h2 := congrFun (congrFun hYZ i) j
    have h3 := congrFun (congrFun hXW i) j
    have h4 := congrFun (congrFun hYW i) j
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply] at h1 h2 h3 h4
    have hsum : (2 : ℂ) * Z i j = (2 : ℂ) * W i j := by linear_combination h1 + h2 - h3 - h4
    exact mul_left_cancel₀ (by norm_num) hsum
  have hCW_eq : ofRealMat C * W = ofRealMat Bstar * W := by
    ext i j
    have h1 := congrFun (congrFun hXZ i) j
    have h2 := congrFun (congrFun hXW i) j
    rw [hZ_eq_W] at h1
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
    have hdiff : Complex.I * (ofRealMat C * W) i j = Complex.I * (ofRealMat Bstar * W) i j := by
      linear_combination h1 - h2
    exact mul_left_cancel₀ Complex.I_ne_zero hdiff
  have hba := congrFun (congrFun hCW_eq b) 0
  rw [hBW] at hba
  have hLHS : (ofRealMat C * W) b 0 = ((C b a : ℝ) : ℂ) / s2 := by
    rw [Matrix.mul_apply]
    simp only [ofRealMat, W, Matrix.map_apply]
    rw [Finset.sum_eq_single a]
    · simp [div_eq_mul_inv]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hLHS] at hba
  simp only [↓reduceIte] at hba
  have hCba_one : C b a = 1 := by
    have h1 : ((C b a : ℝ) : ℂ) = 1 := by
      have := congrArg (· * s2) hba
      rw [div_mul_cancel₀ _ hs2_ne, div_mul_cancel₀ _ hs2_ne] at this
      exact this
    exact Complex.ofReal_injective (by simpa using h1)
  have hCba_zero : C b a = 0 := hC.2 b a hab.symm (fun h => hnot h.symm)
  linarith

end InfoTheory.PaperProofs.RisConnectivity
