import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.NonEquivariantKnownCov

/-!
# Solvable Lower-Triangular Expanding-Box Prior, Stein Inequalities, and Power Cutoff

Support module for Theorem 2, Part (b) (`thm:nonequivariant`, unknown covariance `Σ ≻ 0`,
eq. 14) of *A Log-Concave Perturbation Barrier for Differentially Private Gaussian Estimation*.

Contains:
1. Unit lower-triangular matrices `unitLTMat` (`det = 1`, explicit inverse, shear action `shearLT`).
2. General product-box uniform measure `unifProdBox` and its shift-difference bound
   `unifProdBox_shift_sub_le` (`≤ B * (card ι) * η`).
3. Expanding solvable-group prior `priorM d M = (unifMuBox d M).prod (unifLTBox d M)` and the
   two Stein inequalities `priorM_translation_stein` and `priorM_shear_stein`.
4. Power cutoff `powWeight L p = max 0 (p ^ (32 log L / L) - L⁻⁴)` and its algebraic properties.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators MatrixOrder

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-! ### 1. Unit Lower-Triangular Matrices and Elementary Shear Action -/

/-- Index type for strictly lower-triangular entries `(i, j)` with `j < i`. -/
abbrev LTIdx (d : ℕ) := {p : Fin d × Fin d // p.2 < p.1}

/-- Unit lower-triangular matrix determined by its strictly lower-triangular entries `T`. -/
def unitLTMat {d : ℕ} (T : LTIdx d → ℝ) : Mat d :=
  Matrix.of fun i j => if h : j < i then T ⟨(i, j), h⟩ else if i = j then 1 else 0

@[simp] lemma unitLTMat_diag {d : ℕ} (T : LTIdx d → ℝ) (i : Fin d) :
    unitLTMat T i i = 1 := by
  simp [unitLTMat]

lemma unitLTMat_upper {d : ℕ} (T : LTIdx d → ℝ) {i j : Fin d} (h : i < j) :
    unitLTMat T i j = 0 := by
  have h1 : ¬ (j < i) := not_lt.mpr h.le
  have h2 : i ≠ j := h.ne
  simp [unitLTMat, h1, h2]

lemma unitLTMat_lower {d : ℕ} (T : LTIdx d → ℝ) {i j : Fin d} (h : j < i) :
    unitLTMat T i j = T ⟨(i, j), h⟩ := by
  simp [unitLTMat, h]

/-- Determinant of any unit lower-triangular matrix is `1`. -/
lemma det_unitLTMat {d : ℕ} (T : LTIdx d → ℝ) : (unitLTMat T).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp [unitLTMat_diag]
  · intro σ _ hσ1
    -- Pick the minimum `k : Fin d` with `σ k ≠ k`; then `σ⁻¹ k > k` so `unitLTMat T k (σ⁻¹ k) = 0`.
    have hne_set : (Finset.univ.filter fun i : Fin d => σ i ≠ i).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hσ1
      ext i
      by_contra hi
      simp only [Equiv.Perm.coe_one, id_eq] at hi
      have hmem : i ∈ Finset.univ.filter fun j : Fin d => σ j ≠ j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hi (congrArg Fin.val h)
      rw [h] at hmem; exact Finset.notMem_empty i hmem
    let k := (Finset.univ.filter fun i : Fin d => σ i ≠ i).min' hne_set
    have hk_ne : σ k ≠ k := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
    have hk_min : ∀ j : Fin d, j < k → σ j = j := by
      intro j hj
      by_contra hne
      have hmem : j ∈ Finset.univ.filter fun i : Fin d => σ i ≠ i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
      exact not_le.mpr hj (Finset.min'_le _ j hmem)
    let m := σ.symm k
    have hkm : k < m := by
      rcases lt_trichotomy k m with hlt | heq | hgt
      · exact hlt
      · exfalso; exact hk_ne (by calc σ k = σ m := congrArg σ heq
          _ = k := Equiv.apply_symm_apply σ k)
      · exfalso
        have hfix := hk_min m hgt
        have hkm' : σ m = k := Equiv.apply_symm_apply σ k
        exact hgt.ne (hfix.symm.trans hkm')
    have hprod0 : ∏ i : Fin d, unitLTMat T (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      have hσm : σ m = k := Equiv.apply_symm_apply σ k
      rw [hσm]
      exact unitLTMat_upper T hkm
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

lemma unitLTMat_mul_inv {d : ℕ} (T : LTIdx d → ℝ) :
    unitLTMat T * (unitLTMat T)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [det_unitLTMat]; exact one_ne_zero))

lemma unitLTMat_inv_mul {d : ℕ} (T : LTIdx d → ℝ) :
    (unitLTMat T)⁻¹ * unitLTMat T = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [det_unitLTMat]; exact one_ne_zero))

lemma continuous_unitLTMat_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun T : LTIdx d → ℝ => unitLTMat T i j) := by
  unfold unitLTMat
  simp only [Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const

lemma measurable_unitLTMat_entry {d : ℕ} (i j : Fin d) :
    Measurable (fun T : LTIdx d → ℝ => unitLTMat T i j) :=
  (continuous_unitLTMat_entry i j).measurable

lemma measurable_unitLTMat_inv_entry {d : ℕ} (i j : Fin d) :
    Measurable (fun T : LTIdx d → ℝ => (unitLTMat T)⁻¹ i j) := by
  have heq : (fun T : LTIdx d → ℝ => (unitLTMat T)⁻¹ i j) =
      fun T => (unitLTMat T).adjugate i j := by
    ext T
    rw [Matrix.inv_def, det_unitLTMat, Ring.inverse_one, one_smul]
  rw [heq]
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun k _ => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hkj : σ k = j
  · simp only [hkj, ite_true]; exact measurable_const
  · simp only [hkj, ite_false]; exact measurable_unitLTMat_entry (σ k) k

/-- Elementary lower-triangular shear action on `LTIdx d → ℝ` for `a < b`:
corresponds to right multiplication `unitLTMat T * elemDefMat b a t`. -/
def shearLT {d : ℕ} (T : LTIdx d → ℝ) (b a : Fin d) (t : ℝ) : LTIdx d → ℝ :=
  fun p => if p.1.2 = a ∧ b ≤ p.1.1 then T p + t * unitLTMat T p.1.1 b else T p

lemma unitLTMat_mul_elemDefMat {d : ℕ} (T : LTIdx d → ℝ) {b a : Fin d} (hab : a < b) (t : ℝ) :
    unitLTMat T * elemDefMat b a t = unitLTMat (shearLT T b a t) := by
  ext i j
  unfold elemDefMat
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, elemMat, Matrix.of_apply]
  have hsum : (∑ k : Fin d, unitLTMat T i k * if k = b ∧ j = a then (1 : ℝ) else 0) =
      if j = a then unitLTMat T i b else 0 := by
    by_cases hja : j = a
    · subst hja
      simp only [ite_true, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hja, ite_false, and_false, mul_zero, Finset.sum_const_zero]
  rw [hsum]
  by_cases hji : j < i
  · rw [unitLTMat_lower T hji, unitLTMat_lower (shearLT T b a t) hji]
    dsimp only [shearLT]
    by_cases hja : j = a
    · subst hja
      by_cases hbi : b ≤ i
      · simp [hbi]
      · have hib : i < b := lt_of_not_ge hbi
        simp [hbi, unitLTMat_upper T hib]
    · simp [hja]
  · have hij : i ≤ j := le_of_not_gt hji
    by_cases hja : j = a
    · subst hja
      have hib : i < b := lt_of_le_of_lt hij hab
      rw [if_pos rfl, unitLTMat_upper T hib, mul_zero, add_zero]
      unfold unitLTMat; simp [hji]
    · rw [if_neg hja, mul_zero, add_zero]
      unfold unitLTMat; simp [hji]

lemma unitLTMat_inv_mul_elemDefMatInv {d : ℕ} (T : LTIdx d → ℝ) {b a : Fin d} (hab : a < b) (t : ℝ) :
    (unitLTMat (shearLT T b a t))⁻¹ = elemDefMatInv b a t * (unitLTMat T)⁻¹ := by
  have hne : b ≠ a := hab.ne'
  have h1 : (elemDefMatInv b a t * (unitLTMat T)⁻¹) * unitLTMat (shearLT T b a t) = 1 := by
    rw [← unitLTMat_mul_elemDefMat T hab t, Matrix.mul_assoc,
        ← Matrix.mul_assoc (unitLTMat T)⁻¹ (unitLTMat T), unitLTMat_inv_mul, Matrix.one_mul,
        elemDefMatInv_mul b a (by simp [hne])]
  have h2 := congrArg (fun M => M * (unitLTMat (shearLT T b a t))⁻¹) h1
  simp only [Matrix.mul_assoc, unitLTMat_mul_inv, Matrix.mul_one, Matrix.one_mul] at h2
  exact h2.symm

lemma unitLTMat_posDef {d : ℕ} (T : LTIdx d → ℝ) :
    IsPD (unitLTMat T * Matrix.transpose (unitLTMat T)) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro x hx
    have hmul_ne : (Matrix.transpose (unitLTMat T)).mulVec x ≠ 0 := by
      intro h0
      apply hx
      have h1 := congrArg (fun v => (Matrix.transpose (unitLTMat T)⁻¹).mulVec v) h0
      simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
      rw [← Matrix.transpose_mul, unitLTMat_mul_inv, Matrix.transpose_one, Matrix.one_mulVec] at h1
      exact h1
    have hdot : dotProduct (star x) ((unitLTMat T * Matrix.transpose (unitLTMat T)).mulVec x) =
        euclidNormSq ((Matrix.transpose (unitLTMat T)).mulVec x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      unfold euclidNormSq dotProduct; simp only [sq]
    rw [hdot]
    by_contra hle
    push_neg at hle
    have hzero : euclidNormSq ((Matrix.transpose (unitLTMat T)).mulVec x) = 0 :=
      le_antisymm hle (euclidNormSq_nonneg _)
    apply hmul_ne
    ext i
    have hi : ((Matrix.transpose (unitLTMat T)).mulVec x i) ^ 2 ≤ 0 := by
      calc ((Matrix.transpose (unitLTMat T)).mulVec x i) ^ 2
          ≤ euclidNormSq ((Matrix.transpose (unitLTMat T)).mulVec x) :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = 0 := hzero
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

/-! ### 2. General Product-Box Uniform Measure and Shift Bound -/

/-- General product box `∏ k, [-r k, r k]` on `ι → ℝ`. -/
def prodBox {ι : Type*} (r : ι → ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun k : ι => Icc (-r k) (r k)

lemma measurableSet_prodBox {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    MeasurableSet (prodBox r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma volume_prodBox {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ k, 0 < r k) :
    (volume : Measure (ι → ℝ)) (prodBox r) = ENNReal.ofReal (∏ k : ι, 2 * r k) := by
  unfold prodBox
  rw [MeasureTheory.volume_pi_pi]
  have h1 : ∀ k : ι, (volume : Measure ℝ) (Icc (-r k) (r k)) = ENNReal.ofReal (2 * r k) := fun k => by
    rw [Real.volume_Icc]; congr 1; ring
  simp_rw [h1]
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => by linarith [hr k]]

/-- Normalized uniform probability measure on `prodBox r`. -/
noncomputable def unifProdBox {ι : Type*} [Fintype ι] (r : ι → ℝ) : Measure (ι → ℝ) :=
  ((volume : Measure (ι → ℝ)) (prodBox r))⁻¹ • (volume : Measure (ι → ℝ)).restrict (prodBox r)

lemma isProbabilityMeasure_unifProdBox {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ k, 0 < r k) :
    IsProbabilityMeasure (unifProdBox r) := by
  refine ⟨?_⟩
  unfold unifProdBox
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_prodBox hr]
  have hpos : 0 < ∏ k : ι, 2 * r k := Finset.prod_pos fun k _ => by linarith [hr k]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Volume of a single slab `Icc (-r) r \ Icc (-r + v) (r + v)` is at most `|v|`. -/
private lemma volume_Icc_diff_shift_le {r v : ℝ} (hr : 0 < r) :
    (volume : Measure ℝ) (Icc (-r) r \ Icc (-r + v) (r + v)) ≤ ENNReal.ofReal |v| := by
  by_cases hv : 0 ≤ v
  · have hsub : Icc (-r) r \ Icc (-r + v) (r + v) ⊆ Ico (-r) (-r + v) := by
      intro x ⟨hx1, hx2⟩
      refine ⟨hx1.1, ?_⟩
      by_contra hge
      push_neg at hge
      exact hx2 ⟨hge, by linarith [hx1.2]⟩
    calc (volume : Measure ℝ) (Icc (-r) r \ Icc (-r + v) (r + v))
        ≤ volume (Ico (-r) (-r + v)) := measure_mono hsub
      _ = ENNReal.ofReal ((-r + v) - (-r)) := Real.volume_Ico
      _ = ENNReal.ofReal |v| := by rw [abs_of_nonneg hv]; congr 1; ring
  · push_neg at hv
    have hsub : Icc (-r) r \ Icc (-r + v) (r + v) ⊆ Ioc (r + v) r := by
      intro x ⟨hx1, hx2⟩
      refine ⟨?_, hx1.2⟩
      by_contra hle
      push_neg at hle
      exact hx2 ⟨by linarith [hx1.1], hle⟩
    calc (volume : Measure ℝ) (Icc (-r) r \ Icc (-r + v) (r + v))
        ≤ volume (Ioc (r + v) r) := measure_mono hsub
      _ = ENNReal.ofReal (r - (r + v)) := Real.volume_Ioc
      _ = ENNReal.ofReal |v| := by rw [abs_of_neg hv]; congr 1; ring

/-- **General product-box shift-difference bound:**
If `|v k| ≤ η * r k` for all `k : ι` (`η ≥ 0`), then for any bounded measurable `h` (`|h x| ≤ B`),
`|∫ x, h (x + v) ∂(unifProdBox r) - ∫ x, h x ∂(unifProdBox r)| ≤ B * (card ι : ℝ) * η`. -/
lemma unifProdBox_shift_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr : ∀ k, 0 < r k) {v : ι → ℝ} {η B : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hv : ∀ k, |v k| ≤ η * r k)
    {h : (ι → ℝ) → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ B) :
    |(∫ x, h (x + v) ∂(unifProdBox r)) - (∫ x, h x ∂(unifProdBox r))| ≤
      B * (Fintype.card ι : ℝ) * η := by
  have hprod_pos : 0 < ∏ k : ι, 2 * r k := Finset.prod_pos fun k _ => by linarith [hr k]
  have hvol_eq : (volume : Measure (ι → ℝ)) (prodBox r) = ENNReal.ofReal (∏ k : ι, 2 * r k) :=
    volume_prodBox hr
  have hvol_ne_top : (volume : Measure (ι → ℝ)) (prodBox r) ≠ ⊤ := by
    rw [hvol_eq]; exact ENNReal.ofReal_ne_top
  have hinv_toReal : ((volume : Measure (ι → ℝ)) (prodBox r))⁻¹.toReal = (∏ k : ι, 2 * r k)⁻¹ := by
    rw [hvol_eq, ENNReal.toReal_inv, ENNReal.toReal_ofReal hprod_pos.le]
  have hint_unif : ∀ f : (ι → ℝ) → ℝ, Measurable f → (∀ x, |f x| ≤ B) →
      (∫ x, f x ∂(unifProdBox r)) =
        (∏ k : ι, 2 * r k)⁻¹ * ∫ x, (prodBox r).indicator f x ∂volume := by
    intro f _ _
    unfold unifProdBox
    rw [integral_smul_measure, smul_eq_mul, hinv_toReal,
        integral_indicator (measurableSet_prodBox r)]
  rw [hint_unif (fun x => h (x + v)) (hh_meas.comp (measurable_id.add measurable_const)) (fun x => hh_bdd _),
      hint_unif h hh_meas hh_bdd, ← mul_sub]
  have hshift_eq : (∫ x, (prodBox r).indicator (fun x => h (x + v)) x ∂volume) =
      ∫ x, ((fun x => x - v) ⁻¹' prodBox r).indicator h x ∂volume := by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (ι → ℝ)))
      (fun x : ι → ℝ => (prodBox r).indicator (fun y => h (y + v)) x) v
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hmem : x - v ∈ prodBox r
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show x ∈ (fun y => y - v) ⁻¹' prodBox r from hmem)]
      simp
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show x ∉ (fun y => y - v) ⁻¹' prodBox r from hmem)]
  rw [hshift_eq]
  -- Helper: for any shift w with |w k| ≤ η * r k, volume (prodBox r \ (fun x => x - w) ⁻¹' prodBox r) ≤ (card ι * η / 2) * volume (prodBox r)
  have hdiff_le : ∀ w : ι → ℝ, (∀ k, |w k| ≤ η * r k) →
      (volume : Measure (ι → ℝ)) (prodBox r \ ((fun x => x - w) ⁻¹' prodBox r)) ≤
        ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ k : ι, 2 * r k) := by
    intro w hw
    let slab : ι → Set (ι → ℝ) := fun k =>
      Set.univ.pi fun j => if j = k then Icc (-r k) (r k) \ Icc (-r k + w k) (r k + w k) else Icc (-r j) (r j)
    have hsub : prodBox r \ ((fun x => x - w) ⁻¹' prodBox r) ⊆ ⋃ k : ι, slab k := by
      intro x ⟨hx1, hx2⟩
      simp only [Set.mem_preimage, prodBox, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx1 hx2
      rcases hx2 with ⟨k, hk⟩
      refine Set.mem_iUnion.mpr ⟨k, fun j _ => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        dsimp only; rw [if_pos rfl]
        refine ⟨hx1 j, fun hmem => hk ?_⟩
        simp only [Pi.sub_apply]
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · dsimp only; rw [if_neg hjk]; exact hx1 j
    have hslab_le : ∀ k : ι, (volume : Measure (ι → ℝ)) (slab k) ≤
        ENNReal.ofReal ((η / 2) * ∏ j : ι, 2 * r j) := by
      intro k
      dsimp only [slab]
      rw [MeasureTheory.volume_pi_pi]
      have hsplit : (∏ j : ι, volume (if j = k then Icc (-r k) (r k) \ Icc (-r k + w k) (r k + w k) else Icc (-r j) (r j))) =
          volume (Icc (-r k) (r k) \ Icc (-r k + w k) (r k + w k)) *
            ∏ j ∈ Finset.univ.erase k, volume (Icc (-r j) (r j)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl]
        congr 1; exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hsplit]
      have hrest : (∏ j ∈ Finset.univ.erase k, (volume : Measure ℝ) (Icc (-r j) (r j))) =
          ENNReal.ofReal (∏ j ∈ Finset.univ.erase k, 2 * r j) := by
        have h1 : ∀ j ∈ Finset.univ.erase k, (volume : Measure ℝ) (Icc (-r j) (r j)) = ENNReal.ofReal (2 * r j) :=
          fun j _ => by rw [Real.volume_Icc]; congr 1; ring
        rw [Finset.prod_congr rfl h1, ENNReal.ofReal_prod_of_nonneg fun j _ => by linarith [hr j]]
      rw [hrest]
      calc volume (Icc (-r k) (r k) \ Icc (-r k + w k) (r k + w k)) * ENNReal.ofReal (∏ j ∈ Finset.univ.erase k, 2 * r j)
          ≤ ENNReal.ofReal |w k| * ENNReal.ofReal (∏ j ∈ Finset.univ.erase k, 2 * r j) :=
            mul_le_mul_of_nonneg_right (volume_Icc_diff_shift_le (hr k)) zero_le
        _ ≤ ENNReal.ofReal (η * r k) * ENNReal.ofReal (∏ j ∈ Finset.univ.erase k, 2 * r j) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hw k)) zero_le
        _ = ENNReal.ofReal ((η * r k) * ∏ j ∈ Finset.univ.erase k, 2 * r j) :=
            (ENNReal.ofReal_mul (mul_nonneg hη (hr k).le)).symm
        _ = ENNReal.ofReal ((η / 2) * ∏ j : ι, 2 * r j) := by
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ (fun j => 2 * r j) (Finset.mem_univ k)]; ring
    calc (volume : Measure (ι → ℝ)) (prodBox r \ ((fun x => x - w) ⁻¹' prodBox r))
        ≤ volume (⋃ k : ι, slab k) := measure_mono hsub
      _ ≤ ∑ k : ι, volume (slab k) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : ι, ENNReal.ofReal ((η / 2) * ∏ j : ι, 2 * r j) := Finset.sum_le_sum fun k _ => hslab_le k
      _ = (Fintype.card ι : ℕ) • ENNReal.ofReal ((η / 2) * ∏ j : ι, 2 * r j) := by
          rw [Finset.sum_const, Finset.card_univ]
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ j : ι, 2 * r j) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  -- Bound the two pieces of symmDiff:
  let D1 : Set (ι → ℝ) := ((fun x => x - v) ⁻¹' prodBox r) \ prodBox r
  let D2 : Set (ι → ℝ) := prodBox r \ ((fun x => x - v) ⁻¹' prodBox r)
  have hpre_meas : MeasurableSet ((fun x => x - v) ⁻¹' prodBox r) :=
    (measurableSet_prodBox r).preimage (measurable_id.sub measurable_const)
  have hD1_meas : MeasurableSet D1 := hpre_meas.diff (measurableSet_prodBox r)
  have hD2_meas : MeasurableSet D2 := (measurableSet_prodBox r).diff hpre_meas
  have hD2_vol := hdiff_le v hv
  have hD1_vol : (volume : Measure (ι → ℝ)) D1 ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ k : ι, 2 * r k) := by
    have hmp : MeasurePreserving (fun x : ι → ℝ => x + v) volume volume :=
      measurePreserving_add_right volume v
    have hpre_eq : (fun x : ι → ℝ => x + v) ⁻¹' D1 = prodBox r \ ((fun x => x - (-v)) ⁻¹' prodBox r) := by
      ext x; simp [D1, sub_neg_eq_add]
    have hvol_eq1 : volume D1 = volume (prodBox r \ ((fun x => x - (-v)) ⁻¹' prodBox r)) := by
      rw [← hpre_eq, hmp.measure_preimage hD1_meas.nullMeasurableSet]
    rw [hvol_eq1]
    exact hdiff_le (-v) fun k => by simpa [Pi.neg_apply] using hv k
  -- Combine integrals via D1 ∪ D2
  have hint1 : Integrable (((fun x => x - v) ⁻¹' prodBox r).indicator h) volume := by
    have hvol_pre : (volume : Measure (ι → ℝ)) ((fun x => x - v) ⁻¹' prodBox r) < ⊤ := by
      have hmp : MeasurePreserving (fun x : ι → ℝ => x - v) volume volume :=
        measurePreserving_sub_right volume v
      rw [hmp.measure_preimage (measurableSet_prodBox r).nullMeasurableSet]
      exact hvol_ne_top.lt_top
    refine (integrable_indicator_iff hpre_meas).mpr ?_
    exact IntegrableOn.of_bound hvol_pre hh_meas.aestronglyMeasurable B (ae_of_all _ fun x => hh_bdd x)
  have hint2 : Integrable ((prodBox r).indicator h) volume := by
    have hvol_box_lt : volume (prodBox r) < ⊤ := hvol_ne_top.lt_top
    haveI : Fact (volume (prodBox r) < ⊤) := ⟨hvol_box_lt⟩
    refine (integrable_indicator_iff (measurableSet_prodBox r)).mpr ?_
    exact IntegrableOn.of_bound hvol_box_lt hh_meas.aestronglyMeasurable B (ae_of_all _ fun x => hh_bdd x)
  have hD_vol_lt : volume (D1 ∪ D2) < ⊤ := by
    calc volume (D1 ∪ D2) ≤ volume D1 + volume D2 := measure_union_le D1 D2
      _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ k : ι, 2 * r k) +
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ k : ι, 2 * r k) := add_le_add hD1_vol hD2_vol
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hdom_int : Integrable ((D1 ∪ D2).indicator (fun _ => B)) volume :=
    (integrable_indicator_iff (hD1_meas.union hD2_meas)).mpr (integrableOn_const hD_vol_lt.ne)
  rw [← integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.mpr hprod_pos)]
  have hdiff_int_le : |∫ x, (((fun x => x - v) ⁻¹' prodBox r).indicator h x - (prodBox r).indicator h x) ∂volume| ≤
      B * ((Fintype.card ι : ℝ) * η * ∏ k : ι, 2 * r k) := by
    calc |∫ x, (((fun x => x - v) ⁻¹' prodBox r).indicator h x - (prodBox r).indicator h x) ∂volume|
        ≤ ∫ x, |((fun x => x - v) ⁻¹' prodBox r).indicator h x - (prodBox r).indicator h x| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (D1 ∪ D2).indicator (fun _ => B) x ∂volume := by
          refine integral_mono (hint1.sub hint2).abs hdom_int fun x => ?_
          by_cases hx1 : x ∈ (fun y => y - v) ⁻¹' prodBox r <;> by_cases hx2 : x ∈ prodBox r
          · simp [hx1, hx2, Set.indicator_nonneg (fun _ _ => hB)]
          · have hmem : x ∈ D1 ∪ D2 := Or.inl ⟨hx1, hx2⟩
            rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, sub_zero, Set.indicator_of_mem hmem]
            exact hh_bdd x
          · have hmem : x ∈ D1 ∪ D2 := Or.inr ⟨hx2, hx1⟩
            rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_sub, abs_neg, Set.indicator_of_mem hmem]
            exact hh_bdd x
          · simp [hx1, hx2, Set.indicator_nonneg (fun _ _ => hB)]
      _ = (volume.real (D1 ∪ D2)) * B := by
          rw [integral_indicator_const _ (hD1_meas.union hD2_meas), smul_eq_mul]
      _ ≤ ((Fintype.card ι : ℝ) * η * ∏ k : ι, 2 * r k) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          rw [Measure.real_def]
          have hvol_le : volume (D1 ∪ D2) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η * ∏ k : ι, 2 * r k) := by
            calc volume (D1 ∪ D2) ≤ volume D1 + volume D2 := measure_union_le D1 D2
              _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ k : ι, 2 * r k) +
                  ENNReal.ofReal ((Fintype.card ι : ℝ) * (η / 2) * ∏ k : ι, 2 * r k) := add_le_add hD1_vol hD2_vol
              _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * η * ∏ k : ι, 2 * r k) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          exact (ENNReal.toReal_le_toReal hD_vol_lt.ne ENNReal.ofReal_ne_top).mpr hvol_le |>.trans
            (by rw [ENNReal.toReal_ofReal (by positivity)])
      _ = B * ((Fintype.card ι : ℝ) * η * ∏ k : ι, 2 * r k) := mul_comm _ _
  calc (∏ k : ι, 2 * r k)⁻¹ * |∫ x, _ ∂volume|
      ≤ (∏ k : ι, 2 * r k)⁻¹ * (B * ((Fintype.card ι : ℝ) * η * ∏ k : ι, 2 * r k)) :=
        mul_le_mul_of_nonneg_left hdiff_int_le (inv_pos.mpr hprod_pos).le
    _ = B * (Fintype.card ι : ℝ) * η := by field_simp [hprod_pos.ne']

/-! ### 3. Expanding Solvable-Group Prior `Π_M` and Its Two Stein Inequalities -/

/-- Half-widths for `μ_i ∈ [-M^(i+1), M^(i+1)]`. -/
def muRadii (d : ℕ) (M : ℝ) : Fin d → ℝ := fun i => M ^ (i.val + 1)

/-- Half-widths for `T_{ij} ∈ [-M^(i-j), M^(i-j)]` (`j < i`). -/
def ltRadii (d : ℕ) (M : ℝ) : LTIdx d → ℝ := fun p => M ^ (p.1.1.val - p.1.2.val)

/-- Uniform prior on the expanding `μ`-box. -/
noncomputable def unifMuBox (d : ℕ) (M : ℝ) : Measure (Vec d) := unifProdBox (muRadii d M)

/-- Uniform prior on the expanding unit lower-triangular `T`-box. -/
noncomputable def unifLTBox (d : ℕ) (M : ℝ) : Measure (LTIdx d → ℝ) := unifProdBox (ltRadii d M)

/-- Product uniform prior `Π_M` on `(μ, T) ∈ ℝ^d × (LTIdx d → ℝ)`. -/
noncomputable def priorM (d : ℕ) (M : ℝ) : Measure (Vec d × (LTIdx d → ℝ)) :=
  (unifMuBox d M).prod (unifLTBox d M)

lemma isProbabilityMeasure_unifMuBox {d : ℕ} {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (unifMuBox d M) :=
  isProbabilityMeasure_unifProdBox fun i => pow_pos hM (i.val + 1)

lemma isProbabilityMeasure_unifLTBox {d : ℕ} {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (unifLTBox d M) :=
  isProbabilityMeasure_unifProdBox fun p => pow_pos hM (p.1.1.val - p.1.2.val)

lemma isProbabilityMeasure_priorM {d : ℕ} {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (priorM d M) := by
  haveI := isProbabilityMeasure_unifMuBox (d := d) hM
  haveI := isProbabilityMeasure_unifLTBox (d := d) hM
  unfold priorM; infer_instance

/-- For `T ∈ prodBox (ltRadii d M)` and `M ≥ 1`, every entry satisfies `|unitLTMat T i j| ≤ M^(i - j)`. -/
lemma abs_unitLTMat_le_of_mem_ltBox {d : ℕ} {M : ℝ} (hM : 1 ≤ M) {T : LTIdx d → ℝ}
    (hT : T ∈ prodBox (ltRadii d M)) (i j : Fin d) :
    |unitLTMat T i j| ≤ M ^ (i.val - j.val) := by
  by_cases hji : j < i
  · rw [unitLTMat_lower T hji]
    have hmem := hT ⟨(i, j), hji⟩ (Set.mem_univ _)
    exact abs_le.mpr hmem
  · by_cases hij : i = j
    · subst hij; rw [unitLTMat_diag, Nat.sub_self, pow_zero, abs_one]
    · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt hji) hij
      rw [unitLTMat_upper T hlt, abs_zero]
      exact pow_nonneg (by linarith) _

/-- Translation shift bound on `priorM d M`: shifting `μ ↦ μ + t * T e_a` changes `E_{Π_M}[h]` by at most `B d t / M`. -/
lemma priorM_trans_shift_sub_le {d : ℕ} (a : Fin d) {M B t : ℝ}
    (hM : 1 ≤ M) (hB : 0 ≤ B) (ht0 : 0 < t)
    {h : Vec d × (LTIdx d → ℝ) → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ p, |h p| ≤ B) :
    |(∫ p, h (p.1 + t • (unitLTMat p.2).mulVec (stdBasis a), p.2) ∂(priorM d M)) -
      (∫ p, h p ∂(priorM d M))| ≤ B * (d : ℝ) * t / M := by
  have hM_pos : 0 < M := by linarith
  haveI := isProbabilityMeasure_unifMuBox (d := d) hM_pos
  haveI := isProbabilityMeasure_unifLTBox (d := d) hM_pos
  haveI := isProbabilityMeasure_priorM (d := d) hM_pos
  have hm_shift : Measurable (fun p : Vec d × (LTIdx d → ℝ) =>
      (p.1 + t • (unitLTMat p.2).mulVec (stdBasis a), p.2)) := by
    have hm_vec : Measurable (fun p : Vec d × (LTIdx d → ℝ) => t • (unitLTMat p.2).mulVec (stdBasis a)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      have heq : (fun p : Vec d × (LTIdx d → ℝ) => (t • (unitLTMat p.2).mulVec (stdBasis a)) i) =
          fun p => t * unitLTMat p.2 i a := by
        ext p; simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, stdBasis]
      rw [heq]
      exact measurable_const.mul ((measurable_unitLTMat_entry i a).comp measurable_snd)
    exact (measurable_fst.add hm_vec).prodMk measurable_snd
  have hint1 : Integrable (fun p => h (p.1 + t • (unitLTMat p.2).mulVec (stdBasis a), p.2)) (priorM d M) :=
    Integrable.of_bound (hh_meas.comp hm_shift).aestronglyMeasurable B
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hh_bdd _)
  have hint2 : Integrable h (priorM d M) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hh_bdd _)
  unfold priorM
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
  have hint_T1 : Integrable (fun T => ∫ μ, h (μ + t • (unitLTMat T).mulVec (stdBasis a), T) ∂(unifMuBox d M)) (unifLTBox d M) :=
    hint1.integral_prod_right
  have hint_T2 : Integrable (fun T => ∫ μ, h (μ, T) ∂(unifMuBox d M)) (unifLTBox d M) :=
    hint2.integral_prod_right
  rw [← integral_sub hint_T1 hint_T2]
  -- Restrict to T ∈ prodBox (ltRadii d M) since unifLTBox is supported there!
  have hae_T : ∀ᵐ T ∂(unifLTBox d M), T ∈ prodBox (ltRadii d M) := by
    rw [ae_iff]
    unfold unifLTBox unifProdBox
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_prodBox _)]
    have hdisj : {T | T ∉ prodBox (ltRadii d M)} ∩ prodBox (ltRadii d M) = ∅ := by
      ext T; simp
    rw [hdisj, measure_empty, mul_zero]
  calc |∫ T, ((∫ μ, h (μ + t • (unitLTMat T).mulVec (stdBasis a), T) ∂(unifMuBox d M)) -
          (∫ μ, h (μ, T) ∂(unifMuBox d M))) ∂(unifLTBox d M)|
      ≤ ∫ T, |(∫ μ, h (μ + t • (unitLTMat T).mulVec (stdBasis a), T) ∂(unifMuBox d M)) -
          (∫ μ, h (μ, T) ∂(unifMuBox d M))| ∂(unifLTBox d M) := abs_integral_le_integral_abs
    _ ≤ ∫ _T, (B * (d : ℝ) * (t / M)) ∂(unifLTBox d M) := by
        refine integral_mono_ae (hint_T1.sub hint_T2).abs (integrable_const _) ?_
        filter_upwards [hae_T] with T hT
        have hv : ∀ i : Fin d, |(t • (unitLTMat T).mulVec (stdBasis a)) i| ≤ (t / M) * muRadii d M i := by
          intro i
          have heq : (t • (unitLTMat T).mulVec (stdBasis a)) i = t * unitLTMat T i a := by
            simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, stdBasis]
          rw [heq, abs_mul, abs_of_pos ht0]
          have h1 := abs_unitLTMat_le_of_mem_ltBox hM hT i a
          have hpow : M ^ (i.val - a.val) ≤ M ^ i.val :=
            pow_le_pow_right₀ hM (Nat.sub_le i.val a.val)
          have hmul : (t / M) * muRadii d M i = t * M ^ i.val := by
            dsimp only [muRadii]; rw [pow_succ]; field_simp [hM_pos.ne']
          rw [hmul]
          exact mul_le_mul_of_nonneg_left (le_trans h1 hpow) ht0.le
        have hbd := unifProdBox_shift_sub_le (r := muRadii d M) (fun i => pow_pos hM_pos _)
          (div_nonneg ht0.le hM_pos.le) hB hv
          (hh_meas.comp (measurable_id.prodMk measurable_const)) (fun μ => hh_bdd (μ, T))
        simpa [unifMuBox, Fintype.card_fin] using hbd
    _ = B * (d : ℝ) * t / M := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring

/-- Shear shift bound on `priorM d M` for `a < b`:
shifting `T ↦ shearLT T b a t` changes `E_{Π_M}[h]` by at most `B d t / M`. -/
lemma priorM_shear_shift_sub_le {d : ℕ} {b a : Fin d} (hab : a < b) {M B t : ℝ}
    (hM : 1 ≤ M) (hB : 0 ≤ B) (ht0 : 0 < t)
    {h : Vec d × (LTIdx d → ℝ) → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ p, |h p| ≤ B) :
    |(∫ p, h (p.1, shearLT p.2 b a t) ∂(priorM d M)) - (∫ p, h p ∂(priorM d M))| ≤
      B * (d : ℝ) * t / M := by
  have hM_pos : 0 < M := by linarith
  haveI := isProbabilityMeasure_unifMuBox (d := d) hM_pos
  haveI := isProbabilityMeasure_unifLTBox (d := d) hM_pos
  haveI := isProbabilityMeasure_priorM (d := d) hM_pos
  -- Measurability of shearLT
  have hm_shear : Measurable (fun T : LTIdx d → ℝ => shearLT T b a t) := by
    refine measurable_pi_iff.mpr fun p => ?_
    dsimp only [shearLT]
    split_ifs
    · exact (measurable_pi_apply p).add (measurable_const.mul (measurable_unitLTMat_entry p.1.1 b))
    · exact measurable_pi_apply p
  have hint1 : Integrable (fun p => h (p.1, shearLT p.2 b a t)) (priorM d M) :=
    Integrable.of_bound (hh_meas.comp (measurable_fst.prodMk (hm_shear.comp measurable_snd))).aestronglyMeasurable B
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hh_bdd _)
  have hint2 : Integrable h (priorM d M) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hh_bdd _)
  -- First reduce to fixed μ, then decompose LTIdx d into column a vs columns ≠ a!
  unfold priorM
  rw [integral_prod _ hint1, integral_prod _ hint2]
  have hint_μ1 : Integrable (fun μ => ∫ T, h (μ, shearLT T b a t) ∂(unifLTBox d M)) (unifMuBox d M) :=
    hint1.integral_prod_left
  have hint_μ2 : Integrable (fun μ => ∫ T, h (μ, T) ∂(unifLTBox d M)) (unifMuBox d M) :=
    hint2.integral_prod_left
  rw [← integral_sub hint_μ1 hint_μ2]
  -- Split LTIdx d by predicate `p.1.2 = a`
  let P : LTIdx d → Prop := fun p => p.1.2 = a
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : LTIdx d => ℝ) P
  let r1 : {p : LTIdx d // P p} → ℝ := fun p => ltRadii d M p.1
  let r2 : {p : LTIdx d // ¬ P p} → ℝ := fun p => ltRadii d M p.1
  have hr1 : ∀ p, 0 < r1 p := fun p => pow_pos hM_pos _
  have hr2 : ∀ p, 0 < r2 p := fun p => pow_pos hM_pos _
  haveI := isProbabilityMeasure_unifProdBox hr1
  haveI := isProbabilityMeasure_unifProdBox hr2
  -- Show MeasurePreserving e (unifLTBox d M) ((unifProdBox r1).prod (unifProdBox r2))
  have hmp_e : MeasurePreserving e (unifLTBox d M) ((unifProdBox r1).prod (unifProdBox r2)) := by
    have hvol_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piEquivPiSubtypeProd (fun _ : LTIdx d => ℝ) P
    have hbox_eq : e ⁻¹' (prodBox r1 ×ˢ prodBox r2) = prodBox (ltRadii d M) := by
      ext T
      simp only [Set.mem_preimage, Set.mem_prod, prodBox, Set.mem_pi, Set.mem_univ, forall_const,
                 e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_apply]
      constructor
      · intro ⟨h1, h2⟩ p
        by_cases hp : P p
        · exact h1 ⟨p, hp⟩
        · exact h2 ⟨p, hp⟩
      · intro hT
        exact ⟨fun p => hT p.1, fun p => hT p.1⟩
    have hvol_eq : (volume : Measure (LTIdx d → ℝ)) (prodBox (ltRadii d M)) =
        volume (prodBox r1) * volume (prodBox r2) := by
      rw [← hbox_eq, hvol_mp.measure_preimage ((measurableSet_prodBox r1).prod (measurableSet_prodBox r2)).nullMeasurableSet,
          Measure.prod_prod]
    refine ⟨e.measurable, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply e.measurable hs]
    dsimp only [unifLTBox, unifProdBox]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs.preimage e.measurable),
        hvol_eq, ← hbox_eq, ← Set.preimage_inter,
        hvol_mp.measure_preimage (hs.inter ((measurableSet_prodBox r1).prod (measurableSet_prodBox r2))).nullMeasurableSet,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.smul_apply, smul_eq_mul,
        Measure.prod_restrict, Measure.restrict_apply hs, ENNReal.mul_inv]
    · left; rw [volume_prodBox hr1]; exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun k _ => by linarith [hr1 k])).ne'
    · left; rw [volume_prodBox hr1]; exact ENNReal.ofReal_ne_top
  -- Card of {p : LTIdx d // P p} is ≤ d (injects into Fin d via p.1.1.1)
  have hcard_le : (Fintype.card {p : LTIdx d // P p} : ℝ) ≤ (d : ℝ) := by
    have hinj : Function.Injective (fun p : {p : LTIdx d // P p} => p.1.1.1) := by
      intro p q hpq
      ext1; ext1; exact Prod.ext hpq (p.2.trans q.2.symm)
    exact Nat.cast_le.mpr ((Fintype.card_le_of_injective _ hinj).trans (by simp))
  -- For fixed μ, bound |∫ h(μ, shearLT T) - ∫ h(μ, T)| ≤ B * d * t / M
  have hper_μ : ∀ μ : Vec d,
      |(∫ T, h (μ, shearLT T b a t) ∂(unifLTBox d M)) - (∫ T, h (μ, T) ∂(unifLTBox d M))| ≤
        B * (d : ℝ) * t / M := by
    intro μ
    let f : ({p : LTIdx d // P p} → ℝ) × ({p : LTIdx d // ¬ P p} → ℝ) → ℝ :=
      fun q => h (μ, e.symm q)
    have hf_meas : Measurable f := hh_meas.comp (measurable_const.prodMk e.symm.measurable)
    -- Shift vector on column a depending ONLY on T2 : {p // ¬ P p} → ℝ
    let shiftVec : ({p : LTIdx d // ¬ P p} → ℝ) → ({p : LTIdx d // P p} → ℝ) :=
      fun T2 p => if hbi : b ≤ p.1.1.1 then
        if hlt : b < p.1.1.1 then t * T2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩
        else t
      else 0
    have hact : ∀ q : ({p : LTIdx d // P p} → ℝ) × ({p : LTIdx d // ¬ P p} → ℝ),
        e (shearLT (e.symm q) b a t) = (q.1 + shiftVec q.2, q.2) := by
      intro ⟨T1, T2⟩
      ext1
      · ext p
        change shearLT (e.symm (T1, T2)) b a t p.1 = T1 p + shiftVec T2 p
        dsimp only [shearLT, shiftVec]
        have hp_eq : e.symm (T1, T2) p.1 = T1 p := by
          have := congrArg (fun x => x.1 p) (e.apply_symm_apply (T1, T2)); exact this
        rw [hp_eq]
        by_cases hbi : b ≤ p.1.1.1
        · rw [if_pos ⟨p.2, hbi⟩, dif_pos hbi]
          by_cases hlt : b < p.1.1.1
          · rw [dif_pos hlt, unitLTMat_lower _ hlt]
            have hT2 : e.symm (T1, T2) ⟨(p.1.1.1, b), hlt⟩ = T2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩ := by
              have := congrArg (fun x => x.2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩) (e.apply_symm_apply (T1, T2))
              exact this
            rw [hT2]
          · have heq : p.1.1.1 = b := le_antisymm (le_of_not_gt hlt) hbi
            rw [dif_neg hlt, heq, unitLTMat_diag, mul_one]
        · rw [if_neg (fun h => hbi h.2), dif_neg hbi, add_zero]
      · ext p
        change shearLT (e.symm (T1, T2)) b a t p.1 = T2 p
        dsimp only [shearLT]
        rw [if_neg (fun h => p.2 h.1)]
        have := congrArg (fun x => x.2 p) (e.apply_symm_apply (T1, T2)); exact this
    -- Rewrite both integrals via hmp_e!
    have hI1 : (∫ T, h (μ, shearLT T b a t) ∂(unifLTBox d M)) =
        ∫ q, f (q.1 + shiftVec q.2, q.2) ∂((unifProdBox r1).prod (unifProdBox r2)) := by
      have hm_sh : Measurable (fun q : ({p : LTIdx d // P p} → ℝ) × ({p : LTIdx d // ¬ P p} → ℝ) =>
          (q.1 + shiftVec q.2, q.2)) := by
        refine Measurable.prodMk (measurable_fst.add (measurable_pi_iff.mpr fun p => ?_)) measurable_snd
        change Measurable (fun q : ({p : LTIdx d // P p} → ℝ) × ({p : LTIdx d // ¬ P p} → ℝ) =>
          if hbi : b ≤ p.1.1.1 then
            if hlt : b < p.1.1.1 then t * q.2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩
            else t
          else 0)
        split_ifs
        · exact measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)
        · exact measurable_const
        · exact measurable_const
      rw [← hmp_e.map_eq, integral_map e.measurable.aemeasurable
          (by rw [hmp_e.map_eq]; exact (hf_meas.comp hm_sh).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun T => ?_)
      dsimp only [f]
      have h1 : (e T).1 + shiftVec (e T).2 = (e (shearLT T b a t)).1 := by
        have := congrArg Prod.fst (hact (e T))
        rw [e.symm_apply_apply] at this; exact this.symm
      have h2 : (e T).2 = (e (shearLT T b a t)).2 := by
        have := congrArg Prod.snd (hact (e T))
        rw [e.symm_apply_apply] at this; exact this.symm
      have hpair : ((e T).1 + shiftVec (e T).2, (e T).2) = e (shearLT T b a t) := Prod.ext h1 h2
      rw [hpair, e.symm_apply_apply]
    have hI2 : (∫ T, h (μ, T) ∂(unifLTBox d M)) =
        ∫ q, f q ∂((unifProdBox r1).prod (unifProdBox r2)) := by
      rw [← hmp_e.map_eq, integral_map e.measurable.aemeasurable
          (by rw [hmp_e.map_eq]; exact hf_meas.aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun T => ?_)
      simp [f]
    rw [hI1, hI2]
    have hm_sh : Measurable (fun q : ({p : LTIdx d // P p} → ℝ) × ({p : LTIdx d // ¬ P p} → ℝ) =>
        (q.1 + shiftVec q.2, q.2)) := by
      refine Measurable.prodMk (measurable_fst.add (measurable_pi_iff.mpr fun p => ?_)) measurable_snd
      change Measurable (fun q : ({p : LTIdx d // P p} → ℝ) × ({p : LTIdx d // ¬ P p} → ℝ) =>
        if hbi : b ≤ p.1.1.1 then
          if hlt : b < p.1.1.1 then t * q.2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩
          else t
        else 0)
      split_ifs
      · exact measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)
      · exact measurable_const
      · exact measurable_const
    have hf1_int : Integrable (fun q => f (q.1 + shiftVec q.2, q.2)) ((unifProdBox r1).prod (unifProdBox r2)) :=
      Integrable.of_bound (hf_meas.comp hm_sh).aestronglyMeasurable B (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hh_bdd _)
    have hf2_int : Integrable f ((unifProdBox r1).prod (unifProdBox r2)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable B (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hh_bdd _)
    rw [integral_prod_symm _ hf1_int, integral_prod_symm _ hf2_int,
        ← integral_sub hf1_int.integral_prod_right hf2_int.integral_prod_right]
    have hae_T2 : ∀ᵐ T2 ∂(unifProdBox r2), T2 ∈ prodBox r2 := by
      rw [ae_iff]; unfold unifProdBox
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_prodBox _)]
      have hdisj : {T2 | T2 ∉ prodBox r2} ∩ prodBox r2 = ∅ := by ext x; simp
      rw [hdisj, measure_empty, mul_zero]
    calc |∫ T2, ((∫ T1, f (T1 + shiftVec T2, T2) ∂(unifProdBox r1)) - (∫ T1, f (T1, T2) ∂(unifProdBox r1))) ∂(unifProdBox r2)|
        ≤ ∫ T2, |(∫ T1, f (T1 + shiftVec T2, T2) ∂(unifProdBox r1)) - (∫ T1, f (T1, T2) ∂(unifProdBox r1))| ∂(unifProdBox r2) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _T2, (B * (d : ℝ) * (t / M)) ∂(unifProdBox r2) := by
          refine integral_mono_ae (hf1_int.integral_prod_right.sub hf2_int.integral_prod_right).abs (integrable_const _) ?_
          filter_upwards [hae_T2] with T2 hT2
          have hv : ∀ p : {p : LTIdx d // P p}, |shiftVec T2 p| ≤ (t / M) * r1 p := by
            intro p
            dsimp only [shiftVec, r1, ltRadii]
            have hcol : p.1.1.2 = a := p.2
            rw [hcol]
            by_cases hbi : b ≤ p.1.1.1
            · rw [dif_pos hbi]
              by_cases hlt : b < p.1.1.1
              · rw [dif_pos hlt, abs_mul, abs_of_pos ht0]
                have hmem := hT2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩ (Set.mem_univ _)
                have habs : |T2 ⟨⟨(p.1.1.1, b), hlt⟩, hab.ne'⟩| ≤ M ^ (p.1.1.1.val - b.val) := abs_le.mpr hmem
                have hsub_ge : p.1.1.1.val - b.val + 1 ≤ p.1.1.1.val - a.val := by
                  have h1 : a.val < b.val := hab
                  have h2 : b.val < p.1.1.1.val := hlt
                  omega
                have hpow : M ^ (p.1.1.1.val - b.val) * M ≤ M ^ (p.1.1.1.val - a.val) := by
                  rw [← pow_succ]; exact pow_le_pow_right₀ hM hsub_ge
                calc t * |T2 _| ≤ t * M ^ (p.1.1.1.val - b.val) := mul_le_mul_of_nonneg_left habs ht0.le
                  _ = (t / M) * (M ^ (p.1.1.1.val - b.val) * M) := by field_simp [hM_pos.ne']
                  _ ≤ (t / M) * M ^ (p.1.1.1.val - a.val) := mul_le_mul_of_nonneg_left hpow (div_nonneg ht0.le hM_pos.le)
              · rw [dif_neg hlt, abs_of_pos ht0]
                have heq : p.1.1.1 = b := le_antisymm (le_of_not_gt hlt) hbi
                have hsub_ge : 1 ≤ b.val - a.val := by have : a.val < b.val := hab; omega
                have hpow : M ≤ M ^ (p.1.1.1.val - a.val) := by
                  rw [heq]; calc M = M ^ 1 := (pow_one M).symm
                    _ ≤ M ^ (b.val - a.val) := pow_le_pow_right₀ hM hsub_ge
                calc t = (t / M) * M := by field_simp [hM_pos.ne']
                  _ ≤ (t / M) * M ^ (p.1.1.1.val - a.val) := mul_le_mul_of_nonneg_left hpow (div_nonneg ht0.le hM_pos.le)
            · rw [dif_neg hbi, abs_zero]
              exact mul_nonneg (div_nonneg ht0.le hM_pos.le) (pow_nonneg hM_pos.le _)
          have hbd := unifProdBox_shift_sub_le hr1 (div_nonneg ht0.le hM_pos.le) hB hv
            (hf_meas.comp (measurable_id.prodMk measurable_const)) (fun T1 => hh_bdd (μ, e.symm (T1, T2)))
          calc _ ≤ B * (Fintype.card {p : LTIdx d // P p} : ℝ) * (t / M) := hbd
            _ ≤ B * (d : ℝ) * (t / M) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le hB) (div_nonneg ht0.le hM_pos.le)
      _ = B * (d : ℝ) * t / M := by
          rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
  calc |∫ μ, ((∫ T, h (μ, shearLT T b a t) ∂(unifLTBox d M)) - (∫ T, h (μ, T) ∂(unifLTBox d M))) ∂(unifMuBox d M)|
      ≤ ∫ μ, |(∫ T, h (μ, shearLT T b a t) ∂(unifLTBox d M)) - (∫ T, h (μ, T) ∂(unifLTBox d M))| ∂(unifMuBox d M) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _μ, (B * (d : ℝ) * t / M) ∂(unifMuBox d M) :=
        integral_mono (hint_μ1.sub hint_μ2).abs (integrable_const _) hper_μ
    _ = B * (d : ℝ) * t / M := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Polymorphic wrapper around `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on a probability
measure with a constant dominating bound, preventing `whnf` from unfolding `φ` or `φ'`. -/
private lemma hasDerivAt_integral_ball_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {φ φ' : ℝ → α → ℝ} {r B' : ℝ} (hr : 0 < r)
    (hφ_meas : ∀ t, AEStronglyMeasurable (φ t) μ)
    (hφ_int0 : Integrable (φ 0) μ)
    (hφ'_meas0 : AEStronglyMeasurable (φ' 0) μ)
    (hφ'_bdd : ∀ a, ∀ t ∈ Metric.ball (0 : ℝ) r, |φ' t a| ≤ B')
    (hφ_diff : ∀ a, ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun s => φ s a) (φ' t a) t) :
    HasDerivAt (fun t => ∫ a, φ t a ∂μ) (∫ a, φ' 0 a ∂μ) 0 :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds 0 hr)
    (Filter.Eventually.of_forall hφ_meas) hφ_int0 hφ'_meas0
    (ae_of_all _ fun a t ht => by rw [Real.norm_eq_abs]; exact hφ'_bdd a t ht)
    (integrable_const B')
    (ae_of_all _ fun a t ht => hφ_diff a t ht)).2

/-- Abstract Stein inequality from a per-point local derivative and prior shift bound:
if `φ t a` is differentiable on `ball 0 r` with derivative `φ' t a` bounded by `B' + C`,
`φ' 0 a = g0 a + sc a` with `|g0 a| ≤ B'`, and `|∫ φ t - ∫ φ 0| ≤ D * t / M` on `(0, M)`,
then `∫ (-g0) ≤ ∫ sc + D / M`. -/
private lemma abstract_stein_of_per_point {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {φ φ' : ℝ → α → ℝ} {g0 sc : α → ℝ} {r B B' C D M : ℝ}
    (hr : 0 < r) (hM : 0 < M)
    (hφ_meas : ∀ t, AEStronglyMeasurable (φ t) ν)
    (hφ_bdd0 : ∀ a, |φ 0 a| ≤ B)
    (hg0_meas : AEStronglyMeasurable g0 ν) (hg0_bdd : ∀ a, |g0 a| ≤ B')
    (hsc_meas : AEStronglyMeasurable sc ν)
    (hdiff : ∀ a, ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun s => φ s a) (φ' t a) t)
    (hφ'_bdd : ∀ a, ∀ t ∈ Metric.ball (0 : ℝ) r, |φ' t a| ≤ B' + C)
    (hφ'0 : ∀ a, φ' 0 a = g0 a + sc a)
    (hshift : ∀ t, 0 < t → t < M → |(∫ a, φ t a ∂ν) - (∫ a, φ 0 a ∂ν)| ≤ D * t / M) :
    (∫ a, -(g0 a) ∂ν) ≤ (∫ a, sc a ∂ν) + D / M := by
  have hφ_int0 : Integrable (φ 0) ν :=
    Integrable.of_bound (hφ_meas 0) B (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hφ_bdd0 a)
  have hφ'_meas0 : AEStronglyMeasurable (φ' 0) ν := by
    have hrew : φ' 0 = fun a => g0 a + sc a := funext hφ'0
    rw [hrew]; exact hg0_meas.add hsc_meas
  have hΦ_deriv : HasDerivAt (fun t => ∫ a, φ t a ∂ν) (∫ a, φ' 0 a ∂ν) 0 :=
    hasDerivAt_integral_ball_of_bdd hr hφ_meas hφ_int0 hφ'_meas0 hφ'_bdd hdiff
  have hderiv_le : |∫ a, φ' 0 a ∂ν| ≤ D / M :=
    abs_deriv_le_of_shift_bound hM hΦ_deriv hshift
  have hint_g0 : Integrable g0 ν :=
    Integrable.of_bound hg0_meas B' (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hg0_bdd a)
  have hint_sc : Integrable sc ν := by
    refine Integrable.of_bound hsc_meas (B' + C + B') (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hφ'_bdd a 0 (Metric.mem_ball_self hr)
    rw [hφ'0 a] at h1
    have htri := abs_add_le (g0 a + sc a) (-(g0 a))
    have hsimp : (g0 a + sc a) + (-(g0 a)) = sc a := by ring
    rw [hsimp, abs_neg] at htri
    exact le_trans htri (add_le_add h1 (hg0_bdd a))
  have hφ'0_int : (∫ a, φ' 0 a ∂ν) = (∫ a, g0 a ∂ν) + (∫ a, sc a ∂ν) := by
    have hrew : φ' 0 = fun a => g0 a + sc a := funext hφ'0
    rw [hrew, integral_add hint_g0 hint_sc]
  rw [hφ'0_int] at hderiv_le
  rw [integral_neg]
  linarith [(abs_le.mp hderiv_le).1]

lemma measurable_affineDataset_unitLTMat (n d : ℕ) :
    Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
      (q.1, affineDataset (unitLTMat q.1.2) q.1.1 q.2)) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun r => ?_)
  have heq : (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) =>
      affineDataset (unitLTMat q.1.2) q.1.1 q.2 i r) =
      fun q => (∑ c : Fin d, unitLTMat q.1.2 r c * q.2 i c) + q.1.1 r := by
    ext q; simp [affineDataset, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun c _ =>
    ((measurable_unitLTMat_entry r c).comp (measurable_snd.comp measurable_fst)).mul
      ((measurable_pi_apply c).comp ((measurable_pi_apply i).comp measurable_snd))).add
    ((measurable_pi_apply r).comp (measurable_fst.comp measurable_fst))

set_option maxHeartbeats 800000 in
/-- **Solvable-group translation Stein inequality on `priorM d M`** (`M ≥ 1`):
For `g(μ, T, D)` bounded by `B` and differentiable along `μ ↦ μ + s * T e_a` on `ball 0 (1/16)`
with derivative `g'(t, μ, T, D)` bounded by `B'`:
`∫ (μ, T), ∫ Z, -g'(0, μ, T, μ + T Z) ≤ ∫ (μ, T), ∫ Z, g(μ, T, μ + T Z) * (∑ i, Z i a) + B d / M`. -/
lemma priorM_translation_stein {n d : ℕ} (a : Fin d) {M B B' : ℝ}
    (hM : 1 ≤ M) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    {g : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ}
    {g' : ℝ → Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ}
    (hg_joint : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 q.2))
    (hg_bdd : ∀ μ T D, |g μ T D| ≤ B)
    (hg'_joint : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
      Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g' t q.1.1 q.1.2 q.2))
    (hg_diff : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
      HasDerivAt (fun s => g (μ + s • (unitLTMat T).mulVec (stdBasis a)) T D) (g' t μ T D) t)
    (hg'_bdd : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |g' t μ T D| ≤ B') :
    let μ0 := gaussianSampleMeasure n d 0 1
    (∫ p, ∫ Z, -(g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)) ∂μ0 ∂(priorM d M)) ≤
      (∫ p, ∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) * (∑ i : Fin n, Z i a) ∂μ0 ∂(priorM d M)) +
        B * (d : ℝ) / M := by
  intro μ0
  have hM_pos : 0 < M := by linarith
  have : IsProbabilityMeasure (priorM d M) := isProbabilityMeasure_priorM (d := d) hM_pos
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  -- Key observation: for fixed T, define g_T(ν, Y) := g (T ν, T, affineDataset T 0 Y)!
  -- Wait: even simpler! Fix T, apply hasDerivAt_gaussian_shift_expectation to
  -- g̃_T(ν, Y) := g (μ + T ν, T, affineDataset T μ Y) at ν = 0!
  -- Because μ + T (s e_a) = μ + s T e_a and affineDataset T μ (affineDataset 1 (s e_a) Z) = affineDataset T (μ + s T e_a) Z!
  have hm_aff_joint := measurable_affineDataset_unitLTMat n d
  let h : Vec d × (LTIdx d → ℝ) → ℝ := fun p =>
    ∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0
  have hh_meas : Measurable h := by
    dsimp only [h]
    exact measurable_integral_prod_right
      (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2))
      (ν := μ0) (hg_joint.comp hm_aff_joint)
  have hh_bdd : ∀ p, |h p| ≤ B := fun p => by
    calc |∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0|
        ≤ ∫ Z, |g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)| ∂μ0 := abs_integral_le_integral_abs
      _ ≤ ∫ _Z, B ∂μ0 := integral_mono
          (Integrable.of_bound ((hg_joint.comp hm_aff_joint).comp (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable B
            (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hg_bdd _ _ _)).abs
          (integrable_const B) (fun Z => hg_bdd _ _ _)
      _ = B := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  let φ : ℝ → Vec d × (LTIdx d → ℝ) → ℝ := fun t p => h (p.1 + t • (unitLTMat p.2).mulVec (stdBasis a), p.2)
  let φ' : ℝ → Vec d × (LTIdx d → ℝ) → ℝ := fun t p =>
    (∫ Z, g' t p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) +
    (∫ Z, g (p.1 + t • (unitLTMat p.2).mulVec (stdBasis a)) p.2 (affineDataset (unitLTMat p.2) p.1 Z) *
      (∑ i : Fin n, (Z i a - t)) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1))
  -- Apply hasDerivAt_gaussian_shift_expectation for each fixed p = (μ, T)!
  have hper_p : ∀ p : Vec d × (LTIdx d → ℝ),
      (∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt (fun s => φ s p) (φ' t p) t) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |φ' t p| ≤ B' + (n : ℝ) * B) ∧
      φ' 0 p = (∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0) +
        (∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) * (∑ i : Fin n, Z i a) ∂μ0) := by
    intro ⟨μ, T⟩
    let g1 : Vec d → (Fin n → Vec d) → ℝ := fun ν Y => g (μ + (unitLTMat T).mulVec ν) T (affineDataset (unitLTMat T) μ Y)
    let g1' : ℝ → Vec d → (Fin n → Vec d) → ℝ := fun t ν Y => g' t (μ + (unitLTMat T).mulVec ν) T (affineDataset (unitLTMat T) μ Y)
    have hm_affT : Measurable (affineDataset (n := n) (unitLTMat T) μ) :=
      measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
    have hbase := hasDerivAt_gaussian_shift_expectation (n := n) (d := d) a hB hB'
      (g := g1) (g' := g1')
      (fun ν => (hg_joint.comp (Measurable.prodMk (measurable_const (a := (μ + (unitLTMat T).mulVec ν, T))) measurable_id)).comp hm_affT)
      (fun ν Y => hg_bdd _ _ _)
      (fun t ht ν => ((hg'_joint t ht).comp (Measurable.prodMk (measurable_const (a := (μ + (unitLTMat T).mulVec ν, T))) measurable_id)).comp hm_affT)
      (fun ν Y t ht => by
        have hrew : (fun s : ℝ => g1 (ν + s • stdBasis a) Y) =
            fun s : ℝ => g ((μ + (unitLTMat T).mulVec ν) + s • (unitLTMat T).mulVec (stdBasis a)) T (affineDataset (unitLTMat T) μ Y) := by
          ext s; dsimp only [g1]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
        rw [hrew]; exact hg_diff _ T _ t ht)
      (fun ν Y t ht => hg'_bdd _ _ _ t ht)
      (0 : Vec d)
    -- Show φ s (μ, T) matches hbase's φ s and φ' t (μ, T) matches hbase's φ' t!
    have hφ_eq : ∀ s : ℝ, φ s (μ, T) =
        ∫ D, g1 (0 + s • stdBasis a) D ∂(gaussianSampleMeasure n d (0 + s • stdBasis a) 1) := by
      intro s
      dsimp only [φ, h, g1]
      rw [zero_add, ← gaussianSample_affine_map (n := n) 1 (s • stdBasis a)]
      have hm_s : Measurable (affineDataset (n := n) 1 (s • stdBasis a)) :=
        measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
      rw [integral_map (f := fun D => g (μ + (unitLTMat T).mulVec (s • stdBasis a)) T (affineDataset (unitLTMat T) μ D))
          hm_s.aemeasurable
          (((hg_joint.comp (Measurable.prodMk (measurable_const (a := (μ + (unitLTMat T).mulVec (s • stdBasis a), T))) measurable_id)).comp hm_affT)).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      rw [Matrix.mulVec_smul]
      apply congrArg (g (μ + s • (unitLTMat T).mulVec (stdBasis a)) T)
      ext i r
      simp [affineDataset, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc, add_comm, add_left_comm]
    have hφ'_eq : ∀ t : ℝ, φ' t (μ, T) =
        (∫ Z, g1' t 0 (affineDataset 1 0 Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) +
        (∫ Z, g1 (0 + t • stdBasis a) (affineDataset 1 0 Z) * (∑ i : Fin n, (Z i a - t)) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) := by
      intro t
      have haff0 : ∀ Z : Fin n → Vec d, affineDataset 1 (0 : Vec d) Z = Z := fun Z => by
        ext i r; simp [affineDataset, Matrix.one_mulVec]
      dsimp only [φ', g1, g1']
      simp_rw [haff0, Matrix.mulVec_zero, add_zero, zero_add, Matrix.mulVec_smul]
    refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
    · rw [hφ'_eq t]; convert hbase.1 t ht using 1; ext s; exact hφ_eq s
    · rw [hφ'_eq t]; exact hbase.2.1 t ht
    · have hb2 := hbase.2.2
      dsimp only at hb2
      rw [hφ'_eq 0, hb2]
      have haff0 : ∀ Z : Fin n → Vec d, affineDataset 1 (0 : Vec d) Z = Z := fun Z => by
        ext i r; simp [affineDataset, Matrix.one_mulVec]
      dsimp only [g1, g1']
      simp_rw [haff0, Matrix.mulVec_zero, add_zero]
      rfl
  -- Apply abstract_stein_of_per_point!
  have hφ_meas : ∀ t : ℝ, AEStronglyMeasurable (φ t) (priorM d M) := fun t => by
    have hm_vec : Measurable (fun p : Vec d × (LTIdx d → ℝ) => t • (unitLTMat p.2).mulVec (stdBasis a)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      have heq : (fun p : Vec d × (LTIdx d → ℝ) => (t • (unitLTMat p.2).mulVec (stdBasis a)) i) =
          fun p => t * unitLTMat p.2 i a := by
        ext p; simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, stdBasis]
      rw [heq]; exact measurable_const.mul ((measurable_unitLTMat_entry i a).comp measurable_snd)
    exact (hh_meas.comp ((measurable_fst.add hm_vec).prodMk measurable_snd)).aestronglyMeasurable
  have hg0_meas : AEStronglyMeasurable (fun p : Vec d × (LTIdx d → ℝ) =>
      ∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0) (priorM d M) :=
    (measurable_integral_prod_right
      (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g' 0 q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2))
      (ν := μ0) ((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint)).aestronglyMeasurable
  have hg0_bdd : ∀ p : Vec d × (LTIdx d → ℝ),
      |∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0| ≤ B' := fun p => by
    calc |∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0|
        ≤ ∫ Z, |g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)| ∂μ0 := abs_integral_le_integral_abs
      _ ≤ ∫ _Z, B' ∂μ0 := integral_mono
          (Integrable.of_bound (((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint).comp
            (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable B'
            (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hg'_bdd _ _ _ 0 (Metric.mem_ball_self (by norm_num)))).abs
          (integrable_const B') (fun Z => hg'_bdd _ _ _ 0 (Metric.mem_ball_self (by norm_num)))
      _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hsc_meas : AEStronglyMeasurable (fun p : Vec d × (LTIdx d → ℝ) =>
      ∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) * (∑ i : Fin n, Z i a) ∂μ0) (priorM d M) := by
    have hm_sc : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i a) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_integral_prod_right
      (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) * (∑ i : Fin n, q.2 i a))
      (ν := μ0) (Measurable.mul (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2))
        (g := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i a) (hg_joint.comp hm_aff_joint) hm_sc)).aestronglyMeasurable
  have habs_st := abstract_stein_of_per_point (ν := priorM d M)
    (φ := φ) (φ' := φ') (r := 1 / 16) (B := B) (B' := B') (C := (n : ℝ) * B) (D := B * (d : ℝ)) (M := M)
    (by norm_num) hM_pos hφ_meas (fun p => hh_bdd _) hg0_meas hg0_bdd hsc_meas
    (fun p t ht => (hper_p p).1 t ht) (fun p t ht => (hper_p p).2.1 t ht) (fun p => (hper_p p).2.2)
    (fun t ht0 _ => by
      have h0 : (∫ p, φ 0 p ∂(priorM d M)) = ∫ p, h p ∂(priorM d M) := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_); simp [φ]
      rw [h0]
      exact priorM_trans_shift_sub_le a hM hB ht0 hh_meas hh_bdd)
  have hneg_eq : (∫ p, ∫ Z, -(g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)) ∂μ0 ∂(priorM d M)) =
      ∫ p, -(∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0) ∂(priorM d M) :=
    integral_congr_ae (ae_of_all _ fun p => integral_neg _)
  rw [hneg_eq]; exact habs_st

set_option maxHeartbeats 800000 in
/-- **Local derivative of `t ↦ ∫ Z, g (μ, shearLT T b a t, affineDataset (unitLTMat (shearLT T b a t)) μ Z) ∂μ0`**
on `ball 0 (1/4)` for fixed `(μ, T)` and `a < b`. -/
lemma hasDerivAt_gaussian_shear_expectation {n d : ℕ} {b a : Fin d} (hab : a < b)
    {g : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ}
    {g' : ℝ → Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ} {B B' : ℝ}
    (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hg_meas : ∀ μ T, Measurable (g μ T))
    (hg_bdd : ∀ μ T D, |g μ T D| ≤ B)
    (hg'_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), ∀ μ T, Measurable (g' t μ T))
    (hg_diff : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ),
      HasDerivAt (fun s => g μ (shearLT T b a s) D) (g' t μ T D) t)
    (hg'_bdd : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), |g' t μ T D| ≤ B')
    (μ : Vec d) (T : LTIdx d → ℝ) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let φ : ℝ → ℝ := fun t => ∫ Z, g μ (shearLT T b a t) (affineDataset (unitLTMat (shearLT T b a t)) μ Z) ∂μ0
    let φ' : ℝ → ℝ := fun t =>
      (∫ Z, g' t μ T (affineDataset (unitLTMat T) μ Z) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))) +
      (∫ Z, g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) *
        (∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2)) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t)))
    (∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), HasDerivAt φ (φ' t) t) ∧
    (∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), |φ' t| ≤ B' + (n : ℝ) * B) ∧
    φ' 0 = (∫ Z, g' 0 μ T (affineDataset (unitLTMat T) μ Z) ∂μ0) +
      (∫ Z, g μ T (affineDataset (unitLTMat T) μ Z) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) := by
  intro μ0 φ φ'
  have hba : b ≠ a := hab.ne'
  haveI : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hm_affT : Measurable (affineDataset (n := n) (unitLTMat T) μ) :=
    measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
  let S : (Fin n → Vec d) → ℝ := fun Z => ∑ i : Fin n, Z i b * Z i a
  let R : (Fin n → Vec d) → ℝ := fun Z => ∑ i : Fin n, (Z i a) ^ 2
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ =>
    Measurable.mul (f := fun Z : Fin n → Vec d => Z i b) (g := fun Z : Fin n → Vec d => Z i a)
      ((measurable_pi_apply b).comp (measurable_pi_apply i))
      ((measurable_pi_apply a).comp (measurable_pi_apply i))
  have hR_meas : Measurable R := Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_pi_apply a).comp (measurable_pi_apply i)).pow_const 2
  let r_fn : ℝ → (Fin n → Vec d) → ℝ := fun t Z => Real.exp (t * S Z - t ^ 2 / 2 * R Z)
  have hr_meas : ∀ t : ℝ, Measurable (r_fn t) := fun t =>
    Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).sub (measurable_const.mul hR_meas))
  have hdens_meas : ∀ t : ℝ, Measurable (fun Z : Fin n → Vec d =>
      ENNReal.ofReal (Real.exp (t * S Z - t ^ 2 / 2 * R Z))) := fun t =>
    ENNReal.measurable_ofReal.comp (hr_meas t)
  -- Key change-of-variables: affineDataset (T * A_t) μ Z = affineDataset T μ (affineDataset A_t 0 Z)!
  have hshift_eq : ∀ t : ℝ, φ t =
      ∫ Z, g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t)) := by
    intro t
    have hm_At : Measurable (affineDataset (n := n) (elemDefMat b a t) 0) :=
      measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
    rw [← gaussianSample_affine_map (n := n) (elemDefMat b a t) 0,
        integral_map (f := fun Z => g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z)) hm_At.aemeasurable
          ((hg_meas μ (shearLT T b a t)).comp hm_affT).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    apply congrArg (g μ (shearLT T b a t))
    ext i r
    simp only [affineDataset, Pi.add_apply, Pi.zero_apply, add_zero,
               ← unitLTMat_mul_elemDefMat T hab t, Matrix.mulVec_mulVec]
  let F : ℝ → (Fin n → Vec d) → ℝ := fun t Z =>
    g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * r_fn t Z
  let F' : ℝ → (Fin n → Vec d) → ℝ := fun t Z =>
    (g' t μ T (affineDataset (unitLTMat T) μ Z) +
      g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * (S Z - t * R Z)) * r_fn t Z
  have hF_eq : ∀ t : ℝ, φ t = ∫ Z, F t Z ∂μ0 := by
    intro t
    rw [hshift_eq t, gaussianSampleMeasure_shear_withDensity hba t,
        integral_withDensity_eq_integral_toReal_smul (hdens_meas t) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    dsimp only [F, r_fn, S, R]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  -- Dominating bound on ball 0 (1/4) (same elementary bound as gaussian_stein_shear in MatrixCalculusAndBayes!)
  let C_dom : ℝ := B' + 16 * B
  let bound : (Fin n → Vec d) → ℝ := fun Z =>
    C_dom * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (Z i))
  have hbound_int : Integrable bound μ0 :=
    (integrable_exp_quarter_sample (n := n) (d := d)).const_mul C_dom
  have hS_le : ∀ Z : Fin n → Vec d, |S Z| ≤ (∑ i : Fin n, euclidNormSq (Z i)) / 2 := fun Z => by
    calc |S Z| ≤ ∑ i : Fin n, |Z i b * Z i a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ((Z i b) ^ 2 + (Z i a) ^ 2) / 2 := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; nlinarith [sq_abs (Z i b), sq_abs (Z i a), sq_nonneg (|Z i b| - |Z i a|)]
      _ ≤ ∑ i : Fin n, euclidNormSq (Z i) / 2 := Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (by
          have h1 : (Z i b) ^ 2 + (Z i a) ^ 2 = ∑ j ∈ ({b, a} : Finset (Fin d)), (Z i j) ^ 2 := by
            rw [Finset.sum_pair hba]
          rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)) two_pos.le
      _ = (∑ i : Fin n, euclidNormSq (Z i)) / 2 := by rw [← Finset.sum_div]
  have hR_le : ∀ Z : Fin n → Vec d, R Z ≤ ∑ i : Fin n, euclidNormSq (Z i) := fun Z =>
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hr_le : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), ∀ Z,
      r_fn t Z ≤ Real.exp ((1 / 8 : ℝ) * ∑ i : Fin n, euclidNormSq (Z i)) := by
    intro t ht Z
    have ht_abs : |t| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    apply Real.exp_le_exp.mpr
    have h1 : t * S Z ≤ (1 / 4 : ℝ) * |S Z| := by
      calc t * S Z ≤ |t * S Z| := le_abs_self _
        _ = |t| * |S Z| := abs_mul _ _
        _ ≤ (1 / 4 : ℝ) * |S Z| := mul_le_mul_of_nonneg_right ht_abs.le (abs_nonneg _)
    have h2 : 0 ≤ t ^ 2 / 2 * R Z := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [hS_le Z]
  have hF'_le : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), ∀ Z, ‖F' t Z‖ ≤ bound Z := by
    intro t ht Z
    have ht_abs : |t| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    set Q : ℝ := ∑ i : Fin n, euclidNormSq (Z i)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (Z i)
    have hR_nn : 0 ≤ R Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlin : |S Z - t * R Z| ≤ 16 * Real.exp ((1 / 8 : ℝ) * Q) := by
      have htri := abs_sub_le (S Z) 0 (t * R Z)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      have htR : |t * R Z| ≤ (1 / 4 : ℝ) * Q := by
        rw [abs_mul, abs_of_nonneg hR_nn]; nlinarith [hR_le Z]
      have hQ_exp : Q ≤ 8 * Real.exp ((1 / 8 : ℝ) * Q) := by linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Q)]
      linarith [hS_le Z]
    have h1_exp : (1 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * Q) := by linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Q)]
    rw [Real.norm_eq_abs]; dsimp only [F']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcoef : |g' t μ T (affineDataset (unitLTMat T) μ Z) +
        g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * (S Z - t * R Z)| ≤
        (B' + 16 * B) * Real.exp ((1 / 8 : ℝ) * Q) := by
      have htri := abs_add_le (g' t μ T (affineDataset (unitLTMat T) μ Z))
        (g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * (S Z - t * R Z))
      rw [abs_mul] at htri
      have ha1 : |g' t μ T (affineDataset (unitLTMat T) μ Z)| ≤ B' * Real.exp ((1 / 8 : ℝ) * Q) :=
        le_trans (hg'_bdd μ T _ t ht) (le_mul_of_one_le_right hB' h1_exp)
      have ha2 : |g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z)| * |S Z - t * R Z| ≤
          B * (16 * Real.exp ((1 / 8 : ℝ) * Q)) :=
        mul_le_mul (hg_bdd _ _ _) hlin (abs_nonneg _) hB
      linarith
    calc |_| * r_fn t Z ≤ ((B' + 16 * B) * Real.exp ((1 / 8 : ℝ) * Q)) * Real.exp ((1 / 8 : ℝ) * Q) :=
          mul_le_mul hcoef (hr_le t ht Z) (Real.exp_pos _).le (by positivity)
      _ = bound Z := by dsimp only [bound, C_dom]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF_diff : ∀ Z, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), HasDerivAt (fun s => F s Z) (F' t Z) t := by
    intro Z t ht
    have hd_g := hg_diff μ T (affineDataset (unitLTMat T) μ Z) t ht
    have hd_r : HasDerivAt (fun s => r_fn s Z) ((S Z - t * R Z) * r_fn t Z) t := by
      have harg : HasDerivAt (fun s : ℝ => s * S Z - s ^ 2 / 2 * R Z) (S Z - t * R Z) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * S Z) (S Z) t := by simpa using (hasDerivAt_id t).mul_const (S Z)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * R Z) (t * R Z) t := by
          have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          convert (hp.div_const 2).mul_const (R Z) using 1; ring
        exact h1.sub h2
      simpa [r_fn, mul_comm] using harg.exp
    convert hd_g.mul hd_r using 1; dsimp only [F']; ring
  have hF'_int_eq : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), φ' t = ∫ Z, F' t Z ∂μ0 := by
    intro t ht
    have hsum_eq : ∀ Z, (∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2)) = S Z - t * R Z := fun Z => by
      dsimp only [S, R]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∫ Z, g' t μ T (affineDataset (unitLTMat T) μ Z) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))) =
        ∫ Z, g' t μ T (affineDataset (unitLTMat T) μ Z) * r_fn t Z ∂μ0 := by
      rw [gaussianSampleMeasure_shear_withDensity hba t,
          integral_withDensity_eq_integral_toReal_smul (hdens_meas t) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      dsimp only [r_fn, S, R]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    have h2 : (∫ Z, g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) *
          (∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2)) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))) =
        ∫ Z, g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * (S Z - t * R Z) * r_fn t Z ∂μ0 := by
      rw [gaussianSampleMeasure_shear_withDensity hba t,
          integral_withDensity_eq_integral_toReal_smul (hdens_meas t) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      dsimp only; rw [hsum_eq Z]; dsimp only [r_fn, S, R]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    have hint1 : Integrable (fun Z => g' t μ T (affineDataset (unitLTMat T) μ Z) * r_fn t Z) μ0 := by
      refine hbound_int.mono' (((hg'_meas t ht μ T).comp hm_affT).mul (hr_meas t)).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      set Q : ℝ := ∑ i : Fin n, euclidNormSq (Z i)
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (Z i)
      have h1_le : B' ≤ B' + 16 * B := le_add_of_nonneg_right (by positivity)
      have h2_le : Real.exp ((1 / 8 : ℝ) * Q) ≤ Real.exp ((1 / 4 : ℝ) * Q) := Real.exp_le_exp.mpr (by linarith)
      exact le_trans (mul_le_mul (hg'_bdd μ T _ t ht) (hr_le t ht Z) (Real.exp_pos _).le hB')
        (mul_le_mul h1_le h2_le (Real.exp_pos _).le (by positivity))
    have hint2 : Integrable (fun Z => g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * (S Z - t * R Z) * r_fn t Z) μ0 := by
      have hrew : (fun Z => g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) * (S Z - t * R Z) * r_fn t Z) =
          fun Z => F' t Z - g' t μ T (affineDataset (unitLTMat T) μ Z) * r_fn t Z := by
        ext Z; dsimp only [F']; ring
      rw [hrew]
      refine Integrable.sub ?_ hint1
      refine hbound_int.mono' ((((hg'_meas t ht μ T).comp hm_affT).add
        (((hg_meas μ (shearLT T b a t)).comp hm_affT).mul (hS_meas.sub (measurable_const.mul hR_meas)))).mul (hr_meas t)).aestronglyMeasurable
        (ae_of_all _ fun Z => hF'_le t ht Z)
    dsimp only [φ']; rw [h1, h2, ← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_); dsimp only [F']; ring
  have hpart1 : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [funext hF_eq, hF'_int_eq t ht]
    have hF_int_t : Integrable (F t) μ0 := by
      refine hbound_int.mono' (((hg_meas μ (shearLT T b a t)).comp hm_affT).mul (hr_meas t)).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      set Q : ℝ := ∑ i : Fin n, euclidNormSq (Z i)
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (Z i)
      exact le_trans (mul_le_mul (hg_bdd _ _ _) (hr_le t ht Z) (Real.exp_pos _).le hB)
        (mul_le_mul (by linarith : B ≤ B' + 16 * B) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
    have hF'_meas_t : AEStronglyMeasurable (F' t) μ0 :=
      ((((hg'_meas t ht μ T).comp hm_affT).add (((hg_meas μ (shearLT T b a t)).comp hm_affT).mul
        (hS_meas.sub (measurable_const.mul hR_meas)))).mul (hr_meas t)).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ0)
      (Metric.isOpen_ball.mem_nhds ht)
      (Filter.Eventually.of_forall fun s => (((hg_meas μ (shearLT T b a s)).comp hm_affT).mul (hr_meas s)).aestronglyMeasurable)
      hF_int_t hF'_meas_t (ae_of_all _ fun Z s hs => hF'_le s hs Z) hbound_int
      (ae_of_all _ fun Z s hs => hF_diff Z s hs)).2
  have hpart2 : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), |φ' t| ≤ B' + (n : ℝ) * B := by
    intro t ht
    dsimp only [φ']
    have hm_At : Measurable (affineDataset (n := n) (elemDefMat b a t) 0) :=
      measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
    have h1 : |∫ Z, g' t μ T (affineDataset (unitLTMat T) μ Z) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))| ≤ B' := by
      rw [← gaussianSample_affine_map (n := n) (elemDefMat b a t) 0,
          integral_map (f := fun Z => g' t μ T (affineDataset (unitLTMat T) μ Z)) hm_At.aemeasurable
            ((hg'_meas t ht μ T).comp hm_affT).aestronglyMeasurable]
      calc |∫ W, g' t μ T (affineDataset (unitLTMat T) μ (affineDataset (elemDefMat b a t) 0 W)) ∂μ0|
          ≤ ∫ W, |g' t μ T (affineDataset (unitLTMat T) μ (affineDataset (elemDefMat b a t) 0 W))| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ _W, B' ∂μ0 := integral_mono
            (Integrable.of_bound (((hg'_meas t ht μ T).comp hm_affT).comp hm_At).aestronglyMeasurable B'
              (ae_of_all _ fun W => by simp only [Function.comp_apply, Real.norm_eq_abs]; exact hg'_bdd _ _ _ t ht)).abs
            (integrable_const B') (fun W => hg'_bdd _ _ _ t ht)
        _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have h2 : |∫ Z, g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) *
          (∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2)) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))| ≤ (n : ℝ) * B := by
      have hm_sc : Measurable (fun Z : Fin n → Vec d => ∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2)) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          Measurable.sub
            (f := fun Z : Fin n → Vec d => Z i b * Z i a)
            (g := fun Z : Fin n → Vec d => t * (Z i a) ^ 2)
            (Measurable.mul (f := fun Z : Fin n → Vec d => Z i b) (g := fun Z : Fin n → Vec d => Z i a)
              ((measurable_pi_apply b).comp (measurable_pi_apply i))
              ((measurable_pi_apply a).comp (measurable_pi_apply i)))
            (measurable_const.mul (Measurable.pow_const (f := fun Z : Fin n → Vec d => Z i a)
              ((measurable_pi_apply a).comp (measurable_pi_apply i)) 2))
      rw [← gaussianSample_affine_map (n := n) (elemDefMat b a t) 0,
          integral_map (f := fun Z => g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ Z) *
            (∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2))) hm_At.aemeasurable
            (((hg_meas μ (shearLT T b a t)).comp hm_affT).mul hm_sc).aestronglyMeasurable]
      have hrew : ∀ W : Fin n → Vec d,
          (∑ i : Fin n, (affineDataset (elemDefMat b a t) 0 W i b * affineDataset (elemDefMat b a t) 0 W i a -
            t * (affineDataset (elemDefMat b a t) 0 W i a) ^ 2)) = ∑ i : Fin n, W i b * W i a := fun W =>
        Finset.sum_congr rfl fun i _ => by
          simp only [affineDataset, Pi.add_apply, Pi.zero_apply, add_zero, elemDefMat_mulVec, ite_true, if_neg hba.symm]
          ring
      have hint_W : ∀ i : Fin n, Integrable (fun W : Fin n → Vec d => |W i b * W i a|) μ0 := fun i => by
        have hmp_i : MeasurePreserving (fun W : Fin n → Vec d => W i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        have hstd_int : Integrable (fun x : Vec d => |x b * x a|) (stdGaussian d) := by
          refine ((stdGaussian_integrable_sq b).add (stdGaussian_integrable_sq a)).mono'
            (continuous_abs.measurable.comp ((measurable_pi_apply b).mul (measurable_pi_apply a))).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
          dsimp only [Pi.add_apply]
          nlinarith [sq_abs (x b), sq_abs (x a), sq_nonneg (|x b| - |x a|)]
        exact hmp_i.integrable_comp_of_integrable hstd_int
      have hW_int : ∀ i : Fin n, (∫ W : Fin n → Vec d, |W i b * W i a| ∂μ0) ≤ 1 := fun i => by
        have hmp_i : MeasurePreserving (fun W : Fin n → Vec d => W i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        have hstd_int : Integrable (fun x : Vec d => |x b * x a|) (stdGaussian d) := by
          refine ((stdGaussian_integrable_sq b).add (stdGaussian_integrable_sq a)).mono'
            (continuous_abs.measurable.comp ((measurable_pi_apply b).mul (measurable_pi_apply a))).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
          dsimp only [Pi.add_apply]
          nlinarith [sq_abs (x b), sq_abs (x a), sq_nonneg (|x b| - |x a|)]
        have h_eq : (∫ x : Vec d, |x b * x a| ∂(stdGaussian d)) = ∫ W : Fin n → Vec d, |W i b * W i a| ∂μ0 := by
          conv_lhs => rw [← hmp_i.map_eq]
          exact integral_map hmp_i.measurable.aemeasurable (by rw [hmp_i.map_eq]; exact hstd_int.aestronglyMeasurable)
        rw [← h_eq]
        -- |x b * x a| ≤ ((x b)² + (x a)²) / 2, and E[(x b)²] = 1, E[(x a)²] = 1!
        calc ∫ x : Vec d, |x b * x a| ∂(stdGaussian d)
            ≤ ∫ x : Vec d, (((x b) ^ 2 + (x a) ^ 2) / 2) ∂(stdGaussian d) := by
              refine integral_mono hstd_int (((stdGaussian_integrable_sq b).add (stdGaussian_integrable_sq a)).div_const 2) fun x => ?_
              rw [abs_mul]; nlinarith [sq_abs (x b), sq_abs (x a), sq_nonneg (|x b| - |x a|)]
          _ = ((∫ x : Vec d, (x b) ^ 2 ∂(stdGaussian d)) + (∫ x : Vec d, (x a) ^ 2 ∂(stdGaussian d))) / 2 := by
              rw [integral_div, integral_add (stdGaussian_integrable_sq b) (stdGaussian_integrable_sq a)]
          _ = 1 := by rw [stdGaussian_sq_integral b, stdGaussian_sq_integral a]; norm_num
      have hint_sum : Integrable (fun W : Fin n → Vec d => B * ∑ i : Fin n, |W i b * W i a|) μ0 :=
        (integrable_finset_sum' Finset.univ fun i _ => hint_W i).const_mul B
      calc |∫ W, g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ (affineDataset (elemDefMat b a t) 0 W)) *
            (∑ i : Fin n, (affineDataset (elemDefMat b a t) 0 W i b * affineDataset (elemDefMat b a t) 0 W i a -
              t * (affineDataset (elemDefMat b a t) 0 W i a) ^ 2)) ∂μ0|
          ≤ ∫ W, |g μ (shearLT T b a t) (affineDataset (unitLTMat T) μ (affineDataset (elemDefMat b a t) 0 W)) *
            (∑ i : Fin n, (affineDataset (elemDefMat b a t) 0 W i b * affineDataset (elemDefMat b a t) 0 W i a -
              t * (affineDataset (elemDefMat b a t) 0 W i a) ^ 2))| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ W, (B * ∑ i : Fin n, |W i b * W i a|) ∂μ0 := by
            refine integral_mono ?_ hint_sum fun W => ?_
            · refine hint_sum.mono' (continuous_abs.measurable.comp
                ((((hg_meas _ _).comp hm_affT).comp hm_At).mul (hm_sc.comp hm_At))).aestronglyMeasurable (ae_of_all _ fun W => ?_)
              rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, hrew W]
              exact mul_le_mul (hg_bdd _ _ _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hB
            · rw [abs_mul, hrew W]
              exact mul_le_mul (hg_bdd _ _ _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hB
        _ = B * ∑ i : Fin n, ∫ W, |W i b * W i a| ∂μ0 := by
            rw [integral_const_mul, integral_finset_sum' Finset.univ fun i _ => hint_W i]
        _ ≤ B * ∑ _i : Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hW_int i) hB
        _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hpart3 : φ' 0 = (∫ Z, g' 0 μ T (affineDataset (unitLTMat T) μ Z) ∂μ0) +
      (∫ Z, g μ T (affineDataset (unitLTMat T) μ Z) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) := by
    have hA0 : elemDefMat b a (0 : ℝ) = 1 := by unfold elemDefMat; simp
    have hsh0 : shearLT T b a 0 = T := by ext p; unfold shearLT; split_ifs <;> simp
    dsimp only [φ', μ0]; rw [hA0, hsh0]; simp
  exact ⟨hpart1, hpart2, hpart3⟩

set_option maxHeartbeats 800000 in
/-- **Solvable-group shear Stein inequality on `priorM d M`** (`a < b`, `M ≥ 1`):
For `g(μ, T, D)` bounded by `B` and differentiable along `T ↦ shearLT T b a s` on `ball 0 (1/4)`
with derivative `g'(t, μ, T, D)` bounded by `B'`:
`∫ (μ, T), ∫ Z, -g'(0, μ, T, μ + T Z) ≤ ∫ (μ, T), ∫ Z, g(μ, T, μ + T Z) * (∑ i, Z i b * Z i a) + B d / M`. -/
lemma priorM_shear_stein {n d : ℕ} {b a : Fin d} (hab : a < b) {M B B' : ℝ}
    (hM : 1 ≤ M) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    {g : Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ}
    {g' : ℝ → Vec d → (LTIdx d → ℝ) → (Fin n → Vec d) → ℝ}
    (hg_joint : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 q.2))
    (hg_bdd : ∀ μ T D, |g μ T D| ≤ B)
    (hg'_joint : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ),
      Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g' t q.1.1 q.1.2 q.2))
    (hg_diff : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ),
      HasDerivAt (fun s => g μ (shearLT T b a s) D) (g' t μ T D) t)
    (hg'_bdd : ∀ μ T D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), |g' t μ T D| ≤ B') :
    let μ0 := gaussianSampleMeasure n d 0 1
    (∫ p, ∫ Z, -(g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)) ∂μ0 ∂(priorM d M)) ≤
      (∫ p, ∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) * (∑ i : Fin n, Z i b * Z i a) ∂μ0 ∂(priorM d M)) +
        B * (d : ℝ) / M := by
  intro μ0
  have hM_pos : 0 < M := by linarith
  have : IsProbabilityMeasure (priorM d M) := isProbabilityMeasure_priorM (d := d) hM_pos
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hm_aff_joint := measurable_affineDataset_unitLTMat n d
  let h : Vec d × (LTIdx d → ℝ) → ℝ := fun p =>
    ∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0
  have hh_meas : Measurable h := by
    dsimp only [h]
    exact measurable_integral_prod_right
      (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2))
      (ν := μ0) (hg_joint.comp hm_aff_joint)
  have hh_bdd : ∀ p, |h p| ≤ B := fun p => by
    calc |∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0|
        ≤ ∫ Z, |g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)| ∂μ0 := abs_integral_le_integral_abs
      _ ≤ ∫ _Z, B ∂μ0 := integral_mono
          (Integrable.of_bound ((hg_joint.comp hm_aff_joint).comp (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable B
            (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hg_bdd _ _ _)).abs
          (integrable_const B) (fun Z => hg_bdd _ _ _)
      _ = B := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  let φ : ℝ → Vec d × (LTIdx d → ℝ) → ℝ := fun t p => h (p.1, shearLT p.2 b a t)
  let φ' : ℝ → Vec d × (LTIdx d → ℝ) → ℝ := fun t p =>
    (∫ Z, g' t p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))) +
    (∫ Z, g p.1 (shearLT p.2 b a t) (affineDataset (unitLTMat p.2) p.1 Z) *
      (∑ i : Fin n, (Z i b * Z i a - t * (Z i a) ^ 2)) ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t)))
  have hper_p := fun p : Vec d × (LTIdx d → ℝ) =>
    hasDerivAt_gaussian_shear_expectation (n := n) (d := d) hab hB hB'
      (fun μ T => hg_joint.comp (Measurable.prodMk (measurable_const (a := (μ, T))) measurable_id))
      hg_bdd
      (fun t ht μ T => (hg'_joint t ht).comp (Measurable.prodMk (measurable_const (a := (μ, T))) measurable_id))
      hg_diff hg'_bdd p.1 p.2
  have hφ_meas : ∀ t : ℝ, AEStronglyMeasurable (φ t) (priorM d M) := fun t => by
    have hm_sh : Measurable (fun T : LTIdx d → ℝ => shearLT T b a t) :=
      measurable_pi_iff.mpr fun p => by
        dsimp only [shearLT]; split_ifs
        · exact (measurable_pi_apply p).add (measurable_const.mul (measurable_unitLTMat_entry p.1.1 b))
        · exact measurable_pi_apply p
    exact (hh_meas.comp (measurable_fst.prodMk (hm_sh.comp measurable_snd))).aestronglyMeasurable
  have hg0_meas : AEStronglyMeasurable (fun p : Vec d × (LTIdx d → ℝ) =>
      ∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0) (priorM d M) :=
    (measurable_integral_prod_right
      (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g' 0 q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2))
      (ν := μ0) ((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint)).aestronglyMeasurable
  have hg0_bdd : ∀ p : Vec d × (LTIdx d → ℝ),
      |∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0| ≤ B' := fun p => by
    calc |∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0|
        ≤ ∫ Z, |g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)| ∂μ0 := abs_integral_le_integral_abs
      _ ≤ ∫ _Z, B' ∂μ0 := integral_mono
          (Integrable.of_bound (((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint).comp
            (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable B'
            (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hg'_bdd _ _ _ 0 (Metric.mem_ball_self (by norm_num)))).abs
          (integrable_const B') (fun Z => hg'_bdd _ _ _ 0 (Metric.mem_ball_self (by norm_num)))
      _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hsc_meas : AEStronglyMeasurable (fun p : Vec d × (LTIdx d → ℝ) =>
      ∫ Z, g p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) * (∑ i : Fin n, Z i b * Z i a) ∂μ0) (priorM d M) := by
    have hm_sc : Measurable (fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i b * q.2 i a) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        Measurable.mul (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => q.2 i b)
          (g := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => q.2 i a)
          ((measurable_pi_apply b).comp ((measurable_pi_apply i).comp measurable_snd))
          ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_integral_prod_right
      (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2) * (∑ i : Fin n, q.2 i b * q.2 i a))
      (ν := μ0) (Measurable.mul (f := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => g q.1.1 q.1.2 (affineDataset (unitLTMat q.1.2) q.1.1 q.2))
        (g := fun q : (Vec d × (LTIdx d → ℝ)) × (Fin n → Vec d) => ∑ i : Fin n, q.2 i b * q.2 i a) (hg_joint.comp hm_aff_joint) hm_sc)).aestronglyMeasurable
  have habs_st := abstract_stein_of_per_point (ν := priorM d M)
    (φ := φ) (φ' := φ') (r := 1 / 4) (B := B) (B' := B') (C := (n : ℝ) * B) (D := B * (d : ℝ)) (M := M)
    (by norm_num) hM_pos hφ_meas (fun p => hh_bdd _) hg0_meas hg0_bdd hsc_meas
    (fun p t ht => (hper_p p).1 t ht) (fun p t ht => (hper_p p).2.1 t ht) (fun p => (hper_p p).2.2)
    (fun t ht0 _ => by
      have h0 : (∫ p, φ 0 p ∂(priorM d M)) = ∫ p, h p ∂(priorM d M) := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        have hsh0 : shearLT p.2 b a 0 = p.2 := by ext q; unfold shearLT; split_ifs <;> simp
        dsimp only [φ]; rw [hsh0]
      rw [h0]
      exact priorM_shear_shift_sub_le hab hM hB ht0 hh_meas hh_bdd)
  have hneg_eq : (∫ p, ∫ Z, -(g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z)) ∂μ0 ∂(priorM d M)) =
      ∫ p, -(∫ Z, g' 0 p.1 p.2 (affineDataset (unitLTMat p.2) p.1 Z) ∂μ0) ∂(priorM d M) :=
    integral_congr_ae (ae_of_all _ fun p => integral_neg _)
  rw [hneg_eq]; exact habs_st

/-! ### 4. Power Cutoff `w = (p^r - τ)_+` (`r = 32 log L / L`, `τ = L⁻⁴`) -/

/-- Power cutoff weight `powWeight L p := max 0 (p ^ (32 log L / L) - L⁻⁴)` (Appendix C). -/
noncomputable def powWeight (L p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else max 0 (p ^ (32 * Real.log L / L) - L ^ (-4 : ℝ))

lemma powWeight_nonneg (L p : ℝ) : 0 ≤ powWeight L p := by
  unfold powWeight; split_ifs; exact le_rfl; exact le_max_left _ _

lemma measurable_powWeight (L : ℝ) : Measurable (powWeight L) := by
  unfold powWeight
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  exact measurable_const.max
    (Measurable.sub (f := fun p : ℝ => p ^ (32 * Real.log L / L)) (g := fun _ => L ^ (-4 : ℝ))
      (measurable_id.pow_const _) measurable_const)

/-- For `L ≥ 640`, `0 < 32 * log L / L < 1 / 2`. -/
lemma powWeight_exp_bounds {L : ℝ} (hL : 640 ≤ L) :
    0 < 32 * Real.log L / L ∧ 32 * Real.log L / L < 1 / 2 := by
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hL_pos]
  -- 32 * log L < L / 2 ↔ log L < L / 64. Since log(L/64) ≤ L/64 - 1? Better: log(L/e^4) ≤ L/e^4 - 1, or log(L/64) ≤ L/64 - 1!
  -- Actually for x = L / 64 ≥ 10: log L = log 64 + log(L/64) ≤ 5 + (L/64 - 1) ... wait we want 32 log L < L/2 ↔ log L < L/64.
  -- Since L ≥ 640, let u = L / 128 ≥ 5: log L = log 128 + log u < 5 + (u - 1) = u + 4 ≤ 2 u = L / 64!
  -- Check log 128 < 5: e^5 > (1 + 1)^5? Better: 2.7^5 = 143.489 > 128, and e > 2.718 (Real.exp_one_gt_d9)!
  have he5 : (128 : ℝ) < Real.exp 5 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (128 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog128 : Real.log 128 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact he5
  have hu_pos : 0 < L / 128 := by linarith
  have hlog_u : Real.log (L / 128) ≤ L / 128 - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_split : Real.log L = Real.log 128 + Real.log (L / 128) := by
    rw [← Real.log_mul (by norm_num) hu_pos.ne']; congr 1; ring
  linarith

lemma powWeight_add_tau_le_one {L p : ℝ} (hL : 640 ≤ L) (hp1 : p ≤ 1) :
    powWeight L p + L ^ (-4 : ℝ) ≤ 1 := by
  have hL_pos : 0 < L := by linarith
  have htau_le : L ^ (-4 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hL_pos.le, inv_le_one_iff₀]
    right; exact Real.one_le_rpow (by linarith) (by norm_num)
  unfold powWeight
  split_ifs with hp0
  · linarith
  · push_neg at hp0
    have hpr : p ^ (32 * Real.log L / L) ≤ 1 :=
      Real.rpow_le_one hp0.le hp1 (powWeight_exp_bounds hL).1.le
    rcases le_total 0 (p ^ (32 * Real.log L / L) - L ^ (-4 : ℝ)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

/-- Support equivalence: `0 < powWeight L p ↔ Real.exp (-L / 8) < p` (for `L ≥ 640`). -/
lemma powWeight_pos_iff {L p : ℝ} (hL : 640 ≤ L) :
    0 < powWeight L p ↔ Real.exp (-L / 8) < p := by
  have hL_pos : 0 < L := by linarith
  have hr_pos := (powWeight_exp_bounds hL).1
  unfold powWeight
  by_cases hp0 : p ≤ 0
  · rw [if_pos hp0]
    constructor
    · intro h; exact absurd h (lt_irrefl 0)
    · intro h; linarith [Real.exp_pos (-L / 8)]
  · rw [if_neg hp0]
    push_neg at hp0
    rw [lt_max_iff, sub_pos]
    simp only [lt_irrefl, false_or]
    have htau_eq : L ^ (-4 : ℝ) = (Real.exp (-L / 8)) ^ (32 * Real.log L / L) := by
      rw [← Real.exp_mul, Real.rpow_def_of_pos hL_pos]
      congr 1; field_simp [hL_pos.ne']; ring
    rw [htau_eq]
    constructor
    · intro h
      by_contra hle; push_neg at hle
      exact not_le.mpr h (Real.rpow_le_rpow hp0.le hle hr_pos.le)
    · intro h
      exact Real.rpow_lt_rpow (Real.exp_pos _).le h hr_pos

/-- On `{p ≥ 7/12}`, `powWeight L p ≥ 1/2` (for `L ≥ 640`). -/
lemma powWeight_ge_half {L p : ℝ} (hL : 640 ≤ L) (hp : 7 / 12 ≤ p) :
    1 / 2 ≤ powWeight L p := by
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < p := by linarith
  unfold powWeight
  rw [if_neg (not_le.mpr hp_pos)]
  refine le_max_of_le_right ?_
  have hr_lt := (powWeight_exp_bounds hL).2
  have hpr : (7 / 12 : ℝ) ^ (1 / 2 : ℝ) ≤ p ^ (32 * Real.log L / L) := by
    calc (7 / 12 : ℝ) ^ (1 / 2 : ℝ)
        ≤ (7 / 12 : ℝ) ^ (32 * Real.log L / L) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr_lt.le
      _ ≤ p ^ (32 * Real.log L / L) :=
          Real.rpow_le_rpow (by norm_num) hp (powWeight_exp_bounds hL).1.le
  have hsqrt : (3 / 4 : ℝ) ≤ (7 / 12 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (7 / 12 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
  have htau : L ^ (-4 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hL_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hL_pos _) (by norm_num)]
    calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      _ ≤ 640 ^ (4 : ℝ) := by norm_num
      _ ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  linarith

/-- Multiplicative sensitivity of `powWeight` on good seeds:
if `0 < p, p'` and `|log(p / p')| ≤ 2 ε` (`0 < ε ≤ 1`, `L ≥ 640`), then
`|w - w'| ≤ 4 r ε (w' + τ)` and `w ≤ 3 (w' + τ)`. -/
lemma powWeight_sens {L ε p p' : ℝ} (hL : 640 ≤ L) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hp : 0 < p) (hp' : 0 < p') (hlog : |Real.log (p / p')| ≤ 2 * ε) :
    let r := 32 * Real.log L / L
    let τ := L ^ (-4 : ℝ)
    |powWeight L p - powWeight L p'| ≤ 4 * r * ε * (powWeight L p' + τ) ∧
      powWeight L p ≤ 3 * (powWeight L p' + τ) := by
  intro r τ
  have hr_pos := (powWeight_exp_bounds hL).1
  have hr_lt := (powWeight_exp_bounds hL).2
  have h2rε_le : 2 * r * ε ≤ 1 := by nlinarith
  have hexp_le : Real.exp (2 * r * ε) - 1 ≤ 4 * r * ε := by
    -- For 0 ≤ x ≤ 1, e^x - 1 ≤ 2 x (since e^x ≤ 1 + x + x^2 by Real.exp_bound or e^x ≤ 1 / (1 - x) for x ≤ 1/2?
    -- Wait: for x ≤ 1, e^x ≤ 1 + 2 x! Proof: Real.exp_one_lt_d9 gives e < 3, and convexity of e^x on [0,1] gives e^x ≤ 1 + (e-1)x ≤ 1 + 2x!)
    have hconv : Real.exp (2 * r * ε) ≤ 1 + (Real.exp 1 - 1) * (2 * r * ε) := by
      have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by linarith : (0 : ℝ) ≤ 1 - 2 * r * ε) (by positivity : (0 : ℝ) ≤ 2 * r * ε) (by ring : (1 - 2 * r * ε) + 2 * r * ε = 1)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h1
      linarith
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [mul_pos hr_pos hε_pos]
  have hpr_ratio : p ^ r ≤ Real.exp (2 * r * ε) * (p') ^ r ∧
      (p') ^ r ≤ Real.exp (2 * r * ε) * p ^ r := by
    have h1 : Real.log (p / p') ≤ 2 * ε := (abs_le.mp hlog).2
    have h2 : -(2 * ε) ≤ Real.log (p / p') := (abs_le.mp hlog).1
    have hp_le : p ≤ Real.exp (2 * ε) * p' := by
      have := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hp hp'), div_le_iff₀ hp'] at this; exact this
    have hp'_le : p' ≤ Real.exp (2 * ε) * p := by
      have hneg : Real.log (p' / p) ≤ 2 * ε := by
        rw [Real.log_div hp'.ne' hp.ne']; rw [Real.log_div hp.ne' hp'.ne'] at h2; linarith
      have := Real.exp_le_exp.mpr hneg
      rw [Real.exp_log (div_pos hp' hp), div_le_iff₀ hp] at this; exact this
    constructor
    · calc p ^ r ≤ (Real.exp (2 * ε) * p') ^ r := Real.rpow_le_rpow hp.le hp_le hr_pos.le
        _ = (Real.exp (2 * ε)) ^ r * (p') ^ r := Real.mul_rpow (Real.exp_pos _).le hp'.le
        _ = Real.exp (2 * r * ε) * (p') ^ r := by rw [← Real.exp_mul]; congr 2; ring
    · calc (p') ^ r ≤ (Real.exp (2 * ε) * p) ^ r := Real.rpow_le_rpow hp'.le hp'_le hr_pos.le
        _ = (Real.exp (2 * ε)) ^ r * p ^ r := Real.mul_rpow (Real.exp_pos _).le hp.le
        _ = Real.exp (2 * r * ε) * p ^ r := by rw [← Real.exp_mul]; congr 2; ring
  have hw'_ge : (p') ^ r ≤ powWeight L p' + τ := by
    unfold powWeight; rw [if_neg (not_le.mpr hp')]
    linarith [le_max_right (0 : ℝ) ((p') ^ r - τ)]
  have hw_le_pr : powWeight L p ≤ p ^ r := by
    unfold powWeight; rw [if_neg (not_le.mpr hp)]
    have hτ_nn : 0 ≤ τ := Real.rpow_nonneg (by linarith) _
    exact max_le (Real.rpow_nonneg hp.le _) (by linarith)
  have habs_pr : |p ^ r - (p') ^ r| ≤ (Real.exp (2 * r * ε) - 1) * (p') ^ r := by
    rw [abs_le]; constructor
    · -- (p')^r - p^r ≤ (e^{2rε} - 1) (p')^r ↔ p^r ≥ (2 - e^{2rε})(p')^r; even simpler:
      -- (p')^r ≤ e^{2rε} p^r ⇒ (p')^r - p^r ≤ (1 - e^{-2rε})(p')^r ≤ (e^{2rε} - 1)(p')^r!
      have h1 : Real.exp (-(2 * r * ε)) * (p') ^ r ≤ p ^ r := by
        have := mul_le_mul_of_nonneg_left hpr_ratio.2 (Real.exp_pos (-(2 * r * ε))).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
        exact this
      have h2 : 1 - Real.exp (-(2 * r * ε)) ≤ Real.exp (2 * r * ε) - 1 := by
        have hmul : Real.exp (2 * r * ε) * Real.exp (-(2 * r * ε)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [sq_nonneg (Real.exp (2 * r * ε) - 1), Real.exp_pos (-(2 * r * ε))]
      nlinarith [Real.rpow_nonneg hp'.le r]
    · linarith [hpr_ratio.1]
  have habs_w : |powWeight L p - powWeight L p'| ≤ |p ^ r - (p') ^ r| := by
    unfold powWeight
    rw [if_neg (not_le.mpr hp), if_neg (not_le.mpr hp')]
    -- |max 0 (a - τ) - max 0 (b - τ)| ≤ |(a - τ) - (b - τ)| = |a - b|
    rcases le_total 0 (p ^ r - τ) with h1 | h1 <;> rcases le_total 0 ((p') ^ r - τ) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact le_of_eq (by congr 1; ring)
    · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
      exact le_trans (by linarith) (le_abs_self (p ^ r - (p') ^ r))
    · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
      exact le_trans (by linarith) (neg_le_abs (p ^ r - (p') ^ r))
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
  constructor
  · calc |powWeight L p - powWeight L p'| ≤ |p ^ r - (p') ^ r| := habs_w
      _ ≤ (Real.exp (2 * r * ε) - 1) * (p') ^ r := habs_pr
      _ ≤ (4 * r * ε) * (powWeight L p' + τ) :=
          mul_le_mul hexp_le hw'_ge (Real.rpow_nonneg hp'.le r) (by positivity)
      _ = 4 * r * ε * (powWeight L p' + τ) := by ring
  · have hexp3 : Real.exp (2 * r * ε) ≤ 3 := by
      have : 4 * r * ε ≤ 2 := by nlinarith
      linarith
    calc powWeight L p ≤ p ^ r := hw_le_pr
      _ ≤ Real.exp (2 * r * ε) * (p') ^ r := hpr_ratio.1
      _ ≤ 3 * (powWeight L p' + τ) := mul_le_mul hexp3 hw'_ge (Real.rpow_nonneg hp'.le r) (by norm_num)

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
