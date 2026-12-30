import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourMain

/-!
# Proposition 2: conditional symmetrization
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {E : ℝ}

/-- Quasi-convexity of the precision-to-risk map `g_r` on the positive definite cone. -/
def QuasiConvexG (r : ℕ) : Prop :=
  ∀ A B : Matrix (Fin r) (Fin r) ℝ, A.PosDef → B.PosDef → ∀ t ∈ Set.Icc (0:ℝ) 1,
    gR (t • A + (1 - t) • B) ≤ max (gR A) (gR B)

lemma posDef_mix {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : (a • A + b • B).PosDef := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h] at hab ⊢
    rw [zero_smul, zero_add, show b = 1 by linarith, one_smul]; exact hB
  · exact (hA.smul h).add_posSemidef (hB.posSemidef.smul hb)

/-- `g₁` is quasi-convex. -/
lemma quasiConvexG_one : QuasiConvexG 1 := by
  intro A B hA hB t ht
  have hmix : (t • A + (1 - t) • B).PosDef := posDef_mix hA hB ht.1 (by linarith [ht.2]) (by ring)
  have key : ∀ {M N : Matrix (Fin 1) (Fin 1) ℝ}, M.PosDef → N.PosDef → M 0 0 ≤ N 0 0 → gR N ≤ gR M := by
    intro M N hM hN h
    refine gR_antitone hM hN ?_
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hN.isHermitian.sub hM.isHermitian) fun x => ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.sub_apply]
    have := mul_nonneg (sub_nonneg.mpr h) (mul_self_nonneg (x 0))
    linarith
  have h00 : (t • A + (1 - t) • B) 0 0 = t * A 0 0 + (1 - t) * B 0 0 := by simp
  rcases le_total (A 0 0) (B 0 0) with h | h
  · refine (key hA hmix ?_).trans (le_max_left _ _)
    rw [h00]; nlinarith [ht.2]
  · refine (key hB hmix ?_).trans (le_max_right _ _)
    rw [h00]; nlinarith [ht.1]

/-- Finite convex combinations under quasi-convexity, over an arbitrary index type of size `r`. -/
lemma quasi_finset {r : ℕ} (hq : QuasiConvexG r) {κ : Type*} [Fintype κ] [DecidableEq κ] (hr : Fintype.card κ = r)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (A : ι → Matrix κ κ ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hA : ∀ i ∈ s, (A i).PosDef) :
    ∃ i₀ ∈ s, gR (∑ i ∈ s, w i • A i) ≤ gR (A i₀) := by
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hr).symm
  have hconv : Convex ℝ {A : Matrix (Fin r) (Fin r) ℝ | A.PosDef} :=
    fun A hA B hB a b ha hb hab => posDef_mix hA hB ha hb hab
  obtain ⟨i₀, hi₀, h⟩ := quasiConvex_finset_sum hconv (f := gR) (fun x hx y hy a b ha hb hab => by
    have := hq x y hx hy a ⟨ha, by linarith⟩
    rwa [show 1 - a = b by linarith] at this) s hs w (fun i => (A i).submatrix e e) hw hsum
    (fun i hi => (hA i hi).submatrix e.injective)
  refine ⟨i₀, hi₀, ?_⟩
  have h1 : ∑ i ∈ s, w i • (A i).submatrix e e = (∑ i ∈ s, w i • A i).submatrix e e := by
    ext a b; simp [Matrix.sum_apply, Matrix.submatrix_apply]
  have hpd : (∑ i ∈ s, w i • A i).PosDef := by
    have h2 : (∑ i ∈ s, w i • (A i).submatrix e e).PosDef :=
      hconv.sum_mem hw hsum fun i hi => (hA i hi).submatrix e.injective
    rw [h1] at h2
    have h3 := h2.submatrix e.symm.injective
    rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h3
  rw [h1, gR_submatrix hpd, gR_submatrix (hA i₀ hi₀)] at h
  exact h

/-! ### Schur precisions -/

/-- Principal block of a matrix. -/
abbrev blk (P : Matrix (Fin k) (Fin k) ℝ) (Z : Finset (Fin k)) : Matrix Z Z ℝ :=
  P.submatrix (fun z : Z => (z : Fin k)) fun z : Z => (z : Fin k)

/-- Variational lower bound for the Schur precision: `vᵀ ((M⁻¹)_{ZZ})⁻¹ v ≤ xᵀ M x` when `x_Z = v`. -/
lemma schur_le {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (Z : Finset (Fin k)) (x : Fin k → ℝ) :
    (fun z : Z => x z) ⬝ᵥ (blk M⁻¹ Z)⁻¹ *ᵥ (fun z : Z => x z) ≤ x ⬝ᵥ M *ᵥ x := by
  classical
  have hS : (blk M⁻¹ Z).PosDef := hM.inv.submatrix Subtype.val_injective
  set S := blk M⁻¹ Z with hSdef
  set v : Z → ℝ := fun z => x z
  let w : Z → ℝ := S⁻¹ *ᵥ v
  let u : Fin k → ℝ := fun i => if h : i ∈ Z then w ⟨i, h⟩ else 0
  let y : Fin k → ℝ := M⁻¹ *ᵥ u
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have huS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hMy : M *ᵥ y = u := by simp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hsum : ∀ f : Fin k → ℝ, f ⬝ᵥ u = (fun z : Z => f z) ⬝ᵥ w := by
    intro f
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ Z) (fun i _ hi => by simp [u, hi]), ← Finset.sum_coe_sort Z]
    exact Finset.sum_congr rfl fun i _ => by simp [u]
  have hyZ : (fun z : Z => y z) = v := by
    have h1 : S *ᵥ w = v := by simp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huS, Matrix.one_mulVec]
    rw [← h1]
    funext z
    exact hsum fun i => M⁻¹ z i
  have hsymm : Mᵀ = M := by have := hM.isHermitian.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hxMy : x ⬝ᵥ M *ᵥ y = v ⬝ᵥ w := by rw [hMy]; exact hsum x
  have hyMx : y ⬝ᵥ M *ᵥ x = v ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]; exact hxMy
  have hyMy : y ⬝ᵥ M *ᵥ y = v ⬝ᵥ w := by rw [hMy, hsum y, hyZ]
  have h := hM.posSemidef.dotProduct_mulVec_nonneg (x - y)
  rw [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hyMx, hxMy, hyMy] at h
  show v ⬝ᵥ w ≤ _
  linarith

/-- The variational bound is attained. -/
lemma schur_attained {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (Z : Finset (Fin k)) (v : Z → ℝ) :
    ∃ x : Fin k → ℝ, (fun z : Z => x z) = v ∧ v ⬝ᵥ (blk M⁻¹ Z)⁻¹ *ᵥ v = x ⬝ᵥ M *ᵥ x := by
  classical
  have hS : (blk M⁻¹ Z).PosDef := hM.inv.submatrix Subtype.val_injective
  set S := blk M⁻¹ Z with hSdef
  let w : Z → ℝ := S⁻¹ *ᵥ v
  let u : Fin k → ℝ := fun i => if h : i ∈ Z then w ⟨i, h⟩ else 0
  let y : Fin k → ℝ := M⁻¹ *ᵥ u
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have huS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hMy : M *ᵥ y = u := by simp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hsum : ∀ f : Fin k → ℝ, f ⬝ᵥ u = (fun z : Z => f z) ⬝ᵥ w := by
    intro f
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ Z) (fun i _ hi => by simp [u, hi]), ← Finset.sum_coe_sort Z]
    exact Finset.sum_congr rfl fun i _ => by simp [u]
  have hyZ : (fun z : Z => y z) = v := by
    have h1 : S *ᵥ w = v := by simp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huS, Matrix.one_mulVec]
    rw [← h1]
    funext z
    exact hsum fun i => M⁻¹ z i
  exact ⟨y, hyZ, by rw [hMy, hsum y, hyZ]⟩

/-- **Operator concavity of the Schur precision** in `M`. -/
theorem schur_concave {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ r ∈ s, 0 ≤ w r)
    (M : ι → Matrix (Fin k) (Fin k) ℝ) (hM : ∀ r ∈ s, (M r).PosDef) {N : Matrix (Fin k) (Fin k) ℝ}
    (hN : N.PosDef) (hNe : N = ∑ r ∈ s, w r • M r) (Z : Finset (Fin k)) :
    ((blk N⁻¹ Z)⁻¹ - ∑ r ∈ s, w r • (blk (M r)⁻¹ Z)⁻¹).PosSemidef := by
  classical
  have hpd : ∀ r ∈ s, ((blk (M r)⁻¹ Z)⁻¹).PosDef := fun r hr => ((hM r hr).inv.submatrix Subtype.val_injective).inv
  have hsm : ∀ (T : Finset ι) (B : ι → Matrix Z Z ℝ) (v : Z → ℝ),
      v ⬝ᵥ (∑ r ∈ T, w r • B r) *ᵥ v = ∑ r ∈ T, w r * (v ⬝ᵥ B r *ᵥ v) := by
    intro T B v
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine ((hN.inv.submatrix Subtype.val_injective).inv).isHermitian.sub ?_
    exact (Matrix.posSemidef_sum s fun r hr => (hpd r hr).posSemidef.smul (hw r hr)).isHermitian
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, sub_nonneg]
    obtain ⟨x, hx, hxe⟩ := schur_attained hN Z v
    rw [hxe, hNe, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hx]
    exact mul_le_mul_of_nonneg_left (schur_le (hM r hr) Z x) (hw r hr)

/-! ### Permuted and averaged designs -/

lemma inv_apply_self' (π : Equiv.Perm (Fin k)) (x : Fin k) : π⁻¹ (π x) = x := π.symm_apply_apply x

/-- The relabelled design `S ↦ μ(π S)`. -/
noncomputable def permDesign (π : Equiv.Perm (Fin k)) (μ : StairDesign k E) : StairDesign k E :=
  ⟨fun S => μ.1 (S.map π.toEmbedding), fun S => μ.2.1 _, fun i => by
    rw [← μ.2.2 (π i), ← sum_map_perm π fun S => μ.1 S * staircasePattern E S (π i)]
    exact Finset.sum_congr rfl fun S _ => by rw [pattern_map]⟩

/-- The permutation average `μ̄ = (1/k!) Σ_π πμ`. -/
noncomputable def avgDesign (μ : StairDesign k E) : StairDesign k E :=
  ⟨fun S => ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin k), (permDesign π μ).1 S,
    fun S => mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => (permDesign π μ).2.1 S), fun i => by
    have hc : ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [(permDesign _ μ).2.2 i]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]⟩

/-- `μ̄` is the uniform average `(1/k!) Σ_π μ(π S)`. -/
lemma avgDesign_apply (μ : StairDesign k E) (S : Finset (Fin k)) :
    (avgDesign μ).1 S = (k.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin k), μ.1 (S.map π.toEmbedding) := by
  show ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ)⁻¹ * _ = _
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

lemma avgDesign_sym (μ : StairDesign k E) : SymWeights (avgDesign μ).1 := by
  intro τ S
  show _ * _ = _ * _
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun π : Equiv.Perm (Fin k) => (permDesign π μ).1 S]
  refine Finset.sum_congr rfl fun π _ => ?_
  show μ.1 ((S.map τ.toEmbedding).map π.toEmbedding) = μ.1 (S.map (π * τ).toEmbedding)
  rw [Finset.map_map]; rfl

lemma permDesign_trans (hE : 1 < E) (π : Equiv.Perm (Fin k)) (μ : StairDesign k E) (x : Fin k) (S : Finset (Fin k)) :
    (stairCh hE μ).trans (π x) (Equiv.finsetCongr π S) = (stairCh hE (permDesign π μ)).trans x S := by
  show μ.1 (S.map π.toEmbedding) * staircasePattern E (S.map π.toEmbedding) (π x) =
    μ.1 (S.map π.toEmbedding) * staircasePattern E S x
  rw [pattern_map]

lemma infoM_permDesign (hE : 1 < E) (π : Equiv.Perm (Fin k)) (μ : StairDesign k E) (p : ProbDist (Fin k)) :
    infoM (stairCh hE (permDesign π μ)) p.pmf =
      (infoM (stairCh hE μ) (permD π⁻¹ p).pmf).submatrix π π := by
  ext i i'
  simp only [infoM, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (Equiv.finsetCongr π) fun y => (stairCh hE μ).trans (π i) y * (stairCh hE μ).trans (π i') y /
    outputMarginal (stairCh hE μ) (permD π⁻¹ p).pmf y]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [permDesign_trans, permDesign_trans]
  congr 1
  simp only [outputMarginal, permD]
  rw [← Equiv.sum_comp π fun x => p.pmf (π⁻¹ x) * (stairCh hE μ).trans x (Equiv.finsetCongr π S)]
  exact Finset.sum_congr rfl fun x _ => by rw [permDesign_trans, inv_apply_self']

lemma permDesign_identifying (hE : 1 < E) (π : Equiv.Perm (Fin k)) (μ : StairDesign k E)
    (hid : Identifying (stairCh hE μ)) : Identifying (stairCh hE (permDesign π μ)) := by
  rw [identifying_iff] at hid ⊢
  intro b hb
  have h1 := hid (fun x => b (π⁻¹ x)) fun T => by
    obtain ⟨S, rfl⟩ := (Equiv.finsetCongr π).surjective T
    rw [← hb S]
    simp only [outputMarginal]
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun x _ => by rw [permDesign_trans, inv_apply_self']
  funext x
  have := congrFun h1 (π x)
  simpa using this

lemma avgDesign_identifying (hE : 1 < E) (μ : StairDesign k E) (hid : Identifying (stairCh hE μ)) :
    Identifying (stairCh hE (avgDesign μ)) := by
  rw [identifying_iff] at hid ⊢
  intro b hb
  refine hid b fun S => ?_
  have h1 := hb S
  rw [(stair_pat hE _).marg] at h1 ⊢
  rcases mul_eq_zero.mp h1 with h | h
  · have hc : 0 < ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ)⁻¹ := by
      have : 0 < Fintype.card (Equiv.Perm (Fin k)) := Fintype.card_pos
      positivity
    have h2 := (mul_eq_zero.mp h).resolve_left hc.ne'
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun π _ => (permDesign π μ).2.1 S).mp h2 1 (Finset.mem_univ _)
    have h4 : μ.1 S = 0 := by
      have h5 : S.map (1 : Equiv.Perm (Fin k)).toEmbedding = S := by
        ext x; rw [Finset.mem_map_equiv]; rfl
      rw [← h3]; show μ.1 S = μ.1 (S.map (1 : Equiv.Perm (Fin k)).toEmbedding)
      rw [h5]
    rw [h4, zero_mul]
  · rw [h, mul_zero]

lemma infoM_avg (hE : 1 < E) (μ : StairDesign k E) (p : ProbDist (Fin k)) :
    infoM (stairCh hE (avgDesign μ)) p.pmf = ∑ π : Equiv.Perm (Fin k),
      ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ)⁻¹ • infoM (stairCh hE (permDesign π μ)) p.pmf := by
  ext i i'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [infoM_pat (stair_pos hE) (stair_pat hE _)]
  simp only [infoM_pat (stair_pos hE) (stair_pat hE _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (avgDesign μ).1 S = ∑ π : Equiv.Perm (Fin k),
      ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ)⁻¹ * (permDesign π μ).1 S := by rw [← Finset.mul_sum]; rfl
  rw [h]
  simp only [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => by ring

/-- Each permuted design has boundary risk at most `C(μ)` at `p`. -/
lemma permDesign_boundary (hE : 1 < E) (π : Equiv.Perm (Fin k)) (μ : StairDesign k E)
    (hid : Identifying (stairCh hE μ)) (p : ProbDist (Fin k)) (hne : (zeroSet p.pmf).Nonempty) :
    gaussV (covZ (stairCh hE (permDesign π μ)) p.pmf (zeroSet p.pmf)) ≤ CU hE μ := by
  let q := permD π⁻¹ p
  let e : zeroSet p.pmf ≃ zeroSet q.pmf := π.subtypeEquiv fun i => by
    rw [mem_zeroSet, mem_zeroSet]
    show _ ↔ p.pmf (π⁻¹ (π i)) = 0
    rw [inv_apply_self']
  have h1 : covZ (stairCh hE (permDesign π μ)) p.pmf (zeroSet p.pmf) =
      (covZ (stairCh hE μ) q.pmf (zeroSet q.pmf)).submatrix e e := by
    ext i i'
    show (infoM (stairCh hE (permDesign π μ)) p.pmf)⁻¹ i i' = (infoM (stairCh hE μ) q.pmf)⁻¹ (π i) (π i')
    rw [infoM_permDesign, Matrix.inv_submatrix_equiv]; rfl
  rw [h1, gaussV_submatrix (covZ_posDef (stair_pos hE) (stair_pat hE μ) hid q _).posSemidef e]
  refine gaussV_le_Cgauss hid q rfl ?_
  obtain ⟨i, hi⟩ := hne
  exact ⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2⟩

/-- **Proposition 2, symmetrization inequality**: `C(μ̄) ≤ C(μ)`. -/
theorem CU_avg_le (hE : 1 < E) (hq : ∀ r, 2 ≤ r → r ≤ k - 1 → QuasiConvexG r) (μ : StairDesign k E) :
    CU hE (avgDesign μ) ≤ CU hE μ := by
  classical
  by_cases hid : Identifying (stairCh hE μ)
  swap
  · rw [CU_of_not_identifying hE hid]; exact le_top
  have hidA := avgDesign_identifying hE μ hid
  conv_lhs => unfold CU Cgauss
  rw [if_pos hidA]
  refine iSup_le fun p => iSup_le fun hne => ?_
  set Z := zeroSet p.pmf with hZ
  have hcard : Fintype.card Z = Z.card := Fintype.card_coe Z
  have hq' : QuasiConvexG Z.card := by
    have h1 : 1 ≤ Z.card := hne.card_pos
    rcases Nat.lt_or_ge Z.card 2 with h | h
    · rw [show Z.card = 1 by omega]; exact quasiConvexG_one
    · refine hq _ h ?_
      obtain ⟨j, hj⟩ := exists_not_mem_zeroSet p
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h : Z = Finset.univ => hj (hZ ▸ h ▸ Finset.mem_univ j))
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
  let c : ℝ := ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ)⁻¹
  have hcp : 0 < ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin k)))
  let M : Equiv.Perm (Fin k) → Matrix (Fin k) (Fin k) ℝ := fun π => infoM (stairCh hE (permDesign π μ)) p.pmf
  have hM : ∀ π, (M π).PosDef := fun π =>
    infoM_posDef (stair_pos hE) (stair_pat hE _) (permDesign_identifying hE π μ hid) p
  have hN := infoM_posDef (stair_pos hE) (stair_pat hE _) hidA p
  have hA : ∀ π, ((blk (M π)⁻¹ Z)⁻¹).PosDef := fun π => ((hM π).inv.submatrix Subtype.val_injective).inv
  have h1 := schur_concave Finset.univ (fun _ => c) (fun _ _ => (inv_pos.mpr hcp).le) M (fun π _ => hM π) hN
    (infoM_avg hE μ p) Z
  have hw1 : ∑ _π : Equiv.Perm (Fin k), c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hcp.ne'
  obtain ⟨π₀, -, h2⟩ := quasi_finset hq' hcard Finset.univ Finset.univ_nonempty (fun _ => c)
    (fun π => (blk (M π)⁻¹ Z)⁻¹) (fun _ _ => (inv_pos.mpr hcp).le) hw1 fun π _ => hA π
  have hS : (blk (infoM (stairCh hE (avgDesign μ)) p.pmf)⁻¹ Z).PosDef := hN.inv.submatrix Subtype.val_injective
  have hsumpd : (∑ π : Equiv.Perm (Fin k), c • (blk (M π)⁻¹ Z)⁻¹).PosDef :=
    Matrix.posDef_sum Finset.univ_nonempty fun π _ => (hA π).smul (inv_pos.mpr hcp)
  have h3 := (gR_antitone hsumpd hS.inv h1).trans h2
  have hinv : ∀ {S : Matrix Z Z ℝ}, S.PosDef → gR S⁻¹ = VR S := fun {S} hS => by
    unfold gR; rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
  have hSπ : (blk (M π₀)⁻¹ Z).PosDef := (hM π₀).inv.submatrix Subtype.val_injective
  rw [hinv hS, hinv hSπ] at h3
  show gaussV (blk (infoM (stairCh hE (avgDesign μ)) p.pmf)⁻¹ Z) ≤ CU hE μ
  rw [← ofReal_VR hS]
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ofReal_VR hSπ]
  exact permDesign_boundary hE π₀ μ hid p hne

lemma isClosed_symDesigns (k : ℕ) (E : ℝ) : IsClosed {μ : StairDesign k E | SymWeights μ.1} := by
  simp only [SymWeights, Set.setOf_forall]
  refine isClosed_iInter fun π => isClosed_iInter fun S => isClosed_eq ?_ ?_
  · exact (continuous_apply _).comp continuous_subtype_val
  · exact (continuous_apply _).comp continuous_subtype_val

/-- **Proposition 2.** If `g_r` is quasi-convex for every `2 ≤ r ≤ k - 1`, permutation averaging does not
increase `C`, and `C*(k, ε)` is attained by a permutation-invariant design. -/
theorem conditional_symmetrization (hk : 2 ≤ k) (hE : 1 < E) (hq : ∀ r, 2 ≤ r → r ≤ k - 1 → QuasiConvexG r) :
    (∀ μ : StairDesign k E, SymWeights (avgDesign μ).1 ∧ CU hE (avgDesign μ) ≤ CU hE μ) ∧
    (∃ μ : StairDesign k E, SymWeights μ.1 ∧ CU hE μ = Cstar k hE) ∧
    Cstar k hE = ⨅ μ ∈ {μ : StairDesign k E | SymWeights μ.1}, CU hE μ := by
  have h1 : ∀ μ : StairDesign k E, SymWeights (avgDesign μ).1 ∧ CU hE (avgDesign μ) ≤ CU hE μ :=
    fun μ => ⟨avgDesign_sym μ, CU_avg_le hE hq μ⟩
  obtain ⟨⟨μ, hμ⟩, -⟩ := Cstar_attained hk hE
  have h2 : CU hE (avgDesign μ) = Cstar k hE := le_antisymm ((h1 μ).2.trans hμ.le) (iInf_le _ _)
  refine ⟨h1, ⟨avgDesign μ, avgDesign_sym μ, h2⟩, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun ν _ => iInf_le _ ν
  · rw [← h2]; exact iInf₂_le (avgDesign μ) (avgDesign_sym μ)

/-- **Proposition 2(1).** Quasi-convexity of `g₂` gives `C*(3, ε) = C*_SS(3, ε) = C(Q₁)` for all `ε > 0`. -/
theorem conditional_ternary (hq : QuasiConvexG 2) (hE : 1 < E) :
    Cstar 3 hE = CU hE (kRR (by norm_num : 2 ≤ 3) hE) ∧ CstarSS 3 hE = CU hE (kRR (by norm_num : 2 ≤ 3) hE) := by
  refine Cstar_eq_of_min (by norm_num) hE fun μ => ?_
  refine (k3_symmetric_min hE (avgDesign μ) (avgDesign_sym μ)).trans (CU_avg_le hE (fun r h2 h3 => ?_) μ)
  rw [show r = 2 by omega]; exact hq

/-- **Proposition 2(2).** Quasi-convexity of `g₂` and `g₃` gives
`C*(4, ε) = min_t C_v((1-t) Q₁ ⊕ t Q₂)` for all `ε > 0`, with the minimum attained. -/
theorem conditional_quaternary (hq₂ : QuasiConvexG 2) (hq₃ : QuasiConvexG 3) {ε : ℝ} (hε : 0 < ε) :
    let hE := Real.one_lt_exp_iff.mpr hε
    Cstar 4 hE = ⨅ t : Set.Icc (0:ℝ) 1, Cvert (stairCh hE (fourQ hE t.1 t.2)) ∧
      ∃ t₀ : Set.Icc (0:ℝ) 1, Cvert (stairCh hE (fourQ hE t₀.1 t₀.2)) = Cstar 4 hE := by
  intro hE
  obtain ⟨-, h1, h2, t₀, h3, h4⟩ := four_symbol_reduction hε
  have key : Cstar 4 hE = ⨅ t : Set.Icc (0:ℝ) 1, Cvert (stairCh hE (fourQ hE t.1 t.2)) := by
    refine le_antisymm ?_ (le_iInf fun μ => ?_)
    · refine le_trans (iInf_le _ (fourQ hE t₀.1 t₀.2)) (le_of_eq ?_)
      exact h4.trans h2.symm
    · refine le_trans ?_ (CU_avg_le hE (fun r h2 h3 => ?_) μ)
      · obtain ⟨m, Q, hQ, hs, hle⟩ := exists_indexed_channel (by norm_num) hε (avgDesign μ) (avgDesign_sym μ)
        refine le_trans (le_of_eq h1.symm) (le_trans ?_ hle)
        exact iInf₂_le_of_le m Q (iInf₂_le hQ hs)
      · have : r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl <;> assumption
  exact ⟨key, t₀, by rw [key]; exact h3⟩

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
