import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GlobalBounds

/-!
# Theorem 4(1): uniform-law reduction on every face of a symmetric channel
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ} {a : α → ℝ} {Q : DMC (Fin k) α}

/-- `S_k`-equivariance of a channel; for output alphabet `Fin m` this is `IsSymmetricChannel`. -/
def SymChannel (Q : DMC (Fin k) α) : Prop :=
  ∀ π : Equiv.Perm (Fin k), ∃ π' : Equiv.Perm α, ∀ x y, Q.trans (π x) (π' y) = Q.trans x y

/-- Variational upper bound: `bᵀ M(p)⁻¹ b ≤ Σ_y (Qp)_y g_y²` whenever `Qᵀ g = b`. -/
theorem infoM_inv_quad_le (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (b : Fin k → ℝ) (g : α → ℝ) (hg : ∀ i, ∑ y, Q.trans i y * g y = b i) :
    b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b ≤ ∑ y, outputMarginal Q p.pmf y * g y ^ 2 := by
  let W : α → ℝ := fun y => ∑ i, b i * effW Q ℓ p.pmf i y
  have hq : b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b = ∑ i, ∑ i', b i * b i' * (infoM Q p.pmf)⁻¹ i i' := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have hWW : ∑ y, outputMarginal Q p.pmf y * (W y * W y) = b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b := by
    rw [hq]
    have e : ∀ y, outputMarginal Q p.pmf y * (W y * W y) = ∑ i, ∑ i', b i * b i' *
        (outputMarginal Q p.pmf y * (effW Q ℓ p.pmf i y * effW Q ℓ p.pmf i' y)) := by
      intro y
      simp only [W]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.mul_sum, effW_cov hℓ hQ hid p i i']
  have hgW : ∑ y, outputMarginal Q p.pmf y * (g y * W y) = b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b := by
    rw [hq]
    have e : ∀ y, outputMarginal Q p.pmf y * (g y * W y) =
        ∑ i, ∑ i', b i * (infoM Q p.pmf)⁻¹ i i' * (Q.trans i' y * g y) := by
      intro y
      have hl := (lp_pos hℓ p y).ne'
      simp only [W, effW]
      rw [Finset.mul_sum, Finset.mul_sum, hQ.marg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hQ.eq]; field_simp
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.mul_sum, hg]; ring
  have h3 : 0 ≤ ∑ y, outputMarginal Q p.pmf y * (g y - W y) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (marg_nonneg' Q p y) (sq_nonneg _)
  have h4 : ∑ y, outputMarginal Q p.pmf y * (g y - W y) ^ 2 =
      ∑ y, outputMarginal Q p.pmf y * g y ^ 2 - 2 * ∑ y, outputMarginal Q p.pmf y * (g y * W y) +
        ∑ y, outputMarginal Q p.pmf y * (W y * W y) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h4, hgW, hWW] at h3
  linarith

/-- The variational formula is attained. -/
theorem infoM_inv_quad_attained (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (b : Fin k → ℝ) :
    ∃ g : α → ℝ, (∀ i, ∑ y, Q.trans i y * g y = b i) ∧
      b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b = ∑ y, outputMarginal Q p.pmf y * g y ^ 2 := by
  refine ⟨fun y => ∑ i, b i * effW Q ℓ p.pmf i y, fun i' => ?_, ?_⟩
  · have h1 : ∀ i, ∑ y, Q.trans i' y * effW Q ℓ p.pmf i y = if i = i' then 1 else 0 := by
      intro i
      have h2 := effW_unbiased hℓ hQ hid p (fun x => if x = i' then 1 else 0) i
      simpa [outputMarginal] using h2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 : ∀ i, ∑ y, Q.trans i' y * (b i * effW Q ℓ p.pmf i y) = b i * if i = i' then 1 else 0 := by
      intro i; rw [← h1 i, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    simp [h3]
  · have e : ∀ y, outputMarginal Q p.pmf y * (∑ i, b i * effW Q ℓ p.pmf i y) ^ 2 = ∑ i, ∑ i', b i * b i' *
        (outputMarginal Q p.pmf y * (effW Q ℓ p.pmf i y * effW Q ℓ p.pmf i' y)) := by
      intro y
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.mul_sum, effW_cov hℓ hQ hid p i i']; ring

/-- **Operator concavity of `p ↦ M(p)⁻¹`** (Eq. (26)). -/
theorem infoM_inv_concave (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ r ∈ s, 0 ≤ w r) (q : ι → ProbDist (Fin k))
    (p : ProbDist (Fin k)) (hp : ∀ i, p.pmf i = ∑ r ∈ s, w r * (q r).pmf i) (b : Fin k → ℝ) :
    ∑ r ∈ s, w r * (b ⬝ᵥ (infoM Q (q r).pmf)⁻¹ *ᵥ b) ≤ b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b := by
  obtain ⟨g, hg1, hg2⟩ := infoM_inv_quad_attained hℓ hQ hid p b
  rw [hg2]
  have h1 : ∀ y, outputMarginal Q p.pmf y = ∑ r ∈ s, w r * outputMarginal Q (q r).pmf y := by
    intro y
    simp only [outputMarginal, hp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  calc _ ≤ ∑ r ∈ s, w r * ∑ y, outputMarginal Q (q r).pmf y * g y ^ 2 :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (infoM_inv_quad_le hℓ hQ hid (q r) b g hg1) (hw r hr)
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring

/-- The permuted law `p ∘ π`. -/
def permD (π : Equiv.Perm (Fin k)) (p : ProbDist (Fin k)) : ProbDist (Fin k) :=
  ⟨fun i => p.pmf (π i), fun i => p.nonneg _, by rw [← p.sum_one]; exact Equiv.sum_comp π p.pmf⟩

lemma infoM_permD {Q : DMC (Fin k) α} {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm α}
    (h : ∀ x y, Q.trans (π x) (π' y) = Q.trans x y) (p : ProbDist (Fin k)) :
    infoM Q (permD π p).pmf = (infoM Q p.pmf).submatrix π π := by
  ext i i'
  simp only [infoM, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp π' fun y => Q.trans (π i) y * Q.trans (π i') y / outputMarginal Q p.pmf y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h, h]
  congr 1
  simp only [outputMarginal, permD]
  rw [← Equiv.sum_comp π fun x => p.pmf x * Q.trans x (π' y)]
  exact Finset.sum_congr rfl fun x _ => by rw [h]

lemma infoM_inv_permD {Q : DMC (Fin k) α} {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm α}
    (h : ∀ x y, Q.trans (π x) (π' y) = Q.trans x y) (p : ProbDist (Fin k)) :
    (infoM Q (permD π p).pmf)⁻¹ = ((infoM Q p.pmf)⁻¹).submatrix π π := by
  rw [infoM_permD h, Matrix.inv_submatrix_equiv]

/-- Boundary risks are invariant under relabelling the symbols of a symmetric channel. -/
theorem gaussV_covZ_permD (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (hsym : SymChannel Q) (π : Equiv.Perm (Fin k)) (p : ProbDist (Fin k)) :
    gaussV (covZ Q (permD π p).pmf (zeroSet (permD π p).pmf)) =
      gaussV (covZ Q p.pmf (zeroSet p.pmf)) := by
  obtain ⟨π', h⟩ := hsym π
  let e : zeroSet (permD π p).pmf ≃ zeroSet p.pmf :=
    π.subtypeEquiv fun i => by rw [mem_zeroSet, mem_zeroSet]; rfl
  rw [← gaussV_submatrix (covZ_posDef hℓ hQ hid p _).posSemidef e]
  congr 1
  ext i i'
  show (infoM Q (permD π p).pmf)⁻¹ i i' = (infoM Q p.pmf)⁻¹ (π i) (π i')
  rw [infoM_inv_permD h]; rfl

/-- Uniform law on the complement of `Z`. -/
noncomputable def unifOff (Z : Finset (Fin k)) (hZ : Z ≠ Finset.univ) : ProbDist (Fin k) :=
  ⟨fun i => if i ∈ Z then 0 else ((Zᶜ.card : ℕ) : ℝ)⁻¹, fun i => by split_ifs <;> positivity, by
    have h1 : 0 < Zᶜ.card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro h; exact hZ (Finset.compl_eq_empty_iff Z |>.mp h)
    have h2 : ∀ i, (if i ∈ Z then (0:ℝ) else ((Zᶜ.card : ℕ) : ℝ)⁻¹) = if i ∈ Zᶜ then ((Zᶜ.card : ℕ) : ℝ)⁻¹ else 0 := by
      intro i; simp only [Finset.mem_compl]; split_ifs <;> simp_all
    simp only [h2]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp⟩

lemma zeroSet_unifOff (Z : Finset (Fin k)) (hZ : Z ≠ Finset.univ) : zeroSet (unifOff Z hZ).pmf = Z := by
  have h1 : 0 < Zᶜ.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro h; exact hZ (Finset.compl_eq_empty_iff Z |>.mp h)
  ext i
  rw [mem_zeroSet]
  simp only [unifOff]
  split_ifs with h
  · simp [h]
  · have h2 : ((Zᶜ.card : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h1.ne')
    simp only [h, iff_false]; exact h2

/-- **Theorem 4(1), face maximum.** For an identifying symmetric channel and any `p` with zero set `Z`,
the boundary risk at `p` is at most the boundary risk at the uniform law on `[k] ∖ Z`. -/
theorem face_le_uniform (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (hsym : SymChannel Q) (p : ProbDist (Fin k)) {Z : Finset (Fin k)} (hpZ : zeroSet p.pmf = Z)
    (hZ : Z ≠ Finset.univ) :
    gaussV (covZ Q p.pmf Z) ≤ gaussV (covZ Q (unifOff Z hZ).pmf Z) := by
  classical
  let G := {π : Equiv.Perm (Fin k) // ∀ i ∈ Z, π i = i}
  haveI : Nonempty G := ⟨⟨1, fun _ _ => rfl⟩⟩
  let c : ℝ := ((Fintype.card G : ℕ) : ℝ)⁻¹
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- the group average of `p` is the uniform law off `Z`
  have havg : ∀ i, (unifOff Z hZ).pmf i = ∑ π : G, c * (permD π.1 p).pmf i := by
    let f : Fin k → ℝ := fun i => ∑ π : G, c * (permD π.1 p).pmf i
    have hf0 : ∀ i ∈ Z, f i = 0 := by
      intro i hi
      refine Finset.sum_eq_zero fun π _ => ?_
      show c * p.pmf (π.1 i) = 0
      rw [π.2 i hi]
      rw [← hpZ, mem_zeroSet] at hi; rw [hi, mul_zero]
    have hfc : ∀ i j, i ∉ Z → j ∉ Z → f i = f j := by
      intro i j hi hj
      let τ : G := ⟨Equiv.swap i j, fun l hl => Equiv.swap_apply_of_ne_of_ne
        (fun h => hi (h ▸ hl)) fun h => hj (h ▸ hl)⟩
      let e : G ≃ G :=
        { toFun := fun π => ⟨π.1 * τ.1, fun l hl => by
            rw [Equiv.Perm.mul_apply, τ.2 l hl, π.2 l hl]⟩
          invFun := fun π => ⟨π.1 * τ.1, fun l hl => by
            rw [Equiv.Perm.mul_apply, τ.2 l hl, π.2 l hl]⟩
          left_inv := fun π => Subtype.ext (by
            show π.1 * Equiv.swap i j * Equiv.swap i j = π.1
            rw [mul_assoc, Equiv.swap_mul_self, mul_one])
          right_inv := fun π => Subtype.ext (by
            show π.1 * Equiv.swap i j * Equiv.swap i j = π.1
            rw [mul_assoc, Equiv.swap_mul_self, mul_one]) }
      show ∑ π : G, c * p.pmf (π.1 i) = ∑ π : G, c * p.pmf (π.1 j)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun π _ => ?_
      show c * p.pmf ((π.1 * Equiv.swap i j) i) = _
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hfs : ∑ i, f i = 1 := by
      simp only [f]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (permD _ p).sum_one, mul_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hG.ne'
    intro i
    show _ = f i
    simp only [unifOff]
    split_ifs with hi
    · exact (hf0 i hi).symm
    · have h1 : ∑ j, f j = Zᶜ.card * f i := by
        rw [← Finset.sum_add_sum_compl Z f, Finset.sum_eq_zero hf0, zero_add,
          Finset.sum_congr rfl fun j hj => hfc j i (Finset.mem_compl.mp hj) hi, Finset.sum_const, nsmul_eq_mul]
      rw [hfs] at h1
      exact (eq_inv_of_mul_eq_one_right h1.symm).symm
  refine gaussV_mono (covZ_posDef hℓ hQ hid p Z).posSemidef ?_
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((covZ_posDef hℓ hQ hid _ Z).isHermitian.sub (covZ_posDef hℓ hQ hid p Z).isHermitian) fun v => ?_
  -- extend `v` by zero
  let b : Fin k → ℝ := fun i => if h : i ∈ Z then v ⟨i, h⟩ else 0
  have hbq : ∀ P : Matrix (Fin k) (Fin k) ℝ, b ⬝ᵥ P *ᵥ b =
      v ⬝ᵥ (P.submatrix (fun i : Z => (i : Fin k)) fun i : Z => (i : Fin k)) *ᵥ v := by
    intro P
    have hs : ∀ f : Fin k → ℝ, ∑ i, b i * f i = ∑ i : Z, v i * f i := by
      intro f
      rw [← Finset.sum_subset (Finset.subset_univ Z) (fun i _ hi => by simp [b, hi]), ← Finset.sum_coe_sort Z]
      exact Finset.sum_congr rfl fun i _ => by simp [b]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    rw [hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have := hs fun j => P i j
    calc _ = ∑ j, b j * P i j := Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = _ := this
      _ = _ := Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinv : ∀ π : G, b ⬝ᵥ (infoM Q (permD π.1 p).pmf)⁻¹ *ᵥ b = b ⬝ᵥ (infoM Q p.pmf)⁻¹ *ᵥ b := by
    intro π
    obtain ⟨π', h⟩ := hsym π.1
    rw [hbq, hbq, infoM_inv_permD h]
    congr 2
    ext i i'
    simp only [Matrix.submatrix_apply]
    rw [π.2 i i.2, π.2 i' i'.2]
  have h1 := infoM_inv_concave hℓ hQ hid (Finset.univ : Finset G) (fun _ => c)
    (fun _ _ => inv_nonneg.mpr hG.le) (fun π => permD π.1 p) (unifOff Z hZ) havg b
  simp only [hinv] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul,
    hbq, hbq] at h1
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  exact sub_nonneg.mpr h1

/-- Representative face with `r` rare symbols. -/
def initFace (k r : ℕ) : Finset (Fin k) := Finset.univ.filter fun i => (i : ℕ) < r

lemma initFace_card {r : ℕ} (hr : r ≤ k) : (initFace k r).card = r := by
  have h : initFace k r = (Finset.univ : Finset (Fin r)).map (Fin.castLEEmb hr) := by
    ext i
    simp only [initFace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma initFace_ne_univ {r : ℕ} (hr : r < k) : initFace k r ≠ Finset.univ := by
  intro h
  have := initFace_card hr.le
  rw [h, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **Theorem 4(1), base points.** For an identifying symmetric channel, `C(Q)` is the maximum of the
`k - 1` boundary risks at the uniform laws on the complements of the representative faces. -/
theorem Cgauss_symmetric (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (hsym : SymChannel Q) :
    Cgauss Q = ⨆ r : {r : ℕ // 1 ≤ r ∧ r < k},
      gaussV (covZ Q (unifOff (initFace k r.1) (initFace_ne_univ r.2.2)).pmf (initFace k r.1)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun r => ?_)
  · rw [Cgauss, if_pos hid]
    refine iSup_le fun p => iSup_le fun hne => ?_
    obtain ⟨j, hj⟩ := exists_not_mem_zeroSet p
    set Z := zeroSet p.pmf with hZdef
    have hZ : Z ≠ Finset.univ := fun h => hj (h ▸ Finset.mem_univ j)
    have hr : 1 ≤ Z.card ∧ Z.card < k := by
      refine ⟨hne.card_pos, ?_⟩
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hZ)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    refine le_trans ?_ (le_iSup (fun r : {r : ℕ // 1 ≤ r ∧ r < k} =>
      gaussV (covZ Q (unifOff (initFace k r.1) (initFace_ne_univ r.2.2)).pmf (initFace k r.1))) ⟨Z.card, hr⟩)
    refine (face_le_uniform hℓ hQ hid hsym p hZdef.symm hZ).trans (le_of_eq ?_)
    -- transport along a permutation carrying the representative face to `Z`
    have hc : Fintype.card {i // i ∈ initFace k Z.card} = Fintype.card {i // i ∈ Z} := by
      rw [Fintype.card_coe, Fintype.card_coe, initFace_card hr.2.le]
    let e₁ : {i // i ∈ initFace k Z.card} ≃ {i // i ∈ Z} := Fintype.equivOfCardEq hc
    let π : Equiv.Perm (Fin k) := e₁.extendSubtype
    have hπ : ∀ i, π i ∈ Z ↔ i ∈ initFace k Z.card := by
      intro i
      refine ⟨fun h => ?_, fun h => e₁.extendSubtype_mem i h⟩
      by_contra hcon
      exact e₁.extendSubtype_not_mem i hcon h
    have hperm : permD π (unifOff Z hZ) = unifOff (initFace k Z.card) (initFace_ne_univ hr.2) := by
      refine ProbDist.ext' (funext fun i => ?_)
      simp only [permD, unifOff, hπ]
      have : Zᶜ.card = (initFace k Z.card)ᶜ.card := by
        rw [Finset.card_compl, Finset.card_compl, initFace_card hr.2.le]
      rw [this]
    have h1 := gaussV_covZ_permD hℓ hQ hid hsym π (unifOff Z hZ)
    rw [hperm, zeroSet_unifOff, zeroSet_unifOff] at h1
    exact h1.symm
  · refine gaussV_le_Cgauss hid _ (zeroSet_unifOff _ _).symm ?_
    rw [← Finset.card_pos, initFace_card r.2.2.le]; exact r.2.1

/-- **Theorem 4(1)** for channels with positive used outputs, in the paper's notation. -/
theorem symmetric_face_reduction (Q : DMC (Fin k) α) (hpos : UsedPositive Q) (hid : Identifying Q)
    (hsym : SymChannel Q) :
    (∀ (Z : Finset (Fin k)) (hZ : Z ≠ Finset.univ) (p : ProbDist (Fin k)), zeroSet p.pmf = Z →
      gaussV (covZ Q p.pmf Z) ≤ gaussV (covZ Q (unifOff Z hZ).pmf Z)) ∧
    Cgauss Q = ⨆ r : {r : ℕ // 1 ≤ r ∧ r < k},
      gaussV (covZ Q (unifOff (initFace k r.1) (initFace_ne_univ r.2.2)).pmf (initFace k r.1)) := by
  obtain ⟨ℓ, a, hℓ, hp⟩ := usedPositive_pat hpos
  exact ⟨fun Z hZ p h => face_le_uniform hℓ hp hid hsym p h hZ, Cgauss_symmetric hℓ hp hid hsym⟩

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
