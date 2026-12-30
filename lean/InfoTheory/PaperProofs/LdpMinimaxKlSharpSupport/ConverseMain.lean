import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TangentCone

/-!
# The converse half of Theorem 1: `C(Q) ≤ liminf √N R_N(Q_N)` for varying designs
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- Nuisance elimination: the tangent-cone experiment is at least as hard as the Gaussian
experiment with covariance `(1-κ) (M⁻¹)_{ZZ}`. -/
theorem gaussV_le_coneV_aux {M R : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (hR : R * Rᵀ = M)
    {p : Fin k → ℝ} (hMp : M *ᵥ p = 1) {j₀ : Fin k} (hj : j₀ ∉ zeroSet p) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    gaussV ((1 - κ) • M⁻¹.submatrix (fun i : zeroSet p => (i : Fin k)) fun i : zeroSet p => (i : Fin k)) ≤
      coneV R p := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hP := hM.inv
  have hP1 : M⁻¹ *ᵥ 1 = p := by rw [← hMp, mulVec_mulVec, nonsing_inv_mul M hMu, one_mulVec]
  obtain ⟨σ, hT⟩ := nuisance_psd hP hP1 hj hκ hκ1
  set C := M⁻¹.submatrix (fun i : zeroSet p => (i : Fin k)) fun i : zeroSet p => (i : Fin k)
  set B := rareB p j₀
  set J := nuisJ p j₀
  have hCpd : ((1 - κ) • C).PosDef :=
    (hP.submatrix Subtype.val_injective).smul (by linarith : (0:ℝ) < 1 - κ)
  have hRu : IsUnit R.det := by
    have : IsUnit (R.det * Rᵀ.det) := by rw [← det_mul, hR]; exact hMu
    exact isUnit_of_mul_isUnit_left this
  have hRtu : IsUnit Rᵀ.det := by rwa [det_transpose]
  -- `Rᵀ M⁻¹ R = 1`
  have hRPR : Rᵀ * M⁻¹ * R = 1 := by
    rw [← hR, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hRtu, Matrix.one_mul,
      nonsing_inv_mul _ hRu]
  let K : Matrix (Fin k) (Fin k) ℝ := σ • (Rᵀ * J)
  have hKK : (0 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := PosSemidef.zero
  -- mixed law in the `z`-coordinates
  let P' : Cone (zeroSet p) → Measure (EuclideanSpace ℝ (Fin k)) := fun u =>
    gN (Rᵀ *ᵥ (B *ᵥ u.1)) (K * Kᵀ + 1)
  have hcov : (Rᵀ * B) * ((1 - κ) • C) * (Rᵀ * B)ᵀ +
      Rᵀ * (M⁻¹ + (σ • J) * (σ • J)ᵀ - B * ((1 - κ) • C) * Bᵀ) * R = K * Kᵀ + 1 := by
    have e1 : (Rᵀ * B) * ((1 - κ) • C) * (Rᵀ * B)ᵀ = Rᵀ * (B * ((1 - κ) • C) * Bᵀ) * R := by
      rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
    have e2 : K * Kᵀ = Rᵀ * ((σ • J) * (σ • J)ᵀ) * R := by
      simp only [K, transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
    rw [e1, e2, ← hRPR, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    abel
  have hstep1 : gaussV ((1 - κ) • C) ≤ mmx P' fun u => u.1 := by
    have hT' : (Rᵀ * (M⁻¹ + (σ • J) * (σ • J)ᵀ - B * ((1 - κ) • C) * Bᵀ) * R).PosSemidef := by
      have := hT.mul_mul_conjTranspose_same Rᵀ
      rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this
    haveI : ∀ θ : Cone (zeroSet p), SFinite (gN θ.1 ((1 - κ) • C)) := fun θ => by
      infer_instance
    refine mmx_le_of_sim (ρ := gN 0 (Rᵀ * (M⁻¹ + (σ • J) * (σ • J)ᵀ - B * ((1 - κ) • C) * Bᵀ) * R))
      (T := fun q => (toLp 2 ((Rᵀ * B) *ᵥ q.1.ofLp + 0 + q.2.ofLp) : EuclideanSpace ℝ (Fin k)))
      ?_ (fun u => u.2) fun u => ?_
    · exact Continuous.measurable (by fun_prop)
    · change P' u = _
      rw [gN_sim hCpd.posSemidef hT', hcov, add_zero, ← mulVec_mulVec]
  refine hstep1.trans (le_iInf fun v => (mmx_le_risk v).trans (iSup_le fun u => ?_))
  -- average the risk over the Gaussian nuisance prior
  set X := ⨆ b : TCone p, mRisk (gN (Rᵀ *ᵥ b.1) 1) (fun i : zeroSet p => b.1 i) v.1
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := PosSemidef.one
  have hmix : P' u = ((gN 0 (1 : Matrix (Fin k) (Fin k) ℝ)).prod (gN 0 (1 : Matrix (Fin k) (Fin k) ℝ))).map
      fun q => (toLp 2 (K *ᵥ q.1.ofLp + Rᵀ *ᵥ (B *ᵥ u.1) + q.2.ofLp) : EuclideanSpace ℝ (Fin k)) := by
    rw [gN_sim hone hone, mulVec_zero, zero_add, Matrix.mul_one]
  have hTm : Measurable fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      (toLp 2 (K *ᵥ q.1.ofLp + Rᵀ *ᵥ (B *ᵥ u.1) + q.2.ofLp) : EuclideanSpace ℝ (Fin k)) :=
    Continuous.measurable (by fun_prop)
  have hinner : ∀ ξ : EuclideanSpace ℝ (Fin k),
      ∫⁻ z, ENNReal.ofReal (loss u.1 (v.1 (toLp 2 (K *ᵥ ξ.ofLp + Rᵀ *ᵥ (B *ᵥ u.1) + z.ofLp))))
        ∂(gN 0 (1 : Matrix (Fin k) (Fin k) ℝ)) ≤ X := by
    intro ξ
    let b : Fin k → ℝ := B *ᵥ u.1 + J *ᵥ (σ • ξ.ofLp)
    have hbz : ∀ z : zeroSet p, b z = u.1 z := by
      intro z
      simp only [b, Pi.add_apply, B, J, rareB_mulVec_rare hj, nuisJ_mulVec_rare hj, add_zero]
    have hb : ∑ i, b i = 0 ∧ ∀ i ∈ zeroSet p, 0 ≤ b i := by
      refine ⟨?_, fun i hi => ?_⟩
      · simp only [b, Pi.add_apply, Finset.sum_add_distrib, B, J]
        rw [rareB_mulVec_sum, nuisJ_mulVec_sum, add_zero]
      · have := hbz ⟨i, hi⟩; simp only at this; rw [this]; exact u.2 _
    have hmean : K *ᵥ ξ.ofLp + Rᵀ *ᵥ (B *ᵥ u.1) = Rᵀ *ᵥ b := by
      simp only [b, K, mulVec_add, smul_mulVec, mulVec_smul, ← mulVec_mulVec]
      rw [add_comm]
    have hlaw : gN (Rᵀ *ᵥ b) 1 = (gN 0 (1 : Matrix (Fin k) (Fin k) ℝ)).map
        fun z => (toLp 2 (K *ᵥ ξ.ofLp + Rᵀ *ᵥ (B *ᵥ u.1) + z.ofLp) : EuclideanSpace ℝ (Fin k)) := by
      have h := gN_map hone (1 : Matrix (Fin k) (Fin k) ℝ) 0 (Rᵀ *ᵥ b)
      rw [mulVec_zero, zero_add, transpose_one, Matrix.mul_one, Matrix.mul_one] at h
      rw [← h]
      congr 1; funext z
      rw [one_mulVec, hmean, add_comm]
    have hle := le_iSup (fun b : TCone p => mRisk (gN (Rᵀ *ᵥ b.1) 1) (fun i : zeroSet p => b.1 i) v.1)
      ⟨b, hb⟩
    refine le_trans (le_of_eq ?_) hle
    simp only [hbz]
    rw [hlaw, mRisk, lintegral_map (v.meas_loss _) (Continuous.measurable (by fun_prop))]
  have hmeas : Measurable fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (loss u.1 (v.1 (toLp 2 (K *ᵥ q.1.ofLp + Rᵀ *ᵥ (B *ᵥ u.1) + q.2.ofLp)))) :=
    (v.meas_loss u.1).comp hTm
  calc mRisk (P' u) u.1 v.1 = ∫⁻ q, ENNReal.ofReal (loss u.1 (v.1 (toLp 2 (K *ᵥ q.1.ofLp +
        Rᵀ *ᵥ (B *ᵥ u.1) + q.2.ofLp)))) ∂((gN 0 1).prod (gN 0 1)) := by
        rw [hmix, mRisk, lintegral_map (v.meas_loss _) hTm]
    _ = ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (loss u.1 (v.1 (toLp 2 (K *ᵥ ξ.ofLp +
        Rᵀ *ᵥ (B *ᵥ u.1) + z.ofLp)))) ∂(gN 0 1) ∂(gN 0 1) := lintegral_prod _ hmeas.aemeasurable
    _ ≤ ∫⁻ _ξ, X ∂(gN 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := lintegral_mono hinner
    _ = X := by simp

/-- Nuisance elimination: `V((M⁻¹)_{ZZ})` is at most the tangent-cone risk. -/
theorem gaussV_le_coneV {M R : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (hR : R * Rᵀ = M)
    {p : Fin k → ℝ} (hMp : M *ᵥ p = 1) {j₀ : Fin k} (hj : j₀ ∉ zeroSet p) :
    gaussV (M⁻¹.submatrix (fun i : zeroSet p => (i : Fin k)) fun i : zeroSet p => (i : Fin k)) ≤
      coneV R p := by
  set C := M⁻¹.submatrix (fun i : zeroSet p => (i : Fin k)) fun i : zeroSet p => (i : Fin k)
  have hC : C.PosSemidef := (hM.inv.submatrix Subtype.val_injective).posSemidef
  have hlim : Tendsto (fun κ : ℝ => ENNReal.ofReal (Real.sqrt (1 - κ)) * gaussV C) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.sqrt (1 - 0)) * gaussV C)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have : Continuous fun κ : ℝ => Real.sqrt (1 - κ) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hlim
  refine le_of_tendsto hlim ?_
  have h1 : ∀ᶠ κ in 𝓝[>] (0:ℝ), κ < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with κ hκ1 hκ
  rw [← gaussV_scale hC (by linarith : (0:ℝ) < 1 - κ)]
  exact gaussV_le_coneV_aux hM hR hMp hj hκ hκ1

/-! ### Identifiability -/

variable {α : Type*} [Fintype α] {Q : DMC (Fin k) α}

lemma outputMarginal_sub (Q : DMC (Fin k) α) (b b' : Fin k → ℝ) (y : α) :
    outputMarginal Q (b - b') y = outputMarginal Q b y - outputMarginal Q b' y := by
  simp only [outputMarginal, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma outputMarginal_smul (Q : DMC (Fin k) α) (c : ℝ) (b : Fin k → ℝ) (y : α) :
    outputMarginal Q (c • b) y = c * outputMarginal Q b y := by
  simp only [outputMarginal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma ProbDist.ext' {p q : ProbDist (Fin k)} (h : p.pmf = q.pmf) : p = q := by
  cases p; cases q; simp only at h; subst h; rfl

/-- Identifiability on the simplex is equivalent to injectivity of `b ↦ Qb`. -/
theorem identifying_iff (Q : DMC (Fin k) α) :
    Identifying Q ↔ ∀ b : Fin k → ℝ, (∀ y, outputMarginal Q b y = 0) → b = 0 := by
  constructor
  · intro hid b hb
    have hsum : ∑ i, b i = 0 := by
      rw [← sum_outputMarginal Q b]; exact Finset.sum_eq_zero fun y _ => hb y
    by_contra hne
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact absurd (funext fun i => i.elim0) hne
      · exact h
    have hkr : (0:ℝ) < k := by exact_mod_cast hk
    let c : ℝ := 1 / (k * (∑ i, |b i| + 1))
    have hA : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hc : 0 < c := by positivity
    have hle : ∀ i, |c * b i| ≤ 1 / k := by
      intro i
      have h1 : |b i| ≤ ∑ i, |b i| + 1 := by
        have := Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith
      rw [abs_mul, abs_of_pos hc]
      calc c * |b i| ≤ c * (∑ i, |b i| + 1) := by gcongr
        _ = 1 / k := by simp only [c]; field_simp
    let p : ProbDist (Fin k) := ⟨fun i => 1 / k + c * b i, fun i => by
      have := (abs_le.mp (hle i)).1; linarith, by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]; simp [hkr.ne']⟩
    let q : ProbDist (Fin k) := ⟨fun _ => 1 / k, fun _ => by positivity, by simp [hkr.ne']⟩
    have hpq : p = q := hid (funext fun y => by
      have h1 : p.pmf - q.pmf = c • b := by funext i; simp [p, q]
      have h2 := outputMarginal_sub Q p.pmf q.pmf y
      rw [h1, outputMarginal_smul, hb y, mul_zero] at h2
      show outputMarginal Q p.pmf y = outputMarginal Q q.pmf y
      linarith)
    apply hne; funext i
    have : p.pmf i = q.pmf i := by rw [hpq]
    simp only [p, q] at this
    have h3 : c * b i = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hc.ne'
  · intro h p q hpq
    refine ProbDist.ext' ?_
    have := h (p.pmf - q.pmf) fun y => by
      rw [outputMarginal_sub]; exact sub_eq_zero.mpr (congrFun hpq y)
    exact sub_eq_zero.mp this

section Pattern
variable {ℓ : α → Fin k → ℝ} {a : α → ℝ}

lemma infoM_isHermitian (Q : DMC (Fin k) α) (p : Fin k → ℝ) : (infoM Q p).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j; simp only [transpose_apply, infoM]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm (Q.trans j y)]

lemma infoM_quad (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (p : ProbDist (Fin k))
    (b : Fin k → ℝ) : b ⬝ᵥ infoM Q p.pmf *ᵥ b =
      ∑ y, outputMarginal Q p.pmf y * score ℓ p.pmf b y ^ 2 := by
  rw [infoM_scores hℓ hQ]; exact Finset.sum_congr rfl fun y _ => by ring

lemma infoM_posSemidef (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (p : ProbDist (Fin k)) :
    (infoM Q p.pmf).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (infoM_isHermitian Q _) fun b => ?_
  rw [star_trivial, infoM_quad hℓ hQ]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (outputMarginal_nonneg Q p.nonneg y) (sq_nonneg _)

lemma infoM_quad_zero (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (p : ProbDist (Fin k))
    {b : Fin k → ℝ} : b ⬝ᵥ infoM Q p.pmf *ᵥ b = 0 ↔ ∀ y, outputMarginal Q b y = 0 := by
  rw [infoM_quad hℓ hQ, Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (outputMarginal_nonneg Q p.nonneg y) (sq_nonneg _)]
  refine ⟨fun h y => ?_, fun h y _ => ?_⟩
  · have h1 := h y (Finset.mem_univ y)
    have hp := lp_pos hℓ p y
    rw [hQ.marg] at h1 ⊢
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · rw [h3, zero_mul]
      · exact absurd h3 hp.ne'
    · have h3 := pow_eq_zero_iff two_ne_zero |>.mp h2
      rw [score, div_eq_zero_iff] at h3
      rcases h3 with h4 | h4
      · rw [h4, mul_zero]
      · exact absurd h4 hp.ne'
  · have h1 := h y
    rw [hQ.marg] at h1 ⊢
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [h2]; ring
    · rw [score, h2]; simp

lemma infoM_posDef (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) : (infoM Q p.pmf).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (infoM_isHermitian Q _) fun b hb => ?_
  have h1 := (infoM_posSemidef hℓ hQ p).dotProduct_mulVec_nonneg b
  rw [star_trivial] at h1 ⊢
  exact lt_of_le_of_ne h1 fun h => hb ((identifying_iff Q).mp hid b ((infoM_quad_zero hℓ hQ p).mp h.symm))

/-- `M(p,Q) p = 1`. -/
lemma infoM_mulVec_self (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (p : ProbDist (Fin k)) :
    infoM Q p.pmf *ᵥ p.pmf = 1 := by
  funext i
  simp only [mulVec, dotProduct, infoM, Finset.sum_mul, Pi.one_apply]
  rw [Finset.sum_comm, ← Q.sum_one i]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∀ D : ℝ, ∑ i', Q.trans i y * Q.trans i' y / D * p.pmf i' =
      Q.trans i y / D * outputMarginal Q p.pmf y := by
    intro D
    rw [outputMarginal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  rw [h1]
  rcases eq_or_ne (a y) 0 with h | h
  · rw [hQ.eq, h]; simp
  · have : outputMarginal Q p.pmf y ≠ 0 := by
      rw [hQ.marg]; exact mul_ne_zero h (lp_pos hℓ p y).ne'
    field_simp

lemma exists_not_mem_zeroSet (p : ProbDist (Fin k)) : ∃ j, j ∉ zeroSet p.pmf := by
  by_contra hno; push Not at hno
  have : ∑ i, p.pmf i = 0 := Finset.sum_eq_zero fun i _ => mem_zeroSet.mp (hno i)
  rw [p.sum_one] at this; exact one_ne_zero this

lemma exists_root_psd {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ, R * Rᵀ = S := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have h2 : ∃ R : Matrix (Fin k) (Fin k) ℝ, Rᵀ = R ∧ R * R = S := by
    refine ⟨CFC.sqrt S, ?_, CFC.sqrt_mul_sqrt_self _ hS.nonneg⟩
    have h := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨R, h1, h3⟩ := h2
  exact ⟨R, by rw [h1, h3]⟩

/-- Point mass at `j`. -/
def vertex (j : Fin k) : ProbDist (Fin k) :=
  ⟨fun i => if i = j then 1 else 0, fun i => by split_ifs <;> norm_num, by simp⟩

lemma mem_zeroSet_vertex {i j : Fin k} : i ∈ zeroSet (vertex j).pmf ↔ i ≠ j := by
  simp [vertex]

/-- For a nonidentifying design the vertex tangent-cone experiment has infinite risk. -/
theorem coneV_eq_top (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : ¬ Identifying Q) :
    ∃ j : Fin k, ∀ R : Matrix (Fin k) (Fin k) ℝ, R * Rᵀ = infoM Q (vertex j).pmf →
      coneV R (vertex j).pmf = ⊤ := by
  rw [identifying_iff] at hid
  push Not at hid
  obtain ⟨b, hb, hb0⟩ := hid
  have hsum : ∑ i, b i = 0 := by
    rw [← sum_outputMarginal Q b]; exact Finset.sum_eq_zero fun y _ => hb y
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra hno; push Not at hno; exact hb0 (funext hno)
  obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
    by_contra hno; push Not at hno
    have : ∑ i', b i' = b i := by
      rw [Finset.sum_eq_single i (fun i' _ h => absurd (hno i').symm h) (by simp)]
    exact hi (this ▸ hsum)
  refine ⟨j, fun R hR => ?_⟩
  have hRb : Rᵀ *ᵥ b = 0 := by
    have h1 := (infoM_quad_zero hℓ hQ (vertex j)).mpr hb
    rw [← hR, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h1
    exact dotProduct_self_eq_zero.mp h1
  -- zero-sum completion of nonnegative rare directions
  let ext : (Fin k → ℝ) → Fin k → ℝ := fun f x => if x = j then -∑ x' ∈ Finset.univ.erase j, f x' else f x
  have hext_sum : ∀ f, ∑ x, ext f x = 0 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have : ∑ x ∈ Finset.univ.erase j, ext f x = ∑ x ∈ Finset.univ.erase j, f x :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [this]; simp [ext]
  have mk : ∀ f : Fin k → ℝ, (∀ x, 0 ≤ f x) →
      ∑ x, ext f x = 0 ∧ ∀ x ∈ zeroSet (vertex j).pmf, 0 ≤ ext f x := fun f hf =>
    ⟨hext_sum f, fun x hx => by
      have : x ≠ j := mem_zeroSet_vertex.mp hx
      simp only [ext, if_neg this]; exact hf x⟩
  have key : ∀ L : ℝ, 0 < L → ENNReal.ofReal (L * |b i| * Real.log 2 / 2) ≤ coneV R (vertex j).pmf := by
    intro L hL
    let fp : Fin k → ℝ := fun x => max (L * b x) 0
    let fm : Fin k → ℝ := fun x => max (-(L * b x)) 0
    have hdiff : ext fp - ext fm = L • b := by
      funext x
      have h0 : ∀ x, fp x - fm x = L * b x := fun x => by
        simp only [fp, fm]; rcases le_total 0 (L * b x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      simp only [Pi.sub_apply, ext, Pi.smul_apply, smul_eq_mul]
      split_ifs with hx
      · subst hx
        have h1 : -∑ x' ∈ Finset.univ.erase x, fp x' - -∑ x' ∈ Finset.univ.erase x, fm x' =
            -∑ x' ∈ Finset.univ.erase x, L * b x' := by
          rw [← Finset.sum_congr rfl fun x' _ => h0 x', Finset.sum_sub_distrib]; ring
        rw [h1, ← Finset.mul_sum]
        have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ x)
        rw [hsum] at h2
        have : ∑ x' ∈ Finset.univ.erase x, b x' = -b x := by linarith
        rw [this]; ring
      · exact h0 x
    let θp : TCone (vertex j).pmf := ⟨ext fp, mk fp fun x => le_max_right _ _⟩
    let θm : TCone (vertex j).pmf := ⟨ext fm, mk fm fun x => le_max_right _ _⟩
    have hsame : Rᵀ *ᵥ θp.1 = Rᵀ *ᵥ θm.1 := by
      rw [← sub_eq_zero, ← mulVec_sub]
      show Rᵀ *ᵥ (ext fp - ext fm) = 0
      rw [hdiff, mulVec_smul, hRb, smul_zero]
    have hiZ : i ∈ zeroSet (vertex j).pmf := mem_zeroSet_vertex.mpr hj
    have hH : ∀ (θ : TCone (vertex j).pmf) (z : zeroSet (vertex j).pmf), 0 ≤ θ.1 z :=
      fun θ z => θ.2.2 z z.2
    have hLb : 0 ≤ L * |b i| := by positivity
    rcases le_total 0 (b i) with h | h
    · refine mmx_ge_of_same_law (θ₀ := θm) (θ₁ := θp) hH (by rw [hsame]) ⟨i, hiZ⟩ ?_ hLb ?_
      · simp only [θm, ext, if_neg hj, fm]
        exact max_eq_right (by have := mul_nonneg hL.le h; linarith)
      · simp only [θp, ext, if_neg hj, fp]
        rw [abs_of_nonneg h]; exact max_eq_left (mul_nonneg hL.le h)
    · refine mmx_ge_of_same_law (θ₀ := θp) (θ₁ := θm) hH (by rw [hsame]) ⟨i, hiZ⟩ ?_ hLb ?_
      · simp only [θp, ext, if_neg hj, fp]
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hL.le h)
      · simp only [θm, ext, if_neg hj, fm]
        rw [abs_of_nonpos h, mul_neg]
        exact max_eq_left (by have := mul_nonpos_of_nonneg_of_nonpos hL.le h; linarith)
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hbi : 0 < |b i| := abs_pos.mpr hi
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℝ := (r + 1) * 2 / (|b i| * Real.log 2)
  have hL : 0 < L := by positivity
  refine le_trans ?_ (key L hL)
  have e : L * |b i| * Real.log 2 / 2 = r + 1 := by simp only [L]; field_simp
  rw [e, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Converse half of Theorem 1 for varying designs.** -/
theorem Cgauss_le_liminf (hℓ : ∀ y x, 0 < ℓ y x) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {as : ℕ → α → ℝ} {Qs : ℕ → DMC (Fin k) α} (hQs : ∀ j, PatChan ℓ (as j) (Qs j))
    (hQ : PatChan ℓ a Q) (has : ∀ y, Tendsto (fun j => as j y) atTop (𝓝 (a y))) :
    Cgauss Q ≤ liminf (fun j => ENNReal.ofReal (Real.sqrt (N j)) * minimaxRisk (Qs j) (N j)) atTop := by
  by_cases hid : Identifying Q
  · rw [Cgauss, if_pos hid]
    refine iSup_le fun p₀ => iSup_le fun _ => ?_
    have hM := infoM_posDef hℓ hQ hid p₀
    obtain ⟨R, hR⟩ := exists_root_psd hM.posSemidef
    obtain ⟨j₀, hj₀⟩ := exists_not_mem_zeroSet p₀
    exact (gaussV_le_coneV hM hR (infoM_mulVec_self hℓ hQ p₀) hj₀).trans
      (lower_mmx hℓ hN hQs hQ has p₀ hR)
  · obtain ⟨j, hj⟩ := coneV_eq_top hℓ hQ hid
    obtain ⟨R, hR⟩ := exists_root_psd (infoM_posSemidef hℓ hQ (vertex j))
    have h1 := lower_mmx hℓ hN hQs hQ has (vertex j) hR
    have h2 : coneV R (vertex j).pmf = ⊤ := hj R hR
    rw [coneV] at h2
    rw [h2, top_le_iff] at h1
    rw [h1]; exact le_top

end Pattern
end InfoTheory.PaperProofs.LdpMinimaxKlSharp
