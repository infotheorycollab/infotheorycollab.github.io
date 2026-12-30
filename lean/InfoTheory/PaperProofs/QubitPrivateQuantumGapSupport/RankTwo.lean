import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Purify

/-! The two-qubit extendibility criterion as a hypothesis, and rank-two operators. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

/-- Chen, Ji, Kribs, Lutkenhaus and Zeng, Phys. Rev. A 90, 032318 (2014), Theorem 1
(arXiv:1310.3530v2), sufficiency only: a two-qubit state with
`tr (J_B ^ 2) >= tr (J ^ 2) - 4 sqrt (det J)` has a symmetric extension on `B`. -/
def ChenCriterion : Prop := ∀ J : Filter.Joint, IsState J → 0 ≤ Filter.f J → Filter.Ext J

abbrev Qb := Filter.Qb
abbrev Joint := Filter.Joint

theorem piece_of_Ext {J : Joint} (h : Filter.Ext J) : Piece J 0 := by
  obtain ⟨Y, hY, h1, h2⟩ := h
  obtain ⟨K, hK⟩ := exists_factor hY
  have hent (i j) : ∑ g, K i g * conj (K j g) = Y i j := by
    rw [← hK]; simp [Matrix.mul_apply]
  refine piece_of_ext K (fun r e s f => ?_) (fun r e s f => ?_)
  · simp only [hent]
    exact congrFun (congrFun h1 (r,e)) (s,f)
  · simp only [hent]
    exact congrFun (congrFun h2 (r,e)) (s,f)

lemma piece_zero : Piece (0 : Joint) 0 := by
  refine piece_of_ext (G := Unit) 0 ?_ ?_ <;> intros <;> simp

/-- The operator `A Aᴴ` seen as shared with a two-dimensional purifying system. -/
def spread (M : Matrix (Qb × Qb) Qb ℂ) : Matrix (Qb × Qb) Qb ℂ :=
  Matrix.of fun i r => M (r,i.1) i.2

lemma spread_joint (M : Matrix (Qb × Qb) Qb ℂ) : jointR (spread M) = M * Mᴴ := by
  ext ⟨r,b⟩ ⟨s,c⟩
  simp [jointR, spread, Matrix.mul_apply]

lemma trace_sq_comp (Z : Matrix (Qb × Qb) Qb ℂ) :
    (jointR Z * jointR Z).trace = (trL (jointR (flipBC Z)) * trL (jointR (flipBC Z))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, jointR, trL, flipBC,
    Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Prod.swap_prod_mk, id_eq]
  ring

lemma flip_flip (Z : Matrix (Qb × Qb) Qb ℂ) : flipBC (flipBC Z) = Z := by
  ext ⟨a,b⟩ r; rfl

lemma f_ge (J : Joint) : ((trL J * trL J).trace - (J * J).trace).re ≤ Filter.f J := by
  unfold Filter.f
  have := Real.sqrt_nonneg J.det.re
  linarith

lemma jointR_flip_trace (Z : Matrix (Qb × Qb) Qb ℂ) :
    (jointR (flipBC Z)).trace = (jointR Z).trace := by
  simp only [Matrix.trace, Matrix.diag, jointR, flipBC, Matrix.of_apply, Matrix.submatrix_apply,
    Prod.swap_prod_mk, id_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- Rank-two dichotomy: the cost of a rank-two state is its positive coherent information. -/
theorem piece_rank_two (chen : ChenCriterion) (M : Matrix (Qb × Qb) Qb ℂ)
    (h : IsState (M * Mᴴ)) : Piece (M * Mᴴ) (max (conditional (M * Mᴴ)) 0) := by
  have hJ := spread_joint M
  set Z := spread M
  have h1 := trace_sq_comp Z
  have h2 := trace_sq_comp (flipBC Z)
  rw [flip_flip] at h2
  by_cases hc : 0 ≤ ((trL (jointR Z) * trL (jointR Z)).trace - (jointR Z * jointR Z).trace).re
  · refine (piece_of_Ext (chen _ h ?_)).mono (le_max_right _ _)
    rw [← hJ]; exact hc.trans (f_ge _)
  · have hs : IsState (jointR (flipBC Z)) :=
      ⟨jointR_pos _, by rw [jointR_flip_trace, hJ]; exact h.2⟩
    have hx : Filter.Ext (jointR (flipBC Z)) := by
      refine chen _ hs (le_trans ?_ (f_ge _))
      rw [h2, ← h1]
      have := (not_le.mp hc).le
      simp only [Complex.sub_re] at this ⊢
      linarith
    obtain ⟨Y, hY, y1, y2⟩ := hx
    obtain ⟨K, hK⟩ := exists_factor hY
    have hent (i j) : ∑ g, K i g * conj (K j g) = Y i j := by
      rw [← hK]; simp [Matrix.mul_apply]
    have hD : Degr Z := by
      refine degr_of_env_ext Z K (fun r e s f => ?_) (fun r e s f => ?_)
      · simp only [hent]; exact congrFun (congrFun y1 (r,e)) (s,f)
      · simp only [hent]; exact congrFun (congrFun y2 (r,e)) (s,f)
    -- insert a trivial flag register
    let Z' : Matrix ((Qb × Unit) × Qb) Qb ℂ := Matrix.of fun i r => Z (i.1.1,i.2) r
    have hZ' : Z' = ((basisMap (fun b : Qb => (b,()))) ⊗ₖ (1 : Op Qb)) * Z := by
      ext ⟨⟨b,u⟩,e⟩ r
      simp [Z', basisMap, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, ite_and]
    have hinj : Function.Injective (fun b : Qb => (b,())) := fun a b h => congrArg Prod.fst h
    refine .mk (F := Unit) (E := Qb) Z' ?_ ?_ ?_
    · obtain ⟨G, _, _, D, hD⟩ := hD
      refine ⟨G, inferInstance, inferInstance,
        relabel D (Equiv.prodPUnit Qb) (Equiv.refl _) (Equiv.refl _), fun σ => ?_⟩
      rw [relabel_out]
      have e1 : trL (Z' * σ * Z'ᴴ) = trL (Z * σ * Zᴴ) := by
        ext e f
        simp only [trL, Matrix.of_apply, quad, Fintype.sum_prod_type, Z']
        simp
      rw [e1, ← hD]
      rfl
    · rw [← hJ]
      ext ⟨r,b⟩ ⟨s,c⟩
      simp [jointR, dropF, Z', Fintype.sum_prod_type]
    · rw [hZ', coh_local _ (basisMap_iso hinj) (by simp), coh_jointR, hJ]
      exact le_max_left _ _

/-- The hypothesis is not vacuous: the maximally mixed state satisfies both sides. -/
theorem chen_instance : IsState Filter.white ∧ 0 ≤ Filter.f Filter.white ∧
    Filter.Ext Filter.white := by
  refine ⟨⟨Filter.white_pos.posSemidef, Filter.white_trace⟩, Filter.white_f.le,
    ((8:ℂ)⁻¹ • (1 : Filter.Triple)), ?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (by
      rw [show (8:ℂ)⁻¹ = (((8:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by norm_num))
  · ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = c <;> by_cases k : b = d <;>
      simp [trR, Filter.white, Matrix.one_apply, h, k] <;> norm_num
  · ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = c <;> by_cases k : b = d <;>
      simp [trR, Filter.white, Filter.exchange, Filter.flip, Matrix.one_apply, h, k] <;> norm_num

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
