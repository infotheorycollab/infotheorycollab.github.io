import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SymDominance
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SymmetricGeometry

/-!
# Theorem 4(3)-(4): the four-symbol reduction and failure of general vertex dominance
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-! ### Inverse diagonals -/

/-- Cauchy-Schwarz for a positive definite form: `x_i² ≤ (xᵀ M x) (M⁻¹)_{ii}`. -/
lemma sq_le_quad_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ (x ⬝ᵥ M *ᵥ x) * M⁻¹ i i := by
  have hm : 0 < M⁻¹ i i := hM.inv.diag_pos
  set m := M⁻¹ i i
  let e : ι → ℝ := Pi.single i 1
  let y : ι → ℝ := M⁻¹ *ᵥ e
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hMy : M *ᵥ y = e := by simp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hyi : y i = m := by simp [y, e, m]
  have hsymm : Mᵀ = M := by have := hM.isHermitian.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hyMx : y ⬝ᵥ M *ᵥ x = x i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hMy]; simp [e]
  have hxMy : x ⬝ᵥ M *ᵥ y = x i := by rw [hMy]; simp [e]
  have hyMy : y ⬝ᵥ M *ᵥ y = m := by rw [hMy]; simp [e, hyi]
  have h := hM.posSemidef.dotProduct_mulVec_nonneg (x - (x i / m) • y)
  rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hyMx, hxMy, hyMy] at h
  simp only [smul_eq_mul] at h
  have h2 : x ⬝ᵥ M *ᵥ x - x i / m * x i - (x i / m * x i - x i / m * (x i / m * m)) =
      x ⬝ᵥ M *ᵥ x - x i ^ 2 / m := by field_simp; ring
  rw [h2, sub_nonneg, div_le_iff₀ hm] at h
  exact h

/-- Optimal inverse-variance weighting of two layers. -/
lemma inv_diag_mix_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M₁ M₂ M : Matrix ι ι ℝ} (h₁ : M₁.PosDef)
    (h₂ : M₂.PosDef) (hM : M.PosDef) {t γ₁ γ₂ : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hMe : M = (1 - t) • M₁ + t • M₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (i : ι) (h1 : M₁⁻¹ i i ≤ 1 / γ₁) (h2 : M₂⁻¹ i i ≤ 1 / γ₂) :
    M⁻¹ i i ≤ 1 / ((1 - t) * γ₁ + t * γ₂) := by
  have hm : 0 < M⁻¹ i i := hM.inv.diag_pos
  set m := M⁻¹ i i
  let e : ι → ℝ := Pi.single i 1
  let y : ι → ℝ := M⁻¹ *ᵥ e
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hMy : M *ᵥ y = e := by simp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hyi : y i = m := by simp [y, e, m]
  have hyMy : y ⬝ᵥ M *ᵥ y = m := by rw [hMy]; simp [e, hyi]
  have key : ∀ {N : Matrix ι ι ℝ} {γ : ℝ}, N.PosDef → 0 < γ → N⁻¹ i i ≤ 1 / γ → γ * m ^ 2 ≤ y ⬝ᵥ N *ᵥ y := by
    intro N γ hN hγ hle
    have h3 := sq_le_quad_mul_inv hN y i
    rw [hyi] at h3
    have h4 : 0 ≤ y ⬝ᵥ N *ᵥ y := by simpa using hN.posSemidef.dotProduct_mulVec_nonneg y
    have h5 := h3.trans (mul_le_mul_of_nonneg_left hle h4)
    rw [mul_one_div, le_div_iff₀ hγ] at h5
    linarith
  have k1 := mul_le_mul_of_nonneg_left (key h₁ hγ₁ h1) (sub_nonneg.mpr ht.2)
  have k2 := mul_le_mul_of_nonneg_left (key h₂ hγ₂ h2) ht.1
  have h6 : (1 - t) * (y ⬝ᵥ M₁ *ᵥ y) + t * (y ⬝ᵥ M₂ *ᵥ y) = m := by
    rw [← hyMy, hMe, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hγ : 0 < (1 - t) * γ₁ + t * γ₂ := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; linarith
    · have := mul_pos h hγ₂; have := mul_nonneg (sub_nonneg.mpr ht.2) hγ₁.le; linarith
  rw [le_div_iff₀ hγ]
  have h7 : ((1 - t) * γ₁ + t * γ₂) * m * m ≤ 1 * m := by nlinarith
  linarith [le_of_mul_le_mul_right h7 hm]

lemma identifying_of_unbiased {k : ℕ} {α : Type*} [Fintype α] {Q : DMC (Fin k) α} (g : Fin k → α → ℝ)
    (hg : ∀ i i', ∑ y, Q.trans i' y * g i y = if i' = i then 1 else 0) : Identifying Q := by
  rw [identifying_iff]
  intro b hb
  funext i
  have h1 : ∑ y, outputMarginal Q b y * g i y = b i := by
    simp only [outputMarginal, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ x, ∑ y, b x * Q.trans x y * g i y = b x * if x = i then 1 else 0 := by
      intro x; rw [← hg i x, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    simp [this]
  rw [← h1]; exact Finset.sum_eq_zero fun y _ => by rw [hb, zero_mul]

/-! ### The second layer for four symbols -/

lemma sum_layer2 (hE : 1 < E) (f : Finset (Fin 4) → ℝ) :
    ∑ S : Finset (Fin 4), layerW 4 2 E S * f S =
      1 / (3 * (E + 1)) * (f {0, 1} + f {0, 2} + f {0, 3} + f {1, 2} + f {1, 3} + f {2, 3}) := by
  have hc : ∀ S : Finset (Fin 4), S.card = 2 → layerW 4 2 E S = 1 / (3 * (E + 1)) := by
    intro S hS
    rw [layerW, if_pos hS]
    have h : (Nat.choose 4 2) = 6 := by decide
    rw [h]
    have : E + 1 ≠ 0 := by linarith
    have h2 : ((4:ℕ):ℝ) + (E - 1) * ((2:ℕ):ℝ) = 2 * (E + 1) := by push_cast; ring
    rw [h2]; push_cast; field_simp; norm_num
  have h1 : ∑ S : Finset (Fin 4), layerW 4 2 E S * f S =
      ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)), 1 / (3 * (E + 1)) * f S := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))))]
    · exact Finset.sum_congr rfl fun S hS => by rw [hc S (Finset.mem_powersetCard.mp hS).2]
    · intro S _ hS
      rw [layerW_off, zero_mul]
      intro h; exact hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [h1, ← Finset.mul_sum, h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- `Q₂` for four symbols. -/
noncomputable def layer2D (hE : 1 < E) : StairDesign 4 E := layerD (by norm_num) (by norm_num : 2 ≤ 4) hE

/-- Unbiased inclusion statistic of `Q₂`. -/
noncomputable def incl2 (E : ℝ) (i : Fin 4) (S : Finset (Fin 4)) : ℝ :=
  (3 * (E + 1) * (if i ∈ S then 1 else 0) - (E + 2)) / (2 * (E - 1))

lemma incl2_unbiased (hE : 1 < E) (i i' : Fin 4) :
    ∑ S, (stairCh hE (layer2D hE)).trans i' S * incl2 E i S = if i' = i then 1 else 0 := by
  have h1 : ∀ S, (stairCh hE (layer2D hE)).trans i' S * incl2 E i S =
      layerW 4 2 E S * (staircasePattern E S i' * incl2 E i S) := fun S => by
    show layerW 4 2 E S * staircasePattern E S i' * incl2 E i S = _; ring
  simp only [h1]
  rw [sum_layer2 hE]
  have hδ : E - 1 ≠ 0 := by linarith
  have hE1 : E + 1 ≠ 0 := by linarith
  fin_cases i <;> fin_cases i' <;> simp [staircasePattern, incl2] <;> field_simp <;>
    first | ring1 | (right; ring1) | (left; ring1)

lemma layer2_identifying (hE : 1 < E) : Identifying (stairCh hE (layer2D hE)) :=
  identifying_of_unbiased (incl2 E) (incl2_unbiased hE)

lemma layer2_diag_le (hE : 1 < E) (p : ProbDist (Fin 4)) (i : Fin 4) (hi : p.pmf i = 0) :
    (infoM (stairCh hE (layer2D hE)) p.pmf)⁻¹ i i ≤ 1 / k4_g2 E := by
  refine (infoM_inv_diag_le (stair_pos hE) (stair_pat hE _) (layer2_identifying hE) p i (incl2 E i)
    (incl2_unbiased hE i)).trans (le_of_eq ?_)
  have h1 : ∀ S, outputMarginal (stairCh hE (layer2D hE)) p.pmf S * incl2 E i S ^ 2 =
      layerW 4 2 E S * (lp (fun S i => staircasePattern E S i) p.pmf S * incl2 E i S ^ 2) := by
    intro S; rw [(stair_pat hE _).marg]; show layerW 4 2 E S * _ * _ = _; ring
  simp only [h1]
  rw [sum_layer2 hE]
  have hs := p.sum_one
  rw [Fin.sum_univ_four] at hs
  have hδ : E - 1 ≠ 0 := by linarith
  have hE1 : E + 1 ≠ 0 := by linarith
  have hE2 : E + 2 ≠ 0 := by linarith
  have hE3 : 2 * E + 1 ≠ 0 := by linarith
  unfold k4_g2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;>
    simp [lp, Fin.sum_univ_four, staircasePattern, incl2] <;> rw [hi] at hs ⊢ <;> field_simp <;>
    first
      | (have h3 : p.pmf 3 = 1 - p.pmf 1 - p.pmf 2 := by linarith
         rw [h3]; ring1)
      | (have h3 : p.pmf 3 = 1 - p.pmf 0 - p.pmf 2 := by linarith
         rw [h3]; ring1)
      | (have h3 : p.pmf 3 = 1 - p.pmf 0 - p.pmf 1 := by linarith
         rw [h3]; ring1)
      | (have h3 : p.pmf 2 = 1 - p.pmf 0 - p.pmf 1 := by linarith
         rw [h3]; ring1)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
