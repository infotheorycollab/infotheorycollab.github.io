import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SsLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TernaryAndVertex

/-!
# The vertex precision identity and the exact value of `C(Q₁)` (Lemma 3)
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

lemma lp_vertex {k : ℕ} {α : Type*} (ℓ : α → Fin k → ℝ) (j : Fin k) (y : α) :
    lp ℓ (vertex j).pmf y = ℓ y j := by
  simp [lp, vertex]

/-- The Schur complement of `M(e_j, Q_μ)` at the vertex `e_j` is `I_j(μ) = a A_j(μ)`. -/
lemma infoM_vertex_sub_one (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (j : Fin (d + 1))
    (r c : Fin d) :
    infoM (stairCh hE μ) (vertex j).pmf (j.succAbove r) (j.succAbove c) - 1 =
      (scaleFactor (d + 1) E • vertexPrecision d E μ.1 j) r c := by
  have hN : E + (d : ℝ) ≠ 0 := by positivity
  rw [infoM_pat (stair_pos hE) (stair_pat hE μ)]
  simp only [lp_vertex, Matrix.smul_apply, vertexPrecision, Matrix.of_apply, smul_eq_mul, scaleFactor]
  have h1 : (E - 1) ^ 2 / (E + (((d + 1 : ℕ) : ℝ) - 1)) *
      ((E + (d : ℝ)) * ∑ S : Finset (Fin (d + 1)),
        μ.1 S * vertexContrast j S r * vertexContrast j S c / staircasePattern E S j) =
      ∑ S : Finset (Fin (d + 1)), (E - 1) ^ 2 *
        (μ.1 S * vertexContrast j S r * vertexContrast j S c / staircasePattern E S j) := by
    rw [← Finset.mul_sum]; push_cast; rw [add_sub_cancel_right]; field_simp
  rw [h1]
  have e : ∀ S, (E - 1) ^ 2 * (μ.1 S * vertexContrast j S r * vertexContrast j S c / staircasePattern E S j) =
      μ.1 S * (staircasePattern E S (j.succAbove r) * staircasePattern E S (j.succAbove c) /
        staircasePattern E S j) - μ.1 S * staircasePattern E S (j.succAbove r) -
        μ.1 S * staircasePattern E S (j.succAbove c) + μ.1 S * staircasePattern E S j := by
    intro S
    have hw := (stair_pos hE S j).ne'
    have hr : (E - 1) * vertexContrast j S r = staircasePattern E S (j.succAbove r) - staircasePattern E S j := by
      rw [staircasePattern_eq_one_add, staircasePattern_eq_one_add, vertexContrast]; ring
    have hc : (E - 1) * vertexContrast j S c = staircasePattern E S (j.succAbove c) - staircasePattern E S j := by
      rw [staircasePattern_eq_one_add, staircasePattern_eq_one_add, vertexContrast]; ring
    calc _ = μ.1 S * ((E - 1) * vertexContrast j S r) * ((E - 1) * vertexContrast j S c) / staircasePattern E S j := by ring
      _ = _ := by rw [hr, hc]; field_simp; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.2.2, μ.2.2, μ.2.2]
  ring

/-- The rare coordinates at the vertex `e_j` in the paper's order. -/
def rareEquiv (j : Fin (d + 1)) : Fin d ≃ zeroSet (vertex j).pmf :=
  (finSuccAboveEquiv j).trans (Equiv.subtypeEquivRight fun _ => mem_zeroSet_vertex.symm)

@[simp] lemma rareEquiv_coe (j : Fin (d + 1)) (r : Fin d) : ((rareEquiv j r : zeroSet _) : Fin (d + 1)) = j.succAbove r := rfl

/-- `C_{[k]∖{j}}(e_j, Q_μ) = (a A_j(μ))⁻¹`. -/
theorem covZ_vertex_mul (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E)
    (hid : Identifying (stairCh hE μ)) (j : Fin (d + 1)) :
    (covZ (stairCh hE μ) (vertex j).pmf (zeroSet (vertex j).pmf)).submatrix (rareEquiv j) (rareEquiv j) *
      (scaleFactor (d + 1) E • vertexPrecision d E μ.1 j) = 1 := by
  have hM := infoM_posDef (stair_pos hE) (stair_pat hE μ) hid (vertex j)
  set M := infoM (stairCh hE μ) (vertex j).pmf
  have hPM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hMj : ∀ i, M i j = 1 := by
    intro i
    have h1 := congrFun (infoM_mulVec_self (stair_pos hE) (stair_pat hE μ) (vertex j)) i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at h1
    · have hv : (vertex j).pmf j = 1 := by simp [vertex]
      rw [hv, mul_one] at h1; exact h1
    · intro b _ hb; simp [vertex, hb]
    · simp
  have hMj' : ∀ i, M j i = 1 := fun i => by
    have := (infoM_isHermitian (stairCh hE μ) (vertex j).pmf).apply i j
    rw [star_trivial] at this
    rw [← hMj i]; exact this
  ext r c
  rw [Matrix.mul_apply]
  have h1 : ∑ l, M⁻¹ (j.succAbove r) l * M l (j.succAbove c) = if r = c then 1 else 0 := by
    rw [← Matrix.mul_apply, hPM, Matrix.one_apply]
    simp [Fin.succAbove_right_inj]
  have h2 : ∑ l, M⁻¹ (j.succAbove r) l * M l j = 0 := by
    rw [← Matrix.mul_apply, hPM, Matrix.one_apply, if_neg (Fin.succAbove_ne j r)]
  rw [Fin.sum_univ_succAbove _ j] at h1 h2
  rw [hMj'] at h1 h2
  rw [Matrix.one_apply, ← h1]
  simp only [hMj] at h2
  have h3 : ∀ l : Fin d, (covZ (stairCh hE μ) (vertex j).pmf (zeroSet (vertex j).pmf)).submatrix
      (rareEquiv j) (rareEquiv j) r l * (scaleFactor (d + 1) E • vertexPrecision d E μ.1 j) l c =
      M⁻¹ (j.succAbove r) (j.succAbove l) * M (j.succAbove l) (j.succAbove c) -
        M⁻¹ (j.succAbove r) (j.succAbove l) * 1 := by
    intro l
    rw [← infoM_vertex_sub_one hd hE μ j l c]
    show M⁻¹ (j.succAbove r) (j.succAbove l) * _ = _
    ring
  simp only [h3]
  rw [Finset.sum_sub_distrib]
  linarith

theorem vertexPrecision_posDef (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E)
    (hid : Identifying (stairCh hE μ)) (j : Fin (d + 1)) : (vertexPrecision d E μ.1 j).PosDef := by
  have h1 := covZ_vertex_mul hd hE μ hid j
  have h2 := (covZ_posDef (stair_pos hE) (stair_pat hE μ) hid (vertex j) (zeroSet (vertex j).pmf)).submatrix
    (rareEquiv j).injective
  have ha : 0 < scaleFactor (d + 1) E := scaleFactor_pos (by omega) hE
  have h3 : (scaleFactor (d + 1) E • vertexPrecision d E μ.1 j).PosDef := by
    rw [← Matrix.inv_eq_right_inv h1]; exact h2.inv
  have h4 := h3.smul (inv_pos.mpr ha)
  rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h4

/-- Boundary Gaussian risk at the vertex `e_j`: `V(C_{[k]∖j}(e_j)) = a^{-1/2} g_d(A_j(μ))`. -/
theorem gaussV_vertex (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E)
    (hid : Identifying (stairCh hE μ)) (j : Fin (d + 1)) :
    gaussV (covZ (stairCh hE μ) (vertex j).pmf (zeroSet (vertex j).pmf)) =
      ENNReal.ofReal ((Real.sqrt (scaleFactor (d + 1) E))⁻¹ * gR (vertexPrecision d E μ.1 j)) := by
  have hS := covZ_posDef (stair_pos hE) (stair_pat hE μ) hid (vertex j) (zeroSet (vertex j).pmf)
  have ha : 0 < scaleFactor (d + 1) E := scaleFactor_pos (by omega) hE
  have hA := vertexPrecision_posDef hd hE μ hid j
  rw [← gaussV_submatrix hS.posSemidef (rareEquiv j),
    ← Matrix.inv_eq_left_inv (covZ_vertex_mul hd hE μ hid j), ← ofReal_VR (hA.smul ha).inv]
  congr 1
  exact gR_scale hA ha

/-- **Vertex lower bound** `C(μ) ≥ a^{-1/2} g_d(A_j(μ))`. -/
theorem CU_ge_vertex (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (j : Fin (d + 1))
    (hid : Identifying (stairCh hE μ)) :
    ENNReal.ofReal ((Real.sqrt (scaleFactor (d + 1) E))⁻¹ * gR (vertexPrecision d E μ.1 j)) ≤ CU hE μ := by
  rw [← gaussV_vertex hd hE μ hid j]
  refine gaussV_le_Cgauss hid (vertex j) rfl ⟨j.succAbove ⟨0, hd⟩, ?_⟩
  exact mem_zeroSet_vertex.mpr (Fin.succAbove_ne _ _)

lemma CU_of_not_identifying {k : ℕ} (hE : 1 < E) {μ : StairDesign k E} (h : ¬ Identifying (stairCh hE μ)) :
    CU hE μ = ⊤ := by unfold CU Cgauss; rw [if_neg h]

/-- `C(μ) > 0` on `𝒰`. -/
theorem CU_pos (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) : 0 < CU hE μ := by
  by_cases hid : Identifying (stairCh hE μ)
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ?_) (CU_ge_vertex hd hE μ 0 hid)
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (scaleFactor_pos (by omega) hE)))
      (gaussModel.g_pos hd (vertexPrecision_posDef hd hE μ hid 0))
  · rw [CU_of_not_identifying hE hid]; exact ENNReal.zero_lt_top

/-- The efficient variance of a coordinate is at most the variance of any unbiased linear statistic. -/
theorem infoM_inv_diag_le {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ} {a : α → ℝ}
    {Q : DMC (Fin k) α} (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (i : Fin k) (g : α → ℝ)
    (hg : ∀ i', ∑ y, Q.trans i' y * g y = if i' = i then 1 else 0) :
    (infoM Q p.pmf)⁻¹ i i ≤ ∑ y, outputMarginal Q p.pmf y * g y ^ 2 := by
  have h1 := effW_cov hℓ hQ hid p i i
  have h2 : ∑ y, outputMarginal Q p.pmf y * (g y * effW Q ℓ p.pmf i y) = (infoM Q p.pmf)⁻¹ i i := by
    have e : ∀ y, outputMarginal Q p.pmf y * (g y * effW Q ℓ p.pmf i y) =
        ∑ i', (infoM Q p.pmf)⁻¹ i i' * (Q.trans i' y * g y) := by
      intro y
      have hl := (lp_pos hℓ p y).ne'
      rw [effW, Finset.mul_sum, Finset.mul_sum, hQ.marg]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hQ.eq]; field_simp
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hg]
    simp
  have h3 : 0 ≤ ∑ y, outputMarginal Q p.pmf y * (g y - effW Q ℓ p.pmf i y) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (marg_nonneg' Q p y) (sq_nonneg _)
  have h4 : ∑ y, outputMarginal Q p.pmf y * (g y - effW Q ℓ p.pmf i y) ^ 2 =
      ∑ y, outputMarginal Q p.pmf y * g y ^ 2 -
        2 * ∑ y, outputMarginal Q p.pmf y * (g y * effW Q ℓ p.pmf i y) +
        ∑ y, outputMarginal Q p.pmf y * (effW Q ℓ p.pmf i y * effW Q ℓ p.pmf i y) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h4, h2, h1] at h3
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
