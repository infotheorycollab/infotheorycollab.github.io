import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FaceReduction

/-!
# Vertex Fisher information of general channels and permutation-invariant vertex precisions
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- Vertex Fisher information `I_j(Q)` in the rare coordinates `(p_i)_{i ≠ j}`, with
`p_j = 1 - Σ_{i≠j} p_i`: the Schur complement of `M(e_j, Q)` on the rare block. -/
noncomputable def vertexFisher {α : Type*} [Fintype α] (Q : DMC (Fin (d + 1)) α) (j : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r c => infoM Q (vertex j).pmf (j.succAbove r) (j.succAbove c) - 1

lemma vertexFisher_stair (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (j : Fin (d + 1)) :
    vertexFisher (stairCh hE μ) j = scaleFactor (d + 1) E • vertexPrecision d E μ.1 j := by
  ext r c; exact infoM_vertex_sub_one hd hE μ j r c

/-- Tangent vector with rare coordinates `x`. -/
def tangentOf (j : Fin (d + 1)) (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  j.insertNth (-∑ r, x r) x

lemma sum_tangentOf (j : Fin (d + 1)) (x : Fin d → ℝ) : ∑ i, tangentOf j x i = 0 := by
  rw [Fin.sum_univ_succAbove _ j]; simp [tangentOf]

section General
variable {α : Type*} [Fintype α] {ℓ : α → Fin (d + 1) → ℝ} {a : α → ℝ} {Q : DMC (Fin (d + 1)) α}

lemma infoM_vertex_col (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (j i : Fin (d + 1)) :
    infoM Q (vertex j).pmf i j = 1 := by
  have h1 := congrFun (infoM_mulVec_self hℓ hQ (vertex j)) i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at h1
  · have hv : (vertex j).pmf j = 1 := by simp [vertex]
    rw [hv, mul_one] at h1; exact h1
  · intro b _ hb; simp [vertex, hb]
  · simp

lemma infoM_vertex_row (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (j i : Fin (d + 1)) :
    infoM Q (vertex j).pmf j i = 1 := by
  have := (infoM_isHermitian Q (vertex j).pmf).apply i j
  rw [star_trivial] at this
  rw [← infoM_vertex_col hℓ hQ j i]; exact this

/-- The rare-coordinate form of the Fisher information on tangent vectors. -/
theorem vertexFisher_quad (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (j : Fin (d + 1)) (x : Fin d → ℝ) :
    x ⬝ᵥ vertexFisher Q j *ᵥ x = tangentOf j x ⬝ᵥ infoM Q (vertex j).pmf *ᵥ tangentOf j x := by
  have h1 : ∀ i, (infoM Q (vertex j).pmf *ᵥ tangentOf j x) i =
      -∑ r, x r + ∑ c, infoM Q (vertex j).pmf i (j.succAbove c) * x c := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ j, infoM_vertex_col hℓ hQ]
    simp [tangentOf]
  rw [dotProduct, dotProduct, Fin.sum_univ_succAbove _ j]
  simp only [h1, infoM_vertex_row hℓ hQ, one_mul, neg_add_cancel, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 : tangentOf j x (j.succAbove r) = x r := by simp [tangentOf]
  rw [h2]
  congr 1
  simp only [Matrix.mulVec, dotProduct, vertexFisher, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib]; ring

lemma fisherQuadForm_eq (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (p : ProbDist (Fin (d + 1)))
    (h : Fin (d + 1) → ℝ) : fisherQuadForm Q p.pmf h = h ⬝ᵥ infoM Q p.pmf *ᵥ h := by
  have e : h ⬝ᵥ infoM Q p.pmf *ᵥ h = ∑ y, outputMarginal Q h y ^ 2 / outputMarginal Q p.pmf y := by
    simp only [dotProduct, Matrix.mulVec, infoM, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ y, outputMarginal Q h y ^ 2 / outputMarginal Q p.pmf y =
        ∑ i, ∑ i', h i * (Q.trans i y * Q.trans i' y / outputMarginal Q p.pmf y * h i') := by
      intro y
      generalize outputMarginal Q p.pmf y = D
      rw [sq, outputMarginal, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i' _ => by ring
    simp only [h1]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e, fisherQuadForm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h0
  · rw [h0, div_zero]
  · rfl

lemma vertexFisher_isHermitian (j : Fin (d + 1)) : (vertexFisher Q j).IsHermitian := by
  ext r c
  have := (infoM_isHermitian Q (vertex j).pmf).apply (j.succAbove r) (j.succAbove c)
  simp only [star_trivial] at this
  simp only [Matrix.conjTranspose_apply, vertexFisher, star_trivial, this]

/-- `C_{[k]∖{j}}(e_j, Q) = I_j(Q)⁻¹`. -/
theorem covZ_vertex_mul_gen (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q) (j : Fin (d + 1)) :
    (covZ Q (vertex j).pmf (zeroSet (vertex j).pmf)).submatrix (rareEquiv j) (rareEquiv j) *
      vertexFisher Q j = 1 := by
  have hM := infoM_posDef hℓ hQ hid (vertex j)
  set M := infoM Q (vertex j).pmf with hMdef
  have hPM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hMj : ∀ i, M i j = 1 := infoM_vertex_col hℓ hQ j
  have hMj' : ∀ i, M j i = 1 := infoM_vertex_row hℓ hQ j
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
  have h3 : ∀ l : Fin d, (covZ Q (vertex j).pmf (zeroSet (vertex j).pmf)).submatrix
      (rareEquiv j) (rareEquiv j) r l * vertexFisher Q j l c =
      M⁻¹ (j.succAbove r) (j.succAbove l) * M (j.succAbove l) (j.succAbove c) -
        M⁻¹ (j.succAbove r) (j.succAbove l) * 1 := by
    intro l
    show M⁻¹ (j.succAbove r) (j.succAbove l) * (M (j.succAbove l) (j.succAbove c) - 1) = _
    ring
  simp only [h3]
  rw [Finset.sum_sub_distrib]
  linarith

theorem vertexFisher_posDef (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (j : Fin (d + 1)) : (vertexFisher Q j).PosDef := by
  have h2 := (covZ_posDef hℓ hQ hid (vertex j) (zeroSet (vertex j).pmf)).submatrix (rareEquiv j).injective
  rw [← Matrix.inv_eq_right_inv (covZ_vertex_mul_gen hℓ hQ hid j)]; exact h2.inv

theorem gaussV_vertex_gen (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q) (j : Fin (d + 1)) :
    gaussV (covZ Q (vertex j).pmf (zeroSet (vertex j).pmf)) = ENNReal.ofReal (gR (vertexFisher Q j)) := by
  have hS := covZ_posDef hℓ hQ hid (vertex j) (zeroSet (vertex j).pmf)
  rw [← gaussV_submatrix hS.posSemidef (rareEquiv j),
    ← Matrix.inv_eq_left_inv (covZ_vertex_mul_gen hℓ hQ hid j),
    ← ofReal_VR (vertexFisher_posDef hℓ hQ hid j).inv]
  rfl

end General

open Classical in
/-- Vertex maximum `C_v(Q) = max_j V(C_{[k]∖{j}}(e_j, Q))`, with value `∞` for nonidentifying `Q`. -/
noncomputable def Cvert {k : ℕ} {α : Type*} [Fintype α] (Q : DMC (Fin k) α) : ℝ≥0∞ :=
  if Identifying Q then ⨆ j, gaussV (covZ Q (vertex j).pmf (zeroSet (vertex j).pmf)) else ⊤

lemma Cvert_le_Cgauss {k : ℕ} (hk : 2 ≤ k) {α : Type*} [Fintype α] (Q : DMC (Fin k) α) : Cvert Q ≤ Cgauss Q := by
  unfold Cvert
  split_ifs with hid
  · refine iSup_le fun j => gaussV_le_Cgauss hid (vertex j) rfl ?_
    obtain ⟨i, hi⟩ : ∃ i, i ≠ j := by
      haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
      exact exists_ne j
    exact ⟨i, mem_zeroSet_vertex.mpr hi⟩
  · unfold Cgauss; rw [if_neg hid]

/-! ### Permutation-invariant precision matrices -/

/-- The permutation of `Fin (d+1)` that fixes `j` and acts by `π` on the rare coordinates. -/
def liftPerm (j : Fin (d + 1)) (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) :=
  (finSuccEquiv' j).trans ((Equiv.optionCongr π).trans (finSuccEquiv' j).symm)

lemma liftPerm_self (j : Fin (d + 1)) (π : Equiv.Perm (Fin d)) : liftPerm j π j = j := by
  simp [liftPerm]

lemma liftPerm_succAbove (j : Fin (d + 1)) (π : Equiv.Perm (Fin d)) (r : Fin d) :
    liftPerm j π (j.succAbove r) = j.succAbove (π r) := by
  simp [liftPerm]

lemma vertexPrecision_perm {μ : Finset (Fin (d + 1)) → ℝ} (hsym : SymWeights μ) (j : Fin (d + 1))
    (π : Equiv.Perm (Fin d)) (r c : Fin d) :
    vertexPrecision d E μ j (π r) (π c) = vertexPrecision d E μ j r c := by
  simp only [vertexPrecision, Matrix.of_apply]
  congr 1
  rw [← sum_map_perm (liftPerm j π)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 := pattern_map (E := E) (liftPerm j π) S j
  rw [liftPerm_self] at h1
  have h2 : j ∈ S.map (liftPerm j π).toEmbedding ↔ j ∈ S := by
    have h0 : (liftPerm j π).symm j = j := by rw [Equiv.symm_apply_eq, liftPerm_self]
    rw [Finset.mem_map_equiv, h0]
  have h3 : ∀ r, vertexContrast j (S.map (liftPerm j π).toEmbedding) (π r) = vertexContrast j S r := by
    intro r
    have h4 : j.succAbove (π r) ∈ S.map (liftPerm j π).toEmbedding ↔ j.succAbove r ∈ S := by
      rw [← liftPerm_succAbove j π r]; simp
    simp only [vertexContrast, h2, h4]
  rw [hsym, h1, h3, h3]

/-- A permutation-invariant matrix is `x ↦ α (|x|² - X²/d) + (tot/d²) X²` with `X = Σ x_r`. -/
theorem perm_invariant_quad (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ (π : Equiv.Perm (Fin d)) r c, A (π r) (π c) = A r c) (x : Fin d → ℝ) :
    x ⬝ᵥ A *ᵥ x = (A.trace - (∑ r, ∑ c, A r c) / d) / (d - 1) * (∑ r, x r ^ 2 - (∑ r, x r) ^ 2 / d) +
      (∑ r, ∑ c, A r c) / d ^ 2 * (∑ r, x r) ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let r₀ : Fin d := ⟨0, by omega⟩
  let r₁ : Fin d := ⟨1, by omega⟩
  have h01 : r₀ ≠ r₁ := by simp [r₀, r₁]
  set u := A r₀ r₀
  set v := A r₀ r₁
  have hdiag : ∀ r, A r r = u := fun r => by
    have := hA (Equiv.swap r₀ r) r₀ r₀
    rwa [Equiv.swap_apply_left] at this
  have hoff : ∀ r c, r ≠ c → A r c = v := by
    intro r c hrc
    -- first move `r₀` to `r`, then the image of `r₁` to `c`
    have h1 := hA (Equiv.swap r₀ r) r₀ r₁
    rw [Equiv.swap_apply_left] at h1
    set c₁ := Equiv.swap r₀ r r₁
    have hc₁ : c₁ ≠ r := by
      intro h
      have h2 : Equiv.swap r₀ r r₁ = Equiv.swap r₀ r r₀ := by rw [Equiv.swap_apply_left]; exact h
      exact h01 ((Equiv.swap r₀ r).injective h2).symm
    have h2 := hA (Equiv.swap c₁ c) r c₁
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc₁.symm hrc] at h2
    rw [h2, h1]
  have hent : ∀ r c, A r c = v + if r = c then u - v else 0 := by
    intro r c
    split_ifs with h
    · subst h; rw [hdiag]; ring
    · rw [hoff r c h, add_zero]
  have htr : A.trace = d * u := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag]; simp
  have htot : ∑ r, ∑ c, A r c = d ^ 2 * v + d * (u - v) := by
    simp only [hent, Finset.sum_add_distrib]; simp; ring
  have hquad : x ⬝ᵥ A *ᵥ x = v * (∑ r, x r) ^ 2 + (u - v) * ∑ r, x r ^ 2 := by
    have h1 : ∀ r, (A *ᵥ x) r = v * ∑ c, x c + (u - v) * x r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hent, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; simp
    simp only [dotProduct, h1, mul_add, Finset.sum_add_distrib]
    have h2 : ∑ i, x i * (v * ∑ c, x c) = v * (∑ r, x r) ^ 2 := by rw [← Finset.sum_mul]; ring
    have h3 : ∑ i, x i * ((u - v) * x i) = (u - v) * ∑ r, x r ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [h2, h3]
  rw [hquad, htr, htot]
  have h3 : (d:ℝ) - 1 ≠ 0 := by linarith
  have h4 : (d:ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- Total sum of the entries of `A_j(μ)`. -/
lemma vertexPrecision_total (μ : Finset (Fin (d + 1)) → ℝ) (j : Fin (d + 1)) :
    ∑ r, ∑ c, vertexPrecision d E μ j r c =
      ∑ S, (E + d) * μ S / staircasePattern E S j *
        (if j ∈ S then ((d + 1 : ℝ) - S.card) ^ 2 else (S.card : ℝ) ^ 2) := by
  classical
  have h0 : ∀ S : Finset (Fin (d + 1)), (∑ r, vertexContrast j S r) ^ 2 =
      if j ∈ S then ((d + 1 : ℝ) - S.card) ^ 2 else (S.card : ℝ) ^ 2 := by
    intro S
    have h1 : (S.card : ℝ) = (if j ∈ S then 1 else 0) + ∑ r : Fin d, if j.succAbove r ∈ S then (1:ℝ) else 0 := by
      have : (S.card : ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by simp
      rw [this, Fin.sum_univ_succAbove _ j]
    simp only [vertexContrast]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs with hj
    · rw [if_pos hj] at h1
      have h2 : ∑ r : Fin d, (if j.succAbove r ∈ S then (1:ℝ) else 0) = S.card - 1 := by linarith
      rw [h2]; ring
    · rw [if_neg hj, zero_add] at h1
      rw [← h1]; ring
  rw [vertexPrecision_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have h2 : ∀ r, ∑ c, ∑ S : Finset (Fin (d + 1)), (E + d) * μ S / staircasePattern E S j *
      (vertexContrast j S r * vertexContrast j S c) =
      ∑ S : Finset (Fin (d + 1)), (E + d) * μ S / staircasePattern E S j *
        (vertexContrast j S r * ∑ c, vertexContrast j S c) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← h0, sq]

/-- `Σ_s w_s(μ) f(s)` as a sum over subsets. -/
lemma sum_layerWeight_mul {k : ℕ} (μ : Finset (Fin k) → ℝ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (k + 1), layerWeight k s E μ * f s =
      ∑ S : Finset (Fin k), μ S * (1 + (E - 1) * S.card / k) * f S.card := by
  classical
  have h : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))), S.card ∈ Finset.range (k + 1) := fun S _ => by
    rw [Finset.mem_range]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this; omega
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [layerWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_filter.mp hS).2]

/-- For permutation-invariant weights, `1ᵀ A_j(μ) 1 = ((E+d)/E) Σ_s w_s(μ) s(k-s)`. -/
theorem total_vertex_sym (hE : 1 < E) {μ : Finset (Fin (d + 1)) → ℝ} (hsym : SymWeights μ) (j : Fin (d + 1)) :
    ∑ r, ∑ c, vertexPrecision d E μ j r c = (E + d) / E *
      ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E μ * ((s : ℝ) * ((d + 1 : ℝ) - s)) := by
  classical
  have hEpos : 0 < E := by linarith
  -- all vertices agree
  have hall : ∀ j', ∑ r, ∑ c, vertexPrecision d E μ j r c = ∑ r, ∑ c, vertexPrecision d E μ j' r c := by
    intro j'
    rw [vertexPrecision_total, vertexPrecision_total, ← sum_map_perm (Equiv.swap j j')]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 := pattern_map (E := E) (Equiv.swap j j') S j'
    rw [Equiv.swap_apply_right] at h1
    have h2 : j ∈ S.map (Equiv.swap j j').toEmbedding ↔ j' ∈ S := by simp
    rw [hsym, h1, Finset.card_map]
    simp only [h2]
  have havg : ((d:ℝ) + 1) * ∑ r, ∑ c, vertexPrecision d E μ j r c =
      ∑ j', ∑ r, ∑ c, vertexPrecision d E μ j' r c := by
    rw [← Finset.sum_congr rfl fun j' _ => hall j', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  have hS : ∀ S : Finset (Fin (d + 1)), ∑ j', (E + d) * μ S / staircasePattern E S j' *
      (if j' ∈ S then ((d + 1 : ℝ) - S.card) ^ 2 else (S.card : ℝ) ^ 2) =
      (d + 1) * ((E + d) / E * (μ S * (1 + (E - 1) * S.card / ((d + 1 : ℕ) : ℝ)) *
        ((S.card : ℝ) * ((d + 1 : ℝ) - S.card)))) := by
    intro S
    have h1 : ∀ j', (E + d) * μ S / staircasePattern E S j' *
        (if j' ∈ S then ((d + 1 : ℝ) - S.card) ^ 2 else (S.card : ℝ) ^ 2) =
        (E + d) * μ S * (S.card : ℝ) ^ 2 + (if j' ∈ S then (E + d) * μ S * (((d + 1 : ℝ) - S.card) ^ 2 / E -
          (S.card : ℝ) ^ 2) else 0) := by
      intro j'; unfold staircasePattern; split_ifs <;> field_simp <;> ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  have h2 : ∑ j', ∑ r, ∑ c, vertexPrecision d E μ j' r c =
      ((d:ℝ) + 1) * ((E + d) / E * ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E μ * ((s : ℝ) * ((d + 1 : ℝ) - s))) := by
    simp only [vertexPrecision_total]
    rw [Finset.sum_comm]
    simp only [hS]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_layerWeight_mul μ fun s => (s : ℝ) * ((d + 1 : ℝ) - s)]
  rw [h2] at havg
  exact mul_left_cancel₀ (by positivity : ((d:ℝ) + 1) ≠ 0) havg

/-- For permutation-invariant weights, `tr A_j(μ) = (E+d)(1+1/E) Σ_s w_s(μ) F_s`. -/
theorem trace_vertex_sym_eq (hd : 1 ≤ d) (hE : 1 < E) {μ : Finset (Fin (d + 1)) → ℝ} (hsym : SymWeights μ)
    (j : Fin (d + 1)) :
    (vertexPrecision d E μ j).trace = (E + d) * (1 + 1 / E) *
      ∑ s ∈ Finset.range (d + 2), layerWeight (d + 1) s E μ * layerScore (d + 1) s E := by
  rw [trace_vertex_eq_avg hsym j, avg_vertex_trace_eq hd hE]
  congr 1
  refine Finset.sum_subset (fun s hs => by simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega) fun s hs h => ?_
  have h1 : s = 0 ∨ s = d + 1 := by simp only [Finset.mem_Ico, Finset.mem_range] at hs h; omega
  have h2 : layerScore (d + 1) s E = 0 := by
    unfold layerScore; rcases h1 with rfl | rfl <;> simp
  rw [h2, mul_zero]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
