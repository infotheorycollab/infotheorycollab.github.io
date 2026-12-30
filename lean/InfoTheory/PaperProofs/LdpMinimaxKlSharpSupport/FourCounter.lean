import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourMain

/-!
# Theorem 4(4): vertex dominance fails for `Q₂` at `k = 4`, `E = 38`
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- Entries of a permutation-invariant matrix. -/
lemma perm_invariant_entry {A : Matrix (Fin d) (Fin d) ℝ} (hd : 2 ≤ d)
    (hA : ∀ (π : Equiv.Perm (Fin d)) r c, A (π r) (π c) = A r c) (r c : Fin d) :
    A r c = if r = c then A.trace / d else (∑ r, ∑ c, A r c - A.trace) / (d * (d - 1)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  split_ifs with h
  · subst h; exact perm_invariant_diag (by omega) hA r
  · have hoff : ∀ r' c', r' ≠ c' → A r' c' = A r c := by
      intro r' c' h'
      have h1 := hA (Equiv.swap r r') r c
      rw [Equiv.swap_apply_left] at h1
      set c₁ := Equiv.swap r r' c
      have hc₁ : c₁ ≠ r' := by
        intro h2
        have h3 : Equiv.swap r r' c = Equiv.swap r r' r := by rw [Equiv.swap_apply_left]; exact h2
        exact h ((Equiv.swap r r').injective h3).symm
      have h2 := hA (Equiv.swap c₁ c') r' c₁
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc₁.symm h'] at h2
      rw [h2, h1]
    have hent : ∀ r' c', A r' c' = A r c + if r' = c' then A.trace / d - A r c else 0 := by
      intro r' c'
      split_ifs with h2
      · subst h2; rw [perm_invariant_diag (by omega) hA r']; ring
      · rw [hoff r' c' h2, add_zero]
    have htot : ∑ r', ∑ c', A r' c' = d ^ 2 * A r c + d * (A.trace / d - A r c) := by
      generalize A r c = v at hent
      generalize A.trace / (d:ℝ) = u at hent
      simp only [hent, Finset.sum_add_distrib]; simp; ring
    rw [htot, eq_div_iff (by nlinarith)]
    field_simp
    ring

lemma layer2_weight (hE : 1 < E) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (3 + 2), layerWeight (3 + 1) s E (layer2D hE).1 * f s = f 2 := by
  have h : ∀ s, layerWeight (3 + 1) s E (layer2D hE).1 = if s = 2 then 1 else 0 := fun s =>
    layerWeight_layerW (k := 4) (by norm_num) (by norm_num) hE
  simp only [h]
  simp

lemma layer2_sym (hE : 1 < E) : SymWeights (layer2D hE).1 := layerW_sym 2

/-- The rare precision of `Q₂` at a vertex is `(E+3)/(3E) (I₃ + J₃)` before scaling. -/
lemma layer2_vertex (hE : 1 < E) (j : Fin 4) :
    vertexPrecision 3 E (layer2D hE).1 j = ((E + 3) / (3 * E)) • A0 3 1 := by
  have hsym := layer2_sym hE
  have h1 : 0 < E := by linarith
  have h2 : E + 1 ≠ 0 := by linarith
  have ht : (vertexPrecision 3 E (layer2D hE).1 j).trace = 2 * (E + 3) / E := by
    rw [trace_vertex_sym_eq (d := 3) (by norm_num) hE hsym, layer2_weight hE fun s => layerScore (3 + 1) s E]
    unfold layerScore
    push_cast
    rw [show (4:ℝ) + (E - 1) * 2 = 2 * (E + 1) by ring]
    field_simp; ring
  have hs : ∑ r, ∑ c, vertexPrecision 3 E (layer2D hE).1 j r c = 4 * (E + 3) / E := by
    rw [total_vertex_sym (d := 3) hE hsym, layer2_weight hE fun s => (s:ℝ) * (((3:ℕ):ℝ) + 1 - s)]
    push_cast; field_simp; ring
  ext r c
  rw [perm_invariant_entry (by norm_num) (fun π r c => vertexPrecision_perm hsym j π r c) r c, hs, ht]
  rw [Matrix.smul_apply, A0, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  simp only [allOnesMatrix, Matrix.of_apply]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- Vertex risk of `Q₂` is at most `9 √E V₁ / (2 (E - 1))`. -/
lemma layer2_vertex_upper (hE : 1 < E) (j : Fin 4) :
    vVal (d := 3) E (layer2D hE) j ≤ 9 * Real.sqrt E * V1 / (2 * (E - 1)) := by
  have h0 : 0 < E := by linarith
  have hδ : 0 < E - 1 := by linarith
  have hc : 0 < (E + 3) / (3 * E) := by positivity
  have hs := scaleFactor_pos (k := 3 + 1) (by norm_num) hE
  unfold vVal
  rw [layer2_vertex hE j, gR_scale (A0_posDef 3 one_pos) hc]
  have h1 : gR (A0 3 1) ≤ V1 * (3 * Real.sqrt (3 / 4)) := by
    refine (gR_upper (A0_posDef 3 one_pos)).trans (le_of_eq ?_)
    simp only [A0_inv_diag 3 one_pos]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h2 : (Real.sqrt (scaleFactor (3 + 1) E))⁻¹ * ((Real.sqrt ((E + 3) / (3 * E)))⁻¹ * (V1 * (3 * Real.sqrt (3 / 4)))) =
      9 * Real.sqrt E * V1 / (2 * (E - 1)) := by
    have e1 : (Real.sqrt (scaleFactor (3 + 1) E))⁻¹ * (Real.sqrt ((E + 3) / (3 * E)))⁻¹ * Real.sqrt (3 / 4) =
        3 * Real.sqrt E / (2 * (E - 1)) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have e2 : (scaleFactor (3 + 1) E)⁻¹ * ((E + 3) / (3 * E))⁻¹ * (3 / 4) = (3 / (2 * (E - 1))) ^ 2 * E := by
        unfold scaleFactor; push_cast
        have : E + 3 ≠ 0 := by linarith
        have h5 : E + ((4:ℝ) - 1) = E + 3 := by ring
        rw [h5]; field_simp; ring
      rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    calc _ = 3 * V1 * ((Real.sqrt (scaleFactor (3 + 1) E))⁻¹ * (Real.sqrt ((E + 3) / (3 * E)))⁻¹ * Real.sqrt (3 / 4)) := by ring
      _ = _ := by rw [e1]; ring
  rw [← h2]
  have h3 : 0 ≤ (Real.sqrt ((E + 3) / (3 * E)))⁻¹ := by positivity
  have h4 : 0 ≤ (Real.sqrt (scaleFactor (3 + 1) E))⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3) h4

lemma three_ne_univ : ({3} : Finset (Fin 4)) ≠ Finset.univ := by decide

/-- The three-symbol uniform law `p₀ = (1/3, 1/3, 1/3, 0)`. -/
noncomputable def p3 : ProbDist (Fin 4) := unifOff {3} three_ne_univ

lemma p3_vals : p3.pmf 0 = 1 / 3 ∧ p3.pmf 1 = 1 / 3 ∧ p3.pmf 2 = 1 / 3 ∧ p3.pmf 3 = 0 := by
  have h : ({3} : Finset (Fin 4))ᶜ.card = 3 := by decide
  simp only [p3, unifOff, h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- The efficient variance at `p₀` is at least `1/γ₂`. -/
lemma layer2_face_var (hE : 1 < E) : 1 / k4_g2 E ≤ (infoM (stairCh hE (layer2D hE)) p3.pmf)⁻¹ 3 3 := by
  have hpd := infoM_posDef (stair_pos hE) (stair_pat hE _) (layer2_identifying hE) p3
  let x : Fin 4 → ℝ := ![-1/3, -1/3, -1/3, 1]
  have h1 := sq_le_quad_mul_inv hpd x 3
  have hq : x ⬝ᵥ infoM (stairCh hE (layer2D hE)) p3.pmf *ᵥ x = k4_g2 E := by
    rw [infoM_quad (stair_pos hE) (stair_pat hE _)]
    have h2 : ∀ S, outputMarginal (stairCh hE (layer2D hE)) p3.pmf S *
        score (fun S i => staircasePattern E S i) p3.pmf x S ^ 2 =
        layerW 4 2 E S * (lp (fun S i => staircasePattern E S i) p3.pmf S *
          score (fun S i => staircasePattern E S i) p3.pmf x S ^ 2) := by
      intro S; rw [(stair_pat hE _).marg]; show layerW 4 2 E S * _ * _ = _; ring
    simp only [h2]
    rw [sum_layer2 hE]
    obtain ⟨a0, a1, a2, a3⟩ := p3_vals
    have e1 : E + 1 ≠ 0 := by linarith
    have e2 : E + 2 ≠ 0 := by linarith
    have e3 : 2 * E + 1 ≠ 0 := by linarith
    have hx0 : x 0 = -1/3 := rfl
    have hx1 : x 1 = -1/3 := rfl
    have hx2 : x 2 = -1/3 := rfl
    have hx3 : x 3 = 1 := rfl
    unfold k4_g2
    simp [score, lp, Fin.sum_univ_four, staircasePattern, a0, a1, a2, a3, hx0, hx1, hx2, hx3]
    have d1 : (3:ℝ)⁻¹ * E + 3⁻¹ * E + 3⁻¹ = (2 * E + 1) / 3 := by ring
    have d2 : (3:ℝ)⁻¹ * E + 3⁻¹ + 3⁻¹ * E = (2 * E + 1) / 3 := by ring
    have d3 : (3:ℝ)⁻¹ * E + 3⁻¹ + 3⁻¹ = (E + 2) / 3 := by ring
    have d4 : (3:ℝ)⁻¹ + 3⁻¹ * E + 3⁻¹ * E = (2 * E + 1) / 3 := by ring
    have d5 : (3:ℝ)⁻¹ + 3⁻¹ * E + 3⁻¹ = (E + 2) / 3 := by ring
    have d6 : (3:ℝ)⁻¹ + 3⁻¹ + 3⁻¹ * E = (E + 2) / 3 := by ring
    rw [d1, d2, d3, d4, d5, d6]
    field_simp
    ring
  have hx3 : x 3 = 1 := rfl
  have hg := (k4_pos hE).2.2.2
  rw [hq, hx3, one_pow] at h1
  rw [div_le_iff₀ hg]; linarith

/-- For a one-point zero set the Gaussian risk is the scalar one. -/
lemma gaussV_singleton {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) {Z : Finset (Fin k)} (hZ : Z = {i})
    (hP : (P.submatrix (fun z : Z => (z : Fin k)) fun z : Z => (z : Fin k)).PosSemidef) :
    gaussV (P.submatrix (fun z : Z => (z : Fin k)) fun z : Z => (z : Fin k)) = scalarV (P i i) := by
  subst hZ
  let e : Fin 1 ≃ ({i} : Finset (Fin k)) := Equiv.ofUnique _ _
  rw [← gaussV_submatrix hP e]
  unfold scalarV
  congr 1
  ext a b
  have ha : ((e a : ({i} : Finset (Fin k))) : Fin k) = i := Finset.mem_singleton.mp (e a).2
  have hb : ((e b : ({i} : Finset (Fin k))) : Fin k) = i := Finset.mem_singleton.mp (e b).2
  simp [Matrix.submatrix_apply, ha, hb, Subsingleton.elim a b]

/-- **Theorem 4(4).** For `k = 4`, `Q = Q₂` and `E = 38`, the local Gaussian risk at
`p₀ = (1/3, 1/3, 1/3, 0)` strictly exceeds the risk at every vertex. -/
theorem vertex_dominance_fails (hE : (1:ℝ) < 38) :
    (∀ j, gaussV (covZ (stairCh hE (layer2D hE)) (vertex j).pmf (zeroSet (vertex j).pmf)) <
      gaussV (covZ (stairCh hE (layer2D hE)) p3.pmf (zeroSet p3.pmf))) ∧
    Cvert (stairCh hE (layer2D hE)) < CU hE (layer2D hE) := by
  have hid := layer2_identifying hE
  have hZ : zeroSet p3.pmf = {3} := zeroSet_unifOff _ _
  have hlow : ENNReal.ofReal (V1 * Real.sqrt ((38 + 2) * (2 * 38 + 1)) / (2 * (38 - 1))) ≤
      gaussV (covZ (stairCh hE (layer2D hE)) p3.pmf (zeroSet p3.pmf)) := by
    have hS := covZ_posDef (stair_pos hE) (stair_pat hE (layer2D hE)) hid p3 (zeroSet p3.pmf)
    have h1 := gaussV_singleton ((infoM (stairCh hE (layer2D hE)) p3.pmf)⁻¹) 3 hZ hS.posSemidef
    have hpos : 0 < (infoM (stairCh hE (layer2D hE)) p3.pmf)⁻¹ 3 3 :=
      (infoM_posDef (stair_pos hE) (stair_pat hE _) hid p3).inv.diag_pos
    unfold covZ
    rw [h1, scalarV_eq hpos, ← ofReal_V1, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Real.sqrt_le_sqrt (layer2_face_var hE)
    have h3 : Real.sqrt (1 / k4_g2 38) = Real.sqrt ((38 + 2) * (2 * 38 + 1)) / (2 * (38 - 1)) := by
      unfold k4_g2
      rw [one_div_div, show ((38:ℝ) + 2) * (2 * 38 + 1) / (4 * (38 - 1) ^ 2) =
        ((38 + 2) * (2 * 38 + 1)) / (2 * (38 - 1)) ^ 2 by ring, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_right h2 V1_pos.le
    linarith [this, show V1 * Real.sqrt ((38 + 2) * (2 * 38 + 1)) / (2 * (38 - 1)) =
      Real.sqrt ((38 + 2) * (2 * 38 + 1)) / (2 * (38 - 1)) * V1 by ring]
  have hc := k4_Q2_E38_counterexample V1_pos
  have hpos : 0 < V1 * Real.sqrt ((38 + 2) * (2 * 38 + 1)) / (2 * (38 - 1)) :=
    div_pos (mul_pos V1_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)
  have hv : ∀ j, gaussV (covZ (stairCh hE (layer2D hE)) (vertex j).pmf (zeroSet (vertex j).pmf)) ≤
      ENNReal.ofReal (9 * Real.sqrt 38 * V1 / (2 * (38 - 1))) := fun j => by
    rw [gaussV_vertex (d := 3) (by norm_num) hE _ hid j]
    exact ENNReal.ofReal_le_ofReal (layer2_vertex_upper hE j)
  have hlt : ENNReal.ofReal (9 * Real.sqrt 38 * V1 / (2 * (38 - 1))) <
      gaussV (covZ (stairCh hE (layer2D hE)) p3.pmf (zeroSet p3.pmf)) :=
    ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hc).trans_le hlow
  refine ⟨fun j => (hv j).trans_lt hlt, ?_⟩
  have h1 : Cvert (stairCh hE (layer2D hE)) ≤ ENNReal.ofReal (9 * Real.sqrt 38 * V1 / (2 * (38 - 1))) := by
    unfold Cvert; rw [if_pos hid]; exact iSup_le hv
  refine h1.trans_lt (hlt.trans_le (gaussV_le_Cgauss hid p3 rfl ?_))
  rw [hZ]; exact Finset.singleton_nonempty 3

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
