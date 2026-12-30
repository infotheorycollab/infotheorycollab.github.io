import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.KrrValue
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.DiagBalance

/-!
# Theorem 2: unrestricted ternary optimality of `Q₁`
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- `a^{-1/2} = √(E + d)/(E - 1)`. -/
lemma inv_sqrt_scaleFactor (hE : 1 < E) :
    (Real.sqrt (scaleFactor (d + 1) E))⁻¹ = Real.sqrt (E + d) / (E - 1) := by
  unfold scaleFactor
  push_cast
  rw [add_sub_cancel_right, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith), inv_div]

/-- Transfer of a vertex comparison of normalized precisions to the boundary functionals. -/
theorem CU_kRR_le_of_vertex (hd : 1 ≤ d) (hE : 1 < E) (hE2 : ((d : ℝ) - 1) / 2 < E)
    (μ : StairDesign (d + 1) E) (h : Identifying (stairCh hE μ) →
      ∃ j, gR (A0 d E) ≤ gR (vertexPrecision d E μ.1 j)) :
    CU hE (kRR (by omega : 2 ≤ d + 1) hE) ≤ CU hE μ := by
  by_cases hid : Identifying (stairCh hE μ)
  · obtain ⟨j, hj⟩ := h hid
    refine le_trans ?_ (CU_ge_vertex hd hE μ j hid)
    rw [CU_kRR hd hE hE2]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  · rw [CU_of_not_identifying hE hid]; exact le_top

/-- Removing constant outputs and rescaling increases every vertex precision. -/
theorem exists_informative (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E)
    (hpd : ∀ j, (vertexPrecision d E μ.1 j).PosDef) :
    ∃ (μ' : StairDesign (d + 1) E) (c : ℝ), 1 ≤ c ∧ μ'.1 ∅ = 0 ∧ μ'.1 Finset.univ = 0 ∧
      ∀ j, vertexPrecision d E μ'.1 j = c • vertexPrecision d E μ.1 j := by
  classical
  have hne : (∅ : Finset (Fin (d + 1))) ≠ Finset.univ := by
    intro h
    have := Finset.mem_univ (0 : Fin (d + 1))
    rw [← h] at this; simp at this
  let ν : Finset (Fin (d + 1)) → ℝ := fun S => if S = ∅ ∨ S = Finset.univ then 0 else μ.1 S
  let pc : ℝ := μ.1 ∅ + E * μ.1 Finset.univ
  have hνnn : ∀ S, 0 ≤ ν S := fun S => by simp only [ν]; split_ifs <;> [exact le_rfl; exact μ.2.1 S]
  have hsum : ∀ i, ∑ S, ν S * staircasePattern E S i = 1 - pc := by
    intro i
    have h1 := μ.2.2 i
    have h2 : ∀ S, ν S * staircasePattern E S i = μ.1 S * staircasePattern E S i -
        ((if S = ∅ then μ.1 ∅ else 0) + (if S = Finset.univ then E * μ.1 Finset.univ else 0)) := by
      intro S
      by_cases h0 : S = ∅
      · subst h0; simp [ν, staircasePattern, hne]
      · by_cases h3 : S = Finset.univ
        · subst h3; simp [ν, staircasePattern, h0]; ring
        · simp [ν, h0, h3]
    simp only [h2]
    rw [Finset.sum_sub_distrib, h1, Finset.sum_add_distrib]
    simp [pc]
  have hprec : ∀ (c : ℝ) j, vertexPrecision d E (fun S => c * ν S) j = c • vertexPrecision d E μ.1 j := by
    intro c j
    ext r s
    simp only [vertexPrecision, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm c, Finset.mul_sum (a := c)]
    refine congrArg (fun x => (E + (d : ℝ)) * x) (Finset.sum_congr rfl fun S _ => ?_)
    by_cases h0 : S = ∅
    · subst h0; simp [vertexContrast]
    · by_cases h3 : S = Finset.univ
      · subst h3; simp [vertexContrast]
      · simp only [ν, h0, h3, or_self, if_false]; ring
  have hpc0 : 0 ≤ pc := add_nonneg (μ.2.1 _) (mul_nonneg (by linarith) (μ.2.1 _))
  have hpc1 : 0 < 1 - pc := by
    rcases lt_or_ge 0 (1 - pc) with h | h
    · exact h
    · exfalso
      have h1 : ∀ S, ν S = 0 := by
        intro S
        have h2 : ∑ S, ν S * staircasePattern E S 0 ≤ 0 := by rw [hsum]; exact h
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ =>
          mul_nonneg (hνnn S) (stair_pos hE S 0).le).mp (le_antisymm h2
            (Finset.sum_nonneg fun S _ => mul_nonneg (hνnn S) (stair_pos hE S 0).le)) S (Finset.mem_univ S)
        exact (mul_eq_zero.mp h3).resolve_right (stair_pos hE S 0).ne'
      have h4 := hprec 1 0
      rw [one_smul] at h4
      have h5 : (vertexPrecision d E μ.1 0) ⟨0, hd⟩ ⟨0, hd⟩ = 0 := by
        rw [← h4]; simp [vertexPrecision, h1]
      exact absurd (hpd 0).diag_pos (by rw [h5]; exact lt_irrefl 0)
  refine ⟨⟨fun S => (1 - pc)⁻¹ * ν S, fun S => mul_nonneg (inv_nonneg.mpr hpc1.le) (hνnn S), fun i => ?_⟩,
    (1 - pc)⁻¹, ?_, by simp [ν], by simp [ν], hprec _⟩
  · simp only [mul_assoc]
    rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hpc1.ne']
  · rw [one_le_inv₀ hpc1]; linarith

/-- For `k = 3`, `E ≥ 2`, `Q₁` minimizes `C` over the whole staircase polytope. -/
theorem k3_min (hE : 1 < E) (hE2 : 2 ≤ E) (μ : StairDesign 3 E) :
    CU hE (kRR (by norm_num : 2 ≤ 3) hE) ≤ CU hE μ := by
  refine CU_kRR_le_of_vertex (d := 2) (by norm_num) hE (by norm_num; linarith) μ fun hid => ?_
  have hpd := vertexPrecision_posDef (d := 2) (by norm_num) hE μ hid
  obtain ⟨μ', c, hc, h0, h1, h2⟩ := exists_informative (d := 2) (by norm_num) hE μ hpd
  have hpd' : ∀ j, (vertexPrecision 2 E μ'.1 j).PosDef := fun j => by
    rw [h2]; exact (hpd j).smul (by linarith)
  obtain ⟨j, hj⟩ := k3_unrestricted_optimality gaussModel diagBalanceProp_gaussModel hE2 μ'.2 h0 h1 hpd'
  refine ⟨j, hj.trans ?_⟩
  refine gR_antitone (hpd j) (hpd' j) ?_
  rw [h2]
  have : c • vertexPrecision 2 E μ.1 j - vertexPrecision 2 E μ.1 j = (c - 1) • vertexPrecision 2 E μ.1 j := by
    rw [sub_smul, one_smul]
  rw [this]
  exact (hpd j).posSemidef.smul (by linarith)

/-- **Theorem 2(1).** For `k = 3` and `E = e^ε ≥ 2`,
`C^*(3,ε) = C_SS^*(3,ε) = C(Q₁) = (√(E+2)/(E-1)) g₂(I₂ + J₂/E)`. -/
theorem ternary_unrestricted {ε : ℝ} (hε : 0 < ε) (h2 : 2 ≤ Real.exp ε) :
    let hE := Real.one_lt_exp_iff.mpr hε
    Cstar 3 hE = CU hE (kRR (by norm_num : 2 ≤ 3) hE) ∧
    CstarSS 3 hE = CU hE (kRR (by norm_num : 2 ≤ 3) hE) ∧
    CU hE (kRR (by norm_num : 2 ≤ 3) hE) =
      ENNReal.ofReal (Real.sqrt (Real.exp ε + 2) / (Real.exp ε - 1) * gR (A0 2 (Real.exp ε))) := by
  intro hE
  obtain ⟨h3, h4⟩ := Cstar_eq_of_min (by norm_num : 2 ≤ 3) hE (k3_min hE h2)
  refine ⟨h3, h4, ?_⟩
  have := CU_kRR (d := 2) (by norm_num) hE (by norm_num; linarith)
  rw [inv_sqrt_scaleFactor hE] at this
  exact_mod_cast this

/-- `Q₁` minimizes `C` over permutation-invariant ternary designs, for every `E > 1`. -/
theorem k3_symmetric_min (hE : 1 < E) (μ : StairDesign 3 E)
    (hsym : ∀ π : Equiv.Perm (Fin 3), ∀ S : Finset (Fin 3), μ.1 (S.map π.toEmbedding) = μ.1 S) :
    CU hE (kRR (by norm_num : 2 ≤ 3) hE) ≤ CU hE μ := by
  refine CU_kRR_le_of_vertex (d := 2) (by norm_num) hE (by norm_num; linarith) μ fun hid => ⟨0, ?_⟩
  exact gR_antitone (vertexPrecision_posDef (d := 2) (by norm_num) hE μ hid 0) (A0_posDef 2 (by linarith))
    (k3_symmetric_le_A0 hE μ.2 hsym 0)

/-- On three symbols every regular single-layer design is permutation invariant. -/
lemma k3_layer_symmetric (hE : 1 < E) {s : ℕ} (hs : 1 ≤ s ∧ s < 3) (μ : StairDesign 3 E)
    (hμ : InSingleLayerFace 3 s E μ.1) (π : Equiv.Perm (Fin 3)) (S : Finset (Fin 3)) :
    μ.1 (S.map π.toEmbedding) = μ.1 S := by
  have hE1 : E - 1 ≠ 0 := by linarith
  -- weights are constant on each layer
  have key : ∀ S T : Finset (Fin 3), S.card = T.card → μ.1 S = μ.1 T := by
    have h0 := hμ.2
    have hc := μ.2.2
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    rw [sum_finset_fin3] at c0 c1 c2
    simp only [staircasePattern, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ,
      Finset.notMem_empty, if_false, if_true] at c0 c1 c2
    norm_num at c0 c1 c2
    have e0 : μ.1 ∅ = 0 := h0 _ (by simp; omega)
    have e3 : μ.1 Finset.univ = 0 := h0 _ (by simp; omega)
    obtain ⟨hs1, hs2⟩ := hs
    have hs' : s = 1 ∨ s = 2 := by omega
    intro S T hST
    by_cases hcard : S.card = s
    swap
    · rw [h0 S hcard, h0 T (by omega)]
    rcases hs' with rfl | rfl
    · have g0 : μ.1 ({0}ᶜ) = 0 := h0 _ (by decide)
      have g1 : μ.1 ({1}ᶜ) = 0 := h0 _ (by decide)
      have g2 : μ.1 ({2}ᶜ) = 0 := h0 _ (by decide)
      rw [e0, e3, g0, g1, g2] at c0 c1 c2
      have a1 : (E - 1) * (μ.1 {0} - μ.1 {1}) = 0 := by linarith
      have a2 : (E - 1) * (μ.1 {0} - μ.1 {2}) = 0 := by linarith
      have b1 := (mul_eq_zero.mp a1).resolve_left hE1
      have b2 := (mul_eq_zero.mp a2).resolve_left hE1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hST ▸ hcard)
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · have g0 : μ.1 {0} = 0 := h0 _ (by decide)
      have g1 : μ.1 {1} = 0 := h0 _ (by decide)
      have g2 : μ.1 {2} = 0 := h0 _ (by decide)
      rw [e0, e3, g0, g1, g2] at c0 c1 c2
      have a1 : (E - 1) * (μ.1 ({0}ᶜ) - μ.1 ({1}ᶜ)) = 0 := by linarith
      have a2 : (E - 1) * (μ.1 ({0}ᶜ) - μ.1 ({2}ᶜ)) = 0 := by linarith
      have b1 := (mul_eq_zero.mp a1).resolve_left hE1
      have b2 := (mul_eq_zero.mp a2).resolve_left hE1
      have hco : ∀ S : Finset (Fin 3), S.card = 2 → ∃ i, S = {i}ᶜ := by decide
      obtain ⟨i, rfl⟩ := hco S hcard
      obtain ⟨j, rfl⟩ := hco T (hST ▸ hcard)
      fin_cases i <;> fin_cases j <;> simp <;> linarith
  exact key _ _ (Finset.card_map _)

/-- **Theorem 2(2).** For `k = 3` and every `E = e^ε > 1`, `Q₁` minimizes `C(Q)` over all
permutation-invariant `ε`-LDP channels and attains `C_SS^*(3, ε)`. -/
theorem ternary_symmetric {ε : ℝ} (hε : 0 < ε) :
    let hE := Real.one_lt_exp_iff.mpr hε
    (∀ (m : ℕ) (Q : DMC (Fin 3) (Fin m)), IsEpsLDP ε Q → IsSymmetricChannel Q →
      CU hE (kRR (by norm_num : 2 ≤ 3) hE) ≤ Cgauss Q) ∧
    CstarSS 3 hE = CU hE (kRR (by norm_num : 2 ≤ 3) hE) := by
  intro hE
  refine ⟨fun m Q hQ hsym => ?_, le_antisymm ?_ ?_⟩
  · refine le_trans ?_ (refine2_Cgauss (by norm_num) hε Q hQ)
    exact k3_symmetric_min hE _ fun π S => bernoulliRefinement_equivariant (by norm_num) ε hsym π S
  · rw [CstarSS_eq]; exact iInf₂_le _ ⟨1, ⟨le_rfl, by norm_num⟩, kRR_face _ hE⟩
  · rw [CstarSS_eq]
    refine le_iInf₂ fun μ ⟨s, hs, hμ⟩ => ?_
    exact k3_symmetric_min hE μ (k3_layer_symmetric hE hs μ hμ)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
