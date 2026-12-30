import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VertexId

/-!
# Lemma 3 (exact value of `C(Q₁)`), existence, positivity and the binary closed form
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- `Q₁` as an element of the staircase polytope. -/
noncomputable def kRR {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) : StairDesign k E :=
  ⟨kRRStaircase k E, kRRStaircase_mem hk hE⟩

lemma kRR_face {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) : InSingleLayerFace k 1 E (kRR hk hE).1 :=
  ⟨(kRR hk hE).2, fun S hS => if_neg hS⟩

/-- Sums over the outputs of `Q₁` are sums over symbols. -/
lemma sum_kRR {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) (f : Finset (Fin k) → ℝ) :
    ∑ S, (kRR hk hE).1 S * f S = ∑ i : Fin k, 1 / (E + ((k : ℝ) - 1)) * f {i} := by
  classical
  have h1 : ∑ i : Fin k, 1 / (E + ((k : ℝ) - 1)) * f {i} =
      ∑ S ∈ Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k))), 1 / (E + ((k : ℝ) - 1)) * f S := by
    rw [Finset.sum_image]
    exact fun a _ b _ h => Finset.singleton_injective h
  rw [h1]
  symm
  calc _ = ∑ S ∈ Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k))), (kRR hk hE).1 S * f S := by
        refine Finset.sum_congr rfl fun S hS => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        simp [kRR, kRRStaircase]
    _ = _ := by
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
        have : S.card ≠ 1 := by
          intro h
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
          exact hS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        simp [kRR, kRRStaircase, this]

lemma marg_kRR {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) (b : Fin k → ℝ) (i : Fin k) :
    outputMarginal (stairCh hE (kRR hk hE)) b {i} = 1 / (E + ((k : ℝ) - 1)) * (∑ x, b x + (E - 1) * b i) := by
  have h : ∀ x, b x * (stairCh hE (kRR hk hE)).trans x {i} =
      1 / (E + ((k : ℝ) - 1)) * (b x + (E - 1) * (if x = i then b x else 0)) := by
    intro x
    show b x * ((kRR hk hE).1 {i} * staircasePattern E {i} x) = _
    rw [staircasePattern_eq_one_add]
    simp only [kRR, kRRStaircase, Finset.card_singleton, if_true, Finset.mem_singleton]
    split_ifs <;> ring
  rw [outputMarginal]
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem kRR_identifying {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) : Identifying (stairCh hE (kRR hk hE)) := by
  rw [identifying_iff]
  intro b hb
  have hN : 0 < E + ((k : ℝ) - 1) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 : ∀ i, ∑ x, b x + (E - 1) * b i = 0 := fun i => by
    have := hb {i}
    rw [marg_kRR] at this
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have h2 : ∑ x, b x = 0 := by
    have h3 : ∑ i : Fin k, (∑ x, b x + (E - 1) * b i) = 0 := Finset.sum_eq_zero fun i _ => h1 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h3
    have h4 : (E + ((k : ℝ) - 1)) * ∑ x, b x = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_left hN.ne'
  funext i
  have := h1 i
  rw [h2, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left (by linarith)

/-- Efficient variance bound for `Q₁` at a rare coordinate. -/
lemma kRR_diag_le (hd : 1 ≤ d) (hE : 1 < E) (p : ProbDist (Fin (d + 1))) (i : Fin (d + 1))
    (hi : p.pmf i = 0) :
    (infoM (stairCh hE (kRR (by omega : 2 ≤ d + 1) hE)) p.pmf)⁻¹ i i ≤ (E + d - 1) / (E - 1) ^ 2 := by
  classical
  have hN : 0 < E + (d : ℝ) := by positivity
  have hδ : E - 1 ≠ 0 := by linarith
  let g : Finset (Fin (d + 1)) → ℝ := fun S => ((E + d) * (if S = {i} then 1 else 0) - 1) / (E - 1)
  have hNe : E + (((d + 1 : ℕ) : ℝ) - 1) = E + d := by push_cast; ring
  refine (infoM_inv_diag_le (stair_pos hE) (stair_pat hE _) (kRR_identifying _ hE) p i g fun i' => ?_).trans ?_
  · have h1 : ∀ S, (stairCh hE (kRR (by omega : 2 ≤ d + 1) hE)).trans i' S * g S =
        (kRR (by omega : 2 ≤ d + 1) hE).1 S * (staircasePattern E S i' * g S) := fun S => by
      show (kRR (by omega : 2 ≤ d + 1) hE).1 S * staircasePattern E S i' * g S = _; ring
    simp only [h1]
    rw [sum_kRR, ← Finset.mul_sum, hNe]
    have h2 : ∀ x : Fin (d + 1), staircasePattern E {x} i' * g {x} =
        ((E + d) * (if x = i then staircasePattern E {x} i' else 0) - staircasePattern E {x} i') / (E - 1) := by
      intro x; simp only [g, Finset.singleton_inj]; split_ifs <;> ring
    simp only [h2]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h3 : ∑ x : Fin (d + 1), staircasePattern E {x} i' = E + d := by
      simp only [staircasePattern_eq_one_add, Finset.mem_singleton]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
    rw [h3, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), staircasePattern_eq_one_add]
    simp only [Finset.mem_singleton]
    split_ifs with h <;> field_simp <;> ring
  · have h1 : ∀ S, outputMarginal (stairCh hE (kRR (by omega : 2 ≤ d + 1) hE)) p.pmf S * g S ^ 2 =
        (kRR (by omega : 2 ≤ d + 1) hE).1 S * (lp (fun S i => staircasePattern E S i) p.pmf S * g S ^ 2) := by
      intro S; rw [(stair_pat hE _).marg]; ring
    simp only [h1]
    rw [sum_kRR, ← Finset.mul_sum, hNe]
    have h2 : ∀ x : Fin (d + 1), lp (fun S i => staircasePattern E S i) p.pmf {x} = 1 + (E - 1) * p.pmf x := by
      intro x
      simp only [lp, staircasePattern_eq_one_add, Finset.mem_singleton, mul_add, mul_one]
      rw [Finset.sum_add_distrib, p.sum_one]
      simp [mul_comm]
    have h3 : ∀ x : Fin (d + 1), lp (fun S i => staircasePattern E S i) p.pmf {x} * g {x} ^ 2 =
        ((1 + (E - 1) * p.pmf x) + (if x = i then ((E + d - 1) ^ 2 - 1) else 0)) / (E - 1) ^ 2 := by
      intro x; rw [h2]
      by_cases hx : x = i
      · subst hx; simp only [g, if_true, hi, if_pos rfl]; field_simp; ring
      · simp only [g, Finset.singleton_inj, if_neg hx]; field_simp; ring
    simp only [h3]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one,
      Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    apply le_of_eq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp; ring

/-- **Lemma 3 (Vertex Dominance of `Q₁`).** For `k = d + 1 ≥ 2` and `E > (k - 2)/2`, the boundary
supremum defining `C(Q₁)` is attained at every vertex, and `C(Q₁) = a^{-1/2} g_d(A₀)`. -/
theorem CU_kRR (hd : 1 ≤ d) (hE : 1 < E) (hE2 : ((d : ℝ) - 1) / 2 < E) :
    CU hE (kRR (by omega : 2 ≤ d + 1) hE) =
      ENNReal.ofReal ((Real.sqrt (scaleFactor (d + 1) E))⁻¹ * gR (A0 d E)) := by
  classical
  set μ := kRR (by omega : 2 ≤ d + 1) hE
  have hid : Identifying (stairCh hE μ) := kRR_identifying _ hE
  have hA : ∀ j, vertexPrecision d E μ.1 j = A0 d E := fun j => kRRStaircase_vertexPrecision hd hE j
  refine le_antisymm ?_ ?_
  · unfold CU Cgauss
    rw [if_pos hid]
    refine iSup_le fun p => iSup_le fun hne => ?_
    obtain ⟨j, hj⟩ := exists_not_mem_zeroSet p
    by_cases hv : ∀ i, i ≠ j → p.pmf i = 0
    · have hp : p = vertex j := by
        refine ProbDist.ext' (funext fun i => ?_)
        by_cases h : i = j
        · subst h
          have h1 := p.sum_one
          rw [Finset.sum_eq_single i (fun b _ hb => hv b hb) (by simp)] at h1
          rw [h1]; simp [vertex]
        · rw [hv i h]; simp [vertex, h]
      rw [hp, gaussV_vertex hd hE μ hid j, hA]
    · push Not at hv
      obtain ⟨i₁, hi₁, hi₂⟩ := hv
      have hS := covZ_posDef (stair_pos hE) (stair_pat hE μ) hid p (zeroSet p.pmf)
      have hcard : (zeroSet p.pmf).card ≤ d - 1 := by
        have h1 : zeroSet p.pmf ⊆ Finset.univ \ {j, i₁} := by
          intro i hi
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ i, fun h => ?_⟩
          rcases Finset.mem_insert.mp h with h | h
          · exact hj (h ▸ hi)
          · rw [Finset.mem_singleton.mp h] at hi; exact hi₂ (mem_zeroSet.mp hi)
        have h2 := Finset.card_le_card h1
        rw [Finset.card_univ_diff, Fintype.card_fin, Finset.card_pair hi₁.symm] at h2
        omega
      have hcard1 : 1 ≤ (zeroSet p.pmf).card := hne.card_pos
      have hd2 : 2 ≤ d := by omega
      have ha := scaleFactor_pos (by omega : 2 ≤ d + 1) hE
      have hc : 0 < E + (d : ℝ) - 1 := by
        have : (2:ℝ) ≤ d := by exact_mod_cast hd2
        linarith
      have hN : 0 < E + (d : ℝ) := by linarith
      set c := Real.sqrt ((E + d - 1) / (E - 1) ^ 2)
      have hci : ∀ i : zeroSet p.pmf, scalarV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf) i i) ≤
          ENNReal.ofReal (c * V1) := by
        intro i
        rw [scalarV_eq hS.diag_pos, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_V1]
        gcongr
        exact (kRR_diag_le hd hE p i (mem_zeroSet.mp i.2))
      have hcV : 0 ≤ c * V1 := mul_nonneg (Real.sqrt_nonneg _) V1_pos.le
      have e1 : c = (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * Real.sqrt ((E + d - 1) / (E + d)) := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_pos.mpr ha).le]
        simp only [c]
        congr 1
        unfold scaleFactor
        push_cast
        have : E - 1 ≠ 0 := by linarith
        rw [add_sub_cancel_right]; field_simp
      calc gaussV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf))
          ≤ ∑ i, scalarV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf) i i) := gaussV_le_sum hS.posSemidef
        _ ≤ ∑ _i : zeroSet p.pmf, ENNReal.ofReal (c * V1) := Finset.sum_le_sum fun i _ => hci i
        _ = ENNReal.ofReal ((zeroSet p.pmf).card * (c * V1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (((d : ℝ) - 1) * (c * V1)) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hcV)
            have h1 : (((zeroSet p.pmf).card : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            rwa [Nat.cast_sub hd, Nat.cast_one] at h1
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (Q1_vertex_dominance gaussModel hd2 hE hE2).le)
            rw [e1, gaussModel_V₁]; ring
  · have := CU_ge_vertex hd hE μ 0 hid
    rwa [hA] at this

theorem CU_kRR_ne_top {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) : CU hE (kRR hk hE) ≠ ⊤ :=
  Cgauss_ne_top (by omega) (stair_pos hE) (stair_pat hE _) (kRR_identifying hk hE)

lemma Cstar_le_SS (k : ℕ) (hE : 1 < E) : Cstar k hE ≤ CstarSS k hE := by
  rw [CstarSS_eq]; exact le_iInf₂ fun μ _ => iInf_le _ μ

/-- If `Q₁` minimizes `C` over `𝒰`, both variational constants equal `C(Q₁)`. -/
theorem Cstar_eq_of_min {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E)
    (h : ∀ μ : StairDesign k E, CU hE (kRR hk hE) ≤ CU hE μ) :
    Cstar k hE = CU hE (kRR hk hE) ∧ CstarSS k hE = CU hE (kRR hk hE) := by
  have h1 : CstarSS k hE ≤ CU hE (kRR hk hE) := by
    rw [CstarSS_eq]; exact iInf₂_le _ ⟨1, ⟨le_rfl, by omega⟩, kRR_face hk hE⟩
  have h2 : CU hE (kRR hk hE) ≤ Cstar k hE := le_iInf h
  exact ⟨le_antisymm ((Cstar_le_SS k hE).trans h1) h2, le_antisymm h1 (h2.trans (Cstar_le_SS k hE))⟩

/-- **Theorem 1(2): the unrestricted minimum is attained, finite and positive.** -/
theorem Cstar_attained {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) :
    (∃ μ : StairDesign k E, CU hE μ = Cstar k hE) ∧ 0 < Cstar k hE ∧ Cstar k hE < ⊤ := by
  obtain ⟨μ, -, hμ⟩ := family_attained (by omega : 0 < k) hE (F := Set.univ) isClosed_univ ⟨kRR hk hE, mem_univ _⟩
  have hμ' : CU hE μ = Cstar k hE := by rw [hμ]; simp [Cstar]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  exact ⟨⟨μ, hμ'⟩, hμ' ▸ CU_pos (by omega) hE μ,
    (iInf_le _ (kRR hk hE)).trans_lt (CU_kRR_ne_top hk hE).lt_top⟩

/-- **Theorem 1(2): the Subset Selection minimum is attained, finite and positive.** -/
theorem CstarSS_attained {k : ℕ} (hk : 2 ≤ k) (hE : 1 < E) :
    (∃ s, (1 ≤ s ∧ s < k) ∧ ∃ μ : StairDesign k E, InSingleLayerFace k s E μ.1 ∧ CU hE μ = CstarSS k hE) ∧
      0 < CstarSS k hE ∧ CstarSS k hE < ⊤ := by
  have hF : kRR hk hE ∈ ssFamily k E := ⟨1, ⟨le_rfl, by omega⟩, kRR_face hk hE⟩
  obtain ⟨μ, ⟨s, hs, hface⟩, hμ⟩ := family_attained (by omega : 0 < k) hE (isClosed_ssFamily k E) ⟨_, hF⟩
  rw [← CstarSS_eq] at hμ
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  refine ⟨⟨s, hs, μ, hface, hμ⟩, hμ ▸ CU_pos (by omega) hE μ, ?_⟩
  rw [CstarSS_eq]
  exact (iInf₂_le _ hF).trans_lt (CU_kRR_ne_top hk hE).lt_top

/-- **Theorem 1(3): binary closed form.** -/
theorem binary_closed_form {ε : ℝ} (hε : 0 < ε) :
    Cstar 2 (Real.one_lt_exp_iff.mpr hε) =
        ENNReal.ofReal (Real.exp (ε / 2) / (Real.exp ε - 1) * V1) ∧
      CstarSS 2 (Real.one_lt_exp_iff.mpr hε) =
        ENNReal.ofReal (Real.exp (ε / 2) / (Real.exp ε - 1) * V1) := by
  have hE := Real.one_lt_exp_iff.mpr hε
  have hval : CU hE (kRR (le_refl 2) hE) = ENNReal.ofReal (Real.exp (ε / 2) / (Real.exp ε - 1) * V1) := by
    rw [CU_kRR (d := 1) le_rfl hE (by norm_num; linarith)]
    have h1 := k2_exact_constant gaussModel hE
    rw [gaussModel_g, gaussModel_V₁] at h1
    rw [show Real.exp (ε / 2) = Real.sqrt (Real.exp ε) by rw [Real.exp_half], ← h1]
  rw [← hval]
  refine Cstar_eq_of_min (le_refl 2) hE fun μ => ?_
  by_cases hid : Identifying (stairCh hE μ)
  swap
  · rw [CU_of_not_identifying hE hid]; exact le_top
  refine le_trans ?_ (CU_ge_vertex (d := 1) le_rfl hE μ 0 hid)
  rw [CU_kRR (d := 1) le_rfl hE (by norm_num; linarith)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hA := vertexPrecision_posDef (d := 1) le_rfl hE μ hid 0
  refine gR_antitone hA (A0_posDef 1 (by linarith)) ?_
  have hE0 : (0:ℝ) < Real.exp ε := by linarith
  have h2 : vertexPrecision 1 (Real.exp ε) μ.1 0 0 0 ≤ A0 1 (Real.exp ε) 0 0 := by
    have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have h3 := μ.2.2 1
    have h0 := μ.2.1
    rw [A0_diag]
    simp only [vertexPrecision, Matrix.of_apply, vertexContrast, staircasePattern]
    rw [hu] at h3 ⊢
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h3 ⊢
    have hs : (0 : Fin 2).succAbove 0 = 1 := rfl
    simp only [hs, staircasePattern] at h3 ⊢
    norm_num at h3 ⊢
    have e1 : μ.1 {0} / Real.exp ε + μ.1 {1} ≤ 1 / Real.exp ε := by
      rw [div_add' _ _ _ hE0.ne', div_le_div_iff_of_pos_right hE0]
      nlinarith [h0 ∅, h0 {0, 1}, h0 {0}, h0 {1}]
    calc (Real.exp ε + 1) * (μ.1 {0} / Real.exp ε + μ.1 {1}) ≤ (Real.exp ε + 1) * (1 / Real.exp ε) := by gcongr
      _ = 1 + (Real.exp ε)⁻¹ := by field_simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; fin_cases i; fin_cases j; simp
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.sub_apply, star_trivial]
    have := sq_nonneg (x 0)
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) this]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
