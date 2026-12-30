import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourSymbol

/-!
# Theorem 4(3)-(4): conclusions
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-- Vertex risk value of a staircase design at `e_j`. -/
noncomputable def vVal (E : ℝ) (μ : StairDesign (d + 1) E) (j : Fin (d + 1)) : ℝ :=
  (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * gR (vertexPrecision d E μ.1 j)

lemma Cvert_stair (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (hid : Identifying (stairCh hE μ)) :
    Cvert (stairCh hE μ) = ⨆ j, ENNReal.ofReal (vVal E μ j) := by
  unfold Cvert; rw [if_pos hid]
  exact iSup_congr fun j => gaussV_vertex hd hE μ hid j

lemma vVal_eq (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (hid : Identifying (stairCh hE μ))
    (j : Fin (d + 1)) : vVal E μ j = gR (vertexFisher (stairCh hE μ) j) := by
  rw [vertexFisher_stair hd hE, gR_scale (vertexPrecision_posDef hd hE μ hid j) (scaleFactor_pos (by omega) hE)]
  rfl

/-- If the nonvertex bound is dominated by every vertex, then `C(Q) = C_v(Q)`. -/
theorem CU_eq_Cvert (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E) (hid : Identifying (stairCh hE μ))
    {v : ℝ} (hv : ∀ (p : ProbDist (Fin (d + 1))) i, p.pmf i = 0 → (infoM (stairCh hE μ) p.pmf)⁻¹ i i ≤ v)
    (hvX : ∀ j, ((d : ℝ) - 1) * (Real.sqrt v * V1) ≤ vVal E μ j) : CU hE μ = Cvert (stairCh hE μ) := by
  refine le_antisymm ?_ (Cvert_le_Cgauss (by omega) _)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => vVal E μ j
  rw [Cvert_stair hd hE μ hid]
  exact (CU_le_max hd hE μ hid hj₀ hv (hvX j₀)).trans (le_iSup (fun j => ENNReal.ofReal (vVal E μ j)) j₀)

lemma perm_invariant_diag {A : Matrix (Fin d) (Fin d) ℝ} (hd : 1 ≤ d)
    (hA : ∀ (π : Equiv.Perm (Fin d)) r c, A (π r) (π c) = A r c) (r : Fin d) : A r r = A.trace / d := by
  have hdiag : ∀ r', A r' r' = A r r := fun r' => by
    have := hA (Equiv.swap r r') r r
    rwa [Equiv.swap_apply_left] at this
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `Q(t) = (1 - t) Q₁ ⊕ t Q₂` for four symbols. -/
noncomputable def fourQ (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : StairDesign 4 E :=
  twoLayer (by norm_num : 1 + 1 ≤ 4) hE t ht

lemma layer1_eq_kRR (hE : 1 < E) : (layerD (by norm_num) (by norm_num : 1 ≤ 4) hE : StairDesign 4 E) =
    kRR (by norm_num) hE := Subtype.ext (layerW_one_eq (by norm_num) hE)

lemma fourQ_eq (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    fourQ hE t ht = mixD (kRR (by norm_num) hE) (layer2D hE) t ht := by
  unfold fourQ twoLayer; rw [layer1_eq_kRR]; rfl

lemma fourQ_sym (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : SymWeights (fourQ hE t ht).1 :=
  twoLayer_sym _ hE t ht

lemma fourQ_zero (hE : 1 < E) (h : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) : fourQ hE 0 h = kRR (by norm_num) hE := by
  rw [fourQ_eq]; exact Subtype.ext (funext fun S => by simp [mixD])

lemma fourQ_one (hE : 1 < E) (h : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) : fourQ hE 1 h = layer2D hE := by
  rw [fourQ_eq]; exact Subtype.ext (funext fun S => by simp [mixD])

lemma fourQ_identifying (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Identifying (stairCh hE (fourQ hE t ht)) := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h; rw [fourQ_one]; exact layer2_identifying hE
  · rw [fourQ_eq]; exact mix_identifying (by norm_num) hE _ _ t ht h (kRR_identifying _ hE)

lemma k4_pos (hE : 1 < E) : 0 < k4_a1 E ∧ 0 < k4_g1 E ∧ 0 < k4_a2 E ∧ 0 < k4_g2 E := by
  have h : 0 < E - 1 := by linarith
  have h2 : 0 < E := by linarith
  unfold k4_a1 k4_g1 k4_a2 k4_g2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

lemma mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; linarith
  · have := mul_pos h hb; have := mul_nonneg (sub_nonneg.mpr ht.2) ha.le; linarith

/-- The rare-coordinate vertex precision diagonal is `a(t) = (1-t) a₁ + t a₂`. -/
lemma fourQ_diag (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Fin 4) (r : Fin 3) :
    vertexFisher (stairCh hE (fourQ hE t ht)) j r r = (1 - t) * k4_a1 E + t * k4_a2 E := by
  have hsym := fourQ_sym hE t ht
  rw [vertexFisher_stair (d := 3) (by norm_num) hE, Matrix.smul_apply,
    perm_invariant_diag (by norm_num) (fun π r c => vertexPrecision_perm hsym j π r c),
    trace_vertex_sym_eq (d := 3) (by norm_num) hE hsym]
  have h := twoLayer_sum (by norm_num : 1 + 1 ≤ 4) hE t ht fun s => layerScore 4 s E
  have h' : ∑ s ∈ Finset.range (3 + 2), layerWeight (3 + 1) s E (fourQ hE t ht).1 * layerScore (3 + 1) s E =
      (1 - t) * layerScore 4 1 E + t * layerScore 4 (1 + 1) E := h
  rw [h']
  have h1 : 0 < E - 1 := by linarith
  have h2 : 0 < E := by linarith
  unfold layerScore k4_a1 k4_a2 scaleFactor
  push_cast
  have h3 : (4:ℝ) + (E - 1) * 2 = 2 * (E + 1) := by ring
  have h4 : (4:ℝ) + (E - 1) * 1 = E + 3 := by ring
  have h5 : E + ((4:ℝ) - 1) = E + 3 := by ring
  rw [h3, h4, h5, smul_eq_mul]
  field_simp
  ring

/-- Vertex lower bound `3 V₁ / √a(t)`. -/
lemma fourQ_vertex_ge (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Fin 4) :
    V1 * (3 * (Real.sqrt ((1 - t) * k4_a1 E + t * k4_a2 E))⁻¹) ≤ vVal E (fourQ hE t ht) j := by
  have hid := fourQ_identifying hE t ht
  rw [vVal_eq (d := 3) (by norm_num) hE _ hid]
  have hpd : (vertexFisher (stairCh hE (fourQ hE t ht)) j).PosDef :=
    vertexFisher_posDef (d := 3) (stair_pos hE) (stair_pat hE _) hid j
  refine le_trans (le_of_eq ?_) (gR_lower hpd)
  simp only [fourQ_diag hE t ht]
  simp

/-- Efficient-variance bound `1/γ(t)` at every rare coordinate. -/
lemma fourQ_diag_le (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (p : ProbDist (Fin 4)) (i : Fin 4)
    (hi : p.pmf i = 0) :
    (infoM (stairCh hE (fourQ hE t ht)) p.pmf)⁻¹ i i ≤ 1 / ((1 - t) * k4_g1 E + t * k4_g2 E) := by
  obtain ⟨-, hg1, -, hg2⟩ := k4_pos hE
  refine inv_diag_mix_le (infoM_posDef (stair_pos hE) (stair_pat hE _) (kRR_identifying (k := 4) (by norm_num) hE) p)
    (infoM_posDef (stair_pos hE) (stair_pat hE _) (layer2_identifying hE) p)
    (infoM_posDef (stair_pos hE) (stair_pat hE _) (fourQ_identifying hE t ht) p) ht ?_ hg1 hg2 i ?_
    (layer2_diag_le hE p i hi)
  · rw [fourQ_eq]; exact infoM_mix hE _ _ t ht p
  · refine (kRR_diag_le (d := 3) (by norm_num) hE p i hi).trans (le_of_eq ?_)
    unfold k4_g1; rw [one_div_div]; push_cast; congr 1; ring

/-- Vertex dominance of `Q(t)` whenever `4 a(t) ≤ 9 γ(t)`. -/
lemma fourQ_dominance (hE : 1 < E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : 4 * ((1 - t) * k4_a1 E + t * k4_a2 E) ≤ 9 * ((1 - t) * k4_g1 E + t * k4_g2 E)) :
    CU hE (fourQ hE t ht) = Cvert (stairCh hE (fourQ hE t ht)) := by
  obtain ⟨ha1, hg1, ha2, hg2⟩ := k4_pos hE
  have ha := mix_pos ha1 ha2 ht
  have hg := mix_pos hg1 hg2 ht
  refine CU_eq_Cvert (d := 3) (by norm_num) hE _ (fourQ_identifying hE t ht)
    (fun p i hi => fourQ_diag_le hE t ht p i hi) fun j => le_trans ?_ (fourQ_vertex_ge hE t ht j)
  set a := (1 - t) * k4_a1 E + t * k4_a2 E
  set g := (1 - t) * k4_g1 E + t * k4_g2 E
  have h1 : 2 * Real.sqrt (1 / g) ≤ 3 * (Real.sqrt a)⁻¹ := by
    have e1 : 2 * Real.sqrt (1 / g) = Real.sqrt (4 / g) := by
      rw [show (4:ℝ) / g = 2 ^ 2 * (1 / g) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have e2 : 3 * (Real.sqrt a)⁻¹ = Real.sqrt (9 / a) := by
      rw [show (9:ℝ) / a = 3 ^ 2 * a⁻¹ by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_inv]
    rw [e1, e2]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hg ha]; exact h
  have := mul_le_mul_of_nonneg_left h1 V1_pos.le
  push_cast; linarith

/-- `C_v(Q₁) ≤ 3 V₁ / √γ₁`. -/
lemma fourQ_zero_upper (hE : 1 < E) (h : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    CU hE (fourQ hE 0 h) ≤ ENNReal.ofReal (V1 * (3 * (Real.sqrt (k4_g1 E))⁻¹)) := by
  rw [fourQ_zero]
  refine (global_upper (d := 3) (by norm_num) hE).trans (le_of_eq ?_)
  have hδ : 0 < E - 1 := by linarith
  congr 1
  unfold k4_g1
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hδ.le, inv_div]
  push_cast
  rw [show E + 3 - 1 = E + 2 by ring]; ring

lemma fourQ_tendsto (hE : 1 < E) {T : Type*} {l : Filter T} {f : T → Set.Icc (0:ℝ) 1} {t : Set.Icc (0:ℝ) 1}
    (h : Tendsto f l (𝓝 t)) : Tendsto (fun x => fourQ hE (f x).1 (f x).2) l (𝓝 (fourQ hE t.1 t.2)) := by
  rw [tendsto_subtype_rng]
  refine tendsto_pi_nhds.mpr fun S => ?_
  have h1 : Tendsto (fun x => (f x).1) l (𝓝 t.1) := (continuous_subtype_val.tendsto t).comp h
  exact ((tendsto_const_nhds.sub h1).mul_const _).add (h1.mul_const _)

lemma fourQ_lsc (hE : 1 < E) : LowerSemicontinuous fun t : Set.Icc (0:ℝ) 1 => CU hE (fourQ hE t.1 t.2) :=
  (CU_lsc (k := 4) (by norm_num) hE).comp (g := fun t : Set.Icc (0:ℝ) 1 => fourQ hE t.1 t.2)
    (continuous_iff_continuousAt.mpr fun t => fourQ_tendsto hE (f := id) (t := t) tendsto_id)

/-- Minimum of the vertex risk over `Q(t)`: it is attained, and every minimizer is vertex-dominated. -/
theorem fourQ_min (hE : 1 < E) :
    (∃ t₀ : Set.Icc (0:ℝ) 1, CU hE (fourQ hE t₀.1 t₀.2) = Cvert (stairCh hE (fourQ hE t₀.1 t₀.2)) ∧
      ∀ t : Set.Icc (0:ℝ) 1, Cvert (stairCh hE (fourQ hE t₀.1 t₀.2)) ≤ Cvert (stairCh hE (fourQ hE t.1 t.2))) ∧
    ∀ t₀ : Set.Icc (0:ℝ) 1,
      (∀ t : Set.Icc (0:ℝ) 1, Cvert (stairCh hE (fourQ hE t₀.1 t₀.2)) ≤ Cvert (stairCh hE (fourQ hE t.1 t.2))) →
      CU hE (fourQ hE t₀.1 t₀.2) = Cvert (stairCh hE (fourQ hE t₀.1 t₀.2)) := by
  obtain ⟨ha1, hg1, ha2, hg2⟩ := k4_pos hE
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt E 4 with hE4 | hE4
  · have hall : ∀ t : Set.Icc (0:ℝ) 1, CU hE (fourQ hE t.1 t.2) = Cvert (stairCh hE (fourQ hE t.1 t.2)) := fun t =>
      fourQ_dominance hE _ _ (k4_vertex_dominance_le_4 hE hE4 t.2.1 t.2.2)
    refine ⟨?_, fun t₀ _ => hall t₀⟩
    obtain ⟨t₀, -, ht₀⟩ := (fourQ_lsc hE).lowerSemicontinuousOn Set.univ |>.exists_isMinOn
      ⟨⟨0, h0⟩, Set.mem_univ _⟩ isCompact_univ
    exact ⟨t₀, hall t₀, fun t => by rw [← hall, ← hall]; exact ht₀ (Set.mem_univ t)⟩
  · set T := 6 / ((E + 2) * (E - 3))
    have hT0 : 0 ≤ T := by have : 0 < E - 3 := by linarith
                           positivity
    have hdom : ∀ t : Set.Icc (0:ℝ) 1, t.1 ≤ T → CU hE (fourQ hE t.1 t.2) = Cvert (stairCh hE (fourQ hE t.1 t.2)) :=
      fun t ht => fourQ_dominance hE _ _ (k4_vertex_dominance_gt_4 hE4 t.2.1 ht)
    have h12 : 0 < k4_a1 E - k4_a2 E := by
      have h1 : k4_a1 E - k4_a2 E = (E - 1) ^ 2 * (E - 3) / (3 * E * (E + 3)) := by
        unfold k4_a1 k4_a2; have : E ≠ 0 := by linarith
        have : E + 3 ≠ 0 := by linarith
        field_simp; ring
      rw [h1]; have : 0 < E - 3 := by linarith
      have : 0 < E - 1 := by linarith
      positivity
    have hTeq : T * (k4_a1 E - k4_a2 E) = k4_a1 E - k4_g1 E := by
      rw [show T = (k4_a1 E - k4_g1 E) / (k4_a1 E - k4_a2 E) from (k4_tmax_eq hE4).symm]
      exact div_mul_cancel₀ _ h12.ne'
    -- beyond `T` the vertex risk is strictly above the one of `Q₁`
    have hfar : ∀ t : Set.Icc (0:ℝ) 1, T < t.1 → Cvert (stairCh hE (fourQ hE 0 h0)) < Cvert (stairCh hE (fourQ hE t.1 t.2)) := by
      intro t ht
      have ha := mix_pos ha1 ha2 t.2
      have hlt : (1 - t.1) * k4_a1 E + t.1 * k4_a2 E < k4_g1 E := by nlinarith
      have h1 : V1 * (3 * (Real.sqrt (k4_g1 E))⁻¹) <
          V1 * (3 * (Real.sqrt ((1 - t.1) * k4_a1 E + t.1 * k4_a2 E))⁻¹) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (by norm_num)) V1_pos
        exact inv_strictAnti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_lt_sqrt ha.le hlt)
      have h2 := fourQ_zero_upper hE h0
      refine lt_of_le_of_lt ((Cvert_le_Cgauss (by norm_num) _).trans h2) ?_
      rw [Cvert_stair (d := 3) (by norm_num) hE _ (fourQ_identifying hE _ _)]
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ?_).mpr (h1.trans_le (fourQ_vertex_ge hE t.1 t.2 0)))
        (le_iSup (fun j => ENNReal.ofReal (vVal E (fourQ hE t.1 t.2) j)) 0)
      refine lt_of_lt_of_le ?_ (fourQ_vertex_ge hE t.1 t.2 0)
      exact mul_pos V1_pos (mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr ha)))
    refine ⟨?_, fun t₀ ht₀ => hdom t₀ ?_⟩
    · have hK : IsCompact {t : Set.Icc (0:ℝ) 1 | t.1 ≤ T} :=
        (isClosed_le continuous_subtype_val continuous_const).isCompact
      obtain ⟨t₀, hmem, ht₀⟩ := ((fourQ_lsc hE).lowerSemicontinuousOn _).exists_isMinOn
        (⟨⟨0, h0⟩, hT0⟩ : {t : Set.Icc (0:ℝ) 1 | t.1 ≤ T}.Nonempty) hK
      refine ⟨t₀, hdom t₀ hmem, fun t => ?_⟩
      rw [← hdom t₀ hmem]
      rcases le_or_gt t.1 T with h | h
      · rw [← hdom t h]; exact ht₀ h
      · refine le_trans ?_ (hfar t h).le
        rw [← hdom ⟨0, h0⟩ hT0]; exact ht₀ hT0
    · by_contra hcon
      push Not at hcon
      exact absurd (ht₀ ⟨0, h0⟩) (not_le.mpr (hfar t₀ hcon))

/-! ### All symmetric channels -/

lemma stair_symChannel {k : ℕ} (hE : 1 < E) {μ : StairDesign k E} (h : SymWeights μ.1) : SymChannel (stairCh hE μ) := by
  intro π
  refine ⟨Equiv.finsetCongr π, fun x S => ?_⟩
  show μ.1 (S.map π.toEmbedding) * staircasePattern E (S.map π.toEmbedding) (π x) = μ.1 S * staircasePattern E S x
  rw [h, pattern_map]

/-- A symmetric staircase design is realized by a symmetric `ε`-LDP channel with a finite indexed output. -/
theorem exists_indexed_channel {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (μ : StairDesign k (Real.exp ε))
    (h : SymWeights μ.1) : ∃ (m : ℕ) (Q : DMC (Fin k) (Fin m)), IsEpsLDP ε Q ∧ IsSymmetricChannel Q ∧
      Cgauss Q ≤ CU (Real.one_lt_exp_iff.mpr hε) μ := by
  classical
  let e := (Fintype.equivFin (Finset (Fin k))).symm
  have hE := Real.one_lt_exp_iff.mpr hε
  have h1 : IsEpsLDP ε (relabel (stairCh hE μ) e) :=
    fun x x' y => staircaseChannel_isEpsLDP hε μ.1 μ.2 x x' (e y)
  refine ⟨_, relabel (stairCh hE μ) e, h1, fun π => ?_,
    Cgauss_le_of_risk_le hk (epsLDP_usedPositive h1) (stair_usedPositive hE μ) (relabel_risk _ e)⟩
  obtain ⟨π', hπ'⟩ := stair_symChannel hE h π
  refine ⟨(e.trans π').trans e.symm, fun x y => ?_⟩
  show (stairCh hE μ).trans (π x) (e (e.symm (π' (e y)))) = (stairCh hE μ).trans x (e y)
  rw [Equiv.apply_symm_apply, hπ']

/-- `C_v` is monotone under vertex Fisher dominance. -/
lemma Cvert_mono {α β : Type*} [Fintype α] [Fintype β] {ℓ : α → Fin (d + 1) → ℝ} {a : α → ℝ}
    {ℓ' : β → Fin (d + 1) → ℝ} {a' : β → ℝ} {Q : DMC (Fin (d + 1)) α} {Q' : DMC (Fin (d + 1)) β}
    (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hℓ' : ∀ y x, 0 < ℓ' y x) (hQ' : PatChan ℓ' a' Q')
    (hid' : Identifying Q') (h : ∀ j, (vertexFisher Q' j - vertexFisher Q j).PosSemidef) : Cvert Q' ≤ Cvert Q := by
  by_cases hid : Identifying Q
  · unfold Cvert; rw [if_pos hid, if_pos hid']
    refine iSup_mono fun j => ?_
    rw [gaussV_vertex_gen hℓ hQ hid, gaussV_vertex_gen hℓ' hQ' hid']
    exact ENNReal.ofReal_le_ofReal (gR_antitone (vertexFisher_posDef hℓ hQ hid j) (vertexFisher_posDef hℓ' hQ' hid' j) (h j))
  · unfold Cvert; rw [if_neg hid]; exact le_top

/-- Every symmetric four-symbol channel has vertex risk at least that of some `Q(t)`. -/
theorem four_symmetric_vertex {ε : ℝ} (hε : 0 < ε) {m : ℕ} (Q : DMC (Fin 4) (Fin m)) (hQ : IsEpsLDP ε Q)
    (hsym : IsSymmetricChannel Q) :
    ∃ t : Set.Icc (0:ℝ) 1, Cvert (stairCh (Real.one_lt_exp_iff.mpr hε) (fourQ (Real.one_lt_exp_iff.mpr hε) t.1 t.2)) ≤ Cvert Q := by
  have hE := Real.one_lt_exp_iff.mpr hε
  obtain ⟨s, hs, t, ht, h1, h2, -⟩ := symmetric_adjacent_dominance (d := 3) (by norm_num) hε Q hQ hsym
  obtain ⟨ℓ, a, hℓ, hp⟩ := patChan_of_epsLDP hQ
  have hs2 : s = 1 ∨ s = 2 := by omega
  rcases hs2 with rfl | rfl
  · exact ⟨⟨t, ht⟩, Cvert_mono (d := 3) hℓ hp (stair_pos hE) (stair_pat hE _) (fourQ_identifying hE t ht) h2⟩
  · have ht0 : t = 0 := h1 (by norm_num)
    subst ht0
    have h3 : twoLayer (k := 3 + 1) (s := 2) (by norm_num) hE 0 ht = fourQ hE 1 ⟨zero_le_one, le_rfl⟩ := by
      rw [fourQ_one]; exact Subtype.ext (funext fun S => by simp [twoLayer, mixD, layer2D])
    rw [h3] at h2
    exact ⟨⟨1, zero_le_one, le_rfl⟩, Cvert_mono (d := 3) hℓ hp (stair_pos hE) (stair_pat hE _) (fourQ_identifying hE _ _) h2⟩

/-- **Theorem 4(3).** For `k = 4` and every `ε > 0`, the infimum of `C(Q)` over symmetric `ε`-LDP
channels equals `min_t C_v(Q(t)) = min_t C(Q(t))`; the minima are attained, and every minimizer of the
vertex risk over `Q(t)` attains its global boundary maximum at the vertices. -/
theorem four_symbol_reduction {ε : ℝ} (hε : 0 < ε) :
    let hE := Real.one_lt_exp_iff.mpr hε
    let Cv := fun t : Set.Icc (0:ℝ) 1 => Cvert (stairCh hE (fourQ hE t.1 t.2))
    let C := fun t : Set.Icc (0:ℝ) 1 => CU hE (fourQ hE t.1 t.2)
    (∀ t₀, (∀ t, Cv t₀ ≤ Cv t) → C t₀ = Cv t₀) ∧
    (⨅ (m : ℕ) (Q : DMC (Fin 4) (Fin m)) (_ : IsEpsLDP ε Q) (_ : IsSymmetricChannel Q), Cgauss Q) = ⨅ t, Cv t ∧
    (⨅ t, Cv t) = ⨅ t, C t ∧ ∃ t₀, Cv t₀ = ⨅ t, Cv t ∧ C t₀ = ⨅ t, C t := by
  intro hE Cv C
  obtain ⟨⟨t₀, h1, h2⟩, h3⟩ := fourQ_min hE
  have hmin : Cv t₀ = ⨅ t, Cv t := le_antisymm (le_iInf h2) (iInf_le _ _)
  have hC : C t₀ = ⨅ t, C t := le_antisymm (le_iInf fun t => by
    show CU hE _ ≤ CU hE _
    rw [h1]; exact (h2 t).trans (Cvert_le_Cgauss (by norm_num) _)) (iInf_le _ _)
  refine ⟨h3, le_antisymm ?_ ?_, ?_, t₀, hmin, hC⟩
  · obtain ⟨m, Q, hQ, hs, hle⟩ := exists_indexed_channel (by norm_num) hε (fourQ hE t₀.1 t₀.2) (fourQ_sym hE _ _)
    rw [← hmin]
    refine (iInf₂_le_of_le m Q (iInf₂_le_of_le hQ hs hle)).trans (le_of_eq h1)
  · refine le_iInf fun m => le_iInf fun Q => le_iInf fun hQ => le_iInf fun hs => ?_
    obtain ⟨t, ht⟩ := four_symmetric_vertex hε Q hQ hs
    exact (iInf_le _ t).trans (ht.trans (Cvert_le_Cgauss (by norm_num) Q))
  · rw [← hmin, ← hC]; exact h1.symm

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
