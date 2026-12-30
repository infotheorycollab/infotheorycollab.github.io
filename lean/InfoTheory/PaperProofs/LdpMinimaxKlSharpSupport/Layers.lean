import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEFinal

/-!
# Uniform Subset Selection layers `Q_s`, mixtures, and permutation-invariant designs
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k d : ℕ} {E : ℝ}

/-- Permutation-invariant weights. -/
def SymWeights (μ : Finset (Fin k) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (S : Finset (Fin k)), μ (S.map π.toEmbedding) = μ S

lemma sum_map_perm (π : Equiv.Perm (Fin k)) (f : Finset (Fin k) → ℝ) :
    ∑ S : Finset (Fin k), f (S.map π.toEmbedding) = ∑ S, f S :=
  Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun _ => rfl

lemma pattern_map (π : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (i : Fin k) :
    staircasePattern E (S.map π.toEmbedding) (π i) = staircasePattern E S i := by
  simp [staircasePattern]

/-- Weights of the canonical uniform `s`-Subset Selection channel `Q_s`. -/
noncomputable def layerW (k s : ℕ) (E : ℝ) (S : Finset (Fin k)) : ℝ :=
  if S.card = s then (k : ℝ) / ((k.choose s : ℝ) * (k + (E - 1) * s)) else 0

lemma layerW_sym (s : ℕ) : SymWeights (layerW k s E) := fun π S => by simp [layerW]

/-- The normalization agrees with `c_s = [C(k,s) + δ C(k-1,s-1)]⁻¹`. -/
lemma layerW_const {s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k) (hE : 1 < E) :
    (k : ℝ) / ((k.choose s : ℝ) * (k + (E - 1) * s)) =
      ((k.choose s : ℝ) + (E - 1) * ((k - 1).choose (s - 1) : ℝ))⁻¹ := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h1 : ((k' + 1 : ℕ) : ℝ) * (k'.choose s' : ℝ) = ((k' + 1).choose (s' + 1) : ℝ) * ((s' + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k' s'
  have hc : (0:ℝ) < ((k' + 1).choose (s' + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hsk
  have hk0 : (0:ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
  have hs0 : (0:ℝ) < ((s' + 1 : ℕ) : ℝ) := by positivity
  have hδ : 0 < E - 1 := by linarith
  simp only [Nat.add_sub_cancel]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)]
  linear_combination (E - 1) * h1

lemma layerW_mem {s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k) (hE : 1 < E) :
    InStaircasePolytope k E (layerW k s E) := by
  classical
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hc : (0:ℝ) < (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsk
  have hδ : 0 < E - 1 := by linarith
  have hks : 0 < (k:ℝ) + (E - 1) * s := by positivity
  refine ⟨fun S => by unfold layerW; split_ifs <;> positivity, fun i => ?_⟩
  let f : Fin k → ℝ := fun i => ∑ S, layerW k s E S * staircasePattern E S i
  have hf : ∀ i i', f i = f i' := by
    intro i i'
    simp only [f]
    rw [← sum_map_perm (Equiv.swap i i') fun S => layerW k s E S * staircasePattern E S i']
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [layerW_sym s]
    have := pattern_map (E := E) (Equiv.swap i i') S i
    rw [Equiv.swap_apply_left] at this
    rw [this]
  have hsum : ∑ i, f i = k := by
    simp only [f]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_staircasePattern_eq]
    have h1 : ∀ S : Finset (Fin k), layerW k s E S * ((k:ℝ) + (E - 1) * S.card) =
        if S.card = s then (k:ℝ) / (k.choose s : ℝ) else 0 := by
      intro S; unfold layerW; split_ifs with h
      · rw [h]; field_simp
      · rw [zero_mul]
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (Finset.univ.filter fun S : Finset (Fin k) => S.card = s) = Finset.powersetCard s Finset.univ := by
      ext S; simp [Finset.mem_powersetCard]
    rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    field_simp
  have h3 : ∑ i', f i' = k * f i := by
    rw [Finset.sum_congr rfl fun i' _ => hf i' i]; simp
  rw [h3] at hsum
  have : f i = 1 := by
    have h4 : (k:ℝ) * (f i - 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp h4).resolve_left hk0.ne']
  exact this

/-- The uniform `s`-Subset Selection design `Q_s`. -/
noncomputable def layerD {s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k) (hE : 1 < E) : StairDesign k E :=
  ⟨layerW k s E, layerW_mem hk hsk hE⟩

lemma layerW_one_eq (hk : 1 ≤ k) (hE : 1 < E) : layerW k 1 E = kRRStaircase k E := by
  funext S
  unfold layerW kRRStaircase
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have : (0:ℝ) < k + (E - 1) := by linarith
  split_ifs
  · rw [Nat.choose_one_right, Nat.cast_one, mul_one]
    rw [show E + ((k:ℝ) - 1) = k + (E - 1) by ring]; field_simp
  · rfl

/-- Direct-sum mixture `(1 - t) Q_μ ⊕ t Q_ν`; identical labels are merged. -/
lemma mix_mem {μ ν : Finset (Fin k) → ℝ} (hμ : InStaircasePolytope k E μ) (hν : InStaircasePolytope k E ν)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : InStaircasePolytope k E fun S => (1 - t) * μ S + t * ν S := by
  refine ⟨fun S => add_nonneg (mul_nonneg (by linarith) (hμ.1 S)) (mul_nonneg h0 (hν.1 S)), fun i => ?_⟩
  simp only [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, hν.2]; ring

/-- The mixture design. -/
noncomputable def mixD (μ ν : StairDesign k E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : StairDesign k E :=
  ⟨fun S => (1 - t) * μ.1 S + t * ν.1 S, mix_mem μ.2 ν.2 ht.1 ht.2⟩

lemma layerWeight_mix (μ ν : Finset (Fin k) → ℝ) (t : ℝ) (s : ℕ) :
    layerWeight k s E (fun S => (1 - t) * μ S + t * ν S) =
      (1 - t) * layerWeight k s E μ + t * layerWeight k s E ν := by
  unfold layerWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

lemma vertexPrecision_mix (μ ν : Finset (Fin (d + 1)) → ℝ) (t : ℝ) (j : Fin (d + 1)) :
    vertexPrecision d E (fun S => (1 - t) * μ S + t * ν S) j =
      (1 - t) • vertexPrecision d E μ j + t • vertexPrecision d E ν j := by
  rw [vertexPrecision_eq_sum, vertexPrecision_eq_sum, vertexPrecision_eq_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring

lemma layerWeight_of_face {s r : ℕ} {μ : Finset (Fin k) → ℝ} (h : ∀ S : Finset (Fin k), S.card ≠ s → μ S = 0)
    (hr : r ≠ s) : layerWeight k r E μ = 0 := by
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [h S (by rw [(Finset.mem_filter.mp hS).2]; exact hr), zero_mul]

lemma layerWeight_face_self {s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k) {μ : Finset (Fin k) → ℝ}
    (hμ : InStaircasePolytope k E μ) (h : ∀ S : Finset (Fin k), S.card ≠ s → μ S = 0) :
    layerWeight k s E μ = 1 := by
  have h1 := sum_layerWeight_eq_one hk hμ
  rwa [Finset.sum_eq_single s (fun r _ hr => layerWeight_of_face h hr)
    (fun h2 => absurd (Finset.mem_range.mpr (by omega)) h2)] at h1

lemma layerW_off (s : ℕ) (S : Finset (Fin k)) (h : S.card ≠ s) : layerW k s E S = 0 := if_neg h

/-- For permutation-invariant weights all vertex traces coincide. -/
theorem trace_vertex_sym {μ : Finset (Fin (d + 1)) → ℝ} (hsym : SymWeights μ) (j j' : Fin (d + 1)) :
    (vertexPrecision d E μ j).trace = (vertexPrecision d E μ j').trace := by
  have h : ∀ j, (vertexPrecision d E μ j).trace =
      ∑ S, (E + d) * μ S / staircasePattern E S j * (if j ∈ S then (d + 1 : ℝ) - S.card else (S.card : ℝ)) := by
    intro j
    rw [vertexPrecision_eq_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, ← sum_contrast_sq]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by simp [sq]
  rw [h, h, ← sum_map_perm (Equiv.swap j j')]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 := pattern_map (E := E) (Equiv.swap j j') S j'
  rw [Equiv.swap_apply_right] at h1
  have h2 : j ∈ S.map (Equiv.swap j j').toEmbedding ↔ j' ∈ S := by simp
  rw [hsym, h1, Finset.card_map]
  simp only [h2]

lemma trace_vertex_eq_avg {μ : Finset (Fin (d + 1)) → ℝ} (hsym : SymWeights μ) (j : Fin (d + 1)) :
    (vertexPrecision d E μ j).trace =
      (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (vertexPrecision d E μ j).trace := by
  rw [Finset.sum_congr rfl fun j' _ => trace_vertex_sym hsym j' j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Upper bound for `C(μ)` from the vertices and a uniform rare-coordinate variance bound. -/
theorem CU_le_max (hd : 1 ≤ d) (hE : 1 < E) (μ : StairDesign (d + 1) E)
    (hid : Identifying (stairCh hE μ)) {X v : ℝ}
    (hX : ∀ j, (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * gR (vertexPrecision d E μ.1 j) ≤ X)
    (hv : ∀ (p : ProbDist (Fin (d + 1))) i, p.pmf i = 0 → (infoM (stairCh hE μ) p.pmf)⁻¹ i i ≤ v)
    (hvX : ((d : ℝ) - 1) * (Real.sqrt v * V1) ≤ X) : CU hE μ ≤ ENNReal.ofReal X := by
  classical
  unfold CU Cgauss
  rw [if_pos hid]
  refine iSup_le fun p => iSup_le fun hne => ?_
  obtain ⟨j, hj⟩ := exists_not_mem_zeroSet p
  by_cases hve : ∀ i, i ≠ j → p.pmf i = 0
  · have hp : p = vertex j := by
      refine ProbDist.ext' (funext fun i => ?_)
      by_cases h : i = j
      · subst h
        have h1 := p.sum_one
        rw [Finset.sum_eq_single i (fun b _ hb => hve b hb) (by simp)] at h1
        rw [h1]; simp [vertex]
      · rw [hve i h]; simp [vertex, h]
    rw [hp, gaussV_vertex hd hE μ hid j]
    exact ENNReal.ofReal_le_ofReal (hX j)
  · push Not at hve
    obtain ⟨i₁, hi₁, hi₂⟩ := hve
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
    have hci : ∀ i : zeroSet p.pmf, scalarV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf) i i) ≤
        ENNReal.ofReal (Real.sqrt v * V1) := by
      intro i
      rw [scalarV_eq hS.diag_pos, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_V1]
      gcongr
      exact hv p i (mem_zeroSet.mp i.2)
    have hcV : 0 ≤ Real.sqrt v * V1 := mul_nonneg (Real.sqrt_nonneg _) V1_pos.le
    calc gaussV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf))
        ≤ ∑ i, scalarV (covZ (stairCh hE μ) p.pmf (zeroSet p.pmf) i i) := gaussV_le_sum hS.posSemidef
      _ ≤ ∑ _i : zeroSet p.pmf, ENNReal.ofReal (Real.sqrt v * V1) := Finset.sum_le_sum fun i _ => hci i
      _ = ENNReal.ofReal ((zeroSet p.pmf).card * (Real.sqrt v * V1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((d : ℝ) - 1) * (Real.sqrt v * V1)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hcV)
          have h1 : (((zeroSet p.pmf).card : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          rwa [Nat.cast_sub hd, Nat.cast_one] at h1
      _ ≤ _ := ENNReal.ofReal_le_ofReal hvX

/-- `M(p, Q_μ)` is linear in `μ`. -/
lemma infoM_mix (hE : 1 < E) (μ ν : StairDesign k E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (p : ProbDist (Fin k)) :
    infoM (stairCh hE (mixD μ ν t ht)) p.pmf =
      (1 - t) • infoM (stairCh hE μ) p.pmf + t • infoM (stairCh hE ν) p.pmf := by
  ext i i'
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, infoM_pat (stair_pos hE) (stair_pat hE _),
    infoM_pat (stair_pos hE) (stair_pat hE _), infoM_pat (stair_pos hE) (stair_pat hE _), smul_eq_mul,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by simp only [mixD]; ring

lemma mix_identifying (hk : 0 < k) (hE : 1 < E) (μ ν : StairDesign k E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ht1 : t < 1) (hid : Identifying (stairCh hE μ)) : Identifying (stairCh hE (mixD μ ν t ht)) := by
  rw [identifying_iff] at hid ⊢
  intro b hb
  refine hid b fun S => ?_
  have h1 := hb S
  rw [(stair_pat hE _).marg] at h1 ⊢
  rcases mul_eq_zero.mp h1 with h | h
  · have h2 : 0 ≤ (1 - t) * μ.1 S := mul_nonneg (by linarith) (μ.2.1 S)
    have h3 : 0 ≤ t * ν.1 S := mul_nonneg ht.1 (ν.2.1 S)
    have h4 : (1 - t) * μ.1 S + t * ν.1 S = 0 := h
    have h5 : (1 - t) * μ.1 S = 0 := by linarith
    rw [(mul_eq_zero.mp h5).resolve_left (by linarith), zero_mul]
  · rw [h, mul_zero]

/-- Rare efficient variance of a mixture is at most `(1-t)⁻¹` times that of the first component. -/
lemma mix_diag_le (hk : 0 < k) (hE : 1 < E) (μ ν : StairDesign k E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ht1 : t < 1) (hid : Identifying (stairCh hE μ)) (p : ProbDist (Fin k)) (i : Fin k) :
    (infoM (stairCh hE (mixD μ ν t ht)) p.pmf)⁻¹ i i ≤ (1 - t)⁻¹ * (infoM (stairCh hE μ) p.pmf)⁻¹ i i := by
  have h1 := infoM_posDef (stair_pos hE) (stair_pat hE μ) hid p
  have h2 := infoM_posDef (stair_pos hE) (stair_pat hE _) (mix_identifying hk hE μ ν t ht ht1 hid) p
  have h3 : (infoM (stairCh hE (mixD μ ν t ht)) p.pmf - (1 - t) • infoM (stairCh hE μ) p.pmf).PosSemidef := by
    rw [infoM_mix, add_sub_cancel_left]
    exact (infoM_posSemidef (stair_pos hE) (stair_pat hE ν) p).smul ht.1
  have h4 := inv_sub_inv_posSemidef (h1.smul (by linarith : 0 < 1 - t)) h2 h3
  have h5 := h4.diag_nonneg (i := i)
  rw [inv_smul_pos h1 (by linarith : 0 < 1 - t), Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h5
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
