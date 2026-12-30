import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LdpLimit

/-!
# Theorem 1, part 2: the Subset Selection limit by density of rational designs
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- A single-layer design with commensurable weights `μ_S = c n_S` is realized, up to garbling, by a
regular `s`-uniform multi-design channel. -/
theorem ssRisk_le_of_commensurable {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs : 1 ≤ s ∧ s < k)
    (μ : StairDesign k (Real.exp ε)) (hμ : InSingleLayerFace k s (Real.exp ε) μ.1) {c : ℝ}
    (hc : 0 < c) (N : Finset (Fin k) → ℕ) (hN : ∀ S, μ.1 S = c * N S) (n : ℕ) :
    ssRisk k ε n ≤ minimaxRisk (stairCh (Real.one_lt_exp_iff.mpr hε) μ) n := by
  classical
  have hE := Real.one_lt_exp_iff.mpr hε
  let Q : DMC (Fin k) (Σ S : Finset (Fin k), Fin (N S)) :=
    { trans := fun x y => c * staircasePattern (Real.exp ε) y.1 x
      nonneg := fun x y => mul_nonneg hc.le (staircasePattern_pos hE _ _).le
      sum_one := fun x => by
        rw [Fintype.sum_sigma, ← μ.2.2 x]
        refine Finset.sum_congr rfl fun S _ => ?_
        show ∑ _y : Fin (N S), c * staircasePattern (Real.exp ε) S x = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]; ring }
  let e := (Fintype.equivFin (Σ S : Finset (Fin k), Fin (N S))).symm
  have h1 : IsSubsetSelection (Real.exp ε) s (relabel Q e) := by
    refine ⟨fun y => (e y).1, c, hc, fun y => ?_, fun x y => rfl⟩
    by_contra hcon
    have h2 := hμ.2 _ hcon
    rw [hN] at h2
    have h3 : N (e y).1 = 0 := by
      have := (mul_eq_zero.mp h2).resolve_left hc.ne'
      exact_mod_cast this
    exact absurd (e y).2.2 (by omega)
  have h2 : ssRisk k ε n ≤ minimaxRisk (relabel Q e) n :=
    ((iInf₂_le s hs).trans (iInf_le _ _)).trans (iInf₂_le _ h1)
  refine h2.trans ((relabel_risk Q e n).trans ?_)
  refine minimaxRisk_le_of_garbling _ _ (fun y S => if y.1 = S then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun y => by simp) (fun i S => ?_) n
  rw [Fintype.sum_sigma, Finset.sum_eq_single S]
  · simp only [if_true, one_mul, Q]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    show _ = μ.1 S * staircasePattern (Real.exp ε) S i
    rw [hN]; ring
  · intro T _ hT
    exact Finset.sum_eq_zero fun y _ => by simp only [if_neg hT, zero_mul]
  · simp

/-- Common denominators for finitely many nonnegative rationals. -/
lemma exists_common_denominator {ι : Type*} [Fintype ι] (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : ι → ℕ, ∀ i, ((q i : ℚ) : ℝ) = (m i : ℝ) / N := by
  classical
  let N : ℕ := ∏ i, (q i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  refine ⟨N, hN, fun i => (q i).num.toNat * (N / (q i).den), fun i => ?_⟩
  have hd : (q i).den ∣ N := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := hd
  have hd0 : 0 < (q i).den := (q i).den_pos
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  have h1 : N / (q i).den = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
  have h2 : (((q i).num.toNat : ℕ) : ℝ) = ((q i).num : ℝ) := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq i))
    exact_mod_cast this
  have hd' : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  show ((q i : ℚ) : ℝ) = (((q i).num.toNat * (N / (q i).den) : ℕ) : ℝ) / N
  rw [h1]; push_cast
  rw [h2, hc]; push_cast
  rw [mul_div_mul_right _ _ hc']
  exact Rat.cast_def (q i)

/-- **Density of commensurable designs in each face `𝒰_s`.** -/
theorem exists_commensurable_seq (hk : 0 < k) {E : ℝ} (hE : 1 < E) {s : ℕ}
    (μ : StairDesign k E) (hμ : InSingleLayerFace k s E μ.1) :
    ∃ μs : ℕ → StairDesign k E, Tendsto μs atTop (𝓝 μ) ∧ ∀ j, InSingleLayerFace k s E (μs j).1 ∧
      ∃ (c : ℝ) (N : Finset (Fin k) → ℕ), 0 < c ∧ ∀ S, (μs j).1 S = c * N S := by
  classical
  obtain ⟨ν, hν, hμν⟩ := (singleLayerFace_iff_rationalPolytope hk hE μ.1).mp hμ
  obtain ⟨h0, hcard, hsum, hinc⟩ := hν
  set C : ℝ := (k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ))
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hC : 0 < C := by
    have : 0 ≤ (E - 1) * (s : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg s)
    positivity
  -- a positive gap below the nonzero weights
  obtain ⟨δ₀, hδ₀, hgap⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ S, ν S = 0 ∨ δ₀ ≤ ν S := by
    have hf : ∀ S : Finset (Fin k), ∃ d : ℝ, 0 < d ∧ (ν S = 0 ∨ d ≤ ν S) := fun S => by
      rcases (h0 S).eq_or_lt with h | h
      · exact ⟨1, one_pos, Or.inl h.symm⟩
      · exact ⟨ν S, h, Or.inr le_rfl⟩
    choose d hd1 hd2 using hf
    refine ⟨Finset.univ.inf' Finset.univ_nonempty d, (Finset.lt_inf'_iff _).mpr fun S _ => hd1 S, fun S => ?_⟩
    exact (hd2 S).imp id fun h => (Finset.inf'_le _ (Finset.mem_univ S)).trans h
  have hex : ∀ j : ℕ, ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧
      ∀ S, |((f (ν S) : ℚ) : ℝ) - ν S| < min δ₀ (1 / ((j:ℝ) + 1)) := fun j =>
    exists_rat_linear ν (lt_min hδ₀ (by positivity))
  choose f hf1 hf2 using hex
  have hfq : ∀ j (q : ℚ), f j (q : ℝ) = q := fun j q => by
    have h1 := (f j).map_smul q (1:ℝ)
    rw [hf1, Rat.smul_def, mul_one] at h1
    rw [h1]; simp
  have hfnn : ∀ j S, 0 ≤ f j (ν S) := by
    intro j S
    rcases hgap S with h | h
    · rw [h, map_zero]
    · have h1 := (abs_lt.mp ((hf2 j S).trans_le (min_le_left _ _))).1
      have h2 : (0:ℝ) < (f j (ν S) : ℚ) := by linarith
      exact_mod_cast h2.le
  have hpoly : ∀ j, InRationalLayerPolytope k s fun S => ((f j (ν S) : ℚ) : ℝ) := by
    intro j
    refine ⟨fun S => Rat.cast_nonneg.mpr (hfnn j S), fun S hS => ?_, ?_, fun i => ?_⟩
    · show ((f j (ν S) : ℚ) : ℝ) = 0
      rw [hcard S hS, map_zero, Rat.cast_zero]
    · have h1 : ∑ S, f j (ν S) = 1 := by rw [← map_sum, hsum, hf1]
      show ∑ S, ((f j (ν S) : ℚ) : ℝ) = 1
      exact_mod_cast h1
    · have h1 : ∑ S : Finset (Fin k), (if i ∈ S then f j (ν S) else 0) = (s : ℚ) / k := by
        have h2 : ∀ S : Finset (Fin k), (if i ∈ S then f j (ν S) else 0) = f j (if i ∈ S then ν S else 0) := by
          intro S; split_ifs <;> simp
        simp only [h2]
        rw [← map_sum, hinc i]
        have := hfq j ((s : ℚ) / k)
        push_cast at this; exact this
      have h3 : ((∑ S : Finset (Fin k), (if i ∈ S then f j (ν S) else 0) : ℚ) : ℝ) = ((s : ℚ) / k : ℚ) := by rw [h1]
      push_cast at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hface : ∀ j, InSingleLayerFace k s E fun S => C * ((f j (ν S) : ℚ) : ℝ) := fun j =>
    (singleLayerFace_iff_rationalPolytope hk hE _).mpr ⟨_, hpoly j, fun S => rfl⟩
  refine ⟨fun j => ⟨_, (hface j).1⟩, ?_, fun j => ⟨hface j, ?_⟩⟩
  · rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro S
    rw [hμν S]
    refine Tendsto.const_mul C ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.dist_eq]; exact ((hf2 j S).trans_le (min_le_right _ _)).le
  · obtain ⟨N, hN, m, hm⟩ := exists_common_denominator (fun S => f j (ν S)) (hfnn j)
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    refine ⟨C / N, m, by positivity, fun S => ?_⟩
    show C * ((f j (ν S) : ℚ) : ℝ) = _
    rw [hm S]; ring

/-- **Theorem 1(2), Subset Selection limit.** -/
theorem ss_limit (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * ssRisk k ε n) atTop
      (𝓝 (CstarSS k (Real.one_lt_exp_iff.mpr hε))) := by
  have hE := Real.one_lt_exp_iff.mpr hε
  rw [CstarSS_eq]
  refine family_limit hk hE (isClosed_ssFamily k _) (ssRisk k ε) (fun n => ?_) fun μ hμ => ?_
  · refine le_iInf fun s => le_iInf fun hs => le_iInf fun m => le_iInf₂ fun Q hQ => ?_
    obtain ⟨hL, hface⟩ := ss_refine_face hk hε hs.2 Q hQ
    exact (iInf₂_le (refine2 hk hε Q hL) ⟨s, hs, hface⟩).trans (refine2_risk hk hε Q hL n)
  · by_cases hid : Identifying (stairCh hE μ)
    · obtain ⟨s, hs, hface⟩ := hμ
      obtain ⟨μs, hlim, hprop⟩ := exists_commensurable_seq hk hE μ hface
      have h1 : Tendsto (fun j => CU hE (μs j)) atTop (𝓝 (CU hE μ)) :=
        (CU_continuousAt hk hE hid).tendsto.comp hlim
      refine ge_of_tendsto' h1 fun j => ?_
      obtain ⟨hf, c, N, hc, hN⟩ := hprop j
      rw [← (stair_limit hk hE (μs j)).limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun n =>
        mul_le_mul_right (ssRisk_le_of_commensurable hε hs (μs j) hf hc N hN n) _)
    · unfold CU Cgauss; rw [if_neg hid]; exact le_top

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
