import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.OuterBlindnessFlagMI

/-!
# Theorem 3(3) (`thm:outer-blind`) and Corollary 1 (`cor:hires-dichotomy`):
# Flag-Masked Classical Berger–Tung Outer Bound Blindness and High-Resolution Dichotomy
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-- Lower bound `SLB(D, D) ≤ R₁ + R₂` for every `(R₁, R₂)` in the classical Berger–Tung outer region. -/
lemma bt_outer_slb_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (D : ℝ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungOuterRegion (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D D ∧
      s = R₁ + R₂ }) :
    slb p D D ≤ s := by
  rcases hs with ⟨R₁, R₂, ⟨_, _, m, w, r₁, r₂, δ₁, δ₂, hw0, hw1, hmem, hr1, hr2, hd1, hd2⟩, rfl⟩
  have hcomp : ∀ i : Fin m, ∃ d1 d2 : ℝ,
      0 ≤ d1 ∧ d1 ≤ 1 / 2 ∧ d1 ≤ δ₁ i ∧ 0 ≤ d2 ∧ d2 ≤ 1 / 2 ∧ d2 ≤ δ₂ i ∧
      slb p d1 d2 ≤ r₁ i + r₂ i := by
    intro i
    obtain ⟨_, _, kU₁, kU₂, Q, g₁, g₂, hmarg, _, _, hgd1, hgd2, _, _, hsum⟩ := hmem i
    let Q3 := Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
    have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
      dsimp only [Q3]; rw [map_comp_eq]; exact hmarg
    have hfs := sum_rate_fano_slack_lower hp0.le (by linarith) Q3 hmarg3
    have hmi : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) = Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) := by
      dsimp only [Q3]; rw [map_comp_eq]; rfl
    rw [hmi] at hfs
    let P₁ := Q3.map (fun t => (t.1, t.2.2))
    let P₂ := Q3.map (fun t => (t.2.1, t.2.2))
    have h1 : expectedMapErr P₁ ≤ δ₁ i := by
      have h := expectedMapErr_le_decoder P₁ g₁
      have heq : ∑ xu : Bool × (Fin kU₁ × Fin kU₂), P₁.pmf xu * binHamming.dist xu.1 (g₁ xu.2) =
          ∑ t, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2)) := by
        dsimp only [P₁, Q3]; rw [map_comp_eq, ← sum_pmf_mul_comp]; rfl
      linarith
    have h2 : expectedMapErr P₂ ≤ δ₂ i := by
      have h := expectedMapErr_le_decoder P₂ g₂
      have heq : ∑ xu : Bool × (Fin kU₁ × Fin kU₂), P₂.pmf xu * binHamming.dist xu.1 (g₂ xu.2) =
          ∑ t, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2)) := by
        dsimp only [P₂, Q3]; rw [map_comp_eq, ← sum_pmf_mul_comp]; rfl
      linarith
    exact ⟨expectedMapErr P₁, expectedMapErr P₂,
      (expectedMapErr_mem_Icc P₁).1, (expectedMapErr_mem_Icc P₁).2, h1,
      (expectedMapErr_mem_Icc P₂).1, (expectedMapErr_mem_Icc P₂).2, h2,
      by linarith [sizeBiasedKL_nonneg P₁, sizeBiasedKL_nonneg P₂, condMutualInfo_nonneg Q3]⟩
  choose d1 d2 hd1_0 hd1_h hd1_le hd2_0 hd2_h hd2_le hslb_i using hcomp
  have hjensen : ∀ f : Fin m → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) 1) →
      ∑ i : Fin m, w i * binaryEntropy (f i) ≤ binaryEntropy (∑ i : Fin m, w i * f i) := by
    intro f hf
    have havg0 : 0 ≤ ∑ i : Fin m, w i * f i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hf i).1
    have havg1 : ∑ i : Fin m, w i * f i ≤ 1 := by
      calc ∑ i : Fin m, w i * f i ≤ ∑ i : Fin m, w i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hw0 i)
        _ = 1 := by simp [hw1]
    have hconc := Real.strictConcave_binEntropy.concaveOn.le_map_sum (fun i _ => hw0 i) hw1 (fun i _ => hf i)
    simp only [smul_eq_mul] at hconc
    rw [binaryEntropy_eq_binEntropy havg0 havg1]
    have hsum_eq : ∑ i : Fin m, w i * binaryEntropy (f i) =
        (∑ i : Fin m, w i * Real.binEntropy (f i)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [binaryEntropy_eq_binEntropy (hf i).1 (hf i).2, mul_div_assoc]
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right hconc (Real.log_pos one_lt_two).le
  have hD1_avg : ∑ i : Fin m, w i * d1 i ≤ D :=
    le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd1_le i) (hw0 i)) hd1
  have hD2_avg : ∑ i : Fin m, w i * d2 i ≤ D :=
    le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd2_le i) (hw0 i)) hd2
  have hD1_0 : 0 ≤ ∑ i : Fin m, w i * d1 i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hd1_0 i)
  have hD2_0 : 0 ≤ ∑ i : Fin m, w i * d2 i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hd2_0 i)
  have hh1 : ∑ i : Fin m, w i * binaryEntropy (d1 i) ≤ binaryEntropy D :=
    le_trans (hjensen d1 (fun i => ⟨hd1_0 i, by linarith [hd1_h i]⟩))
      (binaryEntropy_strictMonoOn.monotoneOn ⟨hD1_0, by linarith⟩ ⟨hD0, hD1⟩ hD1_avg)
  have hh2 : ∑ i : Fin m, w i * binaryEntropy (d2 i) ≤ binaryEntropy D :=
    le_trans (hjensen d2 (fun i => ⟨hd2_0 i, by linarith [hd2_h i]⟩))
      (binaryEntropy_strictMonoOn.monotoneOn ⟨hD2_0, by linarith⟩ ⟨hD0, hD1⟩ hD2_avg)
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hslb_i i) (hw0 i)
  simp_rw [slb, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw1, one_mul] at hsum_le
  unfold slb
  linarith

set_option maxHeartbeats 800000 in
/-- Individual rate bound `I(X₁, X₂; U₁, U₂) / 2 ≤ I(X₁; U₁)` for `flagMaskedDist` at small `D`. -/
lemma flagMaskedDist_rate1_ge {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hD_le1 : D ≤ p * (1 - p) / 32)
    (hD_le2 : D ≤ p * invBinaryEntropy (min ((1 - binaryEntropy p) / 4) (1 / 2)) / 2)
    (hD_le3 : D ≤ ((1 - binaryEntropy p) / 4) / 4)
    (hDlt : D < 1 / 2) (hq_lt : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p) :
    let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hq_lt hΔ0
    mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) / 2 ≤
      mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set α₁ := D * (1 - binaryConv p' D) / p
  set q00_0 := (1 - p') * (1 - D) ^ 2 / (1 - p)
  set q00_1 := p' * (1 - D) ^ 2 / p
  set s0 := Δ / q00_0
  set s1 := Δ / q00_1
  set a := (1 - D) ^ 2
  set gap_I := (1 - binaryEntropy p) / 4
  set δ_gap := invBinaryEntropy (min gap_I (1 / 2))
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hq_lt hΔ0
  have h1p_pos : 0 < 1 - p := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hp'_ge : p / 2 ≤ p' := by dsimp only [p']; rw [le_div_iff₀ h12q]; nlinarith [show q ≤ 2 * D by dsimp only [q]; nlinarith]
  have hp'_lt : p' < p := by dsimp only [p']; rw [div_lt_iff₀ h12q]; nlinarith [show 0 < q by dsimp only [q]; nlinarith]
  have hhp_lt : binaryEntropy p < 1 := by
    have := binaryEntropy_strictMonoOn ⟨hp0.le, hp1.le⟩ ⟨by norm_num, le_rfl⟩ hp1
    rwa [binaryEntropy_half] at this
  have hgap_pos : 0 < gap_I := by dsimp only [gap_I]; linarith
  have hδ_gap_mem : 0 ≤ δ_gap ∧ δ_gap ≤ 1 / 2 :=
    invBinaryEntropy_mem_Icc (le_min hgap_pos.le (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
  have hδ_gap_pos : 0 < δ_gap := by
    refine lt_of_le_of_ne hδ_gap_mem.1 fun h0 => ?_
    have hb : binaryEntropy δ_gap = min gap_I (1 / 2) :=
      binaryEntropy_invBinaryEntropy (le_min hgap_pos.le (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
    have hbin0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
    rw [← h0, hbin0] at hb
    linarith [lt_min hgap_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hq00_0_ge : 1 / 4 ≤ q00_0 := by dsimp only [q00_0]; rw [le_div_iff₀ h1p_pos]; nlinarith
  have hq00_1_ge : 1 / 8 ≤ q00_1 := by dsimp only [q00_1]; rw [le_div_iff₀ hp0]; nlinarith
  have hΔ_le : Δ ≤ D / (p * (1 - p)) := by
    dsimp only [Δ]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hp0 h1p_pos).le
    have : 0 ≤ binaryConv p' D := by unfold binaryConv; nlinarith
    nlinarith
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have hpd : binaryConv p' D < p := by
      have hconv : binaryConv p' q = p := by
        unfold binaryConv; have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'; linarith
      have : D < q := by dsimp only [q]; nlinarith
      unfold binaryConv at hconv ⊢; nlinarith
    exact div_pos (mul_pos hD0 (by linarith)) (mul_pos hp0 h1p_pos)
  have hD_pp : D / (p * (1 - p)) ≤ 1 / 32 := by rw [div_le_iff₀ (mul_pos hp0 h1p_pos)]; linarith
  have hs0_le : 2 * s0 ≤ 1 / 4 := by dsimp only [s0]; rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < q00_0)]; linarith
  have hs1_le : s1 ≤ 1 / 4 := by dsimp only [s1]; rw [div_le_iff₀ (by linarith : 0 < q00_1)]; linarith
  have hQ_marg := flagMaskedDist_marg hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith)
  have hU1 : ∀ (u₁ : Fin 4) (x₁ x₂ : Bool),
      (Q.map (fun t => (t.2.2.1, t.2.1, t.1))).pmf (u₁, x₂, x₁) =
        (dsbsDist p hp0.le (by linarith)).pmf (x₁, x₂) *
          flagMaskedCondU1 Δ α₁ (xor (fin4EquivBoolPair u₁).1 x₁) (fin4EquivBoolPair u₁).2 :=
    flagMaskedDist_u1_cond_pmf hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith)
  have hX1U1_pmf : ∀ (x₁ : Bool) (u₁ : Fin 4),
      (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) =
        (1 / 2) * flagMaskedCondU1 Δ α₁ (xor (fin4EquivBoolPair u₁).1 x₁) (fin4EquivBoolPair u₁).2 := by
    intro x₁ u₁
    have h1 : (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) =
        ∑ x₂ : Bool, (Q.map (fun t => (t.2.2.1, t.2.1, t.1))).pmf (u₁, x₂, x₁) := by
      classical
      have hL : (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) = ∑ x₂ : Bool, ∑ u₂ : Fin 4, Q.pmf (x₁, x₂, u₁, u₂) := by
        unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x₁]
        · refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single u₁]
          · refine Finset.sum_congr rfl fun u₂ _ => by simp
          · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₁ _ hy₁
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Prod.mk.injEq, hy₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∀ x₂ : Bool, (Q.map (fun t => (t.2.2.1, t.2.1, t.1))).pmf (u₁, x₂, x₁) = ∑ u₂ : Fin 4, Q.pmf (x₁, x₂, u₁, u₂) := by
        intro x₂; unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single u₁]
            · refine Finset.sum_congr rfl fun u₂ _ => by simp
            · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₁ _ hy₁
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Prod.mk.injEq, hy₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL]; exact Finset.sum_congr rfl fun x₂ _ => (hR x₂).symm
    rw [h1]
    simp_rw [hU1, ← Finset.sum_mul]
    have : ∑ x₂ : Bool, (dsbsDist p hp0.le (by linarith)).pmf (x₁, x₂) = 1 / 2 := by
      cases x₁ <;> simp [Fintype.sum_bool, dsbsDist] <;> ring
    rw [this]
  have hH_X1 : shannonEntropy (Q.map (fun t => (t.1, t.2.2.1))).fst = 1 := by
    have : (Q.map (fun t => (t.1, t.2.2.1))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
      refine probDist_ext fun x₁ => ?_
      have h1 : (Q.map (fun t => (t.1, t.2.2.1))).fst = (dsbsDist p hp0.le (by linarith)).fst := by
        rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst, ← hQ_marg, map_comp_eq]; rfl
      rw [h1]; cases x₁ <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
    rw [this, shannonEntropy_bernoulli, binaryEntropy_half]
  have hmi_eq : mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) =
      1 - condEntropy (Q.map (fun t => (t.1, t.2.2.1))) := by
    unfold mutualInfo condEntropy; rw [hH_X1]; ring
  change mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) / 2 ≤
    mutualInfo (Q.map (fun t => (t.1, t.2.2.1)))
  rw [hmi_eq, condEntropy_eq_expected_binaryEntropy]
  set P1U := Q.map (fun t => (t.1, t.2.2.1))
  have hα1_pos : 0 < α₁ := by
    dsimp only [α₁]
    have : binaryConv p' D < 1 := by unfold binaryConv; nlinarith
    exact div_pos (mul_pos hD0 (by linarith)) hp0
  have hα1_le : α₁ ≤ D / p := by
    dsimp only [α₁]
    have : 0 ≤ binaryConv p' D := by unfold binaryConv; nlinarith
    exact div_le_div_of_nonneg_right (by nlinarith) hp0.le
  have hΔ_lt_half : Δ < 1 / 2 := by linarith
  have hα1_div_le : α₁ / (1 - Δ) ≤ δ_gap := by
    calc α₁ / (1 - Δ) ≤ (D / p) / (1 / 2) := div_le_div₀ (by positivity) hα1_le (by norm_num) (by linarith)
      _ = 2 * D / p := by ring
      _ ≤ δ_gap := by rw [div_le_iff₀ hp0]; linarith
  have hsum_ce : ∑ u₁ : Fin 4, P1U.snd.pmf u₁ * binaryEntropy (condMapErr P1U u₁) ≤ gap_I := by
    have h1Δ : 0 < 1 - Δ := by linarith
    have hα_lt : α₁ ≤ 1 - α₁ - Δ := by
      have : α₁ / (1 - Δ) ≤ 1 / 2 := le_trans hα1_div_le hδ_gap_mem.2
      rw [div_le_iff₀ h1Δ] at this; linarith
    have hsnd_val : ∀ u₁ : Fin 4, P1U.snd.pmf u₁ = P1U.pmf (false, u₁) + P1U.pmf (true, u₁) := by
      intro u₁; unfold ProbDist.snd; simp [add_comm]
    have hterm : ∀ u₁ : Fin 4,
        P1U.snd.pmf u₁ * binaryEntropy (condMapErr P1U u₁) ≤
          (if (fin4EquivBoolPair u₁).2 = true then ((1 - Δ) / 2) * binaryEntropy (α₁ / (1 - Δ)) else 0) := by
      intro u₁; fin_cases u₁
      · have hf : P1U.pmf (false, 0) = Δ / 2 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]; ring
        have ht : P1U.pmf (true, 0) = 0 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]
        have hmin : min (P1U.pmf (false, 0)) (P1U.pmf (true, 0)) = 0 := by rw [hf, ht]; exact min_eq_right (by linarith)
        have hc : condMapErr P1U 0 = 0 := by unfold condMapErr; simp [hmin]
        change P1U.snd.pmf 0 * binaryEntropy (condMapErr P1U 0) ≤ _
        simp [fin4EquivBoolPair, hc, binaryEntropy, negPLogP, log2]
      · have hf : P1U.pmf (false, 1) = α₁ / 2 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]; ring
        have ht : P1U.pmf (true, 1) = (1 - α₁ - Δ) / 2 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]; ring
        have hs : P1U.snd.pmf 1 = (1 - Δ) / 2 := by rw [hsnd_val 1, hf, ht]; ring
        have hc : condMapErr P1U 1 = α₁ / (1 - Δ) := by
          unfold condMapErr; rw [hs, if_neg (by linarith), hf, ht, min_eq_left (by linarith)]
          field_simp [h1Δ.ne']
        change P1U.snd.pmf 1 * binaryEntropy (condMapErr P1U 1) ≤ _
        simp [fin4EquivBoolPair, hs, hc]
      · have hf : P1U.pmf (false, 2) = 0 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]
        have ht : P1U.pmf (true, 2) = Δ / 2 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]; ring
        have hmin : min (P1U.pmf (false, 2)) (P1U.pmf (true, 2)) = 0 := by rw [hf, ht]; exact min_eq_left (by linarith)
        have hc : condMapErr P1U 2 = 0 := by unfold condMapErr; simp [hmin]
        change P1U.snd.pmf 2 * binaryEntropy (condMapErr P1U 2) ≤ _
        simp [fin4EquivBoolPair, hc, binaryEntropy, negPLogP, log2]
      · have hf : P1U.pmf (false, 3) = (1 - α₁ - Δ) / 2 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]; ring
        have ht : P1U.pmf (true, 3) = α₁ / 2 := by rw [hX1U1_pmf]; simp [fin4EquivBoolPair, flagMaskedCondU1]; ring
        have hs : P1U.snd.pmf 3 = (1 - Δ) / 2 := by rw [hsnd_val 3, hf, ht]; ring
        have hc : condMapErr P1U 3 = α₁ / (1 - Δ) := by
          unfold condMapErr; rw [hs, if_neg (by linarith), hf, ht, min_eq_right (by linarith)]
          field_simp [h1Δ.ne']
        change P1U.snd.pmf 3 * binaryEntropy (condMapErr P1U 3) ≤ _
        simp [fin4EquivBoolPair, hs, hc]
    have hsum_le := Finset.sum_le_sum fun u₁ (_ : u₁ ∈ Finset.univ) => hterm u₁
    simp only [Fin.sum_univ_four, fin4EquivBoolPair, Equiv.coe_fn_mk, ↓reduceIte,
      Bool.false_eq_true, zero_add, add_zero] at hsum_le
    have hbin_le : binaryEntropy (α₁ / (1 - Δ)) ≤ gap_I := by
      have h1 : binaryEntropy (α₁ / (1 - Δ)) ≤ binaryEntropy δ_gap :=
        binaryEntropy_strictMonoOn.monotoneOn ⟨by positivity, le_trans hα1_div_le hδ_gap_mem.2⟩
          ⟨hδ_gap_pos.le, hδ_gap_mem.2⟩ hα1_div_le
      have h2 : binaryEntropy δ_gap = min gap_I (1 / 2) :=
        binaryEntropy_invBinaryEntropy (le_min hgap_pos.le (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
      linarith [min_le_left gap_I (1 / 2)]
    have hbin_nn : 0 ≤ binaryEntropy (α₁ / (1 - Δ)) :=
      binaryEntropy_nonneg (by positivity) (by linarith [le_trans hα1_div_le hδ_gap_mem.2])
    have hhalf_sum : ((1 - Δ) / 2) * binaryEntropy (α₁ / (1 - Δ)) +
        ((1 - Δ) / 2) * binaryEntropy (α₁ / (1 - Δ)) =
        (1 - Δ) * binaryEntropy (α₁ / (1 - Δ)) := by ring
    have hle1 : (1 - Δ) * binaryEntropy (α₁ / (1 - Δ)) ≤ 1 * gap_I :=
      mul_le_mul (by linarith [hΔ_pos]) hbin_le hbin_nn zero_le_one
    rw [Fin.sum_univ_four]
    linarith [hsum_le, hhalf_sum, hle1]
  have hexcess_small : mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) - slb p D D ≤ 2 * gap_I := by
    rw [flagMaskedDist_mi_exact hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith) hΔ_pos hs0_le hs1_le]
    change (1 - p') * (binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0)) +
      p' * (binaryEntropy (a * s1) - a * binaryEntropy s1) ≤ 2 * gap_I
    have ha0 : 0 < a := sq_pos_of_pos (by linarith : 0 < 1 - D)
    have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith
    have hs0_pos : 0 < s0 := div_pos hΔ_pos (lt_of_lt_of_le (by norm_num) hq00_0_ge)
    have hs1_pos : 0 < s1 := div_pos hΔ_pos (lt_of_lt_of_le (by norm_num) hq00_1_ge)
    have hl1 := (h_scale_bound ha0 ha1 (by linarith [hs0_pos] : 0 ≤ 2 * s0) (by linarith [hs0_le] : 2 * s0 < 1)).2
    have hl2 := (h_scale_bound ha0 ha1 hs1_pos.le (by linarith [hs1_le] : s1 < 1)).2
    have h1a : 1 - a ≤ 2 * D := by dsimp only [a]; linarith [sq_nonneg D]
    have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have hlog1 : log2 (1 / (1 - 2 * s0)) ≤ 1 := by
      unfold log2; rw [div_le_one (Real.log_pos one_lt_two)]
      exact Real.log_le_log (div_pos one_pos (by linarith [hs0_le])) (by rw [div_le_iff₀ (by linarith [hs0_le])]; linarith [hs0_le])
    have hlog2' : log2 (1 / (1 - s1)) ≤ 1 := by
      unfold log2; rw [div_le_one (Real.log_pos one_lt_two)]
      exact Real.log_le_log (div_pos one_pos (by linarith [hs1_le])) (by rw [div_le_iff₀ (by linarith [hs1_le])]; linarith [hs1_le])
    have h1 : binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0) ≤ 2 * D := by
      rw [show 2 * a * s0 = a * (2 * s0) by ring]
      calc _ ≤ (1 - a) * log2 (1 / (1 - 2 * s0)) := hl1
        _ ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left hlog1 h1a_nn
        _ ≤ 2 * D := by linarith [h1a]
    have h2 : binaryEntropy (a * s1) - a * binaryEntropy s1 ≤ 2 * D := by
      calc _ ≤ (1 - a) * log2 (1 / (1 - s1)) := hl2
        _ ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left hlog2' h1a_nn
        _ ≤ 2 * D := by linarith [h1a]
    have hA : (1 - p') * (binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0)) ≤ (1 - p') * (2 * D) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [hp'_lt, hp1])
    have hB : p' * (binaryEntropy (a * s1) - a * binaryEntropy s1) ≤ p' * (2 * D) :=
      mul_le_mul_of_nonneg_left h2 (by linarith [hp'_ge, hp0])
    linarith [hA, hB, show (1 - p') * (2 * D) + p' * (2 * D) = 2 * D by ring, hD_le3]
  have hD_h_nn : 0 ≤ binaryEntropy D := binaryEntropy_nonneg hD0.le (by linarith)
  unfold slb at hexcess_small
  dsimp only [gap_I] at hsum_ce hexcess_small
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 3(3)** (`thm:outer-blind`):
    For every `p ∈ (0, 1/2)`, there exist `D₂ > 0` and `C > 0` such that for all `D ∈ (0, D₂]`,
    there is an explicit symmetric 4-ary auxiliary pair `(U₁, U₂) ∈ Fin 4 × Fin 4` in
    `bergerTungOuterBound` achieving `D₁ = D₂ = D` and symmetric rate `I(X₁, X₂; U₁, U₂) / 2`,
    yielding
    `SLB(D, D) ≤ R_sum^{BT-out}(D, D) ≤ SLB(D, D) + (2 (2 - p) (r - r⁻¹) / ln 2) D² + C D³`. -/
theorem bt_outer_first_order_blind_with_flag {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ D₂ C : ℝ, 0 < D₂ ∧ D₂ ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ D : ℝ, 0 < D → D ≤ D₂ →
        slb p D D ≤ minSumRateBTOut p hp0.le (by linarith) D D ∧
        minSumRateBTOut p hp0.le (by linarith) D D ≤
          slb p D D + (2 * (2 - p) * (oddsRatio p - (oddsRatio p)⁻¹) / Real.log 2) * D ^ 2 + C * D ^ 3 ∧
        ∃ Q : ProbDist (Bool × Bool × Fin 4 × Fin 4),
          let Iall := mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))))
          Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) ∧
          Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1)) = Q ∧
          condMutualInfo (Q.map (fun t => (t.2.2.1, t.2.1, t.1))) = 0 ∧
          condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = 0 ∧
          (∑ t, Q.pmf t * binHamming.dist t.1 (flagMaskedG1 (t.2.2.1, t.2.2.2))) = D ∧
          (∑ t, Q.pmf t * binHamming.dist t.2.1 (flagMaskedG2 (t.2.2.1, t.2.2.2))) = D ∧
          condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))) ≤ Iall / 2 ∧
          condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.2, t.2.2.1))) ≤ Iall / 2 ∧
          Iall ≤ Iall / 2 + Iall / 2 ∧
          Iall ≤ slb p D D + (2 * (2 - p) * (oddsRatio p - (oddsRatio p)⁻¹) / Real.log 2) *
            D ^ 2 + C * D ^ 3 := by
  have hhp_lt : binaryEntropy p < 1 := by
    have := binaryEntropy_strictMonoOn ⟨hp0.le, hp1.le⟩ ⟨by norm_num, le_rfl⟩ hp1
    rwa [binaryEntropy_half] at this
  set gap_I : ℝ := (1 - binaryEntropy p) / 4
  have hgap_pos : 0 < gap_I := by dsimp only [gap_I]; linarith
  set δ_gap := invBinaryEntropy (min gap_I (1 / 2))
  have hδ_gap_pos : 0 < δ_gap := by
    have hm : 0 ≤ δ_gap ∧ δ_gap ≤ 1 / 2 :=
      invBinaryEntropy_mem_Icc (le_min hgap_pos.le (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
    refine lt_of_le_of_ne hm.1 fun h0 => ?_
    have hb : binaryEntropy δ_gap = min gap_I (1 / 2) :=
      binaryEntropy_invBinaryEntropy (le_min hgap_pos.le (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))
    have hbin0 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
    rw [← h0, hbin0] at hb
    linarith [lt_min hgap_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  set D₂ := min (p * (1 - p) / 32) (min (p * δ_gap / 2) (gap_I / 4))
  have hD₂_pos : 0 < D₂ := lt_min (div_pos (mul_pos hp0 (by linarith)) (by norm_num))
    (lt_min (div_pos (mul_pos hp0 hδ_gap_pos) (by norm_num)) (div_pos hgap_pos (by norm_num)))
  have hD₂_le1 : D₂ ≤ p * (1 - p) / 32 := min_le_left _ _
  have hD₂_le2 : D₂ ≤ p * δ_gap / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hD₂_le3 : D₂ ≤ gap_I / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hD₂_lt_half : D₂ ≤ 1 / 2 := by nlinarith
  set C : ℝ := 1000 / (p ^ 2 * (1 - p) ^ 2 * Real.log 2)
  refine ⟨D₂, C, hD₂_pos, hD₂_lt_half, by positivity, fun D hD0 hD_le => ?_⟩
  have hD_le1 : D ≤ p * (1 - p) / 32 := le_trans hD_le hD₂_le1
  have hD_le2 : D ≤ p * δ_gap / 2 := le_trans hD_le hD₂_le2
  have hD_le3 : D ≤ gap_I / 4 := le_trans hD_le hD₂_le3
  have hDlt : D < 1 / 2 := by nlinarith
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set q00_0 := (1 - p') * (1 - D) ^ 2 / (1 - p)
  set q00_1 := p' * (1 - D) ^ 2 / p
  have hq_lt : q < p := by dsimp only [q]; nlinarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hp'_ge : p / 2 ≤ p' := by dsimp only [p']; rw [le_div_iff₀ h12q]; nlinarith [show q ≤ 2 * D by dsimp only [q]; nlinarith]
  have hp'_lt : p' < p := by dsimp only [p']; rw [div_lt_iff₀ h12q]; nlinarith [show 0 < q by dsimp only [q]; nlinarith]
  have hq00_0_ge : 1 / 4 ≤ q00_0 := by dsimp only [q00_0]; rw [le_div_iff₀ (by linarith)]; nlinarith
  have hq00_1_ge : 1 / 8 ≤ q00_1 := by dsimp only [q00_1]; rw [le_div_iff₀ hp0]; nlinarith
  have hΔ_le : Δ ≤ D / (p * (1 - p)) := by
    dsimp only [Δ]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hp0 (by linarith)).le
    have : 0 ≤ binaryConv p' D := by unfold binaryConv; nlinarith
    nlinarith
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have hpd : binaryConv p' D < p := by
      have hconv : binaryConv p' q = p := by
        unfold binaryConv; have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'; linarith
      have : D < q := by dsimp only [q]; nlinarith
      unfold binaryConv at hconv ⊢; nlinarith
    exact div_pos (mul_pos hD0 (by linarith)) (mul_pos hp0 (by linarith))
  have hD_pp : D / (p * (1 - p)) ≤ 1 / 32 := by rw [div_le_iff₀ (mul_pos hp0 (by linarith))]; linarith
  have hΔ0 : 2 * Δ < q00_0 ∧ Δ < q00_1 := ⟨by linarith, by linarith⟩
  have hs0_le : 2 * (Δ / q00_0) ≤ 1 / 4 := by rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < q00_0)]; linarith
  have hs1_le : Δ / q00_1 ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith : 0 < q00_1)]; linarith
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hq_lt hΔ0
  have hQ_marg := flagMaskedDist_marg hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith)
  have ⟨hQ_d1, hQ_d2⟩ := flagMaskedDist_dist hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith)
  have ⟨hQ_mk1, hQ_mk2⟩ := flagMaskedDist_markov hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith)
  have hQ_sym := flagMaskedDist_sym hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith)
  have hmi_exact := flagMaskedDist_mi_exact hp0 hp1 hD0 hDlt hq_lt hΔ0 (by linarith) (by linarith) hΔ_pos hs0_le hs1_le
  have hexcess_ub := flagMaskedDist_mi_excess_bound hp0 hp1 hD0 hD_le1
  have hI1_ge := flagMaskedDist_rate1_ge hp0 hp1 hD0 hD_le1 hD_le2 hD_le3 hDlt hq_lt hΔ0
  set Iall := mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))))
  have hIall_nn : 0 ≤ Iall := mutualInfo_nonneg _
  have hrate1 : condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))) ≤ Iall / 2 := by
    have hchain : condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))) +
        mutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.2))) = Iall := by
      dsimp only [Iall]; unfold condMutualInfo mutualInfo; dsimp only
      simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, Function.comp_def]; ring
    have hI_X12_U2 : mutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.2))) =
        mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) := by
      have hmk := hQ_mk2
      unfold condMutualInfo at hmk; unfold mutualInfo; dsimp only at hmk ⊢
      simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, Function.comp_def] at hmk ⊢
      have e1 : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) =
          shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2))) := by
        have : Q.map (fun t => (t.2.2.2, t.2.1)) = (Q.map (fun t => (t.2.1, t.2.2.2))).map (Equiv.prodComm _ _) := by
          rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
      have e2 : shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) =
          shannonEntropy (Q.map (fun t => ((t.1, t.2.1), t.2.2.2))) := by
        let e : ((Bool × Bool) × Fin 4) ≃ (Fin 4 × Bool × Bool) :=
          ⟨fun t => (t.2, t.1.1, t.1.2), fun s => ((s.2.1, s.2.2), s.1),
           fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        have : Q.map (fun t => (t.2.2.2, t.1, t.2.1)) = (Q.map (fun t => ((t.1, t.2.1), t.2.2.2))).map e := by
          rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e]
      rw [e1, e2] at hmk; linarith
    have hI_sym : mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) =
        mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) := by
      have : Q.map (fun t => (t.2.1, t.2.2.2)) =
          (Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))).map (fun t => (t.1, t.2.2.1)) := by
        rw [map_comp_eq]; rfl
      rw [this, hQ_sym]
    linarith
  have hrate2 : condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.2, t.2.2.1))) ≤ Iall / 2 := by
    have : Q.map (fun t => ((t.1, t.2.1), t.2.2.2, t.2.2.1)) =
        ((Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))).map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))).map
          (fun s => (s.1.swap, s.2.1, s.2.2)) := by
      rw [map_comp_eq, map_comp_eq]; rfl
    rw [this, hQ_sym]
    let e : ((Bool × Bool) × Fin 4 × Fin 4) ≃ ((Bool × Bool) × Fin 4 × Fin 4) :=
      ⟨fun s => (s.1.swap, s.2.1, s.2.2), fun s => (s.1.swap, s.2.1, s.2.2),
       fun ⟨⟨_, _⟩, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _, _⟩ => rfl⟩
    have hpres : condMutualInfo ((Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))).map e) =
        condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))) := by
      unfold condMutualInfo; dsimp only; rw [shannonEntropy_map_equiv e]
      simp only [map_comp_eq]
      let e1 : ((Bool × Bool) × Fin 4) ≃ ((Bool × Bool) × Fin 4) :=
        ⟨fun s => (s.1.swap, s.2), fun s => (s.1.swap, s.2),
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
      have h1 : (Q.map ((fun t => (t.1, t.2.2)) ∘ e ∘ fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))) =
          (Q.map ((fun t => (t.1, t.2.2)) ∘ fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))).map e1 := by
        rw [map_comp_eq]; rfl
      rw [h1, shannonEntropy_map_equiv e1]; rfl
    exact hpres.le.trans hrate1
  have hmem_out : (Iall / 2, Iall / 2) ∈
      bergerTungOuterBound (dsbsDist p hp0.le (by linarith)) binHamming binHamming D D :=
    ⟨by linarith, by linarith, 4, 4, Q, flagMaskedG1, flagMaskedG2, hQ_marg, hQ_mk1, hQ_mk2, hQ_d1.le, hQ_d2.le,
      hrate1, hrate2, by linarith⟩
  have hin_out : InBergerTungOuterRegion (dsbsDist p hp0.le (by linarith)) binHamming binHamming (Iall / 2) (Iall / 2) D D :=
    ⟨by linarith, by linarith, 1, fun _ => 1, fun _ => Iall / 2, fun _ => Iall / 2,
      fun _ => D, fun _ => D, fun _ => zero_le_one, by simp, fun _ => by dsimp only; exact hmem_out,
      by simp, by simp, by simp, by simp⟩
  have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungOuterRegion (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D D ∧ s = R₁ + R₂ } :=
    ⟨slb p D D, fun _ hs => bt_outer_slb_lower hp0 hp1 D hD0.le (by linarith) hs⟩
  have hne : { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungOuterRegion (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D D ∧ s = R₁ + R₂ }.Nonempty :=
    ⟨Iall, Iall / 2, Iall / 2, hin_out, by ring⟩
  have hIall_le : Iall ≤
      slb p D D + (2 * (2 - p) * (oddsRatio p - (oddsRatio p)⁻¹) / Real.log 2) * D ^ 2 + C * D ^ 3 := by
    dsimp only [C] at *
    linarith
  have hle : minSumRateBTOut p hp0.le (by linarith) D D ≤ Iall :=
    csInf_le hbdd ⟨Iall / 2, Iall / 2, hin_out, by ring⟩
  refine ⟨le_csInf hne (fun _ hs => bt_outer_slb_lower hp0 hp1 D hD0.le (by linarith) hs),
    hle.trans hIall_le, Q, hQ_marg, hQ_sym, hQ_mk1, hQ_mk2, hQ_d1, hQ_d2, hrate1, hrate2, ?_, hIall_le⟩
  linarith

/-- The lower and upper bounds in Theorem 3(3). -/
theorem bt_outer_first_order_blind {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ D₂ C : ℝ, 0 < D₂ ∧ D₂ ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ D : ℝ, 0 < D → D ≤ D₂ →
        slb p D D ≤ minSumRateBTOut p hp0.le (by linarith) D D ∧
        minSumRateBTOut p hp0.le (by linarith) D D ≤
          slb p D D + (2 * (2 - p) * (oddsRatio p - (oddsRatio p)⁻¹) / Real.log 2) * D ^ 2 + C * D ^ 3 := by
  obtain ⟨D₂, C, hD₂, hhalf, hC, h⟩ := bt_outer_first_order_blind_with_flag hp0 hp1
  refine ⟨D₂, C, hD₂, hhalf, hC, fun D hD hDle => ?_⟩
  exact ⟨(h D hD hDle).1, (h D hD hDle).2.1⟩

/-! ### 4. Corollary 1 (`cor:hires-dichotomy`): High-Resolution Dichotomy -/

/-- **Corollary 1 (`cor:hires-dichotomy`)**: High-Resolution Dichotomy.
    For every `p ∈ (0, 1/2)`:
    1. As `D → 0⁺`, `(R_sum^{BT}(D, D) - SLB(D, D)) / (2 D) → c_BT(p) > 0`.
    2. In contrast, `(R_{X₁,X₂}(D, D) - SLB(D, D)) / (2 D) → 0`,
       `(R_sum^{CW-Fano}(D, D) - SLB(D, D)) / (2 D) → 0`, and
       `(R_sum^{BT-out}(D, D) - SLB(D, D)) / (2 D) → 0`.
    3. For every `D ∈ (0, 1/2]`, `0 ≤ (R_sum^*(D, D) - SLB(D, D)) / (2 D) ≤ c_BT(p)`. -/
theorem hires_dichotomy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Tendsto (fun D => (minSumRateBT p hp0.le (by linarith) D D - slb p D D) / (2 * D))
      (nhdsWithin 0 (Ioi 0)) (nhds (cBT p)) ∧
    Tendsto (fun D => (centralizedRD p hp0.le (by linarith) D D - slb p D D) / (2 * D))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    Tendsto (fun D => (minSumRateCWFano p hp0.le (by linarith) D D - slb p D D) / (2 * D))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    Tendsto (fun D => (minSumRateBTOut p hp0.le (by linarith) D D - slb p D D) / (2 * D))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    (∀ D : ℝ, 0 < D → D ≤ 1 / 2 →
      0 ≤ (minSumRateOp p hp0.le (by linarith) D D - slb p D D) / (2 * D) ∧
      (minSumRateOp p hp0.le (by linarith) D D - slb p D D) / (2 * D) ≤ cBT p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. BT slope → c_BT(p)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨D₀, hD₀_pos, hD₀_le, hlb⟩ := hires_bt_lower hp0 hp1 (half_pos hε)
    refine ⟨D₀, hD₀_pos, fun D hD_mem hdist => ?_⟩
    have hD0 : 0 < D := hD_mem
    have hD_le : D ≤ D₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hD0] at hdist; linarith
    have hub := hires_bt_upper hp0 hp1 hD0.le (by linarith) hD0.le (by linarith)
    have hlo := hlb D D hD0.le hD_le hD0.le hD_le
    rw [Real.dist_eq, abs_lt]
    have h1 : (minSumRateBT p hp0.le (by linarith) D D - slb p D D) / (2 * D) ≤ cBT p := by
      rw [div_le_iff₀ (by linarith)]; linarith [hub.1, hub.2]
    have h2 : cBT p - ε / 2 ≤ (minSumRateBT p hp0.le (by linarith) D D - slb p D D) / (2 * D) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    constructor <;> linarith
  · -- 2. Centralized RD slope → 0
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨p / 2, half_pos hp0, fun D hD_mem hdist => ?_⟩
    have hD0 : 0 < D := hD_mem
    have hD_lt : D < p / 2 := by rw [Real.dist_eq, sub_zero, abs_of_pos hD0] at hdist; exact hdist
    have hq : 2 * D * (1 - D) ≤ p := by nlinarith
    rw [centralized_rd_exact hp0 hp1 hD0.le (by linarith) hq, sub_self, zero_div, dist_self]
    exact hε
  · -- 3. CW+Fano slope → 0
    obtain ⟨D₁, hD₁_pos, hD₁_le, hcw⟩ := cw_fano_first_order_blind hp0 hp1
    set K := 4 * (oddsRatio p - (oddsRatio p)⁻¹) ^ 2 / Real.log 2
    have hK_nn : 0 ≤ K := by positivity
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min D₁ (ε / (K + 1)), lt_min hD₁_pos (by positivity), fun D hD_mem hdist => ?_⟩
    have hD0 : 0 < D := hD_mem
    have hD_lt : D < min D₁ (ε / (K + 1)) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hD0] at hdist; exact hdist
    have ⟨hlo, hhi⟩ := hcw D hD0 (le_of_lt (lt_of_lt_of_le hD_lt (min_le_left _ _)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    have hdiv : (minSumRateCWFano p hp0.le (by linarith) D D - slb p D D) / (2 * D) ≤ K * D / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hD_eps : D < ε / (K + 1) := lt_of_lt_of_le hD_lt (min_le_right _ _)
    have hKD : K * D < ε := by
      have := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp hD_eps
      nlinarith
    linarith
  · -- 4. BT-out slope → 0
    obtain ⟨D₂, C, hD₂_pos, hD₂_le, hC_nn, hbt⟩ := bt_outer_first_order_blind hp0 hp1
    set K := 2 * (2 - p) * (oddsRatio p - (oddsRatio p)⁻¹) / Real.log 2 + C
    have hK_nn : 0 ≤ K := by
      have h1 : 0 ≤ oddsRatio p - (oddsRatio p)⁻¹ := by
        unfold oddsRatio
        have hgt : 1 < (1 - p) / p := by rw [one_lt_div hp0]; linarith
        linarith [inv_lt_one_of_one_lt₀ hgt]
      have h2p : 0 ≤ 2 - p := by linarith
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      positivity
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min D₂ (ε / (K + 1)), lt_min hD₂_pos (by positivity), fun D hD_mem hdist => ?_⟩
    have hD0 : 0 < D := hD_mem
    have hD_lt : D < min D₂ (ε / (K + 1)) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hD0] at hdist; exact hdist
    have hD_le : D ≤ D₂ := le_of_lt (lt_of_lt_of_le hD_lt (min_le_left _ _))
    have ⟨hlo, hhi⟩ := hbt D hD0 hD_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    have hD3 : C * D ^ 3 ≤ C * D ^ 2 := by
      have : D ^ 3 ≤ D ^ 2 := by nlinarith [sq_nonneg D]
      exact mul_le_mul_of_nonneg_left this hC_nn
    have hdiv : (minSumRateBTOut p hp0.le (by linarith) D D - slb p D D) / (2 * D) ≤ K * D / 2 := by
      rw [div_le_iff₀ (by linarith)]; dsimp only [K]; linarith
    have hD_eps : D < ε / (K + 1) := lt_of_lt_of_le hD_lt (min_le_right _ _)
    have hKD : K * D < ε := by
      have := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp hD_eps
      nlinarith
    linarith
  · -- 5. Operational sandwich `0 ≤ (R_sum^* - SLB) / (2 D) ≤ c_BT(p)`
    intro D hD0 hD1
    have hle_bt := minSumRateOp_le_minSumRateBT hp0.le (by linarith) hD0.le hD1 hD0.le hD1
    have hub := hires_bt_upper hp0 hp1 hD0.le hD1 hD0.le hD1
    have hslb : slb p D D ≤ minSumRateOp p hp0.le (by linarith) D D := by
      unfold minSumRateOp
      have hne : { s : ℝ | ∃ R₁ R₂ : ℝ,
          IsBergerTungAchievable (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D D ∧
          s = R₁ + R₂ }.Nonempty := by
        obtain ⟨R₁, R₂, hmem, _⟩ := bsc_quantizers_in_bt hp0.le (by linarith) hD0.le hD1 hD0.le hD1
        exact ⟨R₁ + R₂, R₁, R₂, bergerTung_inner_achievability _ _ _ hmem, rfl⟩
      refine le_csInf hne ?_
      rintro s ⟨R₁, R₂, hach, rfl⟩
      exact operational_slb_converse hp0.le (by linarith) hD0.le hD1 hD0.le hD1 hach
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_iff₀ (by linarith)]; linarith [hub.1, hub.2]

/-- The operational high-resolution coefficient lies between zero and the
Berger–Tung coefficient, with equality when the two rate regions agree.
A strict coefficient improvement yields an operational rate saving
proportional to distortion for arbitrarily small positive distortions. -/
theorem hires_operational_liminf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let hp' : p ≤ 1 := by linarith
    let cOp := liminf (fun D => (minSumRateOp p hp0.le hp' D D - slb p D D) / (2 * D))
      (nhdsWithin 0 (Ioi 0))
    cOp ∈ Icc 0 (cBT p) ∧
    ((∀ D ∈ Ioc (0 : ℝ) (1 / 2), ∀ R₁ R₂ : ℝ,
        IsBergerTungAchievable (dsbsDist p hp0.le hp') binHamming binHamming R₁ R₂ D D ↔
          InBergerTungClosure (dsbsDist p hp0.le hp') binHamming binHamming R₁ R₂ D D) →
      cOp = cBT p ∧ 0 < cOp) ∧
    (cOp = cBT p ∨ ∃ η > 0, ∃ᶠ D in nhdsWithin (0 : ℝ) (Ioi 0), ∃ R₁ R₂ : ℝ,
      IsBergerTungAchievable (dsbsDist p hp0.le hp') binHamming binHamming R₁ R₂ D D ∧
      R₁ + R₂ + 2 * η * D < minSumRateBT p hp0.le hp' D D) := by
  intro hp' cOp
  let f : ℝ → ℝ := fun D => (minSumRateOp p hp0.le hp' D D - slb p D D) / (2 * D)
  let F := nhdsWithin (0 : ℝ) (Ioi 0)
  haveI : NeBot F := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨hBT, _, _, _, hop⟩ := hires_dichotomy hp0 hp1
  have h_dist : ∀ᶠ D in F, D ∈ Ioc (0 : ℝ) (1 / 2) := by
    have hlo : ∀ᶠ D in F, D ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hhalf : (0 : ℝ) < 1 / 2 := by positivity
    have hhi : ∀ᶠ D in F, D ∈ Iio (1 / 2 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hhalf)
    filter_upwards [hlo, hhi] with D h₁ h₂
    exact ⟨h₁, (show D < 1 / 2 from h₂).le⟩
  have h_range : ∀ᶠ D in F, 0 ≤ f D ∧ f D ≤ cBT p :=
    h_dist.mono fun D hD => hop D hD.1 hD.2
  have h_lower : ∀ᶠ D in F, 0 ≤ f D := h_range.mono fun _ h => h.1
  have h_upper : ∀ᶠ D in F, f D ≤ cBT p := h_range.mono fun _ h => h.2
  have hbLo := isBoundedUnder_of_eventually_ge h_lower
  have hbHi := isBoundedUnder_of_eventually_le h_upper
  have hcLo : 0 ≤ cOp := le_liminf_of_le hbHi.isCoboundedUnder_flip h_lower
  have hcHi : cOp ≤ cBT p := by
    refine liminf_le_of_le hbLo fun b h => ?_
    obtain ⟨D, htop, hb⟩ := (h_upper.and h).exists
    exact hb.trans htop
  refine ⟨⟨hcLo, hcHi⟩, ?_, ?_⟩
  · intro h
    have heq (D : ℝ) (hD : D ∈ Ioc (0 : ℝ) (1 / 2)) :
        minSumRateOp p hp0.le hp' D D = minSumRateBT p hp0.le hp' D D := by
      unfold minSumRateOp minSumRateBT
      simp_rw [h D hD]
    have hsame : (fun D => (minSumRateBT p hp0.le hp' D D - slb p D D) / (2 * D)) =ᶠ[F] f :=
      h_dist.mono fun D hD => by
        dsimp only [f]
        rw [heq D hD]
    have hc : cOp = cBT p := (hBT.congr' hsame).liminf_eq
    exact ⟨hc, hc.symm ▸ cBT_pos hp0 hp1⟩
  · rcases hcHi.lt_or_eq with hlt | heq
    · right
      let η := (cBT p - cOp) / 3
      have hη : 0 < η := div_pos (sub_pos.mpr hlt) (by norm_num)
      have hbelow : ∃ᶠ D in F, f D < cBT p - 2 * η := by
        change ¬(∀ᶠ D in F, ¬f D < cBT p - 2 * η)
        intro hno
        have hev : ∀ᶠ D in F, cBT p - 2 * η ≤ f D := hno.mono fun _ h => le_of_not_gt h
        have hbound : cBT p - 2 * η ≤ cOp := le_liminf_of_le hbHi.isCoboundedUnder_flip hev
        dsimp only [η] at hbound
        linarith
      have hBTnear := (tendsto_order.mp hBT).1 (cBT p - η) (by linarith)
      refine ⟨η, hη, ((hbelow.and_eventually h_dist).and_eventually hBTnear).mono ?_⟩
      rintro D ⟨⟨hlo, hD⟩, hhi⟩
      have hden : 0 < 2 * D := mul_pos (by norm_num) hD.1
      have hBTlower := (lt_div_iff₀ hden).mp hhi
      let S : Set ℝ := {s | ∃ R₁ R₂ : ℝ,
        IsBergerTungAchievable (dsbsDist p hp0.le hp') binHamming binHamming R₁ R₂ D D ∧
        s = R₁ + R₂}
      have hne : S.Nonempty := by
        obtain ⟨R₁, R₂, hmem, _⟩ := bsc_quantizers_in_bt hp0.le hp' hD.1.le hD.2 hD.1.le hD.2
        exact ⟨R₁ + R₂, R₁, R₂, bergerTung_inner_achievability _ _ _ hmem, rfl⟩
      have hOpLt : sInf S < slb p D D + (2 * D) * (cBT p - 2 * η) := by
        have hrate := (div_lt_iff₀ hden).mp hlo
        change minSumRateOp p hp0.le hp' D D < _
        linarith
      obtain ⟨_, ⟨R₁, R₂, hach, rfl⟩, hrate⟩ := exists_lt_of_csInf_lt hne hOpLt
      exact ⟨R₁, R₂, hach, by nlinarith⟩
    · exact Or.inl heq

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
