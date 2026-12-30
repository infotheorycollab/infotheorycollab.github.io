import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Tightness

/-!
# Theorem 3(d) (`thm:tightness`): Semideterministic Example $W_{\mathrm{sd}}$

Defines the semideterministic broadcast channel `W_sd : BroadcastChannel (Fin 3) Bool Bool`
from Theorem 3(d) and proves:
- `C₁ W_sd = 1`;
- `capAchievingSet W_sd = { p | p.pmf 0 = 1 / 2 }`;
- `sSup { v | ∃ p ∈ capAchievingSet W_sd, v = gFunc W_sd p } = 1 / 2`;
- `cornerMarton W_sd = cornerCap W_sd = cornerUV W_sd = 1 - binaryEntropy (1 / 4)`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- The semideterministic broadcast channel `W_sd` from Theorem 3(d):
`X = Fin 3`, `Y₁ = Bool` (noiseless indicator `X ≠ 0`),
`W₂(· | 0) = (1/2, 1/2)`, `W₂(· | 1) = (1, 0)`, `W₂(· | 2) = (0, 1)`. -/
noncomputable def W_sd : BroadcastChannel (Fin 3) Bool Bool where
  trans x y :=
    let w1 : ℝ := if x = 0 then (if y.1 = false then 1 else 0) else (if y.1 = true then 1 else 0)
    let w2 : ℝ := match x with
      | ⟨0, _⟩ => 1 / 2
      | ⟨1, _⟩ => if y.2 = false then 1 else 0
      | ⟨2, _⟩ => if y.2 = true then 1 else 0
    w1 * w2
  nonneg x y := by
    fin_cases x <;> cases y.1 <;> cases y.2 <;> norm_num
  sum_one x := by
    rw [Fintype.sum_prod_type]
    fin_cases x <;> simp <;> norm_num

lemma W_sd_marginalFst (x : Fin 3) (y1 : Bool) :
    (marginalFst W_sd).trans x y1 =
      if x = 0 then (if y1 = false then 1 else 0) else (if y1 = true then 1 else 0) := by
  unfold marginalFst W_sd
  fin_cases x <;> cases y1 <;> simp

lemma W_sd_marginalSnd (x : Fin 3) (y2 : Bool) :
    (marginalSnd W_sd).trans x y2 =
      match x with
      | ⟨0, _⟩ => 1 / 2
      | ⟨1, _⟩ => if y2 = false then 1 else 0
      | ⟨2, _⟩ => if y2 = true then 1 else 0 := by
  unfold marginalSnd W_sd
  fin_cases x <;> cases y2 <;> simp

lemma W_sd_kappa_eq_iff (x x' : Fin 3) :
    kappa W_sd x = kappa W_sd x' ↔ (x = 0 ↔ x' = 0) := by
  rw [kappa_eq_iff]
  constructor
  · intro h
    have h0 := h false
    rw [W_sd_marginalFst, W_sd_marginalFst] at h0
    fin_cases x <;> fin_cases x' <;> simp_all
  · intro h y1
    rw [W_sd_marginalFst, W_sd_marginalFst]
    fin_cases x <;> fin_cases x' <;> simp_all

/-- Closed-form `I(X; Y₁)_p = binaryEntropy (p 0)` on `W_sd`. -/
lemma W_sd_I1 (p : ProbDist (Fin 3)) :
    (marginalFst W_sd).mutualInfo p = binaryEntropy (p.pmf 0) := by
  rw [← dmcMIVec_toVec]
  unfold dmcMIVec entropyVec toVec
  have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
  have h01 : 0 ≤ p.pmf 0 := p.nonneg 0
  have h10 : p.pmf 0 ≤ 1 := by linarith [p.nonneg 1, p.nonneg 2]
  have hy1_f : ∑ x : Fin 3, p.pmf x * (marginalFst W_sd).trans x false = p.pmf 0 := by
    rw [Fin.sum_univ_three]; simp [W_sd_marginalFst]
  have hy1_t : ∑ x : Fin 3, p.pmf x * (marginalFst W_sd).trans x true = 1 - p.pmf 0 := by
    rw [Fin.sum_univ_three]; simp [W_sd_marginalFst]; linarith
  have hjoint : ∑ xy : Fin 3 × Bool, negPLogP (p.pmf xy.1 * (marginalFst W_sd).trans xy.1 xy.2) =
      ∑ x : Fin 3, negPLogP (p.pmf x) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : negPLogP (0 : ℝ) = 0 := by simp [negPLogP]
    simp only [Fintype.sum_bool, W_sd_marginalFst, Fin.isValue, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, mul_one, mul_zero, h0, zero_add, add_zero,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  rw [Fintype.sum_bool]; dsimp only
  rw [hy1_t, hy1_f, hjoint]
  unfold binaryEntropy; ring

/-- `C₁ W_sd = 1`. -/
lemma W_sd_C1 : C₁ W_sd = 1 := by
  have hle_one : ∀ p : ProbDist (Fin 3), (marginalFst W_sd).mutualInfo p ≤ 1 := fun p => by
    rw [W_sd_I1]
    exact binaryEntropy_le_one (p.nonneg 0)
      (by linarith [p.sum_one, Fin.sum_univ_three (fun i => p.pmf i), p.nonneg 1, p.nonneg 2])
  apply le_antisymm
  · refine csSup_le ⟨(marginalFst W_sd).mutualInfo (ProbDist.delta 0), ProbDist.delta 0, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩; exact hle_one p
  · let p0 : ProbDist (Fin 3) :=
      { pmf := ![1 / 2, 1 / 4, 1 / 4]
        nonneg := fun i => by fin_cases i <;> norm_num
        sum_one := by simp [Fin.sum_univ_three]; norm_num }
    have hmem : (marginalFst W_sd).mutualInfo p0 = 1 := by
      rw [W_sd_I1]; simpa [p0] using binaryEntropy_half
    rw [← hmem]
    exact le_csSup ⟨1, by rintro _ ⟨p, rfl⟩; exact hle_one p⟩ ⟨p0, rfl⟩

/-- `p ∈ capAchievingSet W_sd ↔ p.pmf 0 = 1 / 2`. -/
lemma W_sd_capAchievingSet_iff (p : ProbDist (Fin 3)) :
    p ∈ capAchievingSet W_sd ↔ p.pmf 0 = 1 / 2 := by
  change (marginalFst W_sd).mutualInfo p = C₁ W_sd ↔ p.pmf 0 = 1 / 2
  rw [W_sd_I1, W_sd_C1]
  have h0 : 0 ≤ p.pmf 0 := p.nonneg 0
  have h1 : p.pmf 0 ≤ 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; linarith [p.nonneg 1, p.nonneg 2]
  constructor
  · intro heq
    by_contra hne
    have hlt : binaryEntropy (p.pmf 0) < binaryEntropy (1 / 2) := by
      have hsym : binaryEntropy (1 - p.pmf 0) = binaryEntropy (p.pmf 0) := binaryEntropy_symm (p.pmf 0)
      have hmid := (strictConcaveOn_binaryEntropy).2 (x := p.pmf 0) (y := 1 - p.pmf 0)
        ⟨h0, h1⟩ ⟨by linarith, by linarith⟩
        (by intro h; apply hne; linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have harg : (1 / 2 : ℝ) * p.pmf 0 + (1 / 2 : ℝ) * (1 - p.pmf 0) = 1 / 2 := by ring
      simp only [smul_eq_mul, harg, hsym] at hmid
      linarith
    rw [binaryEntropy_half] at hlt
    linarith
  · intro h; rw [h, binaryEntropy_half]

/-- Closed-form `I(X; Y₂)_p = binaryEntropy (p 0 / 2 + p 2) - p 0` on `W_sd`. -/
lemma W_sd_I2 (p : ProbDist (Fin 3)) :
    (marginalSnd W_sd).mutualInfo p = binaryEntropy (p.pmf 0 / 2 + p.pmf 2) - p.pmf 0 := by
  rw [← dmcMIVec_toVec]
  unfold dmcMIVec entropyVec toVec
  have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
  have hy2_t : ∑ x : Fin 3, p.pmf x * (marginalSnd W_sd).trans x true = p.pmf 0 / 2 + p.pmf 2 := by
    rw [Fin.sum_univ_three]; simp [W_sd_marginalSnd]; ring
  have hy2_f : ∑ x : Fin 3, p.pmf x * (marginalSnd W_sd).trans x false = 1 - (p.pmf 0 / 2 + p.pmf 2) := by
    rw [Fin.sum_univ_three]; simp [W_sd_marginalSnd]; linarith
  have hjoint : ∑ xy : Fin 3 × Bool, negPLogP (p.pmf xy.1 * (marginalSnd W_sd).trans xy.1 xy.2) =
      (∑ x : Fin 3, negPLogP (p.pmf x)) + p.pmf 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : negPLogP (0 : ℝ) = 0 := by simp [negPLogP]
    have hscale : ∀ t : ℝ, 0 ≤ t → negPLogP (t * (1 / 2)) = (1 / 2) * negPLogP t + t / 2 := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp [negPLogP]
      · unfold negPLogP
        have h1 : t * (1 / 2) = t / 2 := by ring
        rw [h1, ite_eq_right (by linarith), ite_eq_right (by linarith), log2_div_pos htpos (by norm_num)]
        have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'
        rw [hlog2_2]; ring
    simp only [Fintype.sum_bool, W_sd_marginalSnd, Fin.isValue, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, mul_one, mul_zero, h0, zero_add, add_zero]
    rw [hscale (p.pmf 0) (p.nonneg 0)]; ring
  rw [Fintype.sum_bool]; dsimp only
  rw [hy2_t, hy2_f, hjoint]
  unfold binaryEntropy; ring

/-- Concavity of `φ(a) = h₂(a) - h₂(a/2)` on `[0, 1]`. -/
lemma concaveOn_wsdPhi :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a => binaryEntropy a - binaryEntropy (a / 2)) := by
  have hconv := (strictConvexOn_edgePhi (r := 1 / 2) (c := 0) (by norm_num) (by norm_num)).convexOn
  have heq : (fun a : ℝ => binaryEntropy a - binaryEntropy (a / 2)) = fun a => -edgePhi (1 / 2) 0 a := by
    funext a; unfold edgePhi; ring_nf
  rw [heq]; exact hconv.neg

/-- **Theorem 3(d)**: On `W_sd`, `max_{p ∈ P₁*} g(p) = 1 / 2`, whereas
`cornerMarton W_sd = cornerCap W_sd = cornerUV W_sd = 1 - binaryEntropy (1 / 4)`. -/
theorem corner_tightness_d (h_neg : NairElGamal07 W_sd) :
    sSup { v : ℝ | ∃ p ∈ capAchievingSet W_sd, v = gFunc W_sd p } = 1 / 2 ∧
    cornerMarton W_sd = 1 - binaryEntropy (1 / 4) ∧
    cornerCap W_sd = 1 - binaryEntropy (1 / 4) ∧
    cornerUV W_sd = 1 - binaryEntropy (1 / 4) := by
  classical
  -- Helper: evaluate gFunc W_sd p for p ∈ capAchievingSet W_sd
  have hg_eval : ∀ p : ProbDist (Fin 3), p ∈ capAchievingSet W_sd →
      gFunc W_sd p = (1 / 2) * binaryEntropy (2 * p.pmf 1) := fun p hp => by
    have hp0 : p.pmf 0 = 1 / 2 := (W_sd_capAchievingSet_iff p).1 hp
    have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
      have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
    have hp1_le : 2 * p.pmf 1 ≤ 1 := by linarith [p.nonneg 2]
    have hp1_nn : 0 ≤ 2 * p.pmf 1 := by linarith [p.nonneg 1]
    have hp2_eq : 2 * p.pmf 2 = 1 - 2 * p.pmf 1 := by linarith
    -- Express gFunc W_sd p = I(X; Y₂ | K) = H(Y₂ | K) - H(Y₂ | X) = H(Y₂ | K) - 1/2
    -- Using gVec_toVec: gFunc W_sd p = I(X; Y₂)_p - (H(K) + H(Y₂) - H(K, Y₂))
    -- = H(K, Y₂) - H(K) - H(Y₂ | X)
    rw [← gVec_toVec]
    unfold gVec
    have hI2 : dmcMIVec (marginalSnd W_sd) (toVec p) = binaryEntropy (p.pmf 0 / 2 + p.pmf 2) - p.pmf 0 := by
      rw [dmcMIVec_toVec, W_sd_I2]
    have hK_ne : kappa W_sd 0 ≠ kappa W_sd 1 := by
      rw [ne_eq, W_sd_kappa_eq_iff]; simp
    have hK_12 : kappa W_sd 2 = kappa W_sd 1 := (W_sd_kappa_eq_iff 2 1).2 (by simp)
    have hHK : entropyVec (fun k => ∑ x : Fin 3, if kappa W_sd x = k then toVec p x else 0) = 1 := by
      unfold entropyVec
      have hsplit : ∑ k : RowClass W_sd, negPLogP (∑ x : Fin 3, if kappa W_sd x = k then toVec p x else 0) =
          negPLogP (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 0 then toVec p x else 0) +
          negPLogP (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 1 then toVec p x else 0) := by
        have hsub : Finset.univ.filter (fun k : RowClass W_sd => k = kappa W_sd 0 ∨ k = kappa W_sd 1) =
            {kappa W_sd 0, kappa W_sd 1} := by ext k; simp
        have hzero : ∀ k : RowClass W_sd, k ∉ ({kappa W_sd 0, kappa W_sd 1} : Finset _) →
            negPLogP (∑ x : Fin 3, if kappa W_sd x = k then toVec p x else 0) = 0 := fun k hk => by
          have hs0 : (∑ x : Fin 3, if kappa W_sd x = k then toVec p x else 0) = 0 := by
            rw [Fin.sum_univ_three]
            have h0 : kappa W_sd 0 ≠ k := fun h => hk (by simp [h])
            have h1 : kappa W_sd 1 ≠ k := fun h => hk (by simp [h])
            have h2 : kappa W_sd 2 ≠ k := by rw [hK_12]; exact h1
            simp [h0, h1, h2]
          simp [hs0, negPLogP]
        rw [← Finset.sum_subset (Finset.subset_univ {kappa W_sd 0, kappa W_sd 1}) (fun k _ hk => hzero k hk)]
        rw [Finset.sum_pair hK_ne]
      rw [hsplit]
      have hs0 : (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 0 then toVec p x else 0) = 1 / 2 := by
        rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne.symm, hp0]
      have hs1 : (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 1 then toVec p x else 0) = 1 / 2 := by
        rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne]; linarith
      rw [hs0, hs1]
      have h := binaryEntropy_half; unfold binaryEntropy at h; norm_num at h; exact h
    have hHY2 : entropyVec (fun y2 => ∑ x : Fin 3, toVec p x * (marginalSnd W_sd).trans x y2) =
        binaryEntropy (p.pmf 0 / 2 + p.pmf 2) := by
      unfold entropyVec
      rw [Fintype.sum_bool]; dsimp only
      have ht : ∑ x : Fin 3, toVec p x * (marginalSnd W_sd).trans x true = p.pmf 0 / 2 + p.pmf 2 := by
        rw [Fin.sum_univ_three]; simp [toVec, W_sd_marginalSnd]; ring
      have hf : ∑ x : Fin 3, toVec p x * (marginalSnd W_sd).trans x false = 1 - (p.pmf 0 / 2 + p.pmf 2) := by
        rw [Fin.sum_univ_three]; simp [toVec, W_sd_marginalSnd]; linarith
      rw [ht, hf]; unfold binaryEntropy; ring
    have hHKY2 : ∑ ky : RowClass W_sd × Bool,
        negPLogP (∑ x : Fin 3, if kappa W_sd x = ky.1 then toVec p x * (marginalSnd W_sd).trans x ky.2 else 0) =
        1 + (1 / 2) + (1 / 2) * binaryEntropy (2 * p.pmf 1) := by
      rw [Fintype.sum_prod_type]
      have hzero : ∀ k : RowClass W_sd, k ∉ ({kappa W_sd 0, kappa W_sd 1} : Finset _) →
          ∑ y2 : Bool, negPLogP (∑ x : Fin 3, if kappa W_sd x = k then toVec p x * (marginalSnd W_sd).trans x y2 else 0) = 0 :=
        fun k hk => Finset.sum_eq_zero fun y2 _ => by
          have hs0 : (∑ x : Fin 3, if kappa W_sd x = k then toVec p x * (marginalSnd W_sd).trans x y2 else 0) = 0 := by
            rw [Fin.sum_univ_three]
            have h0 : kappa W_sd 0 ≠ k := fun h => hk (by simp [h])
            have h1 : kappa W_sd 1 ≠ k := fun h => hk (by simp [h])
            have h2 : kappa W_sd 2 ≠ k := by rw [hK_12]; exact h1
            simp [h0, h1, h2]
          simp [hs0, negPLogP]
      rw [← Finset.sum_subset (Finset.subset_univ {kappa W_sd 0, kappa W_sd 1}) (fun k _ hk => hzero k hk)]
      rw [Finset.sum_pair hK_ne, Fintype.sum_bool, Fintype.sum_bool]
      have h0f : (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 0 then toVec p x * (marginalSnd W_sd).trans x false else 0) = 1 / 4 := by
        rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne.symm, W_sd_marginalSnd, hp0]; norm_num
      have h0t : (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 0 then toVec p x * (marginalSnd W_sd).trans x true else 0) = 1 / 4 := by
        rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne.symm, W_sd_marginalSnd, hp0]; norm_num
      have h1f : (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 1 then toVec p x * (marginalSnd W_sd).trans x false else 0) = p.pmf 1 := by
        rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne, W_sd_marginalSnd]
      have h1t : (∑ x : Fin 3, if kappa W_sd x = kappa W_sd 1 then toVec p x * (marginalSnd W_sd).trans x true else 0) = p.pmf 2 := by
        rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne, W_sd_marginalSnd]
      rw [h0f, h0t, h1f, h1t]
      have hq4 : negPLogP (1 / 4 : ℝ) = 1 / 2 := by
        unfold negPLogP log2
        rw [ite_eq_right (by norm_num)]
        have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
        rw [h4, Real.log_zpow]; simp only [Int.cast_neg, Int.cast_ofNat]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2]
      have hscale : ∀ t : ℝ, 0 ≤ t → negPLogP (t / 2) = (1 / 2) * negPLogP t + t / 2 := fun t ht => by
        rcases eq_or_lt_of_le ht with rfl | htpos
        · simp [negPLogP]
        · unfold negPLogP
          rw [ite_eq_right (by linarith), ite_eq_right (by linarith), log2_div_pos htpos (by norm_num)]
          have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'
          rw [hlog2_2]; ring
      have hp1_eq : p.pmf 1 = (2 * p.pmf 1) / 2 := by ring
      have hp2_eq' : p.pmf 2 = (1 - 2 * p.pmf 1) / 2 := by linarith
      conv_lhs => rw [hq4, hp1_eq, hp2_eq', hscale (2 * p.pmf 1) hp1_nn, hscale (1 - 2 * p.pmf 1) (by linarith)]
      have hbe : negPLogP (2 * p.pmf 1) + negPLogP (1 - 2 * p.pmf 1) = binaryEntropy (2 * p.pmf 1) := rfl
      linarith [hbe]
    rw [hI2, hHK, hHY2, hHKY2, hp0]; ring
  -- Part 1: sup_{p ∈ P₁*} g(p) = 1 / 2
  let p_star : ProbDist (Fin 3) :=
    { pmf := ![1 / 2, 1 / 4, 1 / 4]
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_one := by rw [Fin.sum_univ_three]; norm_num }
  have hpstar_cap : p_star ∈ capAchievingSet W_sd := (W_sd_capAchievingSet_iff p_star).2 (by simp [p_star])
  have hg_star : gFunc W_sd p_star = 1 / 2 := by
    rw [hg_eval p_star hpstar_cap]; simp [p_star]; norm_num [binaryEntropy_half]
  have hsup_g : sSup { v : ℝ | ∃ p ∈ capAchievingSet W_sd, v = gFunc W_sd p } = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le ⟨1 / 2, p_star, hpstar_cap, hg_star.symm⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [hg_eval p hp]
      have hp0 := (W_sd_capAchievingSet_iff p).1 hp
      have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
        have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
      have hle := binaryEntropy_le_one (p := 2 * p.pmf 1) (by linarith [p.nonneg 1]) (by linarith [p.nonneg 2])
      linarith
    · refine le_csSup ⟨1 / 2, ?_⟩ ⟨p_star, hpstar_cap, hg_star.symm⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [hg_eval p hp]
      have hp0 := (W_sd_capAchievingSet_iff p).1 hp
      have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
        have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
      have hle := binaryEntropy_le_one (p := 2 * p.pmf 1) (by linarith [p.nonneg 1]) (by linarith [p.nonneg 2])
      linarith
  -- Part 2: Upper bound cornerUV W_sd ≤ 1 - binaryEntropy (1 / 4)
  have hUV_le : cornerUV W_sd ≤ 1 - binaryEntropy (1 / 4) := by
    rw [corner_duality_part_b W_sd]
    refine csSup_le ⟨min (gFunc W_sd p_star) (DFunc W_sd p_star), p_star, hpstar_cap, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    refine (min_le_right _ _).trans ?_
    -- Show DFunc W_sd p ≤ 1 - binaryEntropy (1 / 4)
    -- Recall DFunc W_sd p = f12(p) + concaveEnv (-f12) p = f12(p) - convexEnv f12 p
    -- Actually for any convex decomposition p = ∑ w_j q_j:
    -- f12(p) - ∑ w_j f12(q_j) = (I(X; Y₂)_p - ∑ w_j I(X; Y₂)_{q_j}) - (I(X; Y₁)_p - ∑ w_j I(X; Y₁)_{q_j})
    -- = (H(Y₂)_p - ∑ w_j H(Y₂)_{q_j}) - (1 - ∑ w_j h₂(q_j 0))
    -- ≤ (1 - ∑ w_j h₂(q_j 0 / 2)) - (1 - ∑ w_j h₂(q_j 0))
    -- = ∑ w_j (h₂(q_j 0) - h₂(q_j 0 / 2)) ≤ φ(∑ w_j q_j 0) = φ(1 / 2) = 1 - h₂(1 / 4)!
    have hp0 : p.pmf 0 = 1 / 2 := (W_sd_capAchievingSet_iff p).1 hp
    unfold DFunc convexEnv
    have hbd : ∀ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist (Fin 3)),
        (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) →
        f12Func W_sd p + ∑ j, w j * (-f12Func W_sd (q j)) ≤ 1 - binaryEntropy (1 / 4) := fun r w q hw0 hw1 hmean => by
      have hf12_eval : ∀ u : ProbDist (Fin 3),
          f12Func W_sd u = binaryEntropy (u.pmf 0 / 2 + u.pmf 2) - u.pmf 0 - binaryEntropy (u.pmf 0) := fun u => by
        unfold f12Func; rw [W_sd_I2, W_sd_I1]
      have hH2_ge : ∀ u : ProbDist (Fin 3),
          binaryEntropy (u.pmf 0 / 2) ≤ binaryEntropy (u.pmf 0 / 2 + u.pmf 2) := fun u => by
        have hsum : u.pmf 0 + u.pmf 1 + u.pmf 2 = 1 := by
          have hs := u.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
        have ha : u.pmf 0 / 2 ≤ u.pmf 0 / 2 + u.pmf 2 := by linarith [u.nonneg 2]
        have hb : u.pmf 0 / 2 + u.pmf 2 ≤ 1 - u.pmf 0 / 2 := by linarith [u.nonneg 1]
        -- Since u.pmf 0 / 2 + u.pmf 2 ∈ [a, 1 - a] with a = u.pmf 0 / 2 ∈ [0, 1/2], write it as convex comb of a and 1 - a
        by_cases h12 : 1 - u.pmf 0 = 0
        · have hu2 : u.pmf 2 = 0 := by linarith [u.nonneg 1, u.nonneg 2]
          simp [hu2]
        · have hpos : 0 < 1 - u.pmf 0 := lt_of_le_of_ne (by linarith [u.nonneg 1, u.nonneg 2]) (Ne.symm h12)
          let t : ℝ := u.pmf 2 / (1 - u.pmf 0)
          have ht0 : 0 ≤ t := div_nonneg (u.nonneg 2) hpos.le
          have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith [u.nonneg 1])
          have hcomb : (1 - t) * (u.pmf 0 / 2) + t * (1 - u.pmf 0 / 2) = u.pmf 0 / 2 + u.pmf 2 := by
            simp only [t]; field_simp [ne_of_gt hpos]; ring
          have hsym : binaryEntropy (1 - u.pmf 0 / 2) = binaryEntropy (u.pmf 0 / 2) := by
            unfold binaryEntropy; ring
          have hconc := strictConcaveOn_binaryEntropy.concaveOn
          have hle := hconc.2 (x := u.pmf 0 / 2) (y := 1 - u.pmf 0 / 2)
            ⟨by linarith [u.nonneg 0], by linarith [u.nonneg 1, u.nonneg 2]⟩
            ⟨by linarith [u.nonneg 1, u.nonneg 2], by linarith [u.nonneg 0]⟩
            (by linarith : 0 ≤ 1 - t) ht0 (by ring)
          simp only [smul_eq_mul, hcomb, hsym] at hle
          linarith
      have hH2_p : binaryEntropy (p.pmf 0 / 2 + p.pmf 2) ≤ 1 :=
        binaryEntropy_le_one (by linarith [p.nonneg 0, p.nonneg 2])
          (by have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; linarith [p.nonneg 0, p.nonneg 1, p.nonneg 2])
      have hH1_p : binaryEntropy (p.pmf 0) = 1 := by rw [hp0, binaryEntropy_half]
      have hsum_q0 : ∑ j, w j * (q j).pmf 0 = 1 / 2 := by rw [hmean 0, hp0]
      have hjensen : ∑ j, w j * (binaryEntropy ((q j).pmf 0) - binaryEntropy ((q j).pmf 0 / 2)) ≤
          binaryEntropy (1 / 2) - binaryEntropy ((1 / 2) / 2) := by
        have h := concaveOn_wsdPhi.le_map_sum (t := Finset.univ) (w := w) (p := fun j => (q j).pmf 0)
          (fun j _ => hw0 j) hw1 (fun j _ => ⟨(q j).nonneg 0, by
            have hs := (q j).sum_one; rw [Fin.sum_univ_three] at hs; linarith [(q j).nonneg 1, (q j).nonneg 2]⟩)
        simp only [smul_eq_mul, hsum_q0] at h
        exact h
      have hle_sum : f12Func W_sd p + ∑ j, w j * (-f12Func W_sd (q j)) ≤
          ∑ j, w j * (binaryEntropy ((q j).pmf 0) - binaryEntropy ((q j).pmf 0 / 2)) := by
        rw [hf12_eval p, hH1_p]
        have hstep : ∑ j, w j * (-f12Func W_sd (q j)) ≤
            ∑ j, w j * ((q j).pmf 0 + binaryEntropy ((q j).pmf 0) - binaryEntropy ((q j).pmf 0 / 2)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0 j)
          rw [hf12_eval (q j)]
          linarith [hH2_ge (q j)]
        have hsplit : ∑ j, w j * ((q j).pmf 0 + binaryEntropy ((q j).pmf 0) - binaryEntropy ((q j).pmf 0 / 2)) =
            (∑ j, w j * (q j).pmf 0) + ∑ j, w j * (binaryEntropy ((q j).pmf 0) - binaryEntropy ((q j).pmf 0 / 2)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hphi_half : binaryEntropy (1 / 2) - binaryEntropy ((1 / 2) / 2) = 1 - binaryEntropy (1 / 4) := by
        rw [binaryEntropy_half]; norm_num
      linarith
    -- Attain concaveEnv (-f12) p via caratheodory_concaveEnv_card
    obtain ⟨r, w, q, _, hw0, hw1, hmean, hconc⟩ :=
      caratheodory_concaveEnv_card (f := fun u => -f12Func W_sd u) (continuous_f12Vec W_sd).neg
        (fun u => by simp [f12Vec_toVec]) p
    have heq : f12Func W_sd p - -concaveEnv (fun u => -f12Func W_sd u) p =
        f12Func W_sd p + ∑ j, w j * (-f12Func W_sd (q j)) := by rw [← hconc]; ring
    rw [heq]
    exact hbd r w q hw0 hw1 hmean
  -- Part 3: Lower bound 1 - binaryEntropy (1 / 4) ≤ cornerMarton W_sd
  have hM_ge : 1 - binaryEntropy (1 / 4) ≤ cornerMarton W_sd := by
    let r0 : ProbDist (Fin 3) :=
      { pmf := ![1 / 2, 1 / 2, 0]
        nonneg := fun i => by fin_cases i <;> norm_num
        sum_one := by rw [Fin.sum_univ_three]; norm_num }
    let r1 : ProbDist (Fin 3) :=
      { pmf := ![1 / 2, 0, 1 / 2]
        nonneg := fun i => by fin_cases i <;> norm_num
        sum_one := by rw [Fin.sum_univ_three]; norm_num }
    -- Show GKFunc W_sd p_star ≥ 1 - binaryEntropy (1 / 4) using p_star = (1/2) r0 + (1/2) r1
    have hGK_ge : 1 - binaryEntropy (1 / 4) ≤ GKFunc W_sd p_star := by
      have hH_K : ∀ u : ProbDist (Fin 3), u.pmf 0 = 1 / 2 → shannonEntropy (u.map (kappa W_sd)) = 1 := fun u hu0 => by
        have hK_ne : kappa W_sd 0 ≠ kappa W_sd 1 := by rw [ne_eq, W_sd_kappa_eq_iff]; simp
        have hK_12 : kappa W_sd 2 = kappa W_sd 1 := (W_sd_kappa_eq_iff 2 1).2 (by simp)
        unfold shannonEntropy
        have hzero : ∀ k : RowClass W_sd, k ∉ ({kappa W_sd 0, kappa W_sd 1} : Finset _) →
            negPLogP ((u.map (kappa W_sd)).pmf k) = 0 := fun k hk => by
          have hs0 : (u.map (kappa W_sd)).pmf k = 0 := by
            simp only [ProbDist.map]; rw [Fin.sum_univ_three]
            have h0 : kappa W_sd 0 ≠ k := fun h => hk (by simp [h])
            have h1 : kappa W_sd 1 ≠ k := fun h => hk (by simp [h])
            have h2 : kappa W_sd 2 ≠ k := by rw [hK_12]; exact h1
            simp [h0, h1, h2]
          simp [hs0, negPLogP]
        rw [← Finset.sum_subset (Finset.subset_univ {kappa W_sd 0, kappa W_sd 1}) (fun k _ hk => hzero k hk)]
        rw [Finset.sum_pair hK_ne]
        have hs0 : (u.map (kappa W_sd)).pmf (kappa W_sd 0) = 1 / 2 := by
          simp only [ProbDist.map]; rw [Fin.sum_univ_three]; simp [hK_12, hK_ne.symm, hu0]
        have hs1 : (u.map (kappa W_sd)).pmf (kappa W_sd 1) = 1 / 2 := by
          simp only [ProbDist.map]; rw [Fin.sum_univ_three]; simp [hK_12, hK_ne]
          have hs := u.sum_one; rw [Fin.sum_univ_three] at hs; linarith
        rw [hs0, hs1]
        have h := binaryEntropy_half; unfold binaryEntropy at h; norm_num at h; exact h
      have hf2K_p : f2KFunc W_sd p_star = -1 / 2 := by
        unfold f2KFunc; rw [W_sd_I2, hH_K p_star (by simp [p_star])]; simp [p_star]; norm_num [binaryEntropy_half]
      have hf2K_r0 : f2KFunc W_sd r0 = binaryEntropy (1 / 4) - 3 / 2 := by
        unfold f2KFunc; rw [W_sd_I2, hH_K r0 (by simp [r0])]; simp [r0]; norm_num; ring
      have hf2K_r1 : f2KFunc W_sd r1 = binaryEntropy (1 / 4) - 3 / 2 := by
        unfold f2KFunc; rw [W_sd_I2, hH_K r1 (by simp [r1])]; simp [r1]
        have h1 : (2⁻¹ / 2 + 2⁻¹ : ℝ) = 1 - 4⁻¹ := by norm_num
        rw [h1, binaryEntropy_symm]; ring
      have hconv_le : convexEnv (f2KFunc W_sd) p_star ≤ (1 / 2) * f2KFunc W_sd r0 + (1 / 2) * f2KFunc W_sd r1 := by
        unfold convexEnv
        have hbdd : BddAbove (Set.range fun u => -f2KFunc W_sd u) :=
          (bddAbove_of_continuous_on_simplex (f := fun u => -f2KFunc W_sd u) (continuous_f2KVec W_sd).neg
            (fun u => by simp [f2KVec_toVec])).1
        have h := convexComb_le_concaveEnv hbdd p_star (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![r0, r1])
          (fun j => by fin_cases j <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
          (fun x => by rw [Fin.sum_univ_two]; fin_cases x <;> simp [p_star, r0, r1] <;> norm_num)
        rw [Fin.sum_univ_two] at h; simp at h; linarith
      unfold GKFunc; linarith
    -- mStar W_sd p_star ≥ GKFunc W_sd p_star (by constant W in pairSlice)
    have hGK_le_m : GKFunc W_sd p_star ≤ mStar W_sd p_star := by
      rw [← (mTilde_eq_mStar_and_card W_sd p_star).1]
      have hmem : (GKFunc W_sd p_star, GKFunc W_sd p_star - f12Func W_sd p_star) ∈ pairSlice W_sd p_star := by
        rw [mem_pairSlice_iff]
        exact ⟨1, fun _ => 1, fun _ => p_star, fun _ => zero_le_one, by simp, fun x => by simp, by simp, by simp⟩
      have hcomp_ch := isCompact_convexHull_pairGraph W_sd
      have hK_comp : IsCompact (pairSlice W_sd p_star) :=
        IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd)
          (hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id))
          (fun y hy => ⟨(toVec p_star, y), hy, rfl⟩)
      obtain ⟨ystar, _, hystar_max⟩ := hK_comp.exists_isMaxOn ⟨_, hmem⟩
        (continuous_fst.min (continuous_snd.add continuous_const)).continuousOn
      unfold mTilde
      have hmin : GKFunc W_sd p_star = min (GKFunc W_sd p_star) ((GKFunc W_sd p_star - f12Func W_sd p_star) + f12Func W_sd p_star) := by
        simp [sub_add_cancel]
      rw [hmin]
      exact le_csSup ⟨min ystar.1 (ystar.2 + f12Func W_sd p_star), by rintro _ ⟨y, hy, rfl⟩; exact hystar_max hy⟩
        ⟨_, hmem, rfl⟩
    have ⟨hM_eq, popt, _, _, _, _, _, _, _, _, hM_popt, _⟩ := corner_duality_part_c W_sd
    have hm_le_M : mStar W_sd p_star ≤ cornerMarton W_sd := by
      rw [hM_eq]
      refine le_csSup ⟨cornerUV W_sd, ?_⟩ ⟨p_star, hpstar_cap, rfl⟩
      rintro _ ⟨q, hq, rfl⟩
      have hle1 : mStar W_sd q ≤ min (gFunc W_sd q) (DFunc W_sd q) := mStar_le_min_g_D W_sd q
      have hle2 : min (gFunc W_sd q) (DFunc W_sd q) ≤ cornerUV W_sd := by
        rw [corner_duality_part_b W_sd]
        refine le_csSup ⟨1 / 2, ?_⟩ ⟨q, hq, rfl⟩
        rintro _ ⟨u, hu, rfl⟩
        have hu0 := (W_sd_capAchievingSet_iff u).1 hu
        have hsum : u.pmf 0 + u.pmf 1 + u.pmf 2 = 1 := by
          have hs := u.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
        exact (min_le_left _ _).trans (by rw [hg_eval u hu]; linarith [binaryEntropy_le_one (p := 2 * u.pmf 1) (by linarith [u.nonneg 1]) (by linarith [u.nonneg 2])])
      linarith
    linarith
  have ⟨_, hMC, hCU⟩ := corner_ordering W_sd h_neg
  exact ⟨hsup_g, by linarith, by linarith, by linarith⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
