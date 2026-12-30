import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerTheorem
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.AsymReduction

/-!
# Theorem 4 (`thm:separation`): Analytic Bridge for Certified Marton-vs-UV Corner Separation on $W_{\mathrm{asym}}$

Connects the actual channel `W_asym` to the closed-form functions in `AsymReduction.lean` and
proves the complete analytic bridge (`asym_separation_analytic_bridge`):
1. Exact channel formulas on `W_asym`:
   - `W_asym_I1`: `(marginalFst W_asym).mutualInfo p = asymIY1 (p.pmf 0)`
   - `W_asym_C1`: `C₁ W_asym = 1 - binaryEntropy (1 / 5)`
   - `W_asym_capAchievingSet_iff`: `p ∈ capAchievingSet W_asym ↔ p.pmf 0 = 1 / 2`
   - `W_asym_I2`: `(marginalSnd W_asym).mutualInfo p = asymIY2 (p.pmf 0) (p.pmf 1)`
   - `W_asym_f12`: `f12Func W_asym p = asymF12 (p.pmf 0) (p.pmf 1)`
   - `W_asym_f2K`: `f2KFunc W_asym p = asymF2K (p.pmf 0) (p.pmf 1)`
   - `W_asym_g`: for `p ∈ capAchievingSet W_asym`, `gFunc W_asym p = (1 / 2) * binaryEntropy (2 * p.pmf 1)`
2. Elementary Gibbs upper-bound identity (`gibbs_binaryEntropy_le`):
   for `lam > 0`, `β : ℝ`, `y ∈ [0, 1]`,
   `lam * binaryEntropy y + β * y ≤ lam * log2 (1 + (2 : ℝ) ^ (β / lam))`.
3. **Theorem 4 Analytic Bridge** (`asym_separation_analytic_bridge`):
   Given the finite certified 160-bit interval-arithmetic inequalities verified by
   `paper/broadcast-channel-corner-duality/code/verify_corner_duality.py` (`NUMERIC`),
   deduces via Lemma 2 and Theorem 2:
   - `cornerMarton W_asym ≤ 0.3601473`;
   - `0.3945595 ≤ cornerUV W_asym`;
   - `0.0344122 ≤ cornerUV W_asym - cornerMarton W_asym`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-! ### Exact channel identities on `W_asym` -/

lemma W_asym_marginalFst (x : Fin 3) (y1 : Bool) :
    (marginalFst W_asym).trans x y1 =
      if x = 0 then (if y1 = false then 4 / 5 else 1 / 5)
      else (if y1 = true then 4 / 5 else 1 / 5) := by
  unfold marginalFst W_asym
  fin_cases x <;> cases y1 <;> simp [Fintype.sum_bool] <;> norm_num

lemma W_asym_marginalSnd (x : Fin 3) (y2 : Bool) :
    (marginalSnd W_asym).trans x y2 =
      match x with
      | ⟨0, _⟩ => if y2 = false then 1 / 4 else 3 / 4
      | ⟨1, _⟩ => if y2 = false then 1 else 0
      | ⟨2, _⟩ => if y2 = true then 1 else 0 := by
  unfold marginalSnd W_asym
  fin_cases x <;> cases y2 <;> simp <;> norm_num

private lemma negPLogP_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = b * negPLogP a + a * negPLogP b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [negPLogP]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [negPLogP]
  unfold negPLogP log2
  rw [ite_eq_right (not_le.mpr (mul_pos ha' hb')), ite_eq_right (not_le.mpr ha'),
    ite_eq_right (not_le.mpr hb'), Real.log_mul ha'.ne' hb'.ne']
  ring

private lemma dmc_joint_entropy_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) :
    ∑ xy : X × Y, negPLogP (p.pmf xy.1 * W.trans xy.1 xy.2) =
      (∑ x : X, negPLogP (p.pmf x)) + ∑ x : X, p.pmf x * ∑ y : Y, negPLogP (W.trans x y) := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : X, ∑ y : Y, negPLogP (p.pmf x * W.trans x y) =
      negPLogP (p.pmf x) + p.pmf x * ∑ y : Y, negPLogP (W.trans x y) := fun x => by
    have h1 : ∀ y : Y, negPLogP (p.pmf x * W.trans x y) =
        W.trans x y * negPLogP (p.pmf x) + p.pmf x * negPLogP (W.trans x y) := fun y =>
      negPLogP_mul (p.nonneg x) (W.nonneg x y)
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, W.sum_one, one_mul, ← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib]

lemma W_asym_kappa_eq_iff (x x' : Fin 3) :
    kappa W_asym x = kappa W_asym x' ↔ (x = 0 ↔ x' = 0) := by
  rw [kappa_eq_iff]
  constructor
  · intro h
    have h0 := h false
    rw [W_asym_marginalFst, W_asym_marginalFst] at h0
    fin_cases x <;> fin_cases x' <;> norm_num at h0 <;> simp_all
  · intro h y1
    rw [W_asym_marginalFst, W_asym_marginalFst]
    fin_cases x <;> fin_cases x' <;> simp_all

lemma W_asym_I1 (p : ProbDist (Fin 3)) :
    (marginalFst W_asym).mutualInfo p = asymIY1 (p.pmf 0) := by
  rw [← dmcMIVec_toVec]
  unfold dmcMIVec entropyVec toVec asymIY1
  have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
  have hy1_t : ∑ x : Fin 3, p.pmf x * (marginalFst W_asym).trans x true = 4 / 5 - 3 / 5 * p.pmf 0 := by
    rw [Fin.sum_univ_three]; simp [W_asym_marginalFst]; linarith
  have hy1_f : ∑ x : Fin 3, p.pmf x * (marginalFst W_asym).trans x false = 1 / 5 + 3 / 5 * p.pmf 0 := by
    rw [Fin.sum_univ_three]; simp [W_asym_marginalFst]; linarith
  have hrow : ∀ x : Fin 3, ∑ y : Bool, negPLogP ((marginalFst W_asym).trans x y) = binaryEntropy (1 / 5) := fun x => by
    fin_cases x <;> simp [W_asym_marginalFst, binaryEntropy] <;> norm_num <;> ring
  have hcond : ∑ x : Fin 3, p.pmf x * ∑ y : Bool, negPLogP ((marginalFst W_asym).trans x y) = binaryEntropy (1 / 5) := by
    simp_rw [hrow, ← Finset.sum_mul, p.sum_one, one_mul]
  rw [dmc_joint_entropy_eq (marginalFst W_asym) p, hcond, Fintype.sum_bool]; dsimp only
  rw [hy1_t, hy1_f]
  have h1 : (4 / 5 - 3 / 5 * p.pmf 0 : ℝ) = 1 - (1 / 5 + 3 / 5 * p.pmf 0) := by ring
  rw [h1]
  have hbe : negPLogP (1 / 5 + 3 / 5 * p.pmf 0) + negPLogP (1 - (1 / 5 + 3 / 5 * p.pmf 0)) =
      binaryEntropy (1 / 5 + 3 / 5 * p.pmf 0) := rfl
  have harg : (1 / 5 : ℝ) + (3 / 5 : ℝ) * p.pmf 0 = (1 + 3 * p.pmf 0) / 5 := by ring
  rw [harg] at hbe ⊢; linarith

lemma W_asym_C1 : C₁ W_asym = 1 - binaryEntropy (1 / 5) := by
  have hle_c1 : ∀ p : ProbDist (Fin 3), (marginalFst W_asym).mutualInfo p ≤ 1 - binaryEntropy (1 / 5) := fun p => by
    rw [W_asym_I1]; unfold asymIY1
    have h0 : 0 ≤ p.pmf 0 := p.nonneg 0
    have h1 : p.pmf 0 ≤ 1 := by
      have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; linarith [p.nonneg 1, p.nonneg 2]
    linarith [binaryEntropy_le_one (p := (1 + 3 * p.pmf 0) / 5) (by linarith) (by linarith)]
  apply le_antisymm
  · refine csSup_le ⟨(marginalFst W_asym).mutualInfo (ProbDist.delta 0), ProbDist.delta 0, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩; exact hle_c1 p
  · let p0 : ProbDist (Fin 3) :=
      { pmf := ![1 / 2, 1 / 4, 1 / 4]
        nonneg := fun i => by fin_cases i <;> norm_num
        sum_one := by simp [Fin.sum_univ_three]; norm_num }
    have hmem : (marginalFst W_asym).mutualInfo p0 = 1 - binaryEntropy (1 / 5) := by
      rw [W_asym_I1]; unfold asymIY1; simp [p0]; norm_num [binaryEntropy_half]
    rw [← hmem]
    exact le_csSup ⟨1 - binaryEntropy (1 / 5), by rintro _ ⟨p, rfl⟩; exact hle_c1 p⟩ ⟨p0, rfl⟩

lemma W_asym_capAchievingSet_iff (p : ProbDist (Fin 3)) :
    p ∈ capAchievingSet W_asym ↔ p.pmf 0 = 1 / 2 := by
  change (marginalFst W_asym).mutualInfo p = C₁ W_asym ↔ p.pmf 0 = 1 / 2
  rw [W_asym_I1, W_asym_C1]; unfold asymIY1
  have h0 : 0 ≤ p.pmf 0 := p.nonneg 0
  have h1 : p.pmf 0 ≤ 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; linarith [p.nonneg 1, p.nonneg 2]
  constructor
  · intro heq
    have hb : binaryEntropy ((1 + 3 * p.pmf 0) / 5) = 1 := by linarith
    by_contra hne
    have ha_ne : (1 + 3 * p.pmf 0) / 5 ≠ 1 / 2 := by intro h; apply hne; linarith
    have hlt : binaryEntropy ((1 + 3 * p.pmf 0) / 5) < binaryEntropy (1 / 2) := by
      let a := (1 + 3 * p.pmf 0) / 5
      have ha0 : 0 ≤ a := by simp only [a]; linarith
      have ha1 : a ≤ 1 := by simp only [a]; linarith
      have hmid := strictConcaveOn_binaryEntropy.2 (x := a) (y := 1 - a) ⟨ha0, ha1⟩ ⟨by linarith, by linarith⟩
        (by intro h; dsimp only [a] at h; apply ha_ne; linarith)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have harg : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (1 - a) = 1 / 2 := by ring
      simp only [smul_eq_mul, harg, binaryEntropy_symm] at hmid
      linarith
    rw [binaryEntropy_half] at hlt
    linarith
  · intro h; rw [h]; norm_num [binaryEntropy_half]

lemma W_asym_I2 (p : ProbDist (Fin 3)) :
    (marginalSnd W_asym).mutualInfo p = asymIY2 (p.pmf 0) (p.pmf 1) := by
  rw [← dmcMIVec_toVec]
  unfold dmcMIVec entropyVec toVec asymIY2
  have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
  have hy2_f : ∑ x : Fin 3, p.pmf x * (marginalSnd W_asym).trans x false = p.pmf 0 / 4 + p.pmf 1 := by
    rw [Fin.sum_univ_three]; simp [W_asym_marginalSnd]; ring
  have hy2_t : ∑ x : Fin 3, p.pmf x * (marginalSnd W_asym).trans x true = 1 - (p.pmf 0 / 4 + p.pmf 1) := by
    rw [Fin.sum_univ_three]; simp [W_asym_marginalSnd]; linarith
  have hcond : ∑ x : Fin 3, p.pmf x * ∑ y : Bool, negPLogP ((marginalSnd W_asym).trans x y) =
      p.pmf 0 * binaryEntropy (1 / 4) := by
    rw [Fin.sum_univ_three]
    have h0 : negPLogP (0 : ℝ) = 0 := by simp [negPLogP]
    have h1 : negPLogP (1 : ℝ) = 0 := by simp [negPLogP, log2]
    have h14 : negPLogP (3 / 4 : ℝ) + negPLogP (1 / 4 : ℝ) = binaryEntropy (1 / 4) := by
      unfold binaryEntropy; norm_num; ring
    simp only [Fintype.sum_bool, W_asym_marginalSnd, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte, h0, h1, add_zero, zero_add, mul_zero]
    rw [h14]
  rw [dmc_joint_entropy_eq (marginalSnd W_asym) p, hcond, Fintype.sum_bool]; dsimp only
  rw [hy2_t, hy2_f]
  have hbe : negPLogP (1 - (p.pmf 0 / 4 + p.pmf 1)) + negPLogP (p.pmf 0 / 4 + p.pmf 1) =
      binaryEntropy (p.pmf 0 / 4 + p.pmf 1) := by
    unfold binaryEntropy; ring
  linarith

lemma W_asym_HK (p : ProbDist (Fin 3)) :
    shannonEntropy (p.map (kappa W_asym)) = binaryEntropy (p.pmf 0) := by
  have hK_ne : kappa W_asym 0 ≠ kappa W_asym 1 := by rw [ne_eq, W_asym_kappa_eq_iff]; simp
  have hK_12 : kappa W_asym 2 = kappa W_asym 1 := (W_asym_kappa_eq_iff 2 1).2 (by simp)
  unfold shannonEntropy
  have hzero : ∀ k : RowClass W_asym, k ∉ ({kappa W_asym 0, kappa W_asym 1} : Finset _) →
      negPLogP ((p.map (kappa W_asym)).pmf k) = 0 := fun k hk => by
    have hs0 : (p.map (kappa W_asym)).pmf k = 0 := by
      simp only [ProbDist.map]; rw [Fin.sum_univ_three]
      have h0 : kappa W_asym 0 ≠ k := fun h => hk (by simp [h])
      have h1 : kappa W_asym 1 ≠ k := fun h => hk (by simp [h])
      have h2 : kappa W_asym 2 ≠ k := by rw [hK_12]; exact h1
      simp [h0, h1, h2]
    simp [hs0, negPLogP]
  rw [← Finset.sum_subset (Finset.subset_univ {kappa W_asym 0, kappa W_asym 1}) (fun k _ hk => hzero k hk)]
  rw [Finset.sum_pair hK_ne]
  have hs0 : (p.map (kappa W_asym)).pmf (kappa W_asym 0) = p.pmf 0 := by
    simp only [ProbDist.map]; rw [Fin.sum_univ_three]; simp [hK_12, hK_ne.symm]
  have hs1 : (p.map (kappa W_asym)).pmf (kappa W_asym 1) = 1 - p.pmf 0 := by
    simp only [ProbDist.map]; rw [Fin.sum_univ_three]; simp [hK_12, hK_ne]
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; linarith
  rw [hs0, hs1]; unfold binaryEntropy; rfl

lemma W_asym_f12 (p : ProbDist (Fin 3)) :
    f12Func W_asym p = asymF12 (p.pmf 0) (p.pmf 1) := by
  unfold f12Func asymF12; rw [W_asym_I2, W_asym_I1]

lemma W_asym_f2K (p : ProbDist (Fin 3)) :
    f2KFunc W_asym p = asymF2K (p.pmf 0) (p.pmf 1) := by
  unfold f2KFunc asymF2K; rw [W_asym_I2, W_asym_HK]; unfold asymIY2; ring

lemma W_asym_g (p : ProbDist (Fin 3)) (hp : p ∈ capAchievingSet W_asym) :
    gFunc W_asym p = (1 / 2) * binaryEntropy (2 * p.pmf 1) := by
  have hp0 : p.pmf 0 = 1 / 2 := (W_asym_capAchievingSet_iff p).1 hp
  have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
  rw [← gVec_toVec]; unfold gVec
  have hI2 : dmcMIVec (marginalSnd W_asym) (toVec p) = binaryEntropy (p.pmf 0 / 4 + p.pmf 1) - p.pmf 0 * binaryEntropy (1 / 4) := by
    rw [dmcMIVec_toVec, W_asym_I2]; rfl
  have hK_ne : kappa W_asym 0 ≠ kappa W_asym 1 := by rw [ne_eq, W_asym_kappa_eq_iff]; simp
  have hK_12 : kappa W_asym 2 = kappa W_asym 1 := (W_asym_kappa_eq_iff 2 1).2 (by simp)
  have hHK : entropyVec (fun k => ∑ x : Fin 3, if kappa W_asym x = k then toVec p x else 0) = 1 := by
    have h1 := W_asym_HK p
    rw [hp0, binaryEntropy_half] at h1
    rw [← h1]; unfold shannonEntropy entropyVec ProbDist.map toVec; rfl
  have hHY2 : entropyVec (fun y2 => ∑ x : Fin 3, toVec p x * (marginalSnd W_asym).trans x y2) =
      binaryEntropy (p.pmf 0 / 4 + p.pmf 1) := by
    unfold entropyVec; rw [Fintype.sum_bool]; dsimp only
    have hf : ∑ x : Fin 3, toVec p x * (marginalSnd W_asym).trans x false = p.pmf 0 / 4 + p.pmf 1 := by
      rw [Fin.sum_univ_three]; simp [toVec, W_asym_marginalSnd]; ring
    have ht : ∑ x : Fin 3, toVec p x * (marginalSnd W_asym).trans x true = 1 - (p.pmf 0 / 4 + p.pmf 1) := by
      rw [Fin.sum_univ_three]; simp [toVec, W_asym_marginalSnd]; linarith
    rw [ht, hf]; unfold binaryEntropy; ring
  have hHKY2 : ∑ ky : RowClass W_asym × Bool,
      negPLogP (∑ x : Fin 3, if kappa W_asym x = ky.1 then toVec p x * (marginalSnd W_asym).trans x ky.2 else 0) =
      1 + (1 / 2) * binaryEntropy (1 / 4) + (1 / 2) * binaryEntropy (2 * p.pmf 1) := by
    rw [Fintype.sum_prod_type]
    have hzero : ∀ k : RowClass W_asym, k ∉ ({kappa W_asym 0, kappa W_asym 1} : Finset _) →
        ∑ y2 : Bool, negPLogP (∑ x : Fin 3, if kappa W_asym x = k then toVec p x * (marginalSnd W_asym).trans x y2 else 0) = 0 :=
      fun k hk => Finset.sum_eq_zero fun y2 _ => by
        have hs0 : (∑ x : Fin 3, if kappa W_asym x = k then toVec p x * (marginalSnd W_asym).trans x y2 else 0) = 0 := by
          rw [Fin.sum_univ_three]
          have h0 : kappa W_asym 0 ≠ k := fun h => hk (by simp [h])
          have h1 : kappa W_asym 1 ≠ k := fun h => hk (by simp [h])
          have h2 : kappa W_asym 2 ≠ k := by rw [hK_12]; exact h1
          simp [h0, h1, h2]
        simp [hs0, negPLogP]
    rw [← Finset.sum_subset (Finset.subset_univ {kappa W_asym 0, kappa W_asym 1}) (fun k _ hk => hzero k hk)]
    rw [Finset.sum_pair hK_ne, Fintype.sum_bool, Fintype.sum_bool]
    have h0f : (∑ x : Fin 3, if kappa W_asym x = kappa W_asym 0 then toVec p x * (marginalSnd W_asym).trans x false else 0) = (1 / 4 : ℝ) / 2 := by
      rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne.symm, W_asym_marginalSnd, hp0]; norm_num
    have h0t : (∑ x : Fin 3, if kappa W_asym x = kappa W_asym 0 then toVec p x * (marginalSnd W_asym).trans x true else 0) = (3 / 4 : ℝ) / 2 := by
      rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne.symm, W_asym_marginalSnd, hp0]; norm_num
    have h1f : (∑ x : Fin 3, if kappa W_asym x = kappa W_asym 1 then toVec p x * (marginalSnd W_asym).trans x false else 0) = (2 * p.pmf 1) / 2 := by
      rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne, W_asym_marginalSnd]
    have h1t : (∑ x : Fin 3, if kappa W_asym x = kappa W_asym 1 then toVec p x * (marginalSnd W_asym).trans x true else 0) = (1 - 2 * p.pmf 1) / 2 := by
      rw [Fin.sum_univ_three]; simp [toVec, hK_12, hK_ne, W_asym_marginalSnd]; linarith
    rw [h0f, h0t, h1f, h1t]
    have hscale : ∀ t : ℝ, 0 ≤ t → negPLogP (t / 2) = (1 / 2) * negPLogP t + t / 2 := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp [negPLogP]
      · unfold negPLogP
        rw [if_neg (by linarith), if_neg (by linarith), log2_div_pos htpos (by norm_num)]
        have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'
        rw [hlog2_2]; ring
    rw [hscale (3 / 4) (by norm_num), hscale (1 / 4) (by norm_num),
      hscale (1 - 2 * p.pmf 1) (by linarith [p.nonneg 2]), hscale (2 * p.pmf 1) (by linarith [p.nonneg 1])]
    have hbe1 : negPLogP (3 / 4 : ℝ) + negPLogP (1 / 4 : ℝ) = binaryEntropy (1 / 4) := by
      unfold binaryEntropy; norm_num; ring
    have hbe2 : negPLogP (1 - 2 * p.pmf 1) + negPLogP (2 * p.pmf 1) = binaryEntropy (2 * p.pmf 1) := by
      unfold binaryEntropy; ring
    linarith
  rw [hI2, hHK, hHY2, hHKY2, hp0]; ring

/-! ### Elementary Gibbs upper-bound identity -/

/-- For `lam > 0`, `β : ℝ`, and `y ∈ [0, 1]`,
`lam * h₂(y) + β * y ≤ lam * log₂(1 + 2^(β / lam))`. -/
lemma gibbs_binaryEntropy_le {lam β y : ℝ} (hlam : 0 < lam) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    lam * binaryEntropy y + β * y ≤ lam * log2 (1 + (2 : ℝ) ^ (β / lam)) := by
  let Z : ℝ := 1 + (2 : ℝ) ^ (β / lam)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (β / lam) := by positivity
  have hZpos : 0 < Z := by positivity
  let P : ProbDist Bool :=
    { pmf := fun b => if b then y else 1 - y
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp [Fintype.sum_bool] }
  let Q : ProbDist Bool :=
    { pmf := fun b => if b then (2 : ℝ) ^ (β / lam) / Z else 1 / Z
      nonneg := fun b => by cases b <;> simp <;> positivity
      sum_one := by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← add_div, add_comm]; exact div_self hZpos.ne' }
  have hkl : 0 ≤ klDivergence P Q :=
    klDivergence_nonneg P Q (fun b hQ0 => by
      cases b
      · exact absurd hQ0 (div_pos one_pos hZpos).ne'
      · exact absurd hQ0 (div_pos h2pos hZpos).ne')
  have hkl_eq : klDivergence P Q = log2 Z - binaryEntropy y - (β / lam) * y := by
    unfold klDivergence
    rw [Fintype.sum_bool]
    have hlog2_pow : log2 ((2 : ℝ) ^ (β / lam)) = β / lam := by
      unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]
    have hlog2_1 : log2 1 = 0 := by unfold log2; simp
    have htrue : (if P.pmf true ≤ 0 then 0 else P.pmf true * log2 (P.pmf true / Q.pmf true)) =
        -negPLogP y - y * (β / lam) + y * log2 Z := by
      simp only [P, Q, ↓reduceIte]
      rcases eq_or_lt_of_le hy0 with rfl | hypos
      · simp [negPLogP]
      · rw [if_neg (not_le.mpr hypos), log2_div_pos hypos (div_pos h2pos hZpos),
          log2_div_pos h2pos hZpos, hlog2_pow]
        unfold negPLogP; rw [if_neg (not_le.mpr hypos)]; ring
    have hfalse : (if P.pmf false ≤ 0 then 0 else P.pmf false * log2 (P.pmf false / Q.pmf false)) =
        -negPLogP (1 - y) + (1 - y) * log2 Z := by
      simp only [P, Q, Bool.false_eq_true, ↓reduceIte]
      rcases eq_or_lt_of_le (show 0 ≤ 1 - y by linarith) with h1y | h1ypos
      · have hy_eq : 1 - y = 0 := h1y.symm
        simp [hy_eq, negPLogP]
      · rw [if_neg (not_le.mpr h1ypos), log2_div_pos h1ypos (div_pos one_pos hZpos),
          log2_div_pos one_pos hZpos, hlog2_1]
        unfold negPLogP; rw [if_neg (not_le.mpr h1ypos)]; ring
    rw [htrue, hfalse]; unfold binaryEntropy; ring
  rw [hkl_eq] at hkl
  have hmul := mul_le_mul_of_nonneg_left hkl hlam.le
  have hcancel : lam * (β / lam) = β := mul_div_cancel₀ β hlam.ne'
  nlinarith

/-! ### Theorem 4 (`thm:separation`): Analytic Bridge from Certified Numerical Certificate -/

/-- Exact rational capacity-achieving law `p* = (1/2, 13/40, 7/40)` for Step 1 of Theorem 4. -/
noncomputable def pStarAsym : ProbDist (Fin 3) where
  pmf := ![1 / 2, 13 / 40, 7 / 40]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; norm_num

/-- Conditional distribution `q₁ = (20/27, 0, 7/27)` given `X ≠ 1` in Step 1 of Theorem 4. -/
noncomputable def q1Asym : ProbDist (Fin 3) where
  pmf := ![20 / 27, 0, 7 / 27]
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; norm_num

/-- **Theorem 4 Analytic Bridge (`thm:separation`)**:
Combines Lemma 2 (`asym_edge_convexity` and `asym_1d_convex_reduction`), Theorem 2
(`corner_duality_part_b` and `corner_duality_part_c`), and `gibbs_binaryEntropy_le` with the
finite certified 160-bit interval-arithmetic inequalities checked by
`paper/broadcast-channel-corner-duality/code/verify_corner_duality.py` (`NUMERIC`) to deduce:
`cornerMarton W_asym ≤ 0.3601473 < 0.3945595 ≤ cornerUV W_asym`
and `cornerUV W_asym - cornerMarton W_asym ≥ 0.0344122`. -/
theorem asym_separation_analytic_bridge
    -- Step 1 certified numerical inequalities (from verify_corner_duality.py):
    (h_uv_g : (0.3945595 : ℝ) ≤ (1 / 2) * binaryEntropy (13 / 20))
    (h_uv_D : (0.3945595 : ℝ) ≤ f12Func W_asym pStarAsym - (27 / 40) * f12Func W_asym q1Asym)
    -- Step 2 certified 12-subinterval dual certificate (from verify_corner_duality.py):
    (L0 L1 L2 : ℝ)
    (t : Fin 13 → ℝ) (ht0 : t 0 = 0) (ht12 : t 12 = 1)
    (ht_mono : ∀ j : Fin 12, t j.castSucc ≤ t j.succ)
    (c0 c1 c2 a b : Fin 12 → ℝ)
    (ha_int : ∀ j : Fin 12, 0 < a j ∧ a j < 1)
    (hb_int : ∀ j : Fin 12, 0 < b j ∧ b j < 1)
    (hc0 : ∀ j : Fin 12, c0 j ≤ min (phiL (b j) + (1 - b j) * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) (b j))
                                     (phiR (a j) + (1 - a j) * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) (a j)))
    (hc1 : ∀ j : Fin 12, c1 j ≤ phiR (a j) - a j * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) (a j))
    (hc2 : ∀ j : Fin 12, c2 j ≤ phiL (b j) - b j * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) (b j))
    (hML : ∀ j : Fin 12, asymM (c0 j) (c1 j) (c2 j) L0 L1 L2 (t j.castSucc) ≤ 0)
    (hMR : ∀ j : Fin 12, asymM (c0 j) (c1 j) (c2 j) L0 L1 L2 (t j.succ) ≤ 0)
    (h_gibbs_const : (4 / 5 : ℝ) * log2 (1 + (2 : ℝ) ^ ((L1 - L2) / (4 / 5 : ℝ))) -
        (1 / 8 : ℝ) * (L1 - L2) + (1 / 2 : ℝ) * (L0 + L2) -
        (4 / 5 : ℝ) * ((1 / 2 : ℝ) * binaryEntropy (1 / 4) + (1 - binaryEntropy (1 / 5))) ≤ 0.3601473) :
    cornerMarton W_asym ≤ 0.3601473 ∧
    0.3945595 ≤ cornerUV W_asym ∧
    0.0344122 ≤ cornerUV W_asym - cornerMarton W_asym := by
  classical
  -- Step 1: UV lower bound via Theorem 2(b) at pStarAsym
  have hpstar_cap : pStarAsym ∈ capAchievingSet W_asym :=
    (W_asym_capAchievingSet_iff pStarAsym).2 (by simp [pStarAsym])
  have hg_ge : (0.3945595 : ℝ) ≤ gFunc W_asym pStarAsym := by
    rw [W_asym_g pStarAsym hpstar_cap]
    have h13 : 2 * pStarAsym.pmf 1 = 13 / 20 := by simp [pStarAsym]; norm_num
    rw [h13]; exact h_uv_g
  have hD_ge : (0.3945595 : ℝ) ≤ DFunc W_asym pStarAsym := by
    -- Use convex decomposition pStarAsym = (13/40) * delta(1) + (27/40) * q1Asym
    have hf12_d1 : f12Func W_asym (ProbDist.delta (1 : Fin 3)) = 0 := by
      rw [W_asym_f12]; unfold asymF12 asymIY2 asymIY1
      simp [ProbDist.delta, binaryEntropy_one]
    have hconv_le : convexEnv (f12Func W_asym) pStarAsym ≤
        (13 / 40 : ℝ) * f12Func W_asym (ProbDist.delta 1) + (27 / 40 : ℝ) * f12Func W_asym q1Asym := by
      unfold convexEnv
      have hbdd : BddAbove (Set.range fun u => -f12Func W_asym u) :=
        (bddAbove_of_continuous_on_simplex (f := fun u => -f12Func W_asym u)
          (continuous_f12Vec W_asym).neg (fun u => by simp [f12Vec_toVec])).1
      have h := convexComb_le_concaveEnv hbdd pStarAsym (![13 / 40, 27 / 40] : Fin 2 → ℝ)
        (![ProbDist.delta 1, q1Asym]) (fun j => by fin_cases j <;> norm_num)
        (by rw [Fin.sum_univ_two]; norm_num)
        (fun x => by rw [Fin.sum_univ_two]; fin_cases x <;> simp [pStarAsym, q1Asym, ProbDist.delta] <;> norm_num)
      rw [Fin.sum_univ_two] at h; simp at h; linarith
    unfold DFunc
    rw [hf12_d1, mul_zero, zero_add] at hconv_le
    linarith
  have hUV_ge : (0.3945595 : ℝ) ≤ cornerUV W_asym := by
    rw [corner_duality_part_b W_asym]
    have hbdd : BddAbove { v : ℝ | ∃ p ∈ capAchievingSet W_asym, v = min (gFunc W_asym p) (DFunc W_asym p) } := by
      refine ⟨1 / 2, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      refine (min_le_left _ _).trans ?_
      rw [W_asym_g p hp]
      have hp0 := (W_asym_capAchievingSet_iff p).1 hp
      have hs := p.sum_one; rw [Fin.sum_univ_three] at hs
      linarith [binaryEntropy_le_one (p := 2 * p.pmf 1) (by linarith [p.nonneg 1]) (by linarith [p.nonneg 2])]
    exact (le_min hg_ge hD_ge).trans (le_csSup hbdd ⟨pStarAsym, hpstar_cap, rfl⟩)
  -- Step 2: Marton upper bound via Lemma 2 + Gibbs + Theorem 2(c)
  -- First show t is monotone on Fin 13, so every q0 ∈ [0, 1] lies in some [t j, t (j+1)]
  have ht_bounds : ∀ j : Fin 13, 0 ≤ t j ∧ t j ≤ 1 := by
    have hle : ∀ i j : Fin 13, i ≤ j → t i ≤ t j := by
      intro i j hij
      induction h : j.1 - i.1 generalizing i j with
      | zero =>
        have : i = j := Fin.ext (by omega)
        subst this; exact le_rfl
      | succ d ih =>
        have hlt : i.1 < 12 := by omega
        let i' : Fin 13 := ⟨i.1 + 1, by omega⟩
        have hstep : t i ≤ t i' := by
          have hm := ht_mono ⟨i.1, hlt⟩
          have h1 : (⟨i.1, hlt⟩ : Fin 12).castSucc = i := Fin.ext rfl
          have h2 : (⟨i.1, hlt⟩ : Fin 12).succ = i' := Fin.ext rfl
          rwa [h1, h2] at hm
        exact hstep.trans (ih i' j (by show i.1 + 1 ≤ j.1; omega) (by dsimp only [i']; omega))
    intro j
    exact ⟨ht0 ▸ hle 0 j (Fin.zero_le j), ht12 ▸ hle j 12 (Fin.le_last j)⟩
  have hcover : ∀ q0 : ℝ, 0 ≤ q0 → q0 ≤ 1 → ∃ j : Fin 12, t j.castSucc ≤ q0 ∧ q0 ≤ t j.succ := by
    intro q0 hq0 hq1
    by_contra hnone
    push Not at hnone
    -- By induction on k ≤ 12, t k < q0; contradiction at k = 12 since t 12 = 1 ≥ q0!
    have hlt : ∀ k : Fin 13, t k < q0 ∨ (k = 0 ∧ t 0 = q0) := by
      intro k
      induction hk : k.1 generalizing k with
      | zero =>
        have hk0 : k = 0 := Fin.ext hk
        subst hk0
        rcases eq_or_lt_of_le (ht0.symm ▸ hq0) with heq | hlt
        · right; exact ⟨rfl, heq⟩
        · left; exact hlt
      | succ m ih =>
        have hm12 : m < 12 := by omega
        let km : Fin 13 := ⟨m, by omega⟩
        have hprev : t km ≤ q0 := by
          rcases ih km rfl with h1 | ⟨hkm0, h2⟩
          · exact h1.le
          · rw [hkm0]; exact h2.le
        have hstep := hnone ⟨m, hm12⟩ hprev
        left
        have hk_eq : (⟨m, hm12⟩ : Fin 12).succ = k := Fin.ext (by simp [Fin.succ, hk])
        rw [← hk_eq]; exact hstep
    rcases hlt 12 with h1 | ⟨h0, _⟩
    · rw [ht12] at h1; linarith
    · exact absurd h0 (by decide)
  -- Pointwise dual bound: ∀ q : ProbDist (Fin 3), GKFunc W_asym q - (4/5) f12Func W_asym q ≤ L(q)
  let Lfun : ProbDist (Fin 3) → ℝ := fun q => L0 * q.pmf 0 + L1 * q.pmf 1 + L2 * q.pmf 2
  have hpt : ∀ q : ProbDist (Fin 3), GKFunc W_asym q - (4 / 5 : ℝ) * f12Func W_asym q ≤ Lfun q := fun q => by
    have hsum : q.pmf 0 + q.pmf 1 + q.pmf 2 = 1 := by
      have hs := q.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
    obtain ⟨j, hqL, hqR⟩ := hcover (q.pmf 0) (q.nonneg 0) (by linarith [q.nonneg 1, q.nonneg 2])
    -- By Lemma 2(a), ℓ_j ≤ f2K everywhere on Δ₂, hence ℓ_j(q) ≤ convexEnv (f2KFunc W_asym) q
    have hell_le_f2K : ∀ u : ProbDist (Fin 3),
        c0 j * u.pmf 0 + c1 j * u.pmf 1 + c2 j * u.pmf 2 ≤ f2KFunc W_asym u := fun u => by
      rw [W_asym_f2K]
      have husum : u.pmf 0 + u.pmf 1 + u.pmf 2 = 1 := by
        have hs := u.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
      exact (asym_edge_convexity).2.2 (c0 j) (c1 j) (c2 j) (a j) (b j)
        (ha_int j).1 (ha_int j).2 (hb_int j).1 (hb_int j).2 (hc0 j) (hc1 j) (hc2 j)
        (u.pmf 0) (u.pmf 1) (u.pmf 2) (u.nonneg 0) (u.nonneg 1) (u.nonneg 2) husum
    have hell_le_vex : c0 j * q.pmf 0 + c1 j * q.pmf 1 + c2 j * q.pmf 2 ≤ convexEnv (f2KFunc W_asym) q := by
      -- Since ℓ_j is affine and ℓ_j ≤ f2K, -f2K ≤ -ℓ_j, so concaveEnv (-f2K) q ≤ -ℓ_j(q)
      obtain ⟨r, w, qs, _, hw0, hw1, hmean, hconc⟩ :=
        caratheodory_concaveEnv_card (f := fun u => -f2KFunc W_asym u)
          (continuous_f2KVec W_asym).neg (fun u => by simp [f2KVec_toVec]) q
      unfold convexEnv
      have h1 : ∑ i, w i * (-f2KFunc W_asym (qs i)) ≤
          ∑ i, w i * (-(c0 j * (qs i).pmf 0 + c1 j * (qs i).pmf 1 + c2 j * (qs i).pmf 2)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (neg_le_neg (hell_le_f2K (qs i))) (hw0 i)
      have h2 : ∑ i, w i * (-(c0 j * (qs i).pmf 0 + c1 j * (qs i).pmf 1 + c2 j * (qs i).pmf 2)) =
          -(c0 j * q.pmf 0 + c1 j * q.pmf 1 + c2 j * q.pmf 2) := by
        have hs : ∀ x : Fin 3, ∑ i, w i * (qs i).pmf x = q.pmf x := hmean
        have hsplit : ∑ i, w i * (-(c0 j * (qs i).pmf 0 + c1 j * (qs i).pmf 1 + c2 j * (qs i).pmf 2)) =
            -(c0 j * (∑ i, w i * (qs i).pmf 0) + c1 j * (∑ i, w i * (qs i).pmf 1) +
              c2 j * (∑ i, w i * (qs i).pmf 2)) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hs 0, hs 1, hs 2]
      linarith
    -- By Lemma 2(b), asymF2K(q) - ℓ_j(q) - (4/5) asymF12(q) ≤ L(q)
    have hred := asym_1d_convex_reduction (c0 j) (c1 j) (c2 j) L0 L1 L2 (t j.castSucc) (t j.succ)
      (ht_bounds j.castSucc).1 (ht_mono j) (ht_bounds j.succ).2 (hML j) (hMR j)
      (q.pmf 0) (q.pmf 1) (q.pmf 2) (q.nonneg 0) (q.nonneg 1) (q.nonneg 2) hsum hqL hqR
    unfold GKFunc Lfun
    rw [W_asym_f2K, W_asym_f12]
    linarith
  -- Since Lfun is affine, concaveEnv (G_K - (4/5) f12) p ≤ Lfun p for all p
  have hcav_le : ∀ p : ProbDist (Fin 3),
      concaveEnv (fun q => GKFunc W_asym q - (4 / 5 : ℝ) * f12Func W_asym q) p ≤ Lfun p := fun p => by
    -- Any convex combination ∑ w_i q_i = p has ∑ w_i (G_K - (4/5) f12)(q_i) ≤ ∑ w_i Lfun(q_i) = Lfun(p)
    unfold concaveEnv
    refine csSup_le ⟨GKFunc W_asym p - (4 / 5 : ℝ) * f12Func W_asym p, 1, fun _ => 1, fun _ => p,
      fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩ ?_
    rintro _ ⟨r, w, qs, hw0, hw1, hmean, rfl⟩
    have h1 : ∑ i, w i * (GKFunc W_asym (qs i) - (4 / 5 : ℝ) * f12Func W_asym (qs i)) ≤
        ∑ i, w i * Lfun (qs i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt (qs i)) (hw0 i)
    have h2 : ∑ i, w i * Lfun (qs i) = Lfun p := by
      unfold Lfun
      have hsplit : ∑ i, w i * (L0 * (qs i).pmf 0 + L1 * (qs i).pmf 1 + L2 * (qs i).pmf 2) =
          L0 * (∑ i, w i * (qs i).pmf 0) + L1 * (∑ i, w i * (qs i).pmf 1) + L2 * (∑ i, w i * (qs i).pmf 2) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, hmean 0, hmean 1, hmean 2]
    linarith
  -- For every p ∈ capAchievingSet W_asym, mStar W_asym p ≤ psiCurve W_asym p (4/5) ≤ 0.3601473
  have hm_le : ∀ p ∈ capAchievingSet W_asym, mStar W_asym p ≤ 0.3601473 := fun p hp => by
    have hp0 : p.pmf 0 = 1 / 2 := (W_asym_capAchievingSet_iff p).1 hp
    have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
      have hs := p.sum_one; rw [Fin.sum_univ_three] at hs; exact hs
    have hbdd : BddBelow { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W_asym p lam } := by
      have hcp : ContinuousOn (fun lam => psiCurve W_asym p lam) (Set.Icc (0 : ℝ) 1) := by
        have hcomp_c : ContinuousOn (fun lam : ℝ => (toVec p, lam)) (Set.Icc (0 : ℝ) 1) :=
          (continuous_const.prodMk continuous_id).continuousOn
        have hc := (corner_duality_part_a W_asym).2.1.comp hcomp_c (fun lam hlam => ⟨toVec_mem_simplex p, hlam⟩)
        refine hc.congr fun lam _ => by simp [toVec_mem_simplex, ofSimplex_toVec]
      obtain ⟨l0, _, hl0⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hcp
      exact ⟨psiCurve W_asym p l0, by rintro _ ⟨l, hl, rfl⟩; exact hl0 hl⟩
    have hm_psi : mStar W_asym p ≤ psiCurve W_asym p (4 / 5) :=
      csInf_le hbdd ⟨4 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hpsi_le : psiCurve W_asym p (4 / 5) ≤ (4 / 5 : ℝ) * f12Func W_asym p + Lfun p := by
      unfold psiCurve; linarith [hcav_le p]
    -- Substitute y = 1/8 + p.pmf 1 ∈ [0, 1] and apply gibbs_binaryEntropy_le!
    let y : ℝ := 1 / 8 + p.pmf 1
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith [p.nonneg 1]
    have hy1 : y ≤ 1 := by dsimp only [y]; linarith [p.nonneg 1, p.nonneg 2]
    have halg : (4 / 5 : ℝ) * f12Func W_asym p + Lfun p =
        ((4 / 5 : ℝ) * binaryEntropy y + (L1 - L2) * y) -
        (1 / 8 : ℝ) * (L1 - L2) + (1 / 2 : ℝ) * (L0 + L2) -
        (4 / 5 : ℝ) * ((1 / 2 : ℝ) * binaryEntropy (1 / 4) + (1 - binaryEntropy (1 / 5))) := by
      rw [W_asym_f12]; unfold asymF12 asymIY2 asymIY1 Lfun
      have harg1 : (1 + 3 * p.pmf 0) / 5 = 1 / 2 := by rw [hp0]; norm_num
      have harg2 : p.pmf 0 / 4 + p.pmf 1 = y := by rw [hp0]; dsimp only [y]; ring
      have hp2 : p.pmf 2 = 1 / 2 - p.pmf 1 := by linarith
      rw [harg1, binaryEntropy_half, harg2, hp0, hp2]
      dsimp only [y]; ring
    have hgibbs := gibbs_binaryEntropy_le (lam := 4 / 5) (β := L1 - L2) (y := y) (by norm_num) hy0 hy1
    linarith
  -- Conclude via Theorem 2(c)
  have hM_le : cornerMarton W_asym ≤ 0.3601473 := by
    obtain ⟨hM_eq, pstar, _, _, _, hpstar, _, _, _, _, hM_pstar, _⟩ := corner_duality_part_c W_asym
    rw [hM_pstar]
    exact hm_le pstar hpstar
  exact ⟨hM_le, hUV_ge, by linarith⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
