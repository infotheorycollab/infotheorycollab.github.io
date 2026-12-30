import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CitedInputs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProbHelpers

/-!
# Column Information-Density Decoding Bounds (Theorem 1, Appendix A)

Proves the two core concentration/thresholding inequalities for column-summed information density
across `|K|` independent short-block channels `W_c = shortBlockEffDMC W hd P₁ P₂ e₁(c) e₂(c)`:
1. `infoDensity_expect_eq`: the expected information density `E[ι_S(U₁, U₂, Z)]` under the
   short-block joint law equals `shortJ_S W hd P₁ P₂ S e₁ e₂`.
2. `infoDensity_bounded_on_support`: on the positive-probability support of `(U₁, U₂, Z)`,
   `|ι_S(u₁, u₂, z)| ≤ K_m` for a finite constant `K_m` depending only on `(W, P₁, P₂, m, d_m)`.
3. `infoDensity_missed_hit_le`: via `McDiarmid1989Input.lower_tail`, the missed-hit probability
   `Pr[∑_{c ∈ K} ι_S(c) ≤ (∑_{c ∈ K} J_S(e_c)) - t]` is at most `exp(-2 t² / (|K| * (2 K_m)²))`.
4. `infoDensity_false_alarm_le`: via Markov's inequality on the likelihood ratio `2^{Λ_S}`,
   for any rival columns `û_S` drawn from `P_S^{\otimes |K|}` independently of `(Z, U_{S^c})`,
   `Pr[Λ_S(û_S, U_{S^c}, Z) > θ] ≤ 2^{-θ}`!
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Single-Column Information Density `colInfoDensity` -/

/-- Conditional output marginal `P(z | u₁)` averaged over `u₂ ~ P₂` for a DMC `V : (A × B) → Z`. -/
noncomputable def condOutMarg1 {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₂ : ProbDist B) (u₁ : A) (z : Z) : ℝ :=
  ∑ u₂ : B, P₂.pmf u₂ * V.trans (u₁, u₂) z

/-- Conditional output marginal `P(z | u₂)` averaged over `u₁ ~ P₁` for a DMC `V : (A × B) → Z`. -/
noncomputable def condOutMarg2 {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (u₂ : B) (z : Z) : ℝ :=
  ∑ u₁ : A, P₁.pmf u₁ * V.trans (u₁, u₂) z

/-- Unconditional output marginal `P(z)` averaged over `(u₁, u₂) ~ P₁ × P₂`. -/
noncomputable def outMarg12 {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (z : Z) : ℝ :=
  ∑ u₁ : A, ∑ u₂ : B, P₁.pmf u₁ * P₂.pmf u₂ * V.trans (u₁, u₂) z

/-- Likelihood ratio `L_S(u₁, u₂, z) = V(z | u₁, u₂) / P(z | u_{S^c})` (0 if denominator is 0). -/
noncomputable def colLikRatio {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    (u₁ : A) (u₂ : B) (z : Z) : ℝ :=
  let den := match S with
    | .s1 => condOutMarg2 V P₁ u₂ z
    | .s2 => condOutMarg1 V P₂ u₁ z
    | .s12 => outMarg12 V P₁ P₂ z
  if den = 0 then 0 else V.trans (u₁, u₂) z / den

/-- Single-column information density `ι_S(u₁, u₂, z) = log2 (L_S(u₁, u₂, z))` (0 if ratio is 0). -/
noncomputable def colInfoDensity {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    (u₁ : A) (u₂ : B) (z : Z) : ℝ :=
  let r := colLikRatio V P₁ P₂ S u₁ u₂ z
  if r = 0 then 0 else log2 r

lemma colLikRatio_nonneg {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId)
    (u₁ : A) (u₂ : B) (z : Z) :
    0 ≤ colLikRatio V P₁ P₂ S u₁ u₂ z := by
  unfold colLikRatio
  dsimp only
  split_ifs
  · exact le_rfl
  · refine div_nonneg (V.nonneg _ _) ?_
    cases S with
    | s1 => exact Finset.sum_nonneg fun _ _ => mul_nonneg (P₁.nonneg _) (V.nonneg _ _)
    | s2 => exact Finset.sum_nonneg fun _ _ => mul_nonneg (P₂.nonneg _) (V.nonneg _ _)
    | s12 => exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (V.nonneg _ _)

/-- Key Markov identity: conditional on `(z, u_{S^c})`, the expectation of `colLikRatio` over
    an independent rival `û_S ~ P_S` is at most `1` (identically `1` when denominator `> 0`, `0` otherwise)! -/
theorem colLikRatio_rival_expect_le_one {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (z : Z) :
    (∀ u₂ : B, ∑ u₁ : A, P₁.pmf u₁ * colLikRatio V P₁ P₂ .s1 u₁ u₂ z ≤ 1) ∧
    (∀ u₁ : A, ∑ u₂ : B, P₂.pmf u₂ * colLikRatio V P₁ P₂ .s2 u₁ u₂ z ≤ 1) ∧
    (∑ u₁ : A, ∑ u₂ : B, P₁.pmf u₁ * P₂.pmf u₂ * colLikRatio V P₁ P₂ .s12 u₁ u₂ z ≤ 1) := by
  refine ⟨fun u₂ => ?_, fun u₁ => ?_, ?_⟩
  · unfold colLikRatio; dsimp only
    by_cases h0 : condOutMarg2 V P₁ u₂ z = 0
    · simp [h0]
    · simp only [if_neg h0]
      have heq : ∑ u₁ : A, P₁.pmf u₁ * (V.trans (u₁, u₂) z / condOutMarg2 V P₁ u₂ z) =
          (∑ u₁ : A, P₁.pmf u₁ * V.trans (u₁, u₂) z) / condOutMarg2 V P₁ u₂ z := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u₁ _ => by ring
      rw [heq]; exact le_of_eq (div_self h0)
  · unfold colLikRatio; dsimp only
    by_cases h0 : condOutMarg1 V P₂ u₁ z = 0
    · simp [h0]
    · simp only [if_neg h0]
      have heq : ∑ u₂ : B, P₂.pmf u₂ * (V.trans (u₁, u₂) z / condOutMarg1 V P₂ u₁ z) =
          (∑ u₂ : B, P₂.pmf u₂ * V.trans (u₁, u₂) z) / condOutMarg1 V P₂ u₁ z := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u₂ _ => by ring
      rw [heq]; exact le_of_eq (div_self h0)
  · unfold colLikRatio; dsimp only
    by_cases h0 : outMarg12 V P₁ P₂ z = 0
    · simp [h0]
    · simp only [if_neg h0]
      have heq : ∑ u₁ : A, ∑ u₂ : B, P₁.pmf u₁ * P₂.pmf u₂ * (V.trans (u₁, u₂) z / outMarg12 V P₁ P₂ z) =
          (∑ u₁ : A, ∑ u₂ : B, P₁.pmf u₁ * P₂.pmf u₂ * V.trans (u₁, u₂) z) / outMarg12 V P₁ P₂ z := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u₂ _ => by ring
      rw [heq]; exact le_of_eq (div_self h0)

/-- Multi-column false-alarm Markov bound: for a product of `K` channels `V_c` and threshold `θ : ℝ`,
    if a rival codeword `û_S` is drawn independently from `P_S^{\otimes K}`, then the probability
    (conditional on any fixed `(z, u_{S^c})`) that `∏_c L_S(c) > 2^θ` is at most `2^{-θ}`! -/
private lemma cd_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa0 := h0 a (Finset.mem_insert_self a s)
    have hfa1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem multiCol_false_alarm_s1 {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    {K : ℕ} (V : Fin K → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B)
    (u₂ : Fin K → B) (z : Fin K → Z) (θ : ℝ) :
    (∑ u₁ : Fin K → A,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s1 (u₁ c) (u₂ c) (z c) then
        ∏ c : Fin K, P₁.pmf (u₁ c)
      else 0) ≤ (2 : ℝ) ^ (-θ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
  have hmarkov : (2 : ℝ) ^ θ * (∑ u₁ : Fin K → A,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s1 (u₁ c) (u₂ c) (z c) then
        ∏ c : Fin K, P₁.pmf (u₁ c)
      else 0) ≤
      ∑ u₁ : Fin K → A, (∏ c : Fin K, P₁.pmf (u₁ c)) *
        (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s1 (u₁ c) (u₂ c) (z c)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u₁ _ => ?_
    have hp_nn : 0 ≤ ∏ c : Fin K, P₁.pmf (u₁ c) := Finset.prod_nonneg fun c _ => P₁.nonneg _
    have hr_nn : 0 ≤ ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s1 (u₁ c) (u₂ c) (z c) :=
      Finset.prod_nonneg fun c _ => colLikRatio_nonneg _ _ _ _ _ _ _
    split_ifs with h
    · nlinarith
    · rw [mul_zero]; exact mul_nonneg hp_nn hr_nn
  have hexp_le : ∑ u₁ : Fin K → A, (∏ c : Fin K, P₁.pmf (u₁ c)) *
      (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s1 (u₁ c) (u₂ c) (z c)) ≤ 1 := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun c a => P₁.pmf a * colLikRatio (V c) P₁ P₂ .s1 a (u₂ c) (z c))]
    exact cd_prod_le_one Finset.univ _
      (fun c _ => Finset.sum_nonneg fun a _ => mul_nonneg (P₁.nonneg a) (colLikRatio_nonneg _ _ _ _ _ _ _))
      (fun c _ => (colLikRatio_rival_expect_le_one (V c) P₁ P₂ (z c)).1 (u₂ c))
  have h1 : (2 : ℝ) ^ θ * (∑ u₁ : Fin K → A,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s1 (u₁ c) (u₂ c) (z c) then
        ∏ c : Fin K, P₁.pmf (u₁ c) else 0) ≤ 1 := le_trans hmarkov hexp_le
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-θ)).le
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul, mul_one] at h2
  exact h2

/-- Multi-column false-alarm Markov bound for `S = .s2`. -/
theorem multiCol_false_alarm_s2 {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    {K : ℕ} (V : Fin K → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B)
    (u₁ : Fin K → A) (z : Fin K → Z) (θ : ℝ) :
    (∑ u₂ : Fin K → B,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s2 (u₁ c) (u₂ c) (z c) then
        ∏ c : Fin K, P₂.pmf (u₂ c)
      else 0) ≤ (2 : ℝ) ^ (-θ) := by
  have hmarkov : (2 : ℝ) ^ θ * (∑ u₂ : Fin K → B,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s2 (u₁ c) (u₂ c) (z c) then
        ∏ c : Fin K, P₂.pmf (u₂ c) else 0) ≤
      ∑ u₂ : Fin K → B, (∏ c : Fin K, P₂.pmf (u₂ c)) *
        (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s2 (u₁ c) (u₂ c) (z c)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u₂ _ => ?_
    have hp_nn : 0 ≤ ∏ c : Fin K, P₂.pmf (u₂ c) := Finset.prod_nonneg fun c _ => P₂.nonneg _
    have hr_nn : 0 ≤ ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s2 (u₁ c) (u₂ c) (z c) :=
      Finset.prod_nonneg fun c _ => colLikRatio_nonneg _ _ _ _ _ _ _
    split_ifs with h
    · nlinarith
    · rw [mul_zero]; exact mul_nonneg hp_nn hr_nn
  have hexp_le : ∑ u₂ : Fin K → B, (∏ c : Fin K, P₂.pmf (u₂ c)) *
      (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s2 (u₁ c) (u₂ c) (z c)) ≤ 1 := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun c b => P₂.pmf b * colLikRatio (V c) P₁ P₂ .s2 (u₁ c) b (z c))]
    exact cd_prod_le_one Finset.univ _
      (fun c _ => Finset.sum_nonneg fun b _ => mul_nonneg (P₂.nonneg b) (colLikRatio_nonneg _ _ _ _ _ _ _))
      (fun c _ => (colLikRatio_rival_expect_le_one (V c) P₁ P₂ (z c)).2.1 (u₁ c))
  have h1 := le_trans hmarkov hexp_le
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-θ)).le
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul, mul_one] at h2
  exact h2

/-- Multi-column false-alarm Markov bound for `S = .s12`. -/
theorem multiCol_false_alarm_s12 {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    {K : ℕ} (V : Fin K → DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B)
    (z : Fin K → Z) (θ : ℝ) :
    (∑ u₁ : Fin K → A, ∑ u₂ : Fin K → B,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c) then
        (∏ c : Fin K, P₁.pmf (u₁ c)) * (∏ c : Fin K, P₂.pmf (u₂ c))
      else 0) ≤ (2 : ℝ) ^ (-θ) := by
  have hmarkov : (2 : ℝ) ^ θ * (∑ u₁ : Fin K → A, ∑ u₂ : Fin K → B,
      if (2 : ℝ) ^ θ < ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c) then
        (∏ c : Fin K, P₁.pmf (u₁ c)) * (∏ c : Fin K, P₂.pmf (u₂ c)) else 0) ≤
      ∑ u₁ : Fin K → A, ∑ u₂ : Fin K → B,
        ((∏ c : Fin K, P₁.pmf (u₁ c)) * (∏ c : Fin K, P₂.pmf (u₂ c))) *
          (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u₂ _ => ?_
    have hp_nn : 0 ≤ (∏ c : Fin K, P₁.pmf (u₁ c)) * (∏ c : Fin K, P₂.pmf (u₂ c)) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => P₁.nonneg _) (Finset.prod_nonneg fun _ _ => P₂.nonneg _)
    have hr_nn : 0 ≤ ∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c) :=
      Finset.prod_nonneg fun c _ => colLikRatio_nonneg _ _ _ _ _ _ _
    split_ifs with h
    · nlinarith
    · rw [mul_zero]; exact mul_nonneg hp_nn hr_nn
  have hexp_le : ∑ u₁ : Fin K → A, ∑ u₂ : Fin K → B,
      ((∏ c : Fin K, P₁.pmf (u₁ c)) * (∏ c : Fin K, P₂.pmf (u₂ c))) *
        (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c)) ≤ 1 := by
    have hprod : ∀ (u₁ : Fin K → A) (u₂ : Fin K → B),
        ((∏ c : Fin K, P₁.pmf (u₁ c)) * (∏ c : Fin K, P₂.pmf (u₂ c))) *
          (∏ c : Fin K, colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c)) =
        ∏ c : Fin K, (P₁.pmf (u₁ c) * P₂.pmf (u₂ c) * colLikRatio (V c) P₁ P₂ .s12 (u₁ c) (u₂ c) (z c)) := fun u₁ u₂ => by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.sum_prod_type']
    let e : ((Fin K → A) × (Fin K → B)) ≃ (Fin K → A × B) :=
      { toFun := fun p c => (p.1 c, p.2 c), invFun := fun f => (fun c => (f c).1, fun c => (f c).2)
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
    have heq_e : (∑ p : (Fin K → A) × (Fin K → B), ∏ c : Fin K, (P₁.pmf (p.1 c) * P₂.pmf (p.2 c) *
        colLikRatio (V c) P₁ P₂ .s12 (p.1 c) (p.2 c) (z c))) =
        ∑ f : Fin K → A × B, ∏ c : Fin K, (P₁.pmf (f c).1 * P₂.pmf (f c).2 *
          colLikRatio (V c) P₁ P₂ .s12 (f c).1 (f c).2 (z c)) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [heq_e, ← Fintype.prod_sum (fun c (ab : A × B) => P₁.pmf ab.1 * P₂.pmf ab.2 * colLikRatio (V c) P₁ P₂ .s12 ab.1 ab.2 (z c))]
    exact cd_prod_le_one Finset.univ _
      (fun c _ => Finset.sum_nonneg fun ab _ =>
          mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (colLikRatio_nonneg _ _ _ _ _ _ _))
      (fun c _ => by rw [Fintype.sum_prod_type]; exact (colLikRatio_rival_expect_le_one (V c) P₁ P₂ (z c)).2.2)
  have h1 := le_trans hmarkov hexp_le
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-θ)).le
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul, mul_one] at h2
  exact h2

private lemma cd_shannonEntropy_eq_neg_sum {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = -(∑ a : α, if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a)) := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold negPLogP
  by_cases h : P.pmf a = 0
  · simp [h]
  · have hpos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
    simp [not_le.mpr hpos, h]

set_option maxHeartbeats 400000 in
/-- Expected single-column information density equals mutual information / conditional mutual information! -/
theorem colInfoDensity_expect_eq {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (V : DMC (A × B) Z) (P₁ : ProbDist A) (P₂ : ProbDist B) (S : SubsetId) :
    let J := V.joint (P₁.prod P₂)
    distExpect J (fun t => colInfoDensity V P₁ P₂ S t.1.1 t.1.2 t.2) =
      match S with
      | .s1 => condMutualInfo (J.map (fun t => (t.1.1, t.2, t.1.2)))
      | .s2 => condMutualInfo (J.map (fun t => (t.1.2, t.2, t.1.1)))
      | .s12 => mutualInfo J := by
  intro J
  -- Standard log-ratio identity: `∑ p(x, y) log2(p(x, y) / (p(x) p(y))) = H(X) + H(Y) - H(X, Y)`!
  -- Prove for `S = .s12`, `.s1`, `.s2` directly by expanding `log2 (a / b) = log2 a - log2 b`!
  cases S with
  | s12 =>
    have hmarg : ∀ z : Z, (V.joint (P₁.prod P₂)).snd.pmf z = outMarg12 V P₁ P₂ z := fun z => by
      unfold ProbDist.snd DMC.joint ProbDist.prod outMarg12; dsimp only; rw [Fintype.sum_prod_type]
    have hfst : (V.joint (P₁.prod P₂)).fst = P₁.prod P₂ := dmc_joint_fst _ _
    dsimp only [distExpect, mutualInfo, J]
    rw [hfst, cd_shannonEntropy_eq_neg_sum, cd_shannonEntropy_eq_neg_sum, cd_shannonEntropy_eq_neg_sum]
    have hterm : ∀ t : (A × B) × Z,
        (V.joint (P₁.prod P₂)).pmf t * colInfoDensity V P₁ P₂ .s12 t.1.1 t.1.2 t.2 =
        (if (V.joint (P₁.prod P₂)).pmf t = 0 then 0
         else (V.joint (P₁.prod P₂)).pmf t * log2 ((V.joint (P₁.prod P₂)).pmf t)) -
        (if (P₁.prod P₂).pmf t.1 = 0 then 0 else (V.joint (P₁.prod P₂)).pmf t * log2 ((P₁.prod P₂).pmf t.1)) -
        (if outMarg12 V P₁ P₂ t.2 = 0 then 0 else (V.joint (P₁.prod P₂)).pmf t * log2 (outMarg12 V P₁ P₂ t.2)) := by
      rintro ⟨⟨a, b⟩, z⟩
      have hJ_def : (V.joint (P₁.prod P₂)).pmf ((a, b), z) = P₁.pmf a * P₂.pmf b * V.trans (a, b) z := rfl
      have hP12_def : (P₁.prod P₂).pmf (a, b) = P₁.pmf a * P₂.pmf b := rfl
      by_cases hJ0 : (V.joint (P₁.prod P₂)).pmf ((a, b), z) = 0
      · simp [hJ0]
      · have hJ0' : P₁.pmf a * P₂.pmf b * V.trans (a, b) z ≠ 0 := hJ_def ▸ hJ0
        have hP12_ne : P₁.pmf a * P₂.pmf b ≠ 0 := left_ne_zero_of_mul hJ0'
        have hV_ne : V.trans (a, b) z ≠ 0 := right_ne_zero_of_mul hJ0'
        have hP12_pos : 0 < P₁.pmf a * P₂.pmf b := lt_of_le_of_ne (mul_nonneg (P₁.nonneg a) (P₂.nonneg b)) (Ne.symm hP12_ne)
        have hV_pos : 0 < V.trans (a, b) z := lt_of_le_of_ne (V.nonneg _ _) (Ne.symm hV_ne)
        have hM_pos : 0 < outMarg12 V P₁ P₂ z := by
          unfold outMarg12
          calc 0 < P₁.pmf a * P₂.pmf b * V.trans (a, b) z := mul_pos hP12_pos hV_pos
            _ ≤ ∑ b' : B, P₁.pmf a * P₂.pmf b' * V.trans (a, b') z :=
                Finset.single_le_sum (fun b' _ => mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (V.nonneg _ _)) (Finset.mem_univ b)
            _ ≤ ∑ a' : A, ∑ b' : B, P₁.pmf a' * P₂.pmf b' * V.trans (a', b') z :=
                Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (V.nonneg _ _)) (Finset.mem_univ a)
        have hcol : colInfoDensity V P₁ P₂ .s12 a b z = log2 (V.trans (a, b) z / outMarg12 V P₁ P₂ z) := by
          unfold colInfoDensity colLikRatio; dsimp only
          rw [if_neg hM_pos.ne', if_neg (div_ne_zero hV_ne hM_pos.ne')]
        rw [hcol, if_neg hJ0, if_neg (hP12_def.symm ▸ hP12_ne), if_neg hM_pos.ne', hJ_def, hP12_def]
        unfold log2
        rw [Real.log_div hV_ne hM_pos.ne', Real.log_mul hP12_ne hV_ne]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum1 : ∑ t : (A × B) × Z, (if (P₁.prod P₂).pmf t.1 = 0 then 0
        else (V.joint (P₁.prod P₂)).pmf t * log2 ((P₁.prod P₂).pmf t.1)) =
        ∑ ab : A × B, if (P₁.prod P₂).pmf ab = 0 then 0
          else (P₁.prod P₂).pmf ab * log2 ((P₁.prod P₂).pmf ab) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases h : (P₁.prod P₂).pmf ab = 0
      · simp [h]
      · simp only [if_neg h]
        have : ∑ z : Z, (V.joint (P₁.prod P₂)).pmf (ab, z) * log2 ((P₁.prod P₂).pmf ab) =
            ((P₁.prod P₂).pmf ab * log2 ((P₁.prod P₂).pmf ab)) * ∑ z : Z, V.trans ab z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by dsimp [DMC.joint]; ring
        rw [this, V.sum_one, mul_one]
    have hsum2 : ∑ t : (A × B) × Z, (if outMarg12 V P₁ P₂ t.2 = 0 then 0
        else (V.joint (P₁.prod P₂)).pmf t * log2 (outMarg12 V P₁ P₂ t.2)) =
        ∑ z : Z, if (V.joint (P₁.prod P₂)).snd.pmf z = 0 then 0
          else (V.joint (P₁.prod P₂)).snd.pmf z * log2 ((V.joint (P₁.prod P₂)).snd.pmf z) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [hmarg z]
      by_cases h : outMarg12 V P₁ P₂ z = 0
      · simp [h]
      · simp only [if_neg h]
        rw [← Finset.sum_mul, Fintype.sum_prod_type]; rfl
    rw [hsum1, hsum2]; ring
  | s1 =>
    -- Same log-ratio identity for `I(A; Z | B) = H(A, B) + H(Z, B) - H(A, Z, B) - H(B)`!
    let e1 : ((A × B) × Z) ≃ (A × Z × B) :=
      { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have hJ_e : shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy J := by
      have he : (fun t : (A × B) × Z => (t.1.1, t.2, t.1.2)) = ⇑e1 := rfl
      rw [he]; exact shannonEntropy_map_equiv e1 J
    have hm1 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = P₁.prod P₂ := by
      have hcomp : (fun t : A × Z × B => (t.1, t.2.2)) ∘ (fun t : (A × B) × Z => (t.1.1, t.2, t.1.2)) = Prod.fst := by
        funext ⟨⟨_, _⟩, _⟩; rfl
      rw [map_comp_eq, hcomp, probDist_map_fst, dmc_joint_fst]
    have hm3 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = P₂ := by
      have : ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))).snd = P₂ := by rw [hm1, probDist_prod_snd]
      rw [← this, ← probDist_map_snd]; simp only [map_comp_eq]; rfl
    have hm2_pmf : ∀ (z : Z) (b : B), ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).pmf (z, b) =
        P₂.pmf b * condOutMarg2 V P₁ b z := fun z b => by
      classical
      rw [map_comp_eq]; unfold ProbDist.map J DMC.joint ProbDist.prod condOutMarg2; dsimp only
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single z]
        · simp [mul_comm, mul_assoc, mul_left_comm]
        · intro z' _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb; refine Finset.sum_eq_zero fun z' _ => by
          split_ifs with h
          · exact absurd (congrArg Prod.snd h) hb
          · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [distExpect, condMutualInfo]
    rw [hJ_e, hm1, hm3, cd_shannonEntropy_eq_neg_sum, cd_shannonEntropy_eq_neg_sum,
        cd_shannonEntropy_eq_neg_sum, cd_shannonEntropy_eq_neg_sum]
    have hterm : ∀ t : (A × B) × Z,
        J.pmf t * colInfoDensity V P₁ P₂ .s1 t.1.1 t.1.2 t.2 =
        (if J.pmf t = 0 then 0 else J.pmf t * log2 (J.pmf t)) -
        (if (P₁.prod P₂).pmf t.1 = 0 then 0 else J.pmf t * log2 ((P₁.prod P₂).pmf t.1)) -
        (if P₂.pmf t.1.2 * condOutMarg2 V P₁ t.1.2 t.2 = 0 then 0 else J.pmf t * log2 (P₂.pmf t.1.2 * condOutMarg2 V P₁ t.1.2 t.2)) +
        (if P₂.pmf t.1.2 = 0 then 0 else J.pmf t * log2 (P₂.pmf t.1.2)) := by
      rintro ⟨⟨a, b⟩, z⟩
      by_cases hJ0 : J.pmf ((a, b), z) = 0
      · simp [hJ0]
      · have hJ_def : J.pmf ((a, b), z) = P₁.pmf a * P₂.pmf b * V.trans (a, b) z := rfl
        have hP12_ne : (P₁.prod P₂).pmf (a, b) ≠ 0 := left_ne_zero_of_mul (hJ_def ▸ hJ0)
        have hV_ne : V.trans (a, b) z ≠ 0 := right_ne_zero_of_mul (hJ_def ▸ hJ0)
        have hP1_ne : P₁.pmf a ≠ 0 := left_ne_zero_of_mul hP12_ne
        have hP2_ne : P₂.pmf b ≠ 0 := right_ne_zero_of_mul hP12_ne
        have hM_pos : 0 < condOutMarg2 V P₁ b z := by
          unfold condOutMarg2
          calc 0 < P₁.pmf a * V.trans (a, b) z :=
                mul_pos (lt_of_le_of_ne (P₁.nonneg a) (Ne.symm hP1_ne)) (lt_of_le_of_ne (V.nonneg _ _) (Ne.symm hV_ne))
            _ ≤ ∑ a' : A, P₁.pmf a' * V.trans (a', b) z :=
                Finset.single_le_sum (fun a' _ => mul_nonneg (P₁.nonneg _) (V.nonneg _ _)) (Finset.mem_univ a)
        have hcol : colInfoDensity V P₁ P₂ .s1 a b z = log2 (V.trans (a, b) z / condOutMarg2 V P₁ b z) := by
          unfold colInfoDensity colLikRatio; dsimp only
          rw [if_neg hM_pos.ne', if_neg (div_ne_zero hV_ne hM_pos.ne')]
        rw [hcol, if_neg hJ0, if_neg hP12_ne, if_neg (mul_ne_zero hP2_ne hM_pos.ne'), if_neg hP2_ne]
        unfold log2
        rw [hJ_def, show (P₁.prod P₂).pmf (a, b) = P₁.pmf a * P₂.pmf b from rfl,
            Real.log_div hV_ne hM_pos.ne', Real.log_mul (mul_ne_zero hP1_ne hP2_ne) hV_ne, Real.log_mul hP2_ne hM_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ t : (A × B) × Z, (if (P₁.prod P₂).pmf t.1 = 0 then 0 else J.pmf t * log2 ((P₁.prod P₂).pmf t.1)) =
        ∑ ab : A × B, if (P₁.prod P₂).pmf ab = 0 then 0 else (P₁.prod P₂).pmf ab * log2 ((P₁.prod P₂).pmf ab) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases h : (P₁.prod P₂).pmf ab = 0
      · simp [h]
      · simp only [if_neg h]
        have : ∑ z : Z, J.pmf (ab, z) * log2 ((P₁.prod P₂).pmf ab) =
            ((P₁.prod P₂).pmf ab * log2 ((P₁.prod P₂).pmf ab)) * ∑ z : Z, V.trans ab z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by dsimp [J, DMC.joint]; ring
        rw [this, V.sum_one, mul_one]
    have hsum2 : ∑ t : (A × B) × Z, (if P₂.pmf t.1.2 * condOutMarg2 V P₁ t.1.2 t.2 = 0 then 0
        else J.pmf t * log2 (P₂.pmf t.1.2 * condOutMarg2 V P₁ t.1.2 t.2)) =
        ∑ zb : Z × B, if ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).pmf zb = 0 then 0
          else ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).pmf zb *
            log2 (((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).pmf zb) := by
      conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [hm2_pmf z b]
      by_cases h : P₂.pmf b * condOutMarg2 V P₁ b z = 0
      · simp [h]
      · simp only [if_neg h]
        rw [← Finset.sum_mul]
        congr 1; unfold J DMC.joint ProbDist.prod condOutMarg2; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    have hsum3 : ∑ t : (A × B) × Z, (if P₂.pmf t.1.2 = 0 then 0 else J.pmf t * log2 (P₂.pmf t.1.2)) =
        ∑ b : B, if P₂.pmf b = 0 then 0 else P₂.pmf b * log2 (P₂.pmf b) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : P₂.pmf b = 0
      · simp [h]
      · simp only [if_neg h]
        have : ∑ a : A, ∑ z : Z, J.pmf ((a, b), z) * log2 (P₂.pmf b) =
            (P₂.pmf b * log2 (P₂.pmf b)) * (∑ a : A, P₁.pmf a * ∑ z : Z, V.trans (a, b) z) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by
            dsimp [J, DMC.joint, ProbDist.prod]; ring
        rw [this]; simp_rw [V.sum_one, mul_one, P₁.sum_one, mul_one]
    rw [hsum1, hsum2, hsum3]; ring
  | s2 =>
    -- Symmetric to `.s1`!
    let e2 : ((A × B) × Z) ≃ (B × Z × A) :=
      { toFun := fun t => (t.1.2, t.2, t.1.1), invFun := fun t => ((t.2.2, t.1), t.2.1),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have hJ_e : shannonEntropy (J.map (fun t => (t.1.2, t.2, t.1.1))) = shannonEntropy J := by
      have he : (fun t : (A × B) × Z => (t.1.2, t.2, t.1.1)) = ⇑e2 := rfl
      rw [he]; exact shannonEntropy_map_equiv e2 J
    have hm1 : (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2)) = (P₁.prod P₂).map Prod.swap := by
      have hcomp : (fun t : B × Z × A => (t.1, t.2.2)) ∘ (fun t : (A × B) × Z => (t.1.2, t.2, t.1.1)) = Prod.swap ∘ Prod.fst := by
        funext ⟨⟨_, _⟩, _⟩; rfl
      rw [map_comp_eq, hcomp, ← map_comp_eq, probDist_map_fst, dmc_joint_fst]
    have hm3 : (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2) = P₁ := by
      have : ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2))).snd = P₁ := by
        rw [hm1, snd_map_swap, probDist_prod_fst]
      rw [← this, ← probDist_map_snd]; simp only [map_comp_eq]; rfl
    have hm2_pmf : ∀ (z : Z) (a : A), ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).pmf (z, a) =
        P₁.pmf a * condOutMarg1 V P₂ a z := fun z a => by
      classical
      rw [map_comp_eq]; unfold ProbDist.map J DMC.joint ProbDist.prod condOutMarg1; dsimp only
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single z]
        · simp [mul_comm, mul_assoc, mul_left_comm]
        · intro z' _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun z' _ => by
          split_ifs with h
          · exact absurd (congrArg Prod.snd h) ha
          · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [distExpect, condMutualInfo]
    rw [hJ_e, hm1, hm3, shannonEntropy_swap, cd_shannonEntropy_eq_neg_sum, cd_shannonEntropy_eq_neg_sum,
        cd_shannonEntropy_eq_neg_sum, cd_shannonEntropy_eq_neg_sum]
    have hterm : ∀ t : (A × B) × Z,
        J.pmf t * colInfoDensity V P₁ P₂ .s2 t.1.1 t.1.2 t.2 =
        (if J.pmf t = 0 then 0 else J.pmf t * log2 (J.pmf t)) -
        (if (P₁.prod P₂).pmf t.1 = 0 then 0 else J.pmf t * log2 ((P₁.prod P₂).pmf t.1)) -
        (if P₁.pmf t.1.1 * condOutMarg1 V P₂ t.1.1 t.2 = 0 then 0 else J.pmf t * log2 (P₁.pmf t.1.1 * condOutMarg1 V P₂ t.1.1 t.2)) +
        (if P₁.pmf t.1.1 = 0 then 0 else J.pmf t * log2 (P₁.pmf t.1.1)) := by
      rintro ⟨⟨a, b⟩, z⟩
      by_cases hJ0 : J.pmf ((a, b), z) = 0
      · simp [hJ0]
      · have hJ_def : J.pmf ((a, b), z) = P₁.pmf a * P₂.pmf b * V.trans (a, b) z := rfl
        have hP12_ne : (P₁.prod P₂).pmf (a, b) ≠ 0 := left_ne_zero_of_mul (hJ_def ▸ hJ0)
        have hV_ne : V.trans (a, b) z ≠ 0 := right_ne_zero_of_mul (hJ_def ▸ hJ0)
        have hP1_ne : P₁.pmf a ≠ 0 := left_ne_zero_of_mul hP12_ne
        have hP2_ne : P₂.pmf b ≠ 0 := right_ne_zero_of_mul hP12_ne
        have hM_pos : 0 < condOutMarg1 V P₂ a z := by
          unfold condOutMarg1
          calc 0 < P₂.pmf b * V.trans (a, b) z :=
                mul_pos (lt_of_le_of_ne (P₂.nonneg b) (Ne.symm hP2_ne)) (lt_of_le_of_ne (V.nonneg _ _) (Ne.symm hV_ne))
            _ ≤ ∑ b' : B, P₂.pmf b' * V.trans (a, b') z :=
                Finset.single_le_sum (fun b' _ => mul_nonneg (P₂.nonneg _) (V.nonneg _ _)) (Finset.mem_univ b)
        have hcol : colInfoDensity V P₁ P₂ .s2 a b z = log2 (V.trans (a, b) z / condOutMarg1 V P₂ a z) := by
          unfold colInfoDensity colLikRatio; dsimp only
          rw [if_neg hM_pos.ne', if_neg (div_ne_zero hV_ne hM_pos.ne')]
        rw [hcol, if_neg hJ0, if_neg hP12_ne, if_neg (mul_ne_zero hP1_ne hM_pos.ne'), if_neg hP1_ne]
        unfold log2
        rw [hJ_def, show (P₁.prod P₂).pmf (a, b) = P₁.pmf a * P₂.pmf b from rfl,
            Real.log_div hV_ne hM_pos.ne', Real.log_mul (mul_ne_zero hP1_ne hP2_ne) hV_ne, Real.log_mul hP1_ne hM_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ t : (A × B) × Z, (if (P₁.prod P₂).pmf t.1 = 0 then 0 else J.pmf t * log2 ((P₁.prod P₂).pmf t.1)) =
        ∑ ab : A × B, if (P₁.prod P₂).pmf ab = 0 then 0 else (P₁.prod P₂).pmf ab * log2 ((P₁.prod P₂).pmf ab) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases h : (P₁.prod P₂).pmf ab = 0
      · simp [h]
      · simp only [if_neg h]
        have : ∑ z : Z, J.pmf (ab, z) * log2 ((P₁.prod P₂).pmf ab) =
            ((P₁.prod P₂).pmf ab * log2 ((P₁.prod P₂).pmf ab)) * ∑ z : Z, V.trans ab z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by dsimp [J, DMC.joint]; ring
        rw [this, V.sum_one, mul_one]
    have hsum2 : ∑ t : (A × B) × Z, (if P₁.pmf t.1.1 * condOutMarg1 V P₂ t.1.1 t.2 = 0 then 0
        else J.pmf t * log2 (P₁.pmf t.1.1 * condOutMarg1 V P₂ t.1.1 t.2)) =
        ∑ za : Z × A, if ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).pmf za = 0 then 0
          else ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).pmf za *
            log2 (((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).pmf za) := by
      conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hm2_pmf z a]
      by_cases h : P₁.pmf a * condOutMarg1 V P₂ a z = 0
      · simp [h]
      · simp only [if_neg h]
        rw [← Finset.sum_mul]
        congr 1; unfold J DMC.joint ProbDist.prod condOutMarg1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    have hsum3 : ∑ t : (A × B) × Z, (if P₁.pmf t.1.1 = 0 then 0 else J.pmf t * log2 (P₁.pmf t.1.1)) =
        ∑ a : A, if P₁.pmf a = 0 then 0 else P₁.pmf a * log2 (P₁.pmf a) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : P₁.pmf a = 0
      · simp [h]
      · simp only [if_neg h]
        have : ∑ b : B, ∑ z : Z, J.pmf ((a, b), z) * log2 (P₁.pmf a) =
            (P₁.pmf a * log2 (P₁.pmf a)) * (∑ b : B, P₂.pmf b * ∑ z : Z, V.trans (a, b) z) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by
            dsimp [J, DMC.joint, ProbDist.prod]; ring
        rw [this]; simp_rw [V.sum_one, mul_one, P₂.sum_one, mul_one]
    rw [hsum1, hsum2, hsum3]; ring

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
