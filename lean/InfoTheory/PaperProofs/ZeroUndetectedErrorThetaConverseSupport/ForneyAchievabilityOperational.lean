import InfoTheory.Known.CostConstrainedCoding
import InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ForneyAchievabilityRandomCoding
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Equitable

/-! Expurgation and operational achievability for the one-letter Forney rate. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open Filter InfoTheory.Bridge Problems.ZeroUndetectedErrorCapacity
open scoped Classical Topology

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- All nonnegative rates below the Forney expression are achievable
with zero probability of undetected error and vanishing maximal erasure. -/
theorem isZueAchievable_lt_forneyRate (W : DMC X Y) (P : ProbDist X) {R : ℝ}
    (hR : 0 ≤ R) (hForney : R < forneyRate W P) :
    IsZueAchievable W R := by
  obtain ⟨ρ, hρ, hρ₁, hMoment⟩ := exists_forney_fractional_moment W P hForney
  let A := (2 : ℝ) ^ (R * ρ) * (∑ y, (W.joint P).snd.pmf y * compatibilityMass W P y ^ ρ)
  have hA : 0 ≤ A := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg ((W.joint P).snd.nonneg y)
      (Real.rpow_nonneg (compatibilityMass_nonneg W P y) _))
  have hT : Tendsto (fun n : ℕ => (2 : ℝ) ^ ρ * A ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hA hMoment).const_mul ((2 : ℝ) ^ ρ)
  refine ⟨hR, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually_lt_const (by positivity : 0 < ε / 2))
  refine ⟨N, fun n hn => ?_⟩
  let b := (2 : ℝ) ^ ((n : ℝ) * R)
  let k := max 1 ⌊b⌋₊
  let M := 2 * k
  have hb : 1 ≤ b :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR)
  have hk : (k : ℝ) ≤ b := by
    dsimp only [k]
    push_cast
    exact max_le hb (Nat.floor_le (zero_le_one.trans hb))
  have hM : (M : ℝ) ≤ 2 * b := by
    simpa only [M, Nat.cast_mul, Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2)
  let e (enc : Fin M → Fin n → X) (m : Fin M) :=
    zueMsgError W n M enc (uniqueSupportDecoder W enc) m
  have hAvg : (∑ enc, codebookProb P n M enc * (∑ m, e enc m)) ≤ (M : ℝ) * (ε / 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin M, (2 : ℝ) ^ ρ * A ^ n :=
        Finset.sum_le_sum fun m _ => expected_msg_erasure_le W P n M m hρ hρ₁ hM
      _ ≤ ∑ _ : Fin M, ε / 2 :=
        Finset.sum_le_sum fun _ _ => (hN n hn).le
      _ = _ := by simp
  obtain ⟨enc, herr⟩ :=
    InfoTheory.Known.CostConstrainedCoding.exists_le_of_weighted_sum_le_cc
      (codebookProb P n M) (fun enc => ∑ m, e enc m) ((M : ℝ) * (ε / 2))
      (codebookProb_nonneg P n M) (codebookProb_sum_one P n M) hAvg
  have he (m : Fin M) : 0 ≤ e enc m :=
    Finset.sum_nonneg fun y _ => by split_ifs <;> first | exact (W.power n).nonneg _ _ | exact le_rfl
  let good := Finset.univ.filter fun m => e enc m ≤ ε
  have hgood : M ≤ 2 * good.card := by
    have h := card_good_errors (e enc) he (by positivity : 0 < ε / 2) herr
    have hε' : (2 : ℝ) * (ε / 2) = ε := by ring
    simpa only [good, hε'] using h
  have hkGood : Fintype.card (Fin k) ≤ good.card := by
    rw [Fintype.card_fin]
    have hh : 2 * k ≤ 2 * good.card := hgood
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (s := good) hkGood
  refine ⟨enc ∘ f, uniqueSupportDecoder W _, uniqueSupportDecoder_isZue W _, fun m => ?_⟩
  have hm := (Finset.mem_filter.mp (hf ⟨m, rfl⟩)).2
  exact (zueMsgError_restrict_le W f enc m).trans hm

/-- The one-letter Forney rate lower-bounds the operational capacity. -/
theorem forneyRate_le_zueCapacity [Nonempty X] (W : DMC X Y) (P : ProbDist X) :
    forneyRate W P ≤ zeroUndetectedErrorCapacity W := by
  by_contra! h
  obtain ⟨R, hcap, hforney⟩ := exists_between h
  have hNonneg :=
    InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity.zeroUndetectedErrorCapacity_nonneg W
  have hR : 0 ≤ R := hNonneg.trans hcap.le
  have hBdd : BddAbove {r : ℝ | IsZueAchievable W r} :=
    ⟨Real.logb 2 (Fintype.card X : ℝ), fun _ hr =>
      InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity.rate_le_log_card_of_isZueAchievable W hr⟩
  exact (not_le_of_gt hcap) (le_csSup hBdd (isZueAchievable_lt_forneyRate W P hR hforney))

/-- The real-valued probability distribution uniform on a nonempty input set. -/
noncomputable def forneyUniformOn (S : Finset X) (hS : S.Nonempty) : ProbDist X where
  pmf := fun x => if x ∈ S then 1 / (S.card : ℝ) else 0
  nonneg := fun x => by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter]
    have hFilter : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
    rw [hFilter, Finset.sum_const, nsmul_eq_mul]
    field_simp [show (S.card : ℝ) ≠ 0 by exact_mod_cast hS.card_ne_zero]

private theorem forneyUniform_output (W : DMC X Y) (S : Finset X) (hS : S.Nonempty) (y : Y) :
    (W.joint (forneyUniformOn S hS)).snd.pmf y =
      (∑ x ∈ S, W.trans x y) / S.card := by
  change (∑ x, (if x ∈ S then 1 / (S.card : ℝ) else 0) * W.trans x y) = _
  simp_rw [ite_mul, zero_mul, div_eq_mul_inv, one_mul, mul_comm (S.card : ℝ)⁻¹]
  rw [Finset.sum_mul, ← Finset.sum_filter]
  simp

private theorem forneyUniform_compatibility (W : DMC X Y) (S : Finset X)
    (hS : S.Nonempty) (y : Y) :
    compatibilityMass W (forneyUniformOn S hS) y = (supportedCodeCount W S y : ℝ) / S.card := by
  change (∑ x, if 0 < W.trans x y then (if x ∈ S then 1 / (S.card : ℝ) else 0) else 0) = _
  have hIte (x : X) :
      (if 0 < W.trans x y then (if x ∈ S then 1 / (S.card : ℝ) else 0) else 0) =
        if x ∈ S ∧ 0 < W.trans x y then 1 / (S.card : ℝ) else 0 := by
    split_ifs <;> simp_all
  simp_rw [hIte]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun x => x ∈ S ∧ 0 < W.trans x y) =
      S.filter (fun x => 0 < W.trans x y) := by ext x; simp
  rw [he]
  simp [supportedCodeCount, nsmul_eq_mul, div_eq_mul_inv]

/-- The uniform-input rate equals the one-letter expression in the paper. -/
theorem forneyRate_uniformOn (W : DMC X Y) (S : Finset X) (hS : S.Nonempty) :
    forneyRate W (forneyUniformOn S hS) = uniformForney W S := by
  let P := forneyUniformOn S hS
  let Q := (W.joint P).snd
  let count (y : Y) : ℝ := supportedCodeCount W S y
  have hCard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hRow (y : Y) :
      Q.pmf y * Real.log (compatibilityMass W P y) =
        Q.pmf y * Real.log (count y) - Q.pmf y * Real.log S.card := by
    by_cases hy : 0 < count y
    · rw [forneyUniform_compatibility, Real.log_div hy.ne' hCard.ne', mul_sub]
    · have hz : count y = 0 := le_antisymm (le_of_not_gt hy) (Nat.cast_nonneg _)
      have hMass : compatibilityMass W P y = 0 := by
        rw [forneyUniform_compatibility, show (supportedCodeCount W S y : ℝ) = 0 from hz, zero_div]
      have hq : Q.pmf y = 0 := output_eq_zero_of_compatibilityMass_eq_zero W P y hMass
      simp [hq]
  have hMean :
      (∑ y, Q.pmf y * Real.log (count y)) =
        (∑ x ∈ S, ∑ y, W.trans x y * Real.log (count y)) / S.card := by
    simp only [Q, P, forneyUniform_output, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    congr 1
    exact Finset.sum_comm
  have hLogSum :
      (∑ x ∈ S, ∑ y, W.trans x y * log2 (count y)) =
        (∑ x ∈ S, ∑ y, W.trans x y * Real.log (count y)) / Real.log 2 := by
    simp only [log2, ← mul_div_assoc, ← Finset.sum_div]
  change -(∑ y, Q.pmf y * Real.log (compatibilityMass W P y)) / Real.log 2 =
    log2 S.card - (∑ x ∈ S, ∑ y, W.trans x y * log2 (count y)) / S.card
  simp_rw [hRow, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one, one_mul, hMean, hLogSum]
  unfold log2
  ring

/-- The uniform-input one-letter Forney bound used in the graph-noise results. -/
theorem forneyOneLetterLowerBound : ForneyOneLetterLowerBound := by
  intro X Y _ _ W S hS
  haveI : Nonempty X := ⟨hS.choose⟩
  rw [← forneyRate_uniformOn W S hS]
  exact forneyRate_le_zueCapacity W (forneyUniformOn S hS)

run_cmd do
  for name in [``isZueAchievable_lt_forneyRate, ``forneyRate_le_zueCapacity,
      ``forneyRate_uniformOn, ``forneyOneLetterLowerBound] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
