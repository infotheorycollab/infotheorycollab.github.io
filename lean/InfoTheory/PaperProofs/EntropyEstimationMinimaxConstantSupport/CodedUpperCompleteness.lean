import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedUpperAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselCombinationError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformTargetErrorPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformStrictAffine
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalSpanEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BudgetRationalCodeCoverage
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalAffineSoundness

/-! The fixed-name coded upper acceptance test has arbitrarily accurate witnesses. -/
open Filter Real Set Finset
open scoped Topology NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def chooseRationalCode (q : ℚ) : ℕ :=
  Classical.choose (decodeBudgetRational_surjective q)

private lemma decode_chooseRationalCode (q : ℚ) :
    decodeBudgetRational (chooseRationalCode q) = q :=
  Classical.choose_spec (decodeBudgetRational_surjective q)

theorem coded_upper_near_constant {A ε : ℝ} (hA : 0 < A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ) - A| ≤ (1 / 2 : ℝ) ^ m)
    (hε : 0 < ε) :
    ∃ (terms : List (ℕ × ℕ)) (u v Y T N Mt Mb Ng m : ℕ),
      upperCandidateAccept (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m))))))))) = true ∧
      (decodeBudgetRational (addRationalCode (u, mulRationalCode (v, codedBudgetUpper name m))) : ℝ) <
        entropyApproximationConstant A + ε := by
  obtain ⟨h, u, v, κ, hu, hv, hκ, hmargin, hcost⟩ :=
    exists_uniform_strict_rational_affine hA (show 0 < ε / 2 by linarith)
  obtain ⟨c, hc⟩ := rational_bessel_span_finite_evaluation h
  let terms : List (ℕ × ℕ) :=
    c.support.toList.map fun q => (chooseRationalCode (c q), chooseRationalCode (q : ℚ))
  have hsum_terms : ∀ (F : ℚ → ℚ → ℚ),
      (terms.map fun bt => F (decodeBudgetRational bt.1) (decodeBudgetRational bt.2)).sum =
        ∑ q ∈ c.support, F (c q) (q : ℚ) := by
    intro F
    simp only [terms, List.map_map, Function.comp_def, decode_chooseRationalCode]
    simp [Finset.sum_toList]
  have hfreq_terms : ∀ bt ∈ terms,
      0 < decodeBudgetRational bt.2 ∧ decodeBudgetRational bt.2 < 1 := by
    intro bt hbt
    rcases List.mem_map.mp hbt with ⟨q, _, rfl⟩
    rw [decode_chooseRationalCode]
    exact ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩
  have hfreq_fin : ∀ i ∈ c.support, 0 ≤ (i : ℚ) ∧ (i : ℚ) ≤ 1 := by
    intro i _
    exact ⟨by exact_mod_cast i.property.1.le, by exact_mod_cast i.property.2.le⟩
  let Bsum : ℚ := ∑ i ∈ c.support, |c i|
  have hBsum_nonneg : 0 ≤ Bsum := Finset.sum_nonneg fun i _ => abs_nonneg _
  let Y : ℚ := max 1 ((1 + Bsum) / v + 1)
  have hY : 0 < Y := by
    dsimp [Y]
    linarith [le_max_left (1 : ℚ) ((1 + Bsum) / v + 1)]
  have htail : (1 + Bsum) / v < Y := by
    dsimp [Y]
    linarith [le_max_right (1 : ℚ) ((1 + Bsum) / v + 1)]
  have hκr : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  -- Choose budget-name index m so u + v * upper(m) < C(A) + ε
  let d : ℝ := ε / (4 * (1 + (v : ℝ)))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨m, hmb⟩ :=
    ((rationalBudgetUpper_tendsto name hfast).eventually
      (Iio_mem_nhds (by linarith : A < A + d))).exists
  have hdeq : d * (4 * (1 + (v : ℝ))) = ε := by
    dsimp [d]; exact div_mul_cancel₀ _ (by positivity)
  have hvsmall : (v : ℝ) * d < ε / 2 := by nlinarith
  have hbudgetcost : (u : ℝ) + (v : ℝ) * (rationalBudgetUpper name m : ℝ) <
      entropyApproximationConstant A + ε := by
    have hh := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr hmb) hvr
    nlinarith
  -- Choose T, N, Mt for target error on Y + 1
  obtain ⟨T, N, Mt, hT1, hN, hMt_le, hTerr_plus⟩ :=
    uniform_target_error_expression_small (show (0 : ℚ) ≤ Y + 1 by linarith)
      (show (0 : ℝ) < (κ : ℝ) / 16 by positivity)
  have hTpos : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one hT1
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hMt_lt : 2 * ((T : ℚ) * Y) < ((Mt : ℚ) + 1) ^ 2 := by nlinarith
  have hrem_t_mono : besselRationalRemainder ((T : ℚ) * Y) Mt ≤
      besselRationalRemainder ((T : ℚ) * (Y + 1)) Mt :=
    bessel_rational_remainder_mono (mul_nonneg (by positivity) hY.le) (by nlinarith) Mt
  have hTerr : 1 / (T : ℝ) + ((Y : ℝ) + 2) * ((T : ℝ) - 1) ^ 2 / (N : ℝ) +
      ((T : ℝ) - 1) * (besselRationalRemainder ((T : ℚ) * Y) Mt : ℝ) < (κ : ℝ) / 16 := by
    have h1 : ((Y : ℝ) + 2) * ((T : ℝ) - 1) ^ 2 / (N : ℝ) ≤
        (((Y + 1 : ℚ) : ℝ) + 2) * ((T : ℝ) - 1) ^ 2 / (N : ℝ) := by
      push_cast
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq : 0 ≤ ((T : ℝ) - 1) ^ 2 := sq_nonneg _
      exact div_le_div_of_nonneg_right (by nlinarith) hNr.le
    have h2 : ((T : ℝ) - 1) * (besselRationalRemainder ((T : ℚ) * Y) Mt : ℝ) ≤
        ((T : ℝ) - 1) * (besselRationalRemainder ((T : ℚ) * (Y + 1)) Mt : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrem_t_mono) (by linarith)
    linarith
  have hinvT : 1 / (T : ℝ) < (κ : ℝ) / 16 := by
    have hterm2 : 0 ≤ ((Y : ℝ) + 2) * ((T : ℝ) - 1) ^ 2 / (N : ℝ) := by
      have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
      positivity
    have hterm3 : 0 ≤ ((T : ℝ) - 1) * (besselRationalRemainder ((T : ℚ) * Y) Mt : ℝ) := by
      have hrem0 : (0 : ℚ) ≤ besselRationalRemainder ((T : ℚ) * Y) Mt := by
        dsimp [besselRationalRemainder]
        have hTY : 0 ≤ (T : ℚ) * Y := mul_nonneg (by positivity) hY.le
        positivity
      exact mul_nonneg (by linarith) (by exact_mod_cast hrem0)
    linarith
  -- Choose Mb for Bessel combination error on Y + 1
  let bTol : ℝ := ((κ : ℝ) / 16) / (1 + (Bsum : ℝ))
  have hbTol : 0 < bTol := by
    dsimp [bTol]
    have hBr : (0 : ℝ) ≤ Bsum := by exact_mod_cast hBsum_nonneg
    positivity
  obtain ⟨Mb, hMb_spec⟩ := uniform_bessel_rational_remainder (show (0 : ℚ) ≤ Y + 1 by linarith) hbTol
  obtain ⟨hMb_le, hMb_rem⟩ := hMb_spec Mb le_rfl (Y + 1) (by linarith) le_rfl
  have hMb_lt : 2 * Y < ((Mb : ℚ) + 1) ^ 2 := by linarith
  have hrem_b_mono : besselRationalRemainder Y Mb ≤ besselRationalRemainder (Y + 1) Mb :=
    bessel_rational_remainder_mono hY.le (by linarith) Mb
  have hBerr : (Bsum : ℝ) * (besselRationalRemainder Y Mb : ℝ) < (κ : ℝ) / 16 := by
    have hBr : (0 : ℝ) ≤ Bsum := by exact_mod_cast hBsum_nonneg
    have h1 : (besselRationalRemainder Y Mb : ℝ) < bTol :=
      lt_of_le_of_lt (by exact_mod_cast hrem_b_mono) hMb_rem
    have h2 : (Bsum : ℝ) * bTol < (κ : ℝ) / 16 := by
      dsimp [bTol]
      have hden : 0 < 1 + (Bsum : ℝ) := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    have h3 : (Bsum : ℝ) * (besselRationalRemainder Y Mb : ℝ) ≤ (Bsum : ℝ) * bTol :=
      mul_le_mul_of_nonneg_left h1.le hBr
    linarith
  -- Choose Ng so (K + v) * (Y / Ng) < κ / 4
  let K : ℚ := (T : ℚ) + ∑ i ∈ c.support, |c i| * (i : ℚ)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    apply add_nonneg (by positivity)
    exact Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (hfreq_fin i hi).1
  obtain ⟨Ng0, hNg0⟩ := exists_nat_gt ((K + v) * Y / (κ / 4))
  let Ng : ℕ := Ng0 + 1
  have hNg : 0 < Ng := Nat.succ_pos Ng0
  have hmesh : ((K + v) * (Y / (Ng : ℚ)) : ℝ) < (κ : ℝ) / 4 := by
    have hNgq : (0 : ℚ) < Ng := by exact_mod_cast hNg
    have hNg_gt : (K + v) * Y / (κ / 4) < (Ng : ℚ) := by
      have : (Ng0 : ℚ) < Ng := by dsimp [Ng]; push_cast; linarith
      linarith
    have hq : (K + v) * (Y / (Ng : ℚ)) < κ / 4 := by
      rw [← mul_div_assoc, div_lt_iff₀ hNgq]
      have h := (div_lt_iff₀ (show (0 : ℚ) < κ / 4 by positivity)).mp hNg_gt
      linarith
    exact_mod_cast hq
  -- Encode u, v, Y
  let uc := chooseRationalCode u
  let vc := chooseRationalCode v
  let Yc := chooseRationalCode Y
  refine ⟨terms, uc, vc, Yc, T, N, Mt, Mb, Ng, m, ?_, ?_⟩
  · apply (upperCandidateAccept_correct terms uc vc Yc T N Mt Mb Ng m).mpr
    rw [decode_chooseRationalCode, decode_chooseRationalCode, decode_chooseRationalCode]
    refine ⟨hu, hv, hY, hTpos, hN, hNg, ?_, hMt_lt, hMb_lt, hfreq_terms, ?_⟩
    · rw [hsum_terms (fun b _ => |b|)]
      exact htail
    · intro i hi
      let q : ℚ := (i : ℚ) * Y / (Ng : ℚ)
      have hNgq : (0 : ℚ) < Ng := by exact_mod_cast hNg
      have hiq : (i : ℚ) ≤ Ng := by exact_mod_cast hi
      have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hY.le) hNgq.le
      have hqY : q ≤ Y := (div_le_iff₀ hNgq).2 (by nlinarith)
      let p : UpperCodeCandidate := (terms, (uc, (vc, (Yc, (T, (N, (Mt, (Mb, (Ng, m)))))))))
      have hDeq : (decodeBudgetRational (codedUpperPointError p) : ℝ) =
          1 / (T : ℝ) +
          (1 / (T : ℝ) + ((Y : ℝ) + 2) * ((T : ℝ) - 1) ^ 2 / (N : ℝ) +
            ((T : ℝ) - 1) * (besselRationalRemainder ((T : ℚ) * Y) Mt : ℝ)) +
          (Bsum : ℝ) * (besselRationalRemainder Y Mb : ℝ) := by
        dsimp [p, Bsum]
        rw [decode_codedUpperPointError, decode_chooseRationalCode, hsum_terms (fun b _ => |b|)]
        push_cast
        rfl
      have hD_lt : (decodeBudgetRational (codedUpperPointError p) : ℝ) < 3 * (κ : ℝ) / 16 := by
        rw [hDeq]; linarith
      -- Bound |approx q| ≤ |f q| + targetError + besselError ≤ |f q| + D
      have ht_err : |entropyTarget (q : ℝ) -
          (entropyTargetRationalQuadrature (T : ℚ) q N Mt : ℝ)| ≤
          1 / (T : ℝ) + ((Y : ℝ) + 2) * ((T : ℝ) - 1) ^ 2 / (N : ℝ) +
            ((T : ℝ) - 1) * (besselRationalRemainder ((T : ℚ) * Y) Mt : ℝ) := by
        have h := entropyTarget_rational_certificate_uniform hTq hq0 hqY hN hMt_lt.le
        push_cast at h
        exact h
      have hb_err := finite_bessel_combination_uniform_error c.support (fun j => c j) (fun j => (j : ℚ))
        hfreq_fin hY.le hMb_lt.le q hq0 hqY
      have hBsum_r : ∑ j ∈ c.support, |(c j : ℝ)| = (Bsum : ℝ) := by
        dsimp [Bsum]; push_cast; rfl
      rw [hBsum_r] at hb_err
      have hglobal : |entropyTarget (q : ℝ) -
          ∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ)| + (κ : ℝ) ≤
          (u : ℝ) + (v : ℝ) * (q : ℝ) := by
        let z : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq0⟩
        have hh := hmargin z
        rw [hc z] at hh
        exact hh
      let approx : ℚ := entropyTargetRationalQuadrature (T : ℚ) q N Mt -
        ∑ j ∈ c.support, c j * besselRationalPartial ((j : ℚ) * q) Mb
      have happ_diff : |(approx : ℝ) - (entropyTarget (q : ℝ) -
          ∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ))| ≤
          (decodeBudgetRational (codedUpperPointError p) : ℝ) := by
        have heq : (approx : ℝ) - (entropyTarget (q : ℝ) -
            ∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ)) =
            -((entropyTarget (q : ℝ) - (entropyTargetRationalQuadrature (T : ℚ) q N Mt : ℝ)) -
              ((∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ)) -
                ((∑ j ∈ c.support, c j * besselRationalPartial ((j : ℚ) * q) Mb : ℚ) : ℝ))) := by
          dsimp [approx]; push_cast; ring
        rw [heq, abs_neg]
        have hsub := abs_sub
          (entropyTarget (q : ℝ) - (entropyTargetRationalQuadrature (T : ℚ) q N Mt : ℝ))
          ((∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ)) -
            ((∑ j ∈ c.support, c j * besselRationalPartial ((j : ℚ) * q) Mb : ℚ) : ℝ))
        have hinvT0 : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
        rw [hDeq]
        linarith
      have happ_le : |(approx : ℝ)| ≤
          |entropyTarget (q : ℝ) - ∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ)| +
          (decodeBudgetRational (codedUpperPointError p) : ℝ) := by
        have htri := abs_add_le
          ((approx : ℝ) - (entropyTarget (q : ℝ) - ∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ)))
          (entropyTarget (q : ℝ) - ∑ j ∈ c.support, (c j : ℝ) * besselKernel (j : ℝ) (q : ℝ))
        rw [sub_add_cancel] at htri
        linarith
      -- Rewrite sums in goal and finish by linarith
      dsimp only
      rw [hsum_terms (fun b t => b * besselRationalPartial (t * q) Mb),
          hsum_terms (fun b t => |b| * t)]
      change |approx| + decodeBudgetRational (codedUpperPointError p) + (K + v) * (Y / (Ng : ℚ)) <
        u - 1 / (T : ℚ) + v * q
      have hreal : ((|approx| + decodeBudgetRational (codedUpperPointError p) +
          (K + v) * (Y / (Ng : ℚ)) : ℚ) : ℝ) < ((u - 1 / (T : ℚ) + v * q : ℚ) : ℝ) := by
        push_cast at hmesh ⊢
        linarith
      exact_mod_cast hreal
  · rw [decode_addRationalCode, decode_mulRationalCode, decode_codedBudgetUpper,
      decode_chooseRationalCode, decode_chooseRationalCode]
    push_cast
    exact hbudgetcost

run_cmd do
  for declaration in #[``coded_upper_near_constant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
