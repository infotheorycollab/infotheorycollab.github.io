import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedUpperAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselCombinationError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.TruncatedResidualLipschitz
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FiniteBesselTail
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.TruncatedMajorantCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalUniformGridCover
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalAffineSoundness

/-! Every accepted coded upper candidate yields a sound upper bound on C(A). -/
open Real Set Finset
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
    exact congrArg (f a + ·) ih

private noncomputable def besselListElement (terms : List (ℕ × ℕ))
    (hfreq : ∀ bt ∈ terms, 0 < decodeBudgetRational bt.2 ∧ decodeBudgetRational bt.2 < 1) :
    rationalSubunitBesselSpan :=
  ∑ i : Fin terms.length,
    let bt := terms.get i
    let hbt := hfreq bt (List.get_mem terms i)
    let q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1} :=
      ⟨decodeBudgetRational bt.2, ⟨by exact_mod_cast hbt.1, by exact_mod_cast hbt.2⟩⟩
    decodeBudgetRational bt.1 •
      (⟨besselKernel_c0 q.property.1, Submodule.subset_span ⟨q, rfl⟩⟩ : rationalSubunitBesselSpan)

private lemma besselListElement_apply (terms : List (ℕ × ℕ))
    (hfreq : ∀ bt ∈ terms, 0 < decodeBudgetRational bt.2 ∧ decodeBudgetRational bt.2 < 1)
    (y : ℝ≥0) :
    (besselListElement terms hfreq).val y =
      ∑ i : Fin terms.length,
        (decodeBudgetRational (terms.get i).1 : ℝ) *
          besselKernel (decodeBudgetRational (terms.get i).2 : ℝ) (y : ℝ) := by
  classical
  let term : Fin terms.length → rationalSubunitBesselSpan := fun i =>
    let bt := terms.get i
    let hbt := hfreq bt (List.get_mem terms i)
    let q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1} :=
      ⟨decodeBudgetRational bt.2, ⟨by exact_mod_cast hbt.1, by exact_mod_cast hbt.2⟩⟩
    decodeBudgetRational bt.1 •
      (⟨besselKernel_c0 q.property.1, Submodule.subset_span ⟨q, rfl⟩⟩ : rationalSubunitBesselSpan)
  change (∑ i ∈ Finset.univ, term i).val y = _
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, add_apply, ih]
    simp [term, Rat.smul_def, besselKernel_c0]

theorem coded_upper_acceptance_sound {A : ℝ} (hA : 0 ≤ A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ) - A| ≤ (1 / 2 : ℝ) ^ m)
    (terms : List (ℕ × ℕ)) (u v Y T N Mt Mb Ng m : ℕ)
    (haccept : upperCandidateAccept (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m))))))))) = true) :
    entropyApproximationConstant A ≤
      (decodeBudgetRational (addRationalCode (u, mulRationalCode (v, codedBudgetUpper name m))) : ℝ) := by
  let p : UpperCodeCandidate := (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m)))))))))
  obtain ⟨hu, hv, hY, hT, hN, hNg, htail, hMt, hMb, hfreq, hgrid⟩ :=
    (upperCandidateAccept_correct terms u v Y T N Mt Mb Ng m).mp haccept
  let b : Fin terms.length → ℚ := fun i => decodeBudgetRational (terms.get i).1
  let t : Fin terms.length → ℚ := fun i => decodeBudgetRational (terms.get i).2
  have ht01 : ∀ i ∈ (Finset.univ : Finset (Fin terms.length)), 0 ≤ t i ∧ t i ≤ 1 := by
    intro i _
    have h := hfreq (terms.get i) (List.get_mem terms i)
    exact ⟨h.1.le, h.2.le⟩
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hYr : (0 : ℝ) < decodeBudgetRational Y := by exact_mod_cast hY
  have hNgr : (0 : ℝ) < Ng := by exact_mod_cast hNg
  let f : ℝ → ℝ := fun y =>
    entropyTarget y - ∑ i : Fin terms.length, (b i : ℝ) * besselKernel (t i : ℝ) y
  let g : ℝ → ℝ := fun y =>
    entropyTargetTruncated (T : ℝ) y - ∑ i : Fin terms.length, (b i : ℝ) * besselKernel (t i : ℝ) y
  let K : ℚ := (T : ℚ) + ∑ i : Fin terms.length, |b i| * t i
  let D : ℚ := decodeBudgetRational (codedUpperPointError p)
  let δ : ℚ := decodeBudgetRational Y / (Ng : ℚ)
  let node : Fin (Ng + 1) → ℚ := fun i => ((i : ℕ) : ℚ) * decodeBudgetRational Y / (Ng : ℚ)
  let approx : ℚ → ℚ := fun q =>
    entropyTargetRationalQuadrature (T : ℚ) q N Mt -
      ∑ i : Fin terms.length, b i * besselRationalPartial (t i * q) Mb
  let upper : Fin (Ng + 1) → ℚ := fun i => |approx (node i)| + D
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by
    have hKq : 0 ≤ K := by
      dsimp [K]
      apply add_nonneg (by positivity)
      exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (ht01 i (Finset.mem_univ i)).1
    exact_mod_cast hKq
  have hn : ∀ i : Fin (Ng + 1), (node i : ℝ) ∈ Icc (0 : ℝ) (decodeBudgetRational Y : ℝ) := by
    intro i
    have hi : (i : ℕ) ≤ Ng := Nat.lt_succ_iff.mp i.isLt
    have hiq : ((i : ℕ) : ℚ) ≤ Ng := by exact_mod_cast hi
    have hNgq : (0 : ℚ) < Ng := by exact_mod_cast hNg
    have h0 : (0 : ℚ) ≤ node i := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hY.le) hNgq.le
    have h1 : node i ≤ decodeBudgetRational Y := (div_le_iff₀ hNgq).2 (by nlinarith)
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hLip : ∀ x ∈ Icc (0 : ℝ) (decodeBudgetRational Y : ℝ),
      ∀ y ∈ Icc (0 : ℝ) (decodeBudgetRational Y : ℝ), |g x - g y| ≤ (K : ℝ) * |x - y| := by
    intro x hx y hy
    have h1 := truncated_residual_lipschitz Finset.univ (fun i => (b i : ℝ)) (fun i => (t i : ℝ))
      (fun i hi => by exact_mod_cast (ht01 i hi).1) hTr hx.1 hy.1
    have hlog := Real.log_le_self (show (0 : ℝ) ≤ T by positivity)
    have hKeq : (K : ℝ) = (T : ℝ) + ∑ i : Fin terms.length, |(b i : ℝ)| * (t i : ℝ) := by
      dsimp [K]; push_cast; rfl
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hcover : ∀ y ∈ Icc (0 : ℝ) (decodeBudgetRational Y : ℝ),
      ∃ i : Fin (Ng + 1), |y - (node i : ℝ)| ≤ (δ : ℝ) := by
    intro y hy
    obtain ⟨i, hiN, _, hqy, hlt⟩ := rational_uniform_grid_cover hY hNg hy
    refine ⟨⟨i, Nat.lt_succ_of_le hiN⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hqy)]
    dsimp [node, δ]
    push_cast at hlt ⊢
    linarith
  have heval : ∀ i : Fin (Ng + 1), |g (node i : ℝ)| ≤ (upper i : ℝ) := by
    intro i
    have hni := hn i
    have hq0 : 0 ≤ node i := by exact_mod_cast hni.1
    have hqY : node i ≤ decodeBudgetRational Y := by exact_mod_cast hni.2
    have ht1 : |entropyTargetTruncated (T : ℝ) (node i : ℝ) - entropyTarget (node i : ℝ)| ≤
        1 / (T : ℝ) := by
      rw [abs_sub_comm]
      exact entropyTargetTruncated_abs_error hTr (node i : ℝ)
    have ht2 : |entropyTarget (node i : ℝ) -
        (entropyTargetRationalQuadrature (T : ℚ) (node i) N Mt : ℝ)| ≤
        (decodeBudgetRational (codedTargetError (natRationalCode T, (Y, (N, Mt)))) : ℝ) := by
      have h := entropyTarget_rational_certificate_uniform hTq hq0 hqY hN hMt.le
      rw [decode_codedTargetError, decode_natRationalCode]
      exact_mod_cast h
    have hb := finite_bessel_combination_uniform_error Finset.univ b t ht01 hY.le hMb.le
      (node i) hq0 hqY
    have hsum_abs : (terms.map fun bt => |decodeBudgetRational bt.1|).sum =
        ∑ j : Fin terms.length, |b j| :=
      list_map_sum_eq_fin_sum terms (fun bt => |decodeBudgetRational bt.1|)
    have hDeq : (D : ℝ) = 1 / (T : ℝ) +
        (decodeBudgetRational (codedTargetError (natRationalCode T, (Y, (N, Mt)))) : ℝ) +
        (∑ j : Fin terms.length, |(b j : ℝ)|) *
          (besselRationalRemainder (decodeBudgetRational Y) Mb : ℝ) := by
      dsimp [D, p]
      rw [decode_codedUpperPointError, decode_codedTargetError, decode_natRationalCode, hsum_abs]
      push_cast
      rfl
    have hdiff : g (node i : ℝ) - (approx (node i) : ℝ) =
        (entropyTargetTruncated (T : ℝ) (node i : ℝ) - entropyTarget (node i : ℝ)) +
        (entropyTarget (node i : ℝ) - (entropyTargetRationalQuadrature (T : ℚ) (node i) N Mt : ℝ)) -
        ((∑ j : Fin terms.length, (b j : ℝ) * besselKernel (t j : ℝ) (node i : ℝ)) -
          ((∑ j : Fin terms.length, b j * besselRationalPartial (t j * node i) Mb : ℚ) : ℝ)) := by
      dsimp [g, approx]
      push_cast
      ring
    have hga : |g (node i : ℝ) - (approx (node i) : ℝ)| ≤ (D : ℝ) := by
      rw [hdiff, hDeq]
      have h1 := abs_sub
        ((entropyTargetTruncated (T : ℝ) (node i : ℝ) - entropyTarget (node i : ℝ)) +
          (entropyTarget (node i : ℝ) - (entropyTargetRationalQuadrature (T : ℚ) (node i) N Mt : ℝ)))
        ((∑ j : Fin terms.length, (b j : ℝ) * besselKernel (t j : ℝ) (node i : ℝ)) -
          ((∑ j : Fin terms.length, b j * besselRationalPartial (t j * node i) Mb : ℚ) : ℝ))
      have h2 := abs_add_le
        (entropyTargetTruncated (T : ℝ) (node i : ℝ) - entropyTarget (node i : ℝ))
        (entropyTarget (node i : ℝ) - (entropyTargetRationalQuadrature (T : ℚ) (node i) N Mt : ℝ))
      linarith
    have htri := abs_add_le (g (node i : ℝ) - (approx (node i) : ℝ)) (approx (node i) : ℝ)
    rw [sub_add_cancel] at htri
    dsimp [upper]
    push_cast
    linarith
  have hcheck : ∀ i : Fin (Ng + 1),
      (upper i : ℝ) + ((K : ℝ) + (decodeBudgetRational v : ℝ)) * (δ : ℝ) ≤
        ((decodeBudgetRational u : ℝ) - 1 / (T : ℝ)) + (decodeBudgetRational v : ℝ) * (node i : ℝ) := by
    intro i
    have hi := hgrid i.val (Nat.lt_succ_iff.mp i.isLt)
    have hsum1 : (terms.map fun bt =>
        decodeBudgetRational bt.1 * besselRationalPartial (decodeBudgetRational bt.2 * node i) Mb).sum =
        ∑ j : Fin terms.length, b j * besselRationalPartial (t j * node i) Mb :=
      list_map_sum_eq_fin_sum terms _
    have hsum2 : (terms.map fun bt => |decodeBudgetRational bt.1| * decodeBudgetRational bt.2).sum =
        ∑ j : Fin terms.length, |b j| * t j :=
      list_map_sum_eq_fin_sum terms _
    have hq : upper i + (K + decodeBudgetRational v) * δ <
        decodeBudgetRational u - 1 / (T : ℚ) + decodeBudgetRational v * node i := by
      dsimp [upper, approx, K, D, δ, node]
      rw [← hsum1, ← hsum2]
      exact hi
    have hr : ((upper i + (K + decodeBudgetRational v) * δ : ℚ) : ℝ) <
        ((decodeBudgetRational u - 1 / (T : ℚ) + decodeBudgetRational v * node i : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    linarith
  have happrox : ∀ y ∈ Icc (0 : ℝ) (decodeBudgetRational Y : ℝ), |f y - g y| ≤ 1 / (T : ℝ) := by
    intro y _
    have hfg : f y - g y = entropyTarget y - entropyTargetTruncated (T : ℝ) y := by
      dsimp [f, g]; ring
    rw [hfg]
    exact entropyTargetTruncated_abs_error hTr y
  let M : ℝ := 1 + ∑ i : Fin terms.length, |(b i : ℝ)|
  have htailf : ∀ y, (decodeBudgetRational Y : ℝ) ≤ y → |f y| ≤ M := by
    intro y _
    exact finiteBesselResidual_abs_le Finset.univ (fun i => (b i : ℝ)) (fun i => (t i : ℝ)) y
  have hM : M ≤ (decodeBudgetRational u : ℝ) + (decodeBudgetRational v : ℝ) * (decodeBudgetRational Y : ℝ) := by
    have hsum_abs : (terms.map fun bt => |decodeBudgetRational bt.1|).sum =
        ∑ j : Fin terms.length, |b j| :=
      list_map_sum_eq_fin_sum terms _
    rw [hsum_abs] at htail
    have htr : (((1 + ∑ j : Fin terms.length, |b j|) / decodeBudgetRational v : ℚ) : ℝ) <
        (decodeBudgetRational Y : ℝ) := by exact_mod_cast htail
    push_cast at htr
    have hvr : (0 : ℝ) < decodeBudgetRational v := by exact_mod_cast hv
    have hur : (0 : ℝ) < decodeBudgetRational u := by exact_mod_cast hu
    have hmul := (div_lt_iff₀ hvr).mp htr
    dsimp [M]
    nlinarith
  have hmajor := affine_majorant_of_truncated_cover hK_nonneg (by exact_mod_cast hv.le) f g node upper
    hn hLip hcover heval hcheck happrox htailf hM
  have hC : entropyApproximationConstant A ≤
      (decodeBudgetRational u : ℝ) + A * (decodeBudgetRational v : ℝ) := by
    apply rational_affine_upper_sound hA (by exact_mod_cast hv.le) (besselListElement terms hfreq)
    intro y
    rw [besselListElement_apply]
    exact hmajor (y : ℝ) y.2
  have hub := rationalBudgetUpper_ge name hfast m
  have hvr : (0 : ℝ) < decodeBudgetRational v := by exact_mod_cast hv
  rw [decode_addRationalCode, decode_mulRationalCode, decode_codedBudgetUpper]
  push_cast
  nlinarith

run_cmd do
  for declaration in #[``coded_upper_acceptance_sound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
