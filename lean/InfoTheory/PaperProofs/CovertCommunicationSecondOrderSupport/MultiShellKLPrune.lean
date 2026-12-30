import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellKLSlack
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenEntropyContinuity

/-! Theorem 1, Step 1. Transfer the quantitative KL reserve through a
change of warden law of total variation at most 4/n⁴. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

private theorem binaryNats {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    log 2 * binaryEntropy t ≤ 4 / exp 1 * t^(3/4:ℝ) + 2*t := by
  have h (x : ℝ) (hx : 0 ≤ x) : log 2 * negPLogP x = -(x * log x) := by
    rcases hx.eq_or_lt with e | e
    · subst x; simp [negPLogP]
    rw [negPLogP, if_neg (not_le.mpr e), InfoTheory.log2]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    <;> ring
  rw [binaryEntropy, mul_add, h t ht, h (1-t) (sub_nonneg.mpr ht')]
  have hb := mul_log_continuity_bound ht (le_refl (0:ℝ))
  simp only [zero_mul, sub_zero, abs_of_nonneg ht, add_zero] at hb
  linarith only [ht,(abs_le.mp hb).1, Real.self_sub_one_le_mul_log (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left ht' ht]

variable {Z : Type*} [Fintype Z]

theorem multiShell_kl_tv (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z) :
    ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (P Q : ProbDist (Fin n → Z)),
      finiteTV P.pmf Q.pmf ≤ 4/(n:ℝ)^4 →
      |klNats P (iidDist Q₀ n) - klNats Q (iidDist Q₀ n)| ≤ C / (n:ℝ)^3 := by
  let L := ∑ z, |log (Q₀.pmf z)|
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hcost (z) : -log (Q₀.pmf z) ≤ L :=
    (neg_le_abs _).trans (single_le_sum (fun a _ => abs_nonneg (log (Q₀.pmf a))) (mem_univ z))
  have hZ : 1 ≤ Fintype.card Z := by
    by_contra! h
    haveI := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card Z = 0)
    simpa using Q₀.sum_one
  let A := log (Fintype.card Z : ℝ)
  have hA : 0 ≤ A := log_nonneg (by exact_mod_cast hZ)
  refine ⟨4*A + (4 / exp 1 * 4^(3/4:ℝ) + 8) + 4*L, ?_⟩
  intro n hn P Q htv
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  let t := tvDistance P Q
  have ht : t ≤ 4/(n:ℝ)^4 := by
    have he : finiteTV P.pmf Q.pmf = t := by unfold t finiteTV tvDistance; ring
    rwa [← he]
  have ht₀ : 0 ≤ t := tvDistance_nonneg P Q
  have ht₁ : t ≤ 1 := tvDistance_le_one P Q
  have hr : t^(3/4:ℝ) ≤ 4^(3/4:ℝ)/(n:ℝ)^3 := by
    apply (rpow_le_rpow ht₀ ht (by norm_num : (0:ℝ) ≤ 3/4)).trans_eq
    rw [div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hn'.le,
      show (↑(4:ℕ):ℝ)*(3/4) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  have ht₂ : t ≤ 4/(n:ℝ)^3 :=
    ht.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hn1 (by decide : 3 ≤ 4)))
  apply (warden_product_kl_abs_le Q₀ hQ₀ hZ P Q hL hcost).trans
  calc
    _ ≤ (4/(n:ℝ)^4) * (n * A) + (4 / exp 1 * (4^(3/4:ℝ)/(n:ℝ)^3) +
        2*(4/(n:ℝ)^3)) + (n * L)*(4/(n:ℝ)^4) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ht (by positivity))
        ((binaryNats ht₀ ht₁).trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
          (mul_le_mul_of_nonneg_left ht₂ (by norm_num))))) (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = _ := by field_simp; ring

/-- Every warden law within the combined selection and pruning TV budget
meets the KL constraint eventually, uniformly over all words of this type. -/
theorem multiShell_kl_after_pruning {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Option I → ProbDist Z) (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    {d b : I → ℝ} {c s : ℝ} {g : H}
    (hs : 0 < s) (hg : ‖g‖ = 1) (hb : b ∈ compositionFace u d c g s) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      (∀ i, (univ.filter fun j => x j = some i).card = multiRoundedCount b n i) →
      ∀ R : ProbDist (Fin n → Z),
        finiteTV R.pmf (permutedRows (Q ∘ x)).pmf ≤ 4 / (n:ℝ)^4 →
        klNats R (iidDist (Q none) n) ≤ s^2/2 := by
  obtain ⟨C,hC⟩ := multiShell_kl_tv (Q none) hQ
  filter_upwards [multiShell_kl_slack Q hQ H u hu hs hg hb, eventually_gt_atTop 0,
    multiShell_smaller_error (by norm_num : (5:ℝ)/16 < ↑(3:ℕ)) C
      (by positivity : 0 < s^2/8)] with n hk hn hsmall x hx R hr
  rw [Real.rpow_natCast] at hsmall
  have h := (abs_le.mp (hC n hn R _ hr)).2
  simp only [Function.comp_def] at h
  linarith only [hk x hx, hsmall, h]

open Lean in
run_cmd do
  for decl in [``multiShell_kl_tv, ``multiShell_kl_after_pruning] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
