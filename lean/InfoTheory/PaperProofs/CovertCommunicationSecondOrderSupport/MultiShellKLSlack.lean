import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellReference
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellRates

/-! Theorem 1, Step 1. An explicit KL reserve for the rounded shell. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

theorem multiShell_smaller_error {p δ : ℝ} (hp : 5/16 < p) (A : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, A / (n:ℝ)^p ≤ δ * (n:ℝ)^(-5/16:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(p-5/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (A/δ))] with n hn ha
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^p)).mpr
  rw [mul_assoc, ← Real.rpow_add hn', show (-5/16:ℝ) + p = p - 5/16 by ring, mul_comm δ]
  exact (div_le_iff₀ hδ).mp ha

theorem multiShell_kl_slack {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    (Q : Option I → ProbDist Z) (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    {d b : I → ℝ} {c s : ℝ} {g : H}
    (hs : 0 < s) (hg : ‖g‖ = 1) (hb : b ∈ compositionFace u d c g s) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      (∀ i, (univ.filter fun j => x j = some i).card = multiRoundedCount b n i) →
      klNats (permutedRows (fun j => Q (x j))) (iidDist (Q none) n) +
        s^2 / 8 * (n:ℝ)^(-5/16:ℝ) ≤ s^2 / 2 := by
  have hd : 0 < 1 + ∑ i, b i := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hb.1 i)
  obtain ⟨K,C,hkl⟩ := multiShell_reference_kl Q hQ hd
  filter_upwards [multiShell_round hs hg hb, hkl,
    multiShell_smaller_error (by norm_num : (5:ℝ)/16 < 1/2) (∑ i, ‖u i‖) (by positivity : 0 < s/2),
    multiShell_smaller_error (by norm_num : (5:ℝ)/16 < 1/2) C (by positivity : 0 < s^2/16),
    multiShell_smaller_error (by norm_num : (5:ℝ)/16 < 3/8) K (by positivity : 0 < s^2/16)]
      with n hr hk hu' hC hK x hx
  rw [← Real.sqrt_eq_rpow] at hu' hC
  let a := fun i => (multiRoundedCount b n i:ℝ)
  have hw : (∑ i, a i) ≤ (1+∑ i, b i) * √n :=
    hr.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have ht := hk x _ hx hw
  rw [multiShell_radius Q hQ H u hu] at ht
  have he : ‖mix u a‖ / √n - (s - s * (n:ℝ)^(-5/16:ℝ)) ≤ s/2 * (n:ℝ)^(-5/16:ℝ) :=
    (le_abs_self _).trans (hr.2.2.1.trans hu')
  let r := ‖mix u a‖ / √n
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hsr : r ≤ s - s/2 * (n:ℝ)^(-5/16:ℝ) := by unfold r; linarith only [he]
  have hprod := mul_nonneg hr0 (show 0 ≤ s-r by
    linarith only [hsr, show 0 ≤ s/2 * (n:ℝ)^(-5/16:ℝ) by positivity])
  have hsq : r^2 ≤ s^2 - s^2/2 * (n:ℝ)^(-5/16:ℝ) := by
    linarith only [hprod, mul_le_mul_of_nonneg_left hsr hs.le]
  have ht' := (abs_le.mp ht).2
  dsimp only [r,a] at hsq
  linarith only [ht', hsq, hC, hK]

open Lean in
run_cmd do
  for decl in [``multiShell_kl_slack, ``multiShell_smaller_error] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
