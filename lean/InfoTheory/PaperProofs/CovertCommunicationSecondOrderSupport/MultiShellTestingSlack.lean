import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTesting

/-! Theorem 1, Step 1. The rounded shell has enough slack for both
testing constraints even after selection and deterministic pruning. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

theorem multiShell_testing_slack {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    (Q : Option I → ProbDist Z) (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    {d b : I → ℝ} {c s α : ℝ} {g : H}
    (hs : 0 < s) (hg : ‖g‖ = 1) (hb : b ∈ compositionFace u d c g s)
    (hα : 0 < α) (hα' : α < 1) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      (∀ i, (univ.filter fun j => x j = some i).card = multiRoundedCount b n i) →
      ∀ R : ProbDist (Fin n → Z),
        finiteTV R.pmf (permutedRows (Q ∘ x)).pmf ≤ 4 / (n:ℝ)^4 →
        let N := iidDist (Q none) n
        finiteTV R.pmf N.pmf + δ*(n:ℝ)^(-5/16:ℝ) ≤ 2*stdNormalCDF (s/2)-1 ∧
        stdNormalCDF (gaussQinv α-s) + δ*(n:ℝ)^(-5/16:ℝ) ≤ randomizedBeta α N R := by
  have hd : 0 < 1 + ∑ i, b i :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hb.1 i)
  obtain ⟨B,hB⟩ := multiShell_testing_uniform Q hQ hd hs hα hα'
  let t := gaussQinv α
  let A := |t| + s
  let p := gaussianPdf1D 1 A
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-5/16:ℝ)) atTop (𝓝 0) := by
    simp only [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/16)).comp tendsto_natCast_atTop_atTop
  refine ⟨p*s/4,by positivity,?_⟩
  filter_upwards [multiShell_round hs hg hb, hB,
    multiShell_smaller_error (by norm_num : (5:ℝ)/16 < 1/2) (∑ i, ‖u i‖) (by positivity : 0 < s/2),
    multiShell_smaller_error (by norm_num : (5:ℝ)/16 < 1/2) B (by positivity : 0 < p*s/4),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with n hr hk hu' hC ht' x hx R hR
  rw [← Real.sqrt_eq_rpow] at hu' hC
  let a := fun i => (multiRoundedCount b n i:ℝ)
  let r := ‖mix u a‖ / √n
  have hw : (∑ i, a i) ≤ (1+∑ i, b i) * √n :=
    hr.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have he : |r - (s-s*(n:ℝ)^(-5/16:ℝ))| ≤ s/2*(n:ℝ)^(-5/16:ℝ) := hr.2.2.1.trans hu'
  have hr₀ : 0 < r := by linarith only [(abs_le.mp he).1, mul_lt_mul_of_pos_left ht' hs,hs]
  have hsr : r ≤ s := by linarith only [(abs_le.mp he).2,
    show 0 ≤ s * (n:ℝ)^(-5/16:ℝ) by positivity]
  have hupp : s/2*(n:ℝ)^(-5/16:ℝ) ≤ s-r := by linarith only [(abs_le.mp he).2]
  have hf := hk x _ hx hw
  dsimp only at hf
  rw [multiShell_radius Q hQ H u hu] at hf
  obtain ⟨htv,hmd⟩ := hf hr₀ hsr R hR
  have ht₁ := (normalCDF_increment_bounds (show r/2 ≤ s/2 by linarith)
    (show -A ≤ r/2 by unfold A; linarith [abs_nonneg t])
    (show s/2 ≤ A by unfold A; linarith [abs_nonneg t])).1
  have ht₂ := (normalCDF_increment_bounds (show t-s ≤ t-r by linarith)
    (show -A ≤ t-s by unfold A; linarith [neg_le_abs t])
    (show t-r ≤ A by unfold A; linarith [le_abs_self t])).1
  change p * (s/2-r/2) ≤ stdNormalCDF (s/2) - stdNormalCDF (r/2) at ht₁
  change p * (t-r-(t-s)) ≤ stdNormalCDF (t-r) - stdNormalCDF (t-s) at ht₂
  change finiteTV R.pmf (iidDist (Q none) n).pmf ≤ 2*stdNormalCDF (r/2)-1 + B/√n at htv
  change stdNormalCDF (t-r) - B/√n ≤ randomizedBeta α (iidDist (Q none) n) R at hmd
  intro N
  constructor
  · linarith only [htv,ht₁,hC,mul_le_mul_of_nonneg_left hupp hp.le]
  · change stdNormalCDF (t-s) + _ ≤ randomizedBeta α (iidDist (Q none) n) R
    linarith only [hmd,ht₂,hC,mul_le_mul_of_nonneg_left hupp hp.le]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiShell_testing_slack).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiShell_testing_slack depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
