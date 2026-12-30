import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessShell
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellNullKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellTesting
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellKLPrune

/-! Theorem 2(2). Constant weight backoff suffices for all three
covertness criteria after the empirical book is pruned. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


def keylessBudgets (W : DMC Bool Z) (s α : ℝ) (R : ProbDist (Fin n → Z)) : Prop :=
  let N := iidDist (dmcRow W false) n
  klNats R N ≤ s^2/2 ∧ finiteTV R.pmf N.pmf ≤ 2*stdNormalCDF (s/2)-1 ∧
    stdNormalCDF (gaussQinv α-s) ≤ randomizedBeta α N R ∧
    stdNormalCDF (gaussQinv α-s) ≤ betaAlpha α N.pmf R.pmf

theorem keyless_slack (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (hα' : α < 1) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ A > 0, ∃ p > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hwn : w ≤ n, 0 < w →
      (w:ℝ) ≤ s/√χ * √n → (w:ℝ)*√(χ/n) ≤ s → A/√n ≤ p*(s-(w:ℝ)*√(χ/n)) →
      ∀ R : ProbDist (Fin n → Z), finiteTV R.pmf
        (binaryShell (dmcRow W false) (dmcRow W true) hwn).pmf ≤ 4/(n:ℝ)^4 →
        keylessBudgets W s α R := by
  intro χ
  have ha : 0 < s/√χ := by unfold χ; positivity
  obtain ⟨B,hB,hb⟩ := binaryShell_testing_uniform petrov_berryEsseen_finite
    (dmcRow W false) (dmcRow W true)
    hw hχ ha hα hα'
  obtain ⟨L,hL,hk⟩ := binaryShell_kl_null_le W hw hχ ha
  obtain ⟨D,hd⟩ := multiShell_kl_tv (dmcRow W false) hw
  let t := gaussQinv α
  let K := |t| + s
  let y := gaussianPdf1D 1 K
  have hy : 0 < y := gaussianPdf1D_pos (by norm_num) _
  let p := min y (s/2)
  let A := B+L+|D|+4
  refine ⟨A,by unfold A; positivity,p,lt_min hy (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop 1,hb,hk] with n hn hb' hk' w hwn hw' hws hr hsl R htv
  let r := (w:ℝ)*√(χ/n)
  let F := binaryShell (dmcRow W false) (dmcRow W true) hwn
  let N := iidDist (dmcRow W false) n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have hsq := Real.sqrt_le_self_iff.mpr (Or.inr hn')
  have hsqrt : 0 < √(n:ℝ) := by positivity
  have hd' : D/(n:ℝ)^3 ≤ |D|/√n :=
    (div_le_div_of_nonneg_right (le_abs_self D) (by positivity : 0 ≤ (n:ℝ)^3)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hsqrt
        (hsq.trans (le_self_pow₀ hn' (by decide))))
  have ht : finiteTV R.pmf F.pmf ≤ 4/√n := htv.trans
    (div_le_div_of_nonneg_left (by norm_num) hsqrt
      (hsq.trans (le_self_pow₀ hn' (by decide))))
  have hr' : r ≤ s := hr
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hsub := sub_nonneg.mpr hr'
  have htv' : B/√n + 4/√n ≤ y*(s-r) := by
    refine le_trans ?_ (le_trans hsl (mul_le_mul_of_nonneg_right (min_le_left _ _) hsub))
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by unfold A; linarith [abs_nonneg D]) hsqrt.le
  have hk'' : L/√n + |D|/√n ≤ (s/2)*(s-r) := by
    refine le_trans ?_ (le_trans hsl (mul_le_mul_of_nonneg_right (min_le_right _ _) hsub))
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by unfold A; linarith) hsqrt.le
  obtain ⟨h₁,h₂⟩ := hb' w hwn hw' hws
  change finiteTV F.pmf N.pmf ≤ 2*stdNormalCDF (r/2)-1 + B/√n at h₁
  change stdNormalCDF (t-r)-B/√n ≤ randomizedBeta α N F at h₂
  have h₃ : y*(s/2-r/2) ≤ stdNormalCDF (s/2) - stdNormalCDF (r/2) :=
    (normalCDF_increment_bounds (show r/2 ≤ s/2 by linarith)
      (show -K ≤ r/2 by unfold K; linarith [abs_nonneg t])
      (show s/2 ≤ K by unfold K; linarith [abs_nonneg t])).1
  have h₄ : y*(t-r-(t-s)) ≤ stdNormalCDF (t-r) - stdNormalCDF (t-s) :=
    (normalCDF_increment_bounds (show t-s ≤ t-r by linarith)
      (show -K ≤ t-s by unfold K; linarith [neg_le_abs t])
      (show t-r ≤ K by unfold K; linarith [le_abs_self t])).1
  have hmd : stdNormalCDF (t-s) ≤ randomizedBeta α N R := by
    linarith only [h₂,h₄,htv',ht,(abs_le.mp (randomizedBeta_change_alternative N R F hα.le)).1]
  refine ⟨?_,?_,hmd,hmd.trans (randomizedBeta_le_deterministic _ _ _ hα.le)⟩
  · have he : r^2 / 2 = (w:ℝ)^2*χ/(2*n) := by
      unfold r
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    have hj : klNats F N ≤ r^2/2 + L/√n := by rw [he]; exact hk' w hwn hws
    have hu : klNats R N - klNats F N ≤ D/(n:ℝ)^3 :=
      (abs_le.mp (hd n hn R F htv)).2
    change klNats R N ≤ s^2/2
    linarith only [hj,hu,hk'',hd',mul_nonneg hr₀ hsub]
  · change finiteTV R.pmf N.pmf ≤ _
    linarith only [h₁,h₃,htv',ht,(abs_le.mp (finiteTV_change_alternative N R F)).2]

end
open Lean in
run_cmd do
  for decl in [``keylessBudgets,
      ``keyless_slack] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

