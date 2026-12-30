import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveKey

/-! Critical-scale finite budgets for KL and both conventions for testing. The exponents are in the weight variable w, which grows as √n. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def equalPositiveCost (a C : ℝ) (w : ℕ) :=
  1/(w:ℝ)^2 + C*(w:ℝ)^(2*a-1)/√(log w)

theorem equalPositive_kl (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) {a : ℝ} (ha : a ≤ 1/4) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    let r := 3/2-2*a
    ∃ C > 0, ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ n L : ℕ, ∀ h : w ≤ n, ∀ hL : 0 < L,
      w*D + √((2*r*V)*w*log w) + H*√w ≤ log L →
      let N := iidDist (dmcRow W false) n
      let F := binaryShell (dmcRow W false) (dmcRow W true) h
      (∑ X : Fin L → ShellWord n w, klNats (klBook_raw W hL X) N) /
          Fintype.card (Fin L → ShellWord n w) ≤ klNats F N + equalPositiveCost a C w := by
  intro D V r
  have hr : 0 < r := by unfold r; linarith
  have hv' : 0 < V := hv
  obtain ⟨b,hb,hcov⟩ := klBook_shell W hw
  obtain ⟨H,hH,hth⟩ := equalPositive_tilt hv' hr hb
  refine ⟨√V/√(2*r),by positivity,H,hH,?_⟩
  filter_upwards [hth,eventually_gt_atTop 1] with w ht hw' n L h hL hsize
  obtain ⟨t,ht0,ht1,htb,ht',he,_⟩ := ht
  have hw1 : (1:ℝ) < w := by exact_mod_cast hw'
  have hp := zero_lt_one.trans hw1
  have hs : w*D + w*V*t + w*t^2*b^3 - log (1/(w:ℝ)^2) ≤ log L := by
    rw [one_div,log_inv,log_pow]
    norm_num
    linarith only [ht',hsize,log_pos hw1,sqrt_nonneg (w*V)]
  have hh := hcov h hL ht0 ht1 htb (show 0 < 1/(w:ℝ)^2 by positivity) hs
  change _ ≤ _ + 1/(w:ℝ)^2 + exp (-(w*V*t^2)/2)/t at hh
  rw [he,show 1/2-r = 2*a-1 by unfold r; ring,add_assoc] at hh
  exact hh

theorem equalPositive_test (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) {a : ℝ} (ha : a ≤ 1/4) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    let r := 1-2*a
    ∃ C > 0, ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ n L : ℕ, 0 < L →
      w*D + √((2*r*V)*w*log w) + H*√w ≤ log L →
      ∃ T : ℝ, ∀ X : ShellWord n w,
        multiDeletedMass (dmcRow W false) (keylessRows W X) T + √(exp T/L)/2 ≤
          equalPositiveCost a C w := by
  intro D V r
  have hr : 0 < r := by unfold r; linarith
  have hv' : 0 < V := hv
  obtain ⟨b,hb,hdel⟩ := equalPositive_deleted W hw
  obtain ⟨H,hH,hth⟩ := equalPositive_tilt hv' hr hb
  refine ⟨1/√(2*r),by positivity,H,hH,?_⟩
  filter_upwards [hth,eventually_gt_atTop 1] with w ht hw' n L hL hsize
  obtain ⟨t,ht0,_,htb,ht',_,he⟩ := ht
  have hw1 : (1:ℝ) < w := by exact_mod_cast hw'
  have hp := zero_lt_one.trans hw1
  let T := log L - 4*log w
  refine ⟨T,fun X => ?_⟩
  have hs : w*D + w*V*t + w*t^2*b^3 + √(w*V) ≤ T := by
    unfold T
    linarith only [ht',hsize]
  have hd := (hdel X ht0 htb hs).trans he
  rw [show -r = 2*a-1 by unfold r; ring] at hd
  have hu : √(exp T/L) = 1/(w:ℝ)^2 := by
    unfold T
    rw [exp_sub,exp_log (by positivity),show 4*log w = log ((w:ℝ)^4) by
      rw [log_pow]; norm_num,exp_log (by positivity)]
    rw [show (L:ℝ)/(w:ℝ)^4/L = (1/(w:ℝ)^2)^2 by field_simp,sqrt_sq (by positivity)]
  rw [hu,equalPositiveCost]
  linarith only [hd,show 0 < 1/(w:ℝ)^2 by positivity]

end
open Lean in
run_cmd do
  for decl in [``equalPositiveCost,
      ``equalPositive_kl,
      ``equalPositive_test] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
