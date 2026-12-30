import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessSlack
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingMaximum

/-! Theorem 2(2). A single key attains the binary third-order rate
for all three warden budgets evaluated at their common shift. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


theorem keyless_vanishing {a H c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, a*√n ≤ (w:ℝ)+H →
      6*exp (-(c*√w)) ≤ 4/(n:ℝ)^4 := by
  let d := c*√(a/2)
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 16 d hd).comp
    (Real.tendsto_sqrt_atTop.comp ht)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*H/a)),
    ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_gt_atTop 0]
      with n hn hd' hp w hw
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hl : 2*H ≤ √n*a := (div_le_iff₀ ha).mp hn
  have hs : d*√(√n) ≤ c*√w := by
    unfold d
    rw [mul_assoc,← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hl,hw])) hc.le
  change (√(√(n:ℝ)))^(16:ℝ) * exp (-d * √(√(n:ℝ))) < 1/2 at hd'
  have he : (√(√(n:ℝ)))^(16:ℝ) = (n:ℝ)^4 := by
    rw [show (16:ℝ) = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show (16:ℕ) = 2*(2*4) by decide,pow_mul,Real.sq_sqrt (sqrt_nonneg _),
      pow_mul,Real.sq_sqrt hp'.le]
  rw [he,neg_mul] at hd'
  have hlt := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs))
    (show 0 ≤ (n:ℝ)^4 by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd',hlt]

theorem keyless_achievable (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε s α : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hg : KeylessGap B W ε)
    (hs : 0 < s) (hα : 0 < α) (hα' : α < 1) :
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ,
      KeylessMeasure B W ε n (keylessBudgets W s α) M ∧
      f (a*√n) ≤ log M + L := by
  intro a f
  have hχ := chi_pos_of_ne _ _ hw hne
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨A,hA,p,hp,hcov⟩ := keyless_slack W hw hχ hs hα hα'
  obtain ⟨H,hH,hr⟩ := shell_round_shift hs hχ hA hp
  obtain ⟨P,hP,c,hc,hcode⟩ := keyless_shell B W hb hw hD hε hε' ha hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcode
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance B
  let T := D + |√V * gaussQinv (1-ε)| + 1
  have ht : 0 < T := by unfold T D; positivity
  refine ⟨P + T*H, by positivity, ?_⟩
  filter_upwards [hcov,hr (max N 1),keyless_vanishing (H := H) ha hc] with n hn hs' hv
  obtain ⟨w,hw',hwn,hwc,hgap,hshift,hslack⟩ := hs'
  obtain ⟨hwN,hw1⟩ := max_le_iff.mp hw'
  obtain ⟨m,hsize,hm,enc,dec,herr,htv⟩ := hN w hwN n hwn hwc
  refine ⟨m,⟨hm,enc,dec,herr,hn w hwn hw1 hwc hshift hslack _ (htv.trans (hv w hgap))⟩,?_⟩
  have h1 : (1:ℝ) ≤ w := by exact_mod_cast hw1
  have hsub := binaryRate_add_le (D := D) (V := V) (ε := ε) h1 (sub_nonneg.mpr hwc)
  rw [show (w:ℝ) + (a*√n - w) = a*√n by ring] at hsub
  change f (a * √n) ≤ f w + T * (a * √n - w) at hsub
  have hgap' : a * √n - w ≤ H := by change a * √n ≤ (w:ℝ) + H at hgap; linarith
  have hl : -P ≤ log m - f w := (abs_le.mp hsize).1
  linarith only [hl,hsub,mul_le_mul_of_nonneg_left hgap' ht.le]

end
open Lean in
run_cmd do
  for decl in [``keyless_vanishing,
      ``keyless_achievable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

