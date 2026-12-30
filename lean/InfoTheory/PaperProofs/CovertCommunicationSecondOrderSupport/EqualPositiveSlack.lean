import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveCost

/-! Sufficient scalar reserve for all four metrics after changing the warden law. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_slack (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {g : FixedKeyMetric} {δ : ℝ} (hg : g.valid δ) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    let s := g.shift δ
    ∃ A > 0, ∃ p > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hwn : w ≤ n, 0 < w →
      (w:ℝ) ≤ s/√χ * √n → (w:ℝ)*√(χ/n) ≤ s → 1/(w:ℝ)^10 ≤ 4/(n:ℝ)^4 →
      ∀ a C : ℝ, 0 < C → A/√n + 3*equalPositiveCost a C w ≤ p*(s-(w:ℝ)*√(χ/n)) →
      equalPositiveReserve g δ a C w (iidDist (dmcRow W false) n)
        (binaryShell (dmcRow W false) (dmcRow W true) hwn) := by
  intro χ s
  let α := g.level
  obtain ⟨hs,hα,hα'⟩ := FixedKeyMetric.parameters hg
  change 0 < s at hs
  change 0 < α at hα
  change α < 1 at hα'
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
  let A := B+L+|D|+5+4*(s^2/2)
  have hl : Tendsto (fun n : ℕ => |D|/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨A,by unfold A; positivity,p,lt_min hy (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop 1,hb,hk,hl.eventually (gt_mem_nhds (by positivity : 0 < s^2/2))]
    with n hn hb' hk' hsmall w hwn hw' hws hr hpr a C hC hsl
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
  have ht : 1/(w:ℝ)^10 ≤ 4/√n := hpr.trans
    (div_le_div_of_nonneg_left (by norm_num) hsqrt
      (hsq.trans (le_self_pow₀ hn' (by decide))))
  let E := equalPositiveCost a C w
  have hE : 0 ≤ E := by unfold E equalPositiveCost; positivity
  have hr' : r ≤ s := hr
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hsub := sub_nonneg.mpr hr'
  have htv' : B/√n + 3*E + 4/√n ≤ y*(s-r) := by
    refine le_trans ?_ (le_trans hsl (mul_le_mul_of_nonneg_right (min_le_left _ _) hsub))
    have h : B+4 ≤ A := by unfold A; linarith only [hL,abs_nonneg D,sq_nonneg s]
    have h' := div_le_div_of_nonneg_right h hsqrt.le
    rw [add_div] at h'
    unfold E
    linarith only [h']
  have hk'' : L/√n + |D|/√n + E + (s^2/2)*(4/√n) < (s/2)*(s-r) := by
    refine lt_of_lt_of_le ?_ (le_trans hsl (mul_le_mul_of_nonneg_right (min_le_right _ _) hsub))
    have h : L+|D|+(s^2/2)*4 < A := by unfold A; linarith
    have h' := div_lt_div_of_pos_right h hsqrt
    rw [add_div,add_div,mul_div_assoc] at h'
    change _ < _ + 3*E
    linarith only [h',hE]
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
  cases g with
  | kl =>
    have he : r^2 / 2 = (w:ℝ)^2*χ/(2*n) := by
      unfold r
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    have hj : klNats F N ≤ r^2/2 + L/√n := by rw [he]; exact hk' w hwn hws
    let T := s^2/2 - |D|/√n
    have hT : 0 < T := sub_pos.mpr hsmall
    have he' : δ = s^2/2 := by
      change δ = (√(2*δ))^2/2
      change 0 < δ at hg
      rw [sq_sqrt (by positivity)]
      ring
    refine ⟨T,hT,?_,?_⟩
    · have hh := mul_le_mul (show T ≤ s^2/2 from sub_le_self _ (by positivity))
        ht (by positivity) (by positivity)
      change klNats F N + E + T*(1/(w:ℝ)^10) < T
      linarith only [hj,hh,hk'',mul_nonneg hr₀ hsub,show T = s^2/2 - |D|/√n from rfl]
    · intro Q R hR htv
      have hu := (abs_le.mp (hd n hn Q R (htv.trans hpr))).2
      rw [he']
      change klNats R N ≤ T at hR
      change klNats Q N - klNats R N ≤ _ at hu
      change klNats Q N ≤ _
      unfold T at hR
      linarith only [hR,hu,hd']
  | test m =>
    intro R htv
    have htv'' : finiteTV R.pmf F.pmf ≤ 3*E+4/√n := htv.trans (add_le_add le_rfl ht)
    have hmd : stdNormalCDF (t-s) ≤ randomizedBeta α N R := by
      linarith only [h₂,h₄,htv',htv'',(abs_le.mp (randomizedBeta_change_alternative N R F hα.le)).1]
    refine MultiTestingMetric.allowed_of_joint (m := m) hg N R ?_ hmd
      (hmd.trans (randomizedBeta_le_deterministic _ _ _ hα.le))
    change finiteTV R.pmf N.pmf ≤ 2*stdNormalCDF (s/2)-1
    linarith only [h₁,h₃,htv',htv'',(abs_le.mp (finiteTV_change_alternative N R F)).2]

end
open Lean in
run_cmd do
  for decl in [``equalPositive_slack] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
