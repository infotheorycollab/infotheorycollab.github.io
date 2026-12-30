import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSizes
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceTesting

/-! Theorem 1, Step 1. Scalar limits for the exact rounded decoder and
the two floor operations on message counts. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {I : Type*} [Fintype I]

def multiRoundedCount (b : I → ℝ) (n : ℕ) (i : I) : ℕ :=
  ⌊(√(n:ℝ) - (n:ℝ)^(3/16:ℝ))*b i⌋₊

def multiRoundedSum (b u : I → ℝ) (n : ℕ) :=
  ∑ i, (multiRoundedCount b n i:ℝ) * u i

private theorem roundedResidual (b u : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    {p : ℝ} (hp : 3/16 < p) :
    Tendsto (fun n : ℕ => (multiRoundedSum b u n - (∑ i, b i * u i) * √n) /
      (n:ℝ)^p) atTop (𝓝 0) := by
  let U := ∑ i, b i * u i
  let E := ∑ i, |u i|
  let r := fun n : ℕ => √(n:ℝ) - (n:ℝ)^(3/16:ℝ)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^p) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < p by linarith)).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(3/16:ℝ) / (n:ℝ)^p) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_sub hn', neg_sub]
  have hround : Tendsto (fun n : ℕ => (multiRoundedSum b u n - r n * U) / (n:ℝ)^p)
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop, |multiRoundedSum b u n - r n * U| ≤ E := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hr : 0 ≤ r n := by
        apply sub_nonneg.mpr
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
      have h : |objective u (fun i => (multiRoundedCount b n i:ℝ)) - r n * objective u b| ≤ E := by
        simpa only [Real.norm_eq_abs, smul_eq_mul, objective, multiRoundedCount, E, r] using
          multiShell_floor_error u b hb hr
      exact h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := -E)).div_atTop ht)
      ((tendsto_const_nhds (x := E)).div_atTop ht)
    · filter_upwards [hbound] with n h
      exact div_le_div_of_nonneg_right (abs_le.mp h).1 (by positivity)
    · filter_upwards [hbound] with n h
      exact div_le_div_of_nonneg_right (abs_le.mp h).2 (by positivity)
  have h := hround.sub (hsmall.const_mul U)
  rw [mul_zero,sub_zero] at h
  apply h.congr
  intro n
  dsimp only [r,U]
  ring

theorem multiRoundedSum_limit (b u : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    Tendsto (fun n : ℕ => multiRoundedSum b u n / √n) atTop (𝓝 (∑ i, b i * u i)) := by
  have h := (roundedResidual b u hb (by norm_num : (3/16:ℝ)<1/2)).add_const
    (∑ i, b i * u i)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_eq_rpow, sub_div, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne',
    sub_add_cancel]

private theorem roundedQuantile {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun n : ℕ => gaussQinv (1 - (ε - 2 * (n:ℝ)^(-(1/8:ℝ))))) atTop
      (𝓝 (gaussQinv (1-ε))) := by
  have hs : StrictMono stdNormalCDF := by
    intro a b hab
    have hi := (normalCDF_increment_bounds hab.le (K := |a| + |b|)
      (by linarith [neg_abs_le a, abs_nonneg b])
      (by linarith [le_abs_self b, abs_nonneg a])).1
    exact sub_pos.mp ((mul_pos (gaussianPdf1D_pos (by norm_num) _) (sub_pos.mpr hab)).trans_le hi)
  let t := fun n : ℕ => ε - 2 * (n:ℝ)^(-(1/8:ℝ))
  have ht : Tendsto t atTop (𝓝 ε) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
    simpa only [t,mul_zero,sub_zero] using (h.const_mul 2).const_sub ε
  have hc (x : ℝ) (hx : 0 < x) (hx' : x < 1) : stdNormalCDF (gaussQinv (1-x)) = x := by
    have h : stdNormalCDF (gaussQinv (1-x)) = 1 - (1-x) :=
      gaussQinv_cdf (α := 1-x) (by linarith) (by linarith)
    exact h.trans (by ring)
  have hz : ∀ᶠ n in atTop, stdNormalCDF (gaussQinv (1-t n)) = t n := by
    filter_upwards [ht.eventually (lt_mem_nhds he),ht.eventually (gt_mem_nhds he')] with n hn hn'
    exact hc _ hn hn'
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have hlt := (hs ha).trans_eq (hc ε he he')
    filter_upwards [hz, ht.eventually (lt_mem_nhds hlt)] with n h hn
    exact hs.lt_iff_lt.mp (lt_of_lt_of_eq hn h.symm)
  · intro a ha
    have hlt := (hc ε he he').symm.trans_lt (hs ha)
    filter_upwards [hz, ht.eventually (gt_mem_nhds hlt)] with n h hn
    exact hs.lt_iff_lt.mp (h.trans_lt hn)

/-- Exact threshold in the two dispersion cases. -/
def multiShellGamma (b d v : I → ℝ) (ε : ℝ) (n : ℕ) :=
  if 0 < ∑ i, b i * v i then multiRoundedSum b d n +
    √(multiRoundedSum b v n) * gaussQinv (1 - (ε - 2 * (n:ℝ)^(-(1/8:ℝ))))
  else multiRoundedSum b d n - 1

theorem multiShellGamma_limit (b d v : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun n : ℕ => (multiShellGamma b d v ε n - (∑ i, b i * d i) * √n) /
      (n:ℝ)^(1/4:ℝ)) atTop (𝓝 (√(∑ i, b i * v i) * gaussQinv (1-ε))) := by
  have hd := roundedResidual b d hb (by norm_num : (3/16:ℝ)<1/4)
  by_cases hv : 0 < ∑ i, b i * v i
  · have h := hd.add ((multiRoundedSum_limit b v hb).sqrt.mul (roundedQuantile he he'))
    rw [zero_add] at h
    apply h.congr
    intro n
    have hs : √(√(n:ℝ)) = (n:ℝ)^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    simp only [multiShellGamma, ite_eq_left hv]
    rw [Real.sqrt_div' _ (sqrt_nonneg _),hs]
    ring
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
    have h := hd.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hv), zero_mul]
    rw [sub_zero] at h
    apply h.congr
    intro n
    simp only [multiShellGamma, ite_eq_right hv]
    ring

/-- Simultaneous asymptotics at the actual threshold, initial and
post-pruning message floors, and least integer key. -/
theorem multiShell_sizes (b d v e : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hd : 0 < ∑ i, b i * d i) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let D := ∑ i, b i * d i
    let B := √(∑ i, b i * v i) * gaussQinv (1-ε)
    let E := ∑ i, b i * e i
    let M := fun n : ℕ => ⌊exp (multiShellGamma b d v ε n) / (n:ℝ)^13⌋₊
    let m := fun n : ℕ => ⌊(1-1/(n:ℝ)^4)*(M n:ℝ)⌋₊
    let H := fun n : ℕ => multiRoundedSum b e n + 2 * (n:ℝ)^(3/8:ℝ)
    let K := fun n => multiLeastKey (M n) (H n)
    Tendsto M atTop atTop ∧
    Tendsto (fun n : ℕ => (log (M n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) ∧
    Tendsto (fun n : ℕ => (log (m n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B) ∧
    (∀ᶠ n : ℕ in atTop, 0 < K n ∧ H n ≤ log ((K n * M n : ℕ) : ℝ) ∧
      ∀ J : ℕ, 0 < J → H n ≤ log ((J * M n : ℕ) : ℝ) → K n ≤ J) ∧
    Tendsto (fun n : ℕ => log (K n) / √n) atTop (𝓝 (max (E-D) 0)) ∧
    (E < D → ∀ᶠ n : ℕ in atTop, K n = 1) := by
  intro D B E M m H K
  obtain ⟨ht,hM,hm⟩ := multiMessage_sizes hd (multiShellGamma_limit b d v hb he he')
  exact ⟨ht,hM,hm,multiKey_sizes (multiRoundedSum_limit b e hb) ht hM⟩

end

open Lean in
run_cmd do
  for decl in [``roundedResidual, ``multiRoundedSum_limit, ``roundedQuantile,
      ``multiShellGamma_limit, ``multiShell_sizes] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
