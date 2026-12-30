import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookCode
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroTransfer

/-! Theorem 3(3). The interior KL target absorbs both the expected
divergence excess and the entropy change from deleting messages. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem klBook_interior (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {a : ℝ} (ha : 0 < a) (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    (hslack : a^2 * chiSqDivergence (dmcRow W true) (dmcRow W false) / 2 < δ) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance W
    ∃ P > 0, ∃ H > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, w ≤ n →
      (w:ℝ) ≤ a*√n → a*√n ≤ (w:ℝ)+1 →
      ∃ m K : ℕ, |log m - binaryRate D (binaryVariance B) ε w| ≤ P ∧
        |log K - √(V*w*log w)| ≤ H*√w ∧
        fixedKeyMeasure B W ε n (fun Q => klNats Q (iidDist (dmcRow W false) n) ≤ δ) m K := by
  intro D V
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let T := a^2 * χ / 2
  have hT : 0 < T := by unfold T χ; positivity
  have hs : T < δ := hslack
  let η := (δ-T)/4
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨P,hP,H,hH,hcode⟩ := klBook_code B W hb hw hD he hv hε hε'
    (show 0 < T+2*η by positivity) hη ha
  obtain ⟨C,hC,hsh⟩ := binaryShell_kl_null_le W hw hχ ha
  obtain ⟨A,hA⟩ := multiShell_kl_tv (dmcRow W false) hw
  have hc : Tendsto (fun n : ℕ => C/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun n : ℕ => A/(n:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcode.and (equalZero_backoff (H := 1) ha))
  have ht : Tendsto (fun n : ℕ => a*√n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  refine ⟨P,hP,H,hH,?_⟩
  filter_upwards [hsh,hc.eventually (gt_mem_nhds hη),hu.eventually (gt_mem_nhds hη),
    ht.eventually (eventually_ge_atTop ((N:ℝ)+1)),eventually_gt_atTop 0]
      with n hn hcn hun ht' hp w hwn hwc hgap
  have hwN : N ≤ w := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  obtain ⟨hb',hpr⟩ := hN w hwN
  have hlo : (w:ℝ)^2*χ/(2*n) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hwc 2
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hh
    unfold T
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ χ from hχ.le)]
  have htot := (hn w hwn hwc).trans (add_le_add hlo hcn.le)
  obtain ⟨m,K,hm,hk,h1,h2,enc,dec,herr,R,hR,hTV⟩ := hb' n hwn hwc
    ((add_le_add htot le_rfl).trans_eq (by ring))
  have htv' := hTV.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3)
    (by positivity)).trans (hpr n hp hgap))
  have hu' := (abs_le.mp (hA n hp _ R htv')).2
  refine ⟨m,K,hm,hk,h1,h2,enc,dec,herr,?_⟩
  unfold η at hR hun
  linarith only [hR,hu',hun,hs]

end
open Lean in
run_cmd do
  for decl in [``klBook_interior] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
