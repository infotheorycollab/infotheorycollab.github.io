import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessGap
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FiniteBerryEsseen

/-! Theorem 2(2). A deterministic single-key book with the sharp
constant-weight rate and exponentially small shell TV distortion. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


theorem keyless_shell (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false)) {ε C : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hC : 0 < C) (hg : KeylessGap B W ε) :
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∃ c > 0, ∀ᶠ w : ℕ in atTop, ∀ n : ℕ, ∀ hwn : w ≤ n, (w:ℝ) ≤ C * √n →
      ∃ m : ℕ, |log m - f w| ≤ L ∧
        KeylessMeasure B W ε n (fun R =>
          finiteTV R.pmf (binaryShell (dmcRow W false) (dmcRow W true) hwn).pmf ≤
            6 * exp (-(c*√w))) m := by
  intro f
  obtain ⟨b,hb',A,hA,N,hN⟩ := shellML_reliability petrov_berryEsseen_finite B hb hD hε hε' hC
  let L := 1+|log (4/b)|
  have hL : 0 < L := by unfold L; positivity
  have hl : log (4/b) ≤ L := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨c,hc,hc'⟩ := keylessGap_decay B W hw ε L hg
  have ht : Tendsto (fun w : ℕ => exp (-(c*√w))) atTop (𝓝 0) := by
    have hs : Tendsto (fun w : ℕ => √(w:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def,neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc).comp hs
  have ht' := ht.const_mul A
  rw [mul_zero] at ht'
  refine ⟨L,hL,c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N,hc',ht'.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with w hN' hr hsmall n hwn hs
  let M := ⌊b * exp (f w)⌋₊
  obtain ⟨h4,hfail,hlog⟩ := hN w hN' n hs
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 4) h4
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
    (show w ≤ (univ : Finset (Fin n)).card by simpa using hwn)
  let X : ShellWord n w := ⟨S,hS⟩
  let E := klNats (dmcRow W true) (dmcRow W false)
  let T := (log M+E*w)/2
  obtain ⟨h1,h2,h3⟩ := hr n X M hM
    ((hlog M (sub_le_self _ (sqrt_nonneg _)) le_rfl).trans hl)
  have hf : shellMLFailure B ε n w M ≤ 1/2 := by
    refine hfail.trans ?_
    rw [show A/√M = A * (1/√M) by ring]
    exact (mul_le_mul_of_nonneg_left h1 hA.le).trans (le_of_lt hsmall)
  obtain ⟨Y,hgood,hTV⟩ := keyless_select B W hwn X hw hM hf T
  obtain ⟨m,hm,hm',hcode⟩ := keyless_prune B W hM hgood hTV
  refine ⟨m,(hlog m hm hm').trans hl,?_⟩
  obtain ⟨hp,enc,dec,herr,hclose⟩ := hcode
  refine ⟨hp,enc,dec,herr,hclose.trans ?_⟩
  change √(exp T / M) ≤ _ at h2
  change multiDeletedMass (dmcRow W false) (keylessRows W X) T ≤ _ at h3
  linarith only [h1,h2,h3,exp_pos (-(c*√w))]

end
open Lean in
run_cmd do
  for decl in [``keyless_shell] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

