import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FixedKeyPrune
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroKey

/-! Theorem 3(2). Constant-weight codes with optimal key length and
polynomially small distortion from the uniform shell. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalZero_shell (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : binaryVariance W = 0) {ε a : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < a) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let b := √(binaryVariance B) * gaussQinv (1-ε)
    ∃ L > 0, ∀ᶠ w : ℕ in atTop, ∀ n : ℕ, ∀ hwn : w ≤ n, (w:ℝ) ≤ a*√n →
      ∃ m K : ℕ, (0 < b → K = 1) ∧
        |log m - binaryRate D (binaryVariance B) ε w| ≤ L ∧
        |log K - max (-b) 0 * √w| ≤ 24*log w ∧
        fixedKeyMeasure B W ε n (fun R =>
          finiteTV R.pmf (binaryShell (dmcRow W false) (dmcRow W true) hwn).pmf ≤
            3 / (w:ℝ)^10) m K := by
  intro D b
  obtain ⟨c,hc,A,hA,N,hN⟩ := shellML_reliability petrov_berryEsseen_finite B hb hD hε hε' ha
  let L := 1+|log (4/c)|
  have hL : 0 < L := by unfold L; positivity
  have hl : log (4/c) ≤ L := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop N,equalZero_key hD (binaryVariance B) ε hL hA]
    with w hw' hk n hwn hwa
  let M := ⌊c * exp (binaryRate D (binaryVariance B) ε w)⌋₊
  obtain ⟨h4,hfail,hlog⟩ := hN w hw' n hwa
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 4) h4
  obtain ⟨K,hK,h1,hsize,hsmall,hprune,hcover⟩ :=
    hk M hM ((hlog M (sub_le_self _ (sqrt_nonneg _)) le_rfl).trans hl)
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
    (show w ≤ (univ : Finset (Fin n)).card by simpa using hwn)
  let X : ShellWord n w := ⟨S,hS⟩
  have hdel := keylessDeleted_zero W X hw hv
    (show (w:ℝ)*klNats (dmcRow W true) (dmcRow W false) ≤ D*w by
      rw [← he,mul_comm])
  obtain ⟨Y,hgood,hTV⟩ := fixedKey_select B W hwn X hw hM hK
    ((mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg K)).trans hsmall) (D*w)
  rw [hdel,zero_add] at hTV
  obtain ⟨m,hm,hm',hp,encK,enc,dec,herr,hclose⟩ := fixedKey_prune B W hM hK hgood hTV
  refine ⟨m,K,h1,(hlog m hm hm').trans hl,hsize,hp,encK,enc,dec,herr,hclose.trans ?_⟩
  change √(exp (D*w) / (K*M:ℕ)) ≤ _ at hcover
  have hn : 0 ≤ 1/(w:ℝ)^10 := by positivity
  rw [show 3 / (w:ℝ)^10 = 3 * (1 / (w:ℝ)^10) by ring]
  linarith only [hcover,hprune,hn]

end
open Lean in
run_cmd do
  for decl in [``equalZero_shell] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
