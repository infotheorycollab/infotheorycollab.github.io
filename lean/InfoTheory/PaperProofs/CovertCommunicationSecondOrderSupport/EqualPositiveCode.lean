import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveSelect

/-! ML reliability and critical key scaling under the metric-specific reserve. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_code (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε a A : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (ha : a ≤ 1/4) (hA : 0 < A) (g : FixedKeyMetric) (δ : ℝ) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := 2*g.exponent a*binaryVariance W
    ∃ C > 0, ∃ P > 0, ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ n : ℕ, ∀ h : w ≤ n, (w:ℝ) ≤ A*√n →
      let N := iidDist (dmcRow W false) n
      let F := binaryShell (dmcRow W false) (dmcRow W true) h
      equalPositiveReserve g δ a C w N F →
      ∃ m K : ℕ, |log m - binaryRate D (binaryVariance B) ε w| ≤ P ∧
        |log K - √(V*w*log w)| ≤ H*√w ∧ fixedKeyMeasure B W ε n (g.allowed δ N) m K := by
  intro D V
  have hr : 0 < g.exponent a := by cases g <;> simp only [FixedKeyMetric.exponent] <;> linarith
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨b,hb',L,hL,N,hN⟩ := shellML_reliability petrov_berryEsseen_finite B hb hD hε hε' hA
  let P := 1+|log (4/b)|
  have hP : 0 < P := by unfold P; positivity
  have hl : log (4/b) ≤ P := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C,hC,U,hU,hsel⟩ := equalPositive_select B W hw hv ha g ε δ
  obtain ⟨H,hH,hk⟩ := equalPositive_key hD hV hU hP hL (binaryVariance B) ε
  refine ⟨C,hC,P,hP,H,hH,?_⟩
  filter_upwards [eventually_ge_atTop N,hsel,hk] with w hw' hs hk' n h hwa N' F hh
  let M := ⌊b * exp (binaryRate D (binaryVariance B) ε w)⌋₊
  obtain ⟨h4,hfail,hlog⟩ := hN w hw' n hwa
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 4) h4
  obtain ⟨K,hK,hsize,hklog,hbad,hprune⟩ :=
    hk' M hM ((hlog M (sub_le_self _ (sqrt_nonneg _)) le_rfl).trans hl)
  rw [he] at hsize
  obtain ⟨m,hm,hm',hc⟩ := hs n M K h hM hK
    ((mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg K)).trans hbad) hprune hsize hh
  exact ⟨m,K,(hlog m hm hm').trans hl,hklog,hc⟩

end
open Lean in
run_cmd do
  for decl in [``equalPositive_code] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
