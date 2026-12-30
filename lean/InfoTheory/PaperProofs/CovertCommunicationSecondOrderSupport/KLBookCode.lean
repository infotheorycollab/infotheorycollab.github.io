import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookKey

/-! Theorem 3(3). Jointly selected code at any fixed interior KL budget,
with explicit rate control before transferring the pruning loss. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem klBook_code (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε T η a : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hT : 0 < T)
    (hη : 0 < η) (ha : 0 < a) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance W
    ∃ P > 0, ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ n : ℕ, ∀ hwn : w ≤ n, (w:ℝ) ≤ a*√n →
      klNats (binaryShell (dmcRow W false) (dmcRow W true) hwn)
        (iidDist (dmcRow W false) n) + η ≤ T →
      ∃ m K : ℕ, |log m - binaryRate D (binaryVariance B) ε w| ≤ P ∧
        |log K - √(V*w*log w)| ≤ H*√w ∧
        fixedKeyMeasure B W ε n (fun Q => ∃ R, klNats R (iidDist (dmcRow W false) n) ≤ T ∧
          finiteTV Q.pmf R.pmf ≤ 1/(w:ℝ)^10) m K := by
  intro D V
  obtain ⟨b,hb',A,hA,N,hN⟩ := shellML_reliability petrov_berryEsseen_finite B hb hD hε hε' ha
  let P := 1+|log (4/b)|
  have hP : 0 < P := by unfold P; positivity
  have hl : log (4/b) ≤ P := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C,hC,hcov⟩ := klBook_threshold W hw hv
  obtain ⟨H,hH,hk⟩ := klBook_key hD hv hC hP hA (binaryVariance B) ε
  have ht : Tendsto (fun w : ℕ => T*(1/(w:ℝ)^10)) atTop (𝓝 0) := by
    have hh : Tendsto (fun w : ℕ => 1/(w:ℝ)^10) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (10:ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hh.const_mul T
  refine ⟨P,hP,H,hH,?_⟩
  filter_upwards [eventually_ge_atTop N,hcov _ (half_pos hη),hk,
    ht.eventually (gt_mem_nhds (half_pos hη))] with w hw' hc hk' hsmall n hwn hwa hkl
  let M := ⌊b * exp (binaryRate D (binaryVariance B) ε w)⌋₊
  obtain ⟨h4,hfail,hlog⟩ := hN w hw' n hwa
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 4) h4
  obtain ⟨K,hK,hsize,hklog,hbad,hprune⟩ :=
    hk' M hM ((hlog M (sub_le_self _ (sqrt_nonneg _)) le_rfl).trans hl)
  rw [he] at hsize
  have hexp := hc n (K*M) hwn (Nat.mul_pos hK hM) hsize
  have hbudget := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg K)).trans hbad) hT.le).trans_lt hsmall
  obtain ⟨m,hm,hm',hp,hk'',enc,dec,herr,R,hr,htv⟩ :=
    klBook_prune B W hw hM hK hT hwn ((add_lt_add_of_le_of_lt hexp hbudget).trans_le
      (by linarith only [hkl]))
  exact ⟨m,K,(hlog m hm hm').trans hl,hklog,hp,hk'',enc,dec,herr,R,hr,htv.trans hprune⟩

end
open Lean in
run_cmd do
  for decl in [``klBook_code] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
