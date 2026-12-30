import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupCode

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

/-- Chan–Yeung density in normalized-group form, with additive labels for
the coset spaces. Arbitrarily small positive scales are obtained by powers. -/
def Density (n : ℕ) := ∀ h : Space n, InAlmostEntropicCone n h →
  ∃ (T : ℕ → Cosets n) (a : ℕ → ℝ), (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧
  ∀ A, Tendsto (fun k => a k * (T k).rank A) atTop (𝓝 (h A))

namespace IC
variable {n : ℕ} (I : IC n) {r : ℝ}

lemma overhead_limit {a x : ℕ → ℝ} {u : ℝ} (hp : ∀ k, 0 < a k)
    (hx : ∀ k, 0 ≤ x k) (ha : Tendsto a atTop (𝓝 0))
    (hu : Tendsto (fun k => a k * x k) atTop (𝓝 u)) :
    Tendsto (fun k => a k * log2 (x k * log 2 + 2)) atTop (𝓝 0) := by
  have h2 := Real.log_pos one_lt_two
  have hv : Tendsto (fun k => a k * (x k * log 2 + 2)) atTop (𝓝 (u * log 2 + 0*2)) := by
    convert (hu.mul_const (log 2)).add (ha.mul_const 2) using 1
    ext
    ring
  have hh := ((ha.mul hv).sub ((Real.continuous_mul_log.tendsto 0).comp ha)).div_const (log 2)
  simp only [Function.comp_def, zero_mul,sub_zero,zero_div] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro k
    exact mul_nonneg (hp k).le (div_nonneg (Real.log_nonneg (by
      linarith [mul_nonneg (hx k) h2.le])) h2.le)
  intro k
  have h : 0 < x k * log 2 + 2 := by have := hx k; positivity
  have hw := Real.log_le_sub_one_of_pos (mul_pos (hp k) h)
  rw [Real.log_mul (hp k).ne' h.ne'] at hw
  dsimp only [log2]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    nlinarith only [hp k,mul_le_mul_of_nonneg_left hw (hp k).le]) h2.le

lemma limit_code {a : ℕ → ℝ} {C : ℕ → I.Code} {u : Fin n → ℝ}
    {b : ℕ → ℝ} {v : ℝ} (hr : 0 ≤ r) (hp : ∀ k, 0 < a k)
    (hm : ∀ i, Tendsto (fun k => a k * bits ((C k).X i)) atTop (𝓝 (u i)))
    (hrm : ∀ i, (I.w i:ℝ)*r ≤ u i ∧ u i ≤ (I.w i:ℝ)*I.bc)
    (hb : ∀ k, a k * bits (C k).B ≤ b k) (hv : Tendsto b atTop (𝓝 v))
    (hv' : v ≤ I.bc) : r ∈ I.zeroRates := by
  refine ⟨hr,?_⟩
  intro ε hε
  have hw : ∀ᶠ k in atTop, ∀ i, (I.w i:ℝ)*r - ε < a k * bits ((C k).X i) := by
    apply eventually_all.mpr
    intro i
    exact (hm i).eventually (Ioi_mem_nhds (by linarith [(hrm i).1]))
  have hw' : ∀ᶠ k in atTop, ∀ i, a k * bits ((C k).X i) < (I.w i:ℝ)*I.bc + ε := by
    apply eventually_all.mpr
    intro i
    exact (hm i).eventually (Iio_mem_nhds (by linarith [(hrm i).2]))
  obtain ⟨k,⟨hk,hk'⟩,he⟩ := ((hw.and hw').and (hv.eventually (Iio_mem_nhds (show v < I.bc+ε by linarith)))).exists
  exact ⟨C k,a k,hp k,fun i => (hk i).le,fun i => (hk' i).le,(hb k).trans he.le⟩

lemma sum_limit {a : ℕ → ℝ} {ι : Type} {x : ℕ → ι → ℝ} {u : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Tendsto (fun k => a k * x k i) atTop (𝓝 (u i))) :
    Tendsto (fun k => a k * ∑ i ∈ s, x k i) atTop (𝓝 (∑ i ∈ s, u i)) := by
  simp_rw [Finset.mul_sum]
  exact tendsto_finsetSum _ h

lemma achieved (d : Density (n+1)) (hr : r ∈ I.outerRates) : r ∈ I.zeroRates := by
  obtain ⟨hr,h,hh,hi,hw,hb,hd⟩ := hr
  obtain ⟨T,a,hp,ha,ht⟩ := d h hh
  choose C hc hu using fun k => I.finite_code (T k)
  let x (k : ℕ) := ∑ i, before (T k).rank {i}
  let u := ∑ i, before h {i}
  have hx : Tendsto (fun k => a k*x k) atTop (𝓝 u) :=
    sum_limit (x:=fun k i => before (T k).rank {i}) _ (fun i _ => ht _)
  have hx' (k) : 0 ≤ x k := by
    apply sum_nonneg
    intro i _
    unfold before Cosets.rank bits log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)) (Real.log_pos one_lt_two).le
  have he := overhead_limit hp hx' ha hx
  have hf := hx.sub (ht (lift univ))
  have hz : h (lift univ) = u := hi
  rw [hz,sub_self] at hf
  let y (k : ℕ) (p : Fin n × Finset (Fin n)) :=
    after (T k).rank (insert p.1 p.2) - after (T k).rank p.2
  have hy : Tendsto (fun k => a k * ∑ p ∈ I.demands, y k p) atTop (𝓝 0) := by
    have ht' (A) : Tendsto (fun k => a k * after (T k).rank A) atTop (𝓝 (after h A)) := by
      simp only [after,contract_apply,mul_sub]
      exact (ht _).sub (ht _)
    have hl : ∀ p ∈ I.demands, Tendsto (fun k => a k * y k p) atTop (𝓝 0) := by
      intro p hq
      have hl := (ht' (insert p.1 p.2)).sub (ht' p.2)
      rw [hd p hq,sub_self] at hl
      simpa only [y,mul_sub] using hl
    simpa using sum_limit (x:=y) (u:=fun _ => 0) I.demands hl
  have hv := (hf.add he).add ((ht {Fin.last n}).add hy)
  rw [zero_add,zero_add,add_zero] at hv
  refine I.limit_code (C:=C) (u:=fun i => before h {i}) hr hp ?_ hw ?_ hv hb
  · intro i
    simp_rw [hc]
    exact ht _
  intro k
  refine (mul_le_mul_of_nonneg_left (hu k) (hp k).le).trans_eq ?_
  simp only [x,y,before,mul_add,mul_sub]

end IC

open Lean in
run_cmd do
  for n in #[``IC.achieved] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
