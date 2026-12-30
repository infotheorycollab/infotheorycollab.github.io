import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialAlgorithm
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}

lemma scale_pos (p q k : ℕ) : 0 < scale p q k := by
  unfold scale base
  positivity

lemma scale_length (p q k : ℕ) :
    (p:ℝ)/(q+1:ℝ) * scale p q k = (↑(p*base p k):ℝ) := by
  rw [scale,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

lemma scale_error (p q k : ℕ) :
    ((p:ℝ)/(q+1:ℝ)+1)*(1/(scale p q k:ℝ)) ≤ 1/(k+1:ℝ) := by
  have hq : 1 ≤ (q:ℝ)+1 := by simp
  have hh : (p:ℝ)/(q+1:ℝ) ≤ p := div_le_self (by positivity) hq
  rw [mul_one_div,div_le_div_iff₀ (by exact_mod_cast scale_pos p q k) (by positivity),one_mul]
  unfold scale base
  push_cast
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hh 1) (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) hq)

theorem of_slice (h : UniformHausdorffApproximation) : HCG := by
  obtain ⟨out,ho,hs⟩ := h
  refine ⟨compute out,computable_grid ho,fun a p q k => ?_⟩
  let m := scale p q k
  have hm : 0 < m := scale_pos p q k
  let xs := out (a,m)
  obtain ⟨_,hf,hd⟩ := hs a m
  have hc := (xs.finite_toSet.image (codePoint a)).isCompact
  have he := hd.trans_lt (one_div_lt_one_div_of_lt
    (show 0 < (m:ℝ) by positivity) (by simp))
  obtain ⟨hn,hb⟩ := grid_bound (Nat.succ_pos a) hc hf hm (scale_length p q k) he
  change (codePoint a '' {v | v ∈ render a m (p*base p k) xs}).Nonempty ∧
    hausdorffDist _ (codePoint a '' {v | v ∈ render a m (p*base p k) xs}) ≤ _
  rw [rendered a m _ hm]
  exact ⟨hn,hb.trans (scale_error p q k)⟩

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.scale_length, ``Radial.scale_error, ``Radial.of_slice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
