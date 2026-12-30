import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerEmit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
variable {p q m j : ℕ} {t : Cutoff.Table}

lemma blank_zero (hn : 0 < n) : point n (blank n) = 0 := by
  cases n with
  | zero => omega
  | succ a =>
    rw [point_eq,blank,Nat.add_sub_cancel,Radial.decode one_pos]
    simp

lemma emit_eq (hn : 0 < n) (hm : 0 < m) :
    point n (emit n m j t) =
      ((j:ℝ)/m) • point n (Cutoff.laws.sample (n-1,t) m) := by
  cases n with
  | zero => omega
  | succ a =>
    rw [point_eq,point_eq,emit,Nat.add_sub_cancel,Radial.decode hm]

lemma angular (hn : 0 < n) (hm : 0 < m) (ht : 0 < value n t univ) :
    dist (Cutoff.normProfile (value n t)) (point n (Cutoff.laws.sample (n-1,t) m)) ≤
      1/(m:ℝ) := by
  have hu := Cutoff.normProfile_mem (value_entropic t hn) ht
  cases n with
  | zero => omega
  | succ a =>
    rw [point_eq,dist_comm]
    apply (Cutoff.laws.sample_bound (a,t) m ht hu).trans
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ m)

lemma resolution_pos (p q k : ℕ) : 0 < resolution p q k := by
  unfold resolution; positivity

lemma fit_iff : fit p q k j ↔
    (j:ℝ)/resolution p q k ≤ (p:ℝ)/(q+1:ℝ) := by
  have hp := resolution_pos p q k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold fit
  norm_cast

lemma cost (p q k : ℕ) :
    ((p:ℝ)/(q+1:ℝ)+1)*(1/(resolution p q k:ℝ)) ≤ 1/(k+1:ℝ)/2 := by
  have hp : (p:ℝ)/(q+1:ℝ) ≤ p := div_le_self (by positivity) (by simp)
  have hq : 2*((p:ℝ)+1)*(k+1:ℝ) ≤ resolution p q k := by
    unfold resolution; push_cast
    exact le_mul_of_one_le_right (by positivity) (by simp)
  apply (mul_le_mul (add_le_add_left hp 1)
    (one_div_le_one_div_of_le (by positivity) hq) (by positivity) (by positivity)).trans
  apply le_of_eq
  field_simp

lemma estimate {b : ℝ} (hn : 0 < n)
    (ht : 0 < value n t univ) (hf : fit p q k j)
    (hb : |b - (j:ℝ)/resolution p q k| ≤ 1/(resolution p q k:ℝ)) :
    dist (b • Cutoff.normProfile (value n t)) (point n (emit n (resolution p q k) j t))
      ≤ 1/(k+1:ℝ)/2 := by
  have hm := resolution_pos p q k
  rw [emit_eq hn hm]
  exact (Radial.scale_estimate (Cutoff.normProfile_mem (value_entropic t hn) ht)
    ⟨by positivity,fit_iff.mp hf⟩ hb (angular hn hm ht)).trans (cost p q k)
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.blank_zero, ``Samples.emit_eq, ``Samples.angular, ``Samples.resolution_pos, ``Samples.fit_iff, ``Samples.cost, ``Samples.estimate] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
