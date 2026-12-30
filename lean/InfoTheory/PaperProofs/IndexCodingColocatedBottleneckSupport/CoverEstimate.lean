import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Defect
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.CoverSize
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Translate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

open Filter
open scoped Topology

def factor (n : ℕ) := 2 + n * Real.log 2

theorem factor_pos (n : ℕ) : 0 < factor n := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold factor
  positivity

theorem cost_linear (n : ℕ) (ht : 0 < t) :
    2 + Real.log (((2^(n*t)):ℕ):ℝ) ≤ factor n * t := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,factor]
  linarith [show (1:ℝ) ≤ t by exact_mod_cast ht]

theorem cover_estimate (G : IndexCodingInstance n) (ht : 0 < t) :
    indexCodingBroadcastRate G ≤ deficit G t / t + log2 (factor n*t) / t := by
  have ha := independence_pos G (Word t)
  have hv := alpha_cap G t
  let m := copies (2^(n*t)) (alpha G t)
  have hm : 0 < m := copies_pos ha hv
  have h := cover_rate G ht hm (copies_work ha hv)
  apply le_trans h
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hf := factor_pos n
  have hb : (m:ℝ)*alpha G t ≤ (((2^(n*t)):ℕ):ℝ)*(factor n*t) :=
    (copies_upper ha hv).trans (mul_le_mul_of_nonneg_left (cost_linear n ht) (by positivity))
  have he := log2_le_log2 (mul_pos (Nat.cast_pos.mpr hm) (alpha_pos G t)) hb
  rw [bits_mul (by positivity) (alpha_pos G t),bits_mul (by positivity) (by positivity),
    Nat.cast_pow,Nat.cast_ofNat,log2_two_pow,Nat.cast_mul] at he
  unfold deficit
  linarith

theorem overhead_limit (n : ℕ) :
    Tendsto (fun t : ℕ => log2 (factor n*t) / t) atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℕ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (hi.const_mul (log2 (factor n))).add (hl.div_const (Real.log 2))
  rw [mul_zero,zero_div,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [bits_mul (factor_pos n) (by positivity)]
  unfold log2
  ring

open Lean in
run_cmd do
  for n in #[``factor, ``factor_pos, ``cost_linear, ``cover_estimate, ``overhead_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
