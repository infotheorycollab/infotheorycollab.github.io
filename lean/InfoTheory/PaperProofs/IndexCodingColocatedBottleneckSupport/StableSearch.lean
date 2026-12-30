import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StableWitness
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

open Filter
abbrev Query := Digraph × ℕ × ℕ

def rate (g : Digraph) := indexCodingBroadcastRate (inst g)
def good (x : Query) (w : Witness) :=
  valid (x.1,w) ∧ 2^(count x.1*time (x.1,w)*(x.2.2+1)) <
    2^(x.2.1*time (x.1,w))*size (x.1,w)^(x.2.2+1)

theorem compare {n t m p q : ℕ} (ht : 0 < t) (hm : 0 < m) (hq : 0 < q) :
    2^(n*t*q) < 2^(p*t)*m^q ↔ (n:ℝ) - log2 m/t < (p:ℝ)/q := by
  have hx : 0 < (2:ℝ)^(n*t*q) := by positivity
  have hy : 0 < (2:ℝ)^(p*t)*(m:ℝ)^q := by positivity
  have he : (2:ℝ)^(n*t*q) < (2:ℝ)^(p*t)*(m:ℝ)^q ↔
      log2 ((2:ℝ)^(n*t*q)) < log2 ((2:ℝ)^(p*t)*(m:ℝ)^q) :=
    ⟨bits_strict hx,fun h => lt_of_not_ge fun hc => h.not_ge (log2_le_log2 hy hc)⟩
  rw [bits_mul (by positivity) (by positivity),log2_two_pow,log2_two_pow,bits_power] at he
  simp only [Nat.cast_mul] at he
  have hc : 2^(n*t*q) < 2^(p*t)*m^q ↔ (2:ℝ)^(n*t*q) < (2:ℝ)^(p*t)*(m:ℝ)^q := by norm_cast
  rw [hc,he,show (n:ℝ) - log2 m/t = ((n:ℝ)*t-log2 m)/t by rw [sub_div,mul_div_cancel_right₀ _ (by positivity : (t:ℝ) ≠ 0)],
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem trial_iff (g : Digraph) (p q : ℕ) :
    (∃ w, good (g,p,q) w) ↔ rate g < (p:ℝ)/(q+1:ℝ) := by
  have hq := Nat.succ_pos q
  constructor
  · rintro ⟨w,hv,hr⟩
    have ht : 0 < time (g,w) := Nat.succ_pos _
    have hm : 0 < size (g,w) := Nat.succ_pos _
    have he := (compare (n := count g) (p := p) ht hm hq).mp hr
    rw [Nat.cast_succ] at he
    have hl := log2_le_log2 (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (sound (g,w) hv))
    exact lt_of_le_of_lt (finite_upper (inst g) ht)
      (lt_of_le_of_lt (sub_le_sub_left (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)) _) he)
  intro hr
  have hh := (savings_limit (inst g)).eventually
    (lt_mem_nhds (show (count g:ℝ) - (p:ℝ)/(q+1:ℝ) < (count g:ℝ) - rate g by linarith))
  obtain ⟨t,ht,h⟩ := ((eventually_gt_atTop 0).and hh).exists
  obtain ⟨w,hv,he,hm⟩ := complete g t ht
  refine ⟨w,hv,?_⟩
  change 2^(count g*time (g,w)*(q+1)) < 2^(p*time (g,w))*size (g,w)^(q+1)
  rw [he,hm,compare ht (independence_pos _ _) hq,Nat.cast_succ]
  exact sub_lt_comm.mp h

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.compare, ``UpperCut.trial_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
