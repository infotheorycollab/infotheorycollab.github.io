import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Floors
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}


open Filter

/-- The code need only embed into a stable set for arbitrarily large t. -/
theorem packed_rate {a : ℕ} {R : ℝ}
    (h : ∀ᶠ t : ℕ in atTop, msgCount t R ^ a ≤ alpha G t) :
    (a:ℝ)*R ≤ (n:ℝ) - indexCodingBroadcastRate G := by
  by_contra! hk
  have hgap := sub_pos.mpr hk
  obtain ⟨N,hN⟩ := exists_nat_gt ((a:ℝ)/((a:ℝ)*R - (n - indexCodingBroadcastRate G)))
  obtain ⟨t,ht,ha⟩ := ((eventually_gt_atTop N).and h).exists
  have h0 : 0 < t := by omega
  have ht' : (N:ℝ) < t := by exact_mod_cast ht
  have he := (div_lt_iff₀ hgap).mp (hN.trans ht')
  have hm := msg_pos t R
  have hh := log2_le_log2 (by positivity : (0:ℝ) < ((msgCount t R ^ a : ℕ):ℝ))
    (Nat.cast_le.mpr ha)
  rw [Nat.cast_pow,bits_power] at hh
  have hc := le_sub_comm.mp (finite_upper G h0)
  rw [savings,div_le_iff₀ (by positivity : 0 < (t:ℝ))] at hc
  linarith only [hc,he,hh,mul_le_mul_of_nonneg_left (msg_lower t R).le (Nat.cast_nonneg a)]

theorem nonneg_saving (G : IndexCodingInstance n) :
    0 ≤ (n:ℝ) - indexCodingBroadcastRate G := by
  have h := le_sub_comm.mp (finite_upper G (Nat.zero_lt_one))
  exact le_trans (div_nonneg (log2_nonneg_of_one_le (Nat.one_le_cast.mpr
    (show 1 ≤ alpha G 1 from independence_pos G _))) (by positivity)) h

open Lean in
run_cmd do
  for n in #[``packed_rate, ``nonneg_saving] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
