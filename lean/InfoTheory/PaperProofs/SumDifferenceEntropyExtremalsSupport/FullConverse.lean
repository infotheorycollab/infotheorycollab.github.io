import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FullCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

namespace Quasi
variable {s : Bool} (T : Quasi s)

def allLabels (n : ℕ) := ((T.A n) ×ˢ (T.A n)).image (label (!s))

def sizeRate (n : ℕ) := log (T.allLabels n).card / (T.law n).entropy

theorem rate_bdd : ∀ᶠ n in atTop, T.sizeRate n ≤ 2 := by
  filter_upwards [T.grows.eventually (eventually_gt_atTop 0)] with n hn
  have hb : (T.allLabels n).Nonempty := ((T.ha n).product (T.ha n)).image _
  have h₁ : (T.allLabels n).card ≤ ((T.A n) ×ˢ (T.A n)).card := Finset.card_image_le
  have h₂ := log_le_log (show 0 < ((T.allLabels n).card:ℝ) by exact_mod_cast hb.card_pos)
    (Nat.cast_le.mpr h₁)
  rw [pair_log (T.ha n)] at h₂
  unfold sizeRate
  rw [div_le_iff₀ hn,T.entropy]
  exact h₂

theorem full_converse : 1 + fullExponent s ≤ liminf T.sizeRate atTop := by
  have hf := (T.scale.const_mul (fullExponent s)).const_add (1:ℝ)
  rw [mul_one] at hf
  apply le_of_forall_lt
  intro r hr
  obtain ⟨t,hrt,ht⟩ := exists_between hr
  refine hrt.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ T.rate_bdd) ?_)
  filter_upwards [hf.eventually (lt_mem_nhds ht), T.scale.eventually (lt_mem_nhds zero_lt_one),
    T.grows.eventually (eventually_gt_atTop 0)] with n hl hu hn
  have h : 0 < increment s (T.law n) := by
    have a := (lt_div_iff₀ hn).mp hu
    simpa using a
  have hb := full_lower s (T.ha n) h
  rw [← T.entropy n] at hb
  change fullExponent s * increment s (T.law n) ≤ log (T.allLabels n).card - _ at hb
  change t < 1 + fullExponent s * (increment s (T.law n) / (T.law n).entropy) at hl
  have hh := mul_lt_mul_of_pos_right hl hn
  rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hn.ne'] at hh
  exact (le_div_iff₀ hn).mpr (by linarith only [hh,hb])
end Quasi

open Lean in
run_cmd do
  for n in #[``Quasi.allLabels, ``Quasi.sizeRate, ``Quasi.rate_bdd, ``Quasi.full_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
