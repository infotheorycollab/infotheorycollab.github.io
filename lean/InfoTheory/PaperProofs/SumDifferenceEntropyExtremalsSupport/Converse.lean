import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Typical
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Infimum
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

theorem opposite_le {P : GroupPMF ℤ} (hp : P.HasFiniteEntropy) (s : Bool) :
    opposite s * increment s P ≤ increment (!s) P := by
  cases s
  · exact min_le hp
  exact inverse_max_le hp

namespace Typical
variable {s : Bool} (T : Typical s)

def inside : Prop := ∀ n, T.B n ⊆ ((T.A n) ×ˢ (T.A n)).image (label (!s))

theorem bounded (hi : T.inside) : ∀ᶠ n in atTop, T.exponent n ≤ 2 := by
  filter_upwards [T.grows.eventually (eventually_gt_atTop 0)] with n hn
  have h₁ := (Finset.card_le_card (hi n)).trans Finset.card_image_le
  have h₂ := log_le_log (show 0 < ((T.B n).card:ℝ) by exact_mod_cast (T.hb n).card_pos)
    (Nat.cast_le.mpr h₁)
  rw [pair_log (T.ha n)] at h₂
  unfold exponent
  rw [div_le_iff₀ hn,T.toQuasi.entropy]
  exact h₂

theorem converse (hi : T.inside) :
    1 + opposite s ≤ liminf T.exponent atTop := by
  have hf := (T.scale.const_mul (opposite s)).const_add (1:ℝ) |>.sub T.loss_zero
  rw [mul_one,sub_zero] at hf
  apply le_of_forall_lt
  intro r hr
  obtain ⟨t,hrt,ht⟩ := exists_between hr
  refine hrt.trans_le ?_
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ (T.bounded hi))
  filter_upwards [hf.eventually (lt_mem_nhds ht), T.opposite_bound,
    T.grows.eventually (eventually_gt_atTop 0)] with n hl hu hn
  have hp := (T.law n).hasFiniteEntropy_of_finite_support (flat_finite (T.ha n))
  have hc := div_le_div_of_nonneg_right (opposite_le hp s) hn.le
  rw [mul_div_assoc] at hc
  change t < 1 + opposite s * (increment s (T.law n) / (T.law n).entropy) - T.loss n at hl
  linarith only [hc,hl,hu]
end Typical

open Lean in
run_cmd do
  for n in #[``opposite_le, ``Typical.inside, ``Typical.bounded, ``Typical.converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
