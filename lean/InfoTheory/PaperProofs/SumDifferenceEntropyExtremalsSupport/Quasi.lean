import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Counting
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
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

theorem increment_top (s : Bool) {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    increment s P ≤ P.entropy := by
  cases s
  · change minus P ≤ P.entropy
    unfold minus
    linarith [entropy_conv_le_add _ _ hp (reflect_finite hp),reflect_entropy P]
  exact plus_le hp

structure Quasi (s : Bool) where
  A : ℕ → Finset ℤ
  ha : ∀ n, (A n).Nonempty
  large : Tendsto (fun n => ((A n).card : ℝ)) atTop atTop
  err : ℕ → ℝ
  vanishes : Tendsto err atTop (𝓝 0)
  unique : ∀ n, Rare (A n) (err n) (ambiguous (A n) s)

namespace Quasi
variable {s : Bool} (T : Quasi s)

def law (n : ℕ) := flat (T.A n) (T.ha n)

theorem entropy (n : ℕ) : (T.law n).entropy = log (T.A n).card := flat_entropy (T.ha n)

theorem grows : Tendsto (fun n => (T.law n).entropy) atTop atTop := by
  simp_rw [T.entropy]
  exact tendsto_log_atTop.comp T.large

theorem scale : Tendsto (fun n => increment s (T.law n)/(T.law n).entropy) atTop (𝓝 1) := by
  have h₀ := T.grows.eventually (eventually_gt_atTop 0)
  have h₁ : Tendsto (fun n => log 2 / (T.law n).entropy) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop T.grows
  have h₂ : Tendsto (fun n => 1 - log 2/(T.law n).entropy - T.err n*2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h₁ |>.sub (T.vanishes.mul_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_
  · filter_upwards [h₀] with n hn
    rw [le_div_iff₀ hn,sub_mul,sub_mul,div_mul_cancel₀ _ hn.ne']
    have he := lower_count (T.ha n) (T.unique n)
    rw [← T.entropy n] at he
    unfold law at *
    linarith only [he]
  filter_upwards [h₀] with n hn
  rw [div_le_iff₀ hn,one_mul]
  exact increment_top _ ((T.law n).hasFiniteEntropy_of_finite_support (flat_finite (T.ha n)))
end Quasi

open Lean in
run_cmd do
  for n in #[``increment_top, ``Quasi.law, ``Quasi.entropy, ``Quasi.grows, ``Quasi.scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
