import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Quasi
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

structure Typical (s : Bool) extends Quasi s where
  B : ℕ → Finset ℤ
  hb : ∀ n, (B n).Nonempty
  sparse : ∀ n, Rare (A n) (err n) (fun p => label (!s) p ∉ B n)

namespace Typical
variable {s : Bool} (T : Typical s)

def exponent (n : ℕ) := log (T.B n).card / (T.law n).entropy

def loss (n : ℕ) := log 2/(T.law n).entropy + T.err n*2

theorem loss_zero : Tendsto T.loss atTop (𝓝 0) := by
  have h : Tendsto (fun n => log 2/(T.law n).entropy) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop T.grows
  have h' := h.add (T.vanishes.mul_const 2)
  rw [zero_mul,zero_add] at h'
  exact h'

theorem opposite_bound :
    ∀ᶠ n in atTop, increment (!s) (T.law n)/(T.law n).entropy ≤
      T.exponent n - 1 + T.loss n := by
  filter_upwards [T.grows.eventually (eventually_gt_atTop 0)] with n hn
  have h := upper_count (s := !s) (T.ha n) (T.hb n) (T.sparse n)
  rw [← T.toQuasi.entropy n] at h
  change increment (!s) (T.law n) ≤ _ at h
  unfold exponent loss
  rw [div_le_iff₀ hn,add_mul,sub_mul,add_mul,div_mul_cancel₀ _ hn.ne',div_mul_cancel₀ _ hn.ne']
  linarith only [h]
end Typical

open Lean in
run_cmd do
  for n in #[``Typical.exponent, ``Typical.loss, ``Typical.loss_zero, ``Typical.opposite_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
