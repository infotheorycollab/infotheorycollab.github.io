import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Selected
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
variable {s : Bool} {V W : ℕ → ℝ}

theorem squeeze_rate {f : ℕ → ℝ} {v : ℝ} (h : 1+v ≤ liminf f atTop)
    (hl : ∀ k, 0 ≤ f k) (hu : ∀ k, f k ≤ 1+(v+tol k)) :
    Tendsto f atTop (𝓝 (1+v)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact eventually_lt_of_lt_liminf (hb.trans_le h) ⟨0,eventually_map.mpr (Eventually.of_forall hl)⟩
  intro b hb
  filter_upwards [tol_zero.eventually (gt_mem_nhds (sub_pos.mpr hb))] with k hk
  exact (hu k).trans_lt (by linarith)

namespace Picks
variable (X : Picks s V W)

theorem law_entropy (k : ℕ) : (X.run.law k).entropy = log (X.N k) := by
  rw [Quasi.entropy]
  change log (X.sets k).A.card = _
  rw [Witness.size]

theorem exponent_limit {v : ℝ} (hv : ∀ k, V k = v + tol k) (he : v = opposite s) :
    Tendsto X.run.exponent atTop (𝓝 (1+v)) := by
  apply squeeze_rate (by rw [he]; exact X.run.converse X.inside)
  · intro k
    exact div_nonneg (log_nonneg (by exact_mod_cast (X.run.hb k).card_pos))
      (GroupPMF.entropy_nonneg _)
  intro k
  rw [Typical.exponent,X.law_entropy,div_le_iff₀ (X.logpos k),mul_comm,← hv]
  exact (log_le_iff_le_exp (by exact_mod_cast (X.run.hb k).card_pos)).mpr (X.sets k).small

theorem full_limit {w : ℝ} (hw : ∀ k, W k = w + tol k) (he : w = fullExponent s) :
    Tendsto X.run.toQuasi.sizeRate atTop (𝓝 (1+w)) := by
  have ha (k) : (X.run.toQuasi.allLabels k).Nonempty :=
    ((X.run.ha k).product (X.run.ha k)).image _
  apply squeeze_rate (by rw [he]; exact X.run.toQuasi.full_converse)
  · intro k
    exact div_nonneg (log_nonneg (by exact_mod_cast (ha k).card_pos))
      (GroupPMF.entropy_nonneg _)
  intro k
  rw [Quasi.sizeRate,X.law_entropy,div_le_iff₀ (X.logpos k),mul_comm,← hw]
  exact (log_le_iff_le_exp (by exact_mod_cast (ha k).card_pos)).mpr (X.sets k).full
end Picks

open Lean in
run_cmd do
  for n in #[``squeeze_rate, ``Picks.law_entropy, ``Picks.exponent_limit, ``Picks.full_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
