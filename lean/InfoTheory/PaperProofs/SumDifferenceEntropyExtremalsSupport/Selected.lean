import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Picks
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

def ShortSequence (T : Quasi s) : Prop :=
  Tendsto (fun k => T.err k * log (T.A k).card) atTop (𝓝 0) ∧
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ k, ∀ z ∈ T.A k,
      0 ≤ z ∧ (z:ℝ) ≤ exp (log (T.A k).card * (2+d k))

namespace Picks
variable (X : Picks s V W)

theorem Npos (k : ℕ) : 0 < X.N k := Nat.zero_lt_of_lt (X.grows k)
theorem logpos (k : ℕ) : 0 < log (X.N k) := (tol_pos k).trans (X.big k)
theorem large : Tendsto (fun k => (X.N k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => (X.grows k).le) tendsto_id)

def run : Typical s where
  A k := (X.sets k).A
  ha k := Finset.card_pos.mp (by rw [(X.sets k).size]; exact X.Npos k)
  large := by simp only [Witness.size]; exact X.large
  err k := tol k / log (X.N k)
  vanishes := tol_zero.div_atTop (tendsto_log_atTop.comp X.large)
  unique k := (X.sets k).unique
  B k := (X.sets k).B
  hb k := (X.sets k).nonempty (X.Npos k) (X.logpos k) (X.big k)
  sparse k := (X.sets k).typical

theorem inside : X.run.inside := fun k => (X.sets k).inside

theorem short : ShortSequence X.run.toQuasi := by
  constructor
  · have he : (fun k => X.run.err k * log (X.run.A k).card) = tol := by
      funext k
      change tol k / log (X.N k) * log (X.sets k).A.card = _
      rw [Witness.size,div_mul_cancel₀ _ (X.logpos k).ne']
    rw [he]
    exact tol_zero
  refine ⟨tol,tol_zero,?_⟩
  intro k z hz
  change 0 ≤ z ∧ (z:ℝ) ≤ exp (log (X.sets k).A.card * (2+tol k))
  rw [Witness.size]
  exact (X.sets k).interval z hz
end Picks

open Lean in
run_cmd do
  for n in #[``ShortSequence, ``Picks.Npos, ``Picks.logpos, ``Picks.large, ``Picks.run, ``Picks.inside, ``Picks.short] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
