import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Transfer
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LimitLaws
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

/-- Entropy data needed from the positive-sign affine slices. -/
structure Diffuse where
  P : ℕ → GroupPMF ℤ
  finite : ∀ n, (P n).HasFiniteSupport
  entropy : Tendsto (fun n => (P n).entropy) atTop atTop
  high : Tendsto (fun n => plus (P n)/(P n).entropy) atTop (𝓝 1)
  low : Tendsto (fun n => minus (P n)/(P n).entropy) atTop (𝓝 (1/cmax ℤ))
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, (P n).pmf x ≤ ε

theorem lower_of_diffuse (D : Diffuse) {f : ℤ →+ G} (hf : Function.Injective f)
    (q : Weight) (hq : 0 < q.val) (hq' : q.val < 1)
    {u : ℝ} (hu : u ∈ upperBounds (spectrum G q)) : 1/(1-q.val*K ℤ) ≤ u := by
  have h (n : ℕ) : ∃ a, (D.P n).pmf a = 0 := by
    obtain ⟨a,ha⟩ := (show (D.P n).support.Finite from D.finite n).exists_notMem
    exact ⟨a,(D.P n).pmf_eq_zero_of_not_mem_support ha⟩
  choose a ha using h
  let R := fun n => (shift (a n) (D.P n)).map f
  have he (n : ℕ) := embed_shift hf (D.P n) (a n)
  apply spectrum_le q hq hq' (R := R) _ _ _ _ _ _ hu
  · intro n
    exact embed_finite hf (shift_finite _ ((D.P n).hasFiniteEntropy_of_finite_support (D.finite n)))
  · intro n
    change ((shift (a n) (D.P n)).map f).pmf 0 = 0
    rw [← map_zero f,embed_at hf]
    simp [shift,ha]
  · exact D.entropy.congr' (Eventually.of_forall fun n => (he n).1.symm)
  · exact D.high.congr' (Eventually.of_forall fun n => congrArg₂ (· / ·)
      (he n).2.1.symm (he n).1.symm)
  · exact D.low.congr' (Eventually.of_forall fun n => congrArg₂ (· / ·)
      (he n).2.2.symm (he n).1.symm)
  filter_upwards [D.small ((1-q.val)/q.val) (div_pos (sub_pos.mpr hq') hq)] with n hn
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨z,rfl⟩ := hx
    unfold R
    rw [embed_at hf,mul_comm]
    exact (le_div_iff₀ hq).mp (hn (z+a n))
  unfold R
  rw [embed_off _ hx,mul_zero]
  exact sub_nonneg.mpr hq'.le

open Lean in
run_cmd do
  for n in #[``lower_of_diffuse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
