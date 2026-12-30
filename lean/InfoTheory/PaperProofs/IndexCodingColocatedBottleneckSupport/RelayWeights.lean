import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

open Chain Fragment
variable (w : Label n → ℕ)

/-- A common denominator for the original entries suffices for every
fragment weight. Minimality of the denominator is unnecessary. -/
theorem clearWeights {g : Space n} (hp : IsPolymatroid n g) {d : ℕ} (hd : 0 < d)
    (hc : ∀ A, ∃ a : ℤ, (a:ℝ) = d * g A) :
    ∃ w : Label n → ℕ, ∀ l, (w l:ℝ) = d * weight (g + modular n) l ∧ 0 < w l := by
  have one (A : Finset (Fin n)) : ∃ a : ℤ, (a:ℝ) = d * (g + modular n) A := by
    obtain ⟨a,ha⟩ := hc A
    exact ⟨a + d * (A.card:ℤ),by simp [ha,modular,mul_add]⟩
  have diff (A B : Finset (Fin n)) :
      ∃ a : ℤ, (a:ℝ) = d * ((g + modular n) A - (g + modular n) B) := by
    obtain ⟨a,ha⟩ := one A
    obtain ⟨b,hb⟩ := one B
    exact ⟨a-b,by rw [Int.cast_sub,ha,hb,mul_sub]⟩
  have hh (l : Label n) : ∃ a : ℤ, (a:ℝ) = d * weight (g + modular n) l := by
    rcases l with A | (i|A|p|p|p)
    · exact one A.val
    · exact one {i}
    · exact diff univ A.val.val
    · exact one p.val.1.val
    · exact diff univ p.val.1.val
    exact diff (insert p.val.2 p.val.1.val) {p.val.2}
  choose a ha using hh
  refine ⟨fun l => (a l).toNat, fun l => ?_⟩
  have ht : (0:ℝ) < a l := (ha l).symm ▸
    mul_pos (Nat.cast_pos.mpr hd) (zero_lt_one.trans_le (shift_weights hp l))
  have hi : 0 < a l := by exact_mod_cast ht
  exact ⟨by rw [← ha l]; exact_mod_cast Int.toNat_of_nonneg hi.le,by
    have ht : (0:ℤ) < ((a l).toNat:ℤ) := by rw [Int.toNat_of_nonneg hi.le]; exact hi
    exact_mod_cast ht⟩

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.clearWeights] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
