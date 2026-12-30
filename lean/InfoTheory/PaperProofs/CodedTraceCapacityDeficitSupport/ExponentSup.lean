import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.PositiveExponent

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

theorem positive_exponent_sup {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (W : DMC X Y) {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : W.capacity / m < R) :
    ∃ P : ProbDist X, W.mutualInfo P = W.capacity ∧
      (∀ x y, 0 < W.trans x y → 0 < (W.joint P).snd.pmf y) ∧
      0 < sSup {E : ℝ | ∃ α : ℝ, 1 < α ∧
        E = (α-1)/α * (R - renyiMaximum W (W.joint P).snd α / m)} := by
  obtain ⟨P,hP,hs,α,ha,hE⟩ := positive_exponent W hm hR
  refine ⟨P,hP,hs,hE.trans_le (le_csSup ?_ ⟨α,ha,rfl⟩)⟩
  refine ⟨R,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  have hb' : 0 < b := by linarith
  have hr : 0 ≤ R := (div_nonneg (Known.capacity_nonneg W) (Nat.cast_nonneg m)).trans hR.le
  have hl : 0 ≤ renyiMaximum W (W.joint P).snd b / m :=
    div_nonneg (renyiMaximum_nonneg W _ hb hs) (Nat.cast_nonneg m)
  refine (mul_le_mul_of_nonneg_left (sub_le_self R hl)
    (div_nonneg (sub_nonneg.mpr hb.le) hb'.le)).trans ?_
  exact mul_le_of_le_one_left hr ((div_le_one hb').mpr (by linarith))

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  let axs ← collectAxioms ``positive_exponent_sup
  let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "Nonstandard axioms in exponent supremum: {extra}"
