import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedSmall

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


/-- Local list parameter below one, with the exact agreement threshold
no larger than the mesh threshold. -/
theorem agreement {m k J : ℕ} {b e t δ R : ℝ}
    (hm : 0 < m) (hJ : 0 < J) (hd : (J:ℝ)/m < δ)
    (hc : δ ≤ c t) (he : (k:ℝ) = e*m) (hb : b < e)
    (hr : 0 < R) (hs : R < min (c t) e - b - 2*δ) :
    lambda m k J t δ b e ∈ Ico (0:ℝ) 1 ∧
      (R/(e-b))/(1-lambda m k J t δ b e) ≤ R/(min (c t) e - b - 2*δ) := by
  have gap := lambda_gap hm hJ hd hc he hb
  have hp := (hr.trans hs).trans_le gap
  have hu := sub_pos.mp (pos_of_mul_pos_right hp (sub_pos.mpr hb).le)
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sub_pos.mpr hb).le (Nat.cast_nonneg _)),hu⟩,?_⟩
  rw [div_div]
  exact div_le_div_of_nonneg_left hr.le (hr.trans hs) gap


open Lean in
run_cmd do
  for n in #[``agreement] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
