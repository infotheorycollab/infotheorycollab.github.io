import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Scatter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Block
variable {b m n : ℕ}

theorem padded (h : b*m ≤ n) (u : Fin n → ℝ) (v : Fin b → Fin m → ℝ)
    (H e : ℝ) (hu : ∀ i, u i ≤ H)
    (hv : ∀ r i, u (offset h r i) ≤ v r i + e) :
    ∑ i, u i ≤ (∑ r, ∑ i, v r i) + (n - (b:ℝ)*m) * H + (b:ℝ)*m*e := by
  let f := fun w : Fin b × Fin m => offset h w.1 w.2
  have he : ∑ r, ∑ i, (H - (v r i + e)) ≤ ∑ i, (H - u i) := by
    rw [← Fintype.sum_prod_type']
    calc
      _ ≤ ∑ w : Fin b × Fin m, (H - u (f w)) :=
        sum_le_sum fun w _ => sub_le_sub_left (hv w.1 w.2) _
      _ = ∑ i ∈ univ.image f, (H - u i) := by rw [sum_image (show Function.Injective f from offset_inj h).injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => sub_nonneg.mpr (hu i))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith
end Block
open Lean in
run_cmd do
  for n in #[``Block.padded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
