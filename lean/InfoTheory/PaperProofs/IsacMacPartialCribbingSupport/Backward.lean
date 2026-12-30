import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Crib
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real


namespace Crib
variable {W V K : Type}

/-- One transition of ideal backward decoding returns the preceding common
index and the private pair in the current channel block. -/
def backward (step : ℕ → W → W × V) (seed : W) : ℕ → ℕ → W
  | _,0 => seed
  | i,k+1 => (step i (backward step seed (i+1) k)).1

theorem common_correct (step : ℕ → W → W × V) (prev : ℕ → W) (priv : ℕ → V)
    (k i : ℕ) (seed : W) (hs : seed = prev (i+k))
    (h : ∀ j, i ≤ j → j < i+k → step j (prev (j+1)) = (prev j,priv j)) :
    backward step seed i k = prev i := by
  induction k generalizing i with
  | zero => exact hs
  | succ k ih =>
    rw [backward,ih (i+1) (by rwa [show i+1+k = i+(k+1) by omega])
      (fun j hj hk => h j (by omega) (by omega)),h i le_rfl (by omega)]

theorem decoded (step : ℕ → W → W × V) (prev : ℕ → W) (priv : ℕ → V)
    (b : ℕ) (seed : W) (hs : seed = prev (b+1))
    (h : ∀ j, j ≤ b → step j (prev (j+1)) = (prev j,priv j)) (i : Fin b) :
    (backward step seed (i.val+1) (b-i.val),
      (step i.val (backward step seed (i.val+1) (b-i.val))).2) =
      (prev (i.val+1),priv i.val) := by
  rw [common_correct step prev priv _ _ seed (by rwa [show i.val+1+(b-i.val) = b+1 by omega])
    (fun j _ hj => h j (by omega)),h _ (by omega)]
end Crib
open Lean in
run_cmd do
  for n in #[``Crib.backward, ``Crib.common_correct, ``Crib.decoded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
