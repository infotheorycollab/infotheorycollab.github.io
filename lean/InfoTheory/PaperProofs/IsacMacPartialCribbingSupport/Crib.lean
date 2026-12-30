import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real


namespace Crib
variable {G H W V K L X Y : Type}

def track (init : W × K) (decode : ℕ → W → G → W × K) (trace : ℕ → G) : ℕ → W × K
  | 0 => init
  | r+1 => decode r (track init decode trace r).1 (trace r)

theorem track_correct (init : W × K) (decode : ℕ → W → G → W × K)
    (ideal : ℕ → W × K) (tag : ℕ → G) (h0 : ideal 0 = init)
    (r : ℕ) (good : ∀ i, i < r → decode i (ideal i).1 (tag i) = ideal (i+1))
    (trace : ℕ → G) (h : ∀ i, i < r → trace i = tag i) :
    track init decode trace r = ideal r := by
  induction r with
  | zero => exact h0.symm
  | succ r ih =>
    rw [track,ih (fun i hi => good i (by omega)) (fun i hi => h i (by omega)),h r (by omega),good r (by omega)]

theorem track_past (init : W × K) (decode : ℕ → W → G → W × K)
    (r : ℕ) (trace trace' : ℕ → G) (h : ∀ i, i < r → trace i = trace' i) :
    track init decode trace r = track init decode trace' r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [track,track,ih (fun i hi => h i (by omega)),h r (by omega)]

theorem forward {n : ℕ} (f : ℕ → (ℕ → H) → X) (g : ℕ → (ℕ → G) → Y)
    (u : X → G) (v : Y → H) (x : ℕ → X) (y : ℕ → Y)
    (a : ℕ → X) (b : ℕ → Y)
    (rx : ∀ i, i < n → x i = f i (v ∘ y)) (ry : ∀ i, i < n → y i = g i (u ∘ x))
    (ha : ∀ i, i < n → ∀ t, (∀ j, j < i → t j = v (b j)) → f i t = a i)
    (hb : ∀ i, i < n → ∀ t, (∀ j, j < i → t j = u (a j)) → g i t = b i) :
    ∀ i, i < n → x i = a i ∧ y i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    exact ⟨(rx i hi).trans (ha i hi _ fun j hj => congrArg v (ih j hj (hj.trans hi)).2),
      (ry i hi).trans (hb i hi _ fun j hj => congrArg u (ih j hj (hj.trans hi)).1)⟩
end Crib
open Lean in
run_cmd do
  for n in #[``Crib.track, ``Crib.track_correct, ``Crib.track_past, ``Crib.forward] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
