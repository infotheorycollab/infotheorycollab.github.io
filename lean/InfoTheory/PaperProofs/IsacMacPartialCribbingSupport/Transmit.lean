import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Receive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib
variable {A B D E X Y G H O U V J K : Type} {m t b : ℕ}

namespace Sensing
variable [Fintype A] [Fintype B]
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)
  (x : Fin b → Fin m → A) (y : Fin b → Fin m → B)
  (u : ℕ → U) (v : ℕ → V) (j : ℕ → J) (k : ℕ → K)

theorem correctX (h : Y → H) (r : ℕ) (good : ∀ i, i < r → S.bookY T x y u v k h i)
    (trace : ℕ → Fin m → H)
    (he : ∀ i, i < r → trace i = h ∘ S.idealY T x y u v k i) :
    S.transmitX T x u j (v 0) r trace = S.idealX T x y u v j r := by
  have hr (a : ℕ) (ha : a ≤ r) := S.receiveY T x y u v k h a
    (fun i hi => good i (hi.trans_le ha)) trace (fun i hi => he i (hi.trans_le ha))
  have hp := S.packed_left x y r x (fun a => (S.fromY T u (v 0) trace (a+1)).2)
    (fun _ _ => rfl) (fun a ha => by rw [hr (a+1) ha]; simp)
  simp only [transmitX,idealX,hr r le_rfl,hp]

theorem correctY (g : X → G) (r : ℕ) (good : ∀ i, i < r → S.bookX T x y u v j g i)
    (trace : ℕ → Fin m → G)
    (he : ∀ i, i < r → trace i = g ∘ S.idealX T x y u v j i) :
    S.transmitY T y v k (u 0) r trace = S.idealY T x y u v k r := by
  have hr (a : ℕ) (ha : a ≤ r) := S.receiveX T x y u v j g a
    (fun i hi => good i (hi.trans_le ha)) trace (fun i hi => he i (hi.trans_le ha))
  have hp := S.packed_right x y r y (fun a => (S.fromX T v (u 0) trace (a+1)).2)
    (fun _ _ => rfl) (fun a ha => by rw [hr (a+1) ha]; simp)
  simp only [transmitY,idealY,hr r le_rfl,hp]
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.correctX, ``Sensing.correctY] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
