import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Design
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PaddedMean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Block Decode Dialogue Bridge
open scoped Classical
variable {A B D E X Y G H O U V J K M N : Type} {m t b n : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype M] [Fintype N]

namespace Sensing
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)
  (F : Stream M U J b) (L : Stream N V K b)
  (C : Channel A B X Y G H O D E)
  (a : A) (c : B) (d : G × H) (o : O)
  (z : Logbook M N A B X Y G H n)
  (x : Record M A n) (y : Record N B n)

variable [NeZero m] [NeZero n] [Nonempty M] [Nonempty N] [Nonempty O]

theorem second_bound (R : ℕ) (hr : R*m ≤ n) (hb : b+t ≤ R)
    (d₀ : D) (e₀ : E) (H₀ : ℝ) (hh : 0 ≤ H₀)
    (hD : ∀ x y z, |C.e x y z| ≤ H₀) :
    loss2 ((S.design T F L C a c d n).serialized z C) C
      (S.estimateY T c d L.fresh F.seed b e₀) ≤
    overhead b m n H₀ (S.budget T F L C a c R n) (S.secondLoss C.a C.b C.e) := by
  let P := S.design T F L C a c d n
  let u := fun (i : Fin n) (x : Record M A n) (y : Record N B n) =>
    C.e (y.1 i) (x.1 i) (S.estimateY T c d L.fresh F.seed b e₀ i (P.active z C.a C.b x y) y)
  let f := fun (α : Fin m → A) (β : Fin m → B) (i : Fin m) =>
    C.e (β i) (α i) (S.bHat β (S.left α β) i)
  let v := fun (r : Fin b) (i : Fin m) (x : Record M A n) (y : Record N B n) =>
    f (view a x.1 r) (view c y.1 r) i
  have hm : b*m ≤ n := (Nat.mul_le_mul_right m (show b ≤ R by omega)).trans hr
  have hu : ∀ i x y, u i x y ≤ H₀ := fun i x y => (abs_le.mp (hD _ _ _)).2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  refine padded_mean (inputs M n C.a) (inputs N n C.b) hm u v H₀
    (fun x y => S.total T F L C a c x y R) (S.secondLoss C.a C.b C.e * m) hu ?_ ?_
  · intro r i x y
    refine local_gap _ _ _ _ _ ?_ (hu _ _ _) (abs_le.mp (hD _ _ _)).1 hh
      (S.heard_cost T F L C a c x y R)
    intro good
    have he := (S.estimates_good T F L C a c d z x y R hr hb d₀ e₀ hm r i good).2
    dsimp only [u,P,v,f]
    rw [he,← view_at a x.1 hm r i,← view_at c y.1 hm r i]
  · intro r
    have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [secondLoss,div_mul_cancel₀ _ hp]
    exact block_mean M N C.a C.b hm r a c (fun α β => ∑ i, f α β i)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.second_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
