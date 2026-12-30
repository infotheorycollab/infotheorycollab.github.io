import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Floors
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Coloring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}


/-- Restrict each coordinate of a nonuniform-alphabet code to the same
binary length. The loss is less than one bit per coordinate. -/
theorem unequal_rate (hn : 0 < n) (X : Fin n → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Fintype B] [Nonempty B]
    (f : (∀ i, X i) → B)
    (hf : ∀ i x y, f x = f y → (∀ j, G.sideInfo i j → x j = y j) → x i = y i)
    {r : ℝ} (hr : 1 ≤ r) (hx : ∀ i, r ≤ log2 (Fintype.card (X i))) :
    indexCodingBroadcastRate G * (r-1) ≤ log2 (Fintype.card B) := by
  let b := ⌊r⌋₊
  have hb : 0 < b := Nat.floor_pos.mpr hr
  have hcard (i : Fin n) : Fintype.card (Word b) ≤ Fintype.card (X i) := by
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    by_contra! h
    have hp : 0 < (↑(Fintype.card (X i)):ℝ) := by exact_mod_cast Fintype.card_pos
    have hs := bits_strict hp (show (Fintype.card (X i):ℝ) < 2^b by exact_mod_cast h)
    rw [log2_two_pow] at hs
    exact (not_lt_of_ge ((Nat.floor_le (by linarith : 0 ≤ r)).trans (hx i))) hs
  let e (i : Fin n) := (Function.Embedding.nonempty_of_card_le (hcard i)).some
  let F (x : TupleOf n b) := f (fun i => e i (x i))
  have hF : Separates G F := by
    intro i x y he hxy
    exact (e i).injective (hf i (fun j => e j (x j)) (fun j => e j (y j)) he
      (fun j hj => congrArg (e j) (hxy j hj)))
  have hu := (le_div_iff₀ (by positivity : 0 < (b:ℝ))).mp (hF.rate hb)
  exact (mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one r] : r-1 ≤ (b:ℝ))
    (zero_le_one.trans (one_le_beta G hn))).trans hu

open Lean in
run_cmd do
  for n in #[``unequal_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
