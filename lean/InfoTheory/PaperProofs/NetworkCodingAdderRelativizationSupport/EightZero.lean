import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightCode
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Select
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Flip
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

variable {L n : ℕ} {c : ℝ}

theorem coordinated_zero (hm : n^2 ≤ 2^t) (hc : L ≤ messages t c)
    (f : Fin M → Bits t) (g : Fin M × Fin M → Bits t) (S : Finset (Fin M × (Fin M × Fin M)))
    (hs : Resolves f g S) (b : Fin n ↪ Fin M)
    (a : (Fin n × Fin n) × Fin L ↪ Fin M × Fin M)
    (j : Fin n × Fin n → Fin n → Fin L) (h : ∀ i k, (b k,a (i,j i k)) ∈ S) :
    ∃ e : Encoder (coordinated true) n (bandwidth t c), (eight true).prescribed e t ∧
      Decodes e univ := by
  let idx := fun x : Msg 3 n => j (leftPair x) (x 2)
  let J := fun x => (idx x).val
  let X := fun x => g (a (leftPair x,idx x))
  let Y := fun x : Msg 3 n => f (b (x 2))
  let Z := fun x => splitSum (X x) (Y x)
  have hx : ∀ x y, leftPair x = leftPair y → J x = J y → X x = X y := by
    intro x y hl he
    exact congrArg (fun p => g (a p)) (Prod.ext hl (Fin.ext he))
  obtain ⟨e,he⟩ := eight_code J X Y Z hm (fun x => (idx x).isLt.trans_le hc)
    (on := true) (by simp) hx (fun _ _ hh => congrArg (fun z => f (b z)) hh)
    (fun _ _ h₁ h₂ => congrArg₂ splitSum h₁ h₂)
  refine ⟨e,he.adder,he.delivers (eight_demand true) ?_⟩
  intro x _ y _ heq
  have hy := split_iff.mp heq
  rw [add_commute,add_commute (X y)] at hy
  have hp := hs _ (h (leftPair x) (x 2)) _ (h (leftPair y) (y 2)) hy
  apply (tuple n).injective
  have hpair := congrArg Prod.fst (a.injective (congrArg Prod.snd hp))
  exact Prod.ext hpair
    (b.injective (congrArg Prod.fst hp))

theorem half_count {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (S : Finset (β × α))
    (he : ((Fintype.card (β × α) - S.card : ℕ) : ℝ) ≤ (Fintype.card (β × α) : ℝ)*(1/4)) :
    Fintype.card β ≤ 2*(denseRows S (1/2)).card := by
  apply half_rows
  rw [card_compl]
  exact he

theorem dense_zero (hm : n^2 ≤ 2^t) (hc : L ≤ messages t c) (hp : 0 < M)
    (hn : 2*n ≤ M) (hl : n^2*L ≤ M^2) (hu : (n:ℝ)^3*(1/2)^L < 1)
    {f : Fin M → Bits t} {g : Fin M × Fin M → Bits t} {S : Finset (Fin M × (Fin M × Fin M))}
    (hs : Resolves f g S) (he : ((Fintype.card (Fin M × (Fin M × Fin M)) - S.card : ℕ) : ℝ) ≤ Fintype.card (Fin M × (Fin M × Fin M))*(1/4:ℝ)) :
    ∃ e : Encoder (coordinated true) n (bandwidth t c), (eight true).prescribed e t ∧
      Decodes e univ := by
  letI : NeZero M := ⟨hp.ne'⟩
  have hd := half_count S he
  rw [Fintype.card_fin] at hd
  obtain ⟨b,a,j,h⟩ := select_rows S (Fin n × Fin n) (Fin n) (L := L)
    (by simpa [pow_two] using hl) (q := 1/2) (by norm_num) (by norm_num)
    (by rw [Fintype.card_fin];omega) (by simpa [pow_succ] using hu)
  exact coordinated_zero hm hc f g S hs b a j h

open Lean in
run_cmd do
  for n in #[``coordinated_zero, ``half_count, ``dense_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
