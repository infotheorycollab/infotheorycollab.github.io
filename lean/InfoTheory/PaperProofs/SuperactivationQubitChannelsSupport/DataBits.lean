import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.CutValue
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {F G : Type} [Fintype F] [Fintype G]
variable {l n : ℕ} (f : F ↪ Word l) (g : G ↪ Word l)

lemma bits_embed {U : Type} [Fintype U] (h : Fintype.card U ≤ 2^l) :
    Nonempty (U ↪ Word l) := Function.Embedding.nonempty_of_card_le
  (by simpa [Word,Bit,Fintype.card_fun] using h)

def splitAt (h : n = 2*l) (i : Fin n) : Fin l := ⟨i.val / 2, by omega⟩

def dataWord (h : n = 2*l) (f : F ↪ Word l) (g : G ↪ Word l)
    (p : F × G) : Word n := fun i =>
  if oddCut _ i then f p.1 (splitAt h i) else g p.2 (splitAt h i)

variable {m : ℕ} (hm : m+1 = 2*l)

lemma data_odd (p q : F × G) :
    selectData (dataWord hm f g) (oddCut _) p = selectData (dataWord hm f g) (oddCut _) q ↔
      p.1 = q.1 := by
  rw [selectData_eq]
  constructor
  · intro he
    apply f.injective
    funext j
    let i : Fin (m+1) := ⟨2*j.val,by omega⟩
    have hi : oddCut _ i = true := by simp [oddCut,i]
    have hj : splitAt hm i = j := Fin.ext (by simp [splitAt,i])
    simpa only [dataWord,hi,ite_true,hj] using he i hi
  intro he i hi
  simp only [dataWord,hi,ite_true,he]

lemma data_even (p q : F × G) :
    selectData (dataWord hm f g) (revCut (oddCut _)) p =
      selectData (dataWord hm f g) (revCut (oddCut _)) q ↔ p.2 = q.2 := by
  rw [selectData_eq]
  constructor
  · intro he
    apply g.injective
    funext j
    let i : Fin (m+1) := ⟨2*j.val+1,by omega⟩
    have hi : oddCut _ i = false := by simp [oddCut,i]
    have hj : splitAt hm i = j := Fin.ext (by simp only [splitAt,i]; omega)
    simpa [dataWord,hi,hj] using he i (by simp [revCut,hi])
  intro he i hi
  simp only [revCut,Bool.not_eq_true'] at hi
  simp [dataWord,hi,he]

lemma data_inj : Function.Injective (dataWord hm f g) := by
  intro p q he
  apply Prod.ext
  · apply (data_odd f g hm p q).mp; rw [selectData_eq]; simp [he]
  apply (data_even f g hm p q).mp; rw [selectData_eq]; simp [he]


open Lean in
run_cmd do
  for n in #[``bits_embed, ``splitAt, ``dataWord, ``data_odd, ``data_even, ``data_inj] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
