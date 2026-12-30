import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SpineCycle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

variable {S : Finset (Vertex n g)} {x : Vertex n g}

theorem next_peak (hs : Two G S) (hx : x ∈ S) (hm : ∀ y ∈ S, depth y ≤ depth x) :
    ∃ y ∈ S, depth x = depth y + 1 := by
  obtain ⟨i,hi⟩ := peak hs hx hm
  have hp : 0 < depth x := by rw [hi]; exact lt_trans (Nat.succ_pos _) (tap_large g i)
  obtain ⟨y,hy,z,hz,hne,h,k⟩ := hs x hx
  have he (w) (hw : w ∈ S) (h : Near G x w) : Step x w ∨ Jump G w x := by
    rcases h with (ht|hj)|(ht|hj)
    · exact .inl ht
    · exact (hp.ne' hj.1).elim
    · have h₁ := hm w hw
      have h₂ := ht.2
      omega
    exact .inr hj
  rcases he y hy h with ha|ha
  · exact ⟨y,hy,ha.2⟩
  rcases he z hz k with hb|hb
  · exact ⟨z,hz,hb.2⟩
  exact (hne (jump_in ha hb)).elim

theorem girth (hs : Two G S) (hne : S.Nonempty) : g ≤ S.card := by
  obtain ⟨x,hx,hm⟩ := exists_max_image S depth hne
  obtain ⟨i,hi⟩ := peak hs hx hm
  have ht := tap_large g i
  have hl (r : ℕ) (hr : r < g) : ∃ y ∈ S, depth y + r = depth x := by
    induction r with
    | zero => exact ⟨x,hx,rfl⟩
    | succ r ih =>
      obtain ⟨y,hy,he⟩ := ih (by omega)
      by_cases h : r = 0
      · obtain ⟨z,hz,hd⟩ := next_peak hs hx hm
        exact ⟨z,hz,by omega⟩
      have hn (z) (_ : z ∈ S) (hj : Jump G z y) : False := by
        have hu := hj.2.1
        have hj' : (label z).val < i := by
          by_contra! hg
          rcases eq_or_lt_of_le hg with e|e
          · rw [← e] at hu; omega
          have := spaced (g:=g) e
          omega
        have := spaced (g:=g) hj'
        omega
      obtain ⟨z,hz,hd⟩ := descend hs hy (by omega) hn
      exact ⟨z,hz,by omega⟩
  choose f hf he using hl
  let F : Fin g → S := fun i => ⟨f i i.isLt,hf i i.isLt⟩
  have hin : Function.Injective F := by
    intro a b hab
    have e : f a a.isLt = f b b.isLt := congrArg Subtype.val hab
    have ha := he a a.isLt
    rw [e] at ha
    have hb := he b b.isLt
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective F hin

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.next_peak, ``Sparse.girth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
