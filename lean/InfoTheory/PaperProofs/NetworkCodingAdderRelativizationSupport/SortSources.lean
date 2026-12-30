import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SequentialHitting
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Schedule
import Mathlib.Data.Fin.Tuple.Sort
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

def reorder (σ : Equiv.Perm (Fin K)) (M : ℕ) : Msg K M ≃ Msg K M where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem sorted_sequence (N : MultiSourceDAG V K) {ε : ℝ} (hk : 0 < K) (hm : 0 < M)
    (he : 0 < ε) (hu : ε < 1) (hn : 0 < n) (hb : n ≤ seqSize K M ε)
    (G : Finset (Msg K M)) (hg : (1-ε)*(M:ℝ)^K ≤ (G.card : ℝ)) :
    ∃ w : Msg K n → Msg K M, OrderedWord N w ∧ ∀ x, w x ∈ G := by
  let σ := Tuple.sort N.src
  have hs : Monotone (N.src ∘ σ) := Tuple.monotone_sort _
  obtain ⟨a,ha,hd⟩ := sequential_hitting hk hm he hu hn hb
    (G.map (reorder σ M).toEmbedding) (by rwa [card_map])
  let w (x : Msg K n) := (reorder σ M).symm (a (reorder σ n x))
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro x y i h
    apply ha.causalPrefix (reorder σ n x) (reorder σ n y) (σ.symm i)
    intro j hj
    apply h (σ j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hs hj
  · intro x y i h
    have heq := ha.recover (reorder σ n x) (reorder σ n y) (σ.symm i) h
    change x (σ (σ.symm i)) = y (σ (σ.symm i)) at heq
    simpa using heq
  intro x
  obtain ⟨y,hy,heq⟩ := mem_map.mp (hd (reorder σ n x))
  change reorder σ M y = _ at heq
  unfold w
  rwa [← heq,Equiv.symm_apply_apply]

open Lean in
run_cmd do
  for n in #[``reorder, ``sorted_sequence] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
