import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SpineProject
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Sparse
variable {n g : ℕ} {G : IndexCodingInstance n}

def copy (g : ℕ) {A : Type} (x : Fin n → A) : Vertex n g → A := fun z => x (label z)

theorem below (z : Vertex n g) (hz : depth z ≠ 0) : ∃ y, Step z y := by
  have hl : depth z < width g n := (finProdFinEquiv.symm z).2.isLt
  let y : Vertex n g := finProdFinEquiv (label z,⟨depth z-1,by omega⟩)
  have he : depth y = depth z - 1 := by simp [y,depth]
  exact ⟨y,by simp [y,label],by omega⟩

theorem no_loss (G : IndexCodingInstance n) (g : ℕ) (A : Type) [Fintype A] :
    independence G A ≤ independence (graph G g) A := by
  let S := maximumSet G A
  have hi : Function.Injective (copy (n:=n) (A:=A) g) := by
    intro x y he
    funext i
    simpa [copy] using congrFun he (root g i)
  have hs : Stable (graph G g) (S.image (copy g)) := by
    intro z a ha b hb h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    by_cases hz : depth z = 0
    · apply maximum_stable G A (label z) x hx y hy
      intro i hi
      have hj : Jump G z (port g (label z) i) := ⟨hz,by simp,by simpa using hi⟩
      simpa [copy] using h _ (Or.inr hj)
    obtain ⟨w,hw⟩ := below z hz
    simpa only [copy,hw.1] using h w (Or.inl hw)
  have hl := hs.bound
  rw [card_image_of_injective _ hi] at hl
  exact hl

theorem rate_shift (G : IndexCodingInstance n) (g : ℕ) :
    n ≤ n*width g n ∧ (∀ t, alpha (graph G g) t = alpha G t) ∧
    indexCodingBroadcastRate (graph G g) =
      indexCodingBroadcastRate G + (↑(n*width g n-n):ℝ) := by
  have hn : n ≤ n*width g n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have ha (t) : alpha (graph G g) t = alpha G t :=
    le_antisymm (no_gain G g _) (no_loss G g _)
  have he : savings (graph G g) = savings G := by funext t; simp [savings,ha]
  refine ⟨hn,ha,?_⟩
  rw [(confusion_rate (graph G g)).1,(confusion_rate G).1,he,Nat.cast_sub hn]
  ring

end Sparse

open Lean in
run_cmd do
  for n in #[``Sparse.copy, ``Sparse.below, ``Sparse.no_loss, ``Sparse.rate_shift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
