import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedCover
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbeddingLower
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

open Fragment Chain
variable (w : Label n → ℕ)


def signals : Signals n (nodes w) where
  S := S w
  X l := block w (old l)

theorem obs (T : Finset (Label n)) :
    (signals w).obs T = bundle w (T.image old) := by
  ext i
  simp only [Signals.obs,signals,mem_biUnion,block,Fragment.mem_one,bundle,mem_many,mem_image]
  exact exists_congr fun l => and_congr_right fun _ => eq_comm

theorem layout {d : ℕ} {g : Space n} (hd : 0 < d)
    (hw : ∀ l, (w l:ℝ) = d * weight g l) :
    Route.Layout (graph w) (signals w) g d (sources w) := by
  have hc (l : Label n) : ((block w (old l)).card:ℝ)/d = weight g l := by
    rw [one_size]
    change (w l:ℝ) / d = _
    rw [hw,mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
  refine ⟨joint w,fun A => Subset.trans (know w A) subset_union_left,?_,
    fun A => hc (src A),fun x => (hc (sig x)).le,?_,?_⟩
  · intro A B h
    apply Fragment.sep
    simpa [old,src] using h
  · intro x
    rw [obs]
    exact readout w (old (sig x))
  intro p
  obtain ⟨P,us,hc,hm,ho⟩ := sink_chain w p
  refine ⟨originals w,P,us,_,rest w (target p),_,hc,?_,ho,split w (target p)⟩
  rw [obs]
  exact hm

theorem converse {d : ℕ} {g : Space n} (hn : 2 ≤ n) (hd : 0 < d)
    (hp : IsPolymatroid n g) (hT : TightPreservation n)
    (hw : ∀ l, (w l:ℝ) = d * weight (g + modular n) l) :
    (d:ℝ)/(5*((n:ℝ)-1)*(2*n-1))*coneDist g ≤
      indexCodingBroadcastRate (graph w) - ((nodes w:ℝ)-(sources w).card) :=
  Route.lower hn hd hp hT (layout w hd hw)

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.signals, ``Lifted.obs, ``Lifted.layout, ``Lifted.converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
