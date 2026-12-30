import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PackedLoss
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

theorem common_codes {n m l k b : ℕ} (hm : 0 < m) (hl : 0 < l) (hk : 0 < k)
    (hb : m ≤ b) {D F : ℝ} (h : common p W V d e n m D F) :
    codes p W V d e n b l k D F := by
  obtain ⟨f,u,v,hu,hv⟩ := h
  let g := Fin.castLE hb
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hi : Function.Injective g := Fin.castLE_injective hb
  let j := Function.invFun g
  have hj : ∀ i, j (g i) = i := Function.leftInverse_invFun hi
  refine ⟨fun x => g (f x),fun _ => ⟨0,hl⟩,fun _ => ⟨0,hk⟩,
    fun i _ => u (j i),fun i _ => v (j i),?_,?_⟩
  · simp only [hj]; exact hu
  · simp only [hj]; exact hv

theorem pad {k n r m : ℕ} {D F C : ℝ} (y : Y) (u : U)
    (hd : ∀ x, d x y ≤ C) (he : ∀ x, e x u ≤ C)
    (h : common (iidDist p n) (Block.channel n W) (Block.channel n V)
      (Block.total n d) (Block.total n e) k m D F)
    {D' F' : ℝ} (hD : k*D+r*C ≤ ((k*n+r:ℕ):ℝ)*D')
    (hF : k*F+r*C ≤ ((k*n+r:ℕ):ℝ)*F') :
    common p W V d e (k*n+r) m D' F' := by
  obtain ⟨f,g,j,hg,hj⟩ := h
  refine ⟨fun x => f (unpack X k n r x).1,
    fun i z => (unpack Y k n r).symm (g i (unpack Z k n r z).1,fun _ => y),
    fun i z => (unpack U k n r).symm (j i (unpack T k n r z).1,fun _ => u),?_,?_⟩
  · exact (padded_loss (r := r) p W d y hd (fun x => g (f x))).trans
      ((add_le_add hg le_rfl).trans hD)
  · exact (padded_loss (r := r) p V e u he (fun x => j (f x))).trans
      ((add_le_add hj le_rfl).trans hF)

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.common_codes, ``Operational.pad] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
