import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapCloud
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Shearer
open scoped Classical

theorem private_sum [Nonempty Y] (p : Aux X) (h : FeasibleOne p) (j k : X → Y) :
    score p.law (inp p) (reveal j) (aa p) (side p) +
    score p.law (inp p) (reveal k) (bb p) (side p) ≤ log2 (Fintype.card Y) := by
  rw [score_reveal,score_reveal,side_info,side_info,disintegrate,disintegrate p.law (bb p),
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine le_trans (b := ∑ c, (p.law.map (side p)).pmf c * log2 (Fintype.card Y))
    (Finset.sum_le_sum ?_) (by rw [← Finset.sum_mul,ProbDist.sum_one,one_mul])
  intro c _
  simp only [← mul_sub,← mul_add]
  by_cases hb : (p.law.map (side p)).pmf c = 0
  · simp [hb]
  apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
  rcases h c.1 c.2 with ⟨r,hr⟩|⟨r,hr⟩
  · refine add_le_of_nonpos_of_le (slice_zero p.law (aa p) (inp p) (side p) c hb r ?_ j)
      (slice_upper _ _ _)
    intro a i
    rw [mass_a,mass_inp,Finset.sum_comm (f := fun a b => cloud p c.1 c.2 i a b),Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hr i a b
  · refine add_le_of_le_of_nonpos (slice_upper _ _ _)
      (slice_zero p.law (bb p) (inp p) (side p) c hb r ?_ k)
    intro b i
    rw [mass_b,mass_inp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (hr i a b).trans (mul_comm _ _)

open Lean in
run_cmd do
  for n in #[``private_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
