import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Packing
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset Bridge
namespace Operational
variable {X Z Y : Type} [Fintype X] [Fintype Z] {k n r : ℕ}

theorem expected_fst {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) (p : ProbDist A) (q : ProbDist B) (u : ProbDist C)
    (h : ∀ x, p.pmf x = q.pmf (e x).1 * u.pmf (e x).2) (f : B → ℝ) :
    ∑ x, p.pmf x * f (e x).1 = ∑ b, q.pmf b * f b := by
  rw [← e.symm.sum_comp (fun x => p.pmf x * f (e x).1),Fintype.sum_prod_type]
  simp_rw [h,e.apply_symm_apply]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul,← mul_sum,u.sum_one,mul_one]

def padded (r : ℕ) (y : Y) (f : Word (Word X n) k → Word (Word Z n) k → Word (Word Y n) k)
    (x : Word X (k*n+r)) (z : Word Z (k*n+r)) :=
  (unpack Y k n r).symm (f (unpack X k n r x).1 (unpack Z k n r z).1,fun _ => y)

theorem padded_loss (p : ProbDist X) (W : X → ProbDist Z) (d : X → Y → ℝ)
    (y : Y) {C : ℝ} (hc : ∀ x, d x y ≤ C)
    (f : Word (Word X n) k → Word (Word Z n) k → Word (Word Y n) k) :
    loss p W d (k*n+r) (padded r y f) ≤
      loss (iidDist p n) (Block.channel n W) (Block.total n d) k f + r*C := by
  let L := fun x z => Block.total k (Block.total n d) x (f x z)
  let H := fun x => ∑ z, (Block.channel k (Block.channel n W) x).pmf z * L x z
  have he := expected_fst (unpack X k n r) (iidDist p _) (iidDist (iidDist p n) k)
    (iidDist p r) (iid_pack p) (fun x => H x + r*C)
  simp only [mul_add,sum_add_distrib,← sum_mul,ProbDist.sum_one,one_mul] at he
  have hh : (∑ x, (iidDist p (k*n+r)).pmf x * (H (unpack X k n r x).1 + r*C)) =
      loss (iidDist p n) (Block.channel n W) (Block.total n d) k f + r*C := by
    simp only [mul_add,sum_add_distrib,← sum_mul,ProbDist.sum_one,one_mul]; exact he
  rw [← hh]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((iidDist p _).nonneg x)
  let a := (unpack X k n r x).1
  have hz := expected_fst (unpack Z k n r) (Block.channel _ W x)
    (Block.channel k (Block.channel n W) a) (Block.channel r W (unpack X k n r x).2)
    (channel_pack W x) (fun z => L a z + r*C)
  have hz' : ∑ z, (Block.channel _ W x).pmf z * (L a (unpack Z k n r z).1 + r*C) =
      H a + r*C := by
    rw [hz]
    simp only [mul_add,sum_add_distrib,← sum_mul,ProbDist.sum_one,one_mul,H]
  rw [← hz']
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ ((Block.channel _ W x).nonneg z)
  rw [total_pack (k := k) (n := n) (r := r)]
  simp only [padded,Equiv.apply_symm_apply]
  apply add_le_add le_rfl
  simpa [Block.total] using sum_le_sum (s := univ) (fun i _ => hc ((unpack X k n r x).2 i))

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.expected_fst, ``Operational.padded_loss] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
