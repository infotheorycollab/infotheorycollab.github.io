import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SingleAtom
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.AllOrders
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem centered_ratio (q : Weight) (h : 0 < q.val) {P : GroupPMF G} (hp : AtMass q P) :
    ∃ R : GroupPMF G, R.HasFiniteEntropy ∧ R.pmf 0 = 0 ∧ rho P = rho (spike q R) := by
  obtain ⟨hf,⟨a,ha⟩,_⟩ := hp
  have hz : (shift a P).pmf 0 = 1-q.val := by simp [shift,ha]
  obtain ⟨R,hr,hz',he⟩ := center q h (shift_finite a hf) hz
  exact ⟨R,hr,hz',by rw [← shift_ratio a,he]⟩

theorem lower_uniform (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4)
    {r : ℝ} (hr : r ∈ spectrum G q) :
    1-2*log 2/(-log q.val+1)-108*q.val ≤ r := by
  obtain ⟨P,hp,rfl⟩ := hr
  obtain ⟨R,hR,hz,he⟩ := centered_ratio q h hp
  rw [he]
  linarith only [(abs_le.mp (all_orders q h k hR hz).2).2,
    lead_le (quarter_log h k) R.entropy_nonneg (J_bounds hR)]

theorem quarter_inf {g : G} (hg : g ≠ -g) (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4) :
    |sInf (spectrum G q) - (1-2*log 2/(-log q.val+1))| ≤ 108*q.val := by
  have hn : g ≠ 0 := by intro he; apply hg; simp [he]
  have hz : (dirac g).pmf 0 = 0 := by simp [dirac,Ne.symm hn]
  have hm : rho (spike q (dirac g)) ∈ spectrum G q :=
    ⟨_,quarter_max q k (point_finite g) hz,rfl⟩
  have hu := (abs_le.mp (all_orders q h k (point_finite g) hz).2).1
  rw [point_entropy,J_point hg,lead,add_zero,sub_add_cancel] at hu
  have hl : ∀ x ∈ spectrum G q, 1-2*log 2/(-log q.val+1)-108*q.val ≤ x :=
    fun _ hx => lower_uniform q h k hx
  exact abs_le.mpr ⟨by linarith only [le_csInf ⟨_,hm⟩ hl],
    by linarith only [hu,csInf_le ⟨_,hl⟩ hm]⟩

open Lean in
run_cmd do
  for n in #[``centered_ratio, ``lower_uniform, ``quarter_inf] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
