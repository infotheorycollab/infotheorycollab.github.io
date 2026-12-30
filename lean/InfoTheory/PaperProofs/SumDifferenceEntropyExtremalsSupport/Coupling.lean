import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PairLaws
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CrossEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def Couples (P : GroupPMF G) (W : GroupPMF (G × G)) : Prop :=
  W.map Prod.fst = P ∧ W.map Prod.snd = P

def fullRates (P : GroupPMF G) (s : Bool) : Set ℝ :=
  {r | ∃ W, Couples P W ∧ r = (W.map (label (!s))).entropy - P.entropy}

def fullCost (P : GroupPMF G) (s : Bool) := sSup (fullRates P s)

theorem project_pos {β : Type} (P : GroupPMF α) (f : α → β) {x : α} (hx : x ∈ P.support) :
    f x ∈ (P.map f).support := by
  let g := fun y => if f y = f x then P.pmf y else 0
  have hn (y) : 0 ≤ g y := by unfold g; split <;> simp [P.nonneg]
  have hs : Summable g :=
    Summable.of_nonneg_of_le hn (fun y => by unfold g; split <;> simp [P.nonneg]) P.summable
  have hp : 0 < g x := by simpa [g] using (show 0 < P.pmf x from hx)
  exact hp.trans_le (hs.le_tsum x (fun y _ => hn y))

theorem couple_support {P : GroupPMF G} {W : GroupPMF (G × G)} (h : Couples P W)
    {A : Finset G} (ha : P.support ⊆ (A : Set G)) :
    W.support ⊆ ((A ×ˢ A : Finset (G × G)) : Set (G × G)) := by
  intro p hp
  have hx := project_pos W Prod.fst hp
  have hy := project_pos W Prod.snd hp
  rw [h.1] at hx
  rw [h.2] at hy
  exact Finset.mem_product.mpr ⟨ha hx,ha hy⟩

theorem entropy_card {P : GroupPMF α} {A : Finset α} (ha : A.Nonempty)
    (hs : P.support ⊆ (A : Set α)) : P.entropy ≤ log A.card := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hz (z) (h : z ∉ A) := P.pmf_eq_zero_of_not_mem_support (fun h' => h (hs h'))
  have hu := P.tsum_one
  rw [tsum_eq_sum hz] at hu
  rw [entropy_eq_finset_sum P hz]
  have h := Finset.sum_le_sum (s := A) (fun z _ => tangent (P.nonneg z) (inv_pos.mpr hp))
  rw [log_inv,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_inv_cancel₀ hp.ne',← Finset.sum_mul,hu] at h
  linarith

open Lean in
run_cmd do
  for n in #[``Couples, ``fullRates, ``fullCost, ``project_pos, ``couple_support, ``entropy_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
