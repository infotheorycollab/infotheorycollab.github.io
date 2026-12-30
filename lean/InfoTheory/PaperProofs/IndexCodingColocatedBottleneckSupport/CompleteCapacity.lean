import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.CompleteCode
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.DropCut
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Sandwich
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed

theorem used_complete (hn : 2 ≤ n) (hg : ∀ i j, i ≠ j → G.sideInfo i j) :
    (used G).card = n := by
  have he : used G = univ := by
    apply eq_univ_of_forall
    intro j
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases h : j.val = 0
    · exact ⟨⟨1,by omega⟩,hg _ _ (by intro e; have := congrArg Fin.val e; simp [h] at this)⟩
    exact ⟨⟨0,by omega⟩,hg _ _ (fun e => h (congrArg Fin.val e.symm))⟩
  rw [he,card_univ,Fintype.card_fin]

def sharp (n p q : ℕ) := min (q:ℝ) (((p:ℝ)+(↑(n-1:ℕ):ℝ)*q)/n)

theorem complete_capacity (hg : ∀ i j, i ≠ j → G.sideInfo i j) (hn : 2 ≤ n) (hq : 0 < q) :
    dagZeroErrorCapacity (dag G p q) = sharp n p q ∧
    dagAsympCapacity (dag G p q) = sharp n p q := by
  have hn' : 0 < n := by omega
  obtain ⟨hz,hc,ha⟩ := sandwich G p q hn' hq
  have hu : dagAsympCapacity (dag G p q) ≤ sharp n p q := by
    refine le_min (RangeBound.cap ha) (csSup_le ⟨0,zero_achievable _⟩ ?_)
    exact fun _ h => drop_rate hn' h
  have hl : sharp n p q ≤ dagZeroErrorCapacity (dag G p q) := by
    rcases le_total p q with h|h
    · exact (min_le_right _ _).trans (complete_lower G p q hg hn' h)
    have hf := RangeBound.lower hz
    rw [beta_complete G hn' hg,div_one,min_eq_left (by exact_mod_cast h : (q:ℝ) ≤ p)] at hf
    exact (min_le_left _ _).trans hf
  exact ⟨le_antisymm (hc.trans hu) hl,le_antisymm hu (hl.trans hc)⟩

theorem sharp_gap (hn : 2 ≤ n) (hp : p < q) :
    (q:ℝ) - sharp n p q = (q-p:ℝ)/n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hq : (p:ℝ) < q := by exact_mod_cast hp
  unfold sharp
  rw [he,min_eq_right ((div_le_iff₀ h).mpr (by linarith))]
  field_simp
  ring
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.used_complete, ``Pipe.sharp, ``Pipe.complete_capacity, ``Pipe.sharp_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
