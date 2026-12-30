import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapChain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


variable {Ω : Type} [Fintype Ω] {q : ℕ}

theorem leak (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (P : ProbDist Ω) (x : Ω → Letter q) (f : Ω → A) (g : Ω → B) :
    (1-r)/2 * (score P x (reveal Prod.fst) f g + score P x (reveal Prod.snd) f g) +
    r*(5/6)*score P x (reveal id) f g ≤ score P x (eve hq r hr) f g := by
  have h : 0 ≤ score P x (pairChan (size hq)) f g := condMutualInfo_nonneg _
  simp only [eve,score_tags]
  linarith [mul_nonneg hr.1 h]

theorem common_le (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (P : ProbDist Ω) (x : Ω → Letter q) (f : Ω → A) (g : Ω → B) :
    score P x (reveal Prod.fst) f g + score P x (reveal Prod.snd) f g -
    2*score P x (eve hq r hr) f g ≤ r/3 * log2 q := by
  haveI : NeZero q := ⟨by omega⟩
  have ub (j : Letter q → Fin q) : score P x (reveal j) f g ≤ log2 q := by
    simpa only [Fintype.card_fin] using
      (show score P x (reveal j) f g ≤ log2 (Fintype.card (Fin q)) from info_bound _)
  have h := mul_le_mul_of_nonneg_left (add_le_add (score_data P x Prod.fst f g)
    (score_data P x Prod.snd f g)) hr.1
  have k := mul_le_mul_of_nonneg_left (add_le_add (ub Prod.fst) (ub Prod.snd)) hr.1
  linarith only [leak hq r hr P x f g,h,k]

theorem private_le (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (P : ProbDist Ω) (x : Ω → Letter q) (f : Ω → A) (g : Ω → B) :
    score P x (reveal Prod.fst) f g - score P x (eve hq r hr) f g ≤
      (1/2-r/3)*score P x (reveal Prod.fst) f g ∧
    score P x (reveal Prod.snd) f g - score P x (eve hq r hr) f g ≤
      (1/2-r/3)*score P x (reveal Prod.snd) f g := by
  have k (j : Letter q → Fin q) := mul_le_mul_of_nonneg_left (score_data P x j f g) hr.1
  have t (j : Letter q → Fin q) := mul_nonneg (sub_nonneg.mpr hr.2)
    (show 0 ≤ score P x (reveal j) f g from condMutualInfo_nonneg _)
  constructor <;> linarith only [leak hq r hr P x f g,k Prod.fst,k Prod.snd,t Prod.fst,t Prod.snd]

open Lean in
run_cmd do
  for n in #[``leak, ``common_le, ``private_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
