import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Achieve
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sources
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightCode
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FrameBound
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Characterization
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

open Filter
variable {on policy : Bool} {c r : ℝ}

def EightExact (on policy : Bool) (c r : ℝ) :=
  0 ≤ r ∧ ∀ᶠ t : ℕ in atTop, ∃ e : Encoder (coordinated on) (messages t r) (bandwidth t c),
    (policy = true → (eight on).prescribed e t) ∧ Decodes e univ

def EightLimit (on policy : Bool) (c r : ℝ) :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    ∃ e : Encoder (coordinated on) (messages t r) (bandwidth t c),
      (policy = true → (eight on).prescribed e t) ∧ ∃ S, Decodes e S ∧ loss S ≤ ε

theorem EightExact.limit (h : EightExact on policy c r) : EightLimit on policy c r := by
  refine ⟨h.1,fun ε he => ?_⟩
  filter_upwards [h.2] with t ht
  obtain ⟨a,ha,hd⟩ := ht
  exact ⟨a,ha,univ,hd,by simpa [loss] using he.le⟩

theorem EightLimit.cut (h : EightLimit on policy c r) : r ≤ 1/2 := by
  apply (eight on).strong_converse (C := fun t => bandwidth t c)
    (δ := 1/2) (by norm_num) (fun _ => rfl)
  filter_upwards [h.2 (1-1/2) (by norm_num)] with t ht
  obtain ⟨a,_,ha⟩ := ht
  exact ⟨a,eight_right a,ha⟩

theorem eight_routing (on : Bool) (c : ℝ) : capacity (EightExact on false c) =
    ENNReal.ofReal (1/2) := by
  refine le_antisymm (capacity_upper fun _ h => h.limit.cut) (capacity_lower ?_)
  intro r hr hu
  refine ⟨hr,Eventually.of_forall fun t => ?_⟩
  have hm := square_fits t hr hu.le
  obtain ⟨a,ha⟩ := (implements_eight on c hm).route hm
  exact ⟨a,by simp,ha⟩

theorem eight_vanishing (on policy : Bool) (c : ℝ) :
    capacity (EightLimit on policy c) = ENNReal.ofReal (1/2) := by
  refine le_antisymm (capacity_upper fun _ h => h.cut) (capacity_lower ?_)
  intro r hr hu
  refine ⟨hr,fun ε he => ?_⟩
  filter_upwards [(target_limit hu).eventually (gt_mem_nhds he)] with t ht
  obtain ⟨a,ha,S,hs,hl⟩ := (implements_eight on c (square_fits t hr hu.le)).random hr hu
  exact ⟨a,fun _ => ha,S,hs,hl.trans (le_of_lt ht)⟩

theorem eight_removed (external : AKKN) :
    capacity (EightExact false true 0) ≤ ENNReal.ofReal threshold := by
  apply capacity_upper
  intro r h
  apply floor_rate_bound
  filter_upwards [h.2,eventually_gt_atTop 0] with t ht hn
  obtain ⟨a,ha,hd⟩ := ht
  exact (eight false).zero_bound external (ha rfl) (removed_separate a) hn (msg_pos _ _) hd

open Lean in
run_cmd do
  for n in #[``EightExact, ``EightLimit, ``EightExact.limit, ``EightLimit.cut, ``eight_routing, ``eight_vanishing, ``eight_removed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
