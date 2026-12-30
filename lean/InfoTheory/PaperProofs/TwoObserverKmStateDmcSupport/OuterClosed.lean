import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FiniteConverse
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HullCompact

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Frontier
variable {G : Type} [Fintype G] [AddCommGroup G]

@[fun_prop] theorem penalty_continuous (q : ℕ) : Continuous (penalty q) := by
  unfold penalty continuityCost
  fun_prop

theorem penalty_antitone {q : ℕ} (hq : 2 ≤ q) : Antitone (penalty q) := by
  intro x y hxy
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  have h : 0 ≤ 1 - 1 / (q:ℝ) := by rw [sub_nonneg,div_le_iff₀ hp];linarith
  have hs : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  unfold penalty continuityCost
  apply div_le_div_of_nonneg_right _ hs
  apply (Real.qaryEntropy_strictMonoOn hq).monotoneOn
  · exact ⟨le_min h (Real.sqrt_nonneg _),min_le_left _ _⟩
  · exact ⟨le_min h (Real.sqrt_nonneg _),min_le_left _ _⟩
  exact min_le_min le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy _) hs) (by norm_num)))

def constraint (ν : ProbDist G) (r a b : ℝ) :=
  ∃ z ∈ hull ν, z.1 ≤ a + penalty (Fintype.card G) r ∧
    z.2 ≤ b - r + penalty (Fintype.card G) r

lemma closed_constraint {X : Type} [TopologicalSpace X]
    (ν : ProbDist G) {r a b : X → ℝ} (hr : Continuous r) (ha : Continuous a)
    (hb : Continuous b) : IsClosed {x | constraint ν (r x) (a x) (b x)} := by
  letI : CompactSpace ↥(hull ν) := isCompact_iff_compactSpace.mp (hull_compact ν)
  let S := {y : X × ↥(hull ν) | y.2.val.1 ≤ a y.1 + penalty (Fintype.card G) (r y.1)} ∩
    {y : X × ↥(hull ν) | y.2.val.2 ≤ b y.1 - r y.1 + penalty (Fintype.card G) (r y.1)}
  have hS : IsClosed S := by
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have he : Prod.fst '' S = {x | constraint ν (r x) (a x) (b x)} := by
    ext x
    constructor
    · rintro ⟨⟨x,z⟩,h,rfl⟩
      exact ⟨z.val,z.property,h⟩
    rintro ⟨z,hz,h⟩
    exact ⟨(x,⟨z,hz⟩),h,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hS

theorem remove_slack (ν : ProbDist G) {r a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      constraint ν (r-ε*(1+r)) (a+ε*(3+r)) (b+ε)) :
    constraint ν r a b := by
  let S := {ε : ℝ | constraint ν (r-ε*(1+r)) (a+ε*(3+r)) (b+ε)}
  have hc : IsClosed S := closed_constraint ν (by fun_prop) (by fun_prop) (by fun_prop)
  have hs : Ioi 0 ⊆ S := fun ε he => h ε he
  have hz := closure_minimal hs hc
  rw [closure_Ioi] at hz
  simpa [S] using hz (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.penalty_antitone, ``Frontier.closed_constraint, ``Frontier.remove_slack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
