import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {U : Type} [Fintype U]

def Law.map (p : Law X) (a : X → U) : Law U where
  w i := p.E (fun x => if a x = i then 1 else 0)
  nn i := p.nonneg (fun x => by split <;> norm_num)
  total := by
    unfold E
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,p.total]

theorem Law.map_E (p : Law X) (a : X → U) (g : U → ℝ) :
    (p.map a).E g = p.E (fun x => g (a x)) := by
  simp only [E,map,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem Law.map_pos (p : Law X) (a : X → U) (i : U) :
    0 < (p.map a).w i ↔ ∃ x, a x = i ∧ 0 < p.w x := by
  constructor
  · intro hp
    by_contra! h
    change 0 < p.E (fun x => if a x = i then 1 else 0) at hp
    apply hp.not_ge
    refine le_trans ?_ (p.const 0).le
    apply le_of_eq
    apply p.congr
    intro x hx
    exact ite_eq_right fun he => hx.not_ge (h x he)
  · rintro ⟨x,rfl,hx⟩
    exact lt_of_lt_of_le (by simpa using hx)
      (p.term (f := fun j => if a j = a x then 1 else 0)
        (fun j => by split <;> norm_num) x)

def Chan.pull (W : Chan U Y) (a : X → U) : Chan X Y where
  W y x := W.W y (a x)
  nn _ _ := W.nn _ _
  total _ := W.total _

theorem pull_out (p : Law X) (W : Chan U Y) (a : X → U) :
    (W.pull a).out p = W.out (p.map a) := by
  unfold Chan.out
  congr 1
  exact funext fun y => (p.map_E a (W.W y)).symm

theorem pull_regular (p : Law X) (W : Chan U Y) (a : X → U) :
    (W.pull a).Regular p ↔ W.Regular (p.map a) := by
  unfold Chan.Regular
  rw [pull_out]
  constructor
  · intro h y hy i hi
    obtain ⟨x,rfl,hx⟩ := (p.map_pos a i).mp hi
    exact h y hy x hx
  · intro h y hy x hx
    exact h y hy _ ((p.map_pos a (a x)).mpr ⟨x,rfl,hx⟩)

theorem pull_MI (f : ℝ → ℝ) (p : Law X) (W : Chan U Y) (a : X → U) :
    MI f p (W.pull a) = MI f (p.map a) W := by
  unfold MI I
  rw [pull_regular,pull_out]
  simp only [Law.map_E,Chan.pull]

open Lean in
run_cmd do
  for n in #[``Law.map, ``Law.map_E, ``Law.map_pos, ``Chan.pull, ``pull_out, ``pull_regular, ``pull_MI] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
