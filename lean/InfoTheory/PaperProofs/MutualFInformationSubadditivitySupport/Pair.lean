import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Path

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def pair {α : Type} (a b : α) (x : Bool) := if x then a else b
def two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Law Bool where
  w x := pair a b x/(a+b)
  nn x := by cases x <;> simp [pair] <;> positivity
  total := by
    simp only [Fintype.sum_bool,pair,if_true,Bool.false_eq_true,if_false]
    rw [← add_div, div_self (add_pos ha hb).ne']

theorem two_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Bool) :
    0 < (two ha hb).w x := by
  cases x <;> simp [two,pair] <;> positivity

theorem two_E {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : Bool → ℝ) :
    (two ha hb).E g = (a*g true + b*g false)/(a+b) := by
  simp [Law.E,Fintype.sum_bool,two,pair]
  ring

theorem two_cols {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : Column p A) (hB : Column p B) (hm : ∀ x, a*A x+b*B x = a+b) :
    Columns p (two ha hb) (pair A B) := by
  constructor
  · intro y
    cases y
    · exact hB
    · exact hA
  · intro x
    rw [two_E]
    change (a*A x+b*B x)/(a+b) = 1
    rw [hm,div_self (add_pos ha hb).ne']

def Valid (p : Law X) (G : (X → ℝ) → ℝ) :=
  ∀ {q : Law Bool} {U : Bool → X → ℝ}, Columns p q U → (∀ y, 0 < q.w y) →
    q.E (fun y => G (U y)) ≤ 0

theorem Valid.pair {G : (X → ℝ) → ℝ} (hg : Valid p G)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : Column p A) (hB : Column p B) (hm : ∀ x, a*A x+b*B x = a+b) :
    a*G A+b*G B ≤ 0 := by
  have h := hg (two_cols ha hb hA hB hm) (two_pos ha hb)
  rw [two_E, div_le_iff₀ (add_pos ha hb),zero_mul] at h
  exact h

theorem rare_cols (ha : Column p A) {u : ℝ} (hu : u < 0)
    (hv : ∀ x,0 < path (shift A) u x) :
    Columns p (two (neg_pos.mpr hu) one_pos) (pair A (path (shift A) u)) := by
  apply two_cols _ _ ha ⟨hv,path_mean (shift_mean ha.2) _⟩
  intro x
  unfold path shift
  ring

open Lean in
run_cmd do
  for n in #[``pair, ``two, ``two_pos, ``two_E, ``two_cols, ``Valid, ``Valid.pair, ``rare_cols] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
