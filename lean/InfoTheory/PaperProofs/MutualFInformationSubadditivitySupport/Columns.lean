import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]


def Column (p : Law X) (A : X → ℝ) := (∀ x, 0 < A x) ∧ p.E A = 1

structure Columns (p : Law X) (q : Law Y) (A : Y → X → ℝ) : Prop where
  col : ∀ y, Column p (A y)
  mix : ∀ x, q.E (fun y => A y x) = 1

variable {p : Law X} {q : Law Y} {A : Y → X → ℝ}

def Represents (p : Law X) (W : Chan X Y) (q : Law Y) (A : Y → X → ℝ) : Prop :=
  ∀ y x, 0 < p.w x → W.W y x = q.w y * A y x

def Columns.channel (h : Columns p q A) : Chan X Y where
  W y x := q.w y * A y x
  nn y x := mul_nonneg (q.nn y) ((h.col y).1 x).le
  total x := h.mix x

theorem Columns.rep (h : Columns p q A) : Represents p h.channel q A :=
  fun _ _ _ => rfl

theorem Columns.strict (h : Columns p q A) (hq : ∀ y, 0 < q.w y) : h.channel.Strict :=
  fun y x => mul_pos (hq y) ((h.col y).1 x)

theorem Represents.out {W : Chan X Y} (hw : Represents p W q A) (h : Columns p q A) :
    W.out p = q := by
  have e : (W.out p).w = q.w := by
    ext y
    change p.E (W.W y) = q.w y
    rw [p.congr (hw y), p.mul, (h.col y).2,mul_one]
  have aux : ∀ p q : Law Y, p.w = q.w → p = q := by rintro ⟨u,_,_⟩ ⟨v,_,_⟩ h; cases h; rfl
  exact aux _ _ e

theorem Represents.info {W : Chan X Y} (hw : Represents p W q A) (h : Columns p q A)
    (f : ℝ → ℝ) :
    I f p W = q.E (fun y => p.E (fun x => f (A y x))) := by
  rw [I, hw.out h]
  apply q.congr
  intro y hy
  apply p.congr
  intro x hx
  rw [hw y x hx, mul_div_cancel_left₀ _ hy.ne']

theorem Chan.columns {W : Chan X Y} (h : W.Regular p) :
    ∃ A, Columns p (W.out p) A ∧ Represents p W (W.out p) A := by
  let q := W.out p
  let L := fun y x => if 0 < p.w x ∧ 0 < q.w y then W.W y x / q.w y else 1
  have e : Represents p W q L := by
    intro y x hx
    rcases (q.nn y).eq_or_lt with he|he
    · have h' : p.w x * W.W y x ≤ q.w y := p.term (W.nn y) x
      have hz : W.W y x = 0 := le_antisymm (le_of_mul_le_mul_left
        (by rw [mul_zero]; exact h'.trans he.ge) hx) (W.nn y x)
      rw [hz, ← he,zero_mul]
    · simp [L,hx,he,mul_div_cancel₀ _ he.ne']
  refine ⟨L,⟨?_,?_⟩,e⟩
  · intro y
    constructor
    · intro x
      unfold L
      split_ifs with hx
      · exact div_pos (h y hx.2 x hx.1) hx.2
      · exact one_pos
    · by_cases hy : 0 < q.w y
      · rw [p.congr (g := fun x => W.W y x/q.w y) (fun x hx => by simp [L,hx,hy]),
          p.div]
        exact div_self hy.ne'
      · simp [L,hy]
  · intro x
    by_cases hx : 0 < p.w x
    · change ∑ y, q.w y * L y x = 1
      exact (Finset.sum_congr rfl (fun y _ => (e y x hx).symm)).trans (W.total x)
    · simp [L,hx]

open Lean in
run_cmd do
  for n in #[``Column, ``Columns.channel, ``Represents, ``Columns.rep, ``Columns.strict, ``Represents.out, ``Represents.info, ``Chan.columns] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
