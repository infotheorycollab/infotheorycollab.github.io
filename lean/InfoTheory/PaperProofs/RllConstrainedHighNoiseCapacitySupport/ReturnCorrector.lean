import Mathlib.Order.CompleteLatticeIntervals
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingBounds

/-! A signed harmonic extension on a finite Markov chain. Fix its
value at the distinguished state A. The negated transition operator
is order reversing, so its square has a fixed point. Averaging that
point and its image solves the one-step equation. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Set
noncomputable section

abbrev UnitSign := Icc (-1:ℝ) 1

variable {X : Type} [Fintype X] (P : X → ProbDist X) (A : X)

lemma av_mono_sign (p : ProbDist X) {f g : X → ℝ} (h : f ≤ g) :
    av p f ≤ av p g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

lemma av_unitSign (p : ProbDist X) (f : X → UnitSign) :
    -av p (fun x => (f x).val) ∈ Icc (-1:ℝ) 1 := by
  have h1 := av_mono_sign p (f := fun _ => -1) (g := fun x => (f x).val)
    (fun x => (f x).property.1)
  have h2 := av_mono_sign p (f := fun x => (f x).val) (g := fun _ => 1)
    (fun x => (f x).property.2)
  rw [av_const] at h1 h2
  exact ⟨neg_le_neg h2,by linarith⟩

open scoped Classical in
def signedOperator (f : X → UnitSign) (x : X) : UnitSign :=
  if x = A then ⟨1,by constructor <;> norm_num⟩ else
    ⟨-av (P x) (fun y => (f y).val),av_unitSign (P x) f⟩

lemma signedOperator_anti : Antitone (signedOperator P A) := by
  classical
  intro f g h x
  unfold signedOperator
  split
  · exact le_rfl
  exact neg_le_neg (av_mono_sign (P x) (f := fun y => (f y).val)
    (g := fun y => (g y).val) (fun y => h y))

theorem return_corrector :
    ∃ f : X → ℝ, f A = 1 ∧ (∀ x, |f x| ≤ 1) ∧
      ∀ x, x ≠ A → av (P x) f = -f x := by
  classical
  letI : Fact ((-1:ℝ) ≤ 1) := ⟨by norm_num⟩
  let T := signedOperator P A
  let G : (X → UnitSign) →o (X → UnitSign) :=
    ⟨T ∘ T,(signedOperator_anti P A).comp (signedOperator_anti P A)⟩
  let f := G.lfp
  let g := T f
  have h : T g = f := G.map_lfp
  have hA (u : X → UnitSign) : (T u A).val = 1 := by simp [T,signedOperator]
  have hg : (g A).val = 1 := hA f
  have hf : (f A).val = 1 := h ▸ hA g
  refine ⟨fun x => ((f x).val+(g x).val)/2,by norm_num [hf,hg],?_,?_⟩
  · intro x
    obtain ⟨h1,h2⟩ := (f x).property
    obtain ⟨h3,h4⟩ := (g x).property
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro x hx
  have he (u : X → UnitSign) : (T u x).val = -av (P x) (fun y => (u y).val) := by
    simp [T,signedOperator,hx]
  have he1 : (g x).val = -av (P x) (fun y => (f y).val) := he f
  have he2 := he g
  rw [h] at he2
  simp only [av,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib] at he1 he2 ⊢
  linarith

end
run_cmd do
  for result in #[``av_mono_sign, ``av_unitSign, ``signedOperator_anti, ``return_corrector] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
