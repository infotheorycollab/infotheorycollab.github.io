import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Coding
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Harmonic
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Polynomial
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Reduction

/-! The common-message sandwich, conditional only on cited single-user coding
and capacity inputs. Regularized common capacity is the cited coding formula. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Continuity Segments

variable {X Y T Z : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]

def CK (W : DMC X Y) (E : DMC X Z) : Prop :=
  IsGreatest {r : ℝ | ∃ (A : Type) (_ : Fintype A) (P : ProbDist (A × X)),
    prefixScore W E P = r} (single W E)

def LessNoisy (E : DMC X Z) (W : DMC X Y) : Prop :=
  ∀ (A : Type) [Fintype A] (P : ProbDist (A × X)), prefixScore W E P ≤ 0

theorem single_positive_iff (W : DMC X Y) (E : DMC X Z) (h : CK W E) :
    0 < single W E ↔ ¬ LessNoisy E W := by
  constructor
  · intro hp hle
    obtain ⟨A,i,P,hP⟩ := h.1
    exact hp.not_ge (hP ▸ hle A P)
  intro hn
  by_contra! hzero
  exact hn fun A i P => (h.2 ⟨A,i,P,rfl⟩).trans hzero

theorem all_positive [Nonempty X] {K : ℕ} [NeZero K] {D : Fin K → Type}
    [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (W : ∀ j, DMC X (D j)) (E : DMC X Z)
    (h : ∀ j, CK (W j) E) (code : ∀ j, UniformCode (W j) E (single (W j) E)) :
    0 < capacity W E ↔ ∀ j, ¬ LessNoisy E (W j) := by
  rw [Segments.positivity W E (fun j => inverse_rate _ _ (uniform_small_loss _ _ (code j)))]
  exact forall_congr' fun j => single_positive_iff _ _ (h j)

theorem two_receiver_floor [Nonempty X] [Nonempty Y] [Nonempty T]
    (W : DMC X Y) (V : DMC X T) (E : DMC X Z) (h : CK W E) (g : CK V E) :
    single W E * single V E / (single W E + single V E) ≤ CEG W V E ∧
      CEG W V E ≤ YAG W V E := by
  obtain ⟨A,i,P,hP⟩ := h.1
  obtain ⟨B,j,Q,hQ⟩ := g.1
  have nonempty {C : Type} [Fintype C] (R : ProbDist (C × X)) : Nonempty C := by
    by_contra! h
    have e := R.sum_one
    simp at e
  obtain ⟨a⟩ := nonempty P
  obtain ⟨b⟩ := nonempty Q
  have hx : 0 ≤ single W E := Segments.nonneg (K := 1) (D := fun _ => Y) (fun _ => W) E
  have hy : 0 ≤ single V E := Segments.nonneg (K := 1) (D := fun _ => T) (fun _ => V) E
  rw [← hP] at hx
  rw [← hQ] at hy
  rw [← hP,← hQ]
  exact harmonic_two W V E a b P Q hx hy

run_cmd do
  for r in #[``all_positive,``two_receiver_floor,``harmonic_ratio,``Segments.sandwich,
      ``Segments.zero_of_single_zero,``Segments.upper,``leakage_subadd,
      ``quadratic_rigidity,``ceg_collapse,``singleton_pair_span,``Reduction.oracle_transfer,
      ``Decision.polynomial_criterion] do
    for ax in ← Lean.collectAxioms r do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{r} depends on {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
