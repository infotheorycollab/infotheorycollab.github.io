import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityBase
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


theorem law_ext {P Q : ProbDist A} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr 1;exact funext h

lemma map_left (P : ProbDist (A × B)) : P.map Prod.fst = P.fst := by
  classical
  apply law_ext; intro a
  unfold ProbDist.map ProbDist.fst;dsimp only
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp
  · intro b _ h;exact Finset.sum_eq_zero fun _ _ => by simp [h]
  · simp

lemma map_right (P : ProbDist (A × B)) : P.map Prod.snd = P.snd := by
  classical
  apply law_ext;intro b
  unfold ProbDist.map ProbDist.snd;dsimp only
  rw [Fintype.sum_prod_type_right,Finset.sum_eq_single b]
  · simp
  · intro a _ h;exact Finset.sum_eq_zero fun _ _ => by simp [h]
  · simp

lemma joint_input (W : DMC X Y) (P : ProbDist X) (f : X → A) :
    (W.joint P).map (fun t => f t.1) = P.map f := by
  have h : (W.joint P).fst = P := by
    apply law_ext;intro x
    simp only [DMC.joint,ProbDist.fst,← Finset.mul_sum,W.sum_one,mul_one]
  rw [show (fun t : X × Y => f t.1) = f ∘ Prod.fst from rfl,← map_comp_eq,map_left,h]

variable {W W' : DMC X Y} {δ : ℝ}

theorem info_close [Nonempty Y] (h : Close W W' δ) (P : ProbDist X) (f : X → A) (g : X → B) :
    |condMutualInfo ((W.joint P).map fun t => (f t.1,t.2,g t.1)) -
     condMutualInfo ((W'.joint P).map fun t => (f t.1,t.2,g t.1))| ≤ modulus (Fintype.card Y) δ := by
  refine cmi_close _ _ ((tvDistance_map_le _ _ _).trans (joint_close h P)) ?_
  rw [map_comp_eq,map_comp_eq]
  exact (joint_input W P (fun x => (f x,g x))).trans (joint_input W' P _).symm

def lift (W : DMC X Y) (f : A → X) : DMC A Y :=
  ⟨fun a => W.trans (f a),fun a => W.nonneg _,fun a => W.sum_one _⟩

lemma Close.lift (h : Close W W' δ) (f : A → X) :
    Close (Continuity.lift W f) (Continuity.lift W' f) δ := fun x => h (f x)

lemma aux_close [Nonempty Y] (h : Close W W' δ) (p : Aux X)
    (f : p.Q × p.U × p.A × p.B × X → A) :
    |condMutualInfo ((p.joint W).map fun t => (f t.1,t.2,t.1.1)) -
     condMutualInfo ((p.joint W').map fun t => (f t.1,t.2,t.1.1))| ≤ modulus (Fintype.card Y) δ :=
  info_close (h.lift fun t : p.Q × p.U × p.A × p.B × X => t.2.2.2.2) p.law f Prod.fst

open Lean in
run_cmd do
  for n in #[``info_close, ``aux_close, ``joint_input] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
