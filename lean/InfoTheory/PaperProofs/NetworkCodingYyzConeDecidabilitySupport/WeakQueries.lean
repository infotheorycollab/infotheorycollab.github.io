import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Promise
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability
namespace Algorithm
variable {M : Type} [Primcodable M] {a : M → ℝ}

/-- Natural numerators. All denominators and precisions are shifted by one. -/
abbrev Query (M : Type) := M × ℕ × ℕ × ℕ

def Lower (a : M → ℝ) := REPred fun x : M × ℕ × ℕ =>
  (x.2.1:ℝ)/(x.2.2+1:ℝ) < a x.1

def Upper (a : M → ℝ) := REPred fun x : M × ℕ × ℕ =>
  a x.1 < (x.2.1+1:ℝ)/(x.2.2+1:ℝ)

def Weak (a : M → ℝ) := ∃ f : Query M → Bool, Computable f ∧
  ∀ m (p q k : ℕ), ((p:ℝ)/(q+1:ℝ) + 1/(k+1:ℝ) ≤ a m → f (m,p,q,k) = true) ∧
    (a m ≤ (p:ℝ)/(q+1:ℝ) - 1/(k+1:ℝ) → f (m,p,q,k) = false)

theorem race {P Q : M → Prop} (h : REPred P) (g : REPred Q) (hc : ∀ x, P x ∨ Q x) :
    ∃ f : M → Bool, Computable f ∧ ∀ x, (f x = true → P x) ∧ (f x = false → Q x) := by
  obtain ⟨u,hu,heu⟩ := re_iff_stage.mp h
  obtain ⟨v,hv,hev⟩ := re_iff_stage.mp g
  let r (x : M) (n : ℕ) := u x n || v x n
  have hr : Computable₂ r := Primrec.or.to_comp.comp hu hv
  have he (x : M) : ∃ n, r x n = true := by
    rcases hc x with hx|hx
    · obtain ⟨n,hn⟩ := (heu x).mp hx
      exact ⟨n,by simp [r,hn]⟩
    · obtain ⟨n,hn⟩ := (hev x).mp hx
      exact ⟨n,by simp [r,hn]⟩
  have hf : Computable (fun x => Nat.find (he x)) := by
    apply Computable.find _ he
    exact (Primrec.beq.to_comp.comp hr (Computable.const true)).computablePred
  refine ⟨_,hu.comp Computable.id hf,fun x => ⟨fun hx => (heu x).mpr ⟨_,hx⟩,?_⟩⟩
  intro hx
  refine (hev x).mpr ⟨Nat.find (he x),?_⟩
  change u x (Nat.find (he x)) = false at hx
  exact (Bool.or_eq_true _ _ |>.mp (Nat.find_spec (he x))).resolve_left (by rw [hx];decide)

def right (x : Query M) : M × ℕ × ℕ :=
  (x.1,x.2.1*(x.2.2.2+1)+x.2.2.1,(x.2.2.1+1)*(x.2.2.2+1)-1)

lemma prim_right : Primrec (right (M:=M)) := by
  have hp : Primrec (fun x : Query M => x.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun x : Query M => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun x : Query M => x.2.2.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.fst.pair ((Primrec.nat_add.comp (Primrec.nat_mul.comp hp hk) hq).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp hq) hk) (Primrec.const 1)))

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.race, ``Algorithm.prim_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
