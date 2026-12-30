import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Schedule
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Fragment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

def observed (p : Sink n) := (side p).image old

def carry (A : Part n) : Fin (steps A + 1) → Finset (Wire n) :=
  Fin.cases (observed (visit A 0)) (fun j => {bottleneck A j, fresh A j})

def see : Wire n → Finset (Wire n)
  | .inl (.inl A) => carry A (Fin.last _)
  | .inl (.inr x) => (inputs x).image old
  | .inr (.inl ⟨A,j⟩) => insert (bottleneck A j) (observed (visit A j.succ))
  | .inr (.inr ⟨A,j⟩) => insert (fresh A j) (carry A j.castSucc)

theorem target_hidden (p : Sink n) : src (target p) ∉ side p := by
  cases p with
  | upper q =>
    have h : full n ≠ q.val.1 := by
      intro he
      exact q.property (by rw [← he]; exact mem_univ _)
    simp [target,side,src,sig,h]
  | _ => simp [target,side,src,sig,vs]

theorem input_hidden (x : Sig n) : sig x ∉ inputs x := by
  cases x <;> simp [inputs,vs,sig,src]

theorem not_carry (A : Part n) (j : Fin (steps A + 1)) :
    old (src A) ∉ carry A j := by
  cases j using Fin.cases with
  | zero =>
    have h := target_hidden (visit A 0)
    rw [visit_target] at h
    simpa [carry,observed,old] using h
  | succ j => simp [carry,old,fresh,bottleneck]

theorem earlier_only (A : Part n) (j : Fin (steps A + 1)) (i : Fin (steps A))
    (h : bottleneck A i ∈ carry A j) : i.val < j.val := by
  cases j using Fin.cases with
  | zero => simp [carry,observed,bottleneck,old] at h
  | succ k =>
    have he : i = k := by simpa [carry,bottleneck,fresh] using h
    subst k
    exact Nat.lt_succ_self _

def rules (n : ℕ) [NeZero n] : Fragment.Rules (Wire n) where
  see := see
  loop := by
    rintro ((A|x)|(⟨A,i⟩|⟨A,i⟩))
    · exact not_carry A _
    · simpa [see,old,sig] using input_hidden x
    · simp [see,observed,bottleneck,old]
    · change bottleneck A i ∉ insert (fresh A i) (carry A i.castSucc)
      rw [mem_insert]
      rintro (h|h)
      · cases h
      exact lt_irrefl i.val (earlier_only A _ i h)

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.observed, ``Lifted.carry, ``Lifted.see, ``Lifted.target_hidden, ``Lifted.input_hidden, ``Lifted.not_carry, ``Lifted.earlier_only, ``Lifted.rules] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
