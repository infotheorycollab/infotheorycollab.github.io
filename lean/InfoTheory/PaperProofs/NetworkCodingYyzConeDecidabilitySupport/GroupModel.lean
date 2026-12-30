import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Contraction

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

/-- Each receiver is represented by its demanded coordinate and the set of
messages available as side information. Repeated requests are idempotent. -/
structure IC (n : ℕ) where
  w : Fin n → ℕ
  pos : ∀ i, 0 < w i
  bc : ℕ
  hbc : 0 < bc
  demands : Finset (Fin n × Finset (Fin n))

namespace IC

variable {n : ℕ} (I : IC n)
def lift (A : Finset (Fin n)) : Finset (Fin (n+1)) := A.map Fin.castSuccEmb
def before (h : Space (n+1)) (A : Finset (Fin n)) := h (lift A)
def after (h : Space (n+1)) (A : Finset (Fin n)) := contract (Fin.last n) h (lift A)

def feasible (h : Space (n+1)) (r : ℝ) :=
  InAlmostEntropicCone (n+1) h ∧
  before h univ = ∑ i, before h {i} ∧
  (∀ i, (I.w i:ℝ)*r ≤ before h {i} ∧ before h {i} ≤ (I.w i:ℝ)*I.bc) ∧
  h {Fin.last n} ≤ I.bc ∧
  (∀ p ∈ I.demands, after h (insert p.1 p.2) = after h p.2)

def outerRates : Set ℝ := {r | 0 ≤ r ∧ ∃ h, I.feasible h r}

/-- Arbitrary finite independent message alphabets and a common broadcast
alphabet. Decodability means the side information and broadcast determine
each demanded message on the entire Cartesian product. -/
structure Code where
  X : Fin n → Type
  [fx : ∀ i, Fintype (X i)]
  [nx : ∀ i, Nonempty (X i)]
  B : Type
  [fb : Fintype B]
  [nb : Nonempty B]
  enc : (∀ i, X i) → B
  valid : ∀ p ∈ I.demands, ∀ x y, enc x = enc y →
    (∀ i ∈ p.2, x i = y i) → x p.1 = y p.1

attribute [instance] Code.fx Code.nx Code.fb Code.nb

def zeroRates : Set ℝ := {r | 0 ≤ r ∧
  ∀ ε : ℝ, 0 < ε → ∃ (C : I.Code) (a : ℝ), 0 < a ∧
    (∀ i, (I.w i:ℝ)*r - ε ≤ a*log2 (Fintype.card (C.X i))) ∧
    (∀ i, a*log2 (Fintype.card (C.X i)) ≤ (I.w i:ℝ)*I.bc + ε) ∧
    a*log2 (Fintype.card C.B) ≤ I.bc + ε}

def zero := sSup I.zeroRates
def outer := sSup I.outerRates

theorem zero_mem : 0 ∈ I.zeroRates := by
  refine ⟨le_rfl,?_⟩
  intro ε hε
  let C : I.Code := {
    X := fun _ => Unit
    B := Unit
    enc := fun _ => ()
    valid := by intros; exact Subsingleton.elim _ _ }
  refine ⟨C,1,one_pos,?_,?_,?_⟩
  · intro i
    simp [C,log2,hε.le]
  · intro i
    simp [C,log2]
    positivity
  simp [C,log2]
  positivity

end IC

open Lean in
run_cmd do
  for n in #[``IC.feasible, ``IC.outerRates, ``IC.zeroRates, ``IC.zero_mem] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
