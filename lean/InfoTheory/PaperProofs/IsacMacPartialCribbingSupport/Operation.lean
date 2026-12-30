import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Book
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FiniteConverse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
    [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

namespace Channel
variable (C : Channel A B X Y G H O D E)

/-- All block lengths are positive. The public node at each time stores
the actual pair of tags and deterministic functions of their past, including
the laws computed from that past. Neither encoder observes receiver noise. -/
def realizes (n : ℕ) [NeZero n] (r s δ ε e : ℝ) :=
  let R := Record (Mail r n) A n
  let S := Record (Mail s n) B n
  ∃ (P : Policy R S X Y G H n) (z : Fin n → Node R S X Y G H)
    (ψ : ((Fin n → A) × (Fin n → B)) → (Fin n → O) → Mail r n × Mail s n)
    (d : Fin n → (Fin n → Node R S X Y G H) → R → D)
    (k : Fin n → (Fin n → Node R S X Y G H) → S → E),
    P.causal ∧ P.g = C.g ∧ P.h = C.h ∧ P.error z C ψ = e ∧
      loss1 (P.serialized z C) C d ≤ δ ∧ loss2 (P.serialized z C) C k ≤ ε

def achievable (x : Point) :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  ∃ δ ε e : ℕ → ℝ, Tendsto δ atTop (𝓝 x.2.2.1) ∧ Tendsto ε atTop (𝓝 x.2.2.2) ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ i : ℕ, C.realizes (i+1) x.1 x.2.1 (δ i) (ε i) (e i)

def capacity : Set Point := closure {x | C.achievable x}
def separated : Set Point := closure (⋃ t, C.region t)

def actualRate (r : ℝ) (n : ℕ) := rate (Mail r n) n

def fanoSlack (n : ℕ) (r s e : ℝ) := 1/(n:ℝ) + e * (actualRate r n + actualRate s n)

theorem block_converse {n : ℕ} [NeZero n] {r s δ ε e : ℝ} (h : C.realizes n r s δ ε e) :
    trim (actualRate r n,actualRate s n,δ,ε) (fanoSlack n r s e) ∈ C.region (2*n) := by
  obtain ⟨P,z,ψ,d,k,hc,hg,hh,rfl,hd,he⟩ := h
  have hf := P.finite_converse z C ψ hc hg hh d k hd he
  have hw (t : ℝ) : 0 < (Fintype.card (Mail t n) : ℝ) := by positivity
  rw [Policy.allowance_eq,Fintype.card_prod,Nat.cast_mul,Bridge.log2_mul_pos (hw r) (hw s),
    add_div,mul_div_assoc,add_div] at hf
  exact hf
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.realizes, ``Channel.achievable, ``Channel.capacity, ``Channel.separated, ``Channel.actualRate, ``Channel.fanoSlack, ``Channel.block_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
