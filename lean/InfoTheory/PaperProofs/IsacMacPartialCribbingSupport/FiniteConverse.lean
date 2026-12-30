import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Cuts
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Reduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

namespace Policy
variable {G H : Type} [Fintype G] [Fintype H]
variable (P : Policy (Record M A n) (Record N B n) X Y G H n)
  (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n)) (l : List (G × H))
  (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
  (a : ProbDist A) (b : ProbDist B)

variable [NeZero n] [Nonempty M] [Nonempty N]

variable {O : Type} [Fintype O] [Nonempty O] (C : Channel A B X Y G H O D E)
open Decode

variable (decoder : ((Fin n → A) × (Fin n → B)) → (Fin n → O) → M × N)

variable [Fintype D] [Fintype E] [Nonempty D] [Nonempty E]

theorem finite_converse (hc : P.causal) (hg : P.g = C.g) (hh : P.h = C.h)
    (r : Fin n → (Fin n → Node (Record M A n) (Record N B n) X Y G H) → Record M A n → D)
    (s : Fin n → (Fin n → Node (Record M A n) (Record N B n) X Y G H) → Record N B n → E)
    {δ ε : ℝ} (hd : loss1 (P.serialized z C) C r ≤ δ) (hk : loss2 (P.serialized z C) C s ≤ ε) :
    Channel.trim (rate M n,rate N n,δ,ε) (P.allowance z C decoder) ∈ C.region (2*n) := by
  obtain ⟨hb,hk'⟩ := P.budgets z C hg hh
  obtain ⟨h1,h2,h3⟩ := P.three_cuts z C decoder hc hg hh
  have h := reduce_block (P.serialized z C) C (P.induced z C.a C.b) r s
    (P.allowance_nonneg z C decoder) hd hk hb.le hk'.le h1 h2 h3 (P.sum_cut z C decoder hc)
  simpa only [turns,List.length_finRange] using h
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.finite_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
