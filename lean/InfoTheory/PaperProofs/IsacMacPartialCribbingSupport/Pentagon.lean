import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Predict
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SideEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Known.Operational
open scoped Classical
namespace Strategy
variable {M N K L Y : Type} [Fintype M] [Nonempty M] [Fintype N] [Nonempty N]
  [Fintype K] [Fintype L] [Fintype Y] [Nonempty Y]
  (p : ProbDist M) (q : ProbDist N) (u : M → K) (v : N → L)
  (W : K × L → ProbDist Y) (d : Y → M × N)

def mistake := expectation (p.prod q) (W ∘ Prod.map u v) (fun x y => miss (d y) x)

def slack := 1 + mistake p q u v W d * log2 (Fintype.card (M × N))

def pentagon (a : ProbDist K) (b : ProbDist L) (W : K × L → ProbDist Y)
    (x y z : ℝ) :=
  x ≤ gain (a.prod b) W Prod.snd + z ∧ y ≤ gain (a.prod b) W Prod.fst + z ∧
  x+y ≤ gain (a.prod b) W (fun _ => ()) + z

theorem rates : pentagon (p.map u) (q.map v) W (shannonEntropy p) (shannonEntropy q)
    (slack p q u v W d) := by
  have hi (S : Type) (f : M × N → S) : Function.Injective fun x => (f x,id x) :=
    fun _ _ he => congrArg Prod.snd he
  have a := encoding_fano (p.prod q) (Prod.map u v) W Prod.snd
    (Prod.map (fun _ => ()) id) id d (fun z => v z.2) (hi _ _) (fun _ => rfl)
  have b := encoding_fano (p.prod q) (Prod.map u v) W Prod.fst
    (Prod.map id (fun _ => ())) id d (fun z => u z.1) (hi _ _) (fun _ => rfl)
  have c := encoding_fano (p.prod q) (Prod.map u v) W (fun _ => ())
    (fun _ => ()) id d (fun _ => ()) (hi _ _) (fun _ => rfl)
  rw [← Decode.hidden,hidden_prod,all_seen,add_zero,Decode.hidden,shannonEntropy_map_const,sub_zero] at a
  rw [← Decode.hidden,hidden_prod,all_seen,zero_add,Decode.hidden,shannonEntropy_map_const,sub_zero] at b
  rw [Bridge.shannonEntropy_prod,shannonEntropy_map_const,sub_zero] at c
  simp only [independent_map,add_assoc] at a b c
  exact ⟨a,b,c⟩
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.mistake, ``Strategy.slack, ``Strategy.pentagon, ``Strategy.rates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
