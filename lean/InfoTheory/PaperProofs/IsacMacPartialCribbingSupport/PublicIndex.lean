import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Transcript
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Dialogue
open Record
variable {M N L : Type} [Fintype M] [Fintype N] {n : ℕ} {u : List Bool}
variable (c : Dialogue (Record M A n) (Record N B n) L u)

theorem index_mix [NeZero n] (z : Fin n → Point) :
    mix ProbDist.uniform z =
      ((∑ i, (z i).1) / n, (∑ i, (z i).2.1) / n,
       (∑ i, (z i).2.2.1) / n, (∑ i, (z i).2.2.2) / n) := by
  ext <;> simp [mix,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    ProbDist.uniform,div_eq_mul_inv,← mul_sum,mul_comm] <;> rw [← sum_mul,mul_comm]

variable [NeZero n] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

theorem random_coordinate (a : ProbDist A) (b : ProbDist B) (m : ProbDist M) (k : ProbDist N)
    (d : A → B → D → ℝ) (e : B → A → E → ℝ)
    (r : Fin n → L → Record M A n → D) (s : Fin n → L → Record N B n → E) :
    let p := source a n m
    let q := source b n k
    ∃ z, protocol d e u.length a b z ∧
      z.1 = (∑ i : Fin n, expect (fun x _ _ => shannonEntropy (x.map (symbol i))) c p q) / n ∧
      z.2.1 = (∑ i : Fin n, expect (fun _ y _ => shannonEntropy (y.map (symbol i))) c p q) / n ∧
      z.2.2.1 ≤ (∑ i, average p q (fun x y => d (x.1 i) (y.1 i) (r i (label c x y) x))) / n ∧
      z.2.2.2 ≤ (∑ i, average p q (fun x y => e (y.1 i) (x.1 i) (s i (label c x y) y))) / n := by
  intro p q
  have h (i : Fin n) := coordinate c (source a n m) (source b n k)
    (symbol i) (symbol i) d e (r i) (s i)
  simp_rw [symbol_law] at h
  choose z hz hx hy hd he using h
  refine ⟨mix ProbDist.uniform z,⟨n,ProbDist.uniform,z,fun i => ⟨u,rfl,hz i⟩,rfl⟩,?_⟩
  rw [index_mix]
  exact ⟨congrArg (· / (n:ℝ)) (sum_congr rfl fun i _ => hx i),
    congrArg (· / (n:ℝ)) (sum_congr rfl fun i _ => hy i),
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => hd i) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => he i) (Nat.cast_nonneg _)⟩
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.index_mix, ``Dialogue.random_coordinate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
