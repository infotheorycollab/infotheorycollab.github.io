import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PushPair
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Alphabet
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open scoped Classical
variable {α β γ G : Type} [Fintype α] [Fintype β]

def symbols (e : α → ℤ) : Finset ℤ :=
  Finset.univ.image (fun p : Bool × (α × α) => label p.1 (squareMap e p.2))

def letter (e : α → ℤ) (s : Bool) (p : α × α) : symbols e :=
  ⟨label s (squareMap e p),Finset.mem_image.mpr ⟨(s,p),Finset.mem_univ _,rfl⟩⟩

theorem letters_entropy (e : α → ℤ) (s : Bool) (U : ProbDist (α × α)) :
    nats (U.map (letter e s)) = ((pushLaw U (squareMap e)).map (label s)).entropy := by
  rw [← push_entropy _ (show Function.Injective (fun x : symbols e => (x:ℤ)) from
    Subtype.val_injective),push_finite_map,push_comp]
  rfl

theorem letters_increment (e : α → ℤ) (he : Function.Injective e) (s : Bool) (P : ProbDist α) :
    nats ((P.prod P).map (letter e s)) - nats P = increment s (pushLaw P e) := by
  rw [letters_entropy,push_product,increment_law,push_entropy P he]

theorem translate_letters (e : α → ℤ) (he : Function.Injective e) :
    ∃ D : ℤ, 0 ≤ D ∧ ∃ b : α → ℤ, Function.Injective b ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ D) ∧ ∀ s, Represents b s (letter e s) := by
  let M := ∑ i, |e i|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2*M,by linarith,fun i => e i + M,fun _ _ h => he (add_right_cancel h),?_,?_⟩
  · intro i
    have h : |e i| ≤ M := Finset.single_le_sum (f := fun j => |e j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  intro s x y
  rw [← Subtype.val_inj]
  change _ ↔ label s (e x.1,e x.2) = label s (e y.1,e y.2)
  cases s <;> simp [label] <;> omega

open Lean in
run_cmd do
  for n in #[``symbols, ``letter, ``letters_entropy, ``letters_increment, ``translate_letters] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
