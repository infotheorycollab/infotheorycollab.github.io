import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SoftPosterior
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ObserverScore
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record Known.Operational Bridge Decode
open scoped Classical
namespace Xor.Frame
variable {n : ℕ} {K O : Type} [Fintype K] [Fintype O] [Nonempty K]
  (F : Frame n)

abbrev Result (N L O : Type) (n : ℕ) := L → Record N Bool n → (Fin n → Bool) → O

def recv₁ (v : Result F.N F.L O n) (z : Record F.M Bool n × Record F.N Bool n) :=
  v (F.c.label z.1 z.2) z.2 z.1.1
def recv₂ (v : Result F.M F.L O n) (z : Record F.M Bool n × Record F.N Bool n) :=
  v (F.c.label z.1 z.2) z.1 z.2.1

def law₁ (f : F.M → K) (v : Result F.N F.L O n) :=
  (F.left.prod F.right).map (fun z => (f z.1.2,F.recv₁ v z))
def law₂ (f : F.N → K) (v : Result F.M F.L O n) :=
  (F.left.prod F.right).map (fun z => (f z.2.2,F.recv₂ v z))

def best₁ (f : F.M → K) (v : Result F.N F.L O n) : Observer F.N F.L K n :=
  fun l y a => Strategy.guess (F.law₁ f v) (v l y a)
def best₂ (f : F.N → K) (v : Result F.M F.L O n) : Observer F.M F.L K n :=
  fun l x b => Strategy.guess (F.law₂ f v) (v l x b)

theorem supp₁ (f : F.M → K) (v : Result F.N F.L O n) (x y)
    (hx : 0 < F.left.pmf x) (hy : 0 < F.right.pmf y) :
    0 < (F.best₁ f v (F.c.label x y) y x.1).pmf (f x.2) :=
  Strategy.guess_pos (F.law₁ f v) (f x.2,F.recv₁ v (x,y))
    ((mul_pos hx hy).trans_le (side_lower (F.left.prod F.right)
      (fun z => (f z.1.2,F.recv₁ v z)) (x,y)))

theorem supp₂ (f : F.N → K) (v : Result F.M F.L O n) (x y)
    (hx : 0 < F.left.pmf x) (hy : 0 < F.right.pmf y) :
    0 < (F.best₂ f v (F.c.label x y) x y.1).pmf (f y.2) :=
  Strategy.guess_pos (F.law₂ f v) (f y.2,F.recv₂ v (x,y))
    ((mul_pos hx hy).trans_le (side_lower (F.left.prod F.right)
      (fun z => (f z.2.2,F.recv₂ v z)) (x,y)))

theorem left_map {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) :
    (p.prod q).map Prod.fst = p := by
  rw [map_fst_eq_fst]
  apply probDist_eq_of_pmf
  intro i
  simp [ProbDist.fst,ProbDist.prod,← mul_sum,q.sum_one]

theorem right_map {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) :
    (p.prod q).map Prod.snd = q := by
  rw [map_snd_eq_snd]
  apply probDist_eq_of_pmf
  intro i
  simp [ProbDist.snd,ProbDist.prod,← sum_mul,p.sum_one]

theorem gain₁_eq (f : F.M → K) (v : Result F.N F.L O n) :
    mutualInfo (F.law₁ f v) = F.gain₁ f (F.best₁ f v) := by
  have h := Strategy.predict_identity (F.left.prod F.right) (f ∘ Prod.snd ∘ Prod.fst) (F.recv₁ v)
  dsimp only at h
  rw [← map_comp_eq,← map_comp_eq,left_map, left,source,right_map,prod_mean] at h
  exact h

theorem gain₂_eq (f : F.N → K) (v : Result F.M F.L O n) :
    mutualInfo (F.law₂ f v) = F.gain₂ f (F.best₂ f v) := by
  have h := Strategy.predict_identity (F.left.prod F.right) (f ∘ Prod.snd ∘ Prod.snd) (F.recv₂ v)
  dsimp only at h
  rw [← map_comp_eq,← map_comp_eq,right_map,right,source,right_map,prod_mean] at h
  exact h
end Xor.Frame
open Lean in
run_cmd do
  for n in #[``Xor.Frame.recv₁, ``Xor.Frame.recv₂, ``Xor.Frame.law₁, ``Xor.Frame.law₂, ``Xor.Frame.best₁, ``Xor.Frame.best₂, ``Xor.Frame.supp₁, ``Xor.Frame.supp₂, ``Xor.Frame.left_map, ``Xor.Frame.right_map, ``Xor.Frame.gain₁_eq, ``Xor.Frame.gain₂_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
