import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalSymmetry

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Structure InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open InfoTheory.Bridge
open scoped Classical

def orRate (p d : ℝ) := 2 - binaryEntropy p + 2 * binaryEntropy (p-d) -
  (negPLogP (1-p) + negPLogP d + negPLogP d + negPLogP (p-2*d))

namespace OrLaw
abbrev Row := Bool × Bool
def join (i : Row) := i.1 || i.2
def lift (i : Row) : Bits := (join i,i.1,i.2,join i)

structure Params (p d : ℝ) : Prop where
  low : 2*d ≤ p
  high : p ≤ 1/2
  pos : 0 ≤ d

variable {p d : ℝ}

def rho (h : Params p d) : ProbDist Row where
  pmf i := if i.1 then (if i.2 then p-2*d else d) else (if i.2 then d else 1-p)
  nonneg := by
    rintro ⟨a,b⟩;cases a <;> cases b <;> simp <;> linarith [h.low,h.high,h.pos]
  sum_one := by simp [Fintype.sum_prod_type]; ring

def row (h : Params p d) : Atom :=
  let P := (rho h).map lift
  ⟨P.pmf,P.nonneg,P.sum_one⟩

lemma row_map (h : Params p d) : law (row h) = (rho h).map lift := rfl

lemma row_H (h : Params p d) {A : Type} [Fintype A] (f : Bits → A) :
    H (law (row h)) f = H (rho h) (f ∘ lift) := by
  rw [H,row_map,map_comp_eq];rfl

lemma pair_H (h : Params p d) :
    H (law (row h)) (pair fst snd) =
    negPLogP (1-p) + negPLogP d + negPLogP d + negPLogP (p-2*d) := by
  have he : H (rho h) (pair fst snd ∘ lift) = shannonEntropy (rho h) :=
    shannonEntropy_map_equiv (Equiv.refl _) _
  rw [row_H,he]
  simp [shannonEntropy,rho,Fintype.sum_prod_type]
  ring

lemma H_bool (P : ProbDist Bool) : shannonEntropy P = binaryEntropy (P.pmf true) := by
  have hs := P.sum_one
  rw [Fintype.sum_bool] at hs
  rw [shannonEntropy,Fintype.sum_bool,binaryEntropy,
    show P.pmf false = 1-P.pmf true by linarith]

lemma src_mass (h : Params p d) : ((law (row h)).map src).pmf true = p := by
  rw [row_map,map_comp_eq]
  simp [ProbDist.map,rho,lift,src,join,Fintype.sum_prod_type]
  ring

lemma fair_row (h : Params p d) (he : p = 1/2) : row h ∈ fixed fair Bool Bool Bool := by
  have hs := ((law (row h)).map src).sum_one
  rw [Fintype.sum_bool,src_mass] at hs
  intro x;rw [fair_pmf]
  cases x
  · linarith
  rw [src_mass,he]

lemma left_H (h : Params p d) : H (law (row h)) fst = binaryEntropy (p-d) := by
  rw [row_H,H,H_bool]
  congr 1
  simp [ProbDist.map,rho,lift,fst,Fintype.sum_prod_type]
  ring

lemma right_H (h : Params p d) : H (law (row h)) snd = binaryEntropy (p-d) := by
  rw [row_H,H,H_bool]
  congr 1
  simp [ProbDist.map,rho,lift,snd,Fintype.sum_prod_type]
  ring

lemma central (h : Params p d) : given (law (row h)) src Prod.snd = 0 := by
  rw [given,row_H,row_H,sub_eq_zero]
  apply H_eq
  intro i j
  simp [lift,pair,src]
  <;> tauto

lemma sum_cost (h : Params p d) : costs dHam fair (row h) 5 = orRate p d := by
  have he : H (law (row h)) src = binaryEntropy p := by rw [H,H_bool,src_mass]
  simp [costs,fair_entropy,central,left_H,right_H,pair_H,he,orRate]
  ring

lemma swap_row (h : Params p d) : push swap (row h) = row h := by
  have he : (rho h).map Prod.swap = rho h := by
    unfold ProbDist.map
    congr 1
    funext i
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;> simp [Fintype.sum_prod_type,rho]
  have hf : swap ∘ lift = lift ∘ Prod.swap := by
    funext i; simp [swap,lift,src,fst,snd,ctr,join,Bool.or_comm]
  have hg : law (push swap (row h)) = law (row h) := by
    rw [law_push,row_map,map_comp_eq,hf,← map_comp_eq,he]
  exact Subtype.ext (congrArg ProbDist.pmf hg)

lemma indiv (h : Params p d) : costs dHam fair (row h) 0 = costs dHam fair (row h) 1 := by
  have he := swap_cost (row h)
  dsimp only at he
  rw [swap_row] at he
  exact congrFun he 0

lemma row_cost (h : Params p d) (f : Bits → ℝ) :
    expCost (law (row h)) f = ∑ i, (rho h).pmf i * f (lift i) := by
  rw [row_map]
  unfold expCost
  simp only [ProbDist.map,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

lemma center_loss (h : Params p d) : costs dHam fair (row h) 2 = 0 := by
  change expCost (law (row h)) (fun i => ham (src i) (ctr i)) = 0
  rw [row_cost]
  simp [lift,src,ctr,ham]

lemma left_loss (h : Params p d) : costs dHam fair (row h) 3 = d := by
  change expCost (law (row h)) (fun i => ham (src i) (fst i)) = d
  rw [row_cost]
  simp [lift,src,fst,ham,rho,join,Fintype.sum_prod_type]

lemma right_loss (h : Params p d) : costs dHam fair (row h) 4 = d := by
  change expCost (law (row h)) (fun i => ham (src i) (snd i)) = d
  rw [row_cost]
  simp [lift,src,snd,ham,rho,join,Fintype.sum_prod_type]

lemma feasible (h : Params p d) (k : Fin 6) :
    costs dHam fair (row h) k ≤ cap (sym (orRate p d) 0 d) k := by
  have he := individual_sum (row h)
  have hi := indiv h
  rw [sum_cost] at he
  fin_cases k <;> norm_num [cap,sym,left_loss,right_loss,center_loss,sum_cost] <;> linarith

end OrLaw
open Lean in
run_cmd do
  for n in #[``OrLaw.fair_row, ``OrLaw.sum_cost, ``OrLaw.swap_row, ``OrLaw.feasible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
