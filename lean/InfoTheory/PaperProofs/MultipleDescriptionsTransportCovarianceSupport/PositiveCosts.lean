import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositivePost
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorCost

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

open InfoTheory.Bridge

theorem average (P : Post) (f : Bits → ℝ) :
    expCost (law (atom P)) f =
      av P (fun i => (1-pr P i)*f (y i,i) + pr P i*f (!(y i),i)) := by
  unfold expCost
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun i _ => post_expect P i (fun x => f (x,i))

lemma readout (P : Post) (f : Cell → ℝ) :
    expCost (law (atom P)) (f ∘ Prod.snd) = av P f := by
  rw [average]
  congr 1
  funext i; simp; ring

lemma output_law (P : Post) : (law (atom P)).map Prod.snd = law P.1 := by
  apply Tensor.law_ext
  intro i
  let f (j : Cell) : ℝ := if i = j then 1 else 0
  have he := Tensor.map_sum (law (atom P)) Prod.snd f
  change _ = expCost (law (atom P)) (f ∘ Prod.snd) at he
  rw [readout] at he
  simpa [av,f,law,mul_ite] using he

theorem x_prob (P : Post) : ((law (atom P)).map src).pmf true = 1/2+X P := by
  have he := Tensor.map_sum (law (atom P)) src one
  change _ = expCost (law (atom P)) (one ∘ src) at he
  rw [average] at he
  have hf (i : Cell) : (1-pr P i)*(one ∘ src) (y i,i)+pr P i*(one ∘ src) (!(y i),i)
      = one (y i)+sign i*pr P i := by cases ht : y i <;> simp [one,sign,src,ht] <;> ring
  simp_rw [hf] at he
  simpa [Fintype.sum_bool,one,X] using he

theorem x_range (P : Post) : -1/2 ≤ X P ∧ X P ≤ 1/2 := by
  have he := ((law (atom P)).map src).sum_one
  have h₁ := ((law (atom P)).map src).nonneg true
  have h₂ := ((law (atom P)).map src).nonneg false
  rw [Fintype.sum_bool,x_prob] at he
  rw [x_prob] at h₁
  constructor <;> linarith

theorem x_fair (P : Post) : atom P ∈ fixed Global.fair Bool Bool Bool ↔ X P = 0 := by
  constructor
  · intro h
    have := h true
    rw [x_prob, fair_pmf] at this
    linarith
  · intro h
    have he := ((law (atom P)).map src).sum_one
    rw [Fintype.sum_bool,x_prob] at he
    intro v; rw [fair_pmf]
    cases v
    · linarith
    rw [x_prob,h,add_zero]

theorem center_cost (d : ℝ) (P : Post) :
    costs dHam Global.fair (atom P) 2 = d + av P (e d P) := by
  change expCost (law (atom P)) (fun j : Bits => ham j.1 (y j.2)) = _
  unfold e; rw [average, av_sub, av_const]
  have hf (i : Cell) : (1-pr P i)*ham (y i) (y i) + pr P i*ham (!(y i)) (y i) = pr P i := by
    cases y i <;> simp [ham]
  simp only [hf]
  ring

theorem side_cost (d : ℝ) (P : Post) :
    (costs dHam Global.fair (atom P) 3 + costs dHam Global.fair (atom P) 4)/2 =
    star d - dx d P := by
  change (expCost (law (atom P)) (fun j : Bits => ham j.1 j.2.1) +
    expCost (law (atom P)) (fun j : Bits => ham j.1 j.2.2.1))/2 = _
  rw [average,average, ← av_add]
  have he (i : Cell) :
      ((1-pr P i)*ham (y i) i.1 + pr P i*ham (!(y i)) i.1) +
      ((1-pr P i)*ham (y i) i.2.1 + pr P i*ham (!(y i)) i.2.1) =
      2*d + (1-2*d)*k i + 2*((1-k i)*e d P i) := by
    rcases i with ⟨x,z,r⟩
    cases x <;> cases z <;> cases r <;> simp [k,y,ham,e] <;> ring
  simp only [he]
  rw [av_add,av_add,av_const,av_mul,av_mul,star,dx,dy]
  ring

theorem gain_eq (d : ℝ) (P : Post) : improvement d (atom P) = gain d P := by
  rw [improvement, side_cost d, center_cost d, gain]
  ring

open Lean in
run_cmd do
  for n in #[``x_fair, ``output_law, ``center_cost, ``side_cost, ``gain_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
