import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenWindow

/-! A stationary concatenation of iid finite blocks. The probability
of each descriptor-position pair equals the descriptor's ordinary
probability divided by the mean length. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

structure Blocks (X : Type) [Fintype X] where
  fresh : ProbDist X
  last : X → ℕ
  read : X → ℕ → Bool

variable {X : Type} [Fintype X] (B : Blocks X)

abbrev Blocks.State := Σ x, Fin (B.last x + 1)

def Blocks.mean := av B.fresh (fun x => (B.last x:ℝ) + 1)

lemma Blocks.mean_pos : 0 < B.mean := by
  apply lt_of_lt_of_le zero_lt_one
  unfold Blocks.mean
  calc
    1 = av B.fresh (fun _ => 1) := (av_const _ _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (by simp) (B.fresh.nonneg x)

def Blocks.stationary : ProbDist B.State where
  pmf z := B.fresh.pmf z.1 / B.mean
  nonneg z := div_nonneg (B.fresh.nonneg _) B.mean_pos.le
  sum_one := by
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      ← mul_div_assoc,← sum_div]
    conv_lhs => arg 1; enter [2,x]; rw [mul_comm]
    exact div_self B.mean_pos.ne'

lemma Blocks.average (f : B.State → ℝ) :
    av B.stationary f = av B.fresh (fun x => ∑ i, f ⟨x,i⟩) / B.mean := by
  unfold av
  rw [Fintype.sum_sigma]
  simp only [Blocks.stationary,div_mul_eq_mul_div,← sum_div,mul_sum]

def Blocks.start (x : X) : B.State := ⟨x,0⟩

def Blocks.next (z : B.State) : ProbDist B.State := by
  classical
  exact if h : z.2.val < B.last z.1 then
    diracDist ⟨z.1,⟨z.2.val+1,by omega⟩⟩
  else B.fresh.map B.start

lemma Blocks.move (x : X) (i : Fin (B.last x)) (f : B.State → ℝ) :
    av (B.next ⟨x,i.castSucc⟩) f = f ⟨x,i.succ⟩ := by
  classical
  simp [Blocks.next,i.isLt,diracDist,av]
  rfl

lemma Blocks.restart (x : X) (f : B.State → ℝ) :
    av (B.next ⟨x,Fin.last (B.last x)⟩) f = av B.fresh (fun y => f (B.start y)) := by
  simp only [Blocks.next,Fin.val_last,lt_self_iff_false,↓reduceDIte]
  unfold av
  rw [← sum_pmf_mul_comp]

lemma Blocks.invariant (f : B.State → ℝ) :
    av B.stationary (fun z => av (B.next z) f) = av B.stationary f := by
  rw [B.average,B.average]
  congr 1
  have he (x : X) :
      (∑ i : Fin (B.last x+1), av (B.next ⟨x,i⟩) f) =
      (∑ i : Fin (B.last x+1), f ⟨x,i⟩) - f (B.start x) +
        av B.fresh (fun y => f (B.start y)) := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => f ⟨x,i⟩)]
    simp only [B.move,B.restart,Blocks.start]
    ring
  simp only [he]
  unfold av
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,B.fresh.sum_one]
  ring

def Blocks.chain : HiddenBinary B.State where
  step := B.next
  stat := B.stationary
  emit z := B.read z.1 z.2.val
  fixed := B.invariant

theorem Blocks.bias :
    B.chain.source.bias =
    av B.fresh (fun x => ∑ i : Fin (B.last x+1), spin (B.read x i.val)) / B.mean := by
  rw [HiddenBinary.bias]
  exact B.average _

end
run_cmd do
  for result in #[``Blocks.mean_pos, ``Blocks.average, ``Blocks.move, ``Blocks.restart,
      ``Blocks.invariant, ``Blocks.bias] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
