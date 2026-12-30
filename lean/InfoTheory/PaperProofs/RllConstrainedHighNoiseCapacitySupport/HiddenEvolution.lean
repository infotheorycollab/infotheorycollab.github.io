import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalChain

/-! Powers of the hidden transition kernel, including their action
on actual observed pairs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {X : Type} [Fintype X] (H : HiddenBinary X)

open scoped Classical in
def HiddenBinary.evolve : ℕ → X → ProbDist X
  | 0, x => diracDist x
  | k+1, x => mixLaw (H.step x) (HiddenBinary.evolve k)

def HiddenBinary.act (k : ℕ) (f : X → ℝ) (x : X) :=
  av (H.evolve k x) f

lemma HiddenBinary.act_zero (f : X → ℝ) (x : X) :
    H.act 0 f x = f x := by
  classical
  simp [HiddenBinary.act,HiddenBinary.evolve,diracDist,av]

lemma HiddenBinary.act_succ (k : ℕ) (f : X → ℝ) (x : X) :
    H.act (k+1) f x = av (H.step x) (H.act k f) := by
  unfold HiddenBinary.act
  rw [HiddenBinary.evolve,av_mixLaw]

lemma HiddenBinary.act_add (j k : ℕ) (f : X → ℝ) (x : X) :
    H.act (j+k) f x = H.act j (H.act k f) x := by
  induction j generalizing x with
  | zero => rw [zero_add,H.act_zero]
  | succ j ih =>
    rw [Nat.succ_add,H.act_succ,H.act_succ j]
    exact congrArg (av (H.step x)) (funext ih)

lemma HiddenBinary.act_stat (k : ℕ) (f : X → ℝ) :
    av H.stat (H.act k f) = av H.stat f := by
  induction k with
  | zero => simp [show H.act 0 f = f from funext (H.act_zero f)]
  | succ k ih =>
    rw [show H.act (k+1) f = fun x => av (H.step x) (H.act k f) from
      funext (H.act_succ k f),H.fixed,ih]

lemma HiddenBinary.at_lag (k : ℕ) (x : X) (f : Bool → ℝ) :
    av (H.future (k+1) x) (fun w => f (bitAt k w)) = H.act k (fun y => f (H.emit y)) x := by
  induction k generalizing x with
  | zero =>
    have he (b : Bool) (w : Words 0) : bitAt 0 (Fin.cons b w : Words 1) = b := rfl
    simp only [H.cons,he,av_const,H.act_zero]
  | succ k ih =>
    have he (b : Bool) (w : Words (k+1)) :
        bitAt (k+1) (Fin.cons b w : Words (k+2)) = bitAt k w := by
      simp [bitAt,show (⟨k+1,by omega⟩ : Fin (k+2)) = (Fin.last k).succ from rfl]
      rfl
    rw [H.cons,H.act_succ]
    simp only [he,ih]

lemma HiddenBinary.pair_law (k : ℕ) (f : Bool → Bool → ℝ) :
    av (H.source.law (k+1)) (fun w => f (bitAt 0 w) (bitAt k w)) =
      av H.stat (fun x => H.act k (fun y => f (H.emit x) (H.emit y)) x) := by
  change av (mixLaw H.stat (H.future (k+1))) _ = _
  rw [av_mixLaw]
  congr 1
  funext x
  rw [← H.at_lag k x (f (H.emit x)),H.cons,H.cons]
  have he (b : Bool) (w : Words k) : bitAt 0 (Fin.cons b w : Words (k+1)) = b := rfl
  simp only [he]

variable (B : Blocks X)

lemma Blocks.inside_act (k : ℕ) (f : B.State → ℝ) (x : X) (i : Fin (B.last x+1))
    (hi : i.val+k ≤ B.last x) :
    B.chain.act k f ⟨x,i⟩ = f ⟨x,⟨i.val+k,Nat.lt_succ_of_le hi⟩⟩ := by
  induction k generalizing i with
  | zero => exact B.chain.act_zero f _
  | succ k ih =>
    let j : Fin (B.last x) := ⟨i.val,by omega⟩
    rw [B.chain.act_succ]
    exact (B.move x j (B.chain.act k f)).trans (by
      rw [ih j.succ (by change i.val+1+k ≤ B.last x; omega)]
      exact congrArg (fun t => f ⟨x,t⟩) (Fin.ext (by simp [j]; omega)))

lemma Blocks.beyond_act (k : ℕ) (f : B.State → ℝ) (x : X) (i : Fin (B.last x+1))
    (hi : B.last x < i.val+k) :
    B.chain.act k f ⟨x,i⟩ =
      av B.fresh (fun y => B.chain.act (i.val+k-(B.last x+1)) f (B.start y)) := by
  let d := B.last x - i.val
  let r := i.val+k-(B.last x+1)
  have hd : i.val+d = B.last x := by unfold d; omega
  have he : k = d+(r+1) := by unfold r; omega
  calc
    B.chain.act k f ⟨x,i⟩ = B.chain.act (d+(r+1)) f ⟨x,i⟩ := congrArg (fun a => B.chain.act a f ⟨x,i⟩) he
    _ = B.chain.act (r+1) f ⟨x,Fin.last (B.last x)⟩ := by
      rw [B.chain.act_add,B.inside_act d _ _ _ hd.le]
      exact congrArg (fun t => B.chain.act (r+1) f ⟨x,t⟩) (Fin.ext hd)
    _ = _ := by rw [B.chain.act_succ]; exact B.restart x _

end
run_cmd do
  for result in #[``HiddenBinary.act_zero, ``HiddenBinary.act_succ, ``HiddenBinary.act_add, ``HiddenBinary.act_stat,
      ``HiddenBinary.at_lag, ``HiddenBinary.pair_law, ``Blocks.inside_act, ``Blocks.beyond_act] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
