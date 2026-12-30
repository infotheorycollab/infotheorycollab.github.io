import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenPath

/-! The hidden-chain distribution immediately after a fixed state. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section
variable {X : Type} [Fintype X] (H : HiddenBinary X) {n : ℕ}

def HiddenBinary.after (x : X) (w : Words n) :=
  av (H.step x) (fun y => (H.future n y).pmf w)

lemma HiddenBinary.after_nonneg (x : X) (w : Words n) :
    0 ≤ H.after x w :=
  sum_nonneg fun y _ => mul_nonneg ((H.step x).nonneg y) ((H.future n y).nonneg _)

lemma HiddenBinary.after_stat (w : Words n) :
    av H.stat (fun x => H.after x w) = (H.source.law n).pmf w :=
  H.fixed (fun y => (H.future n y).pmf w)

lemma HiddenBinary.after_sum (x : X) (w : Words n) :
    ∑ b : Bool, H.after x (Fin.snoc w b : Words (n+1)) = H.after x w := by
  have hs (y : X) : ∑ b, (H.future (n+1) y).pmf (Fin.snoc w b) = (H.future n y).pmf w := by
    have ht := sum_pmf_mul_comp (H.future (n+1) y) (front n)
      (fun z => if z = w then (1:ℝ) else 0)
    rw [H.future_front,← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp,
      Fintype.sum_prod_type] at ht
    have e (u : Words n) (b : Bool) : front n (Fin.snoc u b) = u := by funext i; simp [front]
    simpa [e] using ht
  unfold HiddenBinary.after av
  rw [sum_comm]
  simp only [← mul_sum,hs]

lemma HiddenBinary.after_zero (x : X) (w : Words n) (b : Bool) (h : H.after x w = 0) :
    H.after x (Fin.snoc w b : Words (n+1)) = 0 := by
  refine le_antisymm ?_ (H.after_nonneg _ _)
  rw [← h,← H.after_sum x w]
  exact single_le_sum (f := fun a : Bool => H.after x (Fin.snoc w a : Words (n+1)))
    (fun a _ => H.after_nonneg _ _) (mem_univ b)

def HiddenBinary.Predicts (w : Words n) (b : Bool) (p : ℝ) : Prop :=
  ∀ x, H.after x (Fin.snoc w b : Words (n+1)) = H.after x w * p

lemma HiddenBinary.predict_longer (w : Words (n+1)) (b : Bool) (p : ℝ)
    (h : H.Predicts (back n w) b p) : H.Predicts w b p := by
  have hz : (Fin.snoc w b : Words (n+2)) 0 = w 0 := by
    rw [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,Fin.snoc_castSucc]
  have he : back (n+1) (Fin.snoc w b) = Fin.snoc (back n w) b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Fin.snoc w b : Words (n+2)) (Fin.last (n+1)) = _
      simp
    change (Fin.snoc w b : Words (n+2)) j.succ.castSucc = _
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]; rfl
  intro x
  unfold HiddenBinary.after av
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [H.pmf_step,H.pmf_step y w,hz,he,mul_assoc]
  split
  · exact congrArg (fun a => (H.step x).pmf y * a) (h y)
  simp

lemma HiddenBinary.predict_stat (w : Words n) (b : Bool) (p : ℝ)
    (h : H.Predicts w b p) :
    (H.source.law (n+1)).pmf (Fin.snoc w b) = (H.source.law n).pmf w * p := by
  rw [← H.after_stat,← H.after_stat]
  unfold HiddenBinary.Predicts at h
  simp only [av,h,← mul_assoc,sum_mul]

end
run_cmd do
  for result in #[``HiddenBinary.after_nonneg, ``HiddenBinary.after_stat, ``HiddenBinary.after_sum, ``HiddenBinary.after_zero,
      ``HiddenBinary.predict_longer, ``HiddenBinary.predict_stat] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
