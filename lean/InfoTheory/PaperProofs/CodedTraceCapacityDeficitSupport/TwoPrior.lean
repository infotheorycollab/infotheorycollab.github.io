import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Radius
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Complement

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

theorem midpoint_entropy (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (negPLogP x + negPLogP y) / 2 ≤ negPLogP ((x+y)/2) := by
  rw [Known.negPLogP_eq_negMulLog hx, Known.negPLogP_eq_negMulLog hy,
    Known.negPLogP_eq_negMulLog (by positivity : 0 ≤ (x+y)/2)]
  have h := Real.concaveOn_negMulLog.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*x+1/2*y=(x+y)/2 by ring] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  exact le_of_eq (by ring)

/-- Average a prior with its image under a channel symmetry. -/
theorem symmetry_average {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y)
    (i : X ≃ X) (o : Y ≃ Y) (he : ∀ x y, W.trans (i x) (o y) = W.trans x y)
    (P Q : ProbDist X) (h : ∀ x, Q.pmf x = (P.pmf x + P.pmf (i x))/2) :
    W.mutualInfo P ≤ W.mutualInfo Q := by
  have hout (y : Y) : (W.joint Q).snd.pmf y =
      ((W.joint P).snd.pmf y + (W.joint P).snd.pmf (o y))/2 := by
    change (∑ x, Q.pmf x * W.trans x y) =
      ((∑ x, P.pmf x * W.trans x y) + (∑ x, P.pmf x * W.trans x (o y)))/2
    rw [← i.sum_comp (fun x => P.pmf x * W.trans x (o y)), ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by rw [h,he]; ring
  have hH : shannonEntropy (W.joint P).snd ≤ shannonEntropy (W.joint Q).snd := by
    let f := fun y => negPLogP ((W.joint P).snd.pmf y)
    calc
      _ = ∑ y, (f y + f (o y))/2 := by
        rw [← Finset.sum_div,Finset.sum_add_distrib,o.sum_comp f]
        change (∑ y, f y) = _
        ring
      _ ≤ _ := Finset.sum_le_sum fun y _ => by
        rw [hout]
        exact midpoint_entropy _ _ ((W.joint P).snd.nonneg _) ((W.joint P).snd.nonneg _)
  let g := fun x => P.pmf x * ∑ y, negPLogP (W.trans x y)
  have hrow (x) : Q.pmf x * ∑ y, negPLogP (W.trans x y) = (g x + g (i x))/2 := by
    unfold g
    rw [h, ← o.sum_comp (fun y => negPLogP (W.trans (i x) y))]
    simp_rw [he]
    ring
  rw [Known.mutualInfo_eq_entropy_output_sub,Known.mutualInfo_eq_entropy_output_sub]
  simp_rw [hrow,← Finset.sum_div, Finset.sum_add_distrib, i.sum_comp g]
  change _ - (∑ x, g x) ≤ _
  linarith

abbrev TwoWord := Fin 2 → Bool

def word (a b : Bool) : TwoWord := ![a,b]

theorem two_sum (f : TwoWord → ℝ) :
    ∑ x, f x = f (word false false) + f (word false true) +
      f (word true false) + f (word true true) := by
  let e : Bool × Bool ≃ TwoWord := ⟨fun z => word z.1 z.2,fun x => (x 0,x 1),
    fun _ => rfl,fun x => by funext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change f (word true true) + f (word true false) +
    (f (word false true) + f (word false false)) = _
  ring

noncomputable def twoPrior (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : ProbDist TwoWord where
  pmf x := if x 0 = x 1 then a/2 else (1-a)/2
  nonneg x := by split <;> linarith [ha.1,ha.2]
  sum_one := by rw [two_sum]; simp [word]; ring

/-- A maximizing two-bit prior has a representative constant on each
of the two complement orbits. -/
theorem two_symmetric_max (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ) :
    let W := traceDMC q hq hq' T 2
    ∃ a : ℝ, ∃ ha : a ∈ Set.Icc (0:ℝ) 1, W.mutualInfo (twoPrior a ha) = W.capacity := by
  intro W
  obtain ⟨P,hP,_⟩ := capacity_output_radius W
  obtain ⟨o,ho⟩ := trace_complement_equiv q hq hq' T 2
  let i : TwoWord ≃ TwoWord := ⟨fun x j => !(x j), fun x j => !(x j),
    fun x => by simp, fun x => by simp⟩
  let a := P.pmf (word false false) + P.pmf (word true true)
  have hs := P.sum_one
  rw [two_sum] at hs
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨add_nonneg (P.nonneg _) (P.nonneg _),
    by unfold a; linarith [P.nonneg (word false true), P.nonneg (word true false)]⟩
  refine ⟨a, ha, le_antisymm (Known.mutualInfo_le_capacity _ _) ?_⟩
  rw [← hP]
  apply symmetry_average W i o ho
  intro x
  have he : x = word (x 0) (x 1) := by funext j; fin_cases j <;> rfl
  generalize hx : x 0 = u at he
  generalize hy : x 1 = v at he
  rw [he]
  have hf (s t : Bool) : i (word s t) = word (!s) (!t) := by funext j; fin_cases j <;> rfl
  rw [hf]
  cases u <;> cases v <;> simp only [twoPrior,word,Matrix.cons_val_zero,Matrix.cons_val_one,
    Bool.not_true,Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    simp [a, word] at hs ⊢ <;> linarith

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``midpoint_entropy,``symmetry_average,``two_sum,``two_symmetric_max] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
