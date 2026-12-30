import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]


namespace Theta
variable (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)

/-- The extra atom is the entire conditional input distribution after forgetting the index. -/
def forget (l : Layer X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Layer X where
  U := l.U ⊕ Unit
  weight := {
    pmf := Sum.elim (fun u => t * l.weight.pmf u) (fun _ => 1-t)
    nonneg := by
      rintro (u|_)
      · exact mul_nonneg ht.1 (l.weight.nonneg u)
      · exact sub_nonneg.mpr ht.2
    sum_one := by
      simp [Fintype.sum_sum_type,← Finset.mul_sum,l.weight.sum_one] }
  row := Sum.elim l.row (fun _ => l.mix)

lemma forget_formula (l : Layer X) (g : ProbDist X → ℝ) :
    (∑ u, (forget l t ht).weight.pmf u * g ((forget l t ht).row u)) =
    t * (∑ u, l.weight.pmf u * g (l.row u)) + (1-t) * g l.mix := by
  change (∑ u : l.U ⊕ Unit, (forget l t ht).weight.pmf u * g ((forget l t ht).row u)) = _
  rw [Fintype.sum_sum_type]
  simp [forget,Finset.mul_sum,mul_assoc]

lemma forget_mix (l : Layer X) : (forget l t ht).mix = l.mix := by
  have e : (forget l t ht).mix.pmf = l.mix.pmf := by
    funext x
    exact (forget_formula t ht l (fun p => p.pmf x)).trans
      (show t * l.mix.pmf x + (1-t) * l.mix.pmf x = _ by ring)
  generalize (forget l t ht).mix = a, l.mix = b at *
  cases a; cases b
  dsimp only at e
  cases e
  rfl

def blend (l : Tower X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Tower X :=
  { U := l.U, weight := l.weight, inner := fun i => forget (l.inner i) t ht }

lemma outer (l : Tower X) : (blend l t ht).outer = l.outer := by
  simp [Tower.outer,blend,forget_mix]
  rfl

lemma avg (l : Tower X) (A : DMC X Y) :
    (blend l t ht).avg A = t*l.avg A + (1-t)*l.outer.avg A := by
  change (∑ u, l.weight.pmf u * (forget (l.inner u) t ht).avg A) = _
  have e (k : Layer X) : (forget k t ht).avg A = t*k.avg A + (1-t)*A.mutualInfo k.mix :=
    forget_formula t ht k A.mutualInfo
  simp only [e,mul_add,Finset.sum_add_distrib]
  unfold Tower.avg Layer.avg Tower.outer
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma middle (l : Tower X) (A : DMC X Y) : (blend l t ht).middle A = t*l.middle A := by
  rw [Tower.middle,outer,avg,Tower.middle]
  ring

end Theta

theorem theta (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (r : Rate) (l : Tower X)
    (hr : Positive r) (h3 : r.2.2 ≤ l.outer.info C) (h2 : r.2.1 ≤ l.middle B)
    (ha : r.1 + r.2.1 ≤ l.middle B + l.avg A)
    (hb : r.1 + r.2.1 ≤ l.outer.avg A)
    (hc : r.1 + r.2.1 + r.2.2 ≤ A.mutualInfo l.outer.mix) :
    r ∈ supMC A B C := by
  rcases le_or_gt r.1 (l.avg A) with h|h
  · exact ⟨hr,l,h3,h2,h,hb,hc⟩
  have hd : 0 < l.middle B := by linarith [hr.2.1]
  let t := r.2.1 / l.middle B
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hr.2.1 hd.le, (div_le_one hd).mpr h2⟩
  have he : t * l.middle B = r.2.1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨hr,Theta.blend l t ht,?_⟩
  rw [Theta.outer,Theta.middle,he,Theta.avg]
  refine ⟨h3,le_rfl,?_,hb,hc⟩
  linarith [mul_le_mul_of_nonneg_left ha ht.1,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2)]

open Lean in
run_cmd do
  for n in #[``theta] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
