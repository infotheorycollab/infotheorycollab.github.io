import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EmpiricalCost
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n m D L R b : ℕ} [NeZero R] {ρ q w β γ κ δ s T : ℝ}
noncomputable section

theorem rank_average {α β : Type} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β)
    (f r : α → β → ℝ) (a : α → ℝ) (u c h e : ℝ)
    (hf : ∀ x y, f x y ≤ a x + u + c*(2*r x y+h)/2 + e) :
    (∑ x, P.pmf x * ∑ y, Q.pmf y * f x y) ≤
      (∑ x, P.pmf x * a x) + u + c*(2*(∑ x, P.pmf x * ∑ y, Q.pmf y * r x y)+h)/2 + e := by
  have hi (x) := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (hf x y) (Q.nonneg y)
  simp only [mul_add (Q.pmf _),← mul_div_assoc,mul_left_comm (Q.pmf _) c,
    mul_left_comm (Q.pmf _) 2,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.sum_div,ProbDist.sum_one,one_mul] at hi
  have hu := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hi x) (P.nonneg x)
  simp only [mul_add (P.pmf _),← mul_div_assoc,mul_left_comm (P.pmf _) c,
    mul_left_comm (P.pmf _) 2,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.sum_div,ProbDist.sum_one,one_mul] at hu
  exact hu

def rankPrice (hq : q ∈ Interior) (P : ProbDist (Word n)) (D : ℕ) :=
  D*(2*(rawVariation hq P D + 2*disagreement hq P) + 3*D)

theorem empirical_bound (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2) (hq : q ∈ Interior)
    (P : ProbDist (Word n)) (g : Fin b → ℝ) (hw : 0 < w)
    (hD : 0 < D) (hR : (b:ℝ)*R ≤ n*q) (hF : (n:ℝ)*q ≤ b*(R+1:ℝ))
    (ht : ∀ i : Fin b, g i/T = i.val/(b:ℝ))
    (hb : 0 < β) (hg : 0 < γ) (hk : 0 < κ)
    (hv : ((R:ℝ)+b+2)*(1-q) ≤ β^2)
    (hu : ((L:ℝ)+2)*(1-q) ≤ γ^2)
    (hn : (n:ℝ)*q*(1-q) ≤ κ^2)
    (hm : 1 ≤ m) (hs : 0 < s) (hd : 0 ≤ δ)
    (hl : (4*δ/(w*s*R)) * L ≤ 4*ρ^2)
    (C : ℕ → Measure (Joined n b))
    (hc : ∀ k ≤ n, CountBridge k T g (fun a => roundedVector a T w g) (C k)) :
    empiricalCost P hq g T δ s m R L ≤
      (∑ x, P.pmf x * alignment hr hq x) + n*q*(22*ρ^4) +
      (4*δ/(w*s*R))*(2*rankPrice hq P D + feeTotal n b R D L q β γ κ)/2 +
      (2*δ*s⁻¹*b)*(∑ a, (masks hq n).pmf a *
        ∫ z, maxError (roundedVector z.1 T w g,z.2) ∂C (count a)) := by
  have h := rank_average P (masks hq n)
    (fun x v => Profile.alignment (Profile.bridge T g) id δ s (micro b m R L (extract v x)))
    (fun x v => lossRank hq x v D) (alignment hr hq) _ _ _ _
    (fun x v => cost_point hr hr' hq x v g hw hD hR hF ht hb hg hk hv hu hn hm hs hd hl C hc)
  rw [lossRank_mean] at h
  exact h

end

run_cmd do
  for result in #[``rank_average, ``empirical_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
