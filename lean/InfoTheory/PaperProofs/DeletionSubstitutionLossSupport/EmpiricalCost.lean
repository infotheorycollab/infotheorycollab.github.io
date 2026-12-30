import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FeeTotal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n m D L R b : ℕ} [NeZero R] {ρ q w β γ κ δ s T : ℝ}
noncomputable section

def empiricalCost (P : ProbDist (Word n)) (hq : q ∈ Interior) (g : Fin b → ℝ)
    (T δ s : ℝ) (m R L : ℕ) [NeZero R] :=
  ∑ x, P.pmf x * ∑ v, (masks hq n).pmf v *
    Profile.alignment (Profile.bridge T g) id δ s (micro b m R L (extract v x))

theorem cost_point (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2) (hq : q ∈ Interior)
    (x v : Word n) (g : Fin b → ℝ) (hw : 0 < w)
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
    Profile.alignment (Profile.bridge T g) id δ s (micro b m R L (extract v x)) ≤
      alignment hr hq x + n*q*(22*ρ^4) +
      (4*δ/(w*s*R)) * (2*lossRank hq x v D + feeTotal n b R D L q β γ κ)/2 +
      (2*δ*s⁻¹*b)*(∑ a, (masks hq n).pmf a *
        ∫ z, maxError (roundedVector z.1 T w g,z.2) ∂C (count a)) := by
  have h := lower_compare hr hr' hq hd hs (micro b m R L (extract v x)) x C hc
    (fun a => price q T w δ s g x a (extract v x) R L) (fun _ _ a d ha hd' =>
      compare_jump x a d _ g hw hq ha hd' hR hm hs hd hl)
  refine h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  unfold price
  simp only [mul_left_comm ((masks hq n).pmf _) (4*δ/(w*s*R)),← Finset.mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (fee_bound hq x v g hw hD hR hF ht hb hg hk hv hu hn) (by positivity)) (by norm_num)

end

run_cmd do
  for result in #[``cost_point] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
