import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagFee
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JumpAll
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {n k N D L R b i r : ℕ} {q t w β γ κ δ s T : ℝ}
noncomputable section

theorem wrap_sum (R L : ℕ) (hk : 0 < κ) :
    ∑ r ∈ Finset.range R, (if r < R-L then (0:ℝ) else 2*κ) ≤ L*(2*κ) := by
  let f (r : ℕ) := if r < R-L then (0:ℝ) else 2*κ
  have h₁ : ∑ r ∈ Finset.range (R-L), f r = 0 :=
    Finset.sum_eq_zero fun _ hr => if_pos (Finset.mem_range.mp hr)
  have h₂ : ∑ r ∈ Finset.range (R-(R-L)), f (R-L+r) = (R-(R-L):ℕ)*(2*κ) := by
    simp [f]
  have he := Finset.sum_range_add f (R-L) (R-(R-L))
  rw [Nat.add_sub_of_le (Nat.sub_le R L),h₁,h₂,zero_add] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))

def feeTotal (n b R D L : ℕ) (q β γ κ : ℝ) :=
  (b:ℝ)*R*penalty n D q β γ + b*(L*(2*κ))

theorem fee_bound (hq : q ∈ Interior) (x v : Word n) (g : Fin b → ℝ) (hw : 0 < w)
    (hD : 0 < D) (hR : (b:ℝ)*R ≤ n*q) (hF : (n:ℝ)*q ≤ b*(R+1:ℝ))
    (ht : ∀ i : Fin b, g i/T = i.val/(b:ℝ))
    (hb : 0 < β) (hg : 0 < γ) (hk : 0 < κ)
    (hv : ((R:ℝ)+b+2)*(1-q) ≤ β^2)
    (hu : ((L:ℝ)+2)*(1-q) ≤ γ^2)
    (hn : (n:ℝ)*q*(1-q) ≤ κ^2) :
    (∑ u, (masks hq n).pmf u *
      ∑ i : Fin b, cellFee q (g i/T) w x u (extract v x) R L i.val) ≤
      2*lossRank hq x v D + feeTotal n b R D L q β γ κ := by
  let f := clippedMean hq x (extract v x) D (b*R)
  have hf (j : ℕ) : (∑ i : Fin b, ∑ r : Fin R, f (i.val*R+r.val+j)) ≤ lossRank hq x v D := by
    have he := grid_flatten R b (fun y => f (y+j))
    have hu := he.trans_le (clipped_shift hq x v D (b*R) j (by rwa [Nat.cast_mul]))
    simpa only [← Fin.sum_univ_eq_sum_range] using hu
  have h₀ := hf 0
  simp only [Nat.add_zero] at h₀
  have hi (i : Fin b) : (∑ u, (masks hq n).pmf u *
      cellFee q (g i/T) w x u (extract v x) R L i.val) ≤
      (∑ r : Fin R, f (i.val*R+r.val)) + (∑ r : Fin R, f (i.val*R+r.val+L)) +
      R*penalty n D q β γ + L*(2*κ) := by
    obtain ⟨ht',hp⟩ := grid_position hq i.isLt hR hF
    simp only [cellFee,ht,Finset.mul_sum]
    rw [Finset.sum_comm]
    have h := Finset.sum_le_sum (s := Finset.univ) fun r : Fin R => fun _ =>
      lagFee_mean hq x (extract v x) hw hD i.isLt r.isLt hR hF ht' hp hb hg hk hv hu hn
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have hw' := wrap_sum R L hk
    rw [← Fin.sum_univ_eq_sum_range] at hw'
    exact h.trans (add_le_add le_rfl hw')
  rw [show (∑ u, (masks hq n).pmf u * ∑ i : Fin b, cellFee q (g i/T) w x u (extract v x) R L i.val) =
      ∑ i : Fin b, ∑ u, (masks hq n).pmf u * cellFee q (g i/T) w x u (extract v x) R L i.val by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    feeTotal]
  linarith only [h₀,hf L]

end

run_cmd do
  for result in #[``wrap_sum, ``fee_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
