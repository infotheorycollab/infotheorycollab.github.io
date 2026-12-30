import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.PolyLog
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Order
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open PPT

theorem positive_rate {p L : ℝ} {N : ℕ} {f : ℝ → ℝ}
    (hp : 0 < p) (hu : p < 1) (hn : 0 < N) (hl : 0 < L)
    (hf : Block N L f) (he : 0 < f p) (h₁ : f 1 = 0)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) p, f x ≤ f p) :
    ((log (f p)-log L)/N)/log 2 ≤ D p := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := hf
  obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc p 1).Nonempty from ⟨p,le_rfl,hu.le⟩) (continuous_expect N c).continuousOn
  have he' := hmax (show p ∈ Set.Icc p 1 from ⟨le_rfl,hu.le⟩)
  have hpos := he.trans_le he'
  have hq' : q < 1 := lt_of_le_of_ne hq.2 (by rintro rfl; exact hpos.ne' h₁)
  apply le_trans _ (monotone_noise hp hq.1 hq')
  have ha : ∀ x ∈ Set.Icc (0:ℝ) 1, expect N c x ≤ expect N c q := by
    intro x hx
    rcases le_total x p with hxp|hxp
    · exact (hm x ⟨hx.1,hxp⟩).trans he'
    exact hmax ⟨hxp,hx.2⟩
  apply le_trans _ (max_expectation hn h hc (hp.trans_le hq.1) hq' hpos ha hl hv)
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub (Real.log_le_log he he') le_rfl) (Nat.cast_nonneg _)) (by positivity)

namespace Design
variable {C ε p : ℝ} (d : Design C ε) {m r N : ℕ}

theorem finite_rate (hp : 0 < p) (hu : p < 1) (hm : 0 < m)
    (hr : m*d.n ≤ r) (hN : m+r+d.total m = N) (hw : p*N ≤ m) :
    ((m*log (2*p) + ((N:ℝ)-m)*log (2*(1-p))
      - (m*(C*log 2)+d.rounding) - (m*ε + log (N+1)))/N)/log 2 ≤ D p := by
  have hr' := (Nat.mul_pos hm d.hn).trans_le hr
  have hb := d.block hr
  rw [hN] at hb
  have hz : d.poly m r 1 = 0 := by simp [poly,factor_zero,zero_pow hr'.ne']
  have hi := positive_rate hp hu (by omega) (by positivity) hb (d.poly_pos hp hu m r) hz
    (fun x hx => d.poly_compare hp hu hx.1 hx.2 hm (by rw [hN];exact hw))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hi
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub ?_ le_rfl) (Nat.cast_nonneg _)) (by positivity)) hi
  have he : (N:ℝ)-m = (r:ℝ)+d.total m := by rw [← hN];push_cast;ring
  rw [he]
  exact d.poly_log hp hu m r

end Design
end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.positive_rate, ``Carleman.Design.finite_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
