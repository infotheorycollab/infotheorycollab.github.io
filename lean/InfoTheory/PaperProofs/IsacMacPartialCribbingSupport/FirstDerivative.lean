import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Potential
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Filter
open scoped Topology

def leftSlope (q : ℝ) := (-binEntropy q - log q - (1-q))/log 2

def rightSlope (p q : ℝ) :=
  ((1-q)*(log (1-p)-log p)-q/p+q)/log 2

def slope (p q : ℝ) := if q ≤ p then rightSlope p q else leftSlope q

theorem linear (p q : ℝ) (h : p ≤ q) :
    F p q = binEntropy q / log 2 + leftSlope q * p := by
  rw [symm,ordered h,branch,leftSlope]
  ring

theorem match_slope {q : ℝ} (h : 0 < q) : rightSlope q q = leftSlope q := by
  simp only [rightSlope,leftSlope,binEntropy,log_inv,div_self h.ne']
  ring

theorem has_right {p : ℝ} (h : p ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (fun x => branch x q) (rightSlope p q) p := by
  have h₁ := hasDerivAt_binEntropy h.1.ne' h.2.ne
  have h₂ := Real.hasDerivAt_log h.1.ne'
  have h₃ := (hasDerivAt_id' p).const_sub (1:ℝ)
  convert (((h₁.const_mul (1-q)).sub (h₂.const_mul q)).sub
    (h₃.const_mul q)).div_const (log 2) using 1
  · rfl
  unfold rightSlope
  ring

theorem glue {f g k : ℝ → ℝ} {x c : ℝ} (hg : HasDerivAt g c x)
    (hk : HasDerivAt k c x) (hl : ∀ t ≤ x, f t = g t) (hr : ∀ t ≥ x, f t = k t) :
    HasDerivAt f c x := by
  have a : HasDerivWithinAt f c (Iic x) x :=
    hg.hasDerivWithinAt.congr hl (hl x le_rfl)
  have b : HasDerivWithinAt f c (Ici x) x :=
    hk.hasDerivWithinAt.congr hr (hr x le_rfl)
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using a.union b

theorem has_slope {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (fun x => F x q) (slope p q) p := by
  have hl : HasDerivAt (fun x => binEntropy q/log 2 + leftSlope q*x) (leftSlope q) p := by
    simpa using ((hasDerivAt_id' p).const_mul (leftSlope q)).const_add (binEntropy q/log 2)
  unfold slope
  rcases lt_trichotomy p q with h|h|h
  · rw [if_neg h.not_ge]
    exact hl.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun x hx => linear x q (le_of_lt hx))
  · subst q
    rw [if_pos le_rfl]
    exact glue (hl.congr_deriv (match_slope hp.1).symm) (has_right hp p)
      (fun x hx => linear x p hx) (fun _ hx => ordered hx)
  · rw [if_pos h.le]
    exact (has_right hp q).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun _ hx => ordered (le_of_lt hx))

open Lean in
run_cmd do
  for n in #[``linear, ``match_slope, ``has_right, ``glue, ``has_slope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
