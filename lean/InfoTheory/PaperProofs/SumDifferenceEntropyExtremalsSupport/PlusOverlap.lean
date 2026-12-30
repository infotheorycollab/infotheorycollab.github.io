import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Heavy
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.AtomBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def hidden (q : Weight) (R : GroupPMF G) := binEnt (q.val^2) - errorTerm q R R

def mainOverlap (q : Weight) (R : GroupPMF G) (r : G) :=
  overlap (2*q.val*(1-q.val)*R.pmf (r+r)) (q.val^2*(R.conv R).pmf (r+r))

theorem plus_hidden (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) {r : G} (hh : 0 < R.pmf r)
    (hne : r+r ≠ 0) :
    mainOverlap q R r ≤ hidden q R ∧
    hidden q R ≤ mainOverlap q R r + 2*q.val^3 + 6*(1-R.pmf r)*q.val^2*(-log q.val) := by
  let P := spike (single q) (mix half R R)
  have hp : P.HasFiniteEntropy :=
    mix_finite _ origin_finite (mix_finite _ hr hr)
  have ha : 0 < 1-q.val^3 := by
    have he := pow_le_pow_left₀ h.le k 3
    linarith
  have hh' := hasFiniteEntropy_conv R R hr hr
  have h₁ := overlap_atom (both q) hp hh' (r+r)
  have h₂ := overlap_except (both q) hp hh' (r+r) ha (by positivity : 0 < q.val^3)
    (by ring)
  have he : (1-(both q).val)*P.pmf (r+r) = 2*q.val*(1-q.val)*R.pmf (r+r) := by
    unfold P
    rw [single_atom, mix_self]
    simp [dirac,hne]
  rw [he] at h₁ h₂
  refine ⟨h₁,?_⟩
  apply h₂.trans
  apply add_le_add
  · apply add_le_add le_rfl
    have ht : (1-(both q).val)*(1-P.pmf (r+r)) ≤ 1 :=
      mul_le_one₀ (sub_le_self _ (both q).property.1) (sub_nonneg.mpr (P.le_one _))
        (sub_le_self _ (P.nonneg _))
    apply (mul_le_of_le_one_left (neg_nonneg.mpr (log_nonpos ha.le
      (sub_le_self _ (by positivity)))) ht).trans
    exact log_loss (by positivity) (by linarith [pow_le_pow_left₀ h.le k 3])
  have hc := (both_atom q hh (show R.pmf r ^ 2 ≤ (R.conv R).pmf (r+r) by
    rw [sq]; exact conv_atom R R r r) h).2.2
  rw [log_pow]
  simp only [both,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hc
    (neg_nonneg.mpr (log_nonpos h.le (by linarith)))]

open Lean in
run_cmd do
  for n in #[``hidden, ``mainOverlap, ``plus_hidden] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
