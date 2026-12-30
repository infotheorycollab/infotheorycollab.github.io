import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainAdjusted
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainMass
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RightTaylor

/-! Exchange real right derivatives and the entropy series, then subtract the zero total of each nonconstant mass coefficient. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey
open Singular (normalizedKL rightCoeff jet totalKL klTerm interval_deriv)
open Set hiding center

def divergence (a : Direction) := totalKL (ratio a)

variable {a : Direction}

theorem divergence_coeff (ha : Admissible a.val) (m : ℕ) :
    HasSum (fun n => (coefficient (normalizedKL (ratio a) n) m).re)
      (rightCoeff (divergence a) m) := by
  obtain ⟨r,K,L,ε,hr,hb⟩ := regularity ha m
  have hz : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  obtain ⟨u,hu,hd⟩ := hb.majorant m le_rfl
  have hs := hu.of_norm_bounded (fun n => hd n 0 hz)
  have he := hb.series (convex_Icc _ _) (uniqueDiffOn_Icc hr) m le_rfl 0 hz
  rw [interval_deriv _ _ hr] at he
  have hh : HasSum (fun n => jet (normalizedKL (ratio a)) m n 0)
      (iteratedDerivWithin m (divergence a) (Ici 0) 0) := by
    exact he.symm ▸ hs.hasSum
  rw [rightCoeff,div_eq_mul_inv]
  refine (hh.mul_right (m.factorial:ℝ)⁻¹).congr_fun (fun n => ?_)
  rw [jet,Complex.ofReal_zero,coefficient,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem adjusted_sum (ha : Admissible a.val) (m : ℕ) :
    HasSum (fun n => fairRun.mass n*(adjusted (ratio a n) (m+1)).re)
      (rightCoeff (divergence a) (m+1)) := by
  have ht := (divergence_coeff ha (m+1)).sub (Complex.hasSum_re (mass_coeff ha m))
  rw [Complex.zero_re,sub_zero] at ht
  refine ht.congr_fun (fun n => ?_)
  have he : normalizedKL (ratio a) n = fun z =>
      (fairRun.mass n:ℂ)*((ratio a n * (Complex.log ∘ ratio a n)) z) := by
    ext z : 1
    simp [normalizedKL,klTerm,fairRun,mul_assoc]
  rw [he,adjusted]
  have hw (f : ℂ → ℂ) : coefficient (fun z => (fairRun.mass n:ℂ)*f z) (m+1) =
      (fairRun.mass n:ℂ)*coefficient f (m+1) := by
    rw [coefficient,coefficient,iteratedDeriv_const_mul_field,mul_left_comm]
  rw [hw,Complex.sub_re,Complex.mul_re,Complex.mul_re]
  simp [mul_sub]

open Lean in
run_cmd do
  for nm in #[``divergence_coeff,``adjusted_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
