import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem mixture_root {u v e P : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : 0 ≤ e) (hP : P ≤ u+e*v) : sqrt P ≤ sqrt u + sqrt e * sqrt v := by
  refine sqrt_le_iff.mpr ⟨by positivity,hP.trans ?_⟩
  rw [add_sq,sq_sqrt hu,mul_pow,sq_sqrt he,sq_sqrt hv]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem mixture_overlap {u v e f P Q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (h₀ : 0 ≤ P) (hP : P ≤ u+e*v) (hQ : Q ≤ v+f*u) :
    sqrt (P*Q) ≤ 2*sqrt (u*v) + sqrt e*v + sqrt f*u := by
  rw [sqrt_mul h₀,sqrt_mul hu]
  refine (mul_le_mul (mixture_root hu hv he.1 hP) (mixture_root hv hu hf.1 hQ)
    (sqrt_nonneg _) (by positivity)).trans ?_
  have h : sqrt e*sqrt f ≤ 1 := by
    rw [← sqrt_mul he.1]
    exact sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [he.2,hf.2,hf.1]⟩
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sqrt_nonneg u) (sqrt_nonneg v)),
    congrArg (fun x => sqrt e*x) (sq_sqrt hv),congrArg (fun x => sqrt f*x) (sq_sqrt hu)]

theorem suffix_overlap {p e f : ℝ} (hp : 0 < p ∧ p < 1)
    (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    {l : ℕ} (P Q : Word l → ℝ) (h₀ : ∀ y, 0 ≤ P y)
    (hP : ∀ y, P y ≤ wordKernel p (fun _ => true) y + e*wordKernel p (fun _ => false) y)
    (hQ : ∀ y, Q y ≤ wordKernel p (fun _ => false) y + f*wordKernel p (fun _ => true) y) :
    ∑ y, sqrt (P y*Q y) ≤ 2*exp (-(l:ℝ)*bscB p) + sqrt e + sqrt f := by
  have h := word_nonneg (m:=l) ⟨hp.1.le,hp.2.le⟩
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun y _ =>
    mixture_overlap (h _ _) (h _ _) he hf (h₀ y) (hP y) (hQ y))).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,antipodal_overlap hp,word_mass,word_mass,mul_one,mul_one]

theorem root_average {Ω : Type} [Fintype Ω] (w e : Ω → ℝ) (hw : ∀ y, 0 ≤ w y)
    (he : ∀ y, 0 ≤ e y) (hm : ∑ y, w y = 1) :
    ∑ y, w y*sqrt (e y) ≤ sqrt (∑ y, w y*e y) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hw (fun y => mul_nonneg (hw y) (he y))
  rw [hm,sqrt_one,one_mul] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro y _
  rw [sqrt_mul (hw y),← mul_assoc,mul_self_sqrt (hw y)]

end
open Lean Elab Command in
run_cmd do
  for result in #[``suffix_overlap,``root_average] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
