import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.KSMoment

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem arcsin_half_chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    arcsin x ≤ π/3*x := by
  have ha : 0 ≤ π/6 := by positivity
  have hb : π/6 ≤ π := by linarith [pi_pos]
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨ha,hb⟩ (show 0 ≤ 1-2*x by linarith) (show 0 ≤ 2*x by positivity)
    (show 1-2*x+2*x=1 by ring)
  simp only [smul_eq_mul,sin_zero,sin_pi_div_six,mul_zero,zero_add] at h
  rw [arcsin_le_iff_le_sin (by constructor <;> linarith)
    (by constructor <;> nlinarith [pi_pos,mul_nonneg pi_pos.le hx,
      mul_le_mul_of_nonneg_left hu pi_pos.le])]
  convert h using 1 <;> ring_nf

theorem arcsin_neg_chord {x : ℝ} (hl : -1 ≤ x) (hx : x ≤ 0) : arcsin x ≤ x := by
  have h : arcsin x ≤ 0 := by simpa using arcsin_le_arcsin hx
  have hs := sin_le (neg_nonneg.mpr h)
  rw [sin_neg,sin_arcsin hl (by linarith)] at hs
  linarith

def angularFactor := sqrt 5 * π

theorem angular_pos : 0 < angularFactor := by unfold angularFactor; positivity

theorem angular_overlap {T H : ℝ} (ht : 0 ≤ T ∧ T ≤ 1) (hh : 0 ≤ H ∧ H ≤ 5/4) :
    let ρ := -T/sqrt 5 + 2*H/5
    T-H ≤ angularFactor * (arccos ρ / π - 1/2) := by
  intro ρ
  have hs : 0 < sqrt 5 := by positivity
  have hs' : sqrt 5 ≤ 9/4 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have hs'' : 1 ≤ sqrt 5 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have hx : 0 ≤ T/sqrt 5 := div_nonneg ht.1 hs.le
  have hx' : T/sqrt 5 ≤ 1 := (div_le_iff₀ hs).mpr (by linarith [ht.2])
  have hl : -1 ≤ ρ := by unfold ρ; rw [neg_div]; linarith [hh.1]
  have hu : ρ ≤ 1/2 := by unfold ρ; rw [neg_div]; linarith [hh.2]
  have hsρ : sqrt 5 * ρ = -T + 2*sqrt 5*H/5 := by unfold ρ; field_simp
  have he : angularFactor * (arccos ρ / π - 1/2) = -(sqrt 5 * arcsin ρ) := by
    rw [angularFactor,arccos]
    have := pi_pos
    field_simp
    ring
  rw [he]
  rcases le_total ρ 0 with h|h
  · linarith only [hsρ,mul_le_mul_of_nonneg_left (arcsin_neg_chord hl h) hs.le,
      mul_le_mul_of_nonneg_right hs' hh.1,hh.1]
  · have hc : π*sqrt 5 ≤ 15/2 := by
      have ht' := mul_le_mul pi_lt_d2.le hs' hs.le (by norm_num)
      linarith
    have ha := mul_le_mul_of_nonneg_left (arcsin_half_chord h hu) hs.le
    linarith only [ha,congrArg (fun x : ℝ => π*x) hsρ,
      mul_le_mul_of_nonneg_right hc hh.1,mul_le_mul_of_nonneg_right pi_gt_three.le ht.1]

end
open Lean Elab Command in
run_cmd do
  for result in #[``arcsin_half_chord,``angular_overlap,``arcsin_neg_chord,``angular_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {K : ℕ}
abbrev RivalVector (K : ℕ) := Fin K → ℝ

def rivalEnergy (w : RivalVector K) := ∑ k, (w k)^2
def rivalOverlap (w v : RivalVector K) := ∑ k, w k*v k

structure ValidRival (i : Fin K) (w : RivalVector K) : Prop where
  self : w i = 0
  range : ∀ k, 0 ≤ w k ∧ w k ≤ 1/2
  energy : rivalEnergy w ≤ 5/4

def ownWeight (w : RivalVector K) := sqrt (1-2/5*rivalEnergy w)

def rivalEmbedding (i : Fin K) (w : RivalVector K) : RivalVector K :=
  fun k => (if k = i then ownWeight w else 0) - sqrt (2/5)*w k

theorem own_weight {i : Fin K} {w : RivalVector K} (hw : ValidRival i w) :
    (ownWeight w)^2 = 1-2/5*rivalEnergy w ∧ 1/sqrt 5 ≤ ownWeight w * sqrt (2/5) := by
  have h : 1/2 ≤ 1-2/5*rivalEnergy w := by linarith [hw.energy]
  have h₁ : (ownWeight w)^2 = 1-2/5*rivalEnergy w := sq_sqrt (by linarith)
  refine ⟨h₁,?_⟩
  have hs : (1/sqrt 5)^2 ≤ (ownWeight w * sqrt (2/5))^2 := by
    rw [div_pow,one_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num),h₁]
    linarith
  exact le_of_sq_le_sq hs (by unfold ownWeight; positivity)

theorem embedding_unit {i : Fin K} {w : RivalVector K} (hw : ValidRival i w) :
    rivalEnergy (rivalEmbedding i w) = 1 := by
  have he (k : Fin K) : (rivalEmbedding i w k)^2 =
      (if k=i then (ownWeight w)^2 else 0) + (2/5)*(w k)^2 := by
    by_cases h : k=i
    · simp [h,rivalEmbedding,hw.self]
    · simp only [rivalEmbedding,ite_eq_right h,zero_sub,neg_sq,zero_add,mul_pow,sq_sqrt (show (0:ℝ) ≤ 2/5 by norm_num)]
  unfold rivalEnergy
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [(own_weight hw).1,rivalEnergy] <;> ring

theorem embedding_inner {i j : Fin K} (hij : i ≠ j)
    (w v : RivalVector K) :
    rivalOverlap (rivalEmbedding i w) (rivalEmbedding j v) =
      -(ownWeight w * sqrt (2/5))*v i - (ownWeight v * sqrt (2/5))*w j + 2/5*rivalOverlap w v := by
  have he (k : Fin K) : rivalEmbedding i w k * rivalEmbedding j v k =
      (if k = i then -(ownWeight w * sqrt (2/5))*v i else 0) -
      (if k = j then (ownWeight v * sqrt (2/5))*w j else 0) + 2/5*(w k*v k) := by
    have hp : (sqrt (2/5))^2 = 2/5 := sq_sqrt (by norm_num)
    by_cases hi : k=i
    · subst k
      simp only [rivalEmbedding,ite_true,ite_eq_right hij]
      linear_combination w i * v i * hp
    by_cases hj : k=j
    · subst k
      simp only [rivalEmbedding,ite_true,ite_eq_right hij.symm]
      linear_combination w j * v j * hp
    simp only [rivalEmbedding,ite_eq_right hi,ite_eq_right hj]
    linear_combination w k * v k * hp
  unfold rivalOverlap
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

theorem rival_chord {i j : Fin K} {w v : RivalVector K} (hij : i ≠ j)
    (hw : ValidRival i w) (hv : ValidRival j v) :
    w j + v i - rivalOverlap w v ≤ angularFactor *
      (arccos (rivalOverlap (rivalEmbedding i w) (rivalEmbedding j v))/π-1/2) := by
  have hh : 0 ≤ rivalOverlap w v ∧ rivalOverlap w v ≤ 5/4 := by
    refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hw.range k).1 (hv.range k).1,?_⟩
    have he : 2*rivalOverlap w v ≤ rivalEnergy w + rivalEnergy v := by
      unfold rivalEnergy rivalOverlap
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (w k-v k)]
    linarith [hw.energy,hv.energy]
  have ht : 0 ≤ w j+v i ∧ w j+v i ≤ 1 := by
    constructor <;> linarith [(hw.range j).1,(hw.range j).2,(hv.range i).1,(hv.range i).2]
  refine (angular_overlap ht hh).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (div_le_div_of_nonneg_right (arccos_le_arccos ?_) pi_pos.le) le_rfl) angular_pos.le)
  rw [embedding_inner hij]
  have h₁ := mul_le_mul_of_nonneg_right (own_weight hw).2 (hv.range i).1
  have h₂ := mul_le_mul_of_nonneg_right (own_weight hv).2 (hw.range j).1
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``embedding_unit,``embedding_inner,``rival_chord,``own_weight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {K : ℕ}

def rivalInterference (j : Fin K) (w : RivalVector K) := rivalEnergy w - w j ^ 2

def rivalDeficit (τ t : ℝ) := if t < 1/2 then t+τ-1 else 0

def rivalCost (τ : ℝ) (j : Fin K) (w : RivalVector K) :=
  (rivalDeficit τ (w j))^2 + rivalInterference j w

theorem interference_bound {i j : Fin K} {w v : RivalVector K}
    (hw : ValidRival i w) (hv : ValidRival j v) :
    2*rivalOverlap w v ≤ rivalInterference j w + rivalInterference i v := by
  have hs : 2*rivalOverlap w v + (w j)^2 + (v i)^2 ≤ rivalEnergy w + rivalEnergy v := by
    have h₁ : (w j)^2 = ∑ k, if k=j then (w k)^2 else 0 := by simp
    have h₂ : (v i)^2 = ∑ k, if k=i then (v k)^2 else 0 := by simp
    rw [h₁,h₂,rivalOverlap,rivalEnergy,rivalEnergy,Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hi : k = i
    · subst k
      simp [hw.self]
    by_cases hj : k = j
    · subst k
      simp [hv.self]
    simp only [ite_eq_right hi,ite_eq_right hj]
    nlinarith [sq_nonneg (w k-v k)]
  unfold rivalInterference
  linarith

theorem rival_deficit_gain {τ t : ℝ} (hτ : 0 ≤ τ) :
    1 - 2*τ ≤ 2*t+(rivalDeficit τ t)^2 := by
  unfold rivalDeficit
  split
  · nlinarith [sq_nonneg (t+τ)]
  · rename_i h
    nlinarith

theorem rival_cost_gain {i j : Fin K} {w v : RivalVector K} (hij : i ≠ j)
    (hw : ValidRival i w) (hv : ValidRival j v) {τ : ℝ} (hτ : 0 ≤ τ) :
    1-2*τ ≤ angularFactor *
      (arccos (rivalOverlap (rivalEmbedding i w) (rivalEmbedding j v))/π-1/2) +
      (rivalCost τ j w+rivalCost τ i v)/2 := by
  unfold rivalCost
  linarith only [interference_bound hw hv,rival_deficit_gain (t:=w j) hτ,
    rival_deficit_gain (t:=v i) hτ,rival_chord hij hw hv]

end
open Lean Elab Command in
run_cmd do
  for result in #[``interference_bound,``rival_cost_gain,``rival_deficit_gain] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
