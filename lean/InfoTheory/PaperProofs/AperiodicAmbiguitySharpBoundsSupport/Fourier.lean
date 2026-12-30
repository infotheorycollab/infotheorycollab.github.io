module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Fourier obstruction. The same auxiliary derivative controls the whole
first period, on both sides of the maximum. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real

def symbol (x : ℝ) := (6*x-8*sin x+2*x*cos x)/x^3
def aux (x : ℝ) := (3-x^2)*sin x-3*x*cos x

theorem positive_aux {x : ℝ} (hx : x ∈ Set.Icc 0 π) : 0 ≤ aux x := by
  let h := fun t => sin t - t*cos t
  have hh (t : ℝ) : HasDerivAt h (t*sin t) t := by
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
    ring
  have h₁ : MonotoneOn h (Set.Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (show Continuous h by unfold h; fun_prop).continuousOn
      (fun t _ => (hh t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he := interior_subset ht
    rw [(hh t).deriv]
    exact mul_nonneg he.1 (sin_nonneg_of_nonneg_of_le_pi he.1 he.2)
  have ha (t : ℝ) : HasDerivAt aux (t * h t) t := by
    have ht := hasDerivAt_id' t
    convert (((hasDerivAt_const t (3 : ℝ)).sub (ht.pow 2)).mul (hasDerivAt_sin t)).sub
      ((ht.const_mul 3).mul (hasDerivAt_cos t)) using 1
    · rfl
    simp only [Pi.sub_apply, Pi.pow_apply]
    unfold h
    ring
  have h₂ : MonotoneOn aux (Set.Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (show Continuous aux by unfold aux; fun_prop).continuousOn
      (fun t _ => (ha t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he := interior_subset ht
    rw [(ha t).deriv]
    exact mul_nonneg he.1 (by simpa [h] using h₁ ⟨le_rfl, pi_pos.le⟩ he he.1)
  simpa [aux] using h₂ ⟨le_rfl,pi_pos.le⟩ hx hx.1

theorem symbol_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt symbol (16*cos (x/2)*aux (x/2)/x^4) x := by
  have hi := hasDerivAt_id' x
  have hd := (((hi.const_mul 6).sub ((hasDerivAt_sin x).const_mul 8)).add
    ((hi.const_mul 2).mul (hasDerivAt_cos x))).div (hi.pow 3) (pow_ne_zero _ hx.ne')
  convert hd using 1
  · rfl
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  have hs : sin x = 2*sin (x/2)*cos (x/2) := by
    simpa only [show 2*(x/2)=x by ring] using sin_two_mul (x/2)
  have hc : cos x = 2*cos (x/2)^2-1 := by
    simpa only [show 2*(x/2)=x by ring] using cos_two_mul (x/2)
  unfold aux
  rw [hs,hc]
  field_simp
  ring

theorem symbol_pi : symbol π = 4/π^2 := by
  simp [symbol]
  field_simp
  ring

theorem symbol_le {x : ℝ} (hx : 0 < x) : symbol x ≤ 4/π^2 := by
  have hc : ContinuousOn symbol (Set.Ioi 0) :=
    fun t ht => (symbol_derivative ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ symbol (Set.Ioi 0) :=
    fun t ht => (symbol_derivative ht).differentiableAt.differentiableWithinAt
  by_cases h : x ≤ π
  · have ht : Set.Ioc 0 π ⊆ Set.Ioi 0 := fun _ ht => ht.1
    have hm : MonotoneOn symbol (Set.Ioc 0 π) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (hc.mono ht)
        (hd.mono (interior_subset.trans ht))
      intro t h₁
      obtain ⟨h₂,h₃⟩ := interior_subset h₁
      rw [(symbol_derivative h₂).deriv]
      have ha := positive_aux (x := t/2) ⟨by linarith,by linarith⟩
      have hb := cos_nonneg_of_mem_Icc (x := t/2) ⟨by linarith,by linarith⟩
      positivity
    rw [← symbol_pi]
    exact hm ⟨hx,h⟩ ⟨pi_pos,le_rfl⟩ h
  by_cases h' : x ≤ 2*π
  · have ht : Set.Icc π (2*π) ⊆ Set.Ioi 0 := fun _ ht => pi_pos.trans_le ht.1
    have hm : AntitoneOn symbol (Set.Icc π (2*π)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono ht)
        (hd.mono (interior_subset.trans ht))
      intro t h₁
      obtain ⟨h₂,h₃⟩ := interior_subset h₁
      have h₄ := pi_pos.trans_le h₂
      rw [(symbol_derivative h₄).deriv]
      have ha := positive_aux (x := t/2) ⟨by linarith,by linarith⟩
      have hb := cos_nonpos_of_pi_div_two_le_of_le (x := t/2) (by linarith) (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hb) ha)
        (by positivity)
    rw [← symbol_pi]
    exact hm ⟨le_rfl,by linarith [pi_pos]⟩ ⟨by linarith,h'⟩ (by linarith)
  have h₅ : 5 < x := by linarith [pi_gt_three]
  calc
    _ ≤ (8*x+8)/x^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [neg_one_le_sin x, cos_le_one x]
    _ ≤ 48/125 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ x-5 by linarith) (show 0 ≤ x^2 + 5*x by positivity)]
    _ ≤ 4/π^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pi_lt_d2,pi_pos]

def base (t : ℝ) := 2*(1-t)^2-(1-t)

def cosine (x : ℝ) := 2*∫ t in (0 : ℝ)..1, base t * cos (x*t)

theorem cosine_eval {x : ℝ} (hx : x ≠ 0) : cosine x = symbol x := by
  let G := fun t : ℝ => ((x^2 * base t - 4)*sin (x*t) + x*(4*t-3)*cos (x*t))/x^3
  have h (t : ℝ) : HasDerivAt G (base t * cos (x*t)) t := by
    have hi := hasDerivAt_id' t
    have hh := hi.const_mul x
    have hb : HasDerivAt base (4*t-3) t := by
      have ht := (hasDerivAt_const t (1 : ℝ)).sub hi
      convert ((ht.pow 2).const_mul 2).sub ht using 1
      · rfl
      simp only [Pi.sub_apply]
      ring
    convert ((((hb.const_mul (x^2)).sub_const 4).mul hh.sin).add
      ((((hi.const_mul 4).sub_const 3).const_mul x).mul hh.cos)).div_const (x^3) using 1
    field_simp
    ring
  unfold cosine
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous (fun t => base t * cos (x*t)) by unfold base; fun_prop).intervalIntegrable _ _)]
  simp [G,symbol,base]
  ring

theorem cosine_zero : cosine 0 = 1/3 := by
  let G := fun x : ℝ => x-3*x^2/2+2*x^3/3
  have h (t : ℝ) : HasDerivAt G (base t) t := by
    have hi := hasDerivAt_id' t
    convert (hi.sub (((hi.pow 2).const_mul 3).div_const 2)).add
      (((hi.pow 3).const_mul 2).div_const 3) using 1
    unfold base
    ring
  simp only [cosine, zero_mul, cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous base by unfold base; fun_prop).intervalIntegrable _ _)]
  norm_num [G]

theorem cosine_max : cosine π = 4/π^2 ∧ ∀ x : ℝ, cosine x ≤ 4/π^2 := by
  refine ⟨(cosine_eval pi_ne_zero).trans symbol_pi, ?_⟩
  intro x
  rcases lt_trichotomy x 0 with h|h|h
  · rw [show cosine x = cosine (-x) by simp [cosine, neg_mul], cosine_eval (by linarith)]
    exact symbol_le (by linarith)
  · rw [h, cosine_zero, le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_d2, pi_pos]
  · rw [cosine_eval h.ne']
    exact symbol_le h

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
