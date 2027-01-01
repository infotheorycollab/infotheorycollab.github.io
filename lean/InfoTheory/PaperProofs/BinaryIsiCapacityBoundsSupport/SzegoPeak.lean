module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact maximization of the scalar order-one dicode bound. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds.SzegoPeak

def G (t s : ℝ) :=
  let a := 1+t^2+2*s^2*(1-t^2)
  let b := 2*t+2*s^2*(1-t^2)
  (1/2)*Real.log ((a+Real.sqrt (a^2-b^2))/2)

def peak (s : ℝ) := 1+2*s^2/(1+2*s)

theorem sharp {s t : ℝ} (hs : 0 < s) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
    G t s ≤ Real.log (peak s) ∧
      (G t s = Real.log (peak s) ↔ t = -1/(1+2*s)) := by
  let a := 1+t^2+2*s^2*(1-t^2)
  let b := 2*t+2*s^2*(1-t^2)
  let R := Real.sqrt ((1+t)^2 + 4*s^2*(1+t)*(1-t))
  let z := (1-t+R)/2
  have hp : 0 < 1+t := by linarith only [ht.1]
  have hm : 0 < 1-t := sub_pos.mpr ht.2
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = (1+t)^2 + 4*s^2*(1+t)*(1-t) :=
    Real.sq_sqrt (by positivity)
  have hz : 0 < z := by unfold z; positivity
  have hk : 0 < peak s := by unfold peak; positivity
  have hrad : Real.sqrt (a^2-b^2) = (1-t)*R := by
    have e : a^2-b^2 = ((1-t)*R)^2 := by
      rw [mul_pow, hR2]
      unfold a b
      ring
    rw [e, Real.sqrt_sq (mul_nonneg hm.le hR)]
  have hg : G t s = Real.log z := by
    change 1/2 * Real.log ((a+Real.sqrt (a^2-b^2))/2) = _
    have hw : (a + (1-t)*R)/2 = z^2 := by
      unfold z a
      linarith only [hR2]
    rw [hrad, hw, Real.log_pow]
    norm_num
    ring
  have hgap : (2*peak s-(1-t))^2-R^2 = (2*s*(t+1/(1+2*s)))^2 := by
    rw [hR2]
    unfold peak
    field_simp
    ring
  have htgt : 0 < 2*peak s-(1-t) := by
    unfold peak
    linarith only [hp, show 0 < 2*s^2/(1+2*s) by positivity]
  rw [hg]
  constructor
  · apply Real.log_le_log hz
    have hle : R ≤ 2*peak s-(1-t) :=
      (sq_le_sq₀ hR htgt.le).mp (by linarith only [hgap, sq_nonneg (2*s*(t+1/(1+2*s)))])
    unfold z
    linarith only [hle]
  constructor
  · intro he
    have hz' : z = peak s := Real.log_injOn_pos hz hk he
    have hr : R = 2*peak s-(1-t) := by unfold z at hz'; linarith only [hz']
    rw [hr, sub_self] at hgap
    have hu := (mul_eq_zero.mp (sq_eq_zero_iff.mp hgap.symm)).resolve_left
      (show 2*s ≠ 0 by positivity)
    rw [neg_div]
    linarith only [hu]
  · intro he
    have hzero : t+1/(1+2*s) = 0 := by rw [he]; ring
    rw [hzero, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hgap
    have heq := (sq_eq_sq₀ htgt.le hR).mp (sub_eq_zero.mp hgap)
    exact congrArg Real.log (show z = peak s by unfold z; linarith only [heq])

theorem maximum {s : ℝ} (hs : 0 < s) :
    IsGreatest ((fun t => G t s) '' Set.Ioo (-1:ℝ) 1) (Real.log (peak s)) := by
  have hd : 0 < 1+2*s := by positivity
  have ht : -1/(1+2*s) ∈ Set.Ioo (-1:ℝ) 1 :=
    ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩
  refine ⟨⟨_, ht, (sharp hs ht).2.mpr rfl⟩, ?_⟩
  rintro _ ⟨t, h, rfl⟩
  exact (sharp hs h).1

theorem quartic {s : ℝ} (hs : 0 < s)
    (cubic : ∀ {x : ℝ}, 0 < x →
      Real.log x ≤ (x-1) - (x-1)^2/2 + (x-1)^3/3) :
    Real.log (peak s) < 2*s^2-4*s^3+6*s^4 := by
  have hk : 0 < peak s := by unfold peak; positivity
  apply lt_of_le_of_lt (cubic hk)
  have e : (2*s^2-4*s^3+6*s^4 -
      ((peak s-1) - (peak s-1)^2/2 + (peak s-1)^3/3))*(1+2*s)^3 =
      8*s^5+112/3*s^6+48*s^7 := by
    unfold peak
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ (1+2*s)^3 by positivity)
  rw [e]
  positivity

/-- Avoid the false pointwise b ≥ max 0 t when t < 0. -/
theorem clipped {t b : ℝ} (hb : t ≤ b) :
    (max 0 t)*b ≥ (max 0 t)^2 ∧
      b^2 - (max 0 t)^2 ≥ (b-max 0 t)^2 := by
  rcases le_total t 0 with h|h
  · simp [max_eq_left h]
  rw [max_eq_right h]
  have hmul := mul_nonneg h (sub_nonneg.mpr hb)
  constructor <;> linarith only [hmul]

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds.SzegoPeak
