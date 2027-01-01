module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
open Real

/-- Upper bound on binary infidelity, as supplied by data processing. -/
def closeEffect (p q η : ℝ) : Prop :=
  p ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
    1 - η ≤ √p * √q + √(1-p) * √(1-q)

theorem closeEffect.swap {p q η : ℝ} (h : closeEffect p q η) : closeEffect q p η :=
  ⟨h.2.1, h.1, by simpa only [mul_comm] using h.2.2⟩

theorem root_shift {p q η : ℝ} (h : closeEffect p q η) :
    (√p - √q)^2 ≤ 2 * η := by
  rcases h with ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,h⟩
  nlinarith only [h, sq_sqrt hp, sq_sqrt hq, sq_sqrt (sub_nonneg.mpr hp'),
    sq_sqrt (sub_nonneg.mpr hq'), sq_nonneg (√(1-p) - √(1-q))]

-- The determinant controls total variation. The nonnegative sum factor is ≤ 1.
theorem binary_tv {p q η : ℝ} (h : closeEffect p q η) :
    p - q ≤ √(2 * η) := by
  rcases h with ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,h⟩
  let a := √p
  let b := √(1-p)
  let c := √q
  let d := √(1-q)
  have ha : a^2 = p := sq_sqrt hp
  have hb : b^2 = 1-p := sq_sqrt (sub_nonneg.mpr hp')
  have hc : c^2 = q := sq_sqrt hq
  have hd : d^2 = 1-q := sq_sqrt (sub_nonneg.mpr hq')
  have hh : 1 - η ≤ a*c + b*d := h
  have hsum : a*d + b*c ≤ 1 := by
    nlinarith only [ha,hb,hc,hd,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hnorm : (a*c+b*d)^2 + (a*d-b*c)^2 = 1 := by
    calc
      _ = (a^2+b^2)*(c^2+d^2) := by ring
      _ = 1 := by rw [ha,hb,hc,hd]; ring
  have hdet : (a*d-b*c)^2 ≤ 2*η := by
    nlinarith only [hnorm, hh, sq_nonneg (1-(a*c+b*d))]
  have htop : a*d-b*c ≤ √(2*η) :=
    (le_abs_self _).trans (by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt hdet)
  calc
    p-q = a^2*d^2-b^2*c^2 := by rw [ha,hb,hc,hd]; ring
    _ = (a*d-b*c)*(a*d+b*c) := by ring
    _ ≤ √(2*η)*(a*d+b*c) :=
      mul_le_mul_of_nonneg_right htop (by unfold a b c d; positivity)
    _ ≤ _ := mul_le_of_le_one_right (sqrt_nonneg _) hsum

theorem weighted_shift {q b s t : ℝ} (h : closeEffect q b s)
    (ht : 0 ≤ t) (hq : t*q ≤ 1) :
    t*(b-q) ≤ 2*√(2*t*s) + 2*t*s := by
  let z := √b - √q
  have hz : z^2 ≤ 2*s := by
    simpa [z] using root_shift h.swap
  have hx : (t*√q*z)^2 ≤ 2*t*s := by
    calc
      _ = (t*q)*(t*z^2) := by
        rw [show (t*√q*z)^2 = t^2*(√q)^2*z^2 by ring, sq_sqrt h.1.1]; ring
      _ ≤ 1*(t*(2*s)) := mul_le_mul hq (mul_le_mul_of_nonneg_left hz ht)
        (by positivity) zero_le_one
      _ = _ := by ring
  have hu : t*√q*z ≤ √(2*t*s) :=
    (le_abs_self _).trans (by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt hx)
  have he : b-q = 2*√q*z + z^2 := by
    unfold z
    nlinarith only [sq_sqrt h.1.1, sq_sqrt h.2.1.1]
  rw [he]
  linarith only [hu, mul_le_mul_of_nonneg_left hz ht]

/-- A maximizing effect is needed only in the source direction. -/
theorem effect_bound {E : Type} {p q a b : E → ℝ} {r s t H K : ℝ}
    (ht : 0 ≤ t) (hr : ∀ i, closeEffect (p i) (a i) r)
    (hs : ∀ i, closeEffect (q i) (b i) s) (hH : 0 ≤ H)
    (opt : ∃ i, H = p i - t*q i) (upper : ∀ i, a i - t*b i ≤ K) :
    H-K ≤ √(2*r) + 2*√(2*t*s) + 2*t*s := by
  obtain ⟨i,hi⟩ := opt
  have hq : t*q i ≤ 1 := by linarith only [hH,hi,(hr i).1.2]
  linarith only [hi, upper i, binary_tv (hr i), weighted_shift (hs i) ht hq]

theorem hockey_stability {E : Type} {p q a b : E → ℝ} {r s t H K : ℝ}
    (ht : 0 < t) (hr : ∀ i, closeEffect (p i) (a i) r)
    (hs : ∀ i, closeEffect (q i) (b i) s)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (optH : ∃ i, H = p i - t*q i) (optK : ∃ i, K = a i - t*b i)
    (upH : ∀ i, p i - t*q i ≤ H) (upK : ∀ i, a i - t*b i ≤ K) :
    |K-H| ≤ √(2*r) + 2*√(2*t*s) + 2*t*s := by
  exact abs_sub_le_iff.mpr
    ⟨effect_bound ht.le (fun i => (hr i).swap) (fun i => (hs i).swap) hK optK upH,
      effect_bound ht.le hr hs hH optH upK⟩

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end
