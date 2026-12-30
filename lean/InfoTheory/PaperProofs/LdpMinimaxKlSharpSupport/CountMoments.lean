import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakLower
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperNet

/-!
# Binomial moments and pointwise loss bounds
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

lemma binE_mono {n : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f g : ℕ → ℝ} (h : ∀ m, f m ≤ g m) :
    binE n q f ≤ binE n q g :=
  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (binP_nonneg h0 h1 m)

lemma binE_nonneg {n : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f : ℕ → ℝ} (h : ∀ m, 0 ≤ f m) : 0 ≤ binE n q f :=
  Finset.sum_nonneg fun m _ => mul_nonneg (binP_nonneg h0 h1 m) (h m)

lemma binE_add (n : ℕ) (q : ℝ) (f g : ℕ → ℝ) : binE n q (fun m => f m + g m) = binE n q f + binE n q g := by
  unfold binE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by ring

lemma binE_const_mul (n : ℕ) (q c : ℝ) (f : ℕ → ℝ) : binE n q (fun m => c * f m) = c * binE n q f := by
  unfold binE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring

/-- Central moments of the binomial law up to order four. -/
lemma binE_poly4 (q : ℝ) : ∀ (n : ℕ) (a b c d e : ℝ),
    binE n q (fun m => a + b * (m - n * q) + c * (m - n * q) ^ 2 + d * (m - n * q) ^ 3 + e * (m - n * q) ^ 4) =
      a + c * (n * (q * (1 - q))) + d * (n * (q * (1 - q)) * (1 - 2 * q)) +
        e * (3 * (n * (q * (1 - q))) ^ 2 + n * (q * (1 - q)) * (1 - 6 * (q * (1 - q))))
  | 0, a, b, c, d, e => by simp [binE, binP]
  | n + 1, a, b, c, d, e => by
    rw [binE_succ]
    have h1 : ∀ u : ℝ, ∀ x : ℝ, a + b * (x + u) + c * (x + u) ^ 2 + d * (x + u) ^ 3 + e * (x + u) ^ 4 =
        (a + b * u + c * u ^ 2 + d * u ^ 3 + e * u ^ 4) + (b + 2 * c * u + 3 * d * u ^ 2 + 4 * e * u ^ 3) * x +
          (c + 3 * d * u + 6 * e * u ^ 2) * x ^ 2 + (d + 4 * e * u) * x ^ 3 + e * x ^ 4 := fun u x => by ring
    have h2 : (fun m : ℕ => a + b * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * q) + c * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2 +
          d * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 3 + e * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 4) =
        fun m : ℕ => (a + b * (1 - q) + c * (1 - q) ^ 2 + d * (1 - q) ^ 3 + e * (1 - q) ^ 4) +
          (b + 2 * c * (1 - q) + 3 * d * (1 - q) ^ 2 + 4 * e * (1 - q) ^ 3) * ((m : ℝ) - n * q) +
          (c + 3 * d * (1 - q) + 6 * e * (1 - q) ^ 2) * ((m : ℝ) - n * q) ^ 2 +
          (d + 4 * e * (1 - q)) * ((m : ℝ) - n * q) ^ 3 + e * ((m : ℝ) - n * q) ^ 4 := by
      funext m
      rw [← h1 (1 - q)]
      have : ((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * q = (m : ℝ) - n * q + (1 - q) := by push_cast; ring
      rw [this]
    have h3 : (fun m : ℕ => a + b * ((m : ℝ) - ((n + 1 : ℕ) : ℝ) * q) + c * ((m : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2 +
          d * ((m : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 3 + e * ((m : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 4) =
        fun m : ℕ => (a + b * (-q) + c * (-q) ^ 2 + d * (-q) ^ 3 + e * (-q) ^ 4) +
          (b + 2 * c * (-q) + 3 * d * (-q) ^ 2 + 4 * e * (-q) ^ 3) * ((m : ℝ) - n * q) +
          (c + 3 * d * (-q) + 6 * e * (-q) ^ 2) * ((m : ℝ) - n * q) ^ 2 +
          (d + 4 * e * (-q)) * ((m : ℝ) - n * q) ^ 3 + e * ((m : ℝ) - n * q) ^ 4 := by
      funext m
      rw [← h1 (-q)]
      have : (m : ℝ) - ((n + 1 : ℕ) : ℝ) * q = (m : ℝ) - n * q + (-q) := by push_cast; ring
      rw [this]
    rw [h2, h3, binE_poly4 q n, binE_poly4 q n]
    push_cast; ring

lemma binE_one (n : ℕ) (q : ℝ) (c : ℝ) : binE n q (fun _ => c) = c := by
  have := binE_poly4 q n c 0 0 0 0
  simpa using this

lemma binE_sq (n : ℕ) (q : ℝ) : binE n q (fun m => (m - n * q) ^ 2) = n * (q * (1 - q)) := by
  have := binE_poly4 q n 0 0 1 0 0
  simpa using this

lemma binE_four_le {n : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    binE n q (fun m => (m - n * q) ^ 4) ≤ 3 * (1 + n * q) ^ 2 := by
  have h := binE_poly4 q n 0 0 0 0 1
  simp only [zero_mul, zero_add, one_mul, add_zero] at h
  rw [h]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 0 ≤ q * (1 - q) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have h3 : q * (1 - q) ≤ q := by nlinarith
  have h4 : 0 ≤ n * (q * (1 - q)) := mul_nonneg hn h2
  have h5 : n * (q * (1 - q)) ≤ n * q := mul_le_mul_of_nonneg_left h3 hn
  nlinarith [mul_nonneg h4 h2]

lemma binE_poly2 (n : ℕ) (q a b : ℝ) : binE n q (fun m => a + b * (m - n * q) ^ 2) = a + b * (n * (q * (1 - q))) := by
  rw [binE_add n q (fun _ => a), binE_one, binE_const_mul, binE_sq]

/-! ### Pointwise loss bounds -/

lemma phi_le_half_sq {h v : ℝ} (hh : 0 < h) (hv : h ≤ v) : phi h v ≤ (v - h) ^ 2 / (2 * h) := by
  have hv0 : 0 < v := hh.trans_le hv
  rw [phi_eq_log hh.le hv0]
  have h1 := Real.le_log_one_add_of_nonneg (x := (v - h) / h) (div_nonneg (sub_nonneg.mpr hv) hh.le)
  have h2 : 1 + (v - h) / h = v / h := by field_simp; ring
  rw [h2, Real.log_div hv0.ne' hh.ne'] at h1
  have h3 : 2 * ((v - h) / h) / ((v - h) / h + 2) = 2 * (v - h) / (v + h) := by
    have : v + h ≠ 0 := by positivity
    have : (v - h) / h + 2 ≠ 0 := by have := div_nonneg (sub_nonneg.mpr hv) hh.le; positivity
    field_simp; ring
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 hh.le
  have h5 : (v - h) - h * (2 * (v - h) / (v + h)) = (v - h) ^ 2 / (v + h) := by
    have : v + h ≠ 0 := by positivity
    field_simp; ring
  have h6 : (v - h) ^ 2 / (v + h) ≤ (v - h) ^ 2 / (2 * h) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith

/-- Sharp quadratic loss bound for the maximum-likelihood style rule `max(1, Z)`. -/
lemma phi_mle_le {h : ℝ} (hh : 2 ≤ h) (Z : ℝ) :
    phi h (max 1 Z) ≤ (Z - h) ^ 2 / (2 * h) + (Z - h) ^ 2 / (h * Real.sqrt h) +
      33 * ((Z - h) ^ 4 / (h ^ 2 * Real.sqrt h)) := by
  have h0 : 0 < h := by linarith
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr h0
  have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt h0.le
  have p1 : 0 ≤ (Z - h) ^ 2 / (2 * h) := by positivity
  have p2 : 0 ≤ (Z - h) ^ 2 / (h * Real.sqrt h) := by positivity
  have p3 : 0 ≤ (Z - h) ^ 4 / (h ^ 2 * Real.sqrt h) := by positivity
  rcases le_or_gt h Z with h1 | h1
  · rw [max_eq_right (by linarith)]
    linarith [phi_le_half_sq h0 h1]
  rcases le_or_gt (h / 2) Z with h2 | h2
  · rw [max_eq_right (by linarith)]
    have hZ : 0 < Z := by linarith
    set x := (Z - h) / h with hx
    have hZx : Z = h * (1 + x) := by rw [hx]; field_simp; ring
    have hZh : Z - h = h * x := by rw [hx]; field_simp
    have hx1 : |x| ≤ 1 / 2 := by
      rw [abs_le, hx, le_div_iff₀ h0, div_le_iff₀ h0]; constructor <;> linarith
    have h1x : 0 < 1 + x := by have := (abs_le.mp hx1).1; linarith
    have h3 := (abs_le.mp (log_quad hx1)).1
    have h4 : phi h Z = h * (x - Real.log (1 + x)) := by
      rw [phi_eq_log h0.le hZ, hZx, Real.log_mul h0.ne' h1x.ne']; ring
    have h5 : 2 * |x| ^ 3 ≤ x ^ 2 / Real.sqrt h + Real.sqrt h * x ^ 4 := by
      have e1 : x ^ 2 / Real.sqrt h + Real.sqrt h * x ^ 4 - 2 * |x| ^ 3 =
          (|x| - Real.sqrt h * |x| ^ 2) ^ 2 / Real.sqrt h := by
        have : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [this, ← sq_abs x]; field_simp; ring
      have : 0 ≤ (|x| - Real.sqrt h * |x| ^ 2) ^ 2 / Real.sqrt h := by positivity
      linarith
    have h6 : x - Real.log (1 + x) ≤ x ^ 2 / 2 + (x ^ 2 / Real.sqrt h + Real.sqrt h * x ^ 4) := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 h0.le
    have e1 : h * (x ^ 2 / 2 + (x ^ 2 / Real.sqrt h + Real.sqrt h * x ^ 4)) =
        (Z - h) ^ 2 / (2 * h) + (Z - h) ^ 2 / (h * Real.sqrt h) + (Z - h) ^ 4 / (h ^ 2 * Real.sqrt h) := by
      rw [hZh]
      have : h * (Real.sqrt h * x ^ 4) = (h * x) ^ 4 / (h ^ 2 * Real.sqrt h) := by
        rw [eq_div_iff (by positivity)]
        calc _ = h ^ 3 * x ^ 4 * (Real.sqrt h * Real.sqrt h) := by ring
          _ = _ := by rw [hss]; ring
      rw [mul_add, mul_add, this]
      field_simp
      ring
    rw [h4]; linarith
  · have hv1 : 1 ≤ max 1 Z := le_max_left _ _
    have hv2 : max 1 Z ≤ h / 2 := max_le (by linarith) h2.le
    have h3 : phi h (max 1 Z) ≤ 2 * (h * Real.sqrt h) := by
      rw [phi_eq_log h0.le (by linarith)]
      have h4 : Real.log h ≤ 2 * Real.sqrt h := by
        have := Real.log_le_sub_one_of_pos hs
        rw [Real.log_sqrt h0.le] at this; linarith
      have h5 := Real.log_nonneg hv1
      nlinarith [mul_le_mul_of_nonneg_left h4 h0.le, mul_nonneg h0.le h5]
    have h4 : 2 * (h * Real.sqrt h) ≤ 32 * ((Z - h) ^ 4 / (h ^ 2 * Real.sqrt h)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h5 : (h / 2) ^ 4 ≤ (Z - h) ^ 4 := by
        have : (Z - h) ^ 4 = (h - Z) ^ 4 := by ring
        rw [this]; exact pow_le_pow_left₀ (by linarith) (by linarith) 4
      calc _ = 2 * h ^ 3 * (Real.sqrt h * Real.sqrt h) := by ring
        _ = 32 * (h / 2) ^ 4 := by rw [hss]; ring
        _ ≤ _ := by linarith
    linarith

lemma phi_mle_crude {h : ℝ} (hh : 0 ≤ h) (Z : ℝ) : phi h (max 1 Z) ≤ (Z - h) ^ 2 + 1 := by
  have hv : 1 ≤ max 1 Z := le_max_left _ _
  refine (phi_le_quad hh (by linarith)).trans ?_
  have h1 : (h - max 1 Z) ^ 2 / max 1 Z ≤ (h - max 1 Z) ^ 2 := div_le_self (sq_nonneg _) hv
  refine h1.trans ?_
  rcases le_total 1 Z with h2 | h2
  · rw [max_eq_right h2]; nlinarith
  · rw [max_eq_left h2]
    rcases le_total 1 h with h3 | h3 <;> nlinarith

/-- Two-sided relative-error loss bound with a fourth-moment tail. -/
lemma phi_large_le {ζ h v Z : ℝ} (hζ : 0 < ζ) (hh : 1 ≤ h) (hv : ζ ≤ v) (hvZ : h / 2 ≤ Z → v = Z)
    (hvh : Z < h / 2 → v ≤ h) :
    phi h v ≤ 2 * (Z - h) ^ 2 / h + 16 * ((Z - h) ^ 4 / h ^ 4) * crude ζ h h := by
  have h0 : 0 < h := by linarith
  have hc := crude_nonneg (η := ζ) (B := h) (h := h) h0.le h0.le
  have p1 : 0 ≤ 2 * (Z - h) ^ 2 / h := by positivity
  have p2 : 0 ≤ 16 * ((Z - h) ^ 4 / h ^ 4) := by positivity
  rcases le_or_gt (h / 2) Z with h1 | h1
  · rw [hvZ h1]
    have hZ : 0 < Z := by linarith
    have h2 := phi_le_quad h0.le hZ
    have h3 : (h - Z) ^ 2 / Z ≤ 2 * (Z - h) ^ 2 / h := by
      rw [div_le_div_iff₀ hZ h0]
      have : (h - Z) ^ 2 = (Z - h) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (Z - h)]
    linarith [mul_nonneg p2 hc]
  · have h2 := phi_le_crude hζ h0.le hv (hvh h1)
    have h3 : 1 ≤ 16 * ((Z - h) ^ 4 / h ^ 4) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h5 : (h / 2) ^ 4 ≤ (Z - h) ^ 4 := by
        have : (Z - h) ^ 4 = (h - Z) ^ 4 := by ring
        rw [this]; exact pow_le_pow_left₀ (by linarith) (by linarith) 4
      nlinarith
    have := mul_le_mul_of_nonneg_right h3 hc
    linarith

lemma crude_self_le {ζ h : ℝ} (hζ : 0 < ζ) (hh : 1 ≤ h) :
    crude ζ h h ≤ (2 / Real.sqrt ζ + 1) * (h * Real.sqrt h) := by
  unfold crude
  have h0 : 0 < h := by linarith
  have hs : 1 ≤ Real.sqrt h := Real.one_le_sqrt.mpr hh
  rw [Real.sqrt_div h0.le]
  have e : h * (2 * (Real.sqrt h / Real.sqrt ζ)) = 2 / Real.sqrt ζ * (h * Real.sqrt h) := by ring
  rw [e]; nlinarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
