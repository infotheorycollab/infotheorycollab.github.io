import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar modulo quantizers: pointwise analysis

Cell width `δ > 0`, `M` levels, wrap length `Δ = M δ`.  Sensor 1 sends
`U₁ = ⌊(A + θ₁)/δ⌋ mod M`, sensor 2 sends `U₂ = ⌊(c B + θ₂)/δ⌋ mod M`, and the decoder outputs
`T̂ = wrap_Δ(δ · val(U₁ - U₂) - (θ₁ - θ₂))`, where `wrap_Δ z ∈ [-Δ/2, Δ/2)` is the representative
of `z` modulo `Δ`.  We prove `T̂ = wrap_Δ(T - (e₁ - e₂))` with the dither errors `eᵢ ∈ [-δ/2, δ/2)`.
-/

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Representative of `z` modulo `Δ` in `[-Δ/2, Δ/2)`. -/
def wrap (Δ z : ℝ) : ℝ := z - Δ * ⌊z / Δ + 1 / 2⌋

/-- Centered quantization error `e(z) = z - δ⌊z/δ⌋ - δ/2 ∈ [-δ/2, δ/2)`. -/
def qerr (δ z : ℝ) : ℝ := z - δ * ⌊z / δ⌋ - δ / 2

/-- The quantizer index `⌊z/δ⌋ mod M`. -/
def qidx (M : ℕ) (δ z : ℝ) : ZMod M := ((⌊z / δ⌋ : ℤ) : ZMod M)

/-- The decoder: `wrap_{Mδ}(δ · val(i - j) - θ)` with `θ = θ₁ - θ₂`. -/
def decode (M : ℕ) (δ θ : ℝ) (i j : ZMod M) : ℝ :=
  wrap (M * δ) (δ * ((i - j).val : ℝ) - θ)

lemma wrap_bounds {Δ : ℝ} (hΔ : 0 < Δ) (z : ℝ) : -(Δ / 2) ≤ wrap Δ z ∧ wrap Δ z < Δ / 2 := by
  unfold wrap
  have h1 := Int.floor_le (z / Δ + 1 / 2)
  have h2 := Int.lt_floor_add_one (z / Δ + 1 / 2)
  have e : z = Δ * (z / Δ) := by field_simp
  constructor <;> nlinarith

lemma abs_wrap_le_half {Δ : ℝ} (hΔ : 0 < Δ) (z : ℝ) : |wrap Δ z| ≤ Δ / 2 := by
  obtain ⟨h1, h2⟩ := wrap_bounds hΔ z
  rw [abs_le]; constructor <;> linarith

lemma wrap_of_mem {Δ z : ℝ} (hΔ : 0 < Δ) (h1 : -(Δ / 2) ≤ z) (h2 : z < Δ / 2) : wrap Δ z = z := by
  unfold wrap
  have : ⌊z / Δ + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [div_add' _ _ _ hΔ.ne', le_div_iff₀ hΔ]; push_cast; linarith
    · rw [div_add' _ _ _ hΔ.ne', div_lt_iff₀ hΔ]; push_cast; linarith
  rw [this]; simp

lemma wrap_add_int_mul {Δ : ℝ} (hΔ : 0 < Δ) (z : ℝ) (n : ℤ) : wrap Δ (z + n * Δ) = wrap Δ z := by
  unfold wrap
  have : (z + n * Δ) / Δ + 1 / 2 = (z / Δ + 1 / 2) + n := by field_simp; ring
  rw [this, Int.floor_add_intCast]; push_cast; ring

/-- `|wrap z| ≤ |z|`. -/
lemma abs_wrap_le_abs {Δ : ℝ} (hΔ : 0 < Δ) (z : ℝ) : |wrap Δ z| ≤ |z| := by
  by_cases h : -(Δ / 2) ≤ z ∧ z < Δ / 2
  · rw [wrap_of_mem hΔ h.1 h.2]
  · have hz : Δ / 2 ≤ |z| := by
      rw [not_and_or] at h
      rcases h with h | h
      · push_neg at h; rw [abs_of_neg (by linarith)]; linarith
      · push_neg at h; rw [abs_of_nonneg (by linarith)]; linarith
    exact (abs_wrap_le_half hΔ z).trans hz

lemma qerr_bounds {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : -(δ / 2) ≤ qerr δ z ∧ qerr δ z < δ / 2 := by
  unfold qerr
  have h1 := Int.floor_le (z / δ)
  have h2 := Int.lt_floor_add_one (z / δ)
  have e : z = δ * (z / δ) := by field_simp
  constructor <;> nlinarith

lemma abs_qerr_sub_lt {δ : ℝ} (hδ : 0 < δ) (z w : ℝ) : |qerr δ z - qerr δ w| < δ := by
  obtain ⟨a1, a2⟩ := qerr_bounds hδ z
  obtain ⟨b1, b2⟩ := qerr_bounds hδ w
  rw [abs_lt]; constructor <;> linarith

/-- The key identity: the decoder output is the wrapped dithered difference. -/
theorem decode_qidx {M : ℕ} [NeZero M] {δ : ℝ} (hδ : 0 < δ) (a b θ₁ θ₂ : ℝ) :
    decode M δ (θ₁ - θ₂) (qidx M δ (a + θ₁)) (qidx M δ (b + θ₂)) =
      wrap (M * δ) ((a - b) - (qerr δ (a + θ₁) - qerr δ (b + θ₂))) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hΔ : 0 < (M : ℝ) * δ := mul_pos hM hδ
  unfold decode qidx
  set k₁ := ⌊(a + θ₁) / δ⌋
  set k₂ := ⌊(b + θ₂) / δ⌋
  -- `val ((k₁ : ZMod M) - k₂) = k₁ - k₂ + M n`
  have hval : ∃ n : ℤ, ((((k₁ : ZMod M) - (k₂ : ZMod M)).val : ℕ) : ℤ) = (k₁ - k₂) + M * n := by
    have h := ZMod.val_intCast (n := M) (k₁ - k₂)
    push_cast at h
    refine ⟨-((k₁ - k₂) / M), ?_⟩
    rw [h, Int.emod_def]; ring
  obtain ⟨n, hn⟩ := hval
  have hreal : ((((k₁ : ZMod M) - (k₂ : ZMod M)).val : ℕ) : ℝ) = ((k₁ - k₂ : ℤ) : ℝ) + M * n := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hn
    push_cast at this ⊢; linarith
  rw [hreal]
  have e : δ * (((k₁ - k₂ : ℤ) : ℝ) + M * n) - (θ₁ - θ₂) =
      ((a - b) - (qerr δ (a + θ₁) - qerr δ (b + θ₂))) + n * (M * δ) := by
    unfold qerr; push_cast; ring
  rw [e, wrap_add_int_mul hΔ]

/-- Pointwise squared-error bound: no wrap gives `(e₁ - e₂)²`; otherwise at most `9 T²`. -/
theorem sq_err_le {M : ℕ} {δ : ℝ} (hδ : 0 < δ) (hM4 : (4 : ℝ) ≤ M) (T e : ℝ) (he : |e| < δ) :
    (T - wrap (M * δ) (T - e)) ^ 2 ≤
      (if |T| < M * δ / 2 - δ then e ^ 2 else 9 * T ^ 2) := by
  have hΔ : 0 < (M : ℝ) * δ := by nlinarith
  split_ifs with hT
  · have h := abs_lt.mp hT
    have he' := abs_lt.mp he
    rw [wrap_of_mem hΔ (by linarith) (by linarith)]; ring_nf; rfl
  · push_neg at hT
    have hδT : δ ≤ |T| := by nlinarith
    have h1 : |wrap (M * δ) (T - e)| ≤ |T| + δ :=
      (abs_wrap_le_abs hΔ _).trans ((abs_sub _ _).trans (by linarith))
    have h2 : |T - wrap (M * δ) (T - e)| ≤ 3 * |T| :=
      (abs_sub _ _).trans (by linarith)
    have h3 : (T - wrap (M * δ) (T - e)) ^ 2 ≤ (3 * |T|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc _ ≤ (3 * |T|) ^ 2 := h3
      _ = 9 * T ^ 2 := by rw [mul_pow, sq_abs]; ring

/-- `|T̂| ≤ |T| + δ`. -/
lemma abs_wrap_sub_le {Δ δ : ℝ} (hΔ : 0 < Δ) (T e : ℝ) (he : |e| < δ) :
    |wrap Δ (T - e)| ≤ |T| + δ :=
  (abs_wrap_le_abs hΔ _).trans ((abs_sub _ _).trans (by linarith))

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
