import InfoTheory.PaperProofs.IntervalCertSupport

/-! Natural-number witnesses for high precision exponential enclosures.
Each certificate first bounds the exponential at a reduced argument by
a one-unit interval, then raises its rational endpoints to an integer power. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open InfoTheory.PaperProofs.IntervalCert

/-- The nth Taylor polynomial at a/b, multiplied by b^n n!. -/
def numerExp (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*b*numerExp a b n + a^(n+1)

def denomExp (b n : ℕ) : ℕ := b^n * n.factorial

private theorem exp_scaled (a b n : ℕ) (hb : 0 < b) :
    (denomExp b n : ℚ) * expPoly ((a:ℚ)/b) (n+1) = numerExp a b n := by
  induction n with
  | zero => simp [expPoly, denomExp, numerExp]
  | succ n ih =>
    rw [expPoly, mul_add, numerExp]
    simp only [denomExp, Nat.factorial_succ] at ih ⊢
    push_cast at ih ⊢
    congr 1
    · rw [← ih, pow_succ]; ring
    · have hb' : (b:ℚ) ≠ 0 := by positivity
      have hf : (n.factorial:ℚ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp

private theorem exp_scaled_hi (a b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    (denomExp b n : ℚ) * n * expUnitHi ((a:ℚ)/b) n =
      (numerExp a b n : ℚ)*n + (a:ℚ)^n := by
  rw [expUnitHi, ← exp_scaled a b n hb, expPoly]
  simp only [denomExp]
  push_cast
  rw [div_pow]
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have hf : (n.factorial:ℚ) ≠ 0 := by positivity
  have hn' : (n:ℚ) ≠ 0 := by positivity
  field_simp
  ring

def expCheck (a b n c d : ℕ) : Bool :=
  decide (0 < b ∧ a ≤ b ∧ 0 < n ∧ 0 < d ∧
    c * denomExp b n ≤ d * numerExp a b n ∧
    d * (numerExp a b n * n + a^n) ≤ (c+1) * denomExp b n * n)

theorem expCheck_sound {a b n c d : ℕ} (h : expCheck a b n c d = true) (k : ℕ) :
    (c:ℝ)^k ≤ (d:ℝ)^k * Real.exp ((k:ℝ)*((a:ℝ)/b)) ∧
    (d:ℝ)^k * Real.exp ((k:ℝ)*((a:ℝ)/b)) ≤ ((c+1:ℕ):ℝ)^k := by
  unfold expCheck at h
  obtain ⟨hb, ha, hn, hd, hl, hu⟩ := of_decide_eq_true h
  have h₀ : 0 ≤ (a:ℚ)/b := by positivity
  have h₁ : (a:ℚ)/b ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  have hD : (0:ℚ) < denomExp b n := by unfold denomExp; positivity
  have hlo : (c:ℚ) ≤ d * expPoly ((a:ℚ)/b) (n+1) := by
    apply le_of_mul_le_mul_right _ hD
    rw [mul_assoc, mul_comm (expPoly _ _), exp_scaled a b n hb]
    exact_mod_cast hl
  have hhi : (d:ℚ) * expUnitHi ((a:ℚ)/b) n ≤ (c+1 : ℕ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hD (Nat.cast_pos.mpr hn))
    rw [mul_assoc, mul_comm (expUnitHi _ _), exp_scaled_hi a b n hb hn, ← mul_assoc _ (denomExp b n : ℚ)]
    exact_mod_cast hu
  have hl' := (show (c:ℝ) ≤ (d:ℝ) * (expPoly ((a:ℚ)/b) (n+1) : ℝ) by exact_mod_cast hlo).trans
    (mul_le_mul_of_nonneg_left (expPoly_le_exp h₀ (n+1)) (Nat.cast_nonneg d))
  have hu' := (mul_le_mul_of_nonneg_left (exp_le_expUnitHi h₀ h₁ hn) (Nat.cast_nonneg d)).trans
    (show (d:ℝ) * (expUnitHi ((a:ℚ)/b) n : ℝ) ≤ ((c+1:ℕ):ℝ) by exact_mod_cast hhi)
  push_cast at hl' hu' ⊢
  rw [Real.exp_nat_mul, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) hl' _, pow_le_pow_left₀ (by positivity) hu' _⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  let axs ← collectAxioms ``expCheck_sound
  let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
