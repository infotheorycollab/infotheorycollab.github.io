import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkExp

/-! Directed rational logarithm bounds via positive exponentials. -/
namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open InfoTheory.PaperProofs.IntervalCert

theorem exp_encl (a b k n c d : ℕ) (lo hi : ℚ)
    (h : expCheck a (b*k) n c d = true)
    (hs : lo * (d:ℚ)^k ≤ (c:ℚ)^k ∧ ((c+1:ℕ):ℚ)^k ≤ hi * (d:ℚ)^k) :
    Encl (Real.exp ((a:ℝ)/b)) lo hi := by
  have he := expCheck_sound h k
  unfold expCheck at h
  obtain ⟨hp, -, -, hd, -⟩ := of_decide_eq_true h
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hr : (k:ℝ)*((a:ℝ)/(b*k:ℕ)) = (a:ℝ)/b := by
    push_cast
    field_simp
  rw [hr] at he
  have hl : (lo:ℝ) * (d:ℝ)^k ≤ (c:ℝ)^k := by exact_mod_cast hs.1
  have hu : ((c+1:ℕ):ℝ)^k ≤ (hi:ℝ) * (d:ℝ)^k := by exact_mod_cast hs.2
  have hd' : 0 < (d:ℝ)^k := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hd'
    rw [mul_comm (Real.exp _)]
    exact hl.trans he.1
  · apply le_of_mul_le_mul_right _ hd'
    rw [mul_comm (Real.exp _)]
    exact he.2.trans hu

theorem exp_rat (r : ℚ) {a b : ℕ} {lo hi : ℚ}
    (h : Encl (Real.exp ((a:ℝ)/b)) lo hi) (hr : r = (a:ℚ)/b) :
    Encl (Real.exp (r:ℝ)) lo hi := by
  rw [hr]; push_cast; exact h

theorem negLog_encl {x : ℝ} {a b : ℚ} (lo hi : ℚ) {p q r s : ℚ}
    (hx : Encl x a b) (hl : Encl (Real.exp (lo:ℝ)) p q)
    (hu : Encl (Real.exp (hi:ℝ)) r s)
    (hs : 0 < a ∧ b*q ≤ 1 ∧ 1 ≤ a*r) : Encl (-Real.log x) lo hi := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast hs.1
  have hx' : 0 < x := ha.trans_le hx.1
  have hb : 0 < (b:ℝ) := hx'.trans_le hx.2
  have hl' : x * Real.exp (lo:ℝ) ≤ 1 :=
    (mul_le_mul hx.2 hl.2 (Real.exp_pos _).le hb.le).trans (by exact_mod_cast hs.2.1)
  have hu' : 1 ≤ x * Real.exp (hi:ℝ) :=
    le_trans (by exact_mod_cast hs.2.2 : (1:ℝ) ≤ (a:ℝ) * r)
      ((mul_le_mul_of_nonneg_left hu.1 ha.le).trans
        (mul_le_mul_of_nonneg_right hx.1 (Real.exp_pos _).le))
  constructor
  · rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log hx', ← one_div, le_div_iff₀ hx', mul_comm]
    exact hl'
  · rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log hx', ← one_div, div_le_iff₀ hx', mul_comm (Real.exp _)]
    exact hu'

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``exp_encl, ``exp_rat, ``negLog_encl] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
