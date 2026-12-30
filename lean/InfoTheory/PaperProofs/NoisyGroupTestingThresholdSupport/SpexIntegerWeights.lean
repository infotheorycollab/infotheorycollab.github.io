import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainProfile

/-! Integer representatives of the entire fixed rational score table. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

def scaled (d : ℕ) (q : ℚ) : ℤ := q.num*((d/q.den:ℕ):ℤ)

theorem scaled_spec {d : ℕ} {q : ℚ} (h : q.den ∣ d) : (scaled d q:ℚ) = d*q := by
  have he : (q.den:ℚ)*((d/q.den:ℕ):ℚ) = d := by exact_mod_cast Nat.mul_div_cancel' h
  have hp : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  unfold scaled
  simp only [Int.cast_mul,Int.cast_natCast]
  conv_rhs => rw [← he]
  conv_rhs => rhs; rw [← Rat.num_div_den q]
  field_simp

theorem common_table (s : ℕ) (w : ℕ → Bool → ℚ) (τ : ℚ) :
    ∃ d : ℕ, 0 < d ∧ (scaled d τ:ℚ) = d*τ ∧
      ∀ (j : Fin s) y, (scaled d (w j.val y):ℚ) = d*w j.val y := by
  let f (a : Fin s × Bool) := (w a.1.val a.2).den
  let d := τ.den * ∏ a, f a
  have h : 0 < d := Nat.mul_pos τ.den_pos (prod_pos fun _ _ => Rat.den_pos _)
  refine ⟨d,h,scaled_spec (dvd_mul_right _ _),?_⟩
  intro j y
  exact scaled_spec (dvd_mul_of_dvd_right (dvd_prod_of_mem f (mem_univ (j,y))) _)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``common_table
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
