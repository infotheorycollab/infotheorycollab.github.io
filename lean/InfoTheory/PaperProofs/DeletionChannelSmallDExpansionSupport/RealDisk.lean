import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Potential

/-! A word of length 7L suffices, and the potential is real on the
real axis. Explicit smallness conditions for the Perron construction. -/
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def padded {M : ℕ} (x : Word M) (i : ℕ) :=
  if h : i < M then x ⟨i,h⟩ else false

def V (L : ℕ) (d : ℝ) (x : Word (7*L)) : ℝ :=
  (potential L (padded x) d).re

theorem real_potential (L : ℕ) (y : ℕ → Bool) (d : ℝ) :
    ((potential L y d).re : ℂ) = potential L y d := by
  rw [← Complex.conj_eq_iff_re]
  simp [potential, truncateGaps, Complex.conj_tsum, apply_ite (conj : ℂ → ℂ),
    gapTerm, tilt, sampledReward, localReward, rawReward, map_ofNat]

theorem finite_memory (L : ℕ) (y : ℕ → Bool) (d : ℝ) :
    (V L d (fun i => y i.val) : ℂ) = potential L y d := by
  rw [V, real_potential]
  unfold potential truncateGaps
  refine congrArg (fun z : ℂ => z / (1-(d:ℂ))) ?_
  apply tsum_congr
  intro k
  split
  · rename_i hk
    have he : sampled L (padded (M := 7*L) (fun i => y i.val)) k = sampled L y k := by
      funext i
      have hh : (∑ j : Fin (6*L-1), if j.val < i.val then k j else 0) ≤ L :=
        (sum_le_sum (fun j _ => by split <;> omega : ∀ j ∈ univ,
          (if j.val < i.val then k j else 0) ≤ k j)).trans hk
      unfold sampled padded
      rw [dite_eq_left (by omega)]
    simp only [gapTerm, sampledReward, he]
  · rfl

theorem real_disk {L : ℕ} {d : ℝ} (hl : 6 ≤ L) (h₀ : 0 ≤ d)
    (hd : d ≤ (1/1000000:ℝ) / (L * log L)) :
    let D := 72 * d * log L
    d < 1/4 ∧ 0 ≤ D ∧ (∀ x, |V L d x| ≤ D) ∧
    exp (4 * (7*L:ℕ) * D) ≤ 33/32 ∧
    576 * (7*L:ℕ) * |(-d/(1-d))| ≤ 1 := by
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  have hlog : 1 ≤ log L := by
    rw [← exp_le_exp, exp_log (by positivity : (0:ℝ) < L)]
    linarith [exp_one_lt_three]
  have hh := (le_div_iff₀ (by positivity : 0 < (L:ℝ) * log L)).mp hd
  have hdl : d * L ≤ 1/1000000 := by
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ d * L)]
  have hd' : d < 1/4 := by nlinarith
  have hs : ‖(d:ℂ)‖ ≤ (1/100:ℝ)/L := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, le_div_iff₀ (by positivity)]
    linarith
  dsimp only
  refine ⟨hd',by positivity,fun x => ?_,?_,?_⟩
  · have h := (potential_bounds hl hs (padded x)).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀] at h
    exact (Complex.abs_re_le_norm _).trans h
  · have ha : 32/33 ≤ exp (-(4 * ((7*L:ℕ):ℝ) * (72*d*log L))) := by
      refine le_trans ?_ (add_one_le_exp _)
      push_cast
      linarith
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at ha
    linarith
  · have ht : |(-d/(1-d))| ≤ 2*d := by
      rw [abs_div, abs_neg, abs_of_nonneg h₀, abs_of_pos (by linarith : 0 < 1-d),
        div_le_iff₀ (by linarith)]
      nlinarith
    push_cast
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ L)]

open Lean in
run_cmd do
  for nm in #[``real_potential, ``finite_memory, ``real_disk] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
