import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyDyadicHierarchy
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleTranslations

/-! Polynomial evaluation is preserved as local expansions descend the hierarchy. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The local polynomial in a child consists of its interaction polynomial
    and the translated polynomial already accumulated at its parent. -/
noncomputable def dyadicAccumulatedLocal (p : ℕ)
    (center : (j : ℕ) → Fin (dyadicLevelBoxes j) → ℂ)
    (interaction : (j : ℕ) → Fin (dyadicLevelBoxes j) → ℕ → ℂ) :
    (j : ℕ) → Fin (dyadicLevelBoxes j) → ℕ → ℂ
  | 0 => interaction 0
  | j + 1 => fun i r =>
    let par := dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) i)
    let δ := center (j + 1) i - center j par
    (∑ n ∈ Finset.range p, if r ≤ n then
      dyadicAccumulatedLocal p center interaction j par n * (n.choose r : ℂ) * δ ^ (n - r) else 0) +
        interaction (j + 1) i r

/-- Evaluating the child's accumulated polynomial at any point is exactly
    the sum of the parent and child contributions evaluated at that point. -/
theorem dyadicAccumulatedLocal_eval_succ (p j : ℕ)
    (center : (j : ℕ) → Fin (dyadicLevelBoxes j) → ℂ)
    (interaction : (j : ℕ) → Fin (dyadicLevelBoxes j) → ℕ → ℂ)
    (i : Fin (dyadicLevelBoxes (j + 1))) (x : ℂ) :
    let par := dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) i)
    (∑ r ∈ Finset.range p, (x - center (j + 1) i) ^ r *
      dyadicAccumulatedLocal p center interaction (j + 1) i r) =
    (∑ r ∈ Finset.range p, (x - center j par) ^ r *
      dyadicAccumulatedLocal p center interaction j par r) +
    (∑ r ∈ Finset.range p, (x - center (j + 1) i) ^ r * interaction (j + 1) i r) := by
  dsimp only
  let par := dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) i)
  let z := x - center (j + 1) i
  let δ := center (j + 1) i - center j par
  let c := dyadicAccumulatedLocal p center interaction j par
  have h := multipole_local_translate (p := p) c z δ
  rw [show z + δ = x - center j par by dsimp [z, δ]; ring] at h
  simp only [dyadicAccumulatedLocal, mul_add, Finset.sum_add_distrib]
  congr 1
  calc
    _ = ∑ r ∈ Finset.range p, c r * (x - center j par) ^ r := h.symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- At a target's leaf, the accumulated local polynomial equals the sum of
    the original interaction polynomials along its containing branch. -/
theorem dyadicAccumulatedLocal_leaf_eval {B D : ℕ} (p : ℕ) (hB : 0 < B)
    (center : (j : ℕ) → Fin (dyadicLevelBoxes j) → ℂ)
    (interaction : (j : ℕ) → Fin (dyadicLevelBoxes j) → ℕ → ℂ)
    (a : Fin (dyadicLevelBoxes D * B)) (x : ℂ) :
    (∑ r ∈ Finset.range p, (x - center D (dyadicLevelBoxOf hB le_rfl a)) ^ r *
      dyadicAccumulatedLocal p center interaction D (dyadicLevelBoxOf hB le_rfl a) r) =
    ∑ j ∈ Finset.range (D + 1), if hj : j ≤ D then
      ∑ r ∈ Finset.range p, (x - center j (dyadicLevelBoxOf hB hj a)) ^ r *
        interaction j (dyadicLevelBoxOf hB hj a) r else 0 := by
  let b (j : ℕ) : Fin (dyadicLevelBoxes j) :=
    if h : j ≤ D then dyadicLevelBoxOf hB h a else ⟨0, by unfold dyadicLevelBoxes; positivity⟩
  let term (j : ℕ) :=
    ∑ r ∈ Finset.range p, (x - center j (b j)) ^ r * interaction j (b j) r
  have hEval (j : ℕ) (hj : j ≤ D) :
      (∑ r ∈ Finset.range p, (x - center j (b j)) ^ r *
        dyadicAccumulatedLocal p center interaction j (b j) r) =
      ∑ l ∈ Finset.range (j + 1), term l := by
    induction j with
    | zero => simp [term, dyadicAccumulatedLocal]
    | succ j ih =>
      have hj' : j < D := hj
      have hPar : dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) (b (j + 1))) = b j := by
        dsimp only [b]
        rw [dite_eq_left hj, dite_eq_left hj'.le, dyadicLevelBoxOf_parent hB hj' a]
      have hNext := dyadicAccumulatedLocal_eval_succ p j center interaction (b (j + 1)) x
      dsimp only at hNext
      rw [hPar, ih hj'.le] at hNext
      rw [Finset.sum_range_succ, hNext]
  calc
    _ = ∑ j ∈ Finset.range (D + 1), term j := by
      simpa only [b, dite_eq_left le_rfl] using hEval D le_rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [term, b, dite_eq_left hj']

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
