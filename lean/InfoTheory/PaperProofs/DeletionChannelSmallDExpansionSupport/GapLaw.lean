import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FixedGaps

/-! Fubini for the signed gap expansion of each thinned cylinder. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
variable {n : ℕ} {t : ℝ}

def gapWeight (t : ℝ) (k : Fin n → ℕ) := (1-t)^n * t^(∑ i, k i)

theorem skip_hasSum {ι : Type*} (f : ι → Law) (a : ι → ℝ) (g : Law)
    (hs : ∀ u, HasSum (fun i => a i * f i u) (g u)) (j : ℕ) (u : List Bool) :
    HasSum (fun i => a i * skip j (f i) u) (skip j g u) := by
  induction j generalizing u with
  | zero => exact hs u
  | succ j ih =>
    simp only [skip,mul_add]
    exact (ih _).add (ih _)

namespace StationaryLaw
variable (X : StationaryLaw)

theorem fixed_summable (ht : |t| < 1) (x : Word n) (u : List Bool) :
    Summable (fun k : Fin n → ℕ => gapWeight t k * X.fixed k x u) := by
  have hs := (gap_mass n (abs_nonneg _) ht).summable.mul_left (|1-t|^n)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs)
  intro k
  rw [Real.norm_eq_abs, abs_mul, gapWeight, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (X.fixed_nonneg k x u).1]
  exact mul_le_of_le_one_right (by positivity) ((X.fixed_nonneg k x u).2.trans (X.atom_le _))

theorem fixed_hasSum (ht : |t| < 1) (x : Word n) (u : List Bool) :
    HasSum (fun k : Fin n → ℕ => gapWeight t k * X.fixed k x u)
      (future X.prob t (List.ofFn x) u) := by
  induction n generalizing u with
  | zero =>
    convert hasSum_fintype (fun k : Fin 0 → ℕ => gapWeight t k * X.fixed k x u) using 1
    simp [future, fixed, gapWeight]
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hs := e.summable_iff.mpr (X.fixed_summable ht x u)
    rw [← e.hasSum_iff]
    refine (show (∑' z, gapWeight t (e z) * X.fixed (e z) x u) =
      future X.prob t (List.ofFn x) u from ?_) ▸ hs.hasSum
    refine hs.tsum_prod.trans ?_
    simp only [Function.comp_apply]
    rw [List.ofFn_succ, future]
    apply tsum_congr
    intro j
    have hh := skip_hasSum (fun k v => X.fixed k (Fin.tail x) (v ++ [x 0]))
      (gapWeight (n := n) t) (fun z => future X.prob t (List.ofFn (Fin.tail x)) (z ++ [x 0]))
      (fun v => ih (Fin.tail x) _) j u
    refine Eq.trans ?_ (hh.mul_left ((1-t)*t^j)).tsum_eq
    apply tsum_congr
    intro k
    simp [e, gapWeight, Fin.sum_univ_succ, fixed, pow_add, pow_succ]
    ring

theorem selected_hasSum (ht : |t| < 1) (x : Word (n+1)) :
    HasSum (fun k : Fin n → ℕ => gapWeight t k * X.selected k x)
      (thin X.prob t (List.ofFn x)) := by
  rw [List.ofFn_succ, thin]
  exact X.fixed_hasSum ht (Fin.tail x) _

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``skip_hasSum, ``StationaryLaw.fixed_summable, ``StationaryLaw.fixed_hasSum,
      ``StationaryLaw.selected_hasSum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
