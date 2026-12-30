import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset Filter Topology

def mass (n j : ℕ) (p : ℝ) := (n.choose j:ℝ) * p^j * (1-p)^(n-j)

theorem sum_mass (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), mass n j p = 1 := by
  simpa [mass,expect] using identity_expect n p

variable {n j : ℕ} {p : ℝ}

theorem mass_pos (hj : j ≤ n) (hp : 0 < p) (hu : p < 1) : 0 < mass n j p := by
  have h : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hz := sub_pos.mpr hu
  unfold mass
  positivity

theorem mass_self (hj : j ≤ n) (hn : 0 < n) : 0 < mass n j (j/n) := by
  have hm : (0:ℝ) < n := by exact_mod_cast hn
  rcases j.eq_zero_or_pos with h|h
  · simp [h,mass]
  rcases hj.eq_or_lt with e|e
  · subst j
    simp [mass,hm.ne']
  exact mass_pos hj (by positivity) ((div_lt_one hm).mpr (by exact_mod_cast e))

theorem mass_le_one (hj : j ≤ n) (hp : 0 ≤ p) (hu : p ≤ 1) : mass n j p ≤ 1 := by
  have h := sub_nonneg.mpr hu
  apply le_trans _ (sum_mass n p).le
  exact single_le_sum (f := fun i => mass n i p)
    (fun i _ => by unfold mass; positivity) (mem_range_succ_iff.mpr hj)

theorem large_mass (n : ℕ) (p : ℝ) : ∃ j ≤ n, 1/(n+1:ℝ) ≤ mass n j p := by
  by_contra! h
  have he := sum_lt_sum_of_nonempty (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩)
    (fun j hj => h j (mem_range_succ_iff.mp hj))
  rw [sum_mass,sum_const,card_range,nsmul_eq_mul] at he
  push_cast at he
  rw [mul_div_cancel₀ _ (by positivity)] at he
  exact (lt_irrefl _) he

def tilt (n j : ℕ) (x : ℝ) := log (mass n j x) + 2*n*(x-j/n)^2

theorem tilt_derivative (hj : j ≤ n) (hn : 0 < n) (hp : 0 < p) (hu : p < 1) :
    HasDerivAt (tilt n j) (((j:ℝ)-n*p)*((1-2*p)^2/(p*(1-p)))) p := by
  let f (x : ℝ) := log (n.choose j) + j*log x + ((n-j:ℕ):ℝ)*log (1-x) + 2*n*(x-j/n)^2
  have hf : tilt n j =ᶠ[nhds p] f := by
    filter_upwards [Ioo_mem_nhds hp hu] with x hx
    have h1 : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
    have h2 := hx.1
    have h3 := sub_pos.mpr hx.2
    unfold tilt mass f
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
  have he := (((hasDerivAt_const p (log (n.choose j))).add
    ((Real.hasDerivAt_log hp.ne').const_mul (j:ℝ))).add
      ((((hasDerivAt_id' p).const_sub 1).log (sub_pos.mpr hu).ne').const_mul ((n-j:ℕ):ℝ))).add
        ((((hasDerivAt_id' p).sub_const ((j:ℝ)/n)).pow 2).const_mul (2*(n:ℝ)))
  have h1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 := sub_pos.mpr hu
  apply HasDerivAt.congr_of_eventuallyEq _ hf
  change HasDerivAt f _ p
  convert he using 1
  norm_num [Nat.cast_sub hj]
  field_simp
  ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.sum_mass, ``PPT.mass_pos, ``PPT.mass_self, ``PPT.mass_le_one, ``PPT.large_mass, ``PPT.tilt_derivative] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
