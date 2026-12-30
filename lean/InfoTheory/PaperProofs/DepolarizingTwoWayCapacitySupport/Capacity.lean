import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

/-- Rains one-shot description in twirled coordinates. -/
def OneShot (n : ℕ) (p f M : ℝ) : Prop :=
  ∃ c v : ℕ → ℝ, Paired n c v ∧ (∀ j ≤ n, c j ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ j ≤ n, |v j| ≤ M) ∧ expect n c p = f

def target (n : ℕ) (R : ℝ) : ℝ := ↑⌈((2:ℝ)^R)^n⌉₊

def Achievable (p R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 1) ∧
    ∀ n, OneShot n p (f n) (1/target n R)

def D (p : ℝ) := sSup {R | Achievable p R}

theorem zero_rate (p : ℝ) : Achievable p 0 := by
  refine ⟨le_rfl,fun _ => 1,tendsto_const_nhds,fun n => ?_⟩
  refine ⟨fun _ => 1,fun _ => 1,identity_paired n,fun j hj => ?_,fun j hj => ?_,
    identity_expect n p⟩
  · simp
  simp [target]

theorem capacity_upper {p b : ℝ}
    (h : ∀ (n : ℕ) (f M : ℝ), OneShot n p f M → f ≤ M*((2:ℝ)^b)^n) :
    D p ≤ b := by
  refine csSup_le ⟨0,zero_rate p⟩ ?_
  intro R hR
  obtain ⟨_,f,hf,ht⟩ := (show Achievable p R from hR)
  by_contra! hb
  have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hb
  have hp : 0 < (2:ℝ)^R := by positivity
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2:ℝ)^b/2^R by positivity) ((div_lt_one hp).mpr hh)
  obtain ⟨n,h₁,h₂⟩ := ((hf.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    (hl.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hn : ((2:ℝ)^R)^n ≤ target n R := Nat.le_ceil _
  have he := h n _ _ (ht n)
  have hh' : f n ≤ ((2:ℝ)^b/2^R)^n := by
    rw [div_pow]
    refine he.trans ?_
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn
  exact (not_lt_of_ge (h₁.le.trans hh')) h₂

theorem capacity_le_one {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : D p ≤ 1 := by
  apply capacity_upper
  rintro n f M ⟨c,v,h,_,hm,rfl⟩
  rw [Real.rpow_one]
  exact (le_abs_self _).trans (fidelity_bound h hm hp hu)

theorem capacity_nonneg (p : ℝ) : 0 ≤ D p :=
  Real.sSup_nonneg (fun _ h => h.1)

theorem separable {p : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 1) : D p = 0 := by
  refine le_antisymm (capacity_upper ?_) (capacity_nonneg p)
  rintro n f M ⟨c,v,h,_,hm,rfl⟩
  rw [Real.rpow_zero,one_pow,mul_one]
  exact (le_abs_self _).trans (shifted_bound h hm hp (by linarith))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.zero_rate, ``PPT.capacity_upper, ``PPT.capacity_le_one, ``PPT.capacity_nonneg, ``PPT.separable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
