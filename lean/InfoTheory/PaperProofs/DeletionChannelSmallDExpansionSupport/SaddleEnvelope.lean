import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleBound

/-! Uniform exponential tilt for a nonnegative sequence with asymptotic growth proportional to length times log length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

structure RegularWeight (w : ℕ → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  nonneg : ∀ k, 0 ≤ w k
  growth : Tendsto (fun k : ℕ => w k / ((k:ℝ)*log k)) atTop (𝓝 b)

variable {w : ℕ → ℝ} {a b B C : ℝ}

theorem RegularWeight.major (h : RegularWeight w b) (hb : b < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, w k ≤ C + B*((k:ℝ)*log k) := by
  obtain ⟨N,hn⟩ := eventually_atTop.1 (h.growth.eventually (gt_mem_nhds hb))
  let C := 1 + ∑ j ∈ range (N+2), w j
  have hs : 0 ≤ ∑ j ∈ range (N+2), w j := sum_nonneg (fun j _ => h.nonneg j)
  have hc : 0 < C := by unfold C; linarith
  refine ⟨C,hc,fun k => ?_⟩
  have hb' := h.pos.trans hb
  by_cases hk : N+2 ≤ k
  · have hk' : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hp : (0:ℝ) < k*log k := mul_pos (by linarith) (log_pos hk')
    exact ((div_lt_iff₀ hp).mp (hn k (by omega))).le.trans (le_add_of_nonneg_left hc.le)
  have he := single_le_sum (f := w) (fun j _ => h.nonneg j) (mem_range.mpr (lt_of_not_ge hk))
  have hl : 0 ≤ log k := by
    by_cases hz : k = 0
    · simp [hz]
    exact log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  exact he.trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by positivity)))

def tiltPeak (a B C m : ℝ) :=
  C + B*(m*(log m*(exp (-1)/a) + (2*exp (-1)/a)^2))

theorem peak_nonneg (ha : 0 < a) (hb : 0 < B) (hc : 0 < C) {m : ℝ} (hm : 1 ≤ m) :
    0 ≤ tiltPeak a B C m := by
  have := log_nonneg hm
  unfold tiltPeak
  positivity

theorem tilt_uniform (ha : 0 < a) (hb : 0 < B) (hc : 0 < C)
    (he : ∀ k : ℕ, w k ≤ C + B*((k:ℝ)*log k))
    {m : ℝ} (hm : 1 ≤ m) (k : ℕ) :
    w k * exp (-(a*(k/m))) ≤ tiltPeak a B C m := by
  have hm' : 0 < m := by linarith
  have hh := log_saddle ha hm (by positivity : (0:ℝ) ≤ k/m)
  rw [mul_div_cancel₀ _ hm'.ne'] at hh
  refine (mul_le_mul_of_nonneg_right (he k) (exp_pos _).le).trans ?_
  rw [add_mul,mul_assoc B]
  exact add_le_add (mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))) (mul_le_mul_of_nonneg_left hh hb.le)

open Lean in
run_cmd do
  for nm in #[``RegularWeight.major,``peak_nonneg,``tilt_uniform] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
