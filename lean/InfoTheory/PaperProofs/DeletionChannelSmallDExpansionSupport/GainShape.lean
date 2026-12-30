import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScoreGrowth

/-! The stated asymptotic for the response sequence implies polynomial growth, a global lower bound, and divergence to positive infinity. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter
open scoped Topology

structure Response (R : ℕ → ℝ) : Prop where
  first : R 0 = 0
  asymptotic : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |R n - (1/4)*(n+1:ℝ)^2*(log (n+1:ℝ))^2| ≤ C*(n+1:ℝ)^2*log (n+2:ℝ)

structure Admissible (h : ℕ → ℝ) : Prop where
  growth : PolynomialGrowth h
  lower : ∃ b : ℝ, ∀ n, b ≤ h n
  mean : avg h = 0

variable {R : ℕ → ℝ}

theorem Response.bounds (h : Response R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) ≤ R n ∧ |R n| ≤ C*(n+1:ℝ)^4 := by
  obtain ⟨C,hC,he⟩ := h.asymptotic
  have ht : Tendsto (fun n : ℕ => log (n+1:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (show Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop from
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [he,ht.eventually (eventually_ge_atTop (8*C+4))] with n hn hl
  change 8*C+4 ≤ log (n+1:ℝ) at hl
  have hx : log (n+2:ℝ) ≤ 2*log (n+1:ℝ) := by
    have hu := log_le_log (by positivity : 0 < (n+2:ℝ))
      (show (n+2:ℝ) ≤ (n+1:ℝ)*2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
    rw [log_mul (by positivity) (by norm_num)] at hu
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hb := (abs_le.mp hn)
  have hv := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C*(n+1:ℝ)^2)
  have hp : (n+1:ℝ)^2 ≤ R n := by
    have hn' : 1 + 2*C*log (n+1:ℝ) ≤ (1/4)*(log (n+1:ℝ))^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n+1:ℝ))]
  have hu : (1/4)*(log (n+1:ℝ))^2 + 2*C*log (n+1:ℝ) ≤ (n+1:ℝ)^2 := by
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (n+1:ℝ))]
  rw [abs_of_nonneg ((sq_nonneg _).trans hp)]
  exact ⟨by nlinarith,by linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (n+1:ℝ))]⟩

theorem Response.tends (h : Response R) : Tendsto R atTop atTop := by
  obtain ⟨_,_,he⟩ := h.bounds
  exact tendsto_atTop_mono' _ (he.mono (fun _ hn => hn.1)) tendsto_natCast_atTop_atTop

theorem Response.growth (h : Response R) : PolynomialGrowth R := by
  obtain ⟨C,hC,he⟩ := h.bounds
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let M := ∑ n ∈ range N, |R n|
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨4,C+M,by positivity,fun n => ?_⟩
  by_cases hn : n < N
  · have ht : |R n| ≤ M := single_le_sum (f:=fun i => |R i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hn)
    exact ht.trans ((le_add_of_nonneg_left hC).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))))
  exact (hN n (le_of_not_gt hn)).2.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm) (by positivity))

open Lean in
run_cmd do
  for nm in #[``Response.bounds,``Response.tends,``Response.growth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
