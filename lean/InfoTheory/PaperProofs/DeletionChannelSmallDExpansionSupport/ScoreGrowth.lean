import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AffineLaw

/-! Pointwise polynomial growth implies absolute summability against the fair geometric law. Index n denotes a run of length n+1. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

def PolynomialGrowth (f : ℕ → ℝ) :=
  ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |f n| ≤ M*(n+1:ℝ)^k

def avg (f : ℕ → ℝ) := ∑' n, fairRun.mass n * f n

variable {f g : ℕ → ℝ}

theorem PolynomialGrowth.const (a : ℝ) : PolynomialGrowth (fun _ => a) :=
  ⟨0,|a|,abs_nonneg _,fun _ => by simp⟩

theorem PolynomialGrowth.mul (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) :
    PolynomialGrowth (fun n => f n * g n) := by
  obtain ⟨i,C,hC,h₁⟩ := hf
  obtain ⟨j,D,hD,h₂⟩ := hg
  refine ⟨i+j,C*D,by positivity,fun n => ?_⟩
  rw [abs_mul,pow_add]
  exact (mul_le_mul (h₁ n) (h₂ n) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem PolynomialGrowth.sq (hf : PolynomialGrowth f) :
    PolynomialGrowth (fun n => (f n)^2) := by simpa only [_root_.sq] using hf.mul hf

theorem PolynomialGrowth.add (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) :
    PolynomialGrowth (fun n => f n + g n) := by
  obtain ⟨i,C,hC,h₁⟩ := hf
  obtain ⟨j,D,hD,h₂⟩ := hg
  refine ⟨max i j,C+D,by positivity,fun n => ?_⟩
  rw [add_mul]
  have hh : 1 ≤ (n+1:ℝ) := by simp
  exact (abs_add_le _ _).trans (add_le_add ((h₁ n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (le_max_left _ _)) hC))
    ((h₂ n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (le_max_right _ _)) hD)))

theorem PolynomialGrowth.sub (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) :
    PolynomialGrowth (fun n => f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add ((PolynomialGrowth.const (-1)).mul hg)

theorem PolynomialGrowth.scale (hf : PolynomialGrowth f) (a : ℝ) :
    PolynomialGrowth (fun n => a*f n) := (PolynomialGrowth.const a).mul hf

theorem PolynomialGrowth.summable (hf : PolynomialGrowth f) :
    Summable (fun n => fairRun.mass n*f n) := by
  obtain ⟨k,C,hC,h⟩ := hf
  have hv := summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(1/2:ℝ)‖ < 1)
  refine (((summable_nat_add_iff 1).mpr hv).mul_left C).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (fairRun.nonneg n)]
  refine (mul_le_mul_of_nonneg_left (h n) (fairRun.nonneg n)).trans_eq ?_
  simp only [fairRun,Nat.cast_add,Nat.cast_one]
  ring

theorem PolynomialGrowth.sum (hf : PolynomialGrowth f) :
    HasSum (fun n => fairRun.mass n*f n) (avg f) := hf.summable.hasSum

theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by
  unfold avg
  rw [tsum_mul_right,fairRun.total.tsum_eq,one_mul]

theorem avg_scale (f : ℕ → ℝ) (a : ℝ) :
    avg (fun n => a*f n) = a*avg f := by
  rw [avg,avg,← tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

theorem avg_sub (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) :
    avg (fun n => f n-g n) = avg f-avg g := by
  simp only [avg,mul_sub,hf.summable.tsum_sub hg.summable]

open Lean in
run_cmd do
  for nm in #[``PolynomialGrowth.const,``PolynomialGrowth.mul,``PolynomialGrowth.sq,``PolynomialGrowth.add,``PolynomialGrowth.sub,``PolynomialGrowth.scale,``PolynomialGrowth.summable,``PolynomialGrowth.sum,``avg_const,``avg_scale,``avg_sub] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
