import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainShape

/-! The quadratic functional has a unique admissible maximizer. Its maximal value is the strictly positive variance of the response under the geometric law. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter
open scoped Topology

def optimize (R : ℕ → ℝ) (n : ℕ) := 2*(R n - avg R)
def variance (R : ℕ → ℝ) := avg (fun n => (R n - avg R)^2)
def benefit (R h : ℕ → ℝ) := avg (fun n => h n*R n) - (1/4)*avg (fun n => (h n)^2)

variable {R h : ℕ → ℝ}

theorem Response.admissible (hr : Response R) : Admissible (optimize R) := by
  refine ⟨(hr.growth.sub (PolynomialGrowth.const _)).scale 2,?_,?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.tends.eventually (eventually_ge_atTop (0:ℝ)))
    let M := ∑ n ∈ range N, |R n|
    have hm : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨2*(-M-avg R),fun n => ?_⟩
    unfold optimize
    by_cases hn : n < N
    · have ht : |R n| ≤ M := single_le_sum (f:=fun i => |R i|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr hn)
      linarith [(abs_le.mp ht).1]
    linarith [hN n (le_of_not_gt hn)]
  unfold optimize
  rw [avg_scale,avg_sub hr.growth (PolynomialGrowth.const _),avg_const,sub_self,mul_zero]

theorem Response.square (hr : Response R) (hh : Admissible h) :
    variance R - benefit R h =
      (1/4)*avg (fun n => (h n-optimize R n)^2) := by
  have h₁ := (hr.growth.sub (PolynomialGrowth.const (avg R))).sq.sum
  have h₂ := (hh.growth.mul hr.growth).sum
  have h₃ := hh.growth.sq.sum
  have h₄ := hh.growth.sum.mul_left (avg R)
  rw [hh.mean,mul_zero] at h₄
  have he := (((h₁.sub h₂).add (h₃.mul_left (1/4))).add h₄).tsum_eq
  rw [← avg_scale]
  unfold variance benefit
  rw [show ∀ a b c : ℝ, a-(b-c)=a-b+c from fun _ _ _ => by ring,← add_zero
    (avg (fun n => (R n-avg R)^2) - avg (fun n => h n*R n) + 1/4*avg (fun n => (h n)^2))]
  rw [← he]
  unfold avg
  exact tsum_congr (fun n => by simp only [optimize,avg]; ring)

theorem avg_square_zero (hg : PolynomialGrowth h)
    (hz : avg (fun n => (h n)^2) = 0) (n) : h n = 0 := by
  have he := hg.sq.summable.le_tsum n
    (fun k _ => mul_nonneg (fairRun.nonneg k) (sq_nonneg (h k)))
  have hp : 0 < fairRun.mass n := by unfold fairRun; positivity
  have ht : fairRun.mass n * (h n)^2 ≤ 0 := he.trans_eq hz
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right ht hp) (sq_nonneg _))

theorem Response.positive (hr : Response R) : 0 < variance R := by
  have hn : 0 ≤ variance R := tsum_nonneg (fun k => mul_nonneg (fairRun.nonneg _)
    (sq_nonneg (R k-avg R)))
  by_contra! h
  obtain ⟨n,hg⟩ := (hr.tends.eventually (eventually_gt_atTop (avg R))).exists
  have he := avg_square_zero (hr.growth.sub (PolynomialGrowth.const (avg R)))
    (le_antisymm h hn) n
  exact (sub_pos.mpr hg).ne' he

theorem Response.maximum (hr : Response R) (hh : Admissible h) :
    benefit R h ≤ variance R ∧ (benefit R h = variance R ↔ h = optimize R) := by
  have hn : 0 ≤ avg (fun n => (h n-optimize R n)^2) :=
    tsum_nonneg (fun n => mul_nonneg (fairRun.nonneg _) (sq_nonneg _))
  have ht := hr.square hh
  refine ⟨by linarith,⟨fun he => ?_,fun he => ?_⟩⟩
  · have hz : avg (fun n => (h n-optimize R n)^2) = 0 := by linarith
    exact funext fun n => sub_eq_zero.mp
      (avg_square_zero (hh.growth.sub hr.admissible.growth) hz n)
  · subst h
    simp [avg] at ht
    exact (sub_eq_zero.mp ht).symm

open Lean in
run_cmd do
  for nm in #[``Response.admissible,``Response.square,``avg_square_zero,``Response.positive,``Response.maximum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
