import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunPGF

/-! The retained length of a single input run, including the atom at zero. Summing over input lengths recovers its probability generating function. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

variable (p : RunLaw) {d s : ℝ}

def rawTerm (d : ℝ) (n k : ℕ) :=
  p.mass n * ((1-d)^k * d^(n+1-k) * (n+1).choose k)

def raw (d : ℝ) (k : ℕ) := ∑' n, rawTerm p d n k

theorem raw_nonneg (hd : 0 ≤ d) (hu : d < 1) (n k : ℕ) :
    0 ≤ rawTerm p d n k := by
  have := sub_pos.mpr hu
  exact mul_nonneg (p.nonneg n) (by positivity)

theorem raw_row (d s : ℝ) (n : ℕ) :
    HasSum (fun k => rawTerm p d n k * s^k) (p.mass n*(d+(1-d)*s)^(n+1)) := by
  have ht (k : ℕ) (hk : k ∉ range (n+2)) : rawTerm p d n k * s^k = 0 := by
    simp only [mem_range] at hk
    simp [rawTerm,Nat.choose_eq_zero_of_lt (by omega : n+1 < k)]
  rw [← show (∑ k ∈ range (n+2), rawTerm p d n k * s^k) = p.mass n*(d+(1-d)*s)^(n+1) by
    rw [add_comm d,add_pow,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [rawTerm,mul_pow]
    ring]
  exact hasSum_sum_of_ne_finset_zero ht

theorem raw_joint (hd : 0 ≤ d) (hu : d < 1) (hs : 0 ≤ s) (hv : s ≤ 1) :
    Summable (Function.uncurry fun n k => rawTerm p d n k * s^k) := by
  refine (summable_prod_of_nonneg (fun z =>
    mul_nonneg (raw_nonneg p hd hu z.1 z.2) (pow_nonneg hs _))).mpr ?_
  refine ⟨fun n => (raw_row p d s n).summable,?_⟩
  change Summable (fun n => ∑' k, rawTerm p d n k * s^k)
  simp_rw [fun n => (raw_row p d s n).tsum_eq]
  exact (p.pgf_sum (by nlinarith : 0 ≤ d+(1-d)*s) (by nlinarith)).summable

theorem raw_transform (hd : 0 ≤ d) (hu : d < 1) (hs : 0 ≤ s) (hv : s ≤ 1) :
    transform s (raw p d) = p.pgf (d+(1-d)*s) := by
  unfold transform raw
  simp_rw [mul_comm (s^_),← tsum_mul_right]
  rw [(raw_joint p hd hu hs hv).tsum_comm]
  exact tsum_congr fun n => (raw_row p d s n).tsum_eq

theorem raw_total (hd : 0 ≤ d) (hu : d < 1) : HasSum (raw p d) 1 := by
  have hh := (raw_joint p hd hu (s := 1) zero_le_one le_rfl).prod_symm
  have hs : Summable (raw p d) := by
    have hp := (summable_prod_of_nonneg (f := fun z : ℕ × ℕ => rawTerm p d z.2 z.1)
      (fun z => raw_nonneg p hd hu _ _)).mp (by simpa [Function.uncurry] using hh)
    exact hp.2
  have ht := raw_transform p hd hu (s := 1) zero_le_one le_rfl
  simp [transform,show d+(1-d) = 1 by ring,p.at_one] at ht
  rw [← ht]
  exact hs.hasSum

open Lean in
run_cmd do
  for nm in #[``raw_nonneg,``raw_row,``raw_joint,``raw_transform,``raw_total] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
