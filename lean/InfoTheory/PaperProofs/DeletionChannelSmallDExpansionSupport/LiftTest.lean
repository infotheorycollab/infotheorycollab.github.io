import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SampleReward
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RegisterLift

/-! Translation of the short register to the prefix and the exchange of insertion with the truncated geometric average. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

theorem complex_memory (L : ℕ) (y : ℕ → Bool) (d : ℂ) :
    potential L (padded (M := 7*L) (fun i => y i.val)) d = potential L y d := by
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

variable {L M : ℕ}

theorem test_prefix {v : Word n → ℂ} (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (h : 7*L ≤ n) (z : ℂ) :
    test v (lifted h z) = test v (fun x => potential L (padded x) z) := by
  let F := fun x : Word (7*L) => potential L (padded x) z
  let e := fun i : Fin (7*L) => i.val
  have he : lifted h z = observe F e (n-7*L) := by
    funext x
    change F (suffix h x) = F _
    apply congrArg F
    funext i
    simp [suffix,e,lastSites,padded,show n-7*L+i.val < n by omega]
  have ht : observe F e 0 = fun x : Word n => potential L (padded x) z := by
    funext x
    simpa [observe,F,e] using complex_memory L (padded x) z
  rw [he,test_shift hv F e _ (by intro i; unfold e; omega),ht]

theorem test_truncate (v : Word n → ℂ) (t : ℂ) (L : ℕ)
    (F : Word n → (Fin M → ℕ) → ℂ) :
    test v (fun x => truncateGaps t (F x) L) =
      truncateGaps t (fun k => test v (fun x => F x k)) L := by
  let c := fun k : Fin M → ℕ => if (∑ i, k i) ≤ L then (1-t)^M * t^(∑ i, k i) else 0
  have hh (G : (Fin M → ℕ) → ℂ) :
      truncateGaps t G L = ∑ k ∈ gapBox M L, c k * G k := by
    rw [truncate_sum]
    apply sum_congr rfl
    intro k _
    simp [c,ite_mul,gapTerm]
  have he : (fun x => truncateGaps t (F x) L) =
      ∑ k ∈ gapBox M L, c k • (fun x => F x k) := by
    funext x
    rw [hh,Finset.sum_apply]
    rfl
  rw [he,map_sum,hh]
  simp only [map_smul,smul_eq_mul]

theorem test_lifted {v : Word n → ℂ} (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (h : 7*L ≤ n) (z : ℂ) :
    test v (lifted h z) = truncateGaps (tilt z) (localTest v z L) L / (1-z) := by
  let F := fun x : Word n => sampledReward L (padded x) z
  have hh : (fun x : Word n => potential L (padded x) z) =
      (1-z)⁻¹ • (fun x => truncateGaps (tilt z) (F x) L) := by
    funext x
    rw [potential,div_eq_inv_mul]
    rfl
  rw [test_prefix hv h z,hh,map_smul,smul_eq_mul,test_truncate,div_eq_inv_mul]
  rfl

open Lean in
run_cmd do
  for nm in #[``complex_memory,``test_prefix,``test_truncate,``test_lifted] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
