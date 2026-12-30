import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SampleNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTruncation

/-! Lemma 3(2). Uniform probability norm of the complex potential after truncated inverse thinning. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem truncate_norm {m : ℕ} (F : Word m → (Fin n → ℕ) → ℂ) {t : ℂ} {p C : ℝ}
    (hp : 1 ≤ p) (ht : 2 * ‖t‖ < 1) (L : ℕ)
    (hf : ∀ k : Fin n → ℕ, (∑ i, k i) ≤ L → normP p (fun x => F x k) ≤ C) :
    normP p (fun x => truncateGaps t (F x) L) ≤
      (‖1-t‖ / (1-2*‖t‖))^n * C := by
  let s := (gapBox n L).filter (fun k => (∑ i, k i) ≤ L)
  have hh (x) : truncateGaps t (F x) L = ∑ k ∈ s, gapTerm t (F x) k := by
    rw [truncate_sum]
    exact (sum_filter _ _).symm
  let f (_ : Fin n → ℕ) := (C:ℂ)
  have hc : 0 ≤ C := by
    refine le_trans ?_ (hf (fun _ => 0) (by simp))
    unfold normP
    positivity
  obtain ⟨ha,hb⟩ := weighted_gap_bound (F := f) (C := C)
    (fun k => by simp [f,abs_of_nonneg hc]) (by norm_num : (0:ℝ) ≤ 2) ht
  simp_rw [hh]
  refine (normP_sum hp s (fun k x => gapTerm t (F x) k)).trans ?_
  refine le_trans ?_ ((ha.sum_le_tsum s (fun _ _ => by positivity)).trans hb)
  apply sum_le_sum
  intro k hk
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  unfold gapTerm
  rw [normP_mul hp,norm_mul _ (f k),show ‖f k‖ = C by simp [f,abs_of_nonneg hc]]
  exact mul_le_mul_of_nonneg_left (hf k (mem_filter.mp hk).2) (norm_nonneg _)

theorem potential_norm {L : ℕ} (hl : 6 ≤ L) {p : ℝ} (hp : 1 ≤ p) {d : ℂ}
    (hd : ‖d‖ ≤ (1/1000 : ℝ)/L) :
    normP p (fun x : Word (7*L) => potential L (padded x) d) ≤ 1152 * p * ‖d‖ := by
  have hd' := hd.trans (div_le_div_of_nonneg_right
    (by norm_num : (1/1000 : ℝ) ≤ 1/100) (Nat.cast_nonneg _))
  obtain ⟨ht,hw⟩ := gap_factor hl hd'
  obtain ⟨_,_,hu,_⟩ := disk_small hl hd'
  have hh := truncate_norm (fun x : Word (7*L) => sampledReward L (padded x) d) hp ht L
    (fun k hk => (sampled_norm k hk p d).le.trans (local_norm hl hp hd))
  unfold potential
  rw [normP_div hp,div_le_iff₀ (by linarith)]
  refine hh.trans ?_
  have hp' : 0 ≤ p * ‖d‖ := by positivity
  linarith only [mul_le_mul_of_nonneg_left hw hp',mul_le_mul_of_nonneg_left hu hp']

open Lean in
run_cmd do
  for nm in #[``truncate_norm,``potential_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
