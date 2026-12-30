import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Subsample
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Thinning
variable {A : Type} (f : Fin 3 → A → ℝ) (S : Finset A)

/-- Selection of a prescribed number of messages, simultaneously
controlling error and both distortions. -/
theorem small_subset {k : ℕ} {B δ : ℝ} (hk : 0 < k) (hs : k ≤ S.card)
    (hb : ∀ i x, x ∈ S → f i x ∈ Set.Icc 0 B)
    (hd : 0 ≤ δ) (hc : 3*B^2 ≤ k*δ^2) :
    ∃ T ⊆ S, T.card = k ∧ ∀ i, avg T (f i) ≤ avg S (f i) + δ := by
  let g := fun i x => f i x - avg S (f i)
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hk.trans_le hs
  have h₁ (x) (hx : x ∈ S) : ∑ j, (g j x)^2 ≤ 3*B^2 := by
    calc
      _ ≤ ∑ _j : Fin 3, B^2 := by
        refine sum_le_sum fun j _ => ?_
        have ha := avg_bounds S (hb j) (card_pos.mp (hk.trans_le hs))
        have hf := hb j x hx
        have hz : |g j x| ≤ B := by
          apply abs_le.mpr
          dsimp [g]
          constructor <;> linarith only [ha.1,ha.2,hf.1,hf.2]
        simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
      _ = _ := by simp
  have h₂ : energy g S ≤ S.card * (3*B^2) := by
    have h0 (i) : ∑ x ∈ S, g i x = 0 := by
      simp only [g,avg,sum_sub_distrib,sum_const,nsmul_eq_mul]
      field_simp
      <;> ring
    simp only [energy,h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
    positivity
  obtain ⟨T,ht,he,hu⟩ := select g S hk hs h₁ h₂
  refine ⟨T,ht,he,fun i => ?_⟩
  have hu' := (single_le_sum (f:=fun j => (∑ x ∈ T, g j x)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans hu
  have h3 : (∑ x ∈ T, g i x)^2 ≤ ((k:ℝ)*δ)^2 := by
    rw [mul_pow,sq (k:ℝ),mul_assoc]
    exact hu'.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  have h4 := le_of_sq_le_sq h3 (mul_nonneg (Nat.cast_nonneg _) hd)
  simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,he] at h4
  unfold avg
  rw [he,div_le_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)]
  unfold avg at h4
  linarith only [h4]
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.small_subset] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
