import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.EmbeddingAlgebra
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.HessianWeights
import Lean.Util.CollectAxioms

/-! The Euclidean embedding on the interior of the probability simplex. -/

open Finset
open scoped InnerProductSpace

open scoped Nat

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

private theorem deletionHessian_symm {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (a b : α) : deletionHessian f a b = deletionHessian f b a := by
  by_cases h : a = b
  · simp [h]
  · have h' : b ≠ a := fun hh => h hh.symm
    rw [deletionHessian,deletionHessian,if_neg h,if_neg h']
    congr 1
    ext z
    simp only [Finset.mem_erase,and_left_comm]

private theorem deletionHessian_pos {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (hf : ∀ a,0 ≤ f a) (a b : α) : 0 ≤ deletionHessian f a b := by
  unfold deletionHessian
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun a _ => hf a

/-- Interior embedding, with the distribution-dependent bound on its energy. -/
theorem interior_hash_embedding {d : ℕ} (hk : 4 ≤ d+1) (f : Fin (d+1) → ℝ)
    (hf : ∀ a, 0 < f a) (hf1 : ∑ a, f a = 1) :
    ∃ z : Fin (d+1) → EuclideanSpace ℝ (Fin d),
      (∀ a b, pairWeight (d+1) f a b ≤ ‖z a-z b‖^2) ∧
      (∑ a, f a*‖z a‖^2) ≤
        ((((d+1-2)! : ℕ) : ℝ)/(d+1 : ℕ)) * elementary Finset.univ (d+1-2) f := by
  classical
  let k := d+1
  let E := elementary Finset.univ (k-1) f
  let c : ℝ := (((k-3)! : ℕ) : ℝ)
  let cor : ℝ := c*((k : ℝ)-2)/((k : ℝ)-1)
  let v (a : Fin k) := Real.sqrt (cor/E)*deletionGradient f a
  let D (a b : Fin k) := c*deletionHessian f a b+(v a-v b)^2/2
  have hk' : 3 ≤ Fintype.card (Fin k) := by simp only [Fintype.card_fin,k]; omega
  have hk2 : (2:ℝ) < k := by exact_mod_cast (show 2 < k by dsimp [k]; omega)
  have hk1 : (1:ℝ) < k := by linarith
  have hkp : (0:ℝ) < k := by linarith
  have hD := deletion_distance_correction f hk' hf hf1
  simp only [Fintype.card_fin] at hD
  change (∀ x : Fin k → ℝ, (∑ a, x a)=0 → (∑ a, ∑ b, x a*x b*D a b) ≤ 0) ∧
    (∑ a, ∑ b, f a*f b*D a b) = (cor/E)*(∑ a, f a*(deletionGradient f a)^2) at hD
  have hsymm (a b : Fin k) : D a b = D b a := by dsimp [D]; rw [deletionHessian_symm f a b]; ring
  have hdiag (a : Fin k) : D a a = 0 := by simp [D,deletionHessian]
  obtain ⟨W,hW⟩ := euclidean_distance_matrix D hsymm hdiag hD.1
  let z (a : Fin k) := W a-∑ b, f b • W b
  refine ⟨z,?_,?_⟩
  · intro a b
    have he : z a-z b = W a-W b := by dsimp [z]; abel
    rw [he,hW a b]
    have hh : pairWeight k f a b = c*deletionHessian f a b := by
      by_cases hab : a = b
      · simp only [pairWeight,deletionHessian,if_pos hab,mul_zero]
      · simp only [pairWeight,deletionHessian,if_neg hab,Fintype.card_fin] <;> rfl
    rw [hh]
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (v a-v b)^2/2)
  · have hbound := (embedding_cost_identity f hk' hf).1
    simp only [Fintype.card_fin] at hbound
    have hE : 0 < E := by
      have h := (reciprocal_sums f hk' hf).1
      rw [Fintype.card_fin] at h
      change E = _ at h
      rw [h]
      exact mul_pos (Finset.prod_pos fun a _ => hf a)
        (Finset.sum_pos (fun a _ => inv_pos.mpr (hf a))
          ⟨⟨0,Nat.succ_pos d⟩,Finset.mem_univ _⟩)
    have hcost : (∑ a,f a*‖z a‖^2) = ((∑ a, ∑ b, f a*f b*D a b)/2) := by
      have h := weighted_energy_center f W hf1
      dsimp only at h
      simp only [hW] at h
      exact h
    rw [hcost,hD.2]
    have hcor : 0 ≤ cor := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk2.le)) (sub_nonneg.mpr hk1.le)
    have hsum : (∑ a,f a*(deletionGradient f a)^2) ≤
        2*((k:ℝ)-1)*E*elementary Finset.univ (k-2) f/k :=
      (le_div_iff₀ hkp).2 (by
        rw [mul_comm]
        simpa only [deletionGradient,Fintype.card_fin,E,k] using hbound)
    have hfact : c*((k:ℝ)-2) = (((k-2)! : ℕ) : ℝ) := by
      have h : k-2 = (k-3)+1 := by dsimp [k]; omega
      have hnat : (k-2)! = (k-2)*(k-3)! := by
        conv_lhs => rw [h,Nat.factorial_succ]
        rw [← h]
      have hsub : (k:ℝ)-2 = ((k-2 : ℕ) : ℝ) := by
        simpa only [Nat.cast_ofNat] using
          (Nat.cast_sub (show 2 ≤ k by dsimp [k]; omega) : ((k-2 : ℕ) : ℝ) = (k:ℝ)-(2:ℕ)).symm
      rw [hsub,hnat,Nat.cast_mul]
      change c*(((k-2 : ℕ) : ℝ)) = (((k-2 : ℕ) : ℝ))*c
      ring
    calc
      _ ≤ (cor/E)*(2*((k:ℝ)-1)*E*elementary Finset.univ (k-2) f/k)/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (div_nonneg hcor hE.le)) (by norm_num)
      _ = _ := by
        change cor/E*(2*((k:ℝ)-1)*E*elementary Finset.univ (k-2) f/k)/2 =
          ((((k-2)! : ℕ) : ℝ)/(k:ℝ))*elementary Finset.univ (k-2) f
        rw [← hfact]
        dsimp only [cor]
        field_simp <;> ring

run_cmd do
  for result in #[``interior_hash_embedding] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
