import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.BoundaryEmbedding
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SphericalExponent
import Lean.Util.CollectAxioms

/-! The universal embedding scale and the matching energy lower bound at
the uniform distribution. -/

open Finset InfoTheory
open scoped InnerProductSpace

open scoped Nat

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

theorem fkConstant_pos {k : ℕ} (hk : 0 < k) : 0 < fkConstant k := by
  unfold fkConstant
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos hk' _)

/-- The simplex maximum of the energy cap is exactly half the
Fredman–Komlós scale. -/
theorem embedding_uniform_scale {k : ℕ} (hk : 4 ≤ k) :
    ((((k-2)! : ℕ) : ℝ)/(k:ℝ)) * ((Nat.choose k (k-2) : ℝ)/(k:ℝ)^(k-2)) = fkConstant k/2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hfacts := Nat.choose_mul_factorial_mul_factorial (show k-2 ≤ k by omega)
  rw [show k-(k-2) = 2 by omega] at hfacts
  have hfacts' : (Nat.choose k (k-2) : ℝ)*(((k-2)! : ℕ) : ℝ)*2 = (((k)! : ℕ) : ℝ) := by
    exact_mod_cast hfacts
  rw [fkConstant, show k-1 = (k-2)+1 by omega,pow_succ, ← hfacts']
  field_simp

theorem symmetric_embedding_energy_bound {k : ℕ} (hk : 4 ≤ k)
    (f : Fin k → ℝ) (hf : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) :
    ((((k-2)! : ℕ) : ℝ)/(k:ℝ)) * elementary Finset.univ (k-2) f ≤ fkConstant k/2 := by
  letI : NeZero k := ⟨by omega⟩
  have h := elementary_simplex_maximum (k-4) hf hf1
  rw [show k-4+2 = k-2 by omega, Fintype.card_fin] at h
  exact (mul_le_mul_of_nonneg_left h (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq
    (embedding_uniform_scale hk)

theorem uniform_pairWeight {k : ℕ} (hk : 4 ≤ k) {a b : Fin k} (hab : a ≠ b) :
    pairWeight k (fun _ => 1/(k:ℝ)) a b = (((k-2)! : ℕ) : ℝ)/(k:ℝ)^(k-3) := by
  have hcard : ((Finset.univ.erase a).erase b).card = k-2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]
    omega
  have hfactor : ((k-3)! : ℕ) * (k-2) = (k-2)! := by
    conv_rhs => rw [show k-2 = (k-3)+1 by omega, Nat.factorial_succ]
    rw [show k-3+1 = k-2 by omega,Nat.mul_comm]
  have hc : Nat.choose (k-2) (k-3) = k-2 := by
    rw [show k-3 = (k-2)-1 by omega,Nat.choose_symm (by omega),Nat.choose_one_right]
  rw [pairWeight,if_neg hab,elementary_const_eval,hcard,hc, ← mul_assoc,← Nat.cast_mul,hfactor]
  rw [one_div,inv_pow,div_eq_mul_inv]

theorem uniform_hash_embedding_optimal {k : ℕ} (hk : 4 ≤ k) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (z : Fin k → V)
    (hdist : ∀ a b, a ≠ b → pairWeight k (fun _ => 1/(k:ℝ)) a b ≤ ‖z a-z b‖^2) :
    fkConstant k/2 ≤ ∑ a, (1/(k:ℝ))*‖z a‖^2 := by
  let u := 1/(k:ℝ)
  let μ := ∑ a, u • z a
  let g := (((k-2)! : ℕ) : ℝ)/(k:ℝ)^(k-3)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hu : 0 < u := div_pos one_pos hk'
  have hU : ∑ _a : Fin k, u = 1 := by simp [u,nsmul_eq_mul,hk'.ne']
  have hvar := weighted_energy_center (fun _ : Fin k => u) z hU
  have hm : (∑ a, u*⟪z a,μ⟫_ℝ) = ‖μ‖^2 := by
    calc
      _ = ⟪∑ a, u • z a,μ⟫_ℝ := by simp only [sum_inner,real_inner_smul_left]
      _ = _ := real_inner_self_eq_norm_sq μ
  have hvar' : (∑ a, u*‖z a-μ‖^2) = (∑ a, u*‖z a‖^2)-‖μ‖^2 := by
    calc
      _ = ∑ a : Fin k, (u*‖z a‖^2-2*(u*⟪z a,μ⟫_ℝ)+u*‖μ‖^2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum Finset.univ (fun a => u*⟪z a,μ⟫_ℝ) 2,hm,
          ← Finset.sum_mul Finset.univ (fun _ : Fin k => u) (‖μ‖^2),hU,one_mul]
        ring
  change (∑ a, u*‖z a-μ‖^2) = (∑ a, ∑ b, u*u*‖z a-z b‖^2)/2 at hvar
  have hpair (a b : Fin k) : u*u*(if a = b then 0 else g) ≤ u*u*‖z a-z b‖^2 := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hu.le hu.le)
    by_cases hab : a = b
    · simp [hab]
    · rw [if_neg hab]
      change (((k-2)! : ℕ) : ℝ)/(k:ℝ)^(k-3) ≤ ‖z a-z b‖^2
      rw [← uniform_pairWeight hk hab]
      exact hdist a b hab
  have hcount (a : Fin k) : (∑ b : Fin k, u*u*(if a = b then 0 else g)) = (k-1 : ℕ)*u*u*g := by
    have he (b : Fin k) : u*u*(if a = b then 0 else g) = u*u*g-(if a=b then u*u*g else 0) := by
      by_cases h : a = b <;> simp [h]
    simp only [he, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    ring
  have hfacts : (k:ℝ)*((k:ℝ)-1)*(((k-2)! : ℕ) : ℝ) = (((k)! : ℕ) : ℝ) := by
    have h : k*(k-1)*(k-2)! = (k)! := by
      conv_rhs => rw [show k = (k-1)+1 by omega,Nat.factorial_succ,
        show k-1 = (k-2)+1 by omega,Nat.factorial_succ]
      rw [show k-2+1 = k-1 by omega,show k-1+1 = k by omega]
      ring
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ k by omega)]
    exact_mod_cast h
  calc
    _ = (∑ a : Fin k, ∑ b : Fin k, u*u*(if a = b then 0 else g))/2 := by
      simp only [hcount,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [fkConstant,show k-1 = (k-3)+2 by omega,pow_add,← hfacts]
      dsimp [u,g]
      push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 3 ≤ k by omega)]
      field_simp <;> ring
    _ ≤ (∑ a : Fin k, ∑ b : Fin k, u*u*‖z a-z b‖^2)/2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b) (by norm_num)
    _ = (∑ a, u*‖z a‖^2)-‖μ‖^2 := hvar.symm.trans hvar'
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- The exact embedding lemma for the positive support, including the
equality and optimality clauses at the uniform distribution. -/
theorem perfect_hash_euclidean_embedding {d : ℕ} (hk : 4 ≤ d+1)
    (f : Fin (d+1) → ℝ) (hf : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) :
    let k := d+1
    let S := (Finset.univ : Finset (Fin k)).filter (fun a => 0 < f a)
    let B := ((((k-2)! : ℕ) : ℝ)/(k:ℝ))*elementary Finset.univ (k-2) f
    let F := fkConstant k/2
    let energy (z : S → EuclideanSpace ℝ (Fin d)) := ∑ a : S, f a.val*‖z a‖^2
    let distance (z : S → EuclideanSpace ℝ (Fin d)) := ∀ a b : S,
      a ≠ b → pairWeight k f a.val b.val ≤ ‖z a-z b‖^2
    ∃ z, distance z ∧ energy z ≤ B ∧ B ≤ F ∧
      ((∀ a, f a = 1/(k:ℝ)) → energy z = B ∧ B = F ∧
        ∀ z', distance z' → energy z ≤ energy z') := by
  classical
  intro k S B F energy distance
  obtain ⟨z,hD,hB⟩ := supported_hash_embedding hk f hf hf1
  refine ⟨z,fun a b _ => hD a b,hB,symmetric_embedding_energy_bound hk f hf hf1,fun hU => ?_⟩
  have hw : 0 < (1/(k:ℝ)) := by
    have h : (0:ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
    exact div_pos one_pos h
  have hmem (a : Fin k) : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a,by rw [hU]; exact hw⟩
  have hf' : f = (fun _ => 1/(k:ℝ)) := funext hU
  have hBF : B = F := by
    dsimp only [B,F]
    rw [hf',elementary_const_eval,Finset.card_univ,Fintype.card_fin,div_pow,one_pow]
    simpa only [div_eq_mul_inv,one_mul] using embedding_uniform_scale hk
  have hopt (z' : S → EuclideanSpace ℝ (Fin d)) (hd' : distance z') : F ≤ energy z' := by
    let v (a : Fin k) := z' ⟨a,hmem a⟩
    have hv (a b : Fin k) (hab : a ≠ b) :
        pairWeight k (fun _ => 1/(k:ℝ)) a b ≤ ‖v a-v b‖^2 := by
      rw [← hf']
      exact hd' ⟨a,hmem a⟩ ⟨b,hmem b⟩ (fun h => hab (congrArg Subtype.val h))
    have he : (∑ a, (1/(k:ℝ))*‖v a‖^2) = energy z' := by
      dsimp only [energy]
      let hequiv : Fin k ≃ S := ⟨fun a => ⟨a,hmem a⟩,Subtype.val,fun _ => rfl,fun _ => Subtype.ext rfl⟩
      rw [← hequiv.sum_comp (fun a => f a.val*‖z' a‖^2)]
      exact Finset.sum_congr rfl fun a _ => by simp only [v,hequiv,Equiv.coe_fn_mk,hU]
    rw [← he]
    exact uniform_hash_embedding_optimal hk v hv
  have he : energy z = B := le_antisymm hB (hBF.le.trans (hopt z (fun a b _ => hD a b)))
  exact ⟨he,hBF,fun z' hd' => (he.trans hBF).le.trans (hopt z' hd')⟩

run_cmd do
  for result in #[``fkConstant_pos, ``embedding_uniform_scale, ``symmetric_embedding_energy_bound, ``uniform_pairWeight,
      ``uniform_hash_embedding_optimal, ``perfect_hash_euclidean_embedding] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
