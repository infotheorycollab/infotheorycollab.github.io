import Mathlib

/-!
# Histogram-collision lower bound (pair lower bound in Theorem 1(a))

Let `φ_t ≥ 0` be weights and `ℓ_t` log-ratios on a finite set `T`, for coordinates
`t ∈ Fin n`.  Assume the coordinates split into
* `I`: `φ_t = ψ`, `ℓ_t = L`;
* `J`: `φ_t = ψ ∘ σ`, `ℓ_t = -L ∘ σ` (for a permutation `σ` of `T`), with `|J| = |I| = k`;
* the rest, where `ℓ_t = 0` on the support of `φ_t`.

Then the mass of `{∑_t ℓ_t(c_t) = 0}` is at least `(k+1)^{-|T|}` times the total mass.
The proof regroups the coordinates in the convolution algebra `ℝ[ℝ]` and applies
Cauchy–Schwarz over the at most `(k+1)^{|T|}` possible values of `∑_{t ∈ I} L(c_t)`.
-/

open scoped BigOperators
open Finset AddMonoidAlgebra

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- Expansion of a product of "one-coordinate polynomials". -/
lemma prod_sum_single {T : Type*} [Fintype T] [DecidableEq T] {m : ℕ} (g f : Fin m → T → ℝ) :
    ∏ t, ∑ τ, (single (g t τ) (f t τ) : AddMonoidAlgebra ℝ ℝ) =
      ∑ c : Fin m → T, single (∑ t, g t (c t)) (∏ t, f t (c t)) := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun c _ => AddMonoidAlgebra.prod_single _ _ _

/-- Values of an additive statistic of `k` coordinates lie in a set of size `≤ (k+1)^{|T|}`. -/
lemma sum_mem_vals {T : Type*} [Fintype T] [DecidableEq T] (L : T → ℝ) {k : ℕ} (c : Fin k → T) :
    ∑ t, L (c t) ∈ (Finset.univ : Finset (T → Fin (k + 1))).image
      (fun h => ∑ τ, (h τ : ℝ) * L τ) := by
  rw [Finset.mem_image]
  refine ⟨fun τ => ⟨(Finset.univ.filter fun t => c t = τ).card, Nat.lt_succ_of_le ?_⟩,
    Finset.mem_univ _, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · simp only
    rw [← Finset.sum_fiberwise Finset.univ c (fun t => L (c t))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]), sum_const,
      nsmul_eq_mul]

/-- Cauchy–Schwarz collision bound for one statistic. -/
lemma collision_cs {T : Type*} [Fintype T] [DecidableEq T] (L ψ : T → ℝ) (k : ℕ) :
    (∑ c : Fin k → T, ∏ t, ψ (c t)) ^ 2 ≤ ((k : ℝ) + 1) ^ Fintype.card T *
      ∑ c : Fin k → T, ∑ c' : Fin k → T,
        (if ∑ t, L (c t) = ∑ t, L (c' t) then (∏ t, ψ (c t)) * ∏ t, ψ (c' t) else 0) := by
  set V := (Finset.univ : Finset (T → Fin (k + 1))).image (fun h => ∑ τ, (h τ : ℝ) * L τ)
  set S : (Fin k → T) → ℝ := fun c => ∑ t, L (c t)
  set Pc : (Fin k → T) → ℝ := fun c => ∏ t, ψ (c t)
  set P : ℝ → ℝ := fun v => ∑ c : Fin k → T, if S c = v then Pc c else 0
  have hS : ∀ c, S c ∈ V := fun c => sum_mem_vals L c
  have hsumP : ∑ v ∈ V, P v = ∑ c, Pc c := by
    simp only [P]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq V (S c) (fun _ => Pc c), if_pos (hS c)]
  have hsq : ∑ v ∈ V, P v ^ 2 = ∑ c, ∑ c', (if S c = S c' then Pc c * Pc c' else 0) := by
    have hP2 : ∀ v, P v ^ 2 = ∑ c, ∑ c', (if S c = v then Pc c else 0) *
        (if S c' = v then Pc c' else 0) := fun v => by
      rw [sq]; exact Finset.sum_mul_sum _ _ _ _
    rw [Finset.sum_congr rfl (fun v _ => hP2 v), Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have : ∀ v, (if S c = v then Pc c else 0) * (if S c' = v then Pc c' else 0) =
        if v = S c then (if S c = S c' then Pc c * Pc c' else 0) else 0 := by
      intro v
      by_cases h1 : S c = v
      · subst h1; by_cases h2 : S c = S c'
        · simp [h2]
        · simp [h2, Ne.symm h2]
      · rw [if_neg h1, zero_mul, if_neg (Ne.symm h1)]
    simp only [this]
    rw [Finset.sum_ite_eq' V (S c), if_pos (hS c)]
  have hV : (V.card : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card T := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (T → Fin (k + 1))))
      (f := fun h => ∑ τ, (h τ : ℝ) * L τ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have hCS := sq_sum_le_card_mul_sum_sq (s := V) (f := P)
  rw [hsumP, hsq] at hCS
  refine hCS.trans (mul_le_mul_of_nonneg_right hV ?_)
  rw [← hsq]; exact Finset.sum_nonneg fun v _ => sq_nonneg _

/-- **Collision lemma.** -/
theorem collision {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} (I J : Finset (Fin n))
    (hIJ : Disjoint I J) (hcard : I.card = J.card) (φ ℓ : Fin n → T → ℝ)
    (hφ : ∀ t τ, 0 ≤ φ t τ) (hA : ∀ t, t ∉ I → t ∉ J → ∀ τ, φ t τ ≠ 0 → ℓ t τ = 0)
    (ψ L : T → ℝ) (σ : T ≃ T) (hI : ∀ t ∈ I, ∀ τ, φ t τ = ψ τ ∧ ℓ t τ = L τ)
    (hJ : ∀ t ∈ J, ∀ τ, φ t τ = ψ (σ τ) ∧ ℓ t τ = -L (σ τ)) :
    ∏ t, ∑ τ, φ t τ ≤ ((I.card : ℝ) + 1) ^ Fintype.card T *
      ∑ c : Fin n → T, if ∑ t, ℓ t (c t) = 0 then ∏ t, φ t (c t) else 0 := by
  set k := I.card
  set A := (Finset.univ : Finset (Fin n)) \ (I ∪ J) with hAdef
  set m : Fin n → AddMonoidAlgebra ℝ ℝ := fun t => ∑ τ, single (ℓ t τ) (φ t τ)
  set ZA := ∏ t ∈ A, ∑ τ, φ t τ
  set μ : AddMonoidAlgebra ℝ ℝ := ∑ τ, single (L τ) (ψ τ)
  set μ' : AddMonoidAlgebra ℝ ℝ := ∑ τ, single (-L τ) (ψ τ)
  have hsplit : ∀ f : Fin n → AddMonoidAlgebra ℝ ℝ,
      ∏ t, f t = (∏ t ∈ A, f t) * ((∏ t ∈ I, f t) * ∏ t ∈ J, f t) := by
    intro f
    rw [hAdef, ← Finset.prod_union hIJ, Finset.prod_sdiff (Finset.subset_univ _)]
  have hsplitR : ∀ f : Fin n → ℝ, ∏ t, f t = (∏ t ∈ A, f t) * ((∏ t ∈ I, f t) * ∏ t ∈ J, f t) := by
    intro f
    rw [hAdef, ← Finset.prod_union hIJ, Finset.prod_sdiff (Finset.subset_univ _)]
  have hmA : ∏ t ∈ A, m t = single 0 ZA := by
    have : ∀ t ∈ A, m t = single 0 (∑ τ, φ t τ) := by
      intro t ht
      have htA : t ∉ I ∧ t ∉ J := by
        simp only [hAdef, Finset.mem_sdiff, Finset.mem_union, not_or] at ht; exact ht.2
      simp only [m]
      have hs : (single 0 (∑ τ, φ t τ) : AddMonoidAlgebra ℝ ℝ) = ∑ τ, single (0 : ℝ) (φ t τ) :=
        map_sum (singleAddHom (0 : ℝ)) _ _
      rw [hs]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h0 : φ t τ = 0
      · rw [h0, single_zero, single_zero]
      · rw [hA t htA.1 htA.2 τ h0]
    rw [Finset.prod_congr rfl this, AddMonoidAlgebra.prod_single, Finset.sum_const_zero]
  have hmI : ∏ t ∈ I, m t = μ ^ k := by
    rw [Finset.prod_congr rfl (g := fun _ => μ), Finset.prod_const]
    intro t ht
    simp only [m, μ]
    exact Finset.sum_congr rfl fun τ _ => by rw [(hI t ht τ).1, (hI t ht τ).2]
  have hmJ : ∏ t ∈ J, m t = μ' ^ k := by
    rw [Finset.prod_congr rfl (g := fun _ => μ'), Finset.prod_const, ← hcard]
    intro t ht
    simp only [m, μ']
    rw [← Equiv.sum_comp σ (fun τ => single (-L τ) (ψ τ))]
    exact Finset.sum_congr rfl fun τ _ => by rw [(hJ t ht τ).1, (hJ t ht τ).2]
  have hpow : ∀ (g : T → ℝ), (∑ τ, (single (g τ) (ψ τ) : AddMonoidAlgebra ℝ ℝ)) ^ k =
      ∑ c : Fin k → T, single (∑ t, g (c t)) (∏ t, ψ (c t)) := by
    intro g
    have := prod_sum_single (m := k) (fun _ => g) (fun _ => ψ)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  -- coefficient of `∏ m` at `0`, two ways
  have hcoef1 : (∏ t, m t).coeff 0 =
      ∑ c : Fin n → T, if ∑ t, ℓ t (c t) = 0 then ∏ t, φ t (c t) else 0 := by
    simp only [m]
    rw [prod_sum_single, coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coeff_single, Finsupp.single_apply]
  have hcoef2 : (∏ t, m t).coeff 0 = ZA * ∑ c : Fin k → T, ∑ c' : Fin k → T,
      (if ∑ t, L (c t) = ∑ t, L (c' t) then (∏ t, ψ (c t)) * ∏ t, ψ (c' t) else 0) := by
    rw [hsplit, hmA, hmI, hmJ]
    simp only [μ, μ']
    rw [hpow L, hpow (fun τ => -L τ), Finset.sum_mul_sum, Finset.mul_sum, coeff_sum,
      Finset.sum_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, coeff_sum, Finset.sum_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [single_mul_single, single_mul_single, coeff_single, Finsupp.single_apply]
    simp only [Finset.sum_neg_distrib, zero_add]
    by_cases h : ∑ t, L (c t) = ∑ t, L (c' t)
    · rw [if_pos (by rw [h]; ring), if_pos h]
    · rw [if_neg (fun h' => h (by linarith)), if_neg h, mul_zero]
  -- total mass
  have htot : ∏ t, ∑ τ, φ t τ = ZA * ((∑ c : Fin k → T, ∏ t, ψ (c t)) ^ 2) := by
    rw [hsplitR]
    have hI' : ∏ t ∈ I, ∑ τ, φ t τ = (∑ τ, ψ τ) ^ k := by
      rw [Finset.prod_congr rfl (g := fun _ => ∑ τ, ψ τ), Finset.prod_const]
      intro t ht; exact Finset.sum_congr rfl fun τ _ => (hI t ht τ).1
    have hJ' : ∏ t ∈ J, ∑ τ, φ t τ = (∑ τ, ψ τ) ^ k := by
      rw [Finset.prod_congr rfl (g := fun _ => ∑ τ, ψ τ), Finset.prod_const, ← hcard]
      intro t ht
      rw [← Equiv.sum_comp σ ψ]
      exact Finset.sum_congr rfl fun τ _ => (hJ t ht τ).1
    have hk : ∑ c : Fin k → T, ∏ t, ψ (c t) = (∑ τ, ψ τ) ^ k := by
      have := Fintype.prod_sum (fun (_ : Fin k) (τ : T) => ψ τ)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [hI', hJ', hk]; ring
  have hZA : 0 ≤ ZA := Finset.prod_nonneg fun t _ => Finset.sum_nonneg fun τ _ => hφ t τ
  rw [htot, ← hcoef1, hcoef2]
  calc ZA * (∑ c : Fin k → T, ∏ t, ψ (c t)) ^ 2
      ≤ ZA * (((k : ℝ) + 1) ^ Fintype.card T * ∑ c : Fin k → T, ∑ c' : Fin k → T,
        (if ∑ t, L (c t) = ∑ t, L (c' t) then (∏ t, ψ (c t)) * ∏ t, ψ (c' t) else 0)) :=
        mul_le_mul_of_nonneg_left (collision_cs L ψ k) hZA
    _ = _ := by ring

end InfoTheory.PaperProofs.CqChannelLowRateReliability
