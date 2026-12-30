import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Frames
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Compact

/-! Orthogonal codebooks reach single-user performance; silent users guess. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {n K M : ℕ} [NeZero M]

open Classical in
/-- Maximum-likelihood decoding of each user on its own codebook, ties broken uniformly. -/
noncomputable def mlDecoder (c : Codebooks n K M) : Decoder n K M where
  b y i m := (if lik (c i m) y = maxLik (c i) y then 1 else 0) /
    ∑ l, if lik (c i l) y = maxLik (c i) y then (1:ℝ) else 0
  measurable i m := by
    have h : ∀ l, Measurable fun y => if lik (c i l) y = maxLik (c i) y then (1:ℝ) else 0 := fun l =>
      Measurable.ite (measurableSet_eq_fun (continuous_lik _).measurable (continuous_maxLik _).measurable)
        measurable_const measurable_const
    exact (h m).div (Finset.measurable_sum _ fun l _ => h l)
  nonneg y i m := by positivity
  sum_one y i := by
    rw [← Finset.sum_div]
    refine div_self (ne_of_gt ?_)
    obtain ⟨m, hm⟩ := exists_maxLik (c i) y
    refine Finset.sum_pos' (fun l _ => by positivity) ⟨m, Finset.mem_univ m, ?_⟩
    rw [if_pos (by first | exact hm | exact hm.symm)]; exact one_pos

/-- Users with mutually orthogonal codebooks do not disturb each other. -/
theorem success_orthogonal (c : Codebooks n K M) (h : ∀ i j, i ≠ j → ∀ m m', ⟪c i m, c j m'⟫ = 0) (i : Fin K) :
    success c (mlDecoder c) i = Pc (c i) := by
  classical
  rw [success_eq_Pc_sub, sub_eq_self]
  have hl : ∀ w y, loss c (mlDecoder c) i w y = 0 := by
    intro w y
    have hr : ∀ m, lik (c i m) (y - rest c i w) = lik (c i m) y := fun m => by
      have : ⟪c i m, rest c i w⟫ = 0 := by
        rw [rest, inner_sum]
        refine Finset.sum_eq_zero fun j hj => h i j ?_ _ _
        rintro rfl; simp at hj
      rw [lik, lik, inner_sub_right, this, sub_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hm : lik (c i l) y = maxLik (c i) y
    · rw [(cost_eq_zero_iff (c i) l _).2, mul_zero]
      rw [hr, hm]; simp only [maxLik, hr]
    · simp [mlDecoder, hm]
  simp [regret, hl, avg]

/-- Isometries with mutually orthogonal ranges. -/
lemma exists_orthogonal_isometries {N d : ℕ} (h : N * d ≤ n) :
    ∃ ι : Fin N → (Euc d →ₗᵢ[ℝ] Euc n), ∀ i j, i ≠ j → ∀ x y, ⟪ι i x, ι j y⟫ = 0 := by
  classical
  let e : Fin N × Fin d ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let f : Fin N → (Euc d →ₗ[ℝ] Euc n) := fun i => b.toBasis.constr ℝ (fun j => B (e (i, j)))
  have hf : ∀ i j, f i (b j) = B (e (i, j)) := fun i j => by
    have := b.toBasis.constr_basis ℝ (fun j => B (e (i, j))) j
    simpa [f] using this
  have hfs : ∀ i x, f i x = ∑ j, x j • B (e (i, j)) := fun i x => by
    simp [f, b, Module.Basis.constr_apply_fintype]
  let ι : Fin N → (Euc d →ₗᵢ[ℝ] Euc n) := fun i => (f i).isometryOfOrthonormal (v := b.toBasis)
    (by simpa using b.orthonormal) (by
      have := B.orthonormal.comp (fun j => e (i, j)) (fun x y hxy => by simpa using e.injective hxy)
      convert this using 1
      funext j; simpa using hf i j)
  refine ⟨ι, fun i j hij x y => ?_⟩
  show ⟪f i x, f j y⟫ = 0
  rw [hfs, hfs, sum_inner]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.1 B.orthonormal, if_neg, mul_zero, mul_zero]
  intro h; have := e.injective h; simp only [Prod.mk.injEq] at this; exact hij this.1

/-- `N` users transmit in private dimensions, the other `K - N` stay silent and guess. -/
theorem achievable_mixture {N D : ℕ} (hNK : N ≤ K) (C : Fin M → Euc D) (hd : N * affDim C ≤ n) {A ε : ℝ}
    (hA : 0 ≤ A) (hC : ∀ m, ‖C m‖ ^ 2 ≤ A)
    (hε : ((N:ℝ) * (1 - Pc C) + ((K:ℝ) - N) * (1 - 1 / M)) / K ≤ ε) : Achievable n K M ε A := by
  classical
  have hle : affDim C ≤ D := (Submodule.finrank_le _).trans (by simp)
  obtain ⟨d, hdd⟩ : ∃ d, d = affDim C := ⟨_, rfl⟩
  rw [← hdd] at hd hle
  obtain ⟨ι₀, u, C', hu, hCC, hnorm⟩ := exists_reduction_dim hle C hdd.ge
  have hPc : Pc C = Pc C' := by
    conv_lhs => rw [show C = fun m => u + ι₀ (C' m) from funext hCC]
    exact Pc_isometry ι₀ u hu C'
  obtain ⟨ι, hι⟩ := exists_orthogonal_isometries hd
  let c : Codebooks n K M := fun i m => if h : i.1 < N then ι ⟨i.1, h⟩ (C' m) else 0
  have horth : ∀ i j, i ≠ j → ∀ m m', ⟪c i m, c j m'⟫ = 0 := by
    intro i j hij m m'
    by_cases h1 : i.1 < N <;> by_cases h2 : j.1 < N <;> simp only [c, h1, h2, dif_pos, dif_neg, not_false_eq_true, inner_zero_left, inner_zero_right]
    exact hι _ _ (fun h => hij (Fin.ext (by simpa using h))) _ _
  have hs : ∀ i, success c (mlDecoder c) i = if i.1 < N then Pc C else 1 / (M:ℝ) := fun i => by
    rw [success_orthogonal c horth]
    by_cases h : i.1 < N
    · rw [if_pos h, hPc, ← Pc_isometry (ι ⟨i.1, h⟩) 0 (by simp) C']
      congr 1; funext m; simp [c, h]
    · rw [if_neg h, ← Pc_zero (F := Euc n)]
      congr 1; funext m; simp [c, h]
  refine ⟨c, mlDecoder c, fun i m => ?_, ?_⟩
  · by_cases h : i.1 < N
    · simp only [c, h, dif_pos, (ι _).norm_map]; exact (hnorm m).trans (hC m)
    · simpa [c, h] using hA
  · refine le_trans (le_of_eq ?_) hε
    unfold pupe
    congr 1
    simp_rw [hs]
    have hcard : (Finset.univ.filter fun i : Fin K => i.1 < N).card = N := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right hNK
    have hcard' : ((Finset.univ.filter fun i : Fin K => ¬ i.1 < N).card : ℝ) = K - N := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (fun i => i.1 < N)
      rw [hcard, Finset.card_univ, Fintype.card_fin] at this
      have : (N:ℝ) + (Finset.univ.filter fun i : Fin K => ¬ i.1 < N).card = K := by exact_mod_cast this
      linarith
    have : ∀ i : Fin K, 1 - (if i.1 < N then Pc C else 1 / (M:ℝ)) = if i.1 < N then 1 - Pc C else 1 - 1 / (M:ℝ) :=
      fun i => by split_ifs <;> rfl
    simp_rw [this]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, hcard']

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
