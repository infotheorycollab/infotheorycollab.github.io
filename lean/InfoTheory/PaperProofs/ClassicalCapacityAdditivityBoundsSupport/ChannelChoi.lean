import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation

/-!
# Choi matrices and tensor products of channels

Finite-dimensional Choi reconstruction in the Kraus model and the linear extension of
precomposition identities from product inputs to all bipartite matrices.
-/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix ComplexOrder

noncomputable section

open DepolarizingSideChannelPositivity (krausLinear normalizedChoi normalizedChoi_posSemidef_iff)

private theorem normalizedChoi_eq {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    normalizedChoi Φ = (1 / (d : ℂ)) •
      Matrix.of (fun p q : Fin d × Fin 2 => Φ (Matrix.single p.1 q.1 1) p.2 q.2) := by
  ext p q
  change (↑((Fintype.card (Fin d) : ℝ)⁻¹) : ℂ) * Φ (Matrix.single p.1 q.1 1) p.2 q.2 =
    (1 / (d : ℂ)) * Φ (Matrix.single p.1 q.1 1) p.2 q.2
  simp [one_div]

theorem choiMat_posSemidef {d : ℕ} (_hd : 0 < d) (N : QuantumChannel d 2) :
    (choiMat N).PosSemidef := by
  have hJ : choiMat N = normalizedChoi (krausLinear N.kraus) := by
    rw [normalizedChoi_eq, choiMat_eq_smul_unnormChoiMat]
    rfl
  -- Choi positivity for an arbitrary Kraus family follows from its column Gram matrix.
  let K : Matrix (Fin d × Fin 2) (Fin N.numKraus) ℂ :=
    fun p k => N.kraus k p.2 p.1
  rw [hJ, normalizedChoi_eq]
  have hgram : (Matrix.of (fun p q : Fin d × Fin 2 =>
      krausLinear N.kraus (Matrix.single p.1 q.1 1) p.2 q.2)) = K * Kᴴ := by
    ext ⟨i, r⟩ ⟨j, s⟩
    change (∑ a, N.kraus a * Matrix.single i j (1 : ℂ) * (N.kraus a)ᴴ) r s = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K,
      Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hgram, show (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  exact (Matrix.posSemidef_self_mul_conjTranspose K).smul (by positivity : (0 : ℂ) ≤ ((1 / (d : ℝ) : ℝ) : ℂ))

/-- Choi's criterion in the repository's trace-preserving Kraus model. -/
theorem choiCP_proved : ChoiCPTheorem := by
  intro d hd Φ htrace hChoi
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hJ : (normalizedChoi Φ).PosSemidef := by
    rw [normalizedChoi_eq, show (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact hChoi.smul (by positivity : (0 : ℂ) ≤ ((1 / (d : ℝ) : ℝ) : ℂ))
  obtain ⟨K, rfl⟩ := (normalizedChoi_posSemidef_iff Φ).mp hJ
  let ops : Fin (d * 2) → Matrix (Fin 2) (Fin d) ℂ := K ∘ finProdFinEquiv.symm
  have happ (X : Matrix (Fin d) (Fin d) ℂ) :
      (∑ k, ops k * X * (ops k)ᴴ) = krausLinear K X := by
    exact finProdFinEquiv.symm.sum_comp (fun k => K k * X * (K k)ᴴ)
  have htp : ∑ k, (ops k)ᴴ * ops k = 1 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro X
    calc
      ((∑ k, (ops k)ᴴ * ops k) * X).trace =
          (∑ k, ops k * X * (ops k)ᴴ).trace := by
        simp only [Matrix.sum_mul, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun k _ => (Matrix.trace_mul_cycle (ops k) X (ops k)ᴴ).symm
      _ = X.trace := by rw [happ, htrace]
      _ = (1 * X).trace := by rw [Matrix.one_mul]
    all_goals rfl
  exact ⟨⟨d * 2, ops, htp⟩, happ⟩

/-- A bipartite channel action is linear in its input matrix. -/
def tensorApplyLinear {d₁ d₂ e₁ e₂ : ℕ} (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) :
    Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ →ₗ[ℂ]
      Matrix (Fin (d₂ * e₂)) (Fin (d₂ * e₂)) ℂ where
  toFun := tensorChannelApply N M
  map_add' X Y := by
    simp [tensorChannelApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    simp [tensorChannelApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem kron_single {d e : ℕ} (i j : Fin d) (p q : Fin e) :
    kronMat (Matrix.single i j (1 : ℂ)) (Matrix.single p q 1) =
      Matrix.single (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) 1 := by
  ext a b
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  change ((Matrix.single i j (1 : ℂ)) (finProdFinEquiv.symm (finProdFinEquiv (a₁, a₂))).1
      (finProdFinEquiv.symm (finProdFinEquiv (b₁, b₂))).1) *
    ((Matrix.single p q (1 : ℂ)) (finProdFinEquiv.symm (finProdFinEquiv (a₁, a₂))).2
      (finProdFinEquiv.symm (finProdFinEquiv (b₁, b₂))).2) = _
  simp only [Equiv.symm_apply_apply, Matrix.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Two linear maps on a bipartite matrix space agree if they agree on product matrices. -/
theorem eq_of_tensor_products {d e : ℕ} {V : Type*}
    [AddCommMonoid V] [Module ℂ V]
    {F G : Matrix (Fin (d * e)) (Fin (d * e)) ℂ →ₗ[ℂ] V}
    (h : ∀ X : Matrix (Fin d) (Fin d) ℂ, ∀ Y : Matrix (Fin e) (Fin e) ℂ,
      F (kronMat X Y) = G (kronMat X Y)) : F = G := by
  have hsingle (a b : Fin (d * e)) : F (Matrix.single a b 1) = G (Matrix.single a b 1) := by
    obtain ⟨⟨i, p⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨j, q⟩, rfl⟩ := finProdFinEquiv.surjective b
    rw [← kron_single]
    exact h _ _
  ext X
  have hexpand : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp
  conv_lhs => rw [hexpand]
  conv_rhs => rw [hexpand]
  simp only [map_sum, map_smul, hsingle]

/-- A channel factorization on single-system matrices holds after tensoring any partner. -/
theorem tensor_precompose {d₁ d₂ d₃ e₁ e₂ : ℕ}
    (N : QuantumChannel d₁ d₃) (T : QuantumChannel d₁ d₂) (D : QuantumChannel d₂ d₃)
    (M : QuantumChannel e₁ e₂)
    (h : ∀ X, N.applyMat X = D.applyMat (T.applyMat X))
    (X : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    tensorChannelApply N M X =
      tensorChannelApply D M (tensorChannelApply T (idQuantumChannel e₁) X) := by
  have hlin : tensorApplyLinear N M =
      (tensorApplyLinear D M).comp (tensorApplyLinear T (idQuantumChannel e₁)) := by
    apply eq_of_tensor_products
    intro A B
    change tensorChannelApply N M (kronMat A B) =
      tensorChannelApply D M (tensorChannelApply T (idQuantumChannel e₁) (kronMat A B))
    rw [tensorChannelApply_kronMat, tensorChannelApply_kronMat, tensorChannelApply_kronMat, h]
    rw [idQuantumChannel_applyMat]
  exact LinearMap.congr_fun hlin X

end

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
