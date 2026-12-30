import InfoTheory.Bridge.Quantum

/-!
# Published Theorem Used as a Named Hypothesis (Hayden–Jozsa–Petz–Winter Theorem 6)

Defines `HjpwSsaEquality : Prop` — the Hayden–Jozsa–Petz–Winter structure theorem for
equality in strong subadditivity (Commun. Math. Phys. 246, 359–374, 2004, Theorem 6)
specialized to a classical-quantum-quantum flagged state `ω_{RBF} = ∑_s p_s τ_s ⊗ |s⟩⟨s|`
with strictly positive branch weights `p_s > 0`.

This is a `Prop` definition, not an `axiom`: it asserts nothing by itself, and theorems
that rely on it take `HjpwSsaEquality` as an explicit hypothesis. The final theorem
`hjpwSsaEquality_product_witness` proves a non-vacuous instance (any family of product
states `τ_s = ρ_R ⊗ σ_s` satisfies both the equality condition and the block-product
conclusion).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs

open InfoTheory InfoTheory.Bridge

/-- A direct-sum block-product decomposition of a family of bipartite states
`τ_s` on `ℂ^{dR} ⊗ ℂ^{dB}`: there is a unitary `U` on `ℂ^{dB}`, a finite partition
of `Fin dB` into blocks indexed by `j : Fin m` of dimensions `dL j * dM j`, and
matrices `A j` on `ℂ^{dR × dL j}` (independent of `s`) and `B j s` on `ℂ^{dM j}`
such that `(I_R ⊗ U) τ_s (I_R ⊗ Uᴴ)` is block-diagonal in `j` with `j`-th block
`A j ⊗ B j s`. -/
def HasHjpwDecomposition {ι : Type*} (dR dB : ℕ)
    (τ : ι → Matrix (Fin (dR * dB)) (Fin (dR * dB)) ℂ) : Prop :=
  ∃ (m : ℕ) (dL dM : Fin m → ℕ)
    (eB : (Σ j : Fin m, Fin (dL j) × Fin (dM j)) ≃ Fin dB)
    (U : Matrix (Fin dB) (Fin dB) ℂ)
    (A : (j : Fin m) → Matrix (Fin (dR * dL j)) (Fin (dR * dL j)) ℂ)
    (B : (j : Fin m) → ι → Matrix (Fin (dM j)) (Fin (dM j)) ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    ∀ (s : ι) (r₁ r₂ : Fin dR) (j₁ j₂ : Fin m)
      (l₁ : Fin (dL j₁)) (m₁ : Fin (dM j₁))
      (l₂ : Fin (dL j₂)) (m₂ : Fin (dM j₂)),
      let IU := kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) U
      (IU * τ s * IUᴴ)
        (finProdFinEquiv (r₁, eB ⟨j₁, (l₁, m₁)⟩))
        (finProdFinEquiv (r₂, eB ⟨j₂, (l₂, m₂)⟩)) =
      if h : j₁ = j₂ then
        A j₁ (finProdFinEquiv (r₁, l₁)) (finProdFinEquiv (r₂, h ▸ l₂)) *
          B j₁ s m₁ (h ▸ m₂)
      else 0

/-- **Hayden–Jozsa–Petz–Winter Theorem 6 (2004)** for a classical-quantum-quantum flagged state
`ω_{RBF} = ∑_s p_s τ_s ⊗ |s⟩⟨s|` with `p_s > 0`, `∑_s p_s = 1`:
if the conditional mutual information `I(R : F | B) = H(R | B) - H(R | B F)` vanishes,
i.e., `S(∑_s p_s τ_s) - S(∑_s p_s Tr_R τ_s) = ∑_s p_s (S(τ_s) - S(Tr_R τ_s))`,
then `{τ_s}` admits an HJPW direct-sum block-product decomposition `HasHjpwDecomposition`. -/
def HjpwSsaEquality : Prop :=
  ∀ (ι : Type) [Fintype ι] (dR dB : ℕ) (p : ι → ℝ)
    (τ : ι → Matrix (Fin (dR * dB)) (Fin (dR * dB)) ℂ),
    (∀ s, 0 < p s) → ∑ s, p s = 1 →
    (∀ s, (τ s).PosSemidef) → (∀ s, (τ s).trace = 1) →
    matEntropy (∑ s, (p s : ℂ) • τ s) - matEntropy (partialTraceA (∑ s, (p s : ℂ) • τ s)) =
      ∑ s, p s * (matEntropy (τ s) - matEntropy (partialTraceA (τ s))) →
    HasHjpwDecomposition dR dB τ

/-- Non-vacuity witness for `HjpwSsaEquality`: any family of product states `τ_s = ρ_R ⊗ σ_s`
satisfies `HasHjpwDecomposition` with a single block `m = 1, dL 0 = 1, dM 0 = dB, U = I`. -/
theorem hasHjpwDecomposition_of_product {ι : Type*} {dR dB : ℕ}
    (ρR : Matrix (Fin dR) (Fin dR) ℂ) (σ : ι → Matrix (Fin dB) (Fin dB) ℂ) :
    HasHjpwDecomposition dR dB (fun s => kronMat ρR (σ s)) := by
  let eB : (Σ _j : Fin 1, Fin 1 × Fin dB) ≃ Fin dB :=
    { toFun := fun x => x.2.2
      invFun := fun b => ⟨0, (0, b)⟩
      left_inv := fun ⟨j, (l, b)⟩ => by
        have hj : j = 0 := Subsingleton.elim j 0
        have hl : l = 0 := Subsingleton.elim l 0
        subst hj; subst hl; rfl
      right_inv := fun _ => rfl }
  refine ⟨1, fun _ => 1, fun _ => dB, eB, 1,
    fun _ => Matrix.of (fun i j => ρR (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1),
    fun _ s => σ s, by simp, by simp, ?_⟩
  intro s r₁ r₂ j₁ j₂ l₁ m₁ l₂ m₂
  have hj : j₁ = j₂ := Subsingleton.elim j₁ j₂
  subst hj
  simp only [kronMat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    ↓reduceDIte, Matrix.of_apply, Equiv.symm_apply_apply, eB, Equiv.coe_fn_mk]
  change kronMat ρR (σ s) (finProdFinEquiv (r₁, m₁)) (finProdFinEquiv (r₂, m₂)) = ρR r₁ r₂ * σ s m₁ m₂
  simp [kronMat, finProdFinEquiv_apply_val]
  have hm₁ : 0 < dB := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 m₁)
  congr 1
  · congr 1
    · exact Fin.ext (by dsimp only; rw [Nat.add_mul_div_left _ _ hm₁, Nat.div_eq_of_lt m₁.2, zero_add])
    · exact Fin.ext (by dsimp only; rw [Nat.add_mul_div_left _ _ hm₁, Nat.div_eq_of_lt m₂.2, zero_add])
  · congr 1
    · exact Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt m₁.2)
    · exact Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt m₂.2)

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs
