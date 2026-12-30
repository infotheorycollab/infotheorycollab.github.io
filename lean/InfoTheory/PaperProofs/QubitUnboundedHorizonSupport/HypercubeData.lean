import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Posterior
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.EntropyGap
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.CubeWalks

/-!
# The hypercube instance of the two-matrix data (setting of Lemma 3)

For `k` uses of `Z_p ∘ X_q` with `s = 1 - 2p ∈ [0,1)` and an arbitrary input `ρ`, the matrices
`A = √D K √D` and `B = (Z_p ∘ X_q)^{⊗k}(ρ) = √D (K ∘ C) √D` on `Fin (2^k)` satisfy the hypotheses
`TwoMatrixData` of the log-determinant expansion, with `K = (s^{d(x,y)})`,
`K⁻¹ = (1-s²)^{-k} ((-s)^{d(x,y)})` and `κ = (1-s²)^{-k}`.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp QubitShortBlock QubitEdgePenalty Bridge

variable {k : ℕ}

/-! ### Reindexing walk sums -/

section Reindex

variable {ι κ' : Type*} [Fintype ι] [Fintype κ'] [DecidableEq ι] [DecidableEq κ']
  (e : ι ≃ κ') (f : κ' → κ' → ℝ)

theorem walk3a_comp (x : ι) : walk3a (fun a b => f (e a) (e b)) x = walk3a f (e x) :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

theorem walk3b_comp (x : ι) : walk3b (fun a b => f (e a) (e b)) x = walk3b f (e x) :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

theorem walk4a_comp (x : ι) : walk4a (fun a b => f (e a) (e b)) x = walk4a f (e x) :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ =>
    Fintype.sum_equiv e _ _ fun _ => rfl

theorem walk4b_comp (x : ι) : walk4b (fun a b => f (e a) (e b)) x = walk4b f (e x) :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ =>
    Fintype.sum_equiv e _ _ fun _ => rfl

theorem walk5a_comp (x : ι) : walk5a (fun a b => f (e a) (e b)) x = walk5a f (e x) :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ =>
    Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => by
      simp only [e.apply_eq_iff_eq]

theorem walk5b_comp (x : ι) : walk5b (fun a b => f (e a) (e b)) x = walk5b f (e x) :=
  Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ =>
    Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => by
      simp only [e.apply_eq_iff_eq]

theorem vertexWeight_comp (κ : ℝ) (x : ι) :
    vertexWeight (fun a b => f (e a) (e b)) κ x = vertexWeight f κ (e x) := by
  unfold vertexWeight
  rw [walk3a_comp, walk3b_comp, walk4a_comp, walk4b_comp, walk5a_comp, walk5b_comp]

end Reindex

/-! ### Overlap facts -/

section Overlap

variable {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ρ : DensityMatrix (2 ^ k))

include hq₀ hq₁ in
theorem overlapC_norm_le (x y : Word k) : ‖overlapC q ρ x y‖ ≤ 1 := by
  set E := inputEnsemble hq₀ hq₁ ρ
  rw [← overlap_inputEnsemble hq₀ hq₁ ρ]
  have hbx := E.hb x
  have hby := E.hb y
  have hbase : ‖base E x y‖ ≤ 1 := by
    have h := unit_overlap_sq_le_one _ _ (E.hψ x) (E.hψ y)
    change ‖∑ i, star (E.ψ x i) * E.ψ y i‖ ≤ 1
    nlinarith [norm_nonneg (∑ i, star (E.ψ x i) * E.ψ y i)]
  have herr := norm_inner_le_norm (𝕜 := ℂ) (E.err x) (E.err y)
  rw [E.herr x, E.herr y] at herr
  have htri := norm_add_le ((Real.sqrt ((1 - E.b x) * (1 - E.b y)) : ℂ) * base E x y)
    (inner ℂ (E.err x) (E.err y))
  have hfirst : ‖((Real.sqrt ((1 - E.b x) * (1 - E.b y)) : ℝ) : ℂ) * base E x y‖ ≤
      Real.sqrt ((1 - E.b x) * (1 - E.b y)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hbase
  have hcs : Real.sqrt ((1 - E.b x) * (1 - E.b y)) + Real.sqrt (E.b x) * Real.sqrt (E.b y) ≤ 1 := by
    rw [Real.sqrt_mul (by linarith [hbx.2])]
    have h1 := Real.sq_sqrt (show 0 ≤ 1 - E.b x by linarith [hbx.2])
    have h2 := Real.sq_sqrt (show 0 ≤ 1 - E.b y by linarith [hby.2])
    have h3 := Real.sq_sqrt hbx.1
    have h4 := Real.sq_sqrt hby.1
    nlinarith [sq_nonneg (Real.sqrt (1 - E.b x) - Real.sqrt (1 - E.b y)),
      sq_nonneg (Real.sqrt (E.b x) - Real.sqrt (E.b y))]
  change ‖((Real.sqrt ((1 - E.b x) * (1 - E.b y)) : ℝ) : ℂ) * base E x y +
    inner ℂ (E.err x) (E.err y)‖ ≤ 1
  linarith

end Overlap

theorem overlapC_symm (q : ℝ) (ρ : DensityMatrix (2 ^ k)) (x y : Word k) :
    overlapC q ρ y x = star (overlapC q ρ x y) := by
  unfold overlapC
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, map_sum, mul_comm (Real.sqrt _)]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have h := ρ.posSemidef.isHermitian.apply (wordIndex k (xorW y β)) (wordIndex k (xorW x β))
  rw [← h, Complex.star_def]

/-! ### The data -/

section Data

variable {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1)
  (ρ : DensityMatrix (2 ^ k))

/-- Index change `Fin (2^k) → Word k`. -/
def wordOf (k : ℕ) : Fin (2 ^ k) ≃ Word k := (wordIndex k).symm

/-- The inverse kernel `(1-s²)^{-k} ((-s)^{d(x,y)})`. -/
noncomputable def kernInvF (s : ℝ) : Fin (2 ^ k) → Fin (2 ^ k) → ℂ :=
  fun i j => ((((1 - s ^ 2) ^ k)⁻¹ * kernInv s (wordOf k i) (wordOf k j) : ℝ) : ℂ)

theorem kernelState_apply (s : ℝ) (d : Word k → ℝ) (i j : Fin (2 ^ k)) :
    kernelState s d i j = ((Real.sqrt (d (wordOf k i)) * Real.sqrt (d (wordOf k j)) : ℝ) : ℂ) *
      ((if i = j then 1 else 0) + (offk s (wordOf k i) (wordOf k j) : ℂ)) := by
  simp only [kernelState, ofWords, Matrix.of_apply, ← delta_add_offk s, wordOf]
  have : ((wordIndex k).symm i = (wordIndex k).symm j) ↔ i = j := (wordIndex k).symm.apply_eq_iff_eq
  by_cases h : i = j
  · simp [h]
  · simp [h, this]

include hp₀ hp₁ hq₀ hq₁ in
/-- The two-matrix data of Lemma 3 for `k` uses of the biased Pauli channel. -/
theorem hypercube_twoMatrixData (hs1 : 1 - 2 * p < 1) (hs0 : 0 ≤ 1 - 2 * p) :
    TwoMatrixData (fun i => flipMass q ρ.mat (wordOf k i))
      (fun i j => offk (1 - 2 * p) (wordOf k i) (wordOf k j))
      (fun i j => overlapC q ρ (wordOf k i) (wordOf k j)) (((1 - (1 - 2 * p) ^ 2) ^ k)⁻¹)
      (kernelState (1 - 2 * p) (flipMass q ρ.mat))
      (channelPowerApply (biasedPauli p q hp₀ hp₁ hq₀.le hq₁.le) k ρ.mat)
      (kernInvF (1 - 2 * p)) := by
  set s := 1 - 2 * p with hs
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  have hpow : 0 < (1 - s ^ 2) ^ k := pow_pos hs2 k
  have hK (i j : Fin (2 ^ k)) : ((((if i = j then 1 else 0) +
      offk s (wordOf k i) (wordOf k j) : ℝ)) : ℂ) = (kern s (wordOf k i) (wordOf k j) : ℂ) := by
    rw [← delta_add_offk s]
    have : (wordOf k i = wordOf k j) ↔ i = j := (wordOf k).apply_eq_iff_eq
    by_cases h : i = j
    · simp [h]
    · simp [h, this]
  have hKmat : (Matrix.of fun i j => ((((if i = j then 1 else 0) +
      offk s (wordOf k i) (wordOf k j) : ℝ)) : ℂ)) = kernelState s (fun _ => 1) := by
    ext i j
    rw [Matrix.of_apply, hK]
    simp [kernelState, ofWords, wordOf]
  have hKinv (i l : Fin (2 ^ k)) : ∑ j, ((((if i = j then 1 else 0) +
      offk s (wordOf k i) (wordOf k j) : ℝ)) : ℂ) * kernInvF s j l = if i = l then 1 else 0 := by
    simp only [hK, kernInvF]
    rw [← (wordOf k).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    have : ∑ w : Word k, kern s (wordOf k i) w * (((1 - s ^ 2) ^ k)⁻¹ * kernInv s w (wordOf k l)) =
        ((1 - s ^ 2) ^ k)⁻¹ * ∑ w : Word k, kern s (wordOf k i) w * kernInv s w (wordOf k l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [this, sum_kern_mul_kernInv]
    have hiff : (wordOf k i = wordOf k l) ↔ i = l := (wordOf k).apply_eq_iff_eq
    by_cases h : i = l
    · simp [h, inv_mul_cancel₀ hpow.ne']
    · simp [h, hiff]
  refine
    { hd := fun i => flipMass_pos ρ hq₀ hq₁ _
      hj := fun i j => offk_nonneg hs0 _ _
      hjdiag := fun i => offk_of_eq rfl
      hjsym := fun i j => offk_comm _ _ _
      hc := fun i j => overlapC_norm_le hq₀ hq₁ ρ _ _
      hcsym := fun i j => overlapC_symm q ρ _ _
      hMA := fun i j => kernelState_apply s _ i j
      hMB := ?_
      hA := kernelState_posSemidef hp₀ hp₁ _
      hB := Bridge.channelPowerApply_posSemidef _ k ρ.posSemidef
      hK := ?_
      hKinv := hKinv
      hκ := ?_ }
  · intro i j
    obtain ⟨x, rfl⟩ := (wordIndex k).surjective i
    obtain ⟨y, rfl⟩ := (wordIndex k).surjective j
    rw [biasedPauli_power_apply]
    simp only [wordOf, Equiv.symm_apply_apply]
    have hdx := flipMass_pos ρ hq₀ hq₁ x
    have hdy := flipMass_pos ρ hq₀ hq₁ y
    have hne : ((Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat y) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (Real.sqrt_pos.2 hdx) (Real.sqrt_pos.2 hdy)).ne'
    have hflip : (∑ β, (noiseWord q β : ℂ) * ρ.mat (wordIndex k (xorW x β))
        (wordIndex k (xorW y β))) = ((Real.sqrt (flipMass q ρ.mat x) *
          Real.sqrt (flipMass q ρ.mat y) : ℝ) : ℂ) * overlapC q ρ x y := by
      unfold overlapC; field_simp
    rw [hflip]
    by_cases h : x = y
    · subst h
      have h1 : ((Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat x) : ℝ) : ℂ) *
          overlapC q ρ x x =
          ((Real.sqrt (flipMass q ρ.mat x) * Real.sqrt (flipMass q ρ.mat x) : ℝ) : ℂ) := by
        rw [← hflip, ← flipMass_eq q ρ x, Real.mul_self_sqrt hdx.le]
      simp [offk_of_eq, kern_self]
      push_cast at h1
      linear_combination h1
    · have hne' : wordIndex k x ≠ wordIndex k y := fun h' => h ((wordIndex k).injective h')
      simp only [hne', ite_false, zero_add, offk_of_ne h]
      ring
  · rw [hKmat]
    have hpsd : (kernelState s (fun _ : Word k => (1 : ℝ))).PosSemidef :=
      kernelState_posSemidef hp₀ hp₁ _
    rw [hpsd.posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    apply Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun j l => kernInvF s j l)
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply, ← hKinv i l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hKmat, Matrix.of_apply, Matrix.of_apply]
  · intro i j
    simp only [kernInvF, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_kernInv,
      abs_inv, abs_of_pos hpow]
    rw [abs_of_nonneg (kern_nonneg hs0 _ _), ← delta_add_offk s]
    have : (wordOf k i = wordOf k j) ↔ i = j := (wordOf k).apply_eq_iff_eq
    by_cases h : i = j
    · simp [h]
    · simp [h, this]

end Data

end InfoTheory.PaperProofs.QubitUnboundedHorizon
