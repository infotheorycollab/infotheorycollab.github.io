import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Recurrence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! Quantum list-sampling POVM, Frobenius concentration, and extended-space TV coupling
(Lemma 1 and Appendix A). -/

open Finset
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

/-- Sign corresponding to a Boolean measurement outcome (`true ↦ +1`, `false ↦ -1`). -/
def outcomeSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem outcomeSign_sq (b : Bool) : outcomeSign b ^ 2 = 1 := by
  cases b <;> norm_num [outcomeSign]

/-- Total variation distance between two real-valued mass functions on a finite space. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, |P ω - Q ω|

/-- Pushforward of a mass function along a map `π : Ω₁ → Ω₂`. -/
noncomputable def pushforward {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [DecidableEq Ω₂]
    (π : Ω₁ → Ω₂) (P : Ω₁ → ℝ) (y : Ω₂) : ℝ :=
  ∑ x ∈ univ.filter (fun x => π x = y), P x

theorem tvDist_triangle {Ω : Type*} [Fintype Ω] (P Q R : Ω → ℝ) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  exact abs_sub_le (P ω) (Q ω) (R ω)

theorem tvDist_pushforward_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
    (π : Ω₁ → Ω₂) (P Q : Ω₁ → ℝ) :
    tvDist (pushforward π P) (pushforward π Q) ≤ tvDist P Q := by
  unfold tvDist pushforward
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : Ω₂, |∑ x ∈ univ.filter (fun x => π x = y), P x -
        ∑ x ∈ univ.filter (fun x => π x = y), Q x|
      = ∑ y : Ω₂, |∑ x ∈ univ.filter (fun x => π x = y), (P x - Q x)| := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : Ω₂, ∑ x ∈ univ.filter (fun x => π x = y), |P x - Q x| := by
        apply Finset.sum_le_sum
        intro y _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Ω₁, |P x - Q x| := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := univ) (fun _ _ => Finset.mem_univ _)]

/-- Jensen's inequality for `Real.sqrt` under `uniformMean`. -/
theorem uniformMean_sqrt_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    uniformMean (fun ω => Real.sqrt (f ω)) ≤ Real.sqrt (uniformMean f) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hmean_nn : 0 ≤ uniformMean f := by
    unfold uniformMean
    exact div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) hN.le
  rw [← Real.sqrt_sq (x := uniformMean (fun ω => Real.sqrt (f ω))) (by
    unfold uniformMean
    exact div_nonneg (Finset.sum_nonneg fun ω _ => Real.sqrt_nonneg _) hN.le)]
  apply Real.sqrt_le_sqrt
  unfold uniformMean
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hN) hN]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset Ω))
    (f := fun _ => (1 : ℝ)) (g := fun ω => Real.sqrt (f ω))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ ω : Ω, Real.sqrt (f ω) ^ 2 = ∑ ω : Ω, f ω := by
    apply Finset.sum_congr rfl
    intro ω _
    exact Real.sq_sqrt (hf ω)
  rw [hsq] at hcs
  nlinarith

/-- Product expectation on a finite product space `Fin m → G`. -/
theorem uniformMean_pi_prod {G : Type*} [Fintype G] [Nonempty G] {m : ℕ}
    (f : Fin m → G → ℝ) :
    uniformMean (fun T : Fin m → G => ∏ i : Fin m, f i (T i)) =
      ∏ i : Fin m, uniformMean (f i) := by
  unfold uniformMean
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact (Fintype.prod_sum f).symm

theorem uniformMean_pi_coord {G : Type*} [Fintype G] [Nonempty G] {m : ℕ}
    (i : Fin m) (g : G → ℝ) :
    uniformMean (fun T : Fin m → G => g (T i)) = uniformMean g := by
  classical
  have h := uniformMean_pi_prod (G := G) (m := m) (fun j z => if j = i then g z else 1)
  have hlhs : (fun T : Fin m → G => ∏ j : Fin m, (if j = i then g (T j) else 1)) =
      (fun T : Fin m → G => g (T i)) := by
    funext T
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h1 : uniformMean (fun _ : G => (1 : ℝ)) = 1 := by
    simp [uniformMean, Fintype.card_ne_zero]
  rw [hlhs] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, h1]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem uniformMean_pi_pair {G : Type*} [Fintype G] [Nonempty G] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (g₁ g₂ : G → ℝ) :
    uniformMean (fun T : Fin m → G => g₁ (T i) * g₂ (T j)) =
      uniformMean g₁ * uniformMean g₂ := by
  classical
  let F : Fin m → G → ℝ := fun k z => if k = i then g₁ z else if k = j then g₂ z else 1
  have h := uniformMean_pi_prod (G := G) (m := m) F
  have hlhs : (fun T : Fin m → G => ∏ k : Fin m, F k (T k)) =
      (fun T : Fin m → G => g₁ (T i) * g₂ (T j)) := by
    funext T
    have hsub : ({i, j} : Finset (Fin m)) ⊆ univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair hij]
      simp [F, hij.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [F, hk.1, hk.2]
  have h1 : uniformMean (fun _ : G => (1 : ℝ)) = 1 := by
    simp [uniformMean, Fintype.card_ne_zero]
  rw [hlhs] at h
  rw [h]
  have hsub : ({i, j} : Finset (Fin m)) ⊆ univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair hij]
    simp [F, hij.symm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [F, hk.1, hk.2, h1]

theorem uniformMean_translate {G : Type*} [Fintype G] [AddCommGroup G] (y : G) (g : G → ℝ) :
    uniformMean (fun t : G => g (y + t)) = uniformMean g := by
  unfold uniformMean
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft y) g

section ListSamplingSetup

open scoped Classical

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- List size `m = ⌈D² / η⁴⌉` of Lemma 1. -/
noncomputable def listSize (D : ℕ) (η : ℝ) : ℕ :=
  ⌈((D : ℝ) ^ 2) / (η ^ 4)⌉₊

/-- `L²(G)`-orthonormal basis evaluation vector `u(z) ∈ ℝ^D` for a subspace `W`. -/
noncomputable def basisEval (W : Submodule ℝ (Rows G)) (z : G) :
    Fin (Module.finrank ℝ W) → ℝ :=
  let B := stdOrthonormalBasis ℝ W
  fun k => Real.sqrt (Fintype.card G) * (B k : Rows G) z

/-- `L²(G)`-basis coordinate vector `ŵ ∈ ℝ^D` of a vector `w ∈ W`. -/
noncomputable def basisCoeff (W : Submodule ℝ (Rows G)) (w : Rows G) :
    Fin (Module.finrank ℝ W) → ℝ :=
  let B := stdOrthonormalBasis ℝ W
  fun k => ⟪(B k : Rows G), w⟫ / Real.sqrt (Fintype.card G)

theorem basisEval_gram (W : Submodule ℝ (Rows G)) (i j : Fin (Module.finrank ℝ W)) :
    uniformMean (fun z : G => basisEval W z i * basisEval W z j) =
      if i = j then 1 else 0 := by
  let B := stdOrthonormalBasis ℝ W
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold uniformMean basisEval
  have hsum : (∑ z : G, Real.sqrt (Fintype.card G) * (B i : Rows G) z *
      (Real.sqrt (Fintype.card G) * (B j : Rows G) z)) =
      (Fintype.card G : ℝ) * ⟪(B i : Rows G), (B j : Rows G)⟫ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [RCLike.inner_apply, conj_trivial]
    have hsq : Real.sqrt (Fintype.card G) * Real.sqrt (Fintype.card G) = Fintype.card G :=
      Real.mul_self_sqrt hN.le
    calc Real.sqrt (Fintype.card G) * (B i : Rows G) z *
          (Real.sqrt (Fintype.card G) * (B j : Rows G) z)
        = (Real.sqrt (Fintype.card G) * Real.sqrt (Fintype.card G)) *
            ((B j : Rows G) z * (B i : Rows G) z) := by ring
      _ = (Fintype.card G : ℝ) * ((B j : Rows G) z * (B i : Rows G) z) := by rw [hsq]
  rw [hsum, mul_div_cancel_left₀ _ hN.ne']
  have horth := B.orthonormal
  rw [orthonormal_iff_ite] at horth
  exact horth i j

theorem basisEval_norm_sq_mean (W : Submodule ℝ (Rows G)) :
    uniformMean (fun z : G => ∑ k : Fin (Module.finrank ℝ W), basisEval W z k ^ 2) =
      (Module.finrank ℝ W : ℝ) := by
  unfold uniformMean
  rw [Finset.sum_comm, Finset.sum_div]
  calc ∑ k : Fin (Module.finrank ℝ W), (∑ z : G, basisEval W z k ^ 2) / Fintype.card G
      = ∑ k : Fin (Module.finrank ℝ W), uniformMean (fun z => basisEval W z k * basisEval W z k) := by
        apply Finset.sum_congr rfl
        intro k _
        simp [uniformMean, pow_two]
    _ = ∑ _k : Fin (Module.finrank ℝ W), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [basisEval_gram]; simp
    _ = (Module.finrank ℝ W : ℝ) := by simp

theorem basisEval_dot_basisCoeff (W : Submodule ℝ (Rows G)) {w : Rows G} (hw : w ∈ W) (z : G) :
    ∑ k : Fin (Module.finrank ℝ W), basisEval W z k * basisCoeff W w k = w z := by
  let B := stdOrthonormalBasis ℝ W
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsqrt : Real.sqrt (Fintype.card G) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hrepr := B.sum_repr ⟨w, hw⟩
  have hval := congrArg (fun v : W => (v : Rows G) z) hrepr
  have hval' : ∑ k, ⟪B k, (⟨w, hw⟩ : W)⟫ * (B k : Rows G) z = w z := by
    simpa [Finset.sum_apply, PiLp.toLp_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply] using hval
  rw [← hval']
  apply Finset.sum_congr rfl
  intro k _
  unfold basisEval basisCoeff
  have hinner : ⟪B k, (⟨w, hw⟩ : W)⟫ = ⟪(B k : Rows G), w⟫ := rfl
  rw [hinner]
  dsimp only [B]
  field_simp [hsqrt]

theorem basisCoeff_norm_sq (W : Submodule ℝ (Rows G)) {w : Rows G} (hw : w ∈ W) :
    ∑ k : Fin (Module.finrank ℝ W), basisCoeff W w k ^ 2 = ‖w‖ ^ 2 / Fintype.card G := by
  let B := stdOrthonormalBasis ℝ W
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ k : Fin (Module.finrank ℝ W), ⟪(B k : Rows G), w⟫ ^ 2 = ‖w‖ ^ 2 := by
    have h := B.sum_sq_inner_right ⟨w, hw⟩
    simpa [Submodule.coe_norm] using h
  unfold basisCoeff
  simp_rw [div_pow, Real.sq_sqrt hN.le]
  rw [← Finset.sum_div, hsum]

/-- Alice's unit state `|ψ_s⟩` in `(Fin 2 × Fin D) ⊕ Unit` (dimension `2D + 1`). -/
noncomputable def aliceState (W : Submodule ℝ (Rows G)) (s : Rows G) :
    (Fin 2 × Fin (Module.finrank ℝ W)) ⊕ Unit → ℝ
  | Sum.inl (0, k) => (1 / Real.sqrt 2) * basisCoeff W rowOne k
  | Sum.inl (1, k) => (1 / Real.sqrt 2) * basisCoeff W (W.starProjection s) k
  | Sum.inr () => Real.sqrt (projectionError W s / 2)

theorem projectionError_nonneg (W : Submodule ℝ (Rows G)) (s : Rows G) :
    0 ≤ projectionError W s := by
  unfold projectionError
  positivity

theorem projection_norm_sq_add_error (W : Submodule ℝ (Rows G)) (s : Rows G)
    (hs : ∀ z, s z ^ 2 = 1) :
    ‖W.starProjection s‖ ^ 2 / Fintype.card G + projectionError W s = 1 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h := W.norm_sq_eq_add_norm_sq_starProjection s
  rw [Submodule.starProjection_orthogonal'] at h
  have hs_norm : ‖s‖ ^ 2 = (Fintype.card G : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hs]
  rw [hs_norm] at h
  change (Fintype.card G : ℝ) = ‖W.starProjection s‖ ^ 2 + ‖s - W.starProjection s‖ ^ 2 at h
  unfold projectionError
  rw [← add_div, ← h, div_self hN.ne']

/-- Exact unit normalization `⟨ψ_s | ψ_s⟩ = 1/2 + (1 - e)/2 + e/2 = 1`. -/
theorem aliceState_norm_sq (W : Submodule ℝ (Rows G)) (hW : rowOne ∈ W)
    (s : Rows G) (hs : ∀ z, s z ^ 2 = 1) :
    ∑ x : (Fin 2 × Fin (Module.finrank ℝ W)) ⊕ Unit, aliceState W s x ^ 2 = 1 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_subsingleton _ ()]
  simp only [aliceState, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.mul_sum]
  rw [basisCoeff_norm_sq W hW, basisCoeff_norm_sq W (W.starProjection_apply_mem s)]
  have h1 : ‖(rowOne : Rows G)‖ ^ 2 / Fintype.card G = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [rowOne, div_self hN.ne']
  have he_nn : 0 ≤ projectionError W s / 2 := div_nonneg (projectionError_nonneg W s) (by norm_num)
  rw [h1, Real.sq_sqrt he_nn]
  have hadd := projection_norm_sq_add_error W s hs
  linarith

/-- Kept index set `K(T) = {i : ‖u(y + t_i)‖² ≤ D / η}`. -/
noncomputable def keptIndices (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (y : G)
    (T : Fin m → G) : Finset (Fin m) := by
  classical
  exact univ.filter fun i =>
    (∑ k : Fin (Module.finrank ℝ W), basisEval W (y + T i) k ^ 2) ≤
      (Module.finrank ℝ W : ℝ) / η

/-- Empirical Gram matrix `B(T) = (1/m) ∑_{i ∈ K(T)} u(y + t_i) u(y + t_i)ᵀ`. -/
noncomputable def empGram (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (y : G)
    (T : Fin m → G) (a c : Fin (Module.finrank ℝ W)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i ∈ keptIndices W η m y T,
    basisEval W (y + T i) a * basisEval W (y + T i) c

/-- Passing list event `E_pass(T): B(T) ⪯ (1 + η) I_D`. -/
def passEvent (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (y : G) (T : Fin m → G) : Prop :=
  ∀ v : Fin (Module.finrank ℝ W) → ℝ,
    (∑ a, ∑ c, v a * empGram W η m y T a c * v c) ≤ (1 + η) * (∑ a, v a ^ 2)

/-- Rank-1 POVM Kraus vector `v_{i,b}` on `(Fin 2 × Fin D) ⊕ Unit`. -/
noncomputable def povmVec (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (y : G)
    (T : Fin m → G) (i : Fin m) (b : Bool) :
    (Fin 2 × Fin (Module.finrank ℝ W)) ⊕ Unit → ℝ
  | Sum.inl (0, k) => basisEval W (y + T i) k / (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η)))
  | Sum.inl (1, k) =>
      outcomeSign b * basisEval W (y + T i) k / (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η)))
  | Sum.inr () => 0

/-- POVM completeness and PSD verification on `E_pass(T)`:
`∑_{i ∈ K(T), b} ⟨w | E_{i,b} | w⟩ ≤ ‖w‖²` for every state `w` in `(Fin 2 × Fin D) ⊕ Unit`,
so `E_⊥ := I - ∑ E_{i,b} ⪰ 0`. -/
theorem povm_sum_le_id (W : Submodule ℝ (Rows G)) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m)
    (y : G) (T : Fin m → G) (hpass : passEvent W η m y T)
    (w : (Fin 2 × Fin (Module.finrank ℝ W)) ⊕ Unit → ℝ) :
    ∑ i ∈ keptIndices W η m y T, ∑ b : Bool, (∑ x, w x * povmVec W η m y T i b x) ^ 2 ≤
      ∑ x, w x ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1η : 0 < 1 + η := by linarith
  have hm1η : 0 < (m : ℝ) * (1 + η) := mul_pos hm_pos h1η
  let w0 : Fin (Module.finrank ℝ W) → ℝ := fun k => w (Sum.inl (0, k))
  let w1 : Fin (Module.finrank ℝ W) → ℝ := fun k => w (Sum.inl (1, k))
  have hinner : ∀ i : Fin m, ∀ b : Bool,
      (∑ x, w x * povmVec W η m y T i b x) =
        ((∑ k, w0 k * basisEval W (y + T i) k) +
          outcomeSign b * (∑ k, w1 k * basisEval W (y + T i) k)) /
        (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η))) := by
    intro i b
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_subsingleton _ ()]
    simp only [povmVec, mul_zero, add_zero, w0, w1]
    rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · apply Finset.sum_congr rfl; intro k _; ring
    · apply Finset.sum_congr rfl; intro k _; ring
  have hpair : ∀ i : Fin m,
      ∑ b : Bool, (∑ x, w x * povmVec W η m y T i b x) ^ 2 =
        ((∑ k, w0 k * basisEval W (y + T i) k) ^ 2 +
          (∑ k, w1 k * basisEval W (y + T i) k) ^ 2) / ((m : ℝ) * (1 + η)) := by
    intro i
    simp_rw [hinner i]
    rw [Fintype.sum_bool]
    simp only [outcomeSign, ite_true, Bool.false_eq_true, ite_false]
    rw [div_pow, div_pow, ← add_div, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hm1η.le]
    field_simp [hm_pos.ne', h1η.ne']
    ring
  simp_rw [hpair]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hquad : ∀ v : Fin (Module.finrank ℝ W) → ℝ,
      (∑ i ∈ keptIndices W η m y T, (∑ k, v k * basisEval W (y + T i) k) ^ 2) /
          ((m : ℝ) * (1 + η)) =
        (∑ a, ∑ c, v a * empGram W η m y T a c * v c) / (1 + η) := by
    intro v
    have hsq : ∀ i : Fin m, (∑ k, v k * basisEval W (y + T i) k) ^ 2 =
        ∑ a, ∑ c, v a * (basisEval W (y + T i) a * basisEval W (y + T i) c) * v c := by
      intro i
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := keptIndices W η m y T)]
    unfold empGram
    have hfact : (∑ a, ∑ c, ∑ i ∈ keptIndices W η m y T,
          v a * (basisEval W (y + T i) a * basisEval W (y + T i) c) * v c) / ((m : ℝ) * (1 + η)) =
        (∑ a, ∑ c, v a * ((1 / (m : ℝ)) * ∑ i ∈ keptIndices W η m y T,
          basisEval W (y + T i) a * basisEval W (y + T i) c) * v c) / (1 + η) := by
      rw [div_mul_eq_div_div]
      congr 1
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact hfact
  rw [add_div, hquad w0, hquad w1]
  have h0 : (∑ a, ∑ c, w0 a * empGram W η m y T a c * w0 c) / (1 + η) ≤ ∑ a, w0 a ^ 2 := by
    rw [div_le_iff₀ h1η]
    have := hpass w0
    linarith
  have h1 : (∑ a, ∑ c, w1 a * empGram W η m y T a c * w1 c) / (1 + η) ≤ ∑ a, w1 a ^ 2 := by
    rw [div_le_iff₀ h1η]
    have := hpass w1
    linarith
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_subsingleton _ ()]
  have hfail : 0 ≤ w (Sum.inr ()) ^ 2 := sq_nonneg _
  change _ ≤ (∑ a, w0 a ^ 2) + (∑ a, w1 a ^ 2) + w (Sum.inr ()) ^ 2
  linarith

/-- Exact Born probability formula (eq. (3)):
`⟨ψ_s | E_{i,b} | ψ_s⟩ = (1 + b p(y + t_i))² / (4 m (1 + η))`. -/
theorem povm_born_prob (W : Submodule ℝ (Rows G)) (hW : rowOne ∈ W)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m)
    (s : Rows G) (y : G) (T : Fin m → G) (i : Fin m) (b : Bool) :
    (∑ x, aliceState W s x * povmVec W η m y T i b x) ^ 2 =
      (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1η : 0 < 1 + η := by linarith
  have hm1η : 0 < (m : ℝ) * (1 + η) := mul_pos hm_pos h1η
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_subsingleton _ ()]
  simp only [aliceState, povmVec, mul_zero, add_zero]
  have h0 : ∑ k, (1 / Real.sqrt 2 * basisCoeff W rowOne k) *
      (basisEval W (y + T i) k / (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η)))) =
      1 / (2 * Real.sqrt ((m : ℝ) * (1 + η))) := by
    have hdot := basisEval_dot_basisCoeff W hW (y + T i)
    have hrow : (rowOne : Rows G) (y + T i) = 1 := rfl
    rw [hrow] at hdot
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ∑ k, (1 / Real.sqrt 2 * basisCoeff W rowOne k) *
            (basisEval W (y + T i) k / (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η))))
        = (∑ k, basisEval W (y + T i) k * basisCoeff W rowOne k) /
            ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt ((m : ℝ) * (1 + η))) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = 1 / (2 * Real.sqrt ((m : ℝ) * (1 + η))) := by rw [hdot, h2]
  have h1 : ∑ k, (1 / Real.sqrt 2 * basisCoeff W (W.starProjection s) k) *
      (outcomeSign b * basisEval W (y + T i) k / (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η)))) =
      outcomeSign b * (W.starProjection s) (y + T i) / (2 * Real.sqrt ((m : ℝ) * (1 + η))) := by
    have hdot := basisEval_dot_basisCoeff W (W.starProjection_apply_mem s) (y + T i)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ∑ k, (1 / Real.sqrt 2 * basisCoeff W (W.starProjection s) k) *
            (outcomeSign b * basisEval W (y + T i) k / (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (1 + η))))
        = outcomeSign b * (∑ k, basisEval W (y + T i) k * basisCoeff W (W.starProjection s) k) /
            ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt ((m : ℝ) * (1 + η))) := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = outcomeSign b * (W.starProjection s) (y + T i) / (2 * Real.sqrt ((m : ℝ) * (1 + η))) := by
          rw [hdot, h2]
  rw [h0, h1, ← add_div, div_pow, mul_pow, Real.sq_sqrt hm1η.le]
  ring

/-- Step 1a of Appendix A: Markov outlier discard bound `E[(m - |K(T)|) / m] ≤ η`. -/
theorem discard_rate_mean_le (W : Submodule ℝ (Rows G)) {η : ℝ} (hη : 0 < η)
    {m : ℕ} (hm : 0 < m) (y : G) :
    uniformMean (fun T : Fin m → G => ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ)) ≤ η := by
  classical
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hD_pos : (0 : ℝ) ≤ Module.finrank ℝ W := Nat.cast_nonneg _
  -- Rewrite (m - |K(T)|)/m as (1/m) ∑_i 1_{i ∉ K(T)}
  have hrew : ∀ T : Fin m → G,
      ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ) =
        (1 / (m : ℝ)) * ∑ i : Fin m,
          if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + T i) k ^ 2 then (1 : ℝ) else 0 := by
    intro T
    have hcard : ((keptIndices W η m y T).card : ℝ) +
        (∑ i : Fin m, if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + T i) k ^ 2
          then (1 : ℝ) else 0) = (m : ℝ) := by
      rw [Finset.sum_boole]
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (p := fun i => (∑ k, basisEval W (y + T i) k ^ 2) ≤ (Module.finrank ℝ W : ℝ) / η)
      have hcast : ((univ.filter fun i =>
            (∑ k, basisEval W (y + T i) k ^ 2) ≤ (Module.finrank ℝ W : ℝ) / η).card : ℝ) +
          ((univ.filter fun i =>
            ¬ (∑ k, basisEval W (y + T i) k ^ 2) ≤ (Module.finrank ℝ W : ℝ) / η).card : ℝ) =
          (m : ℝ) := by
        exact_mod_cast (by simpa [Fintype.card_fin] using hpart)
      simpa only [keptIndices, not_le] using hcast
    rw [one_div, inv_mul_eq_div]
    congr 1
    linarith
  simp_rw [hrew]
  -- Swap uniformMean with ∑_i
  have hswap : uniformMean (fun T : Fin m → G => (1 / (m : ℝ)) * ∑ i : Fin m,
        if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + T i) k ^ 2 then (1 : ℝ) else 0) =
      (1 / (m : ℝ)) * ∑ i : Fin m, uniformMean (fun T : Fin m → G =>
        if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + T i) k ^ 2 then (1 : ℝ) else 0) := by
    unfold uniformMean
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
  rw [hswap]
  -- Each coordinate has expectation ≤ η by Markov
  have hcoord : ∀ i : Fin m, uniformMean (fun T : Fin m → G =>
      if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + T i) k ^ 2 then (1 : ℝ) else 0) ≤ η := by
    intro i
    rw [uniformMean_pi_coord i (fun t =>
      if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + t) k ^ 2 then (1 : ℝ) else 0)]
    rw [uniformMean_translate y (fun z =>
      if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W z k ^ 2 then (1 : ℝ) else 0)]
    by_cases hD0 : Module.finrank ℝ W = 0
    · have hzero : ∀ z : G, ∑ k : Fin (Module.finrank ℝ W), basisEval W z k ^ 2 = 0 := by
        intro z; simp [hD0]
      simp_rw [hzero, hD0, Nat.cast_zero, zero_div, lt_irrefl, if_false]
      simp [uniformMean, hη.le]
    · have hD : (0 : ℝ) < Module.finrank ℝ W := by exact_mod_cast Nat.pos_of_ne_zero hD0
      have hmarkov : ∀ z : G,
          (if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W z k ^ 2 then (1 : ℝ) else 0) ≤
            (η / (Module.finrank ℝ W : ℝ)) * ∑ k, basisEval W z k ^ 2 := by
        intro z
        split_ifs with hlt
        · rw [div_mul_eq_mul_div, one_le_div hD]
          have := (div_lt_iff₀ hη).mp hlt
          linarith
        · exact mul_nonneg (div_nonneg hη.le hD.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc uniformMean (fun z =>
              if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W z k ^ 2 then (1 : ℝ) else 0)
          ≤ uniformMean (fun z => (η / (Module.finrank ℝ W : ℝ)) * ∑ k, basisEval W z k ^ 2) := by
            unfold uniformMean
            apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hmarkov z) (by positivity)
        _ = (η / (Module.finrank ℝ W : ℝ)) *
              uniformMean (fun z => ∑ k, basisEval W z k ^ 2) := by
            unfold uniformMean
            rw [← Finset.mul_sum, mul_div_assoc]
        _ = η := by
            rw [basisEval_norm_sq_mean W, div_mul_cancel₀ _ hD.ne']
  calc (1 / (m : ℝ)) * ∑ i : Fin m, uniformMean (fun T : Fin m → G =>
          if (Module.finrank ℝ W : ℝ) / η < ∑ k, basisEval W (y + T i) k ^ 2 then (1 : ℝ) else 0)
      ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, η := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord i) (by positivity)
    _ = η := by
        simp [hm_pos.ne']

/-- Step 1b of Appendix A: Frobenius concentration and list-rejection bound
`Pr(¬ E_pass(T)) ≤ η` when `m ≥ D² / η⁴`. -/
theorem passEvent_fail_prob_le (W : Submodule ℝ (Rows G)) {η : ℝ} (hη : 0 < η)
    {m : ℕ} (hm_ge : ((Module.finrank ℝ W : ℝ) ^ 2) / (η ^ 4) ≤ (m : ℝ))
    (hm_pos : 0 < m) (y : G) :
    uniformMean (fun T : Fin m → G => if passEvent W η m y T then (0 : ℝ) else 1) ≤ η := by
  classical
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  -- Truncated entry X(z, a, c)
  let X : G → Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) → ℝ := fun z a c =>
    if (∑ k, basisEval W z k ^ 2) ≤ (Module.finrank ℝ W : ℝ) / η then
      basisEval W z a * basisEval W z c
    else 0
  let μ : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) → ℝ := fun a c =>
    uniformMean (fun z => X z a c)
  -- Step 1: μ ⪯ I_D
  have hμ_le_id : ∀ v : Fin (Module.finrank ℝ W) → ℝ,
      (∑ a, ∑ c, v a * μ a c * v c) ≤ ∑ a, v a ^ 2 := by
    intro v
    have hmean_lin : (∑ a, ∑ c, v a * μ a c * v c) =
        uniformMean (fun z => ∑ a, ∑ c, v a * X z a c * v c) := by
      unfold μ uniformMean
      have hlhs : (∑ a, ∑ c, v a * ((∑ z : G, X z a c) / Fintype.card G) * v c) =
          (∑ a, ∑ c, ∑ z : G, v a * X z a c * v c) / Fintype.card G := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro c _
        rw [← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
      rw [hlhs]
      congr 1
      calc ∑ a, ∑ c, ∑ z : G, v a * X z a c * v c
          = ∑ a, ∑ z : G, ∑ c, v a * X z a c * v c := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ z : G, ∑ a, ∑ c, v a * X z a c * v c := Finset.sum_comm
    rw [hmean_lin]
    have hpt : ∀ z : G, (∑ a, ∑ c, v a * X z a c * v c) ≤
        ∑ a, ∑ c, v a * (basisEval W z a * basisEval W z c) * v c := by
      intro z
      dsimp only [X]
      split_ifs with hkeep
      · exact le_rfl
      · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
        have hsq : (∑ a, ∑ c, v a * (basisEval W z a * basisEval W z c) * v c) =
            (∑ a, v a * basisEval W z a) ^ 2 := by
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
        rw [hsq]
        exact sq_nonneg _
    calc uniformMean (fun z => ∑ a, ∑ c, v a * X z a c * v c)
        ≤ uniformMean (fun z => ∑ a, ∑ c, v a * (basisEval W z a * basisEval W z c) * v c) := by
          unfold uniformMean
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hpt z) (by positivity)
      _ = ∑ a, ∑ c, v a * uniformMean (fun z => basisEval W z a * basisEval W z c) * v c := by
          unfold uniformMean
          have hrhs : (∑ a, ∑ c, v a * ((∑ z : G, basisEval W z a * basisEval W z c) / Fintype.card G) * v c) =
              (∑ a, ∑ c, ∑ z : G, v a * (basisEval W z a * basisEval W z c) * v c) / Fintype.card G := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro c _
            rw [← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
          rw [hrhs]
          congr 1
          calc ∑ z : G, ∑ a, ∑ c, v a * (basisEval W z a * basisEval W z c) * v c
              = ∑ a, ∑ z : G, ∑ c, v a * (basisEval W z a * basisEval W z c) * v c := Finset.sum_comm
            _ = ∑ a, ∑ c, ∑ z : G, v a * (basisEval W z a * basisEval W z c) * v c := by
              apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a, v a ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          simp_rw [basisEval_gram]
          rw [Finset.sum_eq_single a]
          · simp [pow_two]
          · intro c _ hca; simp [hca.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
  -- Step 2: If ¬ passEvent, then ‖B(T) - μ‖_F² > η²
  have hfail_frob : ∀ T : Fin m → G, ¬ passEvent W η m y T →
      η ^ 2 < ∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2 := by
    intro T hnot
    unfold passEvent at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have hμv := hμ_le_id v
    have hdiff : η * (∑ a, v a ^ 2) <
        ∑ a, ∑ c, v a * (empGram W η m y T a c - μ a c) * v c := by
      have hsub : (∑ a, ∑ c, v a * (empGram W η m y T a c - μ a c) * v c) =
          (∑ a, ∑ c, v a * empGram W η m y T a c * v c) - (∑ a, ∑ c, v a * μ a c * v c) := by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hv_pos : 0 < ∑ a, v a ^ 2 := by
      by_contra hle
      push Not at hle
      have hv0 : ∀ a, v a = 0 := fun a => by
        have hsq : v a ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun b _ => sq_nonneg (v b)) (Finset.mem_univ a)).trans hle)
          (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq
      simp [hv0] at hdiff
    -- Cauchy-Schwarz twice: (∑_a ∑_c v_a M_{ac} v_c)² ≤ (∑ v_a²)² * (∑_a ∑_c M_{ac}²)
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (s := univ) (f := v)
      (g := fun a => ∑ c, (empGram W η m y T a c - μ a c) * v c)
    have hrew_lhs : ∑ a, v a * (∑ c, (empGram W η m y T a c - μ a c) * v c) =
        ∑ a, ∑ c, v a * (empGram W η m y T a c - μ a c) * v c := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [hrew_lhs] at hcs1
    have hcs2 : ∑ a, (∑ c, (empGram W η m y T a c - μ a c) * v c) ^ 2 ≤
        (∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) * (∑ c, v c ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun c => empGram W η m y T a c - μ a c) v
    have hsq_lt : (η * ∑ a, v a ^ 2) ^ 2 <
        (∑ a, ∑ c, v a * (empGram W η m y T a c - μ a c) * v c) ^ 2 := by
      have hnn : 0 ≤ η * ∑ a, v a ^ 2 := mul_nonneg hη.le hv_pos.le
      nlinarith
    have hsq_le : (∑ a, ∑ c, v a * (empGram W η m y T a c - μ a c) * v c) ^ 2 ≤
        (∑ a, v a ^ 2) ^ 2 * (∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) := by
      calc _ ≤ (∑ a, v a ^ 2) * (∑ a, (∑ c, (empGram W η m y T a c - μ a c) * v c) ^ 2) := hcs1
        _ ≤ (∑ a, v a ^ 2) * ((∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) * (∑ c, v c ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs2 hv_pos.le
        _ = _ := by ring
    have hcomb : η ^ 2 * (∑ a, v a ^ 2) ^ 2 <
        (∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) * (∑ a, v a ^ 2) ^ 2 := by
      nlinarith
    exact lt_of_mul_lt_mul_right hcomb (sq_nonneg _)
  -- Step 3: E[‖B(T) - μ‖_F²] ≤ η³
  have hB_eq : ∀ T : Fin m → G, ∀ a c,
      empGram W η m y T a c - μ a c =
        (1 / (m : ℝ)) * ∑ i : Fin m, (X (y + T i) a c - μ a c) := by
    intro T a c
    unfold empGram
    have hsumX : ∑ i : Fin m, X (y + T i) a c =
        ∑ i ∈ keptIndices W η m y T, basisEval W (y + T i) a * basisEval W (y + T i) c := by
      dsimp only [X, keptIndices]
      rw [Finset.sum_filter]
    rw [Finset.sum_sub_distrib, hsumX, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    field_simp [hm_r.ne']
  have hvar : uniformMean (fun T : Fin m → G => ∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) ≤
      η ^ 3 := by
    -- Pull sums outside uniformMean
    have hswap : uniformMean (fun T : Fin m → G => ∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) =
        ∑ a, ∑ c, uniformMean (fun T : Fin m → G => (empGram W η m y T a c - μ a c) ^ 2) := by
      unfold uniformMean
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hswap]
    -- Compute variance of each entry (a, c)
    have hentry : ∀ a c,
        uniformMean (fun T : Fin m → G => (empGram W η m y T a c - μ a c) ^ 2) ≤
          (1 / (m : ℝ)) * uniformMean (fun z => X z a c ^ 2) := by
      intro a c
      simp_rw [hB_eq _ a c, mul_pow, one_div, inv_pow]
      have hfactor : uniformMean (fun T : Fin m → G =>
            ((m : ℝ) ^ 2)⁻¹ * (∑ i : Fin m, (X (y + T i) a c - μ a c)) ^ 2) =
          ((m : ℝ) ^ 2)⁻¹ * uniformMean (fun T : Fin m → G =>
            (∑ i : Fin m, (X (y + T i) a c - μ a c)) ^ 2) := by
        unfold uniformMean
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hfactor]
      -- Expand square and use independence
      have hexp : ∀ T : Fin m → G,
          (∑ i : Fin m, (X (y + T i) a c - μ a c)) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, (X (y + T i) a c - μ a c) * (X (y + T j) a c - μ a c) := by
        intro T
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      simp_rw [hexp]
      have hswap2 : uniformMean (fun T : Fin m → G =>
            ∑ i : Fin m, ∑ j : Fin m, (X (y + T i) a c - μ a c) * (X (y + T j) a c - μ a c)) =
          ∑ i : Fin m, ∑ j : Fin m, uniformMean (fun T : Fin m → G =>
            (X (y + T i) a c - μ a c) * (X (y + T j) a c - μ a c)) := by
        unfold uniformMean
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm, Finset.sum_div]
      rw [hswap2]
      have hzero_mean : uniformMean (fun t : G => X (y + t) a c - μ a c) = 0 := by
        have hsub : uniformMean (fun t : G => X (y + t) a c - μ a c) =
            uniformMean (fun t : G => X (y + t) a c) - uniformMean (fun _ : G => μ a c) := by
          unfold uniformMean
          rw [Finset.sum_sub_distrib, sub_div]
        rw [hsub, uniformMean_translate y (fun z => X z a c)]
        have hconst : uniformMean (fun _ : G => μ a c) = μ a c := by
          simp [uniformMean, Fintype.card_ne_zero]
        rw [hconst]
        exact sub_self _
      have hdiag : ∀ i : Fin m,
          ∑ j : Fin m, uniformMean (fun T : Fin m → G =>
            (X (y + T i) a c - μ a c) * (X (y + T j) a c - μ a c)) =
          uniformMean (fun z => (X z a c - μ a c) ^ 2) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp_rw [← sq]
          rw [uniformMean_pi_coord i (fun t => (X (y + t) a c - μ a c) ^ 2),
            uniformMean_translate y (fun z => (X z a c - μ a c) ^ 2)]
        · intro j _ hji
          rw [uniformMean_pi_pair hji.symm (fun t => X (y + t) a c - μ a c)
            (fun t => X (y + t) a c - μ a c), hzero_mean, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [hdiag]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hvar_le : uniformMean (fun z => (X z a c - μ a c) ^ 2) ≤
          uniformMean (fun z => X z a c ^ 2) := by
        have hex : uniformMean (fun z => (X z a c - μ a c) ^ 2) =
            uniformMean (fun z => X z a c ^ 2) - μ a c ^ 2 := by
          have h1 : ∀ z, (X z a c - μ a c) ^ 2 = X z a c ^ 2 - 2 * μ a c * X z a c + μ a c ^ 2 := by
            intro z; ring
          simp_rw [h1]
          unfold uniformMean
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            add_div, sub_div, mul_div_assoc]
          have hconst : (∑ _z : G, μ a c ^ 2) / Fintype.card G = μ a c ^ 2 := by
            simp [Fintype.card_ne_zero]
          rw [hconst]
          change _ - 2 * μ a c * μ a c + μ a c ^ 2 = _
          ring
        rw [hex]
        linarith [sq_nonneg (μ a c)]
      have hsimp : ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * uniformMean (fun z => (X z a c - μ a c) ^ 2)) =
          (m : ℝ)⁻¹ * uniformMean (fun z => (X z a c - μ a c) ^ 2) := by
        field_simp [hm_r.ne']
      rw [hsimp]
      exact mul_le_mul_of_nonneg_left hvar_le (by positivity)
    calc ∑ a, ∑ c, uniformMean (fun T : Fin m → G => (empGram W η m y T a c - μ a c) ^ 2)
        ≤ ∑ a, ∑ c, (1 / (m : ℝ)) * uniformMean (fun z => X z a c ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hentry a c
      _ = (1 / (m : ℝ)) * uniformMean (fun z => ∑ a, ∑ c, X z a c ^ 2) := by
          unfold uniformMean
          dsimp only
          have h1 : (∑ a, ∑ c, (1 / (m : ℝ)) * ((∑ z : G, X z a c ^ 2) / Fintype.card G)) =
              (1 / (m : ℝ)) * ((∑ a, ∑ c, ∑ z : G, X z a c ^ 2) / Fintype.card G) := by
            rw [Finset.sum_div, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_div, Finset.mul_sum]
          rw [h1]
          congr 2
          calc ∑ a, ∑ c, ∑ z : G, X z a c ^ 2
              = ∑ a, ∑ z : G, ∑ c, X z a c ^ 2 := by
                apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
            _ = ∑ z : G, ∑ a, ∑ c, X z a c ^ 2 := Finset.sum_comm
      _ ≤ (1 / (m : ℝ)) * uniformMean (fun z =>
            ((Module.finrank ℝ W : ℝ) / η) * ∑ k, basisEval W z k ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold uniformMean
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum
          intro z _
          dsimp only [X]
          split_ifs with hkeep
          · have hsq4 : ∑ a, ∑ c, (basisEval W z a * basisEval W z c) ^ 2 =
                (∑ k, basisEval W z k ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro c _
              ring
            rw [hsq4, sq]
            exact mul_le_mul_of_nonneg_right hkeep (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
            exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ((Module.finrank ℝ W : ℝ) ^ 2) / ((m : ℝ) * η) := by
          have hpull : uniformMean (fun z => ((Module.finrank ℝ W : ℝ) / η) * ∑ k, basisEval W z k ^ 2) =
              ((Module.finrank ℝ W : ℝ) / η) * uniformMean (fun z => ∑ k, basisEval W z k ^ 2) := by
            unfold uniformMean
            rw [← Finset.mul_sum, mul_div_assoc]
          rw [hpull, basisEval_norm_sq_mean W]
          ring
      _ ≤ η ^ 3 := by
          rw [div_le_iff₀ (mul_pos hm_r hη)]
          have h1 := (div_le_iff₀ (pow_pos hη 4)).mp hm_ge
          nlinarith [pow_pos hη 4]
  -- Step 4: Markov on ‖B(T) - μ‖_F² > η²
  have hmarkov : ∀ T : Fin m → G,
      (if passEvent W η m y T then (0 : ℝ) else 1) ≤
        (1 / η ^ 2) * ∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2 := by
    intro T
    split_ifs with hp
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hη)]
      exact (hfail_frob T hp).le
  calc uniformMean (fun T : Fin m → G => if passEvent W η m y T then (0 : ℝ) else 1)
      ≤ uniformMean (fun T : Fin m → G =>
          (1 / η ^ 2) * ∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) := by
        unfold uniformMean
        apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun T _ => hmarkov T) (by positivity)
    _ = (1 / η ^ 2) * uniformMean (fun T : Fin m → G =>
          ∑ a, ∑ c, (empGram W η m y T a c - μ a c) ^ 2) := by
        unfold uniformMean
        rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ (1 / η ^ 2) * η ^ 3 := mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = η := by field_simp [hη.ne']

/-- Conditional probability `q_act(ω | T)` of the list-sampling POVM on `Option (Fin m × Bool)`. -/
noncomputable def condActual (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (s : Rows G) (y : G)
    (T : Fin m → G) : Option (Fin m × Bool) → ℝ
  | some (i, b) =>
      if passEvent W η m y T ∧ i ∈ keptIndices W η m y T then
        (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))
      else 0
  | none =>
      if passEvent W η m y T then
        1 - ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
          (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))
      else 1

/-- Conditional probability `q_thin(ω | T)` of the intermediate thinned distribution. -/
noncomputable def condThin (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (s : Rows G) (y : G)
    (T : Fin m → G) : Option (Fin m × Bool) → ℝ
  | some (i, b) =>
      if passEvent W η m y T ∧ i ∈ keptIndices W η m y T then
        (1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))
      else 0
  | none =>
      if passEvent W η m y T then
        1 - ((keptIndices W η m y T).card : ℝ) / ((m : ℝ) * (1 + η))
      else 1

/-- Conditional probability `q_ideal(ω | T)` of the ideal uniform shift + exact sign. -/
noncomputable def condIdeal (m : ℕ) (s : Rows G) (y : G)
    (T : Fin m → G) : Option (Fin m × Bool) → ℝ
  | some (i, b) => if outcomeSign b = s (y + T i) then 1 / (m : ℝ) else 0
  | none => 0

/-- Extended-space joint distribution on `(Fin m → G) × Option (Fin m × Bool)`. -/
noncomputable def extDist {m : ℕ} (q : (Fin m → G) → Option (Fin m × Bool) → ℝ)
    (ω : (Fin m → G) × Option (Fin m × Bool)) : ℝ :=
  q ω.1 ω.2 / (Fintype.card (Fin m → G) : ℝ)

/-- Projection `π : (Fin m → G) × Option (Fin m × Bool) → Option (G × Bool)`. -/
def projOutcome {m : ℕ} : (Fin m → G) × Option (Fin m × Bool) → Option (G × Bool)
  | (T, some (i, b)) => some (T i, b)
  | (_, none) => none

/-- Actual output distribution `P_actual` on `Option (G × Bool)`. -/
noncomputable def listSamplingActual (W : Submodule ℝ (Rows G)) (η : ℝ) (m : ℕ) (s : Rows G) (y : G) :
    Option (G × Bool) → ℝ :=
  pushforward projOutcome (extDist (condActual W η m s y))

/-- Ideal output distribution `P_ideal` on `Option (G × Bool)`: `t ~ Unif(G)`, `b = s(y + t)`. -/
noncomputable def listSamplingIdeal (s : Rows G) (y : G) : Option (G × Bool) → ℝ
  | some (t, b) => if outcomeSign b = s (y + t) then 1 / (Fintype.card G : ℝ) else 0
  | none => 0

theorem pushforward_extIdeal_eq (m : ℕ) (hm : 0 < m) (s : Rows G) (y : G) :
    pushforward projOutcome (extDist (condIdeal m s y)) = listSamplingIdeal s y := by
  classical
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  funext ω
  rcases ω with _ | ⟨t, b⟩
  · unfold pushforward extDist listSamplingIdeal
    apply Finset.sum_eq_zero
    rintro ⟨T, o⟩ ho
    rw [Finset.mem_filter] at ho
    rcases o with _ | ⟨i, b'⟩
    · simp [condIdeal]
    · simp [projOutcome] at ho
  · unfold pushforward extDist listSamplingIdeal
    have hsum_eq : ∑ x ∈ univ.filter (fun x : (Fin m → G) × Option (Fin m × Bool) =>
          projOutcome x = some (t, b)),
          condIdeal m s y x.1 x.2 / (Fintype.card (Fin m → G) : ℝ) =
        (∑ i : Fin m, uniformMean (fun T : Fin m → G =>
          if T i = t then (if outcomeSign b = s (y + t) then 1 / (m : ℝ) else 0) else 0)) := by
      have hcard : (Fintype.card (Fin m → G) : ℝ) ≠ 0 := by positivity
      unfold uniformMean
      rw [← Finset.sum_div, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      have hfiber : ∀ T : Fin m → G,
          ∑ i : Fin m, (if T i = t then (if outcomeSign b = s (y + t) then 1 / (m : ℝ) else 0) else 0) =
          ∑ o : Option (Fin m × Bool),
            if projOutcome (T, o) = some (t, b) then condIdeal m s y T o else 0 := by
        intro T
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        simp only [projOutcome, reduceCtorEq, ite_false, zero_add]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single b]
        · by_cases hTi : T i = t
          · simp [hTi, condIdeal]
          · simp [hTi]
        · intro b' _ hb'
          simp [hb']
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      simp_rw [hfiber]
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter]
    rw [hsum_eq]
    have hcoord : ∀ i : Fin m,
        uniformMean (fun T : Fin m → G =>
          if T i = t then (if outcomeSign b = s (y + t) then 1 / (m : ℝ) else 0) else 0) =
        (if outcomeSign b = s (y + t) then 1 / (m : ℝ) else 0) / (Fintype.card G : ℝ) := by
      intro i
      rw [uniformMean_pi_coord i (fun t' =>
        if t' = t then (if outcomeSign b = s (y + t) then 1 / (m : ℝ) else 0) else 0)]
      unfold uniformMean
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'; simp [ht']
      · intro ht; exact (ht (Finset.mem_univ t)).elim
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs
    · field_simp [hm_r.ne']
    · simp

/-- Lemma 1 (Quantum List-Sampling POVM): full TV bound `TV(P_actual, P_ideal) ≤ 3η + √(2e)`,
zero wrong-sign probability and abort bound `≤ 3η` when `e = 0`. -/
theorem quantum_list_sampling_tv (W : Submodule ℝ (Rows G)) (hW : rowOne ∈ W)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (s : Rows G) (hs : ∀ z, s z ^ 2 = 1) (y : G) :
    let D := Module.finrank ℝ W
    let m := listSize D η
    let e := projectionError W s
    0 < m ∧
    tvDist (listSamplingActual W η m s y) (listSamplingIdeal s y) ≤ 3 * η + Real.sqrt (2 * e) ∧
    (e = 0 →
      (∀ t b, outcomeSign b = -s (y + t) → listSamplingActual W η m s y (some (t, b)) = 0) ∧
      listSamplingActual W η m s y none ≤ 3 * η) := by
  classical
  intro D m e
  have hD_pos : 0 < D := by
    have h1ne : (rowOne : Rows G) ≠ 0 := by
      intro h
      have := congrArg (fun v : Rows G => v 0) h
      simp [rowOne] at this
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨rowOne, hW⟩, by simpa using h1ne⟩
  have hm_ge : ((D : ℝ) ^ 2) / (η ^ 4) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_r : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  have h1η : 0 < 1 + η := by linarith
  -- Auxiliary: for s(z) ∈ {±1}, ∑_{b} (1 + b s(z))² / 4 = 1
  have hthin_sum : ∀ z : G,
      ∑ b : Bool, (1 + outcomeSign b * s z) ^ 2 / (4 * (m : ℝ) * (1 + η)) =
        1 / ((m : ℝ) * (1 + η)) := by
    intro z
    rw [Fintype.sum_bool]
    simp only [outcomeSign, ite_true, Bool.false_eq_true, ite_false]
    have hsq := hs z
    field_simp [hm_pos_r.ne', h1η.ne']
    nlinarith
  -- Step 2a: TV(extIdeal, extThin) = E[condThin none] ≤ 3η
  have htv_eq_none : tvDist (extDist (condIdeal m s y)) (extDist (condThin W η m s y)) =
      uniformMean (fun T : Fin m → G => condThin W η m s y T none) := by
    have htv_mean : tvDist (extDist (condIdeal m s y)) (extDist (condThin W η m s y)) =
        uniformMean (fun T : Fin m → G => tvDist (condIdeal m s y T) (condThin W η m s y T)) := by
      unfold tvDist extDist uniformMean
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (Fin m → G))]
    rw [htv_mean]
    have hpt : ∀ T : Fin m → G,
        tvDist (condIdeal m s y T) (condThin W η m s y T) = condThin W η m s y T none := by
      intro T
      unfold tvDist
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hnone : |condIdeal m s y T none - condThin W η m s y T none| =
          condThin W η m s y T none := by
        simp only [condIdeal, zero_sub, abs_neg]
        apply abs_of_nonneg
        unfold condThin
        split_ifs
        · have hle : ((keptIndices W η m y T).card : ℝ) ≤ m := by
            exact_mod_cast (keptIndices W η m y T).card_le_univ.trans (by simp)
          have : ((keptIndices W η m y T).card : ℝ) / ((m : ℝ) * (1 + η)) ≤ 1 := by
            rw [div_le_one (mul_pos hm_pos_r h1η)]
            nlinarith
          linarith
        · norm_num
      have hsome : ∀ i : Fin m, ∀ b : Bool,
          condThin W η m s y T (some (i, b)) ≤ condIdeal m s y T (some (i, b)) := by
        intro i b
        simp only [condThin, condIdeal]
        split_ifs with h1 h2 h2
        · have hsq : (1 + outcomeSign b * s (y + T i)) ^ 2 = 4 := by
            rw [h2]; nlinarith [hs (y + T i)]
          rw [hsq]
          have : 4 / (4 * (m : ℝ) * (1 + η)) = 1 / ((m : ℝ) * (1 + η)) := by
            field_simp [hm_pos_r.ne', h1η.ne']
          rw [this]
          exact one_div_le_one_div_of_le hm_pos_r (by nlinarith)
        · have hneg : outcomeSign b = -s (y + T i) := by
            have h1b := outcomeSign_sq b
            have h1s := hs (y + T i)
            have : (outcomeSign b - s (y + T i)) * (outcomeSign b + s (y + T i)) = 0 := by nlinarith
            rcases mul_eq_zero.mp this with h | h
            · exact (h2 (sub_eq_zero.mp h)).elim
            · linarith
          rw [hneg]
          have h0 : 1 + -s (y + T i) * s (y + T i) = 0 := by nlinarith [hs (y + T i)]
          rw [h0]; simp
        · positivity
        · exact le_rfl
      have hsum_some : ∑ i : Fin m, ∑ b : Bool,
            |condIdeal m s y T (some (i, b)) - condThin W η m s y T (some (i, b))| =
          condThin W η m s y T none := by
        have habs : ∀ i b,
            |condIdeal m s y T (some (i, b)) - condThin W η m s y T (some (i, b))| =
            condIdeal m s y T (some (i, b)) - condThin W η m s y T (some (i, b)) :=
          fun i b => abs_of_nonneg (sub_nonneg.mpr (hsome i b))
        simp_rw [habs, Finset.sum_sub_distrib]
        have hideal1 : ∑ i : Fin m, ∑ b : Bool, condIdeal m s y T (some (i, b)) = 1 := by
          have h1 : ∀ i : Fin m, ∑ b : Bool, condIdeal m s y T (some (i, b)) = 1 / (m : ℝ) := by
            intro i
            rw [Fintype.sum_bool]
            unfold condIdeal outcomeSign
            have hsq := hs (y + T i)
            have hcases : s (y + T i) = 1 ∨ s (y + T i) = -1 := by
              have : (s (y + T i) - 1) * (s (y + T i) + 1) = 0 := by nlinarith
              rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
            rcases hcases with h | h <;> simp [h] <;> norm_num
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos_r.ne']
        have hthin_sumT : ∑ i : Fin m, ∑ b : Bool, condThin W η m s y T (some (i, b)) =
            1 - condThin W η m s y T none := by
          unfold condThin
          by_cases hp : passEvent W η m y T
          · simp only [hp, true_and, if_pos]
            have hfilt : ∀ i : Fin m,
                (∑ b : Bool, if i ∈ keptIndices W η m y T then
                  (1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) else 0) =
                if i ∈ keptIndices W η m y T then 1 / ((m : ℝ) * (1 + η)) else 0 := by
              intro i
              split_ifs
              · exact hthin_sum (y + T i)
              · simp
            simp_rw [hfilt, ← Finset.sum_filter]
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            ring
          · simp [hp]
        rw [hideal1, hthin_sumT]
        ring
      rw [hnone, hsum_some]
      ring
    simp_rw [hpt]
  have htv1 : tvDist (extDist (condIdeal m s y)) (extDist (condThin W η m s y)) ≤ 3 * η := by
    rw [htv_eq_none]
    have hthin_bound : ∀ T : Fin m → G,
        condThin W η m s y T none ≤
          (if passEvent W η m y T then (0 : ℝ) else 1) + η +
            ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ) := by
      intro T
      unfold condThin
      split_ifs with hp
      · have hle : ((keptIndices W η m y T).card : ℝ) ≤ m := by
          exact_mod_cast (keptIndices W η m y T).card_le_univ.trans (by simp)
        have h1 : 1 - ((keptIndices W η m y T).card : ℝ) / ((m : ℝ) * (1 + η)) =
            η / (1 + η) + (1 / (1 + η)) * (((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ)) := by
          field_simp [hm_pos_r.ne', h1η.ne']
          ring
        rw [h1]
        have ha : η / (1 + η) ≤ η := div_le_self hη0.le (by linarith)
        have hb : (1 / (1 + η)) * (((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ)) ≤
            ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ) := by
          have hnn : 0 ≤ ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ) := by
            exact div_nonneg (by linarith) hm_pos_r.le
          have h1le : 1 / (1 + η) ≤ 1 := div_le_one_of_le₀ (by linarith) h1η.le
          nlinarith
        linarith
      · have hle : ((keptIndices W η m y T).card : ℝ) ≤ m := by
          exact_mod_cast (keptIndices W η m y T).card_le_univ.trans (by simp)
        have hnn : 0 ≤ ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ) :=
          div_nonneg (by linarith) hm_pos_r.le
        linarith
    have hmean_add : uniformMean (fun T : Fin m → G =>
          (if passEvent W η m y T then (0 : ℝ) else 1) + η +
            ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ)) =
        uniformMean (fun T : Fin m → G => if passEvent W η m y T then (0 : ℝ) else 1) + η +
          uniformMean (fun T : Fin m → G =>
            ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ)) := by
      unfold uniformMean
      simp_rw [Finset.sum_add_distrib, add_div]
      have hconst : (∑ _T : Fin m → G, η) / (Fintype.card (Fin m → G) : ℝ) = η := by
        simp [Fintype.card_ne_zero]
      rw [hconst]
    calc uniformMean (fun T : Fin m → G => condThin W η m s y T none)
        ≤ uniformMean (fun T : Fin m → G =>
            (if passEvent W η m y T then (0 : ℝ) else 1) + η +
              ((m : ℝ) - ((keptIndices W η m y T).card : ℝ)) / (m : ℝ)) := by
          unfold uniformMean
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun T _ => hthin_bound T) (by positivity)
      _ = _ := hmean_add
      _ ≤ η + η + η := by
          have h1 := passEvent_fail_prob_le W hη0 hm_ge hm_pos y
          have h2 := discard_rate_mean_le W hη0 hm_pos y
          linarith
      _ = 3 * η := by ring
  -- Step 2b: TV(extThin, extActual) ≤ √(2e)
  have htv2 : tvDist (extDist (condThin W η m s y)) (extDist (condActual W η m s y)) ≤
      Real.sqrt (2 * e) := by
    have htv_mean : tvDist (extDist (condThin W η m s y)) (extDist (condActual W η m s y)) =
        uniformMean (fun T : Fin m → G => tvDist (condThin W η m s y T) (condActual W η m s y T)) := by
      unfold tvDist extDist uniformMean
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (Fin m → G))]
    rw [htv_mean]
    -- Pointwise bound on each T
    have hpt : ∀ T : Fin m → G,
        tvDist (condThin W η m s y T) (condActual W η m s y T) ≤
          Real.sqrt ((2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2) := by
      intro T
      by_cases hp : passEvent W η m y T
      · -- On E_pass(T), TV ≤ ∑_{i ∈ K, b} |q_thin - q_act|
        have htv_le_sum : tvDist (condThin W η m s y T) (condActual W η m s y T) ≤
            ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
              |(1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) -
                (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))| := by
          unfold tvDist
          rw [Fintype.sum_option, Fintype.sum_prod_type]
          have hnone_le : |condThin W η m s y T none - condActual W η m s y T none| ≤
              ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
                |(1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) -
                  (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))| := by
            have hthin_none : condThin W η m s y T none =
                1 - ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
                  (1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) := by
              simp only [condThin, hp, ite_true]
              simp_rw [hthin_sum, Finset.sum_const, nsmul_eq_mul]
              ring
            rw [hthin_none]
            simp only [condActual, hp, ite_true]
            have hsub : (1 - ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
                  (1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))) -
                (1 - ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
                  (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))) =
                -(∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
                  ((1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) -
                    (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)))) := by
              simp_rw [Finset.sum_sub_distrib]
              ring
            rw [hsub, abs_neg]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          -- Rewrite filter sum properly
          have hsome_full : ∑ i : Fin m, ∑ b : Bool,
                |condThin W η m s y T (some (i, b)) - condActual W η m s y T (some (i, b))| =
              ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
                |(1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) -
                  (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))| := by
            rw [← Finset.sum_subset (Finset.subset_univ (keptIndices W η m y T))]
            · apply Finset.sum_congr rfl
              intro i hi
              simp [condThin, condActual, hp, hi]
            · intro i _ hi
              simp [condThin, condActual, hp, hi]
          rw [hsome_full]
          linarith
        -- Define α and β on K(T) × Bool
        let α : Fin m × Bool → ℝ := fun ib =>
          (1 + outcomeSign ib.2 * (W.starProjection s) (y + T ib.1)) /
            (2 * Real.sqrt ((m : ℝ) * (1 + η)))
        let β : Fin m × Bool → ℝ := fun ib =>
          (1 + outcomeSign ib.2 * s (y + T ib.1)) /
            (2 * Real.sqrt ((m : ℝ) * (1 + η)))
        let Sset : Finset (Fin m × Bool) := keptIndices W η m y T ×ˢ univ
        have hαsq : ∀ ib, α ib ^ 2 =
            (1 + outcomeSign ib.2 * (W.starProjection s) (y + T ib.1)) ^ 2 /
              (4 * (m : ℝ) * (1 + η)) := by
          intro ib; dsimp [α]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hm_pos_r h1η).le]; ring
        have hβsq : ∀ ib, β ib ^ 2 =
            (1 + outcomeSign ib.2 * s (y + T ib.1)) ^ 2 / (4 * (m : ℝ) * (1 + η)) := by
          intro ib; dsimp [β]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hm_pos_r h1η).le]; ring
        have hα_norm : ∑ ib ∈ Sset, α ib ^ 2 ≤ 1 := by
          rw [Finset.sum_product]
          simp_rw [hαsq]
          have hborn := fun i b => povm_born_prob W hW hη0 hm_pos s y T i b
          simp_rw [← hborn]
          calc _ ≤ ∑ x, aliceState W s x ^ 2 := povm_sum_le_id W hη0 hm_pos y T hp (aliceState W s)
            _ = 1 := aliceState_norm_sq W hW s hs
        have hβ_norm : ∑ ib ∈ Sset, β ib ^ 2 ≤ 1 := by
          rw [Finset.sum_product]
          simp_rw [hβsq, hthin_sum, Finset.sum_const, nsmul_eq_mul]
          have hle : ((keptIndices W η m y T).card : ℝ) ≤ m := by
            exact_mod_cast (keptIndices W η m y T).card_le_univ.trans (by simp)
          rw [mul_one_div, div_le_one (mul_pos hm_pos_r h1η)]
          nlinarith
        have hsum_abs_eq : ∑ i ∈ keptIndices W η m y T, ∑ b : Bool,
              |(1 + outcomeSign b * s (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η)) -
                (1 + outcomeSign b * (W.starProjection s) (y + T i)) ^ 2 / (4 * (m : ℝ) * (1 + η))| =
            ∑ ib ∈ Sset, |β ib - α ib| * |β ib + α ib| := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro b _
          rw [← hβsq (i, b), ← hαsq (i, b), ← abs_mul]
          congr 1; ring
        -- Cauchy-Schwarz on Sset
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sset
          (fun ib => |β ib - α ib|) (fun ib => |β ib + α ib|)
        have hplus_norm : ∑ ib ∈ Sset, |β ib + α ib| ^ 2 ≤ 4 := by
          calc ∑ ib ∈ Sset, |β ib + α ib| ^ 2
              = ∑ ib ∈ Sset, (β ib + α ib) ^ 2 := by
                apply Finset.sum_congr rfl; intro ib _; exact sq_abs _
            _ ≤ ∑ ib ∈ Sset, (2 * β ib ^ 2 + 2 * α ib ^ 2) := by
                apply Finset.sum_le_sum; intro ib _; nlinarith [sq_nonneg (β ib - α ib)]
            _ = 2 * (∑ ib ∈ Sset, β ib ^ 2) + 2 * (∑ ib ∈ Sset, α ib ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 4 := by linarith
        have hdiff_norm : ∑ ib ∈ Sset, |β ib - α ib| ^ 2 ≤
            (1 / (2 * (m : ℝ))) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 := by
          rw [Finset.sum_product]
          have hterm : ∀ i : Fin m,
              ∑ b : Bool, |β (i, b) - α (i, b)| ^ 2 =
                ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 / (2 * (m : ℝ) * (1 + η)) := by
            intro i
            rw [Fintype.sum_bool]
            dsimp [α, β]
            rw [sq_abs, sq_abs]
            simp only [outcomeSign, ite_true, Bool.false_eq_true, ite_false]
            rw [← sub_div, ← sub_div, div_pow, div_pow, mul_pow,
              Real.sq_sqrt (mul_pos hm_pos_r h1η).le]
            field_simp [hm_pos_r.ne', h1η.ne']
            ring
          simp_rw [hterm]
          calc ∑ i ∈ keptIndices W η m y T,
                  ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 / (2 * (m : ℝ) * (1 + η))
              ≤ ∑ i : Fin m,
                  ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 / (2 * (m : ℝ) * (1 + η)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => by positivity)
            _ ≤ ∑ i : Fin m,
                  ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 / (2 * (m : ℝ)) := by
                apply Finset.sum_le_sum
                intro i _
                exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
            _ = (1 / (2 * (m : ℝ))) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 := by
                rw [← Finset.sum_div]; ring
        have hprod_le : (∑ ib ∈ Sset, |β ib - α ib| * |β ib + α ib|) ^ 2 ≤
            (2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 := by
          calc (∑ ib ∈ Sset, |β ib - α ib| * |β ib + α ib|) ^ 2
              ≤ (∑ ib ∈ Sset, |β ib - α ib| ^ 2) * (∑ ib ∈ Sset, |β ib + α ib| ^ 2) := hcs
            _ ≤ ((1 / (2 * (m : ℝ))) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2) * 4 := by
                apply mul_le_mul hdiff_norm hplus_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            _ = (2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2 := by
                ring
        have hle_sqrt : ∑ ib ∈ Sset, |β ib - α ib| * |β ib + α ib| ≤
            Real.sqrt ((2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2) := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          exact Real.sqrt_le_sqrt hprod_le
        exact htv_le_sum.trans (hsum_abs_eq.le.trans hle_sqrt)
      · -- On ¬ E_pass(T), both distributions agree (both output none with prob 1)
        have heq : condThin W η m s y T = condActual W η m s y T := by
          funext o
          cases o <;> simp [condThin, condActual, hp]
        rw [heq]
        unfold tvDist
        simp [Real.sqrt_nonneg]
    -- Apply Jensen's inequality
    calc uniformMean (fun T : Fin m → G => tvDist (condThin W η m s y T) (condActual W η m s y T))
        ≤ uniformMean (fun T : Fin m → G =>
            Real.sqrt ((2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2)) := by
          unfold uniformMean
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun T _ => hpt T) (by positivity)
      _ ≤ Real.sqrt (uniformMean (fun T : Fin m → G =>
            (2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2)) :=
          uniformMean_sqrt_le _ (fun T => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = Real.sqrt (2 * e) := by
          congr 1
          have hswap : uniformMean (fun T : Fin m → G =>
                (2 / (m : ℝ)) * ∑ i : Fin m, ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2) =
              (2 / (m : ℝ)) * ∑ i : Fin m, uniformMean (fun T : Fin m → G =>
                ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2) := by
            unfold uniformMean
            rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
          rw [hswap]
          have hcoord : ∀ i : Fin m, uniformMean (fun T : Fin m → G =>
                ((W.starProjection s) (y + T i) - s (y + T i)) ^ 2) = e := by
            intro i
            rw [uniformMean_pi_coord i (fun t => ((W.starProjection s) (y + t) - s (y + t)) ^ 2),
              uniformMean_translate y (fun z => ((W.starProjection s) z - s z) ^ 2)]
            unfold e projectionError uniformMean
            rw [EuclideanSpace.real_norm_sq_eq]
            congr 1
            apply Finset.sum_congr rfl
            intro z _
            change ((W.starProjection s) z - s z) ^ 2 = (s z - (W.starProjection s) z) ^ 2
            ring
          simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos_r.ne']
  -- Combine via pushforward data processing and triangle inequality
  have htv_main : tvDist (listSamplingActual W η m s y) (listSamplingIdeal s y) ≤
      3 * η + Real.sqrt (2 * e) := by
    rw [← pushforward_extIdeal_eq m hm_pos s y]
    calc tvDist (pushforward projOutcome (extDist (condActual W η m s y)))
            (pushforward projOutcome (extDist (condIdeal m s y)))
        ≤ tvDist (extDist (condActual W η m s y)) (extDist (condIdeal m s y)) :=
          tvDist_pushforward_le _ _ _
      _ ≤ tvDist (extDist (condActual W η m s y)) (extDist (condThin W η m s y)) +
            tvDist (extDist (condThin W η m s y)) (extDist (condIdeal m s y)) :=
          tvDist_triangle _ _ _
      _ = tvDist (extDist (condThin W η m s y)) (extDist (condActual W η m s y)) +
            tvDist (extDist (condIdeal m s y)) (extDist (condThin W η m s y)) := by
          have hsym : ∀ (P Q : (Fin m → G) × Option (Fin m × Bool) → ℝ), tvDist P Q = tvDist Q P := by
            intro P Q; unfold tvDist; congr 1; apply Finset.sum_congr rfl; intro x _; exact abs_sub_comm _ _
          rw [hsym (extDist (condActual W η m s y)) (extDist (condThin W η m s y)),
            hsym (extDist (condThin W η m s y)) (extDist (condIdeal m s y))]
      _ ≤ Real.sqrt (2 * e) + 3 * η := add_le_add htv2 htv1
      _ = 3 * η + Real.sqrt (2 * e) := add_comm _ _
  refine ⟨hm_pos, htv_main, ?_⟩
  -- Part 3: e = 0 implies p = s, zero wrong-sign probability, and abort prob ≤ 3η
  intro he0
  have hps : W.starProjection s = s := by
    have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    unfold e projectionError at he0
    rcases div_eq_zero_iff.mp he0 with h | h
    · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm
    · exact (hN.ne' h).elim
  constructor
  · intro t b hneg
    unfold listSamplingActual pushforward extDist condActual
    apply Finset.sum_eq_zero
    rintro ⟨T, o⟩ ho
    rw [Finset.mem_filter] at ho
    rcases o with _ | ⟨i, b'⟩
    · simp [projOutcome] at ho
    · simp only [projOutcome, Option.some.injEq, Prod.mk.injEq] at ho
      rcases ho.2 with ⟨ht_eq, hb_eq⟩
      dsimp only
      rw [hps, ht_eq, hb_eq]
      split_ifs
      · have h0 : 1 + outcomeSign b * s (y + t) = 0 := by
          rw [hneg]; nlinarith [hs (y + t)]
        rw [h0]; simp
      · simp
  · have hact_eq_thin : condActual W η m s y = condThin W η m s y := by
      funext T o
      cases o with
      | none =>
        simp only [condActual, condThin, hps]
        split_ifs
        · simp_rw [hthin_sum, Finset.sum_const, nsmul_eq_mul]; ring
        · rfl
      | some ib =>
        simp [condActual, condThin, hps]
    have hnone_eq : listSamplingActual W η m s y none =
        uniformMean (fun T : Fin m → G => condThin W η m s y T none) := by
      unfold listSamplingActual pushforward extDist uniformMean
      rw [hact_eq_thin, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro T _
      rw [Fintype.sum_option]
      simp [projOutcome]
    rw [hnone_eq, ← htv_eq_none]
    exact htv1

end ListSamplingSetup

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
