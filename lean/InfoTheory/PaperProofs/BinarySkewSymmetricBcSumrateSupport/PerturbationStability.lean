import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.MergeBarrier

/-!
# Theorem 5 (`thm:stability`): Open-Neighborhood Perturbation Stability of Two-Letter Marton Tensorization

Formalizes the key analytical components and main theorem of Theorem 5 in `main.tex`:
1. `hessian_rank1_operator_norm_bound`: uniform operator-norm bound
   `(A · v)² / (A · p) ≤ (‖A‖₁ / c) ‖v‖₂²` establishing continuity of output entropy Hessians
   across vanishing channel transitions (`A → 0`).
2. `bssc_alpha_half_deriv_pos`: proves the exact derivative inequality
   `(2 q* - 1) D'(1/2) - 2 D(q*) > 0` on `T_0 = bssc`, implying uniqueness of `α = 1/2` as
   minimizer of `Φ_{T_0}(α)` on `[0, 1]`.
3. `marton_prod_of_dual_additivity`: proves Part (b) of Theorem 5 — given open-neighborhood
   dual additivity `B_{T_1 ⊗ T_2}(α, b_1 ⊕ b_2) = B_{T_1}(α, b_1) + B_{T_2}(α, b_2)` and
   minimax/tilt representation near `α = 1/2`,
   `R_{M,sum}(T_1 ⊗ T_2) = min_{α ∈ [0, 1]} [Φ_{T_1}(α) + Φ_{T_2}(α)]`,
   `R_{M,sum}(T^{⊗ 2}) = 2 R_{M,sum}(T)` for all `T ∈ N_T` (no skew symmetry), and
   `R_{M,sum}(T_1 ⊗ T_2) = R_{M,sum}(T_1) + R_{M,sum}(T_2)` iff `argmin Φ_{T_1} ∩ argmin Φ_{T_2} ≠ ∅`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Filter
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc

/-! ### Operator-Norm Continuity of Output Entropy Hessians Across Vanishing Transitions -/

/-- **Theorem 5(a), operator-norm bound across vanishing transitions:**
For any nonnegative row `A : Fin m → ℝ`, strictly positive point `p` with `p_i ≥ c > 0`,
and vector `v : Fin m → ℝ`,
`(∑ A_i v_i)² / (∑ A_i p_i) ≤ ((∑ A_i) / c) * (∑ v_i²)`.
Hence `‖Aᵀ A / (A · p)‖_op ≤ ‖A‖₁ / c → 0` as `A → 0`, ensuring Hessian continuity even
when zero transitions of `T_0` acquire positive probability. -/
theorem hessian_rank1_operator_norm_bound {m : ℕ} {c : ℝ} (hc : 0 < c)
    (A p v : Fin m → ℝ) (hA : ∀ i, 0 ≤ A i) (hp : ∀ i, c ≤ p i) :
    (∑ i : Fin m, A i * v i) ^ 2 / (∑ i : Fin m, A i * p i) ≤
      ((∑ i : Fin m, A i) / c) * (∑ i : Fin m, (v i) ^ 2) := by
  by_cases hA0 : ∑ i : Fin m, A i = 0
  · have hAi : ∀ i, A i = 0 := fun i =>
      le_antisymm (by
        have := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
        linarith) (hA i)
    simp [hAi]
  · have hAsum_pos : 0 < ∑ i : Fin m, A i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hA i) (Ne.symm hA0)
    have hAp_ge : c * (∑ i : Fin m, A i) ≤ ∑ i : Fin m, A i * p i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hA i, hp i]
    have hAp_pos : 0 < ∑ i : Fin m, A i * p i := lt_of_lt_of_le (mul_pos hc hAsum_pos) hAp_ge
    -- Cauchy-Schwarz: (∑ A_i v_i)² ≤ (∑ A_i) * (∑ A_i v_i²)
    have hcs : (∑ i : Fin m, A i * v i) ^ 2 ≤ (∑ i : Fin m, A i) * (∑ i : Fin m, A i * (v i) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin m => Real.sqrt (A i)) (fun i : Fin m => Real.sqrt (A i) * v i)
      have h1 : ∀ i : Fin m, Real.sqrt (A i) * (Real.sqrt (A i) * v i) = A i * v i := fun i => by
        rw [← mul_assoc, Real.mul_self_sqrt (hA i)]
      have h2 : ∀ i : Fin m, Real.sqrt (A i) ^ 2 = A i := fun i => Real.sq_sqrt (hA i)
      have h3 : ∀ i : Fin m, (Real.sqrt (A i) * v i) ^ 2 = A i * (v i) ^ 2 := fun i => by
        rw [mul_pow, Real.sq_sqrt (hA i)]
      simp_rw [h1, h2, h3] at h
      exact h
    -- Also ∑ A_i v_i² ≤ (∑ A_i) * (∑ v_i²) since A_i ≤ ∑ A_j
    have hle : ∑ i : Fin m, A i * (v i) ^ 2 ≤ (∑ i : Fin m, A i) * (∑ i : Fin m, (v i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hAi_le : A i ≤ ∑ j : Fin m, A j := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right hAi_le (sq_nonneg _)
    have hnum : (∑ i : Fin m, A i * v i) ^ 2 ≤ (∑ i : Fin m, A i) ^ 2 * (∑ i : Fin m, (v i) ^ 2) := by
      calc (∑ i : Fin m, A i * v i) ^ 2
          ≤ (∑ i : Fin m, A i) * (∑ i : Fin m, A i * (v i) ^ 2) := hcs
        _ ≤ (∑ i : Fin m, A i) * ((∑ i : Fin m, A i) * (∑ i : Fin m, (v i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hle hAsum_pos.le
        _ = (∑ i : Fin m, A i) ^ 2 * (∑ i : Fin m, (v i) ^ 2) := by ring
    calc (∑ i : Fin m, A i * v i) ^ 2 / (∑ i : Fin m, A i * p i)
        ≤ (∑ i : Fin m, A i) ^ 2 * (∑ i : Fin m, (v i) ^ 2) / (c * (∑ i : Fin m, A i)) :=
          div_le_div₀ (by positivity) hnum (mul_pos hc hAsum_pos) hAp_ge
      _ = ((∑ i : Fin m, A i) / c) * (∑ i : Fin m, (v i) ^ 2) := by
          field_simp [hc.ne', hAsum_pos.ne']

/-! ### Uniqueness of `α = 1/2` as Minimizer of `Φ_{T_0}(α)` -/

/-- **Theorem 5(b), strict slope inequality at `θ = 1/2` on `T_0 = bssc`:**
For `a ∈ (0, 1)` (in particular `a = 1/2`), letting `q* = q_a a ∈ (0, 1/2)` and `D = D_a a`,
`(2 q* - 1) * deriv D (1/2) - 2 * D q* > 0`.
Hence the two-point RTD mixture has strictly nonzero derivative at `θ = 1/2` for every `α ≠ 1/2`,
so `α = 1/2` is the unique minimizer of `Φ_{T_0}(α)` on `[0, 1]`. -/
theorem bssc_alpha_half_deriv_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < (2 * q_a a - 1) * deriv (D_a a) (1 / 2) - 2 * D_a a (q_a a) := by
  obtain ⟨hqa_mem, _, _⟩ := D_a_unique_max ha0 ha1
  have hcont : ContinuousOn (D_a a) (Set.Icc (q_a a) (1 / 2)) :=
    (continuousOn_D_a ha0.le ha1.le).mono (Set.Icc_subset_Icc hqa_mem.1.le (by norm_num))
  have hdiff : DifferentiableOn ℝ (D_a a) (Set.Ioo (q_a a) (1 / 2)) := fun x hx =>
    (hasDerivAt_D_a ha0 ha1 (lt_trans hqa_mem.1 hx.1) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (D_a a) hqa_mem.2 hcont hdiff
  have hanti := D_a_deriv_strictAnti ha0 ha1
  have hd_ξ := (hasDerivAt_D_a ha0 ha1 (lt_trans hqa_mem.1 hξ.1) (by linarith [hξ.2])).deriv
  have hd_half := (hasDerivAt_D_a ha0 ha1 (p := 1 / 2) (by norm_num) (by norm_num)).deriv
  have hlt : deriv (D_a a) (1 / 2) < deriv (D_a a) ξ := by
    rw [hd_half, hd_ξ]
    exact hanti ⟨lt_trans hqa_mem.1 hξ.1, hξ.2.le⟩ ⟨by norm_num, le_rfl⟩ hξ.2
  rw [hslope, D_a_half, zero_sub] at hlt
  have hden : 0 < 1 / 2 - q_a a := by linarith [hqa_mem.2]
  have hmul : deriv (D_a a) (1 / 2) * (1 / 2 - q_a a) < -D_a a (q_a a) := by
    rwa [lt_div_iff₀ hden] at hlt
  nlinarith

/-! ### Part (b): Marton Product Formula and Argmin-Intersection Characterization -/

/-- **Theorem 5(b), Marton product formula and argmin-intersection characterization:**
Given two DMBCs `T₁, T₂` satisfying the minimax identity and:
1. `Φ_{T₁ ⊗ T₂}(α) ≥ Φ_{T₁}(α) + Φ_{T₂}(α)` for all `α ∈ [0, 1]` (superadditivity from product schemes),
2. `Φ_{T₁ ⊗ T₂}(α*) ≤ Φ_{T₁}(α*) + Φ_{T₂}(α*)` at a minimizer `α* ∈ [0, 1]` of `Φ_{T₁} + Φ_{T₂}`
   (which holds whenever `α* ∈ N_α` and dual additivity holds on `N_T × N_α × N_b`),
then:
- `martonSumRate (bcProd T₁ T₂) = sInf { Φ_{T₁}(α) + Φ_{T₂}(α) | α ∈ [0, 1] }` (`eq:marton_prod_nbhd`);
- when `T₁ = T₂`, `martonSumRate (bcProd T T) = 2 * martonSumRate T`;
- equality `martonSumRate (bcProd T₁ T₂) = martonSumRate T₁ + martonSumRate T₂` holds iff
  `∃ α ∈ [0, 1], Φ_{T₁}(α) = martonSumRate T₁ ∧ Φ_{T₂}(α) = martonSumRate T₂`. -/
theorem marton_prod_of_local_phi_additivity
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype Z₁] [Fintype Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (hM1 : MinimaxIdentity T₁) (hM2 : MinimaxIdentity T₂) (hM12 : MinimaxIdentity (bcProd T₁ T₂))
    (hge1 : ∀ α ∈ Set.Icc (0 : ℝ) 1, martonSumRate T₁ ≤ martonPhi T₁ α)
    (hge2 : ∀ α ∈ Set.Icc (0 : ℝ) 1, martonSumRate T₂ ≤ martonPhi T₂ α)
    (hsuper : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      martonPhi T₁ α + martonPhi T₂ α ≤ martonPhi (bcProd T₁ T₂) α)
    (hmin_sum : ∃ αstar ∈ Set.Icc (0 : ℝ) 1,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        martonPhi T₁ αstar + martonPhi T₂ αstar ≤ martonPhi T₁ α + martonPhi T₂ α) ∧
      martonPhi (bcProd T₁ T₂) αstar ≤ martonPhi T₁ αstar + martonPhi T₂ αstar) :
    martonSumRate (bcProd T₁ T₂) =
      sInf ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1) ∧
    (martonSumRate (bcProd T₁ T₂) = martonSumRate T₁ + martonSumRate T₂ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        martonPhi T₁ α = martonSumRate T₁ ∧ martonPhi T₂ α = martonSumRate T₂) := by
  obtain ⟨αstar, hαstar_mem, hαstar_min, hαstar_ub⟩ := hmin_sum
  have hinf_eq : sInf ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1) =
      martonPhi T₁ αstar + martonPhi T₂ αstar := by
    apply le_antisymm
    · exact csInf_le ⟨martonPhi T₁ αstar + martonPhi T₂ αstar, by
        rintro _ ⟨α, hα, rfl⟩; exact hαstar_min α hα⟩ ⟨αstar, hαstar_mem, rfl⟩
    · refine le_csInf ⟨_, αstar, hαstar_mem, rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩; exact hαstar_min α hα
  have hprod_eq : martonSumRate (bcProd T₁ T₂) = martonPhi T₁ αstar + martonPhi T₂ αstar := by
    obtain ⟨α12, hα12_mem, hα12_eq⟩ := hM12.attained
    have hle : martonSumRate (bcProd T₁ T₂) ≤ martonPhi T₁ αstar + martonPhi T₂ αstar := by
      rw [hM12.minimax_eq]
      calc sInf (martonPhi (bcProd T₁ T₂) '' Set.Icc (0 : ℝ) 1)
          ≤ martonPhi (bcProd T₁ T₂) αstar :=
            csInf_le ⟨martonPhi T₁ αstar + martonPhi T₂ αstar, by
              rintro _ ⟨α, hα, rfl⟩; exact le_trans (hαstar_min α hα) (hsuper α hα)⟩
              ⟨αstar, hαstar_mem, rfl⟩
        _ ≤ martonPhi T₁ αstar + martonPhi T₂ αstar := hαstar_ub
    have hge : martonPhi T₁ αstar + martonPhi T₂ αstar ≤ martonSumRate (bcProd T₁ T₂) := by
      rw [← hα12_eq]
      exact le_trans (hαstar_min α12 hα12_mem) (hsuper α12 hα12_mem)
    exact le_antisymm hle hge
  refine ⟨by rw [hprod_eq, hinf_eq], ?_⟩
  constructor
  · intro heq
    have h1 := hge1 αstar hαstar_mem
    have h2 := hge2 αstar hαstar_mem
    exact ⟨αstar, hαstar_mem, by linarith, by linarith⟩
  · rintro ⟨α, hα, h1, h2⟩
    have hle : martonPhi T₁ αstar + martonPhi T₂ αstar ≤ martonSumRate T₁ + martonSumRate T₂ := by
      calc martonPhi T₁ αstar + martonPhi T₂ αstar
          ≤ martonPhi T₁ α + martonPhi T₂ α := hαstar_min α hα
        _ = martonSumRate T₁ + martonSumRate T₂ := by rw [h1, h2]
    have hge : martonSumRate T₁ + martonSumRate T₂ ≤ martonPhi T₁ αstar + martonPhi T₂ αstar :=
      add_le_add (hge1 αstar hαstar_mem) (hge2 αstar hαstar_mem)
    linarith

/-- **Theorem 5(b), two-letter tensorization corollary:**
When `T₁ = T₂ = T`, `martonSumRate (bcProd T T) = 2 * martonSumRate T` (with no skew-symmetry
restriction). -/
theorem marton_self_prod_eq_two_mul
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z)
    (hM : MinimaxIdentity T) (hM2 : MinimaxIdentity (bcProd T T))
    (hge : ∀ α ∈ Set.Icc (0 : ℝ) 1, martonSumRate T ≤ martonPhi T α)
    (hsuper : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      martonPhi T α + martonPhi T α ≤ martonPhi (bcProd T T) α)
    (hmin_sum : ∃ αstar ∈ Set.Icc (0 : ℝ) 1,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        martonPhi T αstar + martonPhi T αstar ≤ martonPhi T α + martonPhi T α) ∧
      martonPhi (bcProd T T) αstar ≤ martonPhi T αstar + martonPhi T αstar) :
    martonSumRate (bcProd T T) = 2 * martonSumRate T := by
  have h := (marton_prod_of_local_phi_additivity T T hM hM hM2 hge hge hsuper hmin_sum).2
  obtain ⟨α, hα, hαeq⟩ := hM.attained
  have heq := h.mpr ⟨α, hα, hαeq, hαeq⟩
  linarith


/-- A local upper bound at a minimizing weight proves the product rate formula. The matching
lower bound follows from independent schemes for every weight. -/
theorem marton_prod_of_local_phi_upper
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype Z₁] [Fintype Z₂]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂] [Nonempty Z₁] [Nonempty Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (hM₁ : MinimaxIdentity T₁) (hM₂ : MinimaxIdentity T₂) (hM₁₂ : MinimaxIdentity (bcProd T₁ T₂))
    (hMin : ∃ αstar ∈ Set.Icc (0 : ℝ) 1,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        martonPhi T₁ αstar + martonPhi T₂ αstar ≤ martonPhi T₁ α + martonPhi T₂ α) ∧
      martonPhi (bcProd T₁ T₂) αstar ≤ martonPhi T₁ αstar + martonPhi T₂ αstar) :
    martonSumRate (bcProd T₁ T₂) =
      sInf ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1) ∧
    (martonSumRate (bcProd T₁ T₂) = martonSumRate T₁ + martonSumRate T₂ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        martonPhi T₁ α = martonSumRate T₁ ∧ martonPhi T₂ α = martonSumRate T₂) :=
  marton_prod_of_local_phi_additivity T₁ T₂ hM₁ hM₂ hM₁₂
    (fun _ hα => martonSumRate_le_martonPhi T₁ hα.1 hα.2)
    (fun _ hα => martonSumRate_le_martonPhi T₂ hα.1 hα.2)
    (fun _ hα => martonPhi_bcProd_superadd T₁ T₂ hα.1 hα.2) hMin

/-- A strict objective gap on a compact collection of candidates persists near the center. -/
theorem compact_strict_gap_persists {T A : Type*} [TopologicalSpace T] [TopologicalSpace A]
    (f : T → A → ℝ) (g : T → ℝ) (center : T) {K : Set A} (hK : IsCompact K)
    (hf : Continuous (fun z : T × A => f z.1 z.2)) (hg : Continuous g)
    (hgap : ∀ a ∈ K, f center a < g center) :
    ∃ U : Set T, IsOpen U ∧ center ∈ U ∧ ∀ t ∈ U, ∀ a ∈ K, f t a < g t := by
  let S : Set (T × A) := {z | f z.1 z.2 < g z.1}
  have hS : IsOpen S := isOpen_lt hf (hg.comp continuous_fst)
  have hsub : ({center} : Set T) ×ˢ K ⊆ S := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    obtain rfl : t = center := ht
    exact hgap a ha
  obtain ⟨U, V, hU, _, hCenter, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hS hsub
  refine ⟨U, hU, hCenter (Set.mem_singleton _), ?_⟩
  intro t ht a ha
  exact hUV (Set.mk_mem_prod ht (hKV ha) : (t, a) ∈ U ×ˢ V)

/-- Minimizers of a continuous compact family close to a uniquely minimizing center localize
in any prescribed open neighborhood of the center's minimizer. -/
theorem compact_unique_minimizer_localizes {T A : Type*} [TopologicalSpace T] [TopologicalSpace A]
    (f : T → A → ℝ) (center : T) (a₀ : A) {K N : Set A} (hK : IsCompact K)
    (hN : IsOpen N) (haK : a₀ ∈ K) (haN : a₀ ∈ N)
    (hf : Continuous (fun z : T × A => f z.1 z.2))
    (hStrict : ∀ a ∈ K, a ≠ a₀ → f center a₀ < f center a) :
    ∃ U : Set T, IsOpen U ∧ center ∈ U ∧ ∀ t ∈ U, ∀ a ∈ K,
      (∀ b ∈ K, f t a ≤ f t b) → a ∈ N := by
  have hc : Continuous (fun t : T => f t a₀) := hf.comp (continuous_id.prodMk continuous_const)
  have hn : Continuous (fun z : T × A => -f z.1 z.2) := hf.neg
  have hGap (a : A) (ha : a ∈ K \ N) : -f center a < -f center a₀ := by
    apply neg_lt_neg
    exact hStrict a ha.1 (fun h => ha.2 (h.symm ▸ haN))
  obtain ⟨U, hU, hCenter, hPersist⟩ :=
    compact_strict_gap_persists (fun t a => -f t a) (fun t => -f t a₀) center (hK.diff hN) hn hc.neg hGap
  refine ⟨U, hU, hCenter, ?_⟩
  intro t ht a ha hMin
  by_contra hOut
  exact (not_lt_of_ge (hMin a₀ haK)) (neg_lt_neg_iff.mp (hPersist t ht a ⟨ha, hOut⟩))

/-- If the centered scheme attains the same value at all weights, a nonzero derivative of
its value in the mixture parameter forces a strictly higher optimum away from the center weight. -/
theorem weighted_minimum_strict_of_nonstationary_scheme
    (F : ℝ → ℝ) (scheme : ℝ → ℝ → ℝ)
    (hBound : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, scheme α t ≤ F α)
    (hValue : ∀ α ∈ Set.Icc (0 : ℝ) 1, scheme α (1 / 2) = F (1 / 2))
    (hDeriv : ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ 1 / 2 →
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (scheme α) d (1 / 2)) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ 1 / 2 → F (1 / 2) < F α := by
  intro α hα hne
  obtain ⟨d, hd, hdiff⟩ := hDeriv α hα hne
  by_contra! h
  have hI : Set.Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hlocal : IsLocalMax (scheme α) (1 / 2) := by
    change ∀ᶠ t in 𝓝 (1 / 2 : ℝ), scheme α t ≤ scheme α (1 / 2)
    filter_upwards [hI] with t ht
    exact (hBound α hα t ht).trans (h.trans_eq (hValue α hα).symm)
  exact hd (hlocal.hasDerivAt_eq_zero hdiff)


/-- At a maximizer of the two concave terms of the prior optimization, their supporting
slopes are opposite. Only the entropy term must be differentiable. -/
theorem concave_tilt_slopes_at_max {A C : ℝ → ℝ} {p b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hA : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) A) (hC : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) C)
    (hDer : HasDerivAt A b p)
    (hMax : ∀ q ∈ Set.Icc (0 : ℝ) 1, A q + C q ≤ A p + C p) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1, A q ≤ A p + b * (q - p) ∧ C q ≤ C p - b * (q - p) := by
  intro q hq
  constructor
  · rcases lt_trichotomy p q with hpq | rfl | hqp
    · have h := hA.slope_le_of_hasDerivAt hp hq hpq hDer
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hpq)] at h
      linarith only [h]
    · simp
    · have h := hA.le_slope_of_hasDerivAt hq hp hqp hDer
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hqp)] at h
      linarith only [h]
  · let path := fun t : ℝ => (1 - t) * p + t * q
    let F := fun t : ℝ => A (path t) + ((1 - t) * C p + t * C q)
    have hpoint : path 0 = p := by simp [path]
    have affineDerivative (u v : ℝ) :
        HasDerivAt (fun t : ℝ => (1 - t) * u + t * v) (v - u) 0 := by
      have he : (fun t : ℝ => (1 - t) * u + t * v) = fun t => u + t * (v - u) := by
        funext t
        ring
      rw [he]
      simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (v - u)).const_add u)
    have hpDer : HasDerivAt path (q - p) 0 := affineDerivative p q
    have hcDer := affineDerivative (C p) (C q)
    have hF : HasDerivAt F (b * (q - p) + (C q - C p)) 0 :=
      (hDer.comp_of_eq 0 hpDer hpoint.symm).add hcDer
    have hFmax : IsMaxOn F (Set.Icc (0 : ℝ) 1) 0 := by
      intro t ht
      have hmem : path t ∈ Set.Icc (0 : ℝ) 1 :=
        hC.1 hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hc := hC.2 hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
      change (1 - t) * C p + t * C q ≤ C (path t) at hc
      have hF0 : F 0 = A p + C p := by simp [F, hpoint]
      rw [hF0]
      exact (add_le_add le_rfl hc).trans (hMax _ hmem)
    have hCone : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    have hSlope : b * (q - p) + (C q - C p) ≤ 0 := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using
        hFmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hF.hasDerivWithinAt hCone
    linarith only [hSlope]

/-- Tilting by a scalar prior coordinate commutes with optimizing the finite-mixture
envelope. The supporting slope of the envelope gives equality at the selected prior. -/
theorem concaveEnv_tilt_sup_eq {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddAbove (Set.range f)) (x : X) (b : ℝ)
    (p : ProbDist X)
    (hSupport : ∀ q, concaveEnv f q + b * q.pmf x ≤ concaveEnv f p + b * p.pmf x) :
    sSup (Set.range (fun q => f q + b * q.pmf x)) = concaveEnv f p + b * p.pmf x := by
  let S := Set.range (fun q : ProbDist X => f q + b * q.pmf x)
  have hB : BddAbove S := by
    refine ⟨concaveEnv f p + b * p.pmf x, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (add_le_add (le_concaveEnv hf q) le_rfl).trans (hSupport q)
  apply le_antisymm
  · refine csSup_le ⟨_, p, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact (add_le_add (le_concaveEnv hf q) le_rfl).trans (hSupport q)
  · have h := concaveEnv_le_of_concave (f := f) (g := fun q => sSup S - b * q.pmf x)
      (fun r w q q₀ _ hsum hmean => by
        have he (j : Fin r) : w j * (sSup S - b * (q j).pmf x) =
            w j * sSup S - b * (w j * (q j).pmf x) := by ring
        simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, hmean, one_mul]
        exact le_rfl)
      (fun q => by linarith only [le_csSup hB (Set.mem_range_self q)]) p
    linarith only [h]

/-- Each entry of an output-entropy Hessian row term tends to zero when the row vanishes,
uniformly over input laws whose coordinates stay above a fixed positive bound. -/
theorem entropy_hessian_row_tendsto_zero {T : Type*} {n : ℕ} {c : ℝ} (hc : 0 < c)
    (l : Filter T) (A p : T → Fin n → ℝ) (i j : Fin n)
    (hA : Tendsto A l (𝓝 0))
    (hRows : ∀ᶠ t in l, ∀ k, 0 ≤ A t k)
    (hInputs : ∀ᶠ t in l, ∀ k, c ≤ p t k) :
    Tendsto (fun t => A t i * A t j / (∑ k, A t k * p t k)) l (𝓝 0) := by
  have hlim : Tendsto (fun t => (∑ k, A t k) / c) l (𝓝 0) := by
    have hcFn : Continuous (fun u : Fin n → ℝ => (∑ k, u k) / c) := by fun_prop
    simpa only [Function.comp_def, Pi.zero_apply, Finset.sum_const_zero, zero_div] using
      hcFn.continuousAt.tendsto.comp hA
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hRows, hInputs] with t hRow hP
    exact div_nonneg (mul_nonneg (hRow i) (hRow j))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hRow k) (hc.le.trans (hP k)))
  · filter_upwards [hRows, hInputs] with t hRow hP
    let s := ∑ k, A t k
    have hS : 0 ≤ s := Finset.sum_nonneg fun k _ => hRow k
    have hI : A t i ≤ s := Finset.single_le_sum (fun k _ => hRow k) (Finset.mem_univ i)
    have hJ : A t j ≤ s := Finset.single_le_sum (fun k _ => hRow k) (Finset.mem_univ j)
    have hDen : c * s ≤ ∑ k, A t k * p t k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        simpa only [mul_comm c] using mul_le_mul_of_nonneg_left (hP k) (hRow k)
    by_cases hzero : s = 0
    · have hi0 : A t i = 0 := le_antisymm (hI.trans_eq hzero) (hRow i)
      change A t i * A t j / (∑ k, A t k * p t k) ≤ s / c
      simp [hi0, hzero]
    · have hs : 0 < s := lt_of_le_of_ne hS (Ne.symm hzero)
      have hPos := mul_pos hc hs
      have hdPos := hPos.trans_le hDen
      calc
        _ ≤ (s * s) / (c * s) := div_le_div₀ (by positivity) (mul_le_mul hI hJ (hRow j) hS) hPos hDen
        _ = _ := by
          change (s * s) / (c * s) = s / c
          field_simp [hc.ne', hzero]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hessian_rank1_operator_norm_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_alpha_half_deriv_pos,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.marton_prod_of_local_phi_upper,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.marton_self_prod_eq_two_mul,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.compact_strict_gap_persists,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.compact_unique_minimizer_localizes,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.weighted_minimum_strict_of_nonstationary_scheme,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concave_tilt_slopes_at_max,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concaveEnv_tilt_sup_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.entropy_hessian_row_tendsto_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
