import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.InterBounds
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallerRankProp
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallL

/-!
# Section VI (Part 3): Proofs of Main Theorems 1–3

Formalizes the three main theorems of the manuscript:
- **Theorem 1 (`thm:poisson`)**: Exponentially accurate uniform Poisson law
  `|listDecodableProb U m p L k - exp(-lambdaParam U m p L k)| ≤ C * exp(-c * m)`
  uniformly for all `0 ≤ k ≤ d m`, together with `W_m = Θ(q^{m H} m^{-a})` and median
  dimension `k_med = K + O(1)`, for both (1) `L ≥ L_0(q, U, p)` and (2) binary scalar
  `L = 2` (`p ∈ (0, 1/4)`) and `L = 3` (`p ∈ (0, 5/16)`).
- **Theorem 2 (`thm:existence`)**: Existence beyond the random median: for all sufficiently
  large `m`, there exists a `(p, L)`-list-decodable linear subcode `C ≤ U^m` of dimension
  `k ≥ m (d - H/L) + ((a + 1)/L) log_q m - O(1)` (yielding `Ω(n^{1/L})` cardinality gain),
  plus the explicit binary special cases `L = 2` (`3/4 → 5/4`) and `L = 3` (`1/6 → 1/2`).
- **Theorem 3 (`thm:rate`)**:
  1. `H = (L + 1) F + O(e^{-c₃ L})`, and at dimension `⌊((d - F)/b - ε) b m⌋` a uniform
     random linear subcode of `U^m` has worst-case list size in `[L_- + 1, L_+] = F/(b ε) + O(1)`
     with probability `1 - e^{-Ω(m)}`.
  2. For scalar `q`-ary linear codes (`U = ⊤ ≤ Fin 1 → 𝔽`), `F = h_q(p)`,
     `1 - H/L > 1 - (1 + 1/L) h_q(p)`, and `Δ_L(p) = (1 + 1/L) h_q(p) - H/L = O(e^{-c' L} / L)`.
-/

open scoped BigOperators Classical
open Finset Module

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section MainTheorems

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteMT {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

local instance instFiniteRandLinMapMT {b k m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} :
    Finite (RandLinMap U k m) :=
  Finite.of_injective (fun G : RandLinMap U k m => (G : (Fin k → 𝔽) → (Fin m → U)))
    DFunLike.coe_injective

/-! ### Elementary Probability and Subspace Coupling Helpers -/

/-- Non-injectivity probability of a uniform linear map `G : 𝔽^k →ₗ U^m` is at most `q^k / q^{d m}`. -/
lemma noninj_prob_le {b k m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) :
    (∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0) ≤
      ((Fintype.card 𝔽 : ℝ) ^ k) / ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 U * m)) := by
  -- `¬ Function.Injective G ↔ ∃ x ≠ 0, G x = 0`
  have hiff : ∀ G : RandLinMap U k m, ¬ Function.Injective G ↔ ∃ x : Fin k → 𝔽, x ≠ 0 ∧ G x = 0 := by
    intro G; rw [injective_iff_map_eq_zero]; push Not
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩
  have hunion : (∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0) ≤
      ∑ x ∈ (univ : Finset (Fin k → 𝔽)).filter (fun x => x ≠ 0),
        ∑ G : RandLinMap U k m, if G x = 0 then unifRandLinMap U k m G else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro G _
    have hnn : 0 ≤ unifRandLinMap U k m G := (unifRandLinMap_isProbDist U k m).1 G
    by_cases hni : ¬ Function.Injective G
    · rw [if_pos hni]
      rcases (hiff G).mp hni with ⟨x₀, hx₀_ne, hx₀_zero⟩
      calc unifRandLinMap U k m G
          = if G x₀ = 0 then unifRandLinMap U k m G else 0 := (if_pos hx₀_zero).symm
        _ ≤ ∑ x ∈ (univ : Finset (Fin k → 𝔽)).filter (fun x => x ≠ 0),
              if G x = 0 then unifRandLinMap U k m G else 0 :=
            Finset.single_le_sum (fun _ _ => ite_nonneg hnn le_rfl)
              (mem_filter.mpr ⟨mem_univ x₀, hx₀_ne⟩)
    · rw [if_neg hni]
      exact Finset.sum_nonneg fun _ _ => ite_nonneg hnn le_rfl
  have hsingle : ∀ x : Fin k → 𝔽, x ≠ 0 →
      (∑ G : RandLinMap U k m, if G x = 0 then unifRandLinMap U k m G else 0) =
        1 / ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 U * m)) := by
    intro x hx
    have hli : LinearIndependent 𝔽 (fun _ : Fin 1 => x) :=
      Fintype.linearIndependent_iff.mpr fun c hc i => by
        fin_cases i
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_zero] at hc
        exact hc.resolve_right hx
    have h := unif_eval_linIndep U (fun _ : Fin 1 => x) hli (fun y : Fin 1 → Fin m → U => y 0 = 0)
    have hcard : ∀ s : Finset (Fin 1 → Fin m → U), (∀ y, y ∈ s ↔ y 0 = 0) → s.card = 1 := by
      intro s hs
      have heq : s = {0} := by
        ext y; simp only [hs, mem_singleton]
        exact ⟨fun hy => funext fun i => by fin_cases i; exact hy, fun hy => by rw [hy]; rfl⟩
      rw [heq, Finset.card_singleton]
    have h1 : (∑ G : RandLinMap U k m, if G x = 0 then unifRandLinMap U k m G else 0) =
        ((univ.filter fun y : Fin 1 → Fin m → U => y 0 = 0).card : ℝ) /
          ((Fintype.card (Fin m → U) : ℝ) ^ 1) := by
      refine (Finset.sum_congr rfl fun G _ => if_congr Iff.rfl rfl rfl).trans ?_
      convert h
    rw [h1, hcard _ (fun y => by simp), Nat.cast_one, pow_one, card_block_U]
  calc (∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0)
      ≤ ∑ x ∈ (univ : Finset (Fin k → 𝔽)).filter (fun x => x ≠ 0),
          (1 / ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 U * m))) :=
        hunion.trans (Finset.sum_le_sum fun x hx => (hsingle x (mem_filter.mp hx).2).le)
    _ = (((univ : Finset (Fin k → 𝔽)).filter (fun x => x ≠ 0)).card : ℝ) /
          ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 U * m)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((Fintype.card 𝔽 : ℝ) ^ k) / ((Fintype.card 𝔽 : ℝ) ^ (Module.finrank 𝔽 U * m)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hle : ((univ : Finset (Fin k → 𝔽)).filter (fun x => x ≠ 0)).card ≤ Fintype.card (Fin k → 𝔽) :=
          Finset.card_le_univ _
        have hcard : (Fintype.card (Fin k → 𝔽) : ℝ) = (Fintype.card 𝔽 : ℝ) ^ k := by
          simp [Fintype.card_fun, Fintype.card_fin]
        rw [← hcard]; exact_mod_cast hle

/-- Every `k`-subspace `C ≤ U^m` is the range of the EXACT same number `|GL_k(𝔽)|` of
injective linear maps `G : 𝔽^k →ₗ U^m`. -/
lemma card_inj_maps_with_range {b k m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {C : Submodule 𝔽 (Fin m → U)} (hC : Module.finrank 𝔽 C = k) :
    (univ.filter fun G : RandLinMap U k m => Function.Injective G ∧ LinearMap.range G = C).card =
      Fintype.card (Matrix.GeneralLinearGroup (Fin k) 𝔽) := by
  haveI : Module.Free 𝔽 C := Module.Free.of_divisionRing 𝔽 C
  let bC : Basis (Fin k) 𝔽 C := Module.finBasisOfFinrankEq 𝔽 C hC
  let e_std : (Fin k → 𝔽) ≃ₗ[𝔽] C := bC.equivFun.symm
  -- Bijection `GL_k(𝔽) ≃ {G : Injective G ∧ range G = C}` via `A ↦ C.subtype ∘ e_std ∘ A`
  let mkG : Matrix.GeneralLinearGroup (Fin k) 𝔽 → RandLinMap U k m := fun A =>
    C.subtype.comp (e_std.toLinearMap.comp (Matrix.toLin' A.1))
  symm
  refine Finset.card_nbij mkG ?_ ?_ ?_
  · intro A _
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    have hA_bij : Function.Bijective (Matrix.toLin' A.1) := by
      let eqvA : (Fin k → 𝔽) ≃ₗ[𝔽] (Fin k → 𝔽) :=
        LinearEquiv.ofLinearMap (Matrix.toLin' A.1) (Matrix.toLin' (A⁻¹).1)
          (by rw [← Matrix.toLin'_mul, show A.1 * (A⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel A), Matrix.toLin'_one])
          (by rw [← Matrix.toLin'_mul, show (A⁻¹).1 * A.1 = 1 from congr_arg Units.val (inv_mul_cancel A), Matrix.toLin'_one])
      exact eqvA.bijective
    refine ⟨(Subtype.val_injective.comp (e_std.injective.comp hA_bij.1)), ?_⟩
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hA_bij.2,
      Submodule.map_top, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  · intro A₁ _ A₂ _ h
    apply Units.ext
    have h1 : Matrix.toLin' A₁.1 = Matrix.toLin' A₂.1 := by
      apply LinearMap.ext; intro v
      have hv := congr_arg (fun f : RandLinMap U k m => f v) h
      exact e_std.injective (Subtype.val_injective hv)
    exact Matrix.toLin'.injective h1
  · intro G hG
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hG
    rcases hG with ⟨hG_inj, hG_rng⟩
    let G_to_C : (Fin k → 𝔽) ≃ₗ[𝔽] C :=
      (LinearEquiv.ofInjective G hG_inj).trans (LinearEquiv.ofEq _ _ hG_rng)
    let f : (Fin k → 𝔽) ≃ₗ[𝔽] (Fin k → 𝔽) := G_to_C.trans e_std.symm
    let A_mat : Matrix (Fin k) (Fin k) 𝔽 := LinearMap.toMatrix' f.toLinearMap
    let A_inv : Matrix (Fin k) (Fin k) 𝔽 := LinearMap.toMatrix' f.symm.toLinearMap
    have h1 : A_mat * A_inv = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have h2 : A_inv * A_mat = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    let A : Matrix.GeneralLinearGroup (Fin k) 𝔽 := ⟨A_mat, A_inv, h1, h2⟩
    refine ⟨A, mem_univ A, ?_⟩
    apply LinearMap.ext; intro v
    change (e_std (Matrix.toLin' A_mat v) : Fin m → U) = G v
    rw [Matrix.toLin'_toMatrix']
    change (e_std (f v) : Fin m → U) = G v
    have hf : e_std (f v) = G_to_C v := e_std.apply_symm_apply (G_to_C v)
    rw [hf]; rfl

/-- Coupling between uniform `k`-subspace `C` and uniform linear map `G`:
`|Pr_C[Φ C] - Pr_G[Inj G ∧ Φ (range G)]| ≤ Pr_G[¬ Inj G]`. -/
lemma uniform_subspace_vs_randLinMap {b k m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hk : k ≤ Module.finrank 𝔽 U * m) (Φ : Submodule 𝔽 (Fin m → U) → Prop) :
    let pC : ℝ := (((kSubspaces U m k).filter Φ).card : ℝ) / ((kSubspaces U m k).card : ℝ)
    let pG : ℝ := ∑ G : RandLinMap U k m,
      if Function.Injective G ∧ Φ (LinearMap.range G) then unifRandLinMap U k m G else 0
    let pNI : ℝ := ∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0
    |pC - pG| ≤ pNI ∧ pG ≤ pC := by
  intro pC pG pNI
  have hgl_pos : 0 < Fintype.card (Matrix.GeneralLinearGroup (Fin k) 𝔽) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hks_pos : 0 < (kSubspaces U m k).card := by
    -- Existence of a `k`-subspace of `Fin m → U` (which has finrank `d * m ≥ k`)
    have hfr : Module.finrank 𝔽 (Fin m → U) = Module.finrank 𝔽 U * m := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    let bU := Module.finBasis 𝔽 (Fin m → U)
    let S : Submodule 𝔽 (Fin m → U) :=
      Submodule.span 𝔽 (Set.range fun i : Fin k => bU ⟨i.val, by rw [hfr]; omega⟩)
    have hli : LinearIndependent 𝔽 (fun i : Fin k => bU ⟨i.val, by rw [hfr]; omega⟩) :=
      bU.linearIndependent.comp (fun i : Fin k => ⟨i.val, by rw [hfr]; omega⟩)
        (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
    have hS : Module.finrank 𝔽 S = k := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, hS⟩⟩
  -- Count injective `G` with `Φ (range G)` = `|GL_k| * |(kSubspaces U m k).filter Φ|`
  have hcount_Φ : (univ.filter fun G : RandLinMap U k m => Function.Injective G ∧ Φ (LinearMap.range G)).card =
      ((kSubspaces U m k).filter Φ).card * Fintype.card (Matrix.GeneralLinearGroup (Fin k) 𝔽) := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := LinearMap.range)
      (s := univ.filter fun G : RandLinMap U k m => Function.Injective G ∧ Φ (LinearMap.range G))
      (t := (kSubspaces U m k).filter Φ)
      (fun G hG => by
        rcases (mem_filter.mp hG).2 with ⟨hinj, hΦ⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hΦ⟩
        rw [(LinearEquiv.ofInjective G hinj).finrank_eq.symm, Module.finrank_fin_fun 𝔽])
    rw [h1]
    have h2 : ∀ C ∈ (kSubspaces U m k).filter Φ,
        ((univ.filter fun G : RandLinMap U k m => Function.Injective G ∧ Φ (LinearMap.range G)).filter
          fun G => LinearMap.range G = C).card = Fintype.card (Matrix.GeneralLinearGroup (Fin k) 𝔽) := by
      intro C hC
      have hCdim : Module.finrank 𝔽 C = k := (mem_filter.mp (mem_filter.mp hC).1).2
      have hCΦ : Φ C := (mem_filter.mp hC).2
      rw [← card_inj_maps_with_range U hCdim]
      congr 1; ext G; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hCΦ⟩, h.2⟩⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  -- Count all injective `G` = `|GL_k| * |(kSubspaces U m k)|`
  have hcount_all : (univ.filter fun G : RandLinMap U k m => Function.Injective G).card =
      (kSubspaces U m k).card * Fintype.card (Matrix.GeneralLinearGroup (Fin k) 𝔽) := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := LinearMap.range)
      (s := univ.filter fun G : RandLinMap U k m => Function.Injective G)
      (t := kSubspaces U m k)
      (fun G hG => mem_filter.mpr ⟨mem_univ _, by
        rw [(LinearEquiv.ofInjective G (mem_filter.mp hG).2).finrank_eq.symm, Module.finrank_fin_fun 𝔽]⟩)
    rw [h1]
    have h2 : ∀ C ∈ kSubspaces U m k,
        ((univ.filter fun G : RandLinMap U k m => Function.Injective G).filter
          fun G => LinearMap.range G = C).card = Fintype.card (Matrix.GeneralLinearGroup (Fin k) 𝔽) := by
      intro C hC
      rw [← card_inj_maps_with_range U (mem_filter.mp hC).2]
      congr 1; ext G; simp [mem_filter]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  -- Hence `pG = (1 - pNI) * pC`, so `|pC - pG| = pNI * pC ≤ pNI`!
  have htot_pos : (0 : ℝ) < Fintype.card (RandLinMap U k m) := by
    have : 0 < Fintype.card (RandLinMap U k m) := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  have hpNI_eq : 1 - pNI = ((univ.filter fun G : RandLinMap U k m => Function.Injective G).card : ℝ) /
      (Fintype.card (RandLinMap U k m) : ℝ) := by
    dsimp only [pNI, unifRandLinMap]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (RandLinMap U k m)))
      (p := fun G : RandLinMap U k m => Function.Injective G)
    have hcast : ((univ.filter fun G : RandLinMap U k m => Function.Injective G).card : ℝ) +
        ((univ.filter fun G : RandLinMap U k m => ¬ Function.Injective G).card : ℝ) =
        (Fintype.card (RandLinMap U k m) : ℝ) := by exact_mod_cast hsplit
    field_simp [htot_pos.ne']; linarith
  have hpG_eq : pG = (1 - pNI) * pC := by
    dsimp only [pG, pC, unifRandLinMap]
    rw [hpNI_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      hcount_Φ, hcount_all, Nat.cast_mul, Nat.cast_mul]
    have hks_ne : ((kSubspaces U m k).card : ℝ) ≠ 0 := by positivity
    field_simp [htot_pos.ne', hks_ne]
  have hpC_nn : 0 ≤ pC := by dsimp only [pC]; positivity
  have hpC_le1 : pC ≤ 1 := by
    dsimp only [pC]
    rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hpNI_nn : 0 ≤ pNI :=
    Finset.sum_nonneg fun G _ => ite_nonneg ((unifRandLinMap_isProbDist U k m).1 G) le_rfl
  rw [hpG_eq, show pC - (1 - pNI) * pC = pNI * pC by ring, abs_of_nonneg (mul_nonneg hpNI_nn hpC_nn)]
  exact ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 800000 in
/-- Monotonicity of `listDecodableProb U m p L k` in `k`: for `k₁ ≤ k₂ ≤ d m`,
`listDecodableProb U m p L k₂ ≤ listDecodableProb U m p L k₁`. -/
lemma listDecodableProb_antitone {b m L k₁ k₂ : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (p : ℝ) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ Module.finrank 𝔽 U * m) :
    listDecodableProb U m p L k₂ ≤ listDecodableProb U m p L k₁ := by
  -- Use flag double-counting on `(C₁, C₂) ∈ kSubspaces k₁ × kSubspaces k₂` with `C₁ ≤ C₂`!
  -- Every `C₂ ∈ kSubspaces k₂` contains `N_dn = |(kSubspaces of 𝔽^{k₂} of dim k₁)|` subspaces `C₁`,
  -- and every `C₁ ∈ kSubspaces k₁` is contained in `N_up = |((k₂ - k₁)-subspaces of 𝔽^{d m - k₁})|` subspaces `C₂`!
  have hfrV : Module.finrank 𝔽 (Fin m → U) = Module.finrank 𝔽 U * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  let N_dn : ℕ := (rSubspaces 𝔽 k₂ k₁).card
  let N_up : ℕ := (rSubspaces 𝔽 (Module.finrank 𝔽 U * m - k₁) (k₂ - k₁)).card
  have hdn : ∀ C₂ ∈ kSubspaces U m k₂,
      ((kSubspaces U m k₁).filter fun C₁ => C₁ ≤ C₂).card = N_dn := by
    intro C₂ hC₂
    have hC₂_dim : Module.finrank 𝔽 C₂ = k₂ := (mem_filter.mp hC₂).2
    haveI : Module.Free 𝔽 C₂ := Module.Free.of_divisionRing 𝔽 C₂
    let eC₂ : C₂ ≃ₗ[𝔽] (Fin k₂ → 𝔽) := (Module.finBasisOfFinrankEq 𝔽 C₂ hC₂_dim).equivFun
    refine Finset.card_nbij (fun C₁ => (C₁.comap C₂.subtype).map eC₂.toLinearMap) ?_ ?_ ?_
    · intro C₁ hC₁
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, rSubspaces] at hC₁ ⊢
      have hmap : (C₁.comap C₂.subtype).map C₂.subtype = C₁ := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hC₁.2]
      have hdim1 : Module.finrank 𝔽 ↥(C₁.comap C₂.subtype) = k₁ := by
        have h2 := (LinearEquiv.ofInjective (C₂.subtype.domRestrict (C₁.comap C₂.subtype)) (by
          intro a b h; exact Subtype.ext (Subtype.ext h))).finrank_eq
        rw [LinearMap.range_domRestrict, hmap] at h2
        rw [h2, (mem_filter.mp hC₁.1).2]
      rw [(eC₂.submoduleMap _).finrank_eq.symm, hdim1]
    · intro C₁ hC₁ C₁' hC₁' h
      have h1 : C₁.comap C₂.subtype = C₁'.comap C₂.subtype := by
        have h2 := congr_arg (fun W : Submodule 𝔽 (Fin k₂ → 𝔽) => W.map eC₂.symm.toLinearMap) h
        ext x
        have hx := SetLike.ext_iff.mp h2 x
        simpa [Submodule.mem_map] using hx
      have hle1 : C₁ ≤ C₂ := (mem_filter.mp hC₁).2
      have hle2 : C₁' ≤ C₂ := (mem_filter.mp hC₁').2
      have hm1 : (C₁.comap C₂.subtype).map C₂.subtype = C₁ := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle1]
      have hm2 : (C₁'.comap C₂.subtype).map C₂.subtype = C₁' := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle2]
      rw [← hm1, ← hm2, h1]
    · intro W hW
      simp only [Finset.mem_coe, rSubspaces, mem_filter, mem_univ, true_and] at hW
      let C₁ : Submodule 𝔽 (Fin m → U) := (W.map eC₂.symm.toLinearMap).map C₂.subtype
      have hC₁_le : C₁ ≤ C₂ := by
        intro x hx; rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      have hC₁_dim : Module.finrank 𝔽 C₁ = k₁ := by
        have h1 : Module.finrank 𝔽 ↥(W.map eC₂.symm.toLinearMap) = k₁ := by
          rw [(eC₂.symm.submoduleMap W).finrank_eq.symm, hW]
        rw [← h1]
        have hrg : LinearMap.range (C₂.subtype.domRestrict (W.map eC₂.symm.toLinearMap)) = C₁ :=
          LinearMap.range_domRestrict _ _
        rw [← hrg]
        exact (LinearEquiv.ofInjective (C₂.subtype.domRestrict (W.map eC₂.symm.toLinearMap)) (by
          intro a b h; exact Subtype.ext (Subtype.ext h))).finrank_eq.symm
      refine ⟨C₁, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hC₁_dim⟩, hC₁_le⟩, ?_⟩
      have hcomap : C₁.comap C₂.subtype = W.map eC₂.symm.toLinearMap := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map, C₁]
        constructor
        · rintro ⟨⟨y, hy⟩, hyW, hxy⟩
          have hsub : (⟨y, hy⟩ : C₂) = ⟨x, hx⟩ := Subtype.ext hxy
          exact hsub ▸ hyW
        · intro hxW; exact ⟨⟨x, hx⟩, hxW, rfl⟩
      change (C₁.comap C₂.subtype).map eC₂.toLinearMap = W
      rw [hcomap]
      ext x; simp [Submodule.mem_map]
  have hup : ∀ C₁ ∈ kSubspaces U m k₁,
      ((kSubspaces U m k₂).filter fun C₂ => C₁ ≤ C₂).card = N_up := by
    intro C₁ hC₁
    have hC₁_dim : Module.finrank 𝔽 C₁ = k₁ := (mem_filter.mp hC₁).2
    have hquot_dim : Module.finrank 𝔽 ((Fin m → U) ⧸ C₁) = Module.finrank 𝔽 U * m - k₁ := by
      have h1 := Submodule.finrank_quotient_add_finrank C₁
      rw [hfrV, hC₁_dim] at h1; omega
    haveI : Module.Free 𝔽 ((Fin m → U) ⧸ C₁) := Module.Free.of_divisionRing 𝔽 _
    let eQ : ((Fin m → U) ⧸ C₁) ≃ₗ[𝔽] (Fin (Module.finrank 𝔽 U * m - k₁) → 𝔽) :=
      (Module.finBasisOfFinrankEq 𝔽 ((Fin m → U) ⧸ C₁) hquot_dim).equivFun
    refine Finset.card_nbij (fun C₂ => (C₂.map (Submodule.mkQ C₁)).map eQ.toLinearMap) ?_ ?_ ?_
    · intro C₂ hC₂
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, rSubspaces] at hC₂ ⊢
      rw [(eQ.submoduleMap _).finrank_eq.symm]
      have hC₂_dim : Module.finrank 𝔽 C₂ = k₂ := (mem_filter.mp hC₂.1).2
      have hcard_map : Fintype.card ↥(C₂.map (Submodule.mkQ C₁)) * Fintype.card ↥C₁ = Fintype.card ↥C₂ := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun x : C₂ => (⟨Submodule.mkQ C₁ x.1, Submodule.mem_map_of_mem x.2⟩ : ↥(C₂.map (Submodule.mkQ C₁))))
          (s := (univ : Finset C₂))
          (t := (univ : Finset ↥(C₂.map (Submodule.mkQ C₁))))
          (fun _ _ => mem_univ _)
        have hfib_eq : ∀ q : ↥(C₂.map (Submodule.mkQ C₁)),
            ((univ : Finset C₂).filter fun x =>
              (⟨Submodule.mkQ C₁ x.1, Submodule.mem_map_of_mem x.2⟩ : ↥(C₂.map (Submodule.mkQ C₁))) = q).card =
            Fintype.card ↥C₁ := by
          intro ⟨q, hq⟩
          rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun x hx => (⟨x.1 - y, (Submodule.Quotient.eq C₁).mp (congr_arg Subtype.val (mem_filter.mp hx).2)⟩ : C₁))
            (fun _ _ => mem_univ _)
            (fun x₁ _ x₂ _ h => Subtype.ext (sub_left_inj.mp (congr_arg Subtype.val h)))
            (fun z _ => ⟨⟨y + z.1, C₂.add_mem hy (hC₂.2 z.2)⟩, mem_filter.mpr ⟨mem_univ _, by
              apply Subtype.ext; simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C₁).mpr z.2, add_zero]⟩,
              Subtype.ext (by dsimp only; abel)⟩)
        have hsum : (univ : Finset C₂).card = Fintype.card ↥(C₂.map (Submodule.mkQ C₁)) * Fintype.card ↥C₁ := by
          rw [hfib, Finset.sum_congr rfl (fun q _ => hfib_eq q), Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [Finset.card_univ] at hsum; exact hsum.symm
      have hq_pow : Fintype.card 𝔽 ^ (Module.finrank 𝔽 ↥(C₂.map (Submodule.mkQ C₁)) + k₁) = Fintype.card 𝔽 ^ k₂ := by
        rw [pow_add, ← hC₁_dim, ← hC₂_dim]
        have hc1 : Fintype.card ↥C₁ = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥C₁ := Module.card_eq_pow_finrank (K := 𝔽) (V := ↥C₁)
        have hc2 : Fintype.card ↥C₂ = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥C₂ := Module.card_eq_pow_finrank (K := 𝔽) (V := ↥C₂)
        have hcm : Fintype.card ↥(C₂.map (Submodule.mkQ C₁)) = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥(C₂.map (Submodule.mkQ C₁)) :=
          Module.card_eq_pow_finrank (K := 𝔽) (V := ↥(C₂.map (Submodule.mkQ C₁)))
        rw [← hcm, ← hc1, ← hc2]; exact hcard_map
      have hq_gt1 : 1 < Fintype.card 𝔽 := by have := card_field_ge_two (𝔽 := 𝔽); omega
      have hsum_dim := Nat.pow_right_injective hq_gt1 hq_pow
      omega
    · intro C₂ hC₂ C₂' hC₂' h
      have h1 : C₂.map (Submodule.mkQ C₁) = C₂'.map (Submodule.mkQ C₁) := by
        have h2 := congr_arg (fun W : Submodule 𝔽 _ => W.map eQ.symm.toLinearMap) h
        ext x
        have hx := SetLike.ext_iff.mp h2 x
        simpa [Submodule.mem_map] using hx
      have hle1 : C₁ ≤ C₂ := (mem_filter.mp hC₂).2
      have hle2 : C₁ ≤ C₂' := (mem_filter.mp hC₂').2
      ext x
      have hx : Submodule.mkQ C₁ x ∈ C₂.map (Submodule.mkQ C₁) ↔ x ∈ C₂ := by
        simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.eq]
        constructor
        · rintro ⟨y, hy, hsub⟩
          have : x = y - (y - x) := by abel
          rw [this]; exact C₂.sub_mem hy (hle1 hsub)
        · intro hx; exact ⟨x, hx, by simp⟩
      have hx' : Submodule.mkQ C₁ x ∈ C₂'.map (Submodule.mkQ C₁) ↔ x ∈ C₂' := by
        simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.eq]
        constructor
        · rintro ⟨y, hy, hsub⟩
          have : x = y - (y - x) := by abel
          rw [this]; exact C₂'.sub_mem hy (hle2 hsub)
        · intro hx; exact ⟨x, hx, by simp⟩
      rw [← hx, ← hx', h1]
    · intro W hW
      simp only [Finset.mem_coe, rSubspaces, mem_filter, mem_univ, true_and] at hW
      let C₂ : Submodule 𝔽 (Fin m → U) := (W.map eQ.symm.toLinearMap).comap (Submodule.mkQ C₁)
      have hC₁_le : C₁ ≤ C₂ := by
        intro x hx
        change Submodule.mkQ C₁ x ∈ W.map eQ.symm.toLinearMap
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C₁).mpr hx]
        exact Submodule.zero_mem _
      have hmap : C₂.map (Submodule.mkQ C₁) = W.map eQ.symm.toLinearMap :=
        Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
      have hC₂_dim : Module.finrank 𝔽 C₂ = k₂ := by
        have hcard_map : Fintype.card ↥(C₂.map (Submodule.mkQ C₁)) * Fintype.card ↥C₁ = Fintype.card ↥C₂ := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := fun x : C₂ => (⟨Submodule.mkQ C₁ x.1, Submodule.mem_map_of_mem x.2⟩ : ↥(C₂.map (Submodule.mkQ C₁))))
            (s := (univ : Finset C₂))
            (t := (univ : Finset ↥(C₂.map (Submodule.mkQ C₁))))
            (fun _ _ => mem_univ _)
          have hfib_eq : ∀ q : ↥(C₂.map (Submodule.mkQ C₁)),
              ((univ : Finset C₂).filter fun x =>
                (⟨Submodule.mkQ C₁ x.1, Submodule.mem_map_of_mem x.2⟩ : ↥(C₂.map (Submodule.mkQ C₁))) = q).card =
              Fintype.card ↥C₁ := by
            intro ⟨q, hq⟩
            rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
            rw [← Finset.card_univ]
            refine Finset.card_bij
              (fun x hx => (⟨x.1 - y, (Submodule.Quotient.eq C₁).mp (congr_arg Subtype.val (mem_filter.mp hx).2)⟩ : C₁))
              (fun _ _ => mem_univ _)
              (fun x₁ _ x₂ _ h => Subtype.ext (sub_left_inj.mp (congr_arg Subtype.val h)))
              (fun z _ => ⟨⟨y + z.1, C₂.add_mem hy (hC₁_le z.2)⟩, mem_filter.mpr ⟨mem_univ _, by
                apply Subtype.ext; simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C₁).mpr z.2, add_zero]⟩,
                Subtype.ext (by dsimp only; abel)⟩)
          have hsum : (univ : Finset C₂).card = Fintype.card ↥(C₂.map (Submodule.mkQ C₁)) * Fintype.card ↥C₁ := by
            rw [hfib, Finset.sum_congr rfl (fun q _ => hfib_eq q), Finset.sum_const, Finset.card_univ, smul_eq_mul]
          rw [Finset.card_univ] at hsum; exact hsum.symm
        have hq_pow : Fintype.card 𝔽 ^ (Module.finrank 𝔽 ↥(C₂.map (Submodule.mkQ C₁)) + k₁) = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥C₂ := by
          rw [pow_add, ← hC₁_dim]
          have hc1 : Fintype.card ↥C₁ = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥C₁ := Module.card_eq_pow_finrank (K := 𝔽) (V := ↥C₁)
          have hc2 : Fintype.card ↥C₂ = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥C₂ := Module.card_eq_pow_finrank (K := 𝔽) (V := ↥C₂)
          have hcm : Fintype.card ↥(C₂.map (Submodule.mkQ C₁)) = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥(C₂.map (Submodule.mkQ C₁)) :=
            Module.card_eq_pow_finrank (K := 𝔽) (V := ↥(C₂.map (Submodule.mkQ C₁)))
          rw [← hcm, ← hc1, ← hc2]; exact hcard_map
        have hq_gt1 : 1 < Fintype.card 𝔽 := by have := card_field_ge_two (𝔽 := 𝔽); omega
        have hsum_dim := Nat.pow_right_injective hq_gt1 hq_pow
        rw [hmap, (eQ.symm.submoduleMap W).finrank_eq.symm, hW] at hsum_dim
        omega
      refine ⟨C₂, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hC₂_dim⟩, hC₁_le⟩, ?_⟩
      change (C₂.map (Submodule.mkQ C₁)).map eQ.toLinearMap = W
      rw [hmap]
      ext x; simp [Submodule.mem_map]
  -- Double-count all flags `(C₁, C₂)`: `|kSubspaces k₂| * N_dn = |kSubspaces k₁| * N_up`
  have hflags_all : (kSubspaces U m k₂).card * N_dn = (kSubspaces U m k₁).card * N_up := by
    have hL : (kSubspaces U m k₂).card * N_dn =
        ∑ C₂ ∈ kSubspaces U m k₂, ((kSubspaces U m k₁).filter fun C₁ => C₁ ≤ C₂).card := by
      rw [Finset.sum_congr rfl hdn, Finset.sum_const, smul_eq_mul]
    have hR : (kSubspaces U m k₁).card * N_up =
        ∑ C₁ ∈ kSubspaces U m k₁, ((kSubspaces U m k₂).filter fun C₂ => C₁ ≤ C₂).card := by
      rw [Finset.sum_congr rfl hup, Finset.sum_const, smul_eq_mul]
    rw [hL, hR]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  -- Double-count flags with `C₂` list-decodable (which implies `C₁` is list-decodable!)
  have hmono_ld : ∀ {C₁ C₂ : Submodule 𝔽 (Fin m → U)}, C₁ ≤ C₂ →
      IsSubcodeListDecodable C₂ p L → IsSubcodeListDecodable C₁ p L := by
    intro C₁ C₂ hle hld y
    have h1 := hld y
    have hmap_le : C₁.map (embedBlock U) ≤ C₂.map (embedBlock U) := Submodule.map_mono hle
    refine (Finset.card_le_card_of_injOn
      (fun c : C₁.map (embedBlock U) => (⟨c.1, hmap_le c.2⟩ : C₂.map (embedBlock U)))
      (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
      (fun c₁ _ c₂ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))).trans h1
  have hflags_ld : ((kSubspaces U m k₂).filter fun C => IsSubcodeListDecodable C p L).card * N_dn ≤
      ((kSubspaces U m k₁).filter fun C => IsSubcodeListDecodable C p L).card * N_up := by
    calc ((kSubspaces U m k₂).filter fun C => IsSubcodeListDecodable C p L).card * N_dn
        = ∑ C₂ ∈ (kSubspaces U m k₂).filter (fun C => IsSubcodeListDecodable C p L),
            ((kSubspaces U m k₁).filter fun C₁ => C₁ ≤ C₂).card := by
          rw [Finset.sum_congr rfl (fun C₂ hC₂ => hdn C₂ (mem_filter.mp hC₂).1), Finset.sum_const, smul_eq_mul]
      _ = ∑ C₂ ∈ (kSubspaces U m k₂).filter (fun C => IsSubcodeListDecodable C p L),
            ∑ C₁ ∈ kSubspaces U m k₁, if C₁ ≤ C₂ then 1 else 0 := by
          apply Finset.sum_congr rfl; intro C₂ _; rw [Finset.card_filter]
      _ = ∑ C₁ ∈ kSubspaces U m k₁,
            ∑ C₂ ∈ (kSubspaces U m k₂).filter (fun C => IsSubcodeListDecodable C p L), if C₁ ≤ C₂ then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ C₁ ∈ (kSubspaces U m k₁).filter (fun C => IsSubcodeListDecodable C p L),
            ((kSubspaces U m k₂).filter fun C₂ => C₁ ≤ C₂).card := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun C => IsSubcodeListDecodable C p L) (kSubspaces U m k₁))]
          · apply Finset.sum_le_sum; intro C₁ _
            rw [Finset.card_filter]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          · intro C₁ hC₁ hnot
            apply Finset.sum_eq_zero; intro C₂ hC₂
            split_ifs with hle
            · exfalso
              have hld2 := (mem_filter.mp hC₂).2
              exact hnot (mem_filter.mpr ⟨hC₁, hmono_ld hle hld2⟩)
            · rfl
      _ = ((kSubspaces U m k₁).filter (fun C => IsSubcodeListDecodable C p L)).card * N_up := by
          rw [Finset.sum_congr rfl (fun C₁ hC₁ => hup C₁ (mem_filter.mp hC₁).1), Finset.sum_const, smul_eq_mul]
  -- Check `N_dn > 0` and `|(kSubspaces U m k₂)| > 0`
  have hNdn_pos : 0 < N_dn := by
    let b := Pi.basisFun 𝔽 (Fin k₂)
    let S : Submodule 𝔽 (Fin k₂ → 𝔽) :=
      Submodule.span 𝔽 (Set.range fun i : Fin k₁ => b ⟨i.val, by omega⟩)
    have hli : LinearIndependent 𝔽 (fun i : Fin k₁ => b ⟨i.val, by omega⟩) :=
      b.linearIndependent.comp (fun i : Fin k₁ => ⟨i.val, by omega⟩)
        (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
    exact Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩
  have hks1_pos : 0 < (kSubspaces U m k₁).card := by
    let bU := Module.finBasis 𝔽 (Fin m → U)
    let S : Submodule 𝔽 (Fin m → U) :=
      Submodule.span 𝔽 (Set.range fun i : Fin k₁ => bU ⟨i.val, by rw [hfrV]; omega⟩)
    have hli : LinearIndependent 𝔽 (fun i : Fin k₁ => bU ⟨i.val, by rw [hfrV]; omega⟩) :=
      bU.linearIndependent.comp (fun i : Fin k₁ => ⟨i.val, by rw [hfrV]; omega⟩)
        (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
    exact Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩
  have hks2_pos : 0 < (kSubspaces U m k₂).card := by
    let bU := Module.finBasis 𝔽 (Fin m → U)
    let S : Submodule 𝔽 (Fin m → U) :=
      Submodule.span 𝔽 (Set.range fun i : Fin k₂ => bU ⟨i.val, by rw [hfrV]; omega⟩)
    have hli : LinearIndependent 𝔽 (fun i : Fin k₂ => bU ⟨i.val, by rw [hfrV]; omega⟩) :=
      bU.linearIndependent.comp (fun i : Fin k₂ => ⟨i.val, by rw [hfrV]; omega⟩)
        (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
    exact Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩
  unfold listDecodableProb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (((kSubspaces U m k₂).filter (fun C => IsSubcodeListDecodable C p L)).card : ℝ) * (N_dn : ℝ) *
      ((kSubspaces U m k₁).card : ℝ) ≤
      (((kSubspaces U m k₁).filter (fun C => IsSubcodeListDecodable C p L)).card : ℝ) * (N_up : ℝ) *
      ((kSubspaces U m k₁).card : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hflags_ld) (Nat.cast_nonneg _)
  have h2 : ((kSubspaces U m k₂).card : ℝ) * (N_dn : ℝ) = ((kSubspaces U m k₁).card : ℝ) * (N_up : ℝ) := by
    exact_mod_cast hflags_all
  have hNdn_pos' : (0 : ℝ) < N_dn := by positivity
  nlinarith

/-! ### Equivalence of List-Decodability Failure on Injective `G` -/

/-- Event that a subspace `C ≤ U^m` contains an atypical full-rank feasible witness. -/
def HasAtypicalFullRank {b m L : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ)
    (Q : QuotD U (L + 1) → ℝ) (δ : ℝ) (C : Submodule 𝔽 (Fin m → U)) : Prop :=
  ∃ X : Fin m → QuotD U (L + 1),
    IsFullRankWitness U m p L X ∧ δ < tvDist (empDist X) Q ∧
    ∀ i : Fin L, (fun row : Fin m => quotDEquiv U L (X row) i) ∈ C

/-- On an injective linear map `G : 𝔽^k →ₗ U^m` with range `C`, failure of `(p, L)`-list-decodability
decomposes into: (i) smaller-rank list, (ii) atypical full-rank witness, or (iii) a typical hit `S ∈ ℳ`. -/
lemma not_listDecodable_iff_inj {b k m L : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ)
    (Q : QuotD U (L + 1) → ℝ) (δ : ℝ)
    {G : RandLinMap U k m} (hG : Function.Injective G) :
    let C := LinearMap.range G
    (¬ IsSubcodeListDecodable C p L →
      HasSmallerRankList (L := L) U p C ∨ HasAtypicalFullRank U p Q δ C ∨
      ∃ S ∈ rSubspaces 𝔽 k L, IsHit U p Q δ G S) ∧
    ((∃ S ∈ rSubspaces 𝔽 k L, IsHit U p Q δ G S) → ¬ IsSubcodeListDecodable C p L) := by
  intro C
  constructor
  · intro hnot
    unfold IsSubcodeListDecodable IsListDecodable at hnot
    push Not at hnot
    rcases hnot with ⟨y, hcard⟩
    -- Extract `L + 1` distinct codewords in `C.map (embedBlock U m) ∩ B(y, R)`
    let S_ball := univ.filter fun c : C.map (embedBlock U) =>
      blockHammingDist c.1 y ≤ Nat.floor (p * (b * m : ℝ))
    have hge : L + 1 ≤ S_ball.card := hcard
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
    let eT : Fin (L + 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
    have hembed_inj : Function.Injective (embedBlock U (m := m)) := by
      intro x₁ x₂ h; funext row; apply Subtype.ext; exact congr_fun h row
    have hex_c : ∀ i : Fin (L + 1), ∃ c : Fin m → U, c ∈ C ∧ embedBlock U c = (eT i).1.1 := by
      intro i
      rcases Submodule.mem_map.mp (eT i).1.2 with ⟨c, hc, hce⟩
      exact ⟨c, hc, hce⟩
    choose c hc_mem hc_eq using hex_c
    have hc_inj : Function.Injective c := by
      intro i j h
      apply eT.injective
      apply Subtype.ext; apply Subtype.ext
      rw [← hc_eq i, ← hc_eq j, h]
    have hc_dist : ∀ i : Fin (L + 1), blockHammingDist (embedBlock U (c i)) y ≤ Nat.floor (p * (b * m : ℝ)) := by
      intro i; rw [hc_eq i]; exact (mem_filter.mp (hT_sub (eT i).2)).2
    -- Form difference tuple `d i = c i.castSucc - c (Fin.last L) ∈ C`
    let d : Fin L → Fin m → U := fun i => c i.castSucc - c (Fin.last L)
    by_cases hli : LinearIndependent 𝔽 d
    · -- Full rank! Build witness `X`
      let X : Fin m → QuotD U (L + 1) := fun row => (quotDEquiv U L).symm (fun i => d i row)
      have hX_feas : IsFeasibleMatrix U m p L X := by
        refine ⟨fun row => y row - (c (Fin.last L) row).1, fun i => ?_⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hrep : (fun row => (canonicalRep U L (X row) j.castSucc).1) =
              fun row => (c j.castSucc row).1 - (c (Fin.last L) row).1 := by
            funext row; simp [canonicalRep, X, Fin.snoc_castSucc, d]
          rw [hrep]
          have hdist : blockHammingDist (fun row => (c j.castSucc row).1 - (c (Fin.last L) row).1)
                (fun row => y row - (c (Fin.last L) row).1) =
              blockHammingDist (embedBlock U (c j.castSucc)) y := by
            unfold blockHammingDist blockHammingWt embedBlock
            apply Finset.sum_congr rfl; intro row _
            congr 1; funext coord; simp
          rw [hdist]; exact hc_dist j.castSucc
        · have hrep : (fun row => (canonicalRep U L (X row) (Fin.last L)).1) = 0 := by
            funext row; simp [canonicalRep, X, Fin.snoc_last]
          rw [hrep]
          have hdist : blockHammingDist (0 : Fin m → Fin b → 𝔽) (fun row => y row - (c (Fin.last L) row).1) =
              blockHammingDist (embedBlock U (c (Fin.last L))) y := by
            unfold blockHammingDist blockHammingWt embedBlock
            apply Finset.sum_congr rfl; intro row _
            unfold hammingWt; congr 1; ext coord
            simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_ne_zero]
            exact ⟨fun h => by intro h0; apply h; rw [sub_eq_zero] at h0 ⊢; exact h0.symm,
                   fun h => by intro h0; apply h; rw [sub_eq_zero] at h0 ⊢; exact h0.symm⟩
          rw [hdist]; exact hc_dist (Fin.last L)
      have hX_full : IsFullRankWitness U m p L X := ⟨hX_feas, by simpa [X] using hli⟩
      by_cases htyp : tvDist (empDist X) Q ≤ δ
      · -- Typical hit! Lift `d i ∈ C = range G` to `v i : Fin k → 𝔽`
        right; right
        have hex_v : ∀ i : Fin L, ∃ v : Fin k → 𝔽, G v = d i := fun i =>
          C.sub_mem (hc_mem i.castSucc) (hc_mem (Fin.last L))
        choose v hv using hex_v
        have hv_li : LinearIndependent 𝔽 v := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          have hGa : ∑ i : Fin L, a i • d i = 0 := by
            calc ∑ i : Fin L, a i • d i = ∑ i : Fin L, a i • G (v i) := by simp_rw [hv]
              _ = G (∑ i : Fin L, a i • v i) := by rw [map_sum]; simp [map_smul]
              _ = 0 := by rw [ha, map_zero]
          exact Fintype.linearIndependent_iff.mp hli a hGa
        let S : Submodule 𝔽 (Fin k → 𝔽) := Submodule.span 𝔽 (Set.range v)
        have hS_dim : Module.finrank 𝔽 S = L := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
        refine ⟨S, mem_filter.mpr ⟨mem_univ S, hS_dim⟩, Basis.span hv_li, ?_⟩
        have himg : basisImgD U G (fun i => ((Basis.span hv_li i : S) : Fin k → 𝔽)) = X := by
          funext row; unfold basisImgD X; congr 1; funext i
          dsimp only
          simp [Basis.span_apply, hv]
        rw [himg]; exact ⟨hX_full, htyp⟩
      · -- Atypical full-rank witness!
        right; left
        refine ⟨X, hX_full, not_le.mp htyp, fun i => ?_⟩
        simpa [X] using C.sub_mem (hc_mem i.castSucc) (hc_mem (Fin.last L))
    · -- Smaller affine rank!
      left
      refine ⟨y, c, hc_inj, hc_mem, hc_dist, ?_⟩
      have hle : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range d)) ≤ L := by
        calc Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range d))
            ≤ (Set.range d).toFinset.card := finrank_span_le_card (Set.range d)
          _ = Fintype.card (Set.range d) := Set.toFinset_card _
          _ ≤ Fintype.card (Fin L) := Fintype.card_range_le d
          _ = L := Fintype.card_fin L
      by_contra hgeL; push Not at hgeL
      have heq : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range d)) = L := le_antisymm hle hgeL
      exact hli (linearIndependent_iff_card_eq_finrank_span.mpr (by
        change Fintype.card (Fin L) = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range d))
        rw [Fintype.card_fin, heq]))
  · -- Reverse direction: any hit `S ∈ ℳ` gives `L + 1` distinct codewords in `C ∩ B(y, R)`
    rintro ⟨S, _, B, ⟨⟨⟨y, hy⟩, hli⟩, _⟩⟩ hld
    let cw : Fin (L + 1) → C.map (embedBlock U) := fun i =>
      ⟨embedBlock U (Fin.snoc (α := fun _ => Fin m → U) (fun j : Fin L => G (B j : Fin k → 𝔽)) 0 i),
       Submodule.mem_map_of_mem (by
         rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
         · rw [Fin.snoc_castSucc]; exact ⟨(B j : Fin k → 𝔽), rfl⟩
         · rw [Fin.snoc_last]; exact C.zero_mem)⟩
    have hcw_inj : Function.Injective cw := by
      intro i₁ i₂ h
      have h1 : Fin.snoc (α := fun _ => Fin m → U) (fun j : Fin L => G (B j : Fin k → 𝔽)) 0 i₁ =
          Fin.snoc (α := fun _ => Fin m → U) (fun j : Fin L => G (B j : Fin k → 𝔽)) 0 i₂ := by
        funext row; apply Subtype.ext; exact congr_fun (congr_arg Subtype.val h) row
      have hli' : LinearIndependent 𝔽 (fun j : Fin L => G (B j : Fin k → 𝔽)) := by
        simpa [basisImgD] using hli
      rcases Fin.eq_castSucc_or_eq_last i₁ with ⟨j₁, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last i₂ with ⟨j₂, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc] at h1
        exact congr_arg Fin.castSucc (hli'.injective h1)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
        exact absurd h1 (hli'.ne_zero j₁)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
        exact absurd h1.symm (hli'.ne_zero j₂)
      · rfl
    have hcw_ball : ∀ i : Fin (L + 1),
        blockHammingDist (cw i).1 y ≤ Nat.floor (p * (b * m : ℝ)) := by
      intro i
      have heq : (cw i).1 = fun row => (canonicalRep U L (basisImgD U G (fun j => (B j : Fin k → 𝔽)) row) i).1 := by
        funext row; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simp [cw, embedBlock, canonicalRep, basisImgD, Fin.snoc_castSucc]
        · simp [cw, embedBlock, canonicalRep, basisImgD, Fin.snoc_last]
      rw [heq]; exact hy i
    have hcard_ge : L + 1 ≤ (univ.filter fun c : C.map (embedBlock U) =>
        blockHammingDist c.1 y ≤ Nat.floor (p * (b * m : ℝ))).card := by
      calc L + 1 = (univ.image cw).card := by rw [Finset.card_image_of_injective _ hcw_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.card_le_card fun x hx => by
            rcases mem_image.mp hx with ⟨i, _, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, hcw_ball i⟩
    have hle := hld y
    omega

/-! ### Elementary Exponential / Product Inequalities for Theorem 1 -/

private lemma one_sub_prod_le {r : ℕ} {f : Fin r → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    1 - ∏ i : Fin r, (1 - f i) ≤ ∑ i : Fin r, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hih := ih (fun i => hf0 i.castSucc) (fun i => hf1 i.castSucc)
    have hprod_le : ∏ i : Fin r, (1 - f i.castSucc) ≤ 1 := by
      have h1 : ∏ i : Fin r, (1 - f i.castSucc) ≤ ∏ _i : Fin r, (1 : ℝ) := by
        gcongr with i _
        · intro i _; linarith [hf1 i.castSucc]
        · linarith [hf0 i.castSucc]
      simpa using h1
    have hlast0 := hf0 (Fin.last r)
    nlinarith

private lemma exp_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    0 ≤ Real.exp (-(M : ℝ) * x) - (1 - x) ^ M ∧
    Real.exp (-(M : ℝ) * x) - (1 - x) ^ M ≤ (M : ℝ) * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) - (1 - x) ≤ x ^ 2 := by
    -- For `x ∈ [0, 1]`, `e^{-x} ≤ 1 - x + x^2` because `(1 - x + x^2) e^x ≥ (1 - x + x^2)(1 + x) = 1 + x^3 ≥ 1`!
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul : 1 ≤ (1 - x + x ^ 2) * Real.exp x := by
      have h3 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h4 : 0 ≤ 1 - x + x ^ 2 := by nlinarith
      calc (1 : ℝ) ≤ 1 + x ^ 3 := by nlinarith [pow_nonneg hx0 3]
        _ = (1 - x + x ^ 2) * (1 + x) := by ring
        _ ≤ (1 - x + x ^ 2) * Real.exp x := mul_le_mul_of_nonneg_left h3 h4
    have hdiv : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp_pos]; linarith
    linarith
  have hexp_pow : Real.exp (-(M : ℝ) * x) = (Real.exp (-x)) ^ M := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_pow]
  have hpow_ge : (1 - x) ^ M ≤ (Real.exp (-x)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
  refine ⟨by linarith, ?_⟩
  -- Telescoping: `b^M - a^M ≤ M * (b - a)` for `0 ≤ a ≤ b ≤ 1`
  have htele : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → b ^ n - a ^ n ≤ (n : ℝ) * (b - a) := by
    intro n a b ha hab hb
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, pow_succ, Nat.cast_succ]
      have ha_pow : a ^ n ≤ 1 := pow_le_one₀ ha (hab.trans hb)
      have hb_pow : b ^ n ≤ 1 := pow_le_one₀ (ha.trans hab) hb
      have h1 : b * (b ^ n - a ^ n) ≤ 1 * ((n : ℝ) * (b - a)) :=
        mul_le_mul hb ihn (sub_nonneg.mpr (pow_le_pow_left₀ ha hab n)) zero_le_one
      have h2 : (b - a) * a ^ n ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left ha_pow (by linarith)
      linarith [show b * b ^ n - a * a ^ n = b * (b ^ n - a ^ n) + (b - a) * a ^ n by ring]
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc (Real.exp (-x)) ^ M - (1 - x) ^ M
      ≤ (M : ℝ) * (Real.exp (-x) - (1 - x)) := htele M (1 - x) (Real.exp (-x)) (by linarith) h1 hexp_le1
    _ ≤ (M : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Core Unified Theorem (Poisson Law + Existence) -/

set_option maxHeartbeats 4000000 in
/-- Unified core theorem proving Theorem 1 (Poisson law, `W_m = Θ(q^{m H} m^{-a})`, median `K + O(1)`)
AND Theorem 2 (existence at `k_* ≥ m(d - H/L) + ((a + 1)/L) log_q m - O(1)`) from the three structural
inputs: interior saddle `z_t ∈ (0, 1)`, strict projection gap, and smaller-rank exponential decay. -/
theorem thm_poisson_and_existence_core {b L : ℕ} (hL : 2 ≤ L)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (hd : 0 < Module.finrank 𝔽 U)
    {p z H : ℝ} (hp0 : 0 < p) (hz0 : 0 < z) (hz1 : z < 1)
    (hmean : (∑ v : QuotD U (L + 1), minorityTilt U (L + 1) z v * (minorityCost v : ℝ)) =
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p)
    (hH : H = logq (Fintype.card 𝔽) (P_poly U (L + 1) z) -
      ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z)
    (hH_eq : H = saddleEntropy U (L + 1) p)
    (hH_pos : 0 < H) (hH_lt : H < (Module.finrank 𝔽 U : ℝ) * (L : ℝ))
    (hproj_gap : ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (L + 1)), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / (L : ℝ)) * H < projEntropy (minorityTilt U (L + 1) z) V)
    (hsmaller_rank : ∃ (c_sr C_sr : ℝ), 0 < c_sr ∧ 0 < C_sr ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ Module.finrank 𝔽 U * m →
        (k : ℝ) ≤ thresholdDim U L p m + 2 * logq (Fintype.card 𝔽) (m : ℝ) →
        (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤ C_sr * Real.exp (-c_sr * (m : ℝ))) :
    -- (1) Uniform Poisson law
    (∃ (c C_err : ℝ), 0 < c ∧ 0 < C_err ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ Module.finrank 𝔽 U * m →
      |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)| ≤ C_err * Real.exp (-c * (m : ℝ))) ∧
    -- (2) Exact witness scaling `W_m = Θ(q^{m H} m^{-a})`
    (∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L) ≤
        (witnessCount U m p L : ℝ) ∧
      (witnessCount U m p L : ℝ) ≤
        C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H)) * (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L)) ∧
    -- (3) Existence beyond the random median: dimension `≥ m(d - H/L) + ((a+1)/L) log_q m - C_ex`
    (∃ (C_ex : ℝ) (m_ex : ℕ), 1 ≤ m_ex ∧ ∀ m ≥ m_ex,
      ∃ C : Submodule 𝔽 (Fin m → U),
        IsSubcodeListDecodable C p L ∧
        (m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - H / (L : ℝ)) +
          ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) - C_ex ≤
          (Module.finrank 𝔽 C : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hq_gt1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (show 1 < Fintype.card 𝔽 by omega)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hL_pos : (0 : ℝ) < L := by positivity
  let d : ℕ := Module.finrank 𝔽 U
  let a : ℝ := parityExp (Fintype.card 𝔽) L
  let Q := minorityTilt U (L + 1) z
  -- Apply Proposition 3 with `C = 2`!
  obtain ⟨δ, hδ_pos, hδ_sep, hu0_exact, hmatch, ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hWm⟩,
    ⟨η, hη_pos, hinter_window⟩⟩ := prop_inter_bounds hL U hd hp0 hz0 hz1 hmean hH hproj_gap
  obtain ⟨m₁, hm₁, hinter⟩ := hinter_window 2
  -- Apply smaller-rank decay with `C_win = 2`!
  obtain ⟨c_sr, C_sr, hc_sr, hC_sr, hsr_bd⟩ := hsmaller_rank
  -- Constants for `λ_k = Θ(q^{L (k - K)})`
  let stabCard : ℝ := ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (L + 1) : ℝ)
  have hstab_pos : 0 < stabCard := by
    have h1 : 0 < Fintype.card 𝔽 - 1 := by omega
    have h2 : 0 < Nat.factorial (L + 1) := Nat.factorial_pos _
    positivity
  let c_lam : ℝ := c₁ / stabCard
  let C_lam : ℝ := C₁ / stabCard
  have hclam_pos : 0 < c_lam := by positivity
  have hClam_pos : 0 < C_lam := by positivity
  have hlam_bounds : ∀ m ≥ m₀, ∀ k : ℕ,
      c_lam * (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) ≤
        lambdaParam U m p L k ∧
      lambdaParam U m p L k ≤
        C_lam * (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) := by
    intro m hm k
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hW := hWm m hm
    have hW_lo : c₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a) ≤ (witnessCount U m p L : ℝ) :=
      hW.1.trans hW.2.1
    have hW_hi : (witnessCount U m p L : ℝ) ≤ C₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a) :=
      hW.2.2.1
    have hpow_id : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a) *
        (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) =
        (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) := by
      have hma : (m : ℝ) ^ (-a) = (Fintype.card 𝔽 : ℝ) ^ (-a * logq (Fintype.card 𝔽) (m : ℝ)) := by
        rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hq_pos]
        congr 1; unfold logq; field_simp [hlogq_pos.ne']
      rw [hma, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; unfold thresholdDim; rw [← hH_eq]
      dsimp only [d, a]; push_cast; field_simp [hL_pos.ne']; ring
    unfold lambdaParam
    constructor
    · calc c_lam * (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m))
          = (c₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a)) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by
            rw [← hpow_id]; dsimp only [c_lam]; ring
        _ ≤ _ := by gcongr
    · calc (witnessCount U m p L : ℝ) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ)))
          ≤ (C₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a)) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by gcongr
        _ = C_lam * (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) := by
            rw [← hpow_id]; dsimp only [C_lam]; ring
  -- Define error exponent `c₀ > 0` INDEPENDENT of `ε` (for any `ε > 0` with `q^B ε ≤ η / 2`)!
  let B : ℕ := L ^ 2 + 1
  let β_sieve : ℝ := (Fintype.card 𝔽 : ℝ) ^ B
  let c_atyp : ℝ := 8 * δ ^ 2 / ((Fintype.card (QuotD U (L + 1)) : ℝ) ^ 2)
  have hc_atyp_pos : 0 < c_atyp := by
    have : 0 < Fintype.card (QuotD U (L + 1)) := Fintype.card_pos_iff.mpr ⟨0⟩
    positivity
  let c_inj : ℝ := (H / (L : ℝ)) * Real.log (Fintype.card 𝔽 : ℝ) / 2
  have hc_inj_pos : 0 < c_inj := by positivity
  let c_half : ℝ := (((d : ℝ) - H / (L : ℝ)) * Real.log (Fintype.card 𝔽 : ℝ)) / 8
  have hmargin : 0 < (d : ℝ) - H / (L : ℝ) := by rw [sub_pos, div_lt_iff₀ hL_pos]; exact hH_lt
  have hc_half_pos : 0 < c_half := by positivity
  let c_u0 : ℝ := ((d : ℝ) * (L : ℝ) - H) * Real.log (Fintype.card 𝔽 : ℝ) / 2
  have hc_u0_pos : 0 < c_u0 := by
    have : 0 < (d : ℝ) * (L : ℝ) - H := by linarith
    dsimp only [c_u0]; positivity
  let c₀ : ℝ := min (min c_sr (min (c_atyp / 2) c_inj)) (min (min c_half c_u0) (η / 2))
  have hc₀_pos : 0 < c₀ :=
    lt_min (lt_min hc_sr (lt_min (by positivity) hc_inj_pos))
      (lt_min (lt_min hc_half_pos hc_u0_pos) (by positivity))
  -- Core uniform bound on `0 ≤ k ≤ k_*` (where `lambdaParam ≤ ε * m`) with error `C₀ * exp(-c₀ * m)`
  -- where `c₀` is INDEPENDENT of `ε`!
  -- Actually let's fix ONE concrete `ε₀ := min (η / (2 * β_sieve)) (c₀ / 2) > 0` and prove the uniform
  -- bound for ALL `0 ≤ k ≤ k_*` (at this `ε₀`) with error `C₀ * exp(-c₀ * m)`!
  -- Since `ε₀ ≤ c₀ / 2` AND `β_sieve * ε₀ ≤ η / 2`, this SINGLE choice of `ε₀` proves BOTH
  -- Theorem 1 (uniform Poisson law) AND Theorem 2 (existence at `k_*` since `exp(-ε₀ m) - C₀ exp(-c₀ m) > 0`)!
  let ε : ℝ := min (η / (2 * β_sieve)) (c₀ / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_sieve : β_sieve * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * β_sieve) := min_le_left _ _
    have hβ_pos : 0 < β_sieve := by positivity
    calc β_sieve * ε ≤ β_sieve * (η / (2 * β_sieve)) := mul_le_mul_of_nonneg_left h1 hβ_pos.le
      _ = η / 2 := by field_simp [hβ_pos.ne']
  have hε_c0 : ε ≤ c₀ / 2 := min_le_right _ _
  -- Step A: For all large `m`, any `k` with `lambdaParam U m p L k ≤ ε * m` satisfies
  -- `k ≤ thresholdDim U L p m + 2 * log_q m` (in fact `k ≤ K + (1/L) log_q m + O(1)`),
  -- AND there exists a largest such `k_* ∈ [L, d m]` with `ε * m / q^L < lambdaParam ... k_* ≤ ε * m`!
  have hkstar_window : ∃ m₂ : ℕ, max m₀ (max m₁ 2) ≤ m₂ ∧ ∀ m ≥ m₂,
      (∀ k : ℕ, lambdaParam U m p L k ≤ ε * (m : ℝ) →
        (k : ℝ) ≤ thresholdDim U L p m + 2 * logq (Fintype.card 𝔽) (m : ℝ)) ∧
      -- Also `thresholdDim U L p m ≥ (d - H/L)/2 * m ≥ 2 * L` and `k_* ≤ d * m`
      (thresholdDim U L p m + 2 * logq (Fintype.card 𝔽) (m : ℝ) ≤ (d * m : ℕ)) ∧
      ((L : ℝ) ≤ thresholdDim U L p m / 2) ∧
      ((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 2 ≤ thresholdDim U L p m) := by
    -- All four inequalities follow from `log_q m / m → 0` and `1 / m → 0`!
    have hlog_div : Filter.Tendsto (fun m : ℕ => logq (Fintype.card 𝔽) (m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_neg_one, div_eq_mul_inv] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const (Real.log (Fintype.card 𝔽 : ℝ))
      simpa [logq, div_div, mul_comm] using h2
    -- Wait: simpler — use `Real.log x ≤ x` or `Real.log (m) ≤ m / C` via `tendsto_rpow_mul_exp`?
    -- Even easier: `∀ α > 0, Real.log x / x → 0` using `Real.log_le_sub_one_of_pos` on `x^{1/2}`!
    have hlog_le_sqrt : ∀ m : ℕ, 1 ≤ m → Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)).trans (by linarith)
      rw [Real.log_sqrt hm_pos.le] at h1; linarith
    have hsqrt_tend : Filter.Tendsto (fun m : ℕ => (2 * Real.sqrt (m : ℝ)) / (m : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => 2 / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have hs : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; linarith
    -- For large `m`, `ε / c_lam ≤ m` (so `log_q(ε m / c_lam) / L ≤ 2 log_q m`),
    -- and `(a/L + 2) log_q m ≤ min ((H/L) m / 2) (((d - H/L) / 2) m)`.
    let M_const : ℝ := max (ε / c_lam) 1
    let gap_m : ℝ := min (H / (L : ℝ)) ((d : ℝ) - H / (L : ℝ)) / 2
    have hgap_m_pos : 0 < gap_m := by positivity
    let C_log : ℝ := (|a| / (L : ℝ) + 2) / Real.log (Fintype.card 𝔽 : ℝ)
    have hC_log_nn : 0 ≤ C_log := by positivity
    obtain ⟨m_a, hma⟩ := (Metric.tendsto_atTop.mp hsqrt_tend) (gap_m / (C_log + 1)) (by positivity)
    let m₂ : ℕ := max (max m₀ (max m₁ 2)) (max m_a (Nat.ceil (max M_const (4 * (L : ℝ) / ((d : ℝ) - H / (L : ℝ)))) + 2))
    refine ⟨m₂, le_max_left _ _, fun m hm => ?_⟩
    have hm_m0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hm_ma : m_a ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm_ge2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hm
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm_M : M_const ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (max M_const (4 * (L : ℝ) / ((d : ℝ) - H / (L : ℝ)))) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (max M_const (4 * (L : ℝ) / ((d : ℝ) - H / (L : ℝ)))) ≤ m by dsimp only [m₂] at hm; omega)
      exact (le_max_left _ _).trans ((Nat.le_ceil _).trans h1)
    have hm_L : 4 * (L : ℝ) / ((d : ℝ) - H / (L : ℝ)) ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (max M_const (4 * (L : ℝ) / ((d : ℝ) - H / (L : ℝ)))) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (max M_const (4 * (L : ℝ) / ((d : ℝ) - H / (L : ℝ)))) ≤ m by dsimp only [m₂] at hm; omega)
      exact (le_max_right _ _).trans ((Nat.le_ceil _).trans h1)
    have hlogm_small : (|a| / (L : ℝ) + 2) * logq (Fintype.card 𝔽) (m : ℝ) ≤ gap_m * (m : ℝ) := by
      have h1 := hma m hm_ma
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have h2 := hlog_le_sqrt m (by omega)
      have h3 : logq (Fintype.card 𝔽) (m : ℝ) / (m : ℝ) ≤ (2 * Real.sqrt (m : ℝ) / (m : ℝ)) / Real.log (Fintype.card 𝔽 : ℝ) := by
        unfold logq; rw [div_div, div_div, mul_comm (Real.log _)]
        exact div_le_div_of_nonneg_right h2 (by positivity)
      have h4 : (|a| / (L : ℝ) + 2) * (logq (Fintype.card 𝔽) (m : ℝ) / (m : ℝ)) ≤ gap_m := by
        calc (|a| / (L : ℝ) + 2) * (logq (Fintype.card 𝔽) (m : ℝ) / (m : ℝ))
            ≤ (|a| / (L : ℝ) + 2) * ((2 * Real.sqrt (m : ℝ) / (m : ℝ)) / Real.log (Fintype.card 𝔽 : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = C_log * (2 * Real.sqrt (m : ℝ) / (m : ℝ)) := by dsimp only [C_log]; ring
          _ ≤ (C_log + 1) * (gap_m / (C_log + 1)) := by
              exact mul_le_mul (by linarith) h1.le (by positivity) (by positivity)
          _ = gap_m := mul_div_cancel₀ _ (by positivity)
      have := mul_le_mul_of_nonneg_right h4 hm_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at this
    have ha_nn : 0 ≤ a := by dsimp only [a]; unfold parityExp; split_ifs <;> positivity
    have hlogm_nn : 0 ≤ logq (Fintype.card 𝔽) (m : ℝ) := by
      unfold logq; exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) hlogq_pos.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk_lam
      have hlo := (hlam_bounds m hm_m0 k).1
      have hq_le : (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) ≤ (m : ℝ) ^ (2 : ℝ) := by
        calc (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m))
            ≤ (ε / c_lam) * (m : ℝ) := by rw [div_mul_eq_mul_div, le_div_iff₀ hclam_pos]; linarith
          _ ≤ M_const * (m : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hm_pos.le
          _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hm_M hm_pos.le
          _ = (m : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      have hlog_le : (L : ℝ) * ((k : ℝ) - thresholdDim U L p m) ≤ 2 * logq (Fintype.card 𝔽) (m : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hq_pos _) hq_le
        rw [Real.log_rpow hq_pos, Real.log_rpow hm_pos] at h1
        unfold logq; rw [← mul_div_assoc, le_div_iff₀ hlogq_pos]; linarith
      have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      by_cases hsign : (k : ℝ) - thresholdDim U L p m ≤ 0
      · linarith
      · push Not at hsign
        have : (k : ℝ) - thresholdDim U L p m ≤ (L : ℝ) * ((k : ℝ) - thresholdDim U L p m) :=
          le_mul_of_one_le_left hsign.le hL_ge1
        linarith
    · unfold thresholdDim; rw [← hH_eq]
      have h1 : gap_m ≤ (H / (L : ℝ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      rw [abs_of_nonneg ha_nn] at hlogm_small
      push_cast; dsimp only [d, a] at h1 hlogm_small ⊢
      nlinarith
    · unfold thresholdDim; rw [← hH_eq]
      have h1 : (L : ℝ) ≤ (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have h2 := (div_le_iff₀ hmargin).mp hm_L
        linarith
      have h2 : 0 ≤ (a / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) := by positivity
      dsimp only [d, a] at h1 h2 ⊢; linarith
    · unfold thresholdDim; rw [← hH_eq]
      have h2 : 0 ≤ (a / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) := by positivity
      dsimp only [d, a] at h2 ⊢; nlinarith
  obtain ⟨m₂, hm₂_ge, hkstar_win⟩ := hkstar_window
  -- Step B: Uniform error bound `|listDecodableProb U m p L k - exp(-lambdaParam U m p L k)| ≤ C₀ * exp(-c₀ * m)`
  -- for ALL `m ≥ m₃` and ALL `0 ≤ k ≤ d m` with `lambdaParam U m p L k ≤ ε * m`!
  have hbelow_kstar : ∃ (C₀ : ℝ) (m₃ : ℕ), 0 < C₀ ∧ m₂ ≤ m₃ ∧
      ∀ m ≥ m₃, ∀ k : ℕ, k ≤ d * m → lambdaParam U m p L k ≤ ε * (m : ℝ) →
        |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)| ≤ C₀ * Real.exp (-c₀ * (m : ℝ)) := by
    -- Bound each of the 6 error terms by `O(exp(-c₀ * m))`!
    -- Helper: polynomial * exp(-α m) → 0 for any `α > 0`
    have hpoly_exp : ∀ (P_pow α : ℝ), 0 < α →
        ∃ m_p : ℕ, ∀ m ≥ m_p, (m : ℝ) ^ P_pow * Real.exp (-α * (m : ℝ)) ≤ 1 := by
      intro P_pow α hα
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero P_pow α hα).comp tendsto_natCast_atTop_atTop
      obtain ⟨m_p, hmp⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
      refine ⟨max m_p 1, fun m hm => ?_⟩
      have h1 := hmp m (le_trans (le_max_left _ _) hm)
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      have hm_pos' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      dsimp only [Function.comp_apply] at h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hm_pos'.le _) (Real.exp_pos _).le)] at h1
      simpa [neg_mul] using h1.le
    obtain ⟨m_e1, hme1⟩ := hpoly_exp (a / (L : ℝ) + 2) c_inj hc_inj_pos
    obtain ⟨m_e2, hme2⟩ := hpoly_exp (a + 2 * (L : ℝ)) (c_atyp / 2) (by positivity)
    obtain ⟨m_e3, hme3⟩ := hpoly_exp 1 c_half hc_half_pos
    obtain ⟨m_e4, hme4⟩ := hpoly_exp 1 c_u0 hc_u0_pos
    let m₃ : ℕ := max m₂ (max (max m_e1 m_e2) (max m_e3 m_e4))
    -- Constant `C₀` combining all 6 terms
    let C_gl : ℝ := (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) / stabCard * C₁
    let C₀ : ℝ := C_sr + 4 * (Fintype.card (QuotD U (L + 1)) : ℝ) + 3 +
      C_lam + (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε + 2 * Real.exp 1 + ε * C_gl + 1
    refine ⟨C₀, m₃, by positivity, le_max_left _ _, ?_⟩
    intro m hm k hk_dm hk_lam
    have hm_m2 : m₂ ≤ m := le_trans (le_max_left _ _) hm
    have hm_m0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) hm₂_ge) hm_m2
    have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₂_ge) hm_m2
    have hm_ge2 : 2 ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₂_ge) hm_m2
    have hm_pos : (0 : ℝ) < m := by positivity
    obtain ⟨hk_win_fn, hwin_le_dm, hL_le_halfK, hhalf_le_K⟩ := hkstar_win m hm_m2
    have hk_win : (k : ℝ) ≤ thresholdDim U L p m + 2 * logq (Fintype.card 𝔽) (m : ℝ) := hk_win_fn k hk_lam
    -- Split into `k < L` vs `L ≤ k`
    by_cases hkL : k < L
    · -- Case `0 ≤ k < L`: no rank-`L` lists exist, so failure ↔ `HasSmallerRankList`!
      have hfail_iff : ∀ C ∈ kSubspaces U m k,
          ¬ IsSubcodeListDecodable C p L ↔ HasSmallerRankList (L := L) U p C := by
        intro C hC
        have hCdim : Module.finrank 𝔽 C = k := (mem_filter.mp hC).2
        constructor
        · intro hnot
          -- Pick a basis `bC : Basis (Fin k) 𝔽 C` and injective map `G = C.subtype ∘ bC.equivFun.symm`
          haveI : Module.Free 𝔽 C := Module.Free.of_divisionRing 𝔽 C
          let G : RandLinMap U k m := C.subtype.comp (Module.finBasisOfFinrankEq 𝔽 C hCdim).equivFun.symm.toLinearMap
          have hG_inj : Function.Injective G :=
            Subtype.val_injective.comp (Module.finBasisOfFinrankEq 𝔽 C hCdim).equivFun.symm.injective
          have hG_rng : LinearMap.range G = C := by
            rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
          rcases (not_listDecodable_iff_inj U p Q δ hG_inj).1 (hG_rng.symm ▸ hnot) with hsr | hatyp | hhit
          · exact hG_rng ▸ hsr
          · exfalso; rcases hatyp with ⟨X, ⟨_, hli⟩, _, hmem⟩
            have hle : L ≤ Module.finrank 𝔽 C := by
              have hliC : LinearIndependent 𝔽 (fun i : Fin L =>
                  (⟨fun row => quotDEquiv U L (X row) i, hG_rng ▸ hmem i⟩ : C)) :=
                hli.of_comp C.subtype
              simpa [Fintype.card_fin] using hliC.fintype_card_le_finrank
            omega
          · exfalso; rcases hhit with ⟨S, hS, _⟩
            have hSdim : Module.finrank 𝔽 S = L := (mem_filter.mp hS).2
            have hle : L ≤ k := by
              rw [← hSdim]; exact (Submodule.finrank_le S).trans (by rw [Module.finrank_fin_fun 𝔽])
            omega
        · rintro ⟨y, c, hc_inj, hc_mem, hc_dist, _⟩ hld
          let cw : Fin (L + 1) → C.map (embedBlock U) := fun i =>
            ⟨embedBlock U (c i), Submodule.mem_map_of_mem (hc_mem i)⟩
          have hcw_inj : Function.Injective cw := fun i j h => hc_inj (by
            funext row; apply Subtype.ext; exact congr_fun (congr_arg Subtype.val h) row)
          have hcard : L + 1 ≤ (univ.filter fun x : C.map (embedBlock U) =>
              blockHammingDist x.1 y ≤ Nat.floor (p * (b * m : ℝ))).card := by
            calc L + 1 = (univ.image cw).card := by rw [Finset.card_image_of_injective _ hcw_inj, Finset.card_univ, Fintype.card_fin]
              _ ≤ _ := Finset.card_le_card fun x hx => by
                  rcases mem_image.mp hx with ⟨i, _, rfl⟩
                  exact mem_filter.mpr ⟨mem_univ _, hc_dist i⟩
          have := hld y; omega
      have hld_eq : 1 - listDecodableProb U m p L k =
          (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) /
            ((kSubspaces U m k).card : ℝ) := by
        unfold listDecodableProb
        have hsplit := Finset.card_filter_add_card_filter_not (s := kSubspaces U m k)
          (p := fun C => IsSubcodeListDecodable C p L)
        have hks_pos : (0 : ℝ) < (kSubspaces U m k).card := by
          have hfrV : Module.finrank 𝔽 (Fin m → U) = d * m := by
            rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          let bU := Module.finBasis 𝔽 (Fin m → U)
          let S := Submodule.span 𝔽 (Set.range fun i : Fin k => bU ⟨i.val, by rw [hfrV]; omega⟩)
          have hli : LinearIndependent 𝔽 (fun i : Fin k => bU ⟨i.val, by rw [hfrV]; omega⟩) :=
            bU.linearIndependent.comp _ (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
          exact_mod_cast Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩
        have hfeq : (kSubspaces U m k).filter (fun C => ¬ IsSubcodeListDecodable C p L) =
            (kSubspaces U m k).filter (fun C => HasSmallerRankList (L := L) U p C) := by
          ext C; simp only [mem_filter]; exact ⟨fun h => ⟨h.1, (hfail_iff C h.1).mp h.2⟩,
            fun h => ⟨h.1, (hfail_iff C h.1).mpr h.2⟩⟩
        rw [← hfeq]; have hcast : (((kSubspaces U m k).filter (fun C => IsSubcodeListDecodable C p L)).card : ℝ) +
            (((kSubspaces U m k).filter (fun C => ¬ IsSubcodeListDecodable C p L)).card : ℝ) =
            ((kSubspaces U m k).card : ℝ) := by exact_mod_cast hsplit
        field_simp [hks_pos.ne']; linarith
      have hsr := hsr_bd m (by omega) k hk_dm hk_win
      have hlam_small : lambdaParam U m p L k ≤ C_lam * Real.exp (-c_half * (m : ℝ)) := by
        have hhi := (hlam_bounds m hm_m0 k).2
        have hk_le_half : (k : ℝ) ≤ thresholdDim U L p m / 2 := by
          have : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL.le
          linarith
        have hexp_le : (L : ℝ) * ((k : ℝ) - thresholdDim U L p m) ≤
            -(L : ℝ) * ((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) := by nlinarith
        have hq_exp : (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) ≤
            Real.exp (-c_half * (m : ℝ)) := by
          rw [Real.rpow_def_of_pos hq_pos]
          apply Real.exp_le_exp.mpr
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
          have hprod_pos : 0 < (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) := mul_pos hm_pos hmargin
          have h1 : (L : ℝ) * ((k : ℝ) - thresholdDim U L p m) ≤ -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) := by
            have := mul_le_mul_of_nonneg_right hL1 (by linarith : 0 ≤ (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4)
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hlogq_pos.le
          have h3 : Real.log (Fintype.card 𝔽 : ℝ) * -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) = -2 * c_half * (m : ℝ) := by
            dsimp only [c_half]; ring
          have h4 : 0 ≤ c_half * (m : ℝ) := mul_nonneg hc_half_pos.le hm_pos.le
          linarith
        exact hhi.trans (mul_le_mul_of_nonneg_left hq_exp hClam_pos.le)
      have h1_sub_exp : 0 ≤ 1 - Real.exp (-lambdaParam U m p L k) ∧
          1 - Real.exp (-lambdaParam U m p L k) ≤ lambdaParam U m p L k := by
        have hlam_nn : 0 ≤ lambdaParam U m p L k := by unfold lambdaParam; positivity
        exact ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -lambdaParam U m p L k ≤ 0)],
               by linarith [Real.add_one_le_exp (-lambdaParam U m p L k)]⟩
      have hc0_sr : Real.exp (-c_sr * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
        have hc0_le : c₀ ≤ c_sr := (min_le_left _ _).trans (min_le_left _ _)
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hc0_half : Real.exp (-c_half * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
        have hc0_le : c₀ ≤ c_half := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        exact Real.exp_le_exp.mpr (by nlinarith)
      have habs : |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)| ≤
          (1 - listDecodableProb U m p L k) + (1 - Real.exp (-lambdaParam U m p L k)) := by
        have hld_le1 : listDecodableProb U m p L k ≤ 1 := by
          unfold listDecodableProb
          by_cases h0 : (kSubspaces U m k).card = 0
          · simp [h0]
          · rw [div_le_one (by positivity)]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        rw [abs_le]; constructor <;> linarith
      have hC0_ge : C_sr + C_lam ≤ C₀ := by
        dsimp only [C₀]
        have : (0 : ℝ) ≤ 4 * (Fintype.card (QuotD U (L + 1)) : ℝ) + 3 +
            (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε + 2 * Real.exp 1 + ε * C_gl + 1 := by positivity
        linarith
      calc |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)|
          ≤ C_sr * Real.exp (-c_sr * (m : ℝ)) + C_lam * Real.exp (-c_half * (m : ℝ)) := by
            rw [← hld_eq] at hsr; linarith
        _ ≤ (C_sr + C_lam) * Real.exp (-c₀ * (m : ℝ)) := by nlinarith
        _ ≤ C₀ * Real.exp (-c₀ * (m : ℝ)) := mul_le_mul_of_nonneg_right hC0_ge (Real.exp_pos _).le
    · -- Case `L ≤ k ≤ k_*`: Full direct-sum stopped sieve!
      push Not at hkL
      let ℳ := rSubspaces 𝔽 k L
      let u₀ := hitProbU0 U m p L Q δ
      let lam' : ℝ := (ℳ.card : ℝ) * u₀
      have hℳ_dim : ∀ S ∈ ℳ, Module.finrank 𝔽 S = L := fun S hS => (mem_filter.mp hS).2
      have hu₀_nn : 0 ≤ u₀ := by unfold u₀ hitProbU0; positivity
      have hu₀_le1 : u₀ ≤ 1 := by
        -- `u₀ = Pr_G[IsHit G S] ≤ 1` for any `S ∈ ℳ`!
        have hS_ex : ∃ S ∈ ℳ, True := by
          let b := Pi.basisFun 𝔽 (Fin k)
          let S := Submodule.span 𝔽 (Set.range fun i : Fin L => b ⟨i.val, by omega⟩)
          have hli : LinearIndependent 𝔽 (fun i : Fin L => b ⟨i.val, by omega⟩) :=
            b.linearIndependent.comp _ (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
          exact ⟨S, mem_filter.mpr ⟨mem_univ S, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, trivial⟩
        rcases hS_ex with ⟨S, hS, _⟩
        dsimp only [u₀]
        rw [← hu0_exact m k S (hℳ_dim S hS)]
        calc (∑ G : RandLinMap U k m, if IsHit U p Q δ G S then unifRandLinMap U k m G else 0)
            ≤ ∑ G : RandLinMap U k m, unifRandLinMap U k m G :=
              Finset.sum_le_sum fun G _ => by split_ifs <;> [exact le_rfl; exact (unifRandLinMap_isProbDist U k m).1 G]
          _ = 1 := (unifRandLinMap_isProbDist U k m).2
      -- 1. Non-injectivity bound: `pNI ≤ exp(-c_inj * m)`
      have hpNI_le : (∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0) ≤
          Real.exp (-c_inj * (m : ℝ)) := by
        have h1 := noninj_prob_le U (k := k) (m := m)
        have h2 : ((Fintype.card 𝔽 : ℝ) ^ k) / ((Fintype.card 𝔽 : ℝ) ^ (d * m)) ≤
            (m : ℝ) ^ (a / (L : ℝ) + 2) * Real.exp (-2 * c_inj * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq_pos]
          have hexp : (k : ℝ) - ((d * m : ℕ) : ℝ) ≤
              (a / (L : ℝ) + 2) * logq (Fintype.card 𝔽) (m : ℝ) - (H / (L : ℝ)) * (m : ℝ) := by
            unfold thresholdDim at hk_win; rw [← hH_eq] at hk_win
            push_cast; dsimp only [d, a] at hk_win ⊢; linarith
          calc (Fintype.card 𝔽 : ℝ) ^ ((k : ℝ) - ((d * m : ℕ) : ℝ))
              ≤ (Fintype.card 𝔽 : ℝ) ^ ((a / (L : ℝ) + 2) * logq (Fintype.card 𝔽) (m : ℝ) - (H / (L : ℝ)) * (m : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
            _ = (Fintype.card 𝔽 : ℝ) ^ ((a / (L : ℝ) + 2) * logq (Fintype.card 𝔽) (m : ℝ)) *
                (Fintype.card 𝔽 : ℝ) ^ (-(H / (L : ℝ)) * (m : ℝ)) := by
                rw [sub_eq_add_neg, Real.rpow_add hq_pos, neg_mul]
            _ = (m : ℝ) ^ (a / (L : ℝ) + 2) * Real.exp (-2 * c_inj * (m : ℝ)) := by
                congr 1
                · rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hm_pos]
                  congr 1; unfold logq; field_simp [hlogq_pos.ne']
                · rw [Real.rpow_def_of_pos hq_pos]; congr 1; dsimp only [c_inj]; ring
        have hm_e1' : m_e1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm
        have h3 := hme1 m hm_e1'
        have hexp2 : Real.exp (-2 * c_inj * (m : ℝ)) = Real.exp (-c_inj * (m : ℝ)) * Real.exp (-c_inj * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ (m : ℝ) ^ (a / (L : ℝ) + 2) * Real.exp (-2 * c_inj * (m : ℝ)) := h1.trans h2
          _ = ((m : ℝ) ^ (a / (L : ℝ) + 2) * Real.exp (-c_inj * (m : ℝ))) * Real.exp (-c_inj * (m : ℝ)) := by
              rw [hexp2]; ring
          _ ≤ 1 * Real.exp (-c_inj * (m : ℝ)) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = Real.exp (-c_inj * (m : ℝ)) := one_mul _
      -- 2. Atypical full-rank witness bound: `Pr_C[HasAtypicalFullRank] ≤ (W_m - W'_m) * q^{-L(dm - k)}`
      have hatyp_diff_le : ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) *
          (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) ≤
          2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-(c_atyp / 2) * (m : ℝ)) := by
        have hdiff := (hWm m hm_m0).2.2.2
        have hpow_le : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
            (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) ≤ (m : ℝ) ^ (a + 2 * (L : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          have hexp : (m : ℝ) * H + -(L : ℝ) * (((d * m : ℕ) : ℝ) - (k : ℝ)) ≤
              (a + 2 * (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hk_win hL_pos.le
            unfold thresholdDim at h1; rw [← hH_eq] at h1
            push_cast; dsimp only [d, a] at h1 ⊢; field_simp [hL_pos.ne'] at h1; linarith
          calc (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H + -(L : ℝ) * (((d * m : ℕ) : ℝ) - (k : ℝ)))
              ≤ (Fintype.card 𝔽 : ℝ) ^ ((a + 2 * (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
            _ = (m : ℝ) ^ (a + 2 * (L : ℝ)) := by
                rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hm_pos]
                congr 1; unfold logq; field_simp [hlogq_pos.ne']
        have hm_e2' : m_e2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm
        have h3 := hme2 m hm_e2'
        have hexp_eq : -8 * δ ^ 2 * (m : ℝ) / ((Fintype.card (QuotD U (L + 1)) : ℝ) ^ 2) = -c_atyp * (m : ℝ) := by
          dsimp only [c_atyp]; ring
        have hexp2 : Real.exp (-c_atyp * (m : ℝ)) = Real.exp (-(c_atyp / 2) * (m : ℝ)) * Real.exp (-(c_atyp / 2) * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ)))
            ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                (2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-c_atyp * (m : ℝ)))) *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by
              rw [← hexp_eq]; gcongr
          _ = 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
              (((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ)))) * Real.exp (-c_atyp * (m : ℝ))) := by ring
          _ ≤ 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
              (((m : ℝ) ^ (a + 2 * (L : ℝ)) * Real.exp (-(c_atyp / 2) * (m : ℝ))) * Real.exp (-(c_atyp / 2) * (m : ℝ))) := by
              rw [hexp2]
              have hrearr : 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
                  ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                    (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
                    (Real.exp (-(c_atyp / 2) * (m : ℝ)) * Real.exp (-(c_atyp / 2) * (m : ℝ)))) =
                  2 * (Fintype.card (QuotD U (L + 1)) : ℝ) *
                  (((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                    (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
                    Real.exp (-(c_atyp / 2) * (m : ℝ))) * Real.exp (-(c_atyp / 2) * (m : ℝ))) := by ring
              rw [hrearr]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (Real.exp_pos _).le)
                (by positivity)
          _ ≤ 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * (1 * Real.exp (-(c_atyp / 2) * (m : ℝ))) := by
              have hme2_m : (m : ℝ) ^ (a + 2 * (L : ℝ)) * Real.exp (-(c_atyp / 2) * (m : ℝ)) ≤ 1 :=
                hme2 m (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hme2_m (Real.exp_pos _).le) (by positivity)
          _ = _ := by ring
      have hatyp_prob_le : (((kSubspaces U m k).filter (HasAtypicalFullRank U p Q δ)).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤
          2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-(c_atyp / 2) * (m : ℝ)) := by
        -- Union bound over atypical full-rank witnesses `X`: each `X` has `L` linearly independent columns
        -- so `Pr_C[∀ i, col_i ∈ C] ≤ q^{-L(dm - k)}` by `subspace_incl_prob_le`!
        let atypSet := univ.filter fun X : Fin m → QuotD U (L + 1) =>
          IsFullRankWitness U m p L X ∧ δ < tvDist (empDist X) Q
        have hcard_atyp : (atypSet.card : ℝ) = (witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ) := by
          unfold witnessCount typicalWitnessCount
          have hsub : (univ.filter fun X : Fin m → QuotD U (L + 1) =>
                IsFullRankWitness U m p L X ∧ tvDist (empDist X) Q ≤ δ) ⊆
              univ.filter (IsFullRankWitness U m p L) :=
            fun X hX => mem_filter.mpr ⟨mem_univ X, (mem_filter.mp hX).2.1⟩
          have hcard_le : (univ.filter fun X : Fin m → QuotD U (L + 1) =>
                IsFullRankWitness U m p L X ∧ tvDist (empDist X) Q ≤ δ).card ≤
              (univ.filter (IsFullRankWitness U m p L)).card := Finset.card_le_card hsub
          rw [← Nat.cast_sub hcard_le]; exact_mod_cast (by
            have h1 := Finset.card_filter_add_card_filter_not
              (s := univ.filter (IsFullRankWitness U m p L))
              (p := fun X => tvDist (empDist X) Q ≤ δ)
            have heq1 : (univ.filter (IsFullRankWitness U m p L)).filter (fun X => tvDist (empDist X) Q ≤ δ) =
                univ.filter fun X => IsFullRankWitness U m p L X ∧ tvDist (empDist X) Q ≤ δ := by
              ext X; simp [mem_filter]
            have heq2 : (univ.filter (IsFullRankWitness U m p L)).filter (fun X => ¬ tvDist (empDist X) Q ≤ δ) =
                atypSet := by
              ext X; simp [atypSet, mem_filter, not_le]
            rw [heq1, heq2] at h1; omega)
        have hks_pos : (0 : ℝ) < (kSubspaces U m k).card := by
          have hfrV : Module.finrank 𝔽 (Fin m → U) = d * m := by
            rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          let bU := Module.finBasis 𝔽 (Fin m → U)
          let S := Submodule.span 𝔽 (Set.range fun i : Fin k => bU ⟨i.val, by rw [hfrV]; omega⟩)
          have hli : LinearIndependent 𝔽 (fun i : Fin k => bU ⟨i.val, by rw [hfrV]; omega⟩) :=
            bU.linearIndependent.comp _ (fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h))
          exact_mod_cast Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩⟩
        have hunion : (((kSubspaces U m k).filter (HasAtypicalFullRank U p Q δ)).card : ℝ) ≤
            ∑ X ∈ atypSet, (((kSubspaces U m k).filter fun C =>
              ∀ i : Fin L, (fun row => quotDEquiv U L (X row) i) ∈ C).card : ℝ) := by
          rw [← Nat.cast_sum]
          have hsub : (kSubspaces U m k).filter (HasAtypicalFullRank U p Q δ) ⊆
              atypSet.biUnion fun X => (kSubspaces U m k).filter fun C =>
                ∀ i : Fin L, (fun row => quotDEquiv U L (X row) i) ∈ C := by
            intro C hC
            rcases (mem_filter.mp hC).2 with ⟨X, hfull, htv, hmem⟩
            exact Finset.mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ X, hfull, htv⟩,
              mem_filter.mpr ⟨(mem_filter.mp hC).1, hmem⟩⟩
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc (((kSubspaces U m k).filter (HasAtypicalFullRank U p Q δ)).card : ℝ) / ((kSubspaces U m k).card : ℝ)
            ≤ (∑ X ∈ atypSet, (((kSubspaces U m k).filter fun C =>
                ∀ i : Fin L, (fun row => quotDEquiv U L (X row) i) ∈ C).card : ℝ)) / ((kSubspaces U m k).card : ℝ) :=
              div_le_div_of_nonneg_right hunion hks_pos.le
          _ = ∑ X ∈ atypSet, (((kSubspaces U m k).filter fun C =>
                ∀ i : Fin L, (fun row => quotDEquiv U L (X row) i) ∈ C).card : ℝ) / ((kSubspaces U m k).card : ℝ) :=
              Finset.sum_div _ _ _
          _ ≤ ∑ _X ∈ atypSet, (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by
              apply Finset.sum_le_sum; intro X hX
              have hli := (mem_filter.mp hX).2.1.2
              have hprob := subspace_incl_prob_le (V := Fin m → U) (k := k) (ℓ := L)
                (by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; exact hk_dm)
                (Submodule.span 𝔽 (Set.range fun i : Fin L => fun row : Fin m => quotDEquiv U L (X row) i))
                (by rw [finrank_span_eq_card hli, Fintype.card_fin])
              have hfeq : (kSubspaces U m k).filter (fun C => ∀ i : Fin L, (fun row => quotDEquiv U L (X row) i) ∈ C) =
                  univ.filter (fun C : Submodule 𝔽 (Fin m → U) =>
                    Module.finrank 𝔽 C = k ∧
                    Submodule.span 𝔽 (Set.range fun i : Fin L => fun row : Fin m => quotDEquiv U L (X row) i) ≤ C) := by
                ext C; simp only [kSubspaces, mem_filter, mem_univ, true_and, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]
              rw [hfeq]
              refine hprob.trans (le_of_eq ?_)
              have hfrV : Module.finrank 𝔽 (Fin m → U) = d * m := by
                rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
              rw [hfrV]
              congr 1
              rw [Nat.cast_sub hk_dm, Nat.cast_mul]; ring
          _ = (atypSet.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-(c_atyp / 2) * (m : ℝ)) := by
              rw [hcard_atyp]; exact hatyp_diff_le
      -- 3. Void equivalence (eq. (42)):
      -- `|listDecodableProb U m p L k - Pr_G[∀ S ∈ ℳ, ¬ IsHit G S]| ≤ pNI + Pr_C[SR] + Pr_C[Atyp]`
      have hvoid_diff : |listDecodableProb U m p L k -
            (∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0)| ≤
          2 * (∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0) +
          (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) / ((kSubspaces U m k).card : ℝ) +
          (((kSubspaces U m k).filter (HasAtypicalFullRank U p Q δ)).card : ℝ) / ((kSubspaces U m k).card : ℝ) := by
        let pNI := ∑ G : RandLinMap U k m, if ¬ Function.Injective G then unifRandLinMap U k m G else 0
        have hcoup1 := uniform_subspace_vs_randLinMap U hk_dm (fun C => IsSubcodeListDecodable C p L)
        -- Compare `Pr_G[Inj G ∧ LD (range G)]` with `Pr_G[∀ S ∈ ℳ, ¬ IsHit G S]`
        have hcompG : |(∑ G : RandLinMap U k m,
              if Function.Injective G ∧ IsSubcodeListDecodable (LinearMap.range G) p L
              then unifRandLinMap U k m G else 0) -
            (∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0)| ≤
            pNI +
            (∑ G : RandLinMap U k m, if Function.Injective G ∧ HasSmallerRankList (L := L) U p (LinearMap.range G)
              then unifRandLinMap U k m G else 0) +
            (∑ G : RandLinMap U k m, if Function.Injective G ∧ HasAtypicalFullRank U p Q δ (LinearMap.range G)
              then unifRandLinMap U k m G else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro G _
          have hnn : 0 ≤ unifRandLinMap U k m G := (unifRandLinMap_isProbDist U k m).1 G
          by_cases hG : Function.Injective G
          · rw [if_neg (not_not.mpr hG), zero_add]
            rcases not_listDecodable_iff_inj U p Q δ hG with ⟨hdir1, hdir2⟩
            by_cases hld : IsSubcodeListDecodable (LinearMap.range G) p L
            · have hnohit : ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S := fun S hS hhit => hdir2 ⟨S, hS, hhit⟩ hld
              rw [if_pos ⟨hG, hld⟩, if_pos hnohit, sub_self, abs_zero]
              exact add_nonneg (ite_nonneg hnn le_rfl) (ite_nonneg hnn le_rfl)
            · rw [if_neg (fun h => hld h.2)]
              by_cases hnohit : ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S
              · rw [if_pos hnohit, zero_sub, abs_neg, abs_of_nonneg hnn]
                rcases hdir1 hld with hsr | hatyp | ⟨S, hS, hhit⟩
                · have h1 : unifRandLinMap U k m G =
                      if Function.Injective G ∧ HasSmallerRankList (L := L) U p (LinearMap.range G) then unifRandLinMap U k m G else 0 :=
                    (if_pos ⟨hG, hsr⟩).symm
                  have h2 : 0 ≤ if Function.Injective G ∧ HasAtypicalFullRank U p Q δ (LinearMap.range G) then unifRandLinMap U k m G else 0 :=
                    ite_nonneg hnn le_rfl
                  linarith
                · have h2 : unifRandLinMap U k m G =
                      if Function.Injective G ∧ HasAtypicalFullRank U p Q δ (LinearMap.range G) then unifRandLinMap U k m G else 0 :=
                    (if_pos ⟨hG, hatyp⟩).symm
                  have h1 : 0 ≤ if Function.Injective G ∧ HasSmallerRankList (L := L) U p (LinearMap.range G) then unifRandLinMap U k m G else 0 :=
                    ite_nonneg hnn le_rfl
                  linarith
                · exact absurd hhit (hnohit S hS)
              · rw [if_neg hnohit, sub_self, abs_zero]
                exact add_nonneg (ite_nonneg hnn le_rfl) (ite_nonneg hnn le_rfl)
          · rw [if_pos hG, if_neg (fun h => hG h.1), zero_sub, abs_neg]
            have h1 : |if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0| ≤ unifRandLinMap U k m G := by
              by_cases hno : ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S
              · rw [if_pos hno, abs_of_nonneg hnn]
              · rw [if_neg hno, abs_zero]; exact hnn
            have h2 : 0 ≤ if Function.Injective G ∧ HasSmallerRankList (L := L) U p (LinearMap.range G) then unifRandLinMap U k m G else 0 :=
              ite_nonneg hnn le_rfl
            have h3 : 0 ≤ if Function.Injective G ∧ HasAtypicalFullRank U p Q δ (LinearMap.range G) then unifRandLinMap U k m G else 0 :=
              ite_nonneg hnn le_rfl
            linarith
        have hle_C : ∀ Φ : Submodule 𝔽 (Fin m → U) → Prop,
            (∑ G : RandLinMap U k m, if Function.Injective G ∧ Φ (LinearMap.range G) then unifRandLinMap U k m G else 0) ≤
            (((kSubspaces U m k).filter Φ).card : ℝ) / ((kSubspaces U m k).card : ℝ) :=
          fun Φ => (uniform_subspace_vs_randLinMap U hk_dm Φ).2
        have hcoup1_ld : |listDecodableProb U m p L k -
            (∑ G : RandLinMap U k m,
              if Function.Injective G ∧ IsSubcodeListDecodable (LinearMap.range G) p L
              then unifRandLinMap U k m G else 0)| ≤ pNI := hcoup1.1
        have htri := abs_sub_le (listDecodableProb U m p L k)
          (∑ G : RandLinMap U k m, if Function.Injective G ∧ IsSubcodeListDecodable (LinearMap.range G) p L
            then unifRandLinMap U k m G else 0)
          (∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0)
        dsimp only [pNI] at hcoup1_ld hcompG ⊢
        linarith [hcoup1_ld, hcompG, hle_C (HasSmallerRankList (L := L) U p),
          hle_C (HasAtypicalFullRank U p Q δ)]
      -- 4. Compare `lam'` with `lambdaParam U m p L k` (eq. (43))
      -- `ℳ.card * |GL_L| = ∏_{i : Fin L} (q^k - q^i)` by `card_linearIndependent_tuples`!
      have hℳ_card_eq : (ℳ.card : ℝ) * (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) =
          ∏ i : Fin L, ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i.val) := by
        have h1 := card_linearIndependent_tuples (𝔽 := 𝔽) (V := Fin k → 𝔽) L
        have hfrk : Module.finrank 𝔽 (Fin k → 𝔽) = k := Module.finrank_fin_fun 𝔽
        -- Every `S ∈ ℳ` has `|GL_L|` linearly independent `L`-tuples spanning `S`!
        have hdouble : (univ.filter fun v : Fin L → (Fin k → 𝔽) => LinearIndependent 𝔽 v).card =
            ℳ.card * Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := fun v : Fin L → (Fin k → 𝔽) => Submodule.span 𝔽 (Set.range v))
            (s := univ.filter fun v : Fin L → (Fin k → 𝔽) => LinearIndependent 𝔽 v)
            (t := ℳ)
            (fun v hv => mem_filter.mpr ⟨mem_univ _, by
              rw [finrank_span_eq_card (mem_filter.mp hv).2, Fintype.card_fin]⟩)
          rw [hfib]
          have hS_cnt : ∀ S ∈ ℳ,
              ((univ.filter fun v : Fin L → (Fin k → 𝔽) => LinearIndependent 𝔽 v).filter
                fun v => Submodule.span 𝔽 (Set.range v) = S).card =
              Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) := by
            intro S hS
            have hSdim : Module.finrank 𝔽 S = L := hℳ_dim S hS
            let bS : Basis (Fin L) 𝔽 S := Module.finBasisOfFinrankEq 𝔽 S hSdim
            symm
            refine Finset.card_nbij (fun A : Matrix.GeneralLinearGroup (Fin L) 𝔽 =>
                tupleRightAct (fun j => (bS j : Fin k → 𝔽)) A.1) ?_ ?_ ?_
            · intro A _
              simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
              have hli : LinearIndependent 𝔽 (tupleRightAct (fun j => (bS j : Fin k → 𝔽)) A.1) := by
                rw [Fintype.linearIndependent_iff]; intro c hc
                have hc' : ∑ i : Fin L, (∑ j : Fin L, c j * A.1 i j) • (bS i : Fin k → 𝔽) = 0 := by
                  rw [← hc]; unfold tupleRightAct
                  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_smul]
                have h0 : ∀ i : Fin L, ∑ j : Fin L, c j * A.1 i j = 0 := fun i =>
                  Fintype.linearIndependent_iff.mp (bS.linearIndependent.map' S.subtype (Submodule.ker_subtype S)) _ hc' i
                intro j
                have hmul : (A⁻¹).1 * A.1 = 1 := congr_arg Units.val (inv_mul_cancel A)
                have h2 : c j = ∑ i : Fin L, (∑ l : Fin L, c l * A.1 i l) * (A⁻¹).1 j i := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  have h3 : ∀ l : Fin L, ∑ i : Fin L, c l * A.1 i l * (A⁻¹).1 j i = c l * (((A⁻¹).1 * A.1) j l) := by
                    intro l; rw [Matrix.mul_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                  simp_rw [h3, hmul, Matrix.one_apply]; simp
                rw [h2]; simp [h0]
              refine ⟨hli, ?_⟩
              have hle : Submodule.span 𝔽 (Set.range (tupleRightAct (fun j => (bS j : Fin k → 𝔽)) A.1)) ≤ S := by
                rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
                exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bS i).2
              exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, Fintype.card_fin, hSdim])
            · intro A₁ _ A₂ _ h
              apply Units.ext; ext i j
              have hj := congr_fun h j
              have hsub : ∑ l : Fin L, (A₁.1 l j - A₂.1 l j) • (bS l : Fin k → 𝔽) = 0 := by
                simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hj
              have h0 := Fintype.linearIndependent_iff.mp
                (bS.linearIndependent.map' S.subtype (Submodule.ker_subtype S)) _ hsub i
              exact sub_eq_zero.mp h0
            · intro v hv
              simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hv
              rcases hv with ⟨hv_li, hv_span⟩
              have hv_mem : ∀ j : Fin L, v j ∈ S := fun j => hv_span ▸ Submodule.subset_span ⟨j, rfl⟩
              haveI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
              have hv_li' : LinearIndependent 𝔽 (fun j : Fin L => (⟨v j, hv_mem j⟩ : S)) :=
                hv_li.of_comp S.subtype
              let bV : Basis (Fin L) 𝔽 S := basisOfLinearIndependentOfCardEqFinrank hv_li'
                (by rw [Fintype.card_fin, hSdim])
              let f : S ≃ₗ[𝔽] S := bS.equiv bV (Equiv.refl (Fin L))
              let A_mat := LinearMap.toMatrix bS bS f.toLinearMap
              let A_inv := LinearMap.toMatrix bS bS f.symm.toLinearMap
              have hm1 : A_mat * A_inv = 1 := by
                rw [← LinearMap.toMatrix_mul]
                change LinearMap.toMatrix bS bS (f.toLinearMap.comp f.symm.toLinearMap) = 1
                rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
                  LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
              have hm2 : A_inv * A_mat = 1 := by
                rw [← LinearMap.toMatrix_mul]
                change LinearMap.toMatrix bS bS (f.symm.toLinearMap.comp f.toLinearMap) = 1
                rw [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
                  LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
              refine ⟨⟨A_mat, A_inv, hm1, hm2⟩, mem_univ _, ?_⟩
              funext j
              have h1 : (bV j : Fin k → 𝔽) = (f (bS j) : Fin k → 𝔽) := by simp [f]
              have h2 : f (bS j) = ∑ i : Fin L, A_mat i j • bS i := by
                convert (bS.sum_repr (f (bS j))).symm using 1
                apply Finset.sum_congr rfl; intro i _; simp [A_mat, LinearMap.toMatrix_apply]
              rw [show v j = (bV j : Fin k → 𝔽) from by simp [bV, coe_basisOfLinearIndependentOfCardEqFinrank], h1, h2]
              simp [tupleRightAct, SetLike.val_smul]
          rw [Finset.sum_congr rfl hS_cnt, Finset.sum_const, smul_eq_mul]
        rw [← Nat.cast_mul, ← hdouble, h1, hfrk, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl; intro i _
        have hle_i : Fintype.card 𝔽 ^ i.val ≤ Fintype.card 𝔽 ^ k :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.cast_sub hle_i, Nat.cast_pow, Nat.cast_pow]
      have hlam'_eq : lam' = (typicalWitnessCount U m p L Q δ : ℝ) / stabCard *
          (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
          ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) := by
        have hgl_pos : (0 : ℝ) < Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) := by
          have : 0 < Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) := Fintype.card_pos_iff.mpr ⟨1⟩
          positivity
        have hℳ_eq : (ℳ.card : ℝ) = (∏ i : Fin L, ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i.val)) /
            (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) := by
          rw [eq_div_iff hgl_pos.ne']; exact hℳ_card_eq
        have hprod_fact : (∏ i : Fin L, ((Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i.val)) =
            (Fintype.card 𝔽 : ℝ) ^ (L * k) * ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) := by
          have h1 : ∀ i : Fin L, (Fintype.card 𝔽 : ℝ) ^ k - (Fintype.card 𝔽 : ℝ) ^ i.val =
              (Fintype.card 𝔽 : ℝ) ^ k * (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) := by
            intro i
            have hmul : (Fintype.card 𝔽 : ℝ) ^ k * (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) =
                (Fintype.card 𝔽 : ℝ) ^ i.val := by
              rw [← Real.rpow_natCast (Fintype.card 𝔽 : ℝ) k, ← Real.rpow_add hq_pos,
                show (k : ℝ) + ((i.val : ℝ) - (k : ℝ)) = (i.val : ℝ) by ring, Real.rpow_natCast]
            linarith
          simp_rw [h1]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k L]
        have hpow_comb : (Fintype.card 𝔽 : ℝ) ^ (L * k) *
            (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ) =
            (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add hq_pos]
          congr 1; push_cast; ring
        dsimp only [lam', u₀]; unfold hitProbU0
        rw [hℳ_eq, hprod_fact]
        have hrearr : (Fintype.card 𝔽 : ℝ) ^ (L * k) *
            (∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))) /
            (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) *
            ((Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) / stabCard *
              (typicalWitnessCount U m p L Q δ : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ)) =
            (typicalWitnessCount U m p L Q δ : ℝ) / stabCard *
              ((Fintype.card 𝔽 : ℝ) ^ (L * k) * (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ)) *
              (∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))) := by
          field_simp [hgl_pos.ne', hstab_pos.ne']
        rw [hrearr, hpow_comb]
      have hlam'_le : lam' ≤ lambdaParam U m p L k := by
        rw [hlam'_eq]; unfold lambdaParam
        have hprod_nn' : 0 ≤ ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) :=
          Finset.prod_nonneg fun i _ => by
            have hle : (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) ≤ 1 := by
              rw [← Real.rpow_zero (Fintype.card 𝔽 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                have : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
                linarith)
            linarith
        have hprod_le : ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤ 1 := by
          have h1 : ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤ ∏ _i : Fin L, (1 : ℝ) := by
            gcongr with i _
            · intro i _
              have hle : (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) ≤ 1 := by
                rw [← Real.rpow_zero (Fintype.card 𝔽 : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                  have : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
                  linarith)
              linarith
            · linarith [Real.rpow_pos_of_pos hq_pos ((i.val : ℝ) - (k : ℝ))]
          simpa using h1
        have hW_le := (hWm m hm_m0).2.1
        calc (typicalWitnessCount U m p L Q δ : ℝ) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
              ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))
            ≤ (witnessCount U m p L : ℝ) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW_le hstab_pos.le)
                (Real.rpow_pos_of_pos hq_pos _).le) hprod_le hprod_nn' (by positivity)
          _ = _ := mul_one _
      have hlam_diff_le : |lambdaParam U m p L k - lam'| ≤
          (2 * (Fintype.card (QuotD U (L + 1)) : ℝ) + C_lam + (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) *
            Real.exp (-c₀ * (m : ℝ)) := by
        rw [abs_of_nonneg (by linarith)]
        have hprod_nn : 0 ≤ ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) :=
          Finset.prod_nonneg fun i _ => by
            have hle : (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) ≤ 1 := by
              rw [← Real.rpow_zero (Fintype.card 𝔽 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                have : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
                linarith)
            linarith
        have hsplit : lambdaParam U m p L k - lam' ≤
            ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) +
            lambdaParam U m p L k * (1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))) := by
          rw [hlam'_eq]; unfold lambdaParam
          have h1 : (witnessCount U m p L : ℝ) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) -
              (typicalWitnessCount U m p L Q δ : ℝ) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
              ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) =
              ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) / stabCard *
                (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
                ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) +
              (witnessCount U m p L : ℝ) / stabCard *
                (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
                (1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))) := by ring
          rw [h1]
          have hW_diff_nn : 0 ≤ (witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ) := by
            linarith [(hWm m hm_m0).2.1]
          have hprod_le1 : ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤ 1 := by
            have h1 : ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤ ∏ _i : Fin L, (1 : ℝ) := by
              gcongr with i _
              · intro i _
                have hle : (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) ≤ 1 := by
                  rw [← Real.rpow_zero (Fintype.card 𝔽 : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                    have : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
                    linarith)
                linarith
              · linarith [Real.rpow_pos_of_pos hq_pos ((i.val : ℝ) - (k : ℝ))]
            simpa using h1
          have hterm1 : ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) *
              ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤
              ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) / stabCard *
              (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) :=
            mul_le_of_le_one_right (by positivity) hprod_le1
          linarith
        have hstab_ge1 : (1 : ℝ) ≤ stabCard := by
          dsimp only [stabCard]
          have h1 : 1 ≤ Fintype.card 𝔽 - 1 := by omega
          have h2 : 1 ≤ Nat.factorial (L + 1) := Nat.factorial_pos _
          exact_mod_cast Nat.mul_le_mul h1 h2
        have ht1 : ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) / stabCard *
            (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) ≤
            2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-c₀ * (m : ℝ)) := by
          have h1 : ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) / stabCard ≤
              ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) :=
            div_le_self (by linarith [(hWm m hm_m0).2.1]) hstab_ge1
          have h2 : Real.exp (-(c_atyp / 2) * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
            have hc0_le : c₀ ≤ c_atyp / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            exact Real.exp_le_exp.mpr (by nlinarith)
          calc _ ≤ ((witnessCount U m p L : ℝ) - (typicalWitnessCount U m p L Q δ : ℝ)) *
                (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((d * m : ℕ) - (k : ℝ))) := by gcongr
            _ ≤ 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-(c_atyp / 2) * (m : ℝ)) := hatyp_diff_le
            _ ≤ 2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-c₀ * (m : ℝ)) := by gcongr
        have ht2 : lambdaParam U m p L k * (1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))) ≤
            (C_lam + (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) * Real.exp (-c₀ * (m : ℝ)) := by
          have hc0_half : Real.exp (-c_half * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
            have hc0_le : c₀ ≤ c_half := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
            exact Real.exp_le_exp.mpr (by nlinarith)
          by_cases hkhalf : (k : ℝ) ≤ thresholdDim U L p m / 2
          · have hhi := (hlam_bounds m hm_m0 k).2
            have hq_exp : (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((k : ℝ) - thresholdDim U L p m)) ≤
                Real.exp (-c_half * (m : ℝ)) := by
              rw [Real.rpow_def_of_pos hq_pos]
              apply Real.exp_le_exp.mpr
              have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
              have hprod_pos : 0 < (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) := mul_pos hm_pos hmargin
              have h1 : (L : ℝ) * ((k : ℝ) - thresholdDim U L p m) ≤ -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) := by
                have hle_m : (k : ℝ) - thresholdDim U L p m ≤ -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) := by linarith
                have h2 := mul_le_mul_of_nonneg_left hle_m hL_pos.le
                have h3 := mul_le_mul_of_nonneg_right hL1 (by linarith : 0 ≤ (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4)
                linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hlogq_pos.le
              have h3 : Real.log (Fintype.card 𝔽 : ℝ) * -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) = -2 * c_half * (m : ℝ) := by
                dsimp only [c_half]; ring
              have h4 : 0 ≤ c_half * (m : ℝ) := mul_nonneg hc_half_pos.le hm_pos.le
              linarith
            have hlam_small : lambdaParam U m p L k ≤ C_lam * Real.exp (-c₀ * (m : ℝ)) :=
              hhi.trans ((mul_le_mul_of_nonneg_left hq_exp hClam_pos.le).trans (by gcongr))
            calc lambdaParam U m p L k * (1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))))
                ≤ lambdaParam U m p L k * 1 := mul_le_mul_of_nonneg_left (by linarith) (by unfold lambdaParam; positivity)
              _ ≤ C_lam * Real.exp (-c₀ * (m : ℝ)) := by linarith
              _ ≤ (C_lam + (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) * Real.exp (-c₀ * (m : ℝ)) := by
                  have : 0 ≤ (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε := by positivity
                  nlinarith [Real.exp_pos (-c₀ * (m : ℝ))]
          · push Not at hkhalf
            have hprod_diff : 1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤
                (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * Real.exp (-2 * c_half * (m : ℝ)) := by
              have h1 := one_sub_prod_le (f := fun i : Fin L => (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))
                (fun i => (Real.rpow_pos_of_pos hq_pos _).le)
                (fun i => by
                  rw [← Real.rpow_zero (Fintype.card 𝔽 : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                    have : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
                    linarith))
              calc 1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)))
                  ≤ ∑ i : Fin L, (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) := h1
                _ ≤ ∑ _i : Fin L, (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) - (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) := by
                    apply Finset.sum_le_sum; intro i _
                    apply Real.rpow_le_rpow_of_exponent_le hq_gt1.le
                    have hi : (i.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast i.isLt.le
                    linarith
                _ = (L : ℝ) * ((Fintype.card 𝔽 : ℝ) ^ (L : ℝ) *
                      (Fintype.card 𝔽 : ℝ) ^ (-(m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      sub_eq_add_neg, Real.rpow_add hq_pos]; congr 2; ring
                _ = (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * Real.exp (-2 * c_half * (m : ℝ)) := by
                    rw [Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
                    have : Real.log (Fintype.card 𝔽 : ℝ) * (-(m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 4) =
                        -2 * c_half * (m : ℝ) := by dsimp only [c_half]; ring
                    rw [this]; ring
            have hm_e3' : m_e3 ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
            have h3 := hme3 m hm_e3'
            have hexp2 : Real.exp (-2 * c_half * (m : ℝ)) = Real.exp (-c_half * (m : ℝ)) * Real.exp (-c_half * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc lambdaParam U m p L k * (1 - ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))))
                ≤ (ε * (m : ℝ)) * ((L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * Real.exp (-2 * c_half * (m : ℝ))) := by
                  have hprod_le1 : ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤ 1 := by
                    have h1 : ∏ i : Fin L, (1 - (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ))) ≤
                        ∏ _i : Fin L, (1 : ℝ) := by
                      gcongr with i _
                      · intro i _
                        have hle : (Fintype.card 𝔽 : ℝ) ^ ((i.val : ℝ) - (k : ℝ)) ≤ 1 := by
                          rw [← Real.rpow_zero (Fintype.card 𝔽 : ℝ)]
                          exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                            have : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
                            linarith)
                        linarith
                      · linarith [Real.rpow_pos_of_pos hq_pos ((i.val : ℝ) - (k : ℝ))]
                    simpa using h1
                  exact mul_le_mul hk_lam hprod_diff (by linarith) (by positivity)
              _ = ((L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) *
                    (((m : ℝ) ^ (1 : ℝ) * Real.exp (-c_half * (m : ℝ))) * Real.exp (-c_half * (m : ℝ))) := by
                  rw [Real.rpow_one, hexp2]; ring
              _ ≤ ((L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) * (1 * Real.exp (-c₀ * (m : ℝ))) := by
                  have hme3_m : (m : ℝ) ^ (1 : ℝ) * Real.exp (-c_half * (m : ℝ)) ≤ 1 :=
                    hme3 m (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm)
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul hme3_m hc0_half (Real.exp_pos _).le zero_le_one) (by positivity)
              _ ≤ (C_lam + (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) * Real.exp (-c₀ * (m : ℝ)) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_right (by linarith [hClam_pos]) (Real.exp_pos _).le
        linarith
      -- 5. Apply Lemma 10 (`lem_stopped_sieve`) + Proposition 3 (`hinter`)!
      have hinter_m := hinter m hm_m1 k hkL (by unfold thresholdDim at hk_win; rwa [hH_eq])
      have hsieve := lem_stopped_sieve ℳ hℳ_dim
        (unifRandLinMap U k m) (unifRandLinMap_isProbDist U k m)
        (bernProb ℳ u₀) (bernProb_isProbDist ℳ hu₀_nn hu₀_le1)
        (fun S G => IsHit U p Q δ G S) (bernHit ℳ)
        hu₀_nn (Real.exp_pos (-η * (m : ℝ)))
        (show (1 : ℝ) ≤ (Fintype.card 𝔽 : ℝ) ^ B by exact_mod_cast Nat.one_le_pow B (Fintype.card 𝔽) (by omega))
        (fun ℱ hℱ hdir => (Finset.sum_congr rfl fun G _ => by congr 1).trans
          (hmatch m k ℱ (fun T hT => hℳ_dim T (mem_powerset.mp hℱ hT)) hdir))
        (fun ℱ hℱ _ => (Finset.sum_congr rfl fun ω _ => by congr 1).trans
          (bernProb_subset ℳ ℱ (mem_powerset.mp hℱ)))
        (fun ℱ hℱ hdir hne => (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun G _ => by congr 1).trans_le
          (hinter_m.1 ℱ hℱ hdir hne))
        (fun ℱ hℱ hdir hne => (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun ω _ => by congr 1).trans_le
          (hinter_m.2 ℱ hℱ hdir hne))
      dsimp only at hsieve
      have hsieve' : |(∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0) -
            (1 - u₀) ^ ℳ.card| ≤ 2 * Real.exp (-η * (m : ℝ)) * Real.exp (β_sieve * lam') := by
        refine (le_of_eq ?_).trans hsieve
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun G _ => by congr 1
        · exact ((Finset.sum_congr rfl fun ω _ => by congr 1).trans (bernProb_void ℳ u₀)).symm
      have hsieve_bd : |(∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0) -
            (1 - u₀) ^ ℳ.card| ≤ 2 * Real.exp (-c₀ * (m : ℝ)) := by
        have h1 : -η * (m : ℝ) + β_sieve * lam' ≤ -(η / 2) * (m : ℝ) := by
          have h2 : β_sieve * lam' ≤ β_sieve * (ε * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlam'_le.trans hk_lam) (by positivity)
          have h3 : (β_sieve * ε) * (m : ℝ) ≤ (η / 2) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hε_sieve hm_pos.le
          linarith
        have h2 : -(η / 2) * (m : ℝ) ≤ -c₀ * (m : ℝ) := by
          have hle : c₀ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have := mul_le_mul_of_nonneg_right hle hm_pos.le
          linarith
        calc _ ≤ 2 * Real.exp (-η * (m : ℝ)) * Real.exp (β_sieve * lam') := hsieve'
          _ = 2 * Real.exp (-η * (m : ℝ) + β_sieve * lam') := by rw [mul_assoc, ← Real.exp_add]
          _ ≤ 2 * Real.exp (-c₀ * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h1.trans h2)) (by norm_num)
      -- 6. Compare `(1 - u₀)^{|ℳ|}` with `exp(-lam')` and `exp(-lam')` with `exp(-lambdaParam)`!
      have hpow_exp_bd : |Real.exp (-lam') - (1 - u₀) ^ ℳ.card| ≤ ε * C_gl * Real.exp (-c₀ * (m : ℝ)) := by
        have h1 := exp_sub_pow_le hu₀_nn hu₀_le1 ℳ.card
        rw [abs_of_nonneg (by simpa [lam', neg_mul] using h1.1)]
        have hu₀_bd : u₀ ≤ C_gl * Real.exp (-2 * c_u0 * (m : ℝ)) := by
          unfold u₀ hitProbU0
          have hW := (hWm m hm_m0).2.1.trans (hWm m hm_m0).2.2.1
          have ha_nn : 0 ≤ a := by dsimp only [a]; unfold parityExp; split_ifs <;> positivity
          have hma_le1 : (m : ℝ) ^ (-a) ≤ 1 := by
            rw [← Real.rpow_zero (m : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega)) (by linarith)
          have hpow : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
              (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ) = Real.exp (-2 * c_u0 * (m : ℝ)) := by
            rw [← Real.rpow_intCast, ← Real.rpow_add hq_pos, Real.rpow_def_of_pos hq_pos]
            congr 1; dsimp only [c_u0]; push_cast; ring
          calc (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) / stabCard *
                (typicalWitnessCount U m p L Q δ : ℝ) *
                (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ)
              ≤ (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) / stabCard *
                (C₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a)) *
                (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ) := by gcongr
            _ ≤ C_gl * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ)) := by
                have : (Fintype.card (Matrix.GeneralLinearGroup (Fin L) 𝔽) : ℝ) / stabCard *
                    (C₁ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) * (m : ℝ) ^ (-a)) *
                    (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ) =
                    C_gl * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * H) *
                    (Fintype.card 𝔽 : ℝ) ^ (-(d * m * L : ℕ) : ℤ)) * (m : ℝ) ^ (-a) := by
                  dsimp only [C_gl]; ring
                rw [this]; exact mul_le_of_le_one_right (by positivity) hma_le1
            _ = C_gl * Real.exp (-2 * c_u0 * (m : ℝ)) := by rw [hpow]
        have hm_e4' : m_e4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
        have h4 := hme4 m hm_e4'
        have hc0_u0 : Real.exp (-c_u0 * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
          have hle : c₀ ≤ c_u0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
          exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_pos.le; linarith)
        have hexp2 : Real.exp (-2 * c_u0 * (m : ℝ)) = Real.exp (-c_u0 * (m : ℝ)) * Real.exp (-c_u0 * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-lam') - (1 - u₀) ^ ℳ.card
            ≤ (ℳ.card : ℝ) * u₀ ^ 2 := by simpa [lam', neg_mul] using h1.2
          _ = lam' * u₀ := by dsimp only [lam']; ring
          _ ≤ (ε * (m : ℝ)) * (C_gl * Real.exp (-2 * c_u0 * (m : ℝ))) :=
              mul_le_mul (hlam'_le.trans hk_lam) hu₀_bd hu₀_nn (by positivity)
          _ = (ε * C_gl) * (((m : ℝ) ^ (1 : ℝ) * Real.exp (-c_u0 * (m : ℝ))) * Real.exp (-c_u0 * (m : ℝ))) := by
              rw [Real.rpow_one, hexp2]; ring
          _ ≤ (ε * C_gl) * (1 * Real.exp (-c₀ * (m : ℝ))) := by gcongr
          _ = ε * C_gl * Real.exp (-c₀ * (m : ℝ)) := by ring
      have hexp_lam_diff : |Real.exp (-lam') - Real.exp (-lambdaParam U m p L k)| ≤
          |lambdaParam U m p L k - lam'| := by
        -- `|e^{-x} - e^{-y}| ≤ |y - x|` for `0 ≤ x ≤ y` (since `1 - e^{-(y-x)} ≤ y - x` and `e^{-x} ≤ 1`)
        have hlam'_nn : 0 ≤ lam' := by dsimp only [lam']; positivity
        have hdiff_nn : 0 ≤ lambdaParam U m p L k - lam' := by linarith
        have hge : Real.exp (-lambdaParam U m p L k) ≤ Real.exp (-lam') := Real.exp_le_exp.mpr (by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hdiff_nn]
        have h1 : Real.exp (-lam') - Real.exp (-lambdaParam U m p L k) =
            Real.exp (-lam') * (1 - Real.exp (-(lambdaParam U m p L k - lam'))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [h1]
        have h2 : 1 - Real.exp (-(lambdaParam U m p L k - lam')) ≤ lambdaParam U m p L k - lam' := by
          linarith [Real.add_one_le_exp (-(lambdaParam U m p L k - lam'))]
        have h3 : Real.exp (-lam') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc Real.exp (-lam') * (1 - Real.exp (-(lambdaParam U m p L k - lam')))
            ≤ 1 * (lambdaParam U m p L k - lam') := mul_le_mul h3 h2
              (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(lambdaParam U m p L k - lam') ≤ 0)]) zero_le_one
          _ = lambdaParam U m p L k - lam' := one_mul _
      -- Combine all triangle-inequality pieces!
      have hc0_sr : Real.exp (-c_sr * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
        have hle : c₀ ≤ c_sr := (min_le_left _ _).trans (min_le_left _ _)
        exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_pos.le; linarith)
      have hc0_atyp : Real.exp (-(c_atyp / 2) * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
        have hle : c₀ ≤ c_atyp / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_pos.le; linarith)
      have hc0_inj : Real.exp (-c_inj * (m : ℝ)) ≤ Real.exp (-c₀ * (m : ℝ)) := by
        have hle : c₀ ≤ c_inj := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_pos.le; linarith)
      have hsr := hsr_bd m (by omega) k hk_dm hk_win
      have htri1 := abs_sub_le (listDecodableProb U m p L k)
        (∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0)
        (Real.exp (-lambdaParam U m p L k))
      have htri2 := abs_sub_le
        (∑ G : RandLinMap U k m, if ∀ S ∈ ℳ, ¬ IsHit U p Q δ G S then unifRandLinMap U k m G else 0)
        ((1 - u₀) ^ ℳ.card)
        (Real.exp (-lambdaParam U m p L k))
      have htri3 := abs_sub_le ((1 - u₀) ^ ℳ.card) (Real.exp (-lam')) (Real.exp (-lambdaParam U m p L k))
      rw [abs_sub_comm ((1 - u₀) ^ ℳ.card) (Real.exp (-lam'))] at htri3
      have hexp_ge2 : (2 : ℝ) ≤ 2 * Real.exp 1 := by
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; linarith
      have hsum_le : (2 * Real.exp (-c_inj * (m : ℝ)) + C_sr * Real.exp (-c_sr * (m : ℝ)) +
          2 * (Fintype.card (QuotD U (L + 1)) : ℝ) * Real.exp (-(c_atyp / 2) * (m : ℝ))) +
          2 * Real.exp (-c₀ * (m : ℝ)) + ε * C_gl * Real.exp (-c₀ * (m : ℝ)) +
          (2 * (Fintype.card (QuotD U (L + 1)) : ℝ) + C_lam + (L : ℝ) * (Fintype.card 𝔽 : ℝ) ^ L * ε) *
            Real.exp (-c₀ * (m : ℝ)) ≤ C₀ * Real.exp (-c₀ * (m : ℝ)) := by
        dsimp only [C₀]
        nlinarith [Real.exp_pos (-c₀ * (m : ℝ))]
      linarith
  obtain ⟨C₀, m₃, hC₀_pos, hm₃_ge, hbelow⟩ := hbelow_kstar
  -- Step C: Construct `k_*` for every large `m`, extend Theorem 1 to ALL `0 ≤ k ≤ d m`, AND prove Theorem 2!
  -- Choose `m₄ ≥ m₃` so that:
  -- 1. `lambdaParam U m p L 0 ≤ ε * m` (so `k_*` exists in `[0, d m]`),
  -- 2. `lambdaParam U m p L (d * m) > ε * m` (so `k_* < d * m`, hence `lambdaParam U m p L (k_* + 1) > ε * m`,
  --    giving `lambdaParam U m p L k_* > ε * m / q^L`!),
  -- 3. `C₀ * exp(-c₀ * m) < exp(-ε * m)` (since `ε ≤ c₀ / 2`, so `listDecodableProb U m p L k_* > 0`!).
  have hm4_ex : ∃ m₄ : ℕ, m₃ ≤ m₄ ∧ ∀ m ≥ m₄,
      lambdaParam U m p L 0 ≤ ε * (m : ℝ) ∧
      ε * (m : ℝ) < lambdaParam U m p L (d * m) ∧
      C₀ * Real.exp (-c₀ * (m : ℝ)) < Real.exp (-ε * (m : ℝ)) := by
    -- All three hold for large `m` since `λ_0 = O(q^{-L K}) → 0`, `λ_{dm} = Ω(q^{m H} m^{-a}) → ∞`,
    -- and `C₀ exp(-(c₀ - ε) m) ≤ C₀ exp(-(c₀/2) m) → 0`!
    have ht1 : Filter.Tendsto (fun m : ℕ => C₀ * Real.exp (-(c₀ / 2) * (m : ℝ))) Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c₀ / 2) (by positivity)
      simpa [Real.rpow_zero, neg_mul] using (h.comp tendsto_natCast_atTop_atTop).const_mul C₀
    obtain ⟨m_a, hma⟩ := (Metric.tendsto_atTop.mp ht1) 1 one_pos
    have ht2 : Filter.Tendsto (fun m : ℕ => C_lam * Real.exp (-c_half * (m : ℝ))) Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c_half hc_half_pos
      simpa [Real.rpow_zero, neg_mul] using (h.comp tendsto_natCast_atTop_atTop).const_mul C_lam
    obtain ⟨m_b, hmb⟩ := (Metric.tendsto_atTop.mp ht2) ε hε_pos
    let c_top : ℝ := H * Real.log (Fintype.card 𝔽 : ℝ) / 2
    have hc_top_pos : 0 < c_top := by positivity
    have ht3 : Filter.Tendsto (fun m : ℕ => (ε / c_lam) * (m : ℝ) ^ (a + 1) * Real.exp (-2 * c_top * (m : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) (2 * c_top) (by positivity)
      simpa [neg_mul, mul_assoc] using (h.comp tendsto_natCast_atTop_atTop).const_mul (ε / c_lam)
    obtain ⟨m_c, hmc⟩ := (Metric.tendsto_atTop.mp ht3) 1 one_pos
    refine ⟨max m₃ (max m_a (max m_b (max m_c 2))), le_max_left _ _, fun m hm => ?_⟩
    have hm_m3 : m₃ ≤ m := le_trans (le_max_left _ _) hm
    have hm_m2 : m₂ ≤ m := le_trans hm₃_ge hm_m3
    have hm_m0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) hm₂_ge) hm_m2
    have hm_ma : m_a ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm_mb : m_b ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
    have hm_mc : m_c ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm
    have hm_ge2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm
    have hm_pos : (0 : ℝ) < m := by positivity
    obtain ⟨_, _, _, hhalf_le_K⟩ := hkstar_win m hm_m2
    refine ⟨?_, ?_, ?_⟩
    · -- `lambdaParam U m p L 0 ≤ ε * m`
      have hhi := (hlam_bounds m hm_m0 0).2
      have hq_exp : (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * ((0 : ℝ) - thresholdDim U L p m)) ≤
          Real.exp (-c_half * (m : ℝ)) := by
        rw [Real.rpow_def_of_pos hq_pos]
        apply Real.exp_le_exp.mpr
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
        have hprod_pos : 0 < (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) := mul_pos hm_pos hmargin
        have h1 : (L : ℝ) * ((0 : ℝ) - thresholdDim U L p m) ≤ -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 2) := by
          have ha := mul_le_mul_of_nonneg_right hL1 (by linarith : 0 ≤ (m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 2)
          have hb := mul_le_mul_of_nonneg_left hhalf_le_K hL_pos.le
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hlogq_pos.le
        have h3 : Real.log (Fintype.card 𝔽 : ℝ) * -((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) / 2) = -4 * c_half * (m : ℝ) := by
          dsimp only [c_half]; ring
        have h4 : 0 ≤ c_half * (m : ℝ) := mul_nonneg hc_half_pos.le hm_pos.le
        linarith
      have hmb_m := hmb m hm_mb
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmb_m
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      calc lambdaParam U m p L 0
          ≤ C_lam * Real.exp (-c_half * (m : ℝ)) := by simpa using hhi.trans (mul_le_mul_of_nonneg_left hq_exp hClam_pos.le)
        _ ≤ ε := hmb_m.le
        _ ≤ ε * (m : ℝ) := le_mul_of_one_le_right hε_pos.le hm1
    · -- `ε * m < lambdaParam U m p L (d * m)`
      have hlo := (hlam_bounds m hm_m0 (d * m)).1
      have hmc_m := hmc m hm_mc
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmc_m
      have hpow_dm : (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * (((d * m : ℕ) : ℝ) - thresholdDim U L p m)) =
          (m : ℝ) ^ (-a) * Real.exp (2 * c_top * (m : ℝ)) := by
        unfold thresholdDim; rw [← hH_eq]
        have h1 : (L : ℝ) * (((d * m : ℕ) : ℝ) - ((m : ℝ) * ((d : ℝ) - H / (L : ℝ)) + (a / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ))) =
            -a * logq (Fintype.card 𝔽) (m : ℝ) + (m : ℝ) * H := by
          push_cast; dsimp only [d, a]; field_simp [hL_pos.ne']; ring
        rw [h1, Real.rpow_add hq_pos]
        congr 1
        · rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hm_pos]
          congr 1; unfold logq; field_simp [hlogq_pos.ne']
        · rw [Real.rpow_def_of_pos hq_pos]; congr 1; dsimp only [c_top]; ring
      rw [hpow_dm] at hlo
      have hmul_pos : 0 < c_lam * (m : ℝ) ^ (-a) * Real.exp (2 * c_top * (m : ℝ)) := by positivity
      have hlt1 : ε * (m : ℝ) < c_lam * ((m : ℝ) ^ (-a) * Real.exp (2 * c_top * (m : ℝ))) := by
        have hstep := mul_lt_mul_of_pos_right hmc_m hmul_pos
        have hsimp : (ε / c_lam) * (m : ℝ) ^ (a + 1) * Real.exp (-2 * c_top * (m : ℝ)) *
            (c_lam * (m : ℝ) ^ (-a) * Real.exp (2 * c_top * (m : ℝ))) = ε * (m : ℝ) := by
          have hexp_c : Real.exp (-2 * c_top * (m : ℝ)) * Real.exp (2 * c_top * (m : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          have hma_c : (m : ℝ) ^ (a + 1) * (m : ℝ) ^ (-a) = (m : ℝ) := by
            rw [← Real.rpow_add hm_pos, show a + 1 + -a = 1 by ring, Real.rpow_one]
          calc _ = (ε / c_lam * c_lam) * ((m : ℝ) ^ (a + 1) * (m : ℝ) ^ (-a)) *
                (Real.exp (-2 * c_top * (m : ℝ)) * Real.exp (2 * c_top * (m : ℝ))) := by ring
            _ = ε * (m : ℝ) := by rw [div_mul_cancel₀ _ hclam_pos.ne', hma_c, hexp_c, mul_one]
        linarith
      linarith
    · -- `C₀ * exp(-c₀ * m) < exp(-ε * m)`
      have hma_m := hma m hm_ma
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hma_m
      have h1 : C₀ * Real.exp (-c₀ * (m : ℝ)) ≤ C₀ * Real.exp (-(c₀ / 2) * (m : ℝ)) * Real.exp (-ε * (m : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        gcongr; nlinarith
      have h2 : C₀ * Real.exp (-(c₀ / 2) * (m : ℝ)) * Real.exp (-ε * (m : ℝ)) < 1 * Real.exp (-ε * (m : ℝ)) :=
        mul_lt_mul_of_pos_right hma_m (Real.exp_pos _)
      linarith
  obtain ⟨m₄, hm₄_ge, hm₄_props⟩ := hm4_ex
  -- Now package all three conclusions!
  let c_final : ℝ := min (ε / ((Fintype.card 𝔽 : ℝ) ^ L)) c₀
  have hc_final_pos : 0 < c_final := lt_min (by positivity) hc₀_pos
  -- Bound `|listDecodableProb - exp(-lambdaParam)| ≤ C_err * exp(-c_final * m)` for ALL `m ≥ 1` and `k ≤ d m`!
  let C_err : ℝ := max (C₀ + 2) (2 * Real.exp (c_final * (m₄ : ℝ)))
  refine ⟨⟨c_final, C_err, hc_final_pos, by positivity, ?_⟩,
    ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, fun m hm => ⟨(hWm m hm).1.trans (hWm m hm).2.1, (hWm m hm).2.2.1⟩⟩, ?_⟩
  · intro m hm k hk_dm
    by_cases hm_big : m₄ ≤ m
    · by_cases hk_lam : lambdaParam U m p L k ≤ ε * (m : ℝ)
      · have h1 := hbelow m (le_trans hm₄_ge hm_big) k hk_dm hk_lam
        have h2 : Real.exp (-c₀ * (m : ℝ)) ≤ Real.exp (-c_final * (m : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right (ε / ((Fintype.card 𝔽 : ℝ) ^ L)) c₀])
        have hC : C₀ ≤ C_err := le_trans (by linarith) (le_max_left _ _)
        calc |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)|
            ≤ C₀ * Real.exp (-c₀ * (m : ℝ)) := h1
          _ ≤ C_err * Real.exp (-c_final * (m : ℝ)) := by gcongr
      · -- `k > k_*`: monotonicity from `k_*`!
        push Not at hk_lam
        obtain ⟨hlam0, hlam_dm, _⟩ := hm₄_props m hm_big
        -- Define `k_*` as the largest integer in `[0, d m]` with `lambdaParam U m p L k_* ≤ ε * m`
        let S_k := (Finset.range (d * m + 1)).filter fun j => lambdaParam U m p L j ≤ ε * (m : ℝ)
        have hSk_ne : S_k.Nonempty := ⟨0, mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hlam0⟩⟩
        let k_star : ℕ := S_k.max' hSk_ne
        have hkstar_mem : k_star ∈ S_k := Finset.max'_mem S_k hSk_ne
        have hkstar_dm : k_star ≤ d * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hkstar_mem).1)
        have hkstar_lam : lambdaParam U m p L k_star ≤ ε * (m : ℝ) := (mem_filter.mp hkstar_mem).2
        have hkstar_lt_k : k_star < k := by
          by_contra hle; push Not at hle
          -- `lambdaParam` is monotone in `k`!
          have hmono : lambdaParam U m p L k ≤ lambdaParam U m p L k_star := by
            unfold lambdaParam
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                have hle_r : (k : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hle
                have := mul_le_mul_of_nonneg_left hle_r hL_pos.le
                linarith))
              (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          linarith
        have hkstar_lt_dm : k_star < d * m := lt_of_lt_of_le hkstar_lt_k hk_dm
        -- By maximality of `k_star`, `lambdaParam U m p L (k_star + 1) > ε * m`,
        -- hence `lambdaParam U m p L k_star > ε * m / q^L`!
        have hkstar_lo : ε * (m : ℝ) / ((Fintype.card 𝔽 : ℝ) ^ L) < lambdaParam U m p L k_star := by
          have hnot_mem : k_star + 1 ∉ S_k := fun h => by
            have := Finset.le_max' S_k (k_star + 1) h; omega
          have hgt : ε * (m : ℝ) < lambdaParam U m p L (k_star + 1) := by
            by_contra hle; push Not at hle
            exact hnot_mem (mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
          have hstep : lambdaParam U m p L (k_star + 1) =
              ((Fintype.card 𝔽 : ℝ) ^ L) * lambdaParam U m p L k_star := by
            unfold lambdaParam
            rw [← Real.rpow_natCast (Fintype.card 𝔽 : ℝ) L]
            have h1 : (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * (((d * m : ℕ) : ℝ) - ((k_star + 1 : ℕ) : ℝ))) =
                (Fintype.card 𝔽 : ℝ) ^ (L : ℝ) *
                  (Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * (((d * m : ℕ) : ℝ) - (k_star : ℝ))) := by
              rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
            rw [h1]; ring
          rw [hstep] at hgt
          rw [div_lt_iff₀ (by positivity)]; linarith [hgt]
        have hld_mono : listDecodableProb U m p L k ≤ listDecodableProb U m p L k_star :=
          listDecodableProb_antitone U p hkstar_lt_k.le hk_dm
        have hld_nn : 0 ≤ listDecodableProb U m p L k :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hbd_kstar := hbelow m (le_trans hm₄_ge hm_big) k_star hkstar_dm hkstar_lam
        have hld_kstar_le : listDecodableProb U m p L k_star ≤
            Real.exp (-lambdaParam U m p L k_star) + C₀ * Real.exp (-c₀ * (m : ℝ)) := by
          linarith [(abs_le.mp hbd_kstar).2]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hexp_k_le : Real.exp (-lambdaParam U m p L k) ≤ Real.exp (-c_final * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : c_final ≤ ε / ((Fintype.card 𝔽 : ℝ) ^ L) := min_le_left _ _
          have h2 : lambdaParam U m p L k_star ≤ lambdaParam U m p L k := by
            unfold lambdaParam
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by
                have hle_r : (k_star : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkstar_lt_k.le
                have := mul_le_mul_of_nonneg_left hle_r hL_pos.le
                linarith))
              (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          have h3 := mul_le_mul_of_nonneg_right h1 hm_nn
          have h4 : ε / (Fintype.card 𝔽 : ℝ) ^ L * (m : ℝ) = ε * (m : ℝ) / (Fintype.card 𝔽 : ℝ) ^ L := by ring
          linarith
        have hexp_ks_le : Real.exp (-lambdaParam U m p L k_star) ≤ Real.exp (-c_final * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : c_final ≤ ε / ((Fintype.card 𝔽 : ℝ) ^ L) := min_le_left _ _
          have h3 := mul_le_mul_of_nonneg_right h1 hm_nn
          have h4 : ε / (Fintype.card 𝔽 : ℝ) ^ L * (m : ℝ) = ε * (m : ℝ) / (Fintype.card 𝔽 : ℝ) ^ L := by ring
          linarith
        have hc0_le : Real.exp (-c₀ * (m : ℝ)) ≤ Real.exp (-c_final * (m : ℝ)) := by
          have hle : c_final ≤ c₀ := min_le_right _ _
          exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_nn; linarith)
        have hC : C₀ + 2 ≤ C_err := le_max_left _ _
        have hmul1 : C₀ * Real.exp (-c₀ * (m : ℝ)) ≤ C₀ * Real.exp (-c_final * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hc0_le hC₀_pos.le
        have hmul2 : (C₀ + 2) * Real.exp (-c_final * (m : ℝ)) ≤ C_err * Real.exp (-c_final * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [abs_le]
        constructor
        · linarith [Real.exp_pos (-lambdaParam U m p L k), Real.exp_pos (-c_final * (m : ℝ))]
        · linarith [Real.exp_pos (-lambdaParam U m p L k), Real.exp_pos (-c_final * (m : ℝ))]
    · -- Small `m < m₄`: trivial bound `|p - e^{-λ}| ≤ 2 ≤ C_err * exp(-c_final * m)`!
      have hld_nn : 0 ≤ listDecodableProb U m p L k :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hld_le1 : listDecodableProb U m p L k ≤ 1 := by
        unfold listDecodableProb
        by_cases h0 : (kSubspaces U m k).card = 0
        · simp [h0]
        · rw [div_le_one (by positivity)]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hexp_nn : 0 ≤ Real.exp (-lambdaParam U m p L k) := (Real.exp_pos _).le
      have hexp_le1 : Real.exp (-lambdaParam U m p L k) ≤ 1 := by
        have hlam_nn : 0 ≤ lambdaParam U m p L k := by unfold lambdaParam; positivity
        exact Real.exp_le_one_iff.mpr (by linarith)
      have habs2 : |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hC_ge : 2 * Real.exp (c_final * (m₄ : ℝ)) ≤ C_err := le_max_right _ _
      have hm_le : (m : ℝ) ≤ (m₄ : ℝ) := by exact_mod_cast (show m ≤ m₄ by omega)
      have h2_le : 2 ≤ 2 * Real.exp (c_final * (m₄ : ℝ)) * Real.exp (-c_final * (m : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        have : 1 ≤ Real.exp (c_final * (m₄ : ℝ) + -c_final * (m : ℝ)) := Real.one_le_exp (by nlinarith)
        linarith
      exact habs2.trans (h2_le.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le))
  · -- Existence beyond the random median (Theorem 2)!
    let C_ex : ℝ := 1 + |logq (Fintype.card 𝔽) (C_lam / ε)| / (L : ℝ) + 1
    refine ⟨C_ex, m₄, by omega, fun m hm => ?_⟩
    obtain ⟨hlam0, hlam_dm, hpos_gap⟩ := hm₄_props m hm
    let S_k := (Finset.range (d * m + 1)).filter fun j => lambdaParam U m p L j ≤ ε * (m : ℝ)
    have hSk_ne : S_k.Nonempty := ⟨0, mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hlam0⟩⟩
    let k_star : ℕ := S_k.max' hSk_ne
    have hkstar_mem : k_star ∈ S_k := Finset.max'_mem S_k hSk_ne
    have hkstar_dm : k_star ≤ d * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hkstar_mem).1)
    have hkstar_lam : lambdaParam U m p L k_star ≤ ε * (m : ℝ) := (mem_filter.mp hkstar_mem).2
    have hbd := hbelow m (le_trans hm₄_ge hm) k_star hkstar_dm hkstar_lam
    have hld_pos : 0 < listDecodableProb U m p L k_star := by
      have h1 : Real.exp (-ε * (m : ℝ)) ≤ Real.exp (-lambdaParam U m p L k_star) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [(abs_le.mp hbd).1]
    -- Since `listDecodableProb U m p L k_star > 0`, there exists a list-decodable `k_star`-subspace `C`!
    have hfilt_ne : ((kSubspaces U m k_star).filter fun C => IsSubcodeListDecodable C p L).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; unfold listDecodableProb at hld_pos; rw [hemp] at hld_pos; simp at hld_pos
    rcases hfilt_ne with ⟨C, hC⟩
    refine ⟨C, (mem_filter.mp hC).2, ?_⟩
    have hCdim : Module.finrank 𝔽 C = k_star := (mem_filter.mp (mem_filter.mp hC).1).2
    rw [hCdim]
    -- Lower bound `k_star ≥ m(d - H/L) + ((a + 1)/L) log_q m - C_ex` from `lambdaParam (k_star + 1) > ε * m`!
    have hkstar_lt_dm : k_star < d * m := by
      by_contra hge; push Not at hge
      have heq : k_star = d * m := le_antisymm hkstar_dm hge
      rw [heq] at hkstar_lam; linarith
    have hgt : ε * (m : ℝ) < lambdaParam U m p L (k_star + 1) := by
      by_contra hle; push Not at hle
      have hmem : k_star + 1 ∈ S_k := mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := Finset.le_max' S_k (k_star + 1) hmem; omega
    have hm_m0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) hm₂_ge) (le_trans hm₃_ge (le_trans hm₄_ge hm))
    have hhi := (hlam_bounds m hm_m0 (k_star + 1)).2
    have hq_gt : (ε / C_lam) * (m : ℝ) < (Fintype.card 𝔽 : ℝ) ^ ((L : ℝ) * (((k_star + 1 : ℕ) : ℝ) - thresholdDim U L p m)) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hClam_pos]; linarith
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlog := Real.log_lt_log (by positivity) hq_gt
    rw [Real.log_mul (by positivity) hm_pos.ne', Real.log_rpow hq_pos] at hlog
    have hdiv := div_lt_div_of_pos_right hlog hlogq_pos
    rw [add_div, mul_div_cancel_right₀ _ hlogq_pos.ne'] at hdiv
    have hlog_inv : logq (Fintype.card 𝔽) (ε / C_lam) = -logq (Fintype.card 𝔽) (C_lam / ε) := by
      unfold logq; rw [Real.log_div hε_pos.ne' hClam_pos.ne', Real.log_div hClam_pos.ne' hε_pos.ne']; ring
    have hstep : (k_star : ℝ) + 1 - thresholdDim U L p m >
        (logq (Fintype.card 𝔽) (m : ℝ) - logq (Fintype.card 𝔽) (C_lam / ε)) / (L : ℝ) := by
      rw [gt_iff_lt, div_lt_iff₀ hL_pos]
      have hrew : Real.log (ε / C_lam) / Real.log (Fintype.card 𝔽 : ℝ) = -logq (Fintype.card 𝔽) (C_lam / ε) := hlog_inv
      have hrew2 : Real.log (m : ℝ) / Real.log (Fintype.card 𝔽 : ℝ) = logq (Fintype.card 𝔽) (m : ℝ) := rfl
      rw [hrew, hrew2] at hdiv; push_cast at hdiv; linarith
    unfold thresholdDim at hstep; rw [← hH_eq] at hstep
    have habs : logq (Fintype.card 𝔽) (C_lam / ε) ≤ |logq (Fintype.card 𝔽) (C_lam / ε)| := le_abs_self _
    have hdiv_le : logq (Fintype.card 𝔽) (C_lam / ε) / (L : ℝ) ≤ |logq (Fintype.card 𝔽) (C_lam / ε)| / (L : ℝ) :=
      div_le_div_of_nonneg_right habs hL_pos.le
    dsimp only [C_ex, d, a] at hstep ⊢
    have halg : ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) =
        (parityExp (Fintype.card 𝔽) L / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) +
        logq (Fintype.card 𝔽) (m : ℝ) / (L : ℝ) := by ring
    rw [halg]
    have hsub_div : (logq (Fintype.card 𝔽) (m : ℝ) - logq (Fintype.card 𝔽) (C_lam / ε)) / (L : ℝ) =
        logq (Fintype.card 𝔽) (m : ℝ) / (L : ℝ) - logq (Fintype.card 𝔽) (C_lam / ε) / (L : ℝ) := by ring
    rw [hsub_div] at hstep
    linarith

/-! ### Main Theorems 1, 2, 3 -/

/-- **Theorem 1 (`thm:poisson`, large-`L` regime)**: Exponentially accurate uniform Poisson law
and `W_m = Θ(q^{m H} m^{-a})` for every fixed `(q, U, p)` and all `L ≥ L_0(q, U, p)`. -/
theorem thm_poisson_large_L {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∃ (c C_err : ℝ), 0 < c ∧ 0 < C_err ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ Module.finrank 𝔽 U * m →
        |listDecodableProb U m p L k - Real.exp (-lambdaParam U m p L k)| ≤ C_err * Real.exp (-c * (m : ℝ))) ∧
      (∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀,
        c₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L + 1) p)) *
          (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L) ≤ (witnessCount U m p L : ℝ) ∧
        (witnessCount U m p L : ℝ) ≤
          C₁ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L + 1) p)) *
            (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L)) := by
  obtain ⟨z_star, t₀, c₃, C₃, _, _, _, _, _, huniq, hasymp, _⟩ := lem_Q_tilt_asymp U hU hd hp0 hp1
  obtain ⟨L_pg, hLpg_ge, hpg⟩ := lem_proj_gap U hU hd hp0 hp1
  obtain ⟨L_sr, hLsr_ge, hsr⟩ := prop_smaller_rank U hU hd hp0 hp1
  let L₀ : ℕ := max (max t₀ L_pg) (max L_sr 2)
  refine ⟨L₀, by omega, fun L hL => ?_⟩
  have hL_ge2 : 2 ≤ L := by omega
  have ht_ge : t₀ ≤ L + 1 := by omega
  obtain ⟨z_t, ⟨⟨hz0, hz1⟩, hmean, hH_eq, _⟩, huniq_t⟩ := huniq (L + 1) ht_ge
  obtain ⟨_, hH_div_pos, hH_lt⟩ := hasymp (L + 1) ht_ge
  have hH_pos : 0 < saddleEntropy U (L + 1) p := by
    have h1 : 0 < saddleEntropy U (L + 1) p / (L : ℝ) := by simpa [show L + 1 - 1 = L by omega] using hH_div_pos
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < L)).mp h1
  obtain ⟨z_pg, hzpg_mem, hmean_pg, hpg_L⟩ := hpg L (by omega)
  -- By uniqueness of the saddle minimizer, `z_pg = z_t`!
  -- Actually `huniq_t` gives uniqueness of `z` with `mean = (L+1) b p` via strict monotonicity of `minorityTilt_mean`!
  have hz_eq : z_pg = z_t := by
    have hmono := (minorityTilt_mean_strictMono (t := L + 1) (by omega) U hd).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hmono (Real.log_lt_log hzpg_mem.1 hlt)
      dsimp only at h1
      rw [Real.exp_log hzpg_mem.1, Real.exp_log hz0] at h1; linarith
    · have h1 := hmono (Real.log_lt_log hz0 hgt)
      dsimp only at h1
      rw [Real.exp_log hz0, Real.exp_log hzpg_mem.1] at h1; linarith
  rw [hz_eq] at hpg_L
  obtain ⟨c_sr, hc_sr, hsr_window⟩ := hsr L (by omega)
  obtain ⟨C_sr, hC_sr, hsr_bound⟩ := hsr_window 2 (by norm_num)
  have hcore := thm_poisson_and_existence_core hL_ge2 U hd hp0 hz0 hz1 hmean hH_eq rfl hH_pos
    (by have h1 : saddleEntropy U (L + 1) p / (L : ℝ) < (Module.finrank 𝔽 U : ℝ) := by
          simpa [show L + 1 - 1 = L by omega] using hH_lt
        exact (div_lt_iff₀ (by positivity)).mp h1)
    hpg_L ⟨c_sr, C_sr, hc_sr, hC_sr, hsr_bound⟩
  exact ⟨hcore.1, hcore.2.1⟩

/-- **Theorem 1 (`thm:poisson`, binary `L = 2`)** and **Theorem 2 (`thm:existence`, binary `L = 2`)**. -/
theorem thm_poisson_and_existence_binary_L2 (hq2 : Fintype.card 𝔽 = 2)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 4) :
    let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    (∃ (c C_err : ℝ), 0 < c ∧ 0 < C_err ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ m →
      |listDecodableProb U m p 2 k - Real.exp (-lambdaParam U m p 2 k)| ≤ C_err * Real.exp (-c * (m : ℝ))) ∧
    (∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      c₁ * ((2 : ℝ) ^ ((m : ℝ) * saddleEntropy U 3 p)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (witnessCount U m p 2 : ℝ) ∧
      (witnessCount U m p 2 : ℝ) ≤
        C₁ * ((2 : ℝ) ^ ((m : ℝ) * saddleEntropy U 3 p)) * (m : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∃ (C_ex : ℝ) (m_ex : ℕ), 1 ≤ m_ex ∧ ∀ m ≥ m_ex,
      ∃ C : Submodule 𝔽 (Fin m → U),
        IsSubcodeListDecodable C p 2 ∧
        (m : ℝ) * (1 - saddleEntropy U 3 p / 2) + (5 / 4 : ℝ) * logq 2 (m : ℝ) - C_ex ≤
          (Module.finrank 𝔽 C : ℝ)) := by
  intro U
  have hd : 0 < Module.finrank 𝔽 U := by rw [finrank_top, Module.finrank_fin_fun 𝔽]; omega
  have hU_dim : Module.finrank 𝔽 U = 1 := by rw [finrank_top, Module.finrank_fin_fun 𝔽]
  obtain ⟨_, ⟨hz0, hz1⟩, hmean, _, hH_eq, _, hH_pos, hH_lt, hpg, hno_sr⟩ := prop_small_L2 hq2 hp0 hp1
  have hsr : ∃ (c_sr C_sr : ℝ), 0 < c_sr ∧ 0 < C_sr ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ Module.finrank 𝔽 U * m →
        (k : ℝ) ≤ thresholdDim U 2 p m + 2 * logq (Fintype.card 𝔽) (m : ℝ) →
        (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := 2) U p C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤ C_sr * Real.exp (-c_sr * (m : ℝ)) := by
    refine ⟨1, 1, one_pos, one_pos, fun m _ k _ _ => ?_⟩
    have hemp : (kSubspaces U m k).filter (fun C => HasSmallerRankList (L := 2) U p C) = ∅ := by
      ext C; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _; exact hno_sr m C
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have hcore := thm_poisson_and_existence_core (L := 2) le_rfl U hd hp0 hz0 hz1
    (by simpa using hmean) (by simpa [hq2] using hH_eq) rfl hH_pos (by simpa [hU_dim] using hH_lt)
    hpg hsr
  have hpar2 : parityExp (Fintype.card 𝔽) 2 = 3 / 2 := by
    unfold parityExp; simp [hq2]
  have hq2_real : (Fintype.card 𝔽 : ℝ) = 2 := by exact_mod_cast hq2
  refine ⟨?_, ?_, ?_⟩
  · rcases hcore.1 with ⟨c, C_err, hc, hC, hbd⟩
    exact ⟨c, C_err, hc, hC, fun m hm k hk => hbd m hm k (by rwa [hU_dim, one_mul])⟩
  · rcases hcore.2.1 with ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hbd⟩
    refine ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, fun m hm => ?_⟩
    simpa [hq2_real, hpar2] using hbd m hm
  · rcases hcore.2.2 with ⟨C_ex, m_ex, hm_ex, hbd⟩
    refine ⟨C_ex, m_ex, hm_ex, fun m hm => ?_⟩
    rcases hbd m hm with ⟨C, hld, hdim⟩
    refine ⟨C, hld, ?_⟩
    rw [hpar2, hq2, hU_dim] at hdim
    norm_num at hdim ⊢
    exact hdim

/-- **Theorem 1 (`thm:poisson`, binary `L = 3`)** and **Theorem 2 (`thm:existence`, binary `L = 3`)**. -/
theorem thm_poisson_and_existence_binary_L3 (hq2 : Fintype.card 𝔽 = 2)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 5 / 16) :
    let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    (∃ (c C_err : ℝ), 0 < c ∧ 0 < C_err ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ m →
      |listDecodableProb U m p 3 k - Real.exp (-lambdaParam U m p 3 k)| ≤ C_err * Real.exp (-c * (m : ℝ))) ∧
    (∃ (c₁ C₁ : ℝ) (m₀ : ℕ), 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      c₁ * ((2 : ℝ) ^ ((m : ℝ) * saddleEntropy U 4 p)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (witnessCount U m p 3 : ℝ) ∧
      (witnessCount U m p 3 : ℝ) ≤
        C₁ * ((2 : ℝ) ^ ((m : ℝ) * saddleEntropy U 4 p)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ (C_ex : ℝ) (m_ex : ℕ), 1 ≤ m_ex ∧ ∀ m ≥ m_ex,
      ∃ C : Submodule 𝔽 (Fin m → U),
        IsSubcodeListDecodable C p 3 ∧
        (m : ℝ) * (1 - saddleEntropy U 4 p / 3) + (1 / 2 : ℝ) * logq 2 (m : ℝ) - C_ex ≤
          (Module.finrank 𝔽 C : ℝ)) := by
  intro U
  have hd : 0 < Module.finrank 𝔽 U := by rw [finrank_top, Module.finrank_fin_fun 𝔽]; omega
  have hU_dim : Module.finrank 𝔽 U = 1 := by rw [finrank_top, Module.finrank_fin_fun 𝔽]
  obtain ⟨_, ⟨z₄, ⟨⟨hz0, hz1⟩, hmean, hH_eq, _, hH_pos, hH_lt, hpg⟩, _⟩, _, hsr_L3⟩ :=
    prop_small_L3 hq2 hp0 hp1
  have hpar3 : parityExp (Fintype.card 𝔽) 3 = 1 / 2 := by
    unfold parityExp; simp [hq2]; norm_num
  have hq2_real : (Fintype.card 𝔽 : ℝ) = 2 := by exact_mod_cast hq2
  have hsr : ∃ (c_sr C_sr : ℝ), 0 < c_sr ∧ 0 < C_sr ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ Module.finrank 𝔽 U * m →
        (k : ℝ) ≤ thresholdDim U 3 p m + 2 * logq (Fintype.card 𝔽) (m : ℝ) →
        (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := 3) U p C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤ C_sr * Real.exp (-c_sr * (m : ℝ)) := by
    obtain ⟨c', hc', hsr_window⟩ := hsr_L3
    obtain ⟨C', hC', hbd⟩ := hsr_window 2 (by norm_num)
    refine ⟨c', C', hc', hC', fun m hm k hk hk_win => ?_⟩
    exact hbd m hm k (by rwa [hU_dim, one_mul] at hk) (by simpa [hq2, hU_dim] using hk_win)
  have hcore := thm_poisson_and_existence_core (L := 3) (by omega) U hd hp0 hz0 hz1
    (by simpa using hmean) (by simpa [hq2] using hH_eq) rfl hH_pos (by simpa [hU_dim] using hH_lt)
    hpg hsr
  refine ⟨?_, ?_, ?_⟩
  · rcases hcore.1 with ⟨c, C_err, hc, hC, hbd⟩
    exact ⟨c, C_err, hc, hC, fun m hm k hk => hbd m hm k (by rwa [hU_dim, one_mul])⟩
  · rcases hcore.2.1 with ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, hbd⟩
    refine ⟨c₁, C₁, m₀, hc₁, hC₁, hm₀, fun m hm => ?_⟩
    simpa [hq2_real, hpar3] using hbd m hm
  · rcases hcore.2.2 with ⟨C_ex, m_ex, hm_ex, hbd⟩
    refine ⟨C_ex, m_ex, hm_ex, fun m hm => ?_⟩
    rcases hbd m hm with ⟨C, hld, hdim⟩
    refine ⟨C, hld, ?_⟩
    rw [hpar3, hq2, hU_dim] at hdim
    norm_num at hdim ⊢
    exact hdim

/-- **Theorem 2 (`thm:existence`, large-`L` regime)**: Existence beyond the random median
with dimension `≥ m (d - H/L) + ((a + 1)/L) log_q m - O(1)`. -/
theorem thm_existence_large_L {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ (C_ex : ℝ) (m_ex : ℕ), 1 ≤ m_ex ∧ ∀ m ≥ m_ex,
        ∃ C : Submodule 𝔽 (Fin m → U),
          IsSubcodeListDecodable C p L ∧
          (m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - saddleEntropy U (L + 1) p / (L : ℝ)) +
            ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) - C_ex ≤
            (Module.finrank 𝔽 C : ℝ) := by
  obtain ⟨z_star, t₀, c₃, C₃, _, _, _, _, _, huniq, hasymp, _⟩ := lem_Q_tilt_asymp U hU hd hp0 hp1
  obtain ⟨L_pg, _, hpg⟩ := lem_proj_gap U hU hd hp0 hp1
  obtain ⟨L_sr, _, hsr⟩ := prop_smaller_rank U hU hd hp0 hp1
  let L₀ : ℕ := max (max t₀ L_pg) (max L_sr 2)
  refine ⟨L₀, by omega, fun L hL => ?_⟩
  have hL_ge2 : 2 ≤ L := by omega
  obtain ⟨z_t, ⟨⟨hz0, hz1⟩, hmean, hH_eq, _⟩, _⟩ := huniq (L + 1) (by omega)
  obtain ⟨_, hH_div_pos, hH_lt⟩ := hasymp (L + 1) (by omega)
  have hH_pos : 0 < saddleEntropy U (L + 1) p := by
    have h1 : 0 < saddleEntropy U (L + 1) p / (L : ℝ) := by simpa [show L + 1 - 1 = L by omega] using hH_div_pos
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < L)).mp h1
  obtain ⟨z_pg, hzpg_mem, hmean_pg, hpg_L⟩ := hpg L (by omega)
  have hz_eq : z_pg = z_t := by
    have hmono := (minorityTilt_mean_strictMono (t := L + 1) (by omega) U hd).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hmono (Real.log_lt_log hzpg_mem.1 hlt)
      dsimp only at h1
      rw [Real.exp_log hzpg_mem.1, Real.exp_log hz0] at h1; linarith
    · have h1 := hmono (Real.log_lt_log hz0 hgt)
      dsimp only at h1
      rw [Real.exp_log hz0, Real.exp_log hzpg_mem.1] at h1; linarith
  rw [hz_eq] at hpg_L
  obtain ⟨c_sr, hc_sr, hsr_window⟩ := hsr L (by omega)
  obtain ⟨C_sr, hC_sr, hsr_bound⟩ := hsr_window 2 (by norm_num)
  have hcore := thm_poisson_and_existence_core hL_ge2 U hd hp0 hz0 hz1 hmean hH_eq rfl hH_pos
    (by have h1 : saddleEntropy U (L + 1) p / (L : ℝ) < (Module.finrank 𝔽 U : ℝ) := by
          simpa [show L + 1 - 1 = L by omega] using hH_lt
        exact (div_lt_iff₀ (by positivity)).mp h1)
    hpg_L ⟨c_sr, C_sr, hc_sr, hC_sr, hsr_bound⟩
  exact hcore.2.2

set_option maxHeartbeats 1200000 in
/-- **Theorem 3 (`thm:rate`)**: Exact Fixed-`L` Threshold Rate, Super-Entropy Margin, and
Repeated-Block List Size. -/
theorem thm_rate_part1 {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    -- (1a) `H = (L + 1) F + O(e^{-c₃ L})`
    (∃ (L₀ : ℕ) (c₃ C₃ : ℝ), 2 ≤ L₀ ∧ 0 < c₃ ∧ 0 < C₃ ∧ ∀ L ≥ L₀,
      |saddleEntropy U (L + 1) p - ((L + 1 : ℕ) : ℝ) * innerRateExp U p| ≤
        C₃ * Real.exp (-c₃ * (L : ℝ))) ∧
    -- (1b) At rate `(d - F)/b - ε` (for sufficiently small `ε > 0`), worst-case list size lies in
    -- `[L_- + 1, L_+]` with probability `1 - O(e^{-c m})`!
    (∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let F := innerRateExp U p
      let L_plus : ℕ := Nat.floor (F / ((b : ℝ) * ε)) + 2
      let L_minus : ℕ := Nat.ceil (F / ((b : ℝ) * ε)) - 2
      ∃ (c C_err : ℝ), 0 < c ∧ 0 < C_err ∧ ∀ (m : ℕ), 1 ≤ m →
        let k : ℕ := Nat.floor ((((Module.finrank 𝔽 U : ℝ) - F) / (b : ℝ) - ε) * (b * m : ℝ))
        k ≤ Module.finrank 𝔽 U * m ∧
        (1 - C_err * Real.exp (-c * (m : ℝ)) ≤ listDecodableProb U m p L_plus k) ∧
        (listDecodableProb U m p L_minus k ≤ C_err * Real.exp (-c * (m : ℝ)))) := by
  have hb_pos : 0 < b := by
    by_contra hb0; have : b = 0 := by omega
    subst this; have : Module.finrank 𝔽 U ≤ 0 := (Submodule.finrank_le U).trans (by rw [Module.finrank_fin_fun 𝔽])
    omega
  have hb_pos' : (0 : ℝ) < b := by positivity
  obtain ⟨z_star, t₀, c₃, C₃, _, _, ht0, hc₃, hC₃, _, hasymp, _⟩ := lem_Q_tilt_asymp U hU hd hp0 hp1
  obtain ⟨_, ⟨_, _, _, _, hF_pos, _, hF_lt_d⟩, _⟩ := lem_inner_unique_minimizer U hU hd hp0 hp1
  obtain ⟨L_p, hLp_ge, hpois⟩ := thm_poisson_large_L U hU hd hp0 hp1
  constructor
  · refine ⟨max t₀ 2, c₃, C₃ + 1, le_max_right _ _, hc₃, by linarith, fun L hL => ?_⟩
    have h1 := (hasymp (L + 1) (by omega)).1
    have hexp : Real.exp (-c₃ * ((L + 1 : ℕ) : ℝ)) ≤ Real.exp (-c₃ * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith)
    exact h1.trans (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith))
  · -- Choose `ε₀ > 0` small enough that for `0 < ε < ε₀`:
    -- 1. `L_minus ≥ max L_p t₀` and `L_plus ≥ max L_p t₀`,
    -- 2. `C₃ * exp(-c₃ * L_minus) ≤ F / 4`,
    -- 3. `ε < (d - F) / b` (so `k ≥ 0`),
    -- 4. `H(L_minus) / L_minus > F + b * ε` and `H(L_plus) / L_plus < F + b * ε`!
    let F := innerRateExp U p
    have hdF_pos : 0 < (Module.finrank 𝔽 U : ℝ) - F := by linarith
    have htend_c3 : Filter.Tendsto (fun L : ℕ => 2 * C₃ * (L : ℝ) ^ (1 : ℝ) * Real.exp (-c₃ * (L : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c₃ hc₃
      simpa [neg_mul, mul_assoc] using (h.comp tendsto_natCast_atTop_atTop).const_mul (2 * C₃)
    obtain ⟨L_c3, hLc3⟩ := (Metric.tendsto_atTop.mp htend_c3) (F / 2) (by positivity)
    let L_req : ℕ := max (max L_p t₀) (max L_c3 4)
    let ε₀ : ℝ := min (((Module.finrank 𝔽 U : ℝ) - F) / (2 * (b : ℝ)))
      (F / ((b : ℝ) * ((L_req + 4 : ℕ) : ℝ)))
    refine ⟨ε₀, by positivity, fun ε hε0 hε_lt => ?_⟩
    intro F' L_plus L_minus
    have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
    have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
    have hq_gt1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (show 1 < Fintype.card 𝔽 by omega)
    have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
    have hratio_gt : ((L_req + 4 : ℕ) : ℝ) < F / ((b : ℝ) * ε) := by
      have h1 : ε < F / ((b : ℝ) * ((L_req + 4 : ℕ) : ℝ)) := lt_of_lt_of_le hε_lt (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h1 ⊢
      linarith
    have hLm_ge : L_req ≤ L_minus := by
      have h1 : L_req + 4 ≤ Nat.ceil (F / ((b : ℝ) * ε)) := by
        exact_mod_cast (le_trans hratio_gt.le (Nat.le_ceil _))
      change L_req ≤ Nat.ceil (F / ((b : ℝ) * ε)) - 2; omega
    have hLp_ge' : L_req ≤ L_plus := by
      have h1 : L_req + 4 ≤ Nat.floor (F / ((b : ℝ) * ε)) + 1 := by
        have hlt := Nat.lt_floor_add_one (F / ((b : ℝ) * ε))
        have h2 : ((L_req + 4 : ℕ) : ℝ) < ((Nat.floor (F / ((b : ℝ) * ε)) + 1 : ℕ) : ℝ) := by
          push_cast at hratio_gt ⊢; linarith
        exact_mod_cast h2.le
      change L_req ≤ Nat.floor (F / ((b : ℝ) * ε)) + 2; omega
    -- Helper: for any `L ≥ L_req` with `L ≥ F / (2 b ε)`, we have `C₃ * exp(-c₃ * L) < b * ε`
    have hC3_lt_bε : ∀ L : ℕ, L_req ≤ L → F / (2 * (b : ℝ) * ε) ≤ (L : ℝ) →
        C₃ * Real.exp (-c₃ * (L : ℝ)) < (b : ℝ) * ε := by
      intro L hL hL_lo
      have h1 := hLc3 L (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.rpow_one] at h1
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      have h2 : C₃ * Real.exp (-c₃ * (L : ℝ)) < (F / 2) / (2 * (L : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have h3 : (F / 2) / (2 * (L : ℝ)) ≤ (b : ℝ) * ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (b : ℝ) * ε)).mp hL_lo
        linarith
      have hbε_pos : 0 < (b : ℝ) * ε := by positivity
      linarith
    -- Strict rate margins at `L_plus` and `L_minus`!
    have hmargin_plus : saddleEntropy U (L_plus + 1) p / (L_plus : ℝ) < F + (b : ℝ) * ε := by
      have h1 := (hasymp (L_plus + 1) (by omega)).1
      have hLp_gt : F / ((b : ℝ) * ε) + 1 < (L_plus : ℝ) := by
        have := Nat.lt_floor_add_one (F / ((b : ℝ) * ε))
        dsimp only [L_plus, F']; push_cast; linarith
      have hLp_lo : F / (2 * (b : ℝ) * ε) ≤ (L_plus : ℝ) := by
        have hbε_pos : 0 < (b : ℝ) * ε := by positivity
        have : F / (2 * (b : ℝ) * ε) ≤ F / ((b : ℝ) * ε) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hC3_small := hC3_lt_bε L_plus hLp_ge' hLp_lo
      have hexp : Real.exp (-c₃ * ((L_plus + 1 : ℕ) : ℝ)) ≤ Real.exp (-c₃ * (L_plus : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      have hH_hi : saddleEntropy U (L_plus + 1) p < ((L_plus + 1 : ℕ) : ℝ) * F + (b : ℝ) * ε := by
        linarith [(abs_le.mp h1).2, mul_le_mul_of_nonneg_left hexp hC₃]
      have hLp_pos : (0 : ℝ) < L_plus := by positivity
      rw [div_lt_iff₀ hLp_pos]
      have hmul := mul_lt_mul_of_pos_right hLp_gt (by positivity : 0 < (b : ℝ) * ε)
      rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hmul
      push_cast at hH_hi; linarith
    have hmargin_minus : F + (b : ℝ) * ε < saddleEntropy U (L_minus + 1) p / (L_minus : ℝ) := by
      have h1 := (hasymp (L_minus + 1) (by omega)).1
      have hLm_lt : (L_minus : ℝ) < F / ((b : ℝ) * ε) - 1 := by
        have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ F / ((b : ℝ) * ε))
        have h2 : 2 ≤ Nat.ceil (F / ((b : ℝ) * ε)) := by
          have : (2 : ℝ) ≤ F / ((b : ℝ) * ε) :=
            le_trans (by exact_mod_cast (show 2 ≤ L_req + 4 by omega)) hratio_gt.le
          exact_mod_cast (this.trans (Nat.le_ceil _))
        dsimp only [L_minus, F']; rw [Nat.cast_sub h2]; push_cast; linarith
      have hLm_lo : F / (2 * (b : ℝ) * ε) ≤ (L_minus : ℝ) := by
        have h2 : 2 ≤ Nat.ceil (F / ((b : ℝ) * ε)) := by
          have : (2 : ℝ) ≤ F / ((b : ℝ) * ε) :=
            le_trans (by exact_mod_cast (show 2 ≤ L_req + 4 by omega)) hratio_gt.le
          exact_mod_cast (this.trans (Nat.le_ceil _))
        have hge4 : (4 : ℝ) ≤ F / ((b : ℝ) * ε) :=
          le_trans (by exact_mod_cast (show 4 ≤ L_req + 4 by omega)) hratio_gt.le
        have hceil_ge : F / ((b : ℝ) * ε) ≤ (Nat.ceil (F / ((b : ℝ) * ε)) : ℝ) := Nat.le_ceil _
        dsimp only [L_minus, F']; rw [Nat.cast_sub h2]; push_cast
        have : F / (2 * (b : ℝ) * ε) = F / ((b : ℝ) * ε) / 2 := by ring
        rw [this]; linarith
      have hC3_small := hC3_lt_bε L_minus hLm_ge hLm_lo
      have hexp : Real.exp (-c₃ * ((L_minus + 1 : ℕ) : ℝ)) ≤ Real.exp (-c₃ * (L_minus : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      have hH_lo : ((L_minus + 1 : ℕ) : ℝ) * F - (b : ℝ) * ε < saddleEntropy U (L_minus + 1) p := by
        linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left hexp hC₃]
      have hLm_pos : (0 : ℝ) < L_minus := by exact_mod_cast (show 0 < L_minus by omega)
      rw [lt_div_iff₀ hLm_pos]
      have hmul := mul_lt_mul_of_pos_right hLm_lt (by positivity : 0 < (b : ℝ) * ε)
      rw [sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hmul
      push_cast at hH_lo; linarith
    -- Apply Theorem 1 (`hpois`) at `L_plus` and `L_minus`!
    obtain ⟨⟨c_p, C_p, hc_p, hC_p, hbd_p⟩, ⟨c1_p, C1_p, m0_p, hc1_p, hC1_p, hm0_p, hW_p⟩⟩ :=
      hpois L_plus (by omega)
    obtain ⟨⟨c_m, C_m, hc_m, hC_m, hbd_m⟩, ⟨c1_m, C1_m, m0_m, hc1_m, hC1_m, hm0_m, hW_m⟩⟩ :=
      hpois L_minus (by omega)
    let δ_p : ℝ := (F + (b : ℝ) * ε) - saddleEntropy U (L_plus + 1) p / (L_plus : ℝ)
    let δ_m : ℝ := saddleEntropy U (L_minus + 1) p / (L_minus : ℝ) - (F + (b : ℝ) * ε)
    have hδp_pos : 0 < δ_p := sub_pos.mpr hmargin_plus
    have hδm_pos : 0 < δ_m := sub_pos.mpr hmargin_minus
    let c_lam_p : ℝ := (L_plus : ℝ) * δ_p * Real.log (Fintype.card 𝔽 : ℝ) / 2
    have hclamp_pos : 0 < c_lam_p := by positivity
    let c_final : ℝ := min (min c_p c_m) (min c_lam_p 1)
    have hc_final_pos : 0 < c_final := lt_min (lt_min hc_p hc_m) (lt_min hclamp_pos one_pos)
    -- For large `m`: `lambdaParam ... L_plus k ≤ exp(-c_lam_p * m)` and `lambdaParam ... L_minus k ≥ m`!
    let stab_p : ℝ := ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (L_plus + 1) : ℝ)
    let stab_m : ℝ := ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (L_minus + 1) : ℝ)
    have hstab_p_pos : 0 < stab_p := by
      have : 0 < Fintype.card 𝔽 - 1 := by omega
      have : 0 < Nat.factorial (L_plus + 1) := Nat.factorial_pos _
      positivity
    have hstab_m_pos : 0 < stab_m := by
      have : 0 < Fintype.card 𝔽 - 1 := by omega
      have : 0 < Nat.factorial (L_minus + 1) := Nat.factorial_pos _
      positivity
    have ht_p : Filter.Tendsto (fun m : ℕ => (C1_p / stab_p) * Real.exp (-c_lam_p * (m : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c_lam_p hclamp_pos
      simpa [Real.rpow_zero, neg_mul] using (h.comp tendsto_natCast_atTop_atTop).const_mul (C1_p / stab_p)
    obtain ⟨m_tp, hmtp⟩ := (Metric.tendsto_atTop.mp ht_p) 1 one_pos
    let c_lam_m : ℝ := (L_minus : ℝ) * δ_m * Real.log (Fintype.card 𝔽 : ℝ)
    have hLm_pos_real : (0 : ℝ) < L_minus := by exact_mod_cast (show 0 < L_minus by omega)
    have hclamm_pos : 0 < c_lam_m := by positivity
    let a_m : ℝ := parityExp (Fintype.card 𝔽) L_minus
    have ht_m : Filter.Tendsto (fun m : ℕ => (stab_m / c1_m * (Fintype.card 𝔽 : ℝ) ^ L_minus) *
        (m : ℝ) ^ (a_m + 1) * Real.exp (-c_lam_m * (m : ℝ))) Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a_m + 1) c_lam_m hclamm_pos
      simpa [neg_mul, mul_assoc] using (h.comp tendsto_natCast_atTop_atTop).const_mul
        (stab_m / c1_m * (Fintype.card 𝔽 : ℝ) ^ L_minus)
    obtain ⟨m_tm, hmtm⟩ := (Metric.tendsto_atTop.mp ht_m) 1 one_pos
    let m_big : ℕ := max (max m0_p m0_m) (max m_tp (max m_tm 2))
    let C_err : ℝ := max (max C_p C_m + 2) (2 * Real.exp (c_final * (m_big : ℝ)))
    refine ⟨c_final, C_err, hc_final_pos, by positivity, fun m hm => ?_⟩
    intro k
    have hk_le_dm : k ≤ Module.finrank 𝔽 U * m := by
      have hrate_le : (((Module.finrank 𝔽 U : ℝ) - F) / (b : ℝ) - ε) * (b * m : ℝ) ≤ (Module.finrank 𝔽 U * m : ℕ) := by
        have h1 : (((Module.finrank 𝔽 U : ℝ) - F) / (b : ℝ) - ε) * (b * m : ℝ) =
            ((Module.finrank 𝔽 U : ℝ) - F - (b : ℝ) * ε) * (m : ℝ) := by
          field_simp [hb_pos'.ne']
        rw [h1]; push_cast
        exact mul_le_mul_of_nonneg_right (by linarith [show 0 < (b : ℝ) * ε by positivity]) (by positivity)
      exact Nat.floor_le_of_le hrate_le
    refine ⟨hk_le_dm, ?_, ?_⟩
    · -- Lower bound `1 - C_err * exp(-c_final * m) ≤ listDecodableProb U m p L_plus k`
      by_cases hm_ge : m_big ≤ m
      · have hpois_p := hbd_p m hm k hk_le_dm
        have hm_m0p : m0_p ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
        have hm_mtp : m_tp ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
        have hlam_p_le : lambdaParam U m p L_plus k ≤ Real.exp (-c_lam_p * (m : ℝ)) := by
          unfold lambdaParam
          have hW := (hW_p m hm_m0p).2
          have ha_nn : 0 ≤ parityExp (Fintype.card 𝔽) L_plus := by unfold parityExp; split_ifs <;> positivity
          have hma_le1 : (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L_plus) ≤ 1 := by
            rw [← Real.rpow_zero (m : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
          have hk_real : (k : ℝ) ≤ ((Module.finrank 𝔽 U : ℝ) - F - (b : ℝ) * ε) * (m : ℝ) := by
            have h1 : (((Module.finrank 𝔽 U : ℝ) - F) / (b : ℝ) - ε) * (b * m : ℝ) =
                ((Module.finrank 𝔽 U : ℝ) - F - (b : ℝ) * ε) * (m : ℝ) := by
              field_simp [hb_pos'.ne']
            rw [← h1]
            exact Nat.floor_le (by
              rw [h1]
              have hε_half : ε ≤ ((Module.finrank 𝔽 U : ℝ) - F) / (2 * (b : ℝ)) :=
                le_trans hε_lt.le (min_le_left _ _)
              have : (b : ℝ) * ε ≤ ((Module.finrank 𝔽 U : ℝ) - F) / 2 := by
                have := mul_le_mul_of_nonneg_left hε_half hb_pos'.le
                rwa [show (b : ℝ) * (((Module.finrank 𝔽 U : ℝ) - F) / (2 * (b : ℝ))) =
                  ((Module.finrank 𝔽 U : ℝ) - F) / 2 by field_simp [hb_pos'.ne']] at this
              nlinarith [show (0 : ℝ) < m by positivity])
          have hpow_le : (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_plus + 1) p) *
              (Fintype.card 𝔽 : ℝ) ^ (-(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ))) ≤
              Real.exp (-2 * c_lam_p * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos, Real.rpow_def_of_pos hq_pos]
            apply Real.exp_le_exp.mpr
            have hLp_pos : (0 : ℝ) < L_plus := by positivity
            have hexp : (m : ℝ) * saddleEntropy U (L_plus + 1) p +
                -(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ)) ≤
                -(L_plus : ℝ) * δ_p * (m : ℝ) := by
              have h1 : (L_plus : ℝ) * δ_p = (L_plus : ℝ) * (F + (b : ℝ) * ε) - saddleEntropy U (L_plus + 1) p := by
                dsimp only [δ_p]; field_simp [hLp_pos.ne']
              push_cast; nlinarith
            dsimp only [c_lam_p]; nlinarith
          have hmtp_m := hmtp m hm_mtp
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmtp_m
          have hexp2 : Real.exp (-2 * c_lam_p * (m : ℝ)) = Real.exp (-c_lam_p * (m : ℝ)) * Real.exp (-c_lam_p * (m : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (witnessCount U m p L_plus : ℝ) / stab_p *
                (Fintype.card 𝔽 : ℝ) ^ (-(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ)))
              ≤ (C1_p * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_plus + 1) p) *
                  (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L_plus)) / stab_p *
                (Fintype.card 𝔽 : ℝ) ^ (-(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ))) := by gcongr
            _ ≤ (C1_p / stab_p) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_plus + 1) p) *
                (Fintype.card 𝔽 : ℝ) ^ (-(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ)))) := by
                have : (C1_p * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_plus + 1) p) *
                    (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L_plus)) / stab_p *
                    (Fintype.card 𝔽 : ℝ) ^ (-(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ))) =
                    (C1_p / stab_p) * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_plus + 1) p) *
                    (Fintype.card 𝔽 : ℝ) ^ (-(L_plus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ)))) *
                    (m : ℝ) ^ (-parityExp (Fintype.card 𝔽) L_plus) := by ring
                rw [this]; exact mul_le_of_le_one_right (by positivity) hma_le1
            _ ≤ (C1_p / stab_p) * Real.exp (-2 * c_lam_p * (m : ℝ)) := by gcongr
            _ = ((C1_p / stab_p) * Real.exp (-c_lam_p * (m : ℝ))) * Real.exp (-c_lam_p * (m : ℝ)) := by
                rw [hexp2]; ring
            _ ≤ 1 * Real.exp (-c_lam_p * (m : ℝ)) := mul_le_mul_of_nonneg_right hmtp_m.le (Real.exp_pos _).le
            _ = Real.exp (-c_lam_p * (m : ℝ)) := one_mul _
        have hexp_ge : 1 - Real.exp (-c_lam_p * (m : ℝ)) ≤ Real.exp (-lambdaParam U m p L_plus k) := by
          linarith [Real.add_one_le_exp (-lambdaParam U m p L_plus k)]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hc1 : Real.exp (-c_p * (m : ℝ)) ≤ Real.exp (-c_final * (m : ℝ)) := by
          have hle : c_final ≤ c_p := (min_le_left _ _).trans (min_le_left _ _)
          exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_nn; linarith)
        have hc2 : Real.exp (-c_lam_p * (m : ℝ)) ≤ Real.exp (-c_final * (m : ℝ)) := by
          have hle : c_final ≤ c_lam_p := (min_le_right (min c_p c_m) (min c_lam_p 1)).trans (min_le_left c_lam_p 1)
          exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_nn; linarith)
        have hC_ge : C_p + 1 ≤ C_err := le_trans (by linarith [le_max_left C_p C_m]) (le_max_left _ _)
        have hmul1 : C_p * Real.exp (-c_p * (m : ℝ)) ≤ C_p * Real.exp (-c_final * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hc1 hC_p.le
        have hmul2 : (C_p + 1) * Real.exp (-c_final * (m : ℝ)) ≤ C_err * Real.exp (-c_final * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
        linarith [(abs_le.mp hpois_p).1, hmul1, hmul2, hexp_ge, hc2]
      · -- Small `m < m_big`: `1 - C_err * exp(-c_final * m) ≤ 0 ≤ listDecodableProb`
        have hld_nn : 0 ≤ listDecodableProb U m p L_plus k :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hC_ge : 2 * Real.exp (c_final * (m_big : ℝ)) ≤ C_err := le_max_right _ _
        have hm_le : (m : ℝ) ≤ (m_big : ℝ) := by exact_mod_cast (show m ≤ m_big by omega)
        have h1 : 1 ≤ C_err * Real.exp (-c_final * (m : ℝ)) := by
          calc (1 : ℝ) ≤ 2 * Real.exp (c_final * (m_big : ℝ) + -c_final * (m : ℝ)) := by
                have := Real.one_le_exp (show 0 ≤ c_final * (m_big : ℝ) + -c_final * (m : ℝ) by nlinarith)
                linarith
            _ = (2 * Real.exp (c_final * (m_big : ℝ))) * Real.exp (-c_final * (m : ℝ)) := by rw [Real.exp_add]; ring
            _ ≤ C_err * Real.exp (-c_final * (m : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
        linarith
    · -- Upper bound `listDecodableProb U m p L_minus k ≤ C_err * exp(-c_final * m)`
      by_cases hm_ge : m_big ≤ m
      · have hpois_m := hbd_m m hm k hk_le_dm
        have hm_m0m : m0_m ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
        have hm_mtm : m_tm ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_ge
        have hlam_m_ge : (m : ℝ) ≤ lambdaParam U m p L_minus k := by
          unfold lambdaParam
          have hW := (hW_m m hm_m0m).1
          have hk_real : ((Module.finrank 𝔽 U : ℝ) - F - (b : ℝ) * ε) * (m : ℝ) - 1 < (k : ℝ) := by
            have h1 : (((Module.finrank 𝔽 U : ℝ) - F) / (b : ℝ) - ε) * (b * m : ℝ) =
                ((Module.finrank 𝔽 U : ℝ) - F - (b : ℝ) * ε) * (m : ℝ) := by
              field_simp [hb_pos'.ne']
            linarith [Nat.lt_floor_add_one ((((Module.finrank 𝔽 U : ℝ) - F) / (b : ℝ) - ε) * (b * m : ℝ))]
          have hpow_ge : ((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ * Real.exp (c_lam_m * (m : ℝ)) ≤
              (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_minus + 1) p) *
              (Fintype.card 𝔽 : ℝ) ^ (-(L_minus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ))) := by
            rw [← Real.rpow_add hq_pos]
            have hinv : ((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ * Real.exp (c_lam_m * (m : ℝ)) =
                (Fintype.card 𝔽 : ℝ) ^ ((L_minus : ℝ) * δ_m * (m : ℝ) - (L_minus : ℝ)) := by
              rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le, Real.rpow_natCast,
                Real.rpow_def_of_pos hq_pos]
              have : Real.log (Fintype.card 𝔽 : ℝ) * ((L_minus : ℝ) * δ_m * (m : ℝ)) = c_lam_m * (m : ℝ) := by
                dsimp only [c_lam_m]; ring
              rw [this]; ring
            rw [hinv]
            apply Real.rpow_le_rpow_of_exponent_le hq_gt1.le
            have hLm_pos : (0 : ℝ) < L_minus := by positivity
            have h1 : (L_minus : ℝ) * δ_m = saddleEntropy U (L_minus + 1) p - (L_minus : ℝ) * (F + (b : ℝ) * ε) := by
              dsimp only [δ_m]; field_simp [hLm_pos.ne']
            push_cast; nlinarith
          have hmtm_m := hmtm m hm_mtm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmtm_m
          have hm_pos : (0 : ℝ) < m := by positivity
          have hprod_ge : (m : ℝ) ≤ (c1_m / stab_m) * (m : ℝ) ^ (-a_m) *
              (((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ * Real.exp (c_lam_m * (m : ℝ))) := by
            have hpos_r : 0 < (c1_m / stab_m) * (m : ℝ) ^ (-a_m) *
                (((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ * Real.exp (c_lam_m * (m : ℝ))) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hmtm_m.le hpos_r.le
            have hsimp : (stab_m / c1_m * (Fintype.card 𝔽 : ℝ) ^ L_minus) *
                (m : ℝ) ^ (a_m + 1) * Real.exp (-c_lam_m * (m : ℝ)) *
                ((c1_m / stab_m) * (m : ℝ) ^ (-a_m) *
                  (((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ * Real.exp (c_lam_m * (m : ℝ)))) = (m : ℝ) := by
              have h1 : (m : ℝ) ^ (a_m + 1) * (m : ℝ) ^ (-a_m) = (m : ℝ) := by
                rw [← Real.rpow_add hm_pos, show a_m + 1 + -a_m = 1 by ring, Real.rpow_one]
              have h2 : Real.exp (-c_lam_m * (m : ℝ)) * Real.exp (c_lam_m * (m : ℝ)) = 1 := by
                rw [← Real.exp_add]; simp
              have h3 : ((Fintype.card 𝔽 : ℝ) ^ L_minus) * ((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ = 1 :=
                mul_inv_cancel₀ (by positivity)
              have h4 : (stab_m / c1_m) * (c1_m / stab_m) = 1 := by field_simp [hc1_m.ne', hstab_m_pos.ne']
              calc _ = ((stab_m / c1_m) * (c1_m / stab_m)) *
                    (((Fintype.card 𝔽 : ℝ) ^ L_minus) * ((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹) *
                    ((m : ℝ) ^ (a_m + 1) * (m : ℝ) ^ (-a_m)) *
                    (Real.exp (-c_lam_m * (m : ℝ)) * Real.exp (c_lam_m * (m : ℝ))) := by ring
                _ = (m : ℝ) := by rw [h1, h2, h3, h4]; ring
            linarith
          calc (m : ℝ)
              ≤ (c1_m / stab_m) * (m : ℝ) ^ (-a_m) *
                  (((Fintype.card 𝔽 : ℝ) ^ L_minus)⁻¹ * Real.exp (c_lam_m * (m : ℝ))) := hprod_ge
            _ ≤ (c1_m / stab_m) * (m : ℝ) ^ (-a_m) *
                  ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_minus + 1) p) *
                    (Fintype.card 𝔽 : ℝ) ^ (-(L_minus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ)))) := by gcongr
            _ = (c1_m * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * saddleEntropy U (L_minus + 1) p) *
                  (m : ℝ) ^ (-a_m)) / stab_m *
                (Fintype.card 𝔽 : ℝ) ^ (-(L_minus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ))) := by ring
            _ ≤ (witnessCount U m p L_minus : ℝ) / stab_m *
                (Fintype.card 𝔽 : ℝ) ^ (-(L_minus : ℝ) * (((Module.finrank 𝔽 U * m : ℕ) : ℝ) - (k : ℝ))) := by gcongr
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hexp_le : Real.exp (-lambdaParam U m p L_minus k) ≤ Real.exp (-c_final * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hle : c_final ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
          have := mul_le_mul_of_nonneg_right hle hm_nn
          linarith
        have hc1 : Real.exp (-c_m * (m : ℝ)) ≤ Real.exp (-c_final * (m : ℝ)) := by
          have hle : c_final ≤ c_m := (min_le_left (min c_p c_m) (min c_lam_p 1)).trans (min_le_right c_p c_m)
          exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hle hm_nn; linarith)
        have hC_ge : C_m + 1 ≤ C_err := le_trans (by linarith [le_max_right C_p C_m]) (le_max_left _ _)
        have hmul1 : C_m * Real.exp (-c_m * (m : ℝ)) ≤ C_m * Real.exp (-c_final * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hc1 hC_m.le
        have hmul2 : (C_m + 1) * Real.exp (-c_final * (m : ℝ)) ≤ C_err * Real.exp (-c_final * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
        linarith [(abs_le.mp hpois_m).2, hmul1, hmul2, hexp_le]
      · -- Small `m < m_big`: `listDecodableProb ≤ 1 ≤ C_err * exp(-c_final * m)`
        have hld_le1 : listDecodableProb U m p L_minus k ≤ 1 := by
          unfold listDecodableProb
          by_cases h0 : (kSubspaces U m k).card = 0
          · simp [h0]
          · have hpos : (0 : ℝ) < ((kSubspaces U m k).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
            rw [div_le_one hpos]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have hC_ge : 2 * Real.exp (c_final * (m_big : ℝ)) ≤ C_err := le_max_right _ _
        have hm_le : (m : ℝ) ≤ (m_big : ℝ) := by exact_mod_cast (show m ≤ m_big by omega)
        have h1 : 1 ≤ C_err * Real.exp (-c_final * (m : ℝ)) := by
          calc (1 : ℝ) ≤ 2 * Real.exp (c_final * (m_big : ℝ) + -c_final * (m : ℝ)) := by
                have := Real.one_le_exp (show 0 ≤ c_final * (m_big : ℝ) + -c_final * (m : ℝ) by nlinarith)
                linarith
            _ = (2 * Real.exp (c_final * (m_big : ℝ))) * Real.exp (-c_final * (m : ℝ)) := by rw [Real.exp_add]; ring
            _ ≤ C_err * Real.exp (-c_final * (m : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
        linarith

/-- **Theorem 3, Part 2 (`thm:rate`, scalar `q`-ary case `U = 𝔽_q`)**:
`F = h_q(p)`, `1 - H/L > 1 - (1 + 1/L) h_q(p)`, and `Δ_L(p) = O(e^{-c' L} / L)`. -/
theorem thm_rate_part2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    let U : Submodule 𝔽 (Fin 1 → 𝔽) := ⊤
    innerRateExp U p = qEntropy (Fintype.card 𝔽) p ∧
    (∀ L : ℕ, 1 ≤ L →
      1 - (1 + 1 / (L : ℝ)) * qEntropy (Fintype.card 𝔽) p <
        1 - saddleEntropy U (L + 1) p / (L : ℝ)) ∧
    (∃ (L₀ : ℕ) (c' C' : ℝ), 2 ≤ L₀ ∧ 0 < c' ∧ 0 < C' ∧ ∀ L ≥ L₀,
      0 < (1 + 1 / (L : ℝ)) * qEntropy (Fintype.card 𝔽) p - saddleEntropy U (L + 1) p / (L : ℝ) ∧
      (1 + 1 / (L : ℝ)) * qEntropy (Fintype.card 𝔽) p - saddleEntropy U (L + 1) p / (L : ℝ) ≤
        C' * Real.exp (-c' * (L : ℝ)) / (L : ℝ)) := by
  intro U
  have hU : FullSupport U := fun j => ⟨Pi.single j 1, trivial, by simp⟩
  have hd : 0 < Module.finrank 𝔽 U := by rw [finrank_top, Module.finrank_fin_fun 𝔽]; omega
  have hF_eq : innerRateExp U p = qEntropy (Fintype.card 𝔽) p := innerRateExp_scalar hp0 hp1
  refine ⟨hF_eq, fun L hL => (lem_Q_tilt_scalar_rate_gap hL hp0 hp1).2, ?_⟩
  obtain ⟨_, t₀, c₃, C₃, _, _, _, hc₃, hC₃, _, hasymp, _⟩ := lem_Q_tilt_asymp U hU hd hp0 hp1
  refine ⟨max t₀ 2, c₃, C₃ + 1, le_max_right _ _, hc₃, by linarith, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hstrict := (lem_Q_tilt_scalar_rate_gap (L := L) (by omega) hp0 hp1).2
  refine ⟨by linarith, ?_⟩
  have h1 := (hasymp (L + 1) (by omega)).1
  rw [hF_eq] at h1
  have h2 := (abs_le.mp h1).1
  have hexp : Real.exp (-c₃ * ((L + 1 : ℕ) : ℝ)) ≤ Real.exp (-c₃ * (L : ℝ)) :=
    Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have h3 : ((L + 1 : ℕ) : ℝ) * qEntropy (Fintype.card 𝔽) p - saddleEntropy U (L + 1) p ≤
      (C₃ + 1) * Real.exp (-c₃ * (L : ℝ)) := by
    have := mul_le_mul (by linarith : C₃ ≤ C₃ + 1) hexp (Real.exp_pos _).le (by linarith)
    linarith
  have hdiv := div_le_div_of_nonneg_right h3 hL_pos.le
  have halg : (((L + 1 : ℕ) : ℝ) * qEntropy (Fintype.card 𝔽) p - saddleEntropy U (L + 1) p) / (L : ℝ) =
      (1 + 1 / (L : ℝ)) * qEntropy (Fintype.card 𝔽) p - saddleEntropy U (L + 1) p / (L : ℝ) := by
    push_cast; field_simp [hL_pos.ne']
  rwa [halg] at hdiv

end MainTheorems

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
