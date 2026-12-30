import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealPortEndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.TrellisFlow
import Mathlib.Tactic

/-!
# End-to-End Formalization of Corollary 1 (Adaptive Bounded-Pathwidth Query Lower Bound)

Assembles Corollary 1 (`cor:pathwidth-lcc`) directly on `AdaptiveCorrector`:
1. `MarkedViewHasCutWidthLe`: marked local matroid `M(Q, e)` has cut-width `≤ w`.
2. `markedViewHasCutWidthLe_subset`: deletion monotonicity (`Q' ⊆ Q` preserves cut-width `≤ w`).
3. `pathwidth_lcc_end_to_end`: combines `exists_generator_with_info_set`, `exists_many_hitting_sets`,
   `markedViewHasCutWidthLe_subset`, `trellis_flow_packing` (Theorem 4), `leafSignedCorr_le_of_wStar`
   (Theorem 1), `adaptive_uncond_corr_ge`, and `pathwidth_lcc_query_lb` to conclude
   `q_m ≥ C(R, δ, ε) * 2^(-w) * ln n_m * ln (ln n_m)` for all sufficiently large `m`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical
open InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

/-! ### 1. Marked Local View Cut-Width & Deletion Monotonicity -/

/-- The marked local matroid `M(Q, e)` (columns `{g_j : j ∈ Q}` together with marked target `target`)
admits a linear ordering of cut-width at most `w` (equivalently `pw(M(Q, e)) ≤ w + 1`). -/
def MarkedViewHasCutWidthLe {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (Q : Finset (Fin n)) (w : ℕ) : Prop :=
  ∃ (v : Fin (Q.card + 1) → (Fin k → ZMod 2))
    (rStar : Fin (Q.card + 1)) (pos : ↥Q ↪ Fin (Q.card + 1)),
    v rStar = target ∧ (∀ j : ↥Q, pos j ≠ rStar) ∧
    (∀ j : ↥Q, v (pos j) = g j.1) ∧ HasCutWidthLe v w

/-- **Deletion monotonicity of cut-width:**
If `Q' ⊆ Q` and `M(Q, e)` has cut-width at most `w`, then `M(Q', e)` also has cut-width at most `w`. -/
theorem markedViewHasCutWidthLe_subset {n k w : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) {Q' Q : Finset (Fin n)} (hsub : Q' ⊆ Q)
    (hcw : MarkedViewHasCutWidthLe g target Q w) :
    MarkedViewHasCutWidthLe g target Q' w := by
  obtain ⟨v, rStar, pos, hrStar, hpos_ne, hpos_eq, hcw_v⟩ := hcw
  -- Restrict ordering to S = insert rStar {pos ⟨j, hsub hj⟩ | j ∈ Q'}
  let posQ' : ↥Q' → Fin (Q.card + 1) := fun j => pos ⟨j.1, hsub j.2⟩
  have hposQ'_inj : Function.Injective posQ' := fun j₁ j₂ h =>
    Subtype.ext (Subtype.mk.inj (pos.injective h))
  let S : Finset (Fin (Q.card + 1)) := insert rStar (Finset.univ.image posQ')
  have hrStar_not_mem : rStar ∉ Finset.univ.image posQ' := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, heq⟩
    exact hpos_ne ⟨j.1, hsub j.2⟩ heq
  have hS_card : S.card = Q'.card + 1 := by
    change (insert rStar (Finset.univ.image posQ')).card = Q'.card + 1
    rw [Finset.card_insert_of_notMem hrStar_not_mem,
        Finset.card_image_of_injective _ hposQ'_inj, Finset.card_univ, Fintype.card_coe]
  let e : Fin (Q'.card + 1) ≃o ↥S := S.orderIsoOfFin hS_card
  let v' : Fin (Q'.card + 1) → (Fin k → ZMod 2) := fun i => v (e i).1
  let rStar' : Fin (Q'.card + 1) := e.symm ⟨rStar, Finset.mem_insert_self _ _⟩
  let pos' : ↥Q' ↪ Fin (Q'.card + 1) :=
    ⟨fun j => e.symm ⟨posQ' j, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩,
     fun j₁ j₂ h => hposQ'_inj (Subtype.mk.inj (e.symm.injective h))⟩
  refine ⟨v', rStar', pos', ?_, ?_, ?_, ?_⟩
  · dsimp [v', rStar']; simp [hrStar]
  · intro j h
    have h1 := Subtype.mk.inj (e.symm.injective h)
    exact hpos_ne ⟨j.1, hsub j.2⟩ h1
  · intro j
    show v (e (e.symm ⟨posQ' j, _⟩)).1 = g j.1
    rw [e.apply_symm_apply]
    exact hpos_eq ⟨j.1, hsub j.2⟩
  · -- Cut-width ≤ w at every cut t : Fin (Q'.card + 2)
    intro t
    by_cases ht_last : t.1 = Q'.card + 1
    · -- Suffix span is ⊥
      have hempty : {j : Fin (Q'.card + 1) | t.1 ≤ j.1} = ∅ := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        omega
      have hsuf : suffixSpan v' t = ⊥ := by
        unfold suffixSpan; rw [hempty, Set.image_empty, Submodule.span_empty]
      rw [hsuf, inf_bot_eq, finrank_bot]
      exact Nat.zero_le w
    · have ht_lt : t.1 < Q'.card + 1 := by omega
      let t_fin : Fin (Q'.card + 1) := ⟨t.1, ht_lt⟩
      let t₀ : Fin (Q.card + 2) := ⟨(e t_fin).1.1, Nat.lt_succ_of_lt (e t_fin).1.2⟩
      have hpre : prefixSpan v' t ≤ prefixSpan v t₀ := by
        unfold prefixSpan
        refine Submodule.span_mono ?_
        rintro _ ⟨j, hj, rfl⟩
        refine ⟨(e j).1, ?_, rfl⟩
        have hlt_fin : j < t_fin := hj
        have hlt_e : e j < e t_fin := e.strictMono hlt_fin
        exact hlt_e
      have hsuf : suffixSpan v' t ≤ suffixSpan v t₀ := by
        unfold suffixSpan
        refine Submodule.span_mono ?_
        rintro _ ⟨j, hj, rfl⟩
        refine ⟨(e j).1, ?_, rfl⟩
        have hle_fin : t_fin ≤ j := hj
        have hle_e : e t_fin ≤ e j := e.monotone hle_fin
        exact hle_e
      exact le_trans (Submodule.finrank_mono (inf_le_inf hpre hsuf)) (hcw_v t₀)

/-! ### 1b. Full-Rank Generators & Basis-Invariance of Cut-Width -/

/-- A column map `g : Fin n → (Fin k → ZMod 2)` is a **full-rank generator** of a binary linear
code `C ≤ (Fin n → ZMod 2)` (where `k = finrank C`) if `encodeCol g` is injective and maps into `C`
(equivalently, `encodeCol g` is a linear isomorphism `(Fin k → ZMod 2) ≃ₗ[ZMod 2] C`). -/
def IsFullRankGenerator {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (g : Fin n → (Fin (Module.finrank (ZMod 2) C) → ZMod 2)) : Prop :=
  Function.Injective (encodeCol g) ∧ ∀ x, encodeCol g x ∈ C

/-- `MarkedViewHasCutWidthLe` is invariant under invertible linear transformations of the ambient
vector space `Fin k → ZMod 2`. -/
theorem markedViewHasCutWidthLe_linearEquiv {n k w : ℕ}
    (g : Fin n → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (Q : Finset (Fin n))
    (A : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcw : MarkedViewHasCutWidthLe g target Q w) :
    MarkedViewHasCutWidthLe (fun j => A (g j)) (A target) Q w := by
  obtain ⟨v, rStar, pos, hrStar, hpos_ne, hpos_eq, hcw_v⟩ := hcw
  refine ⟨fun t => A (v t), rStar, pos, by dsimp; rw [hrStar], hpos_ne, fun j => by dsimp; rw [hpos_eq j], ?_⟩
  intro t
  have hpre : prefixSpan (fun r => A (v r)) t = (prefixSpan v t).map A.toLinearMap := by
    unfold prefixSpan
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  have hsuf : suffixSpan (fun r => A (v r)) t = (suffixSpan v t).map A.toLinearMap := by
    unfold suffixSpan
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  rw [hpre, hsuf, ← Submodule.map_inf _ A.injective, LinearEquiv.finrank_map_eq A]
  exact hcw_v t

/-- Any two full-rank generators `g₀` and `g` of the same binary linear code `C` are related by
an invertible linear transformation `A : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)` with
`g j = A (g₀ j)` for all `j`. -/
theorem exists_linearEquiv_of_fullRankGenerator {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    {g₀ g : Fin n → (Fin (Module.finrank (ZMod 2) C) → ZMod 2)}
    (hg₀ : IsFullRankGenerator C g₀) (hg : IsFullRankGenerator C g) :
    ∃ A : (Fin (Module.finrank (ZMod 2) C) → ZMod 2) ≃ₗ[ZMod 2]
        (Fin (Module.finrank (ZMod 2) C) → ZMod 2),
      ∀ j, g j = A (g₀ j) := by
  let k := Module.finrank (ZMod 2) C
  let encLin : (Fin n → (Fin k → ZMod 2)) → (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    fun h =>
      { toFun := encodeCol h
        map_add' := fun x y => funext fun j => by
          simp only [encodeCol, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => funext fun j => by
          simp only [encodeCol, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            Finset.mul_sum] }
  let E₀ : (Fin k → ZMod 2) →ₗ[ZMod 2] C := (encLin g₀).codRestrict C hg₀.2
  let E₁ : (Fin k → ZMod 2) →ₗ[ZMod 2] C := (encLin g).codRestrict C hg.2
  have hE₀_inj : Function.Injective E₀ := fun x y h => hg₀.1 (congrArg Subtype.val h)
  have hE₁_inj : Function.Injective E₁ := fun x y h => hg.1 (congrArg Subtype.val h)
  have hfin : Module.finrank (ZMod 2) (Fin k → ZMod 2) = Module.finrank (ZMod 2) C := by
    simp [k]
  let e₀ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] C :=
    LinearEquiv.ofBijective E₀ ⟨hE₀_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hE₀_inj⟩
  let e₁ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] C :=
    LinearEquiv.ofBijective E₁ ⟨hE₁_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hE₁_inj⟩
  let B : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) := e₁.trans e₀.symm
  -- For all x, encodeCol g₀ (B x) = encodeCol g x
  have hB_enc : ∀ x, encodeCol g₀ (B x) = encodeCol g x := fun x => by
    have h1 : E₀ (B x) = E₁ x := e₀.apply_symm_apply (E₁ x)
    exact congrArg Subtype.val h1
  -- Transpose of B: (A v) r = ∑ s, B (Pi.single r 1) s * v s
  let tr : ((Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) →
      (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := fun M =>
    { toFun := fun v r => ∑ s : Fin k, M (Pi.single r 1) s * v s
      map_add' := fun v w => funext fun r => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun r => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }
  have htr_comp : ∀ (M N : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (v : Fin k → ZMod 2),
      tr M (tr N v) = tr (N.comp M) v := fun M N v => funext fun r => by
    change ∑ s : Fin k, M (Pi.single r 1) s * (∑ t : Fin k, N (Pi.single s 1) t * v t) =
      ∑ t : Fin k, N (M (Pi.single r 1)) t * v t
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hdecomp : M (Pi.single r 1) = ∑ s : Fin k, M (Pi.single r 1) s • Pi.single s (1 : ZMod 2) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  have htr_id : ∀ v : Fin k → ZMod 2, tr LinearMap.id v = v := fun v => funext fun r => by
    change ∑ s : Fin k, (Pi.single (M := fun _ => ZMod 2) r (1 : ZMod 2)) s * v s = v r
    simp [Pi.single_apply]
  let A : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearEquiv.ofLinear (tr B.toLinearMap) (tr B.symm.toLinearMap)
      (LinearMap.ext fun v => by
        change tr B.toLinearMap (tr B.symm.toLinearMap v) = v
        rw [htr_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, htr_id])
      (LinearMap.ext fun v => by
        change tr B.symm.toLinearMap (tr B.toLinearMap v) = v
        rw [htr_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, htr_id])
  refine ⟨A, fun j => funext fun r => ?_⟩
  have h := congrFun (hB_enc (Pi.single (M := fun _ => ZMod 2) r (1 : ZMod 2))) j
  have h1 : encodeCol g (Pi.single (M := fun _ => ZMod 2) r (1 : ZMod 2)) j = g j r := by
    simp [encodeCol, Pi.single_apply]
  rw [h1] at h
  exact h.symm

/-! ### 2. End-to-End Corollary 1 (`cor:pathwidth-lcc`) -/

/-- **Corollary 1 (End-to-End Adaptive Bounded-Pathwidth Query Lower Bound):**
Fix `R ∈ (0, 1)`, `δ ∈ (0, 1/2)`, `ε ∈ (0, 1/2]`, and `w : ℕ`.
For any family of binary linear `[n_m, k_m]` codes with `k_m ≥ R n_m` and `n_m → ∞` admitting
adaptive `q_m`-query `(δ, ε)`-local correctors such that (for a full-rank generator `g` of `C_m`)
every realized local view `M(Q, e)` has cut-width at most `w`, there exists a constant
`C(R, δ, ε) > 0` (independent of `w` and the code family) such that for all sufficiently large `m`:
`C(R, δ, ε) * 2^(-w) * ln n_m * ln (ln n_m) ≤ q_m`. -/
theorem pathwidth_lcc_end_to_end {R δ ε : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C_const > 0, ∀ (w : ℕ) (n q : ℕ → ℕ),
      Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop →
      ∀ (C : ∀ m, Submodule (ZMod 2) (Fin (n m) → ZMod 2)),
      (∀ m, R * (n m : ℝ) ≤ (Module.finrank (ZMod 2) (C m) : ℝ)) →
      ∀ (dec : ∀ m, AdaptiveCorrector (C m) (q m) δ ε),
      (∀ m, ∃ (g : Fin (n m) → (Fin (Module.finrank (ZMod 2) (C m)) → ZMod 2)),
        IsFullRankGenerator (C m) g ∧
        ∀ (i : Fin (n m)) (ω : (dec m).Ω i) (ℓ : TreeLeaf (n m)),
          0 < @FiniteProbDist.prob _ ((dec m).instFintype i) ((dec m).μ i) ω → ℓ ∈ ((dec m).tree i ω).feasibleLeaves →
          MarkedViewHasCutWidthLe g (g i) (leafDom ℓ.1) w) →
      ∀ᶠ m in Filter.atTop,
        C_const * ((2 : ℝ) ^ w)⁻¹ * Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ)) ≤ (q m : ℝ) := by
  -- Fix α = δ / 2, ρ = 1 / 2, lam = 1 / (2 * ln(2 / R))
  set α : ℝ := δ / 2
  set ρ : ℝ := 1 / 2
  have hα0 : 0 < α := half_pos hδ0
  have hαδ : α < δ := half_lt_self hδ0
  have hα1 : α < 1 / 2 := by dsimp [ρ] at hδ1; linarith
  have h2R_gt1 : 1 < 2 / R := by rw [one_lt_div hR0]; linarith
  have hlog2R_pos : 0 < Real.log (2 / R) := Real.log_pos h2R_gt1
  set lam : ℝ := 1 / (2 * Real.log (2 / R))
  have hlam0 : 0 < lam := by positivity
  have hlam_lt : lam < 1 / Real.log (1 / (ρ * R)) := by
    have heq : 1 / (ρ * R) = 2 / R := by dsimp [ρ]; field_simp [hR0.ne']
    rw [heq]; dsimp [lam]
    exact div_lt_div_of_pos_left one_pos hlog2R_pos (by linarith)
  set bα : ℝ := α / (1 - α)
  have hb0 : 0 < bα := div_pos hα0 (by linarith)
  have hb1 : bα < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlogb_pos : 0 < Real.log (1 / bα) := Real.log_pos ((one_lt_div hb0).mpr hb1)
  -- Universal constant C_const = lam / (2 * ln(1 / bα)) > 0 (depends ONLY on R, δ!)
  refine ⟨lam / (2 * Real.log (1 / bα)), by positivity, ?_⟩
  intro w n q hn_inf C hk_rate dec hcw_all
  obtain ⟨N₀, hN₀⟩ := exists_many_hitting_sets hR0 hR1 hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hα0 hαδ hlam0 hlam_lt
  have hlogn_inf : Filter.Tendsto (fun m => Real.log (n m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hn_inf
  -- Thresholds for large m:
  -- (1) n m ≥ max N₀ 3, (2) 2 * exp(-(δ - α)² / 2 * n m) ≤ ε, (3) k m ≥ 1,
  -- (4) ln L - ln ln(1/ε) ≥ (1/2) ln ln(n m) where L = 2^(-w) * (⌊lam ln n_m⌋ + 1) ≥ 2^(-w) * lam * ln n_m
  have htail_ev : ∀ᶠ m in Filter.atTop, 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n m : ℝ)) ≤ ε := by
    have hlim : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (-((δ - α) ^ 2 / 2) * x)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => -((δ - α) ^ 2 / 2) * x) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
    exact (hlim.comp hn_inf).eventually (Iio_mem_nhds hε0) |>.mono fun _ h => h.le
  set K_shift : ℝ := |Real.log (((2 : ℝ) ^ w)⁻¹ * lam)| + |Real.log (Real.log (1 / ε))| + 1
  have hbig_n : ∀ᶠ m in Filter.atTop,
      (max (max N₀ 3) (Nat.ceil (1 / R) + 1) : ℝ) ≤ (n m : ℝ) ∧
      Real.exp (2 * K_shift) ≤ Real.log (n m : ℝ) := by
    have h1 := hn_inf.eventually (Filter.eventually_ge_atTop (max (max N₀ 3) (Nat.ceil (1 / R) + 1) : ℝ))
    have h2 := hlogn_inf.eventually (Filter.eventually_ge_atTop (Real.exp (2 * K_shift)))
    exact h1.and h2
  filter_upwards [htail_ev, hbig_n] with m htail ⟨hn_big, hlogn_big⟩
  have hn_N₀ : N₀ ≤ n m := by
    have : (N₀ : ℝ) ≤ (n m : ℝ) := le_trans (by exact_mod_cast le_trans (le_max_left N₀ 3) (le_max_left _ _)) hn_big
    exact_mod_cast this
  have hn1 : 1 ≤ n m := by
    have : (3 : ℝ) ≤ (n m : ℝ) := le_trans (by exact_mod_cast le_trans (le_max_right N₀ 3) (le_max_left _ _)) hn_big
    have : 3 ≤ n m := by exact_mod_cast this
    omega
  have hk_pos : 1 ≤ Module.finrank (ZMod 2) (C m) := by
    have h1 : (Nat.ceil (1 / R) + 1 : ℝ) ≤ (n m : ℝ) :=
      le_trans (by exact_mod_cast le_max_right (max N₀ 3) (Nat.ceil (1 / R) + 1)) hn_big
    have h2 : 1 / R < (n m : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have h3 : 1 < R * (n m : ℝ) := by
      have := mul_lt_mul_of_pos_left h2 hR0
      rwa [mul_one_div_cancel hR0.ne'] at this
    have : (0 : ℝ) < (Module.finrank (ZMod 2) (C m) : ℝ) := lt_of_lt_of_le (by linarith) (hk_rate m)
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  -- Get generator matrix g and info set I for C m, and transport cut-width from the given full-rank generator g₀
  obtain ⟨g, I, hI, hg, hg_uniq⟩ := exists_generator_with_info_set (C m)
  have hg_full : IsFullRankGenerator (C m) g := ⟨fun x y h => by
    obtain ⟨x₀, _, huniq⟩ := hg_uniq (encodeCol g x) (hg x)
    exact (huniq x rfl).trans (huniq y h.symm).symm, hg⟩
  obtain ⟨g₀, hg₀_full, hcw_g₀⟩ := hcw_all m
  obtain ⟨A, hA⟩ := exists_linearEquiv_of_fullRankGenerator (C m) hg₀_full hg_full
  have hcw_g : ∀ (i : Fin (n m)) (ω : (dec m).Ω i) (ℓ : TreeLeaf (n m)),
      0 < @FiniteProbDist.prob _ ((dec m).instFintype i) ((dec m).μ i) ω → ℓ ∈ ((dec m).tree i ω).feasibleLeaves →
      MarkedViewHasCutWidthLe g (g i) (leafDom ℓ.1) w := fun i ω ℓ hω hℓ => by
    have h1 := markedViewHasCutWidthLe_linearEquiv g₀ (g₀ i) (leafDom ℓ.1) A (hcw_g₀ i ω ℓ hω hℓ)
    have h2 : (fun j => A (g₀ j)) = g := funext fun j => (hA j).symm
    rwa [h2, ← hA i] at h1
  obtain ⟨S, hS_card, hS_hit⟩ := hN₀ (n m) (Module.finrank (ZMod 2) (C m)) hn_N₀ (hk_rate m) g I hI
  -- Pick any j ∈ S (since |S| ≥ (1/2) * k m > 0)
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp, Finset.card_empty, Nat.cast_zero] at hS_card
    have : (0 : ℝ) < (Module.finrank (ZMod 2) (C m) : ℝ) := by exact_mod_cast hk_pos
    linarith
  obtain ⟨j₀, hj₀⟩ := hS_ne
  obtain ⟨H, hH_card, hhit⟩ := hS_hit j₀ hj₀
  set i : Fin (n m) := I j₀
  have hgi_ne : g i ≠ 0 := by
    dsimp [i]; rw [hI j₀]; intro h0; have := congrFun h0 j₀; simp at this
  set t : ℕ := Nat.floor (lam * Real.log (n m : ℝ))
  set L : ℝ := ((2 : ℝ) ^ w)⁻¹ * ((t : ℝ) + 1)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hH_le : (H.card : ℝ) ≤ (δ - α) * (n m : ℝ) / 2 :=
    le_trans (by exact_mod_cast hH_card) (Nat.floor_le (by
      have : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hn1
      nlinarith))
  -- Unconditional correlation ≥ 2ε - 2 exp(...) ≥ ε
  letI := (dec m).instFintype i
  have hcorr := adaptive_uncond_corr_ge hn1 g hg hα0.le hαδ (by dsimp [ρ] at hδ1; linarith) hε0 hε1 (dec m) i H hH_le
  -- On every feasible leaf ℓ of every positive-mass seed ω, leafSignedCorr ℓ ≤ exp(-L * bα^(q m / L)) * leafCylProb ℓ.1
  have hleaf_le : ∀ (ω : (dec m).Ω i) (ℓ : TreeLeaf (n m)),
      0 < ((dec m).μ i).prob ω → ℓ ∈ ((dec m).tree i ω).feasibleLeaves →
      leafSignedCorr g (g i) H α ℓ ≤ Real.exp (-L * bα ^ ((q m : ℝ) / L)) * leafCylProb g H α ℓ.1 := by
    intro ω ℓ hω hℓ
    set Q := leafDom ℓ.1
    set Q' := Q \ H
    have hprob_nn := leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1
    have hQ_le : Q.card ≤ q m := by
      have hdom := feasibleLeavesAux_dom_card_le ((dec m).tree i ω) (fun _ => none) ℓ hℓ
      have hempty : (leafDom (fun _ : Fin (n m) => (none : Option (ZMod 2)))).card = 0 := by simp [leafDom]
      rw [hempty, zero_add] at hdom
      exact le_trans hdom ((dec m).depth_le i ω)
    by_cases hsp : InColumnSpan g (g i) Q'
    · -- Deletion monotonicity gives MarkedViewHasCutWidthLe g (g i) Q' w
      have hcw_Q' : MarkedViewHasCutWidthLe g (g i) Q' w :=
        markedViewHasCutWidthLe_subset g (g i) (Finset.sdiff_subset (s := Q) (t := H)) (hcw_g i ω ℓ hω hℓ)
      obtain ⟨v, rStar, pos, hrStar, hpos_ne, hpos_eq, hcw_v⟩ := hcw_Q'
      -- Transport to Fin Q'.card via eV : Fin Q'.card ≃ ↥Q'
      let eV : Fin Q'.card ≃ ↥Q' := (Fintype.equivFinOfCardEq (Fintype.card_coe Q')).symm
      let gV : Fin Q'.card → (Fin (Module.finrank (ZMod 2) (C m)) → ZMod 2) := fun r => g (eV r).1
      have hspan_V : ∃ R : Finset (Fin Q'.card), ∑ r ∈ R, gV r = g i := by
        obtain ⟨R, hRQ', hR⟩ := (inColumnSpan_iff_exists_recovery g (g i) Q').mp hsp
        refine ⟨Finset.univ.filter (fun r : Fin Q'.card => (eV r).1 ∈ R), ?_⟩
        rw [← hR]
        refine Finset.sum_bij (fun r _ => (eV r).1)
          (fun r hr => (Finset.mem_filter.mp hr).2)
          (fun r₁ _ r₂ _ h => eV.injective (Subtype.ext h))
          (fun a ha => ⟨eV.symm ⟨a, hRQ' ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, by simp⟩)
          (fun _ _ => rfl)
      have htrellis := trellis_flow_packing gV (g i) hgi_ne hspan_V v rStar hrStar
        (eV.toEmbedding.trans pos) (fun r => hpos_ne (eV r)) (fun r => hpos_eq (eV r)) hcw_v
        (fun _ => 1) (fun _ => zero_le_one)
      -- minRecoveryCost gV (g i) 1 ≥ t + 1 by hitting-set property
      have hmin_ge : ((t : ℝ) + 1) ≤ minRecoveryCost gV (g i) (fun _ => 1) := by
        unfold minRecoveryCost
        have hne_rec : {cost : ℝ | ∃ R : Finset (Fin Q'.card), ∑ r ∈ R, gV r = g i ∧ cost = ∑ _r ∈ R, (1 : ℝ)}.Nonempty := by
          obtain ⟨R, hR⟩ := hspan_V; exact ⟨∑ _r ∈ R, (1 : ℝ), R, hR, rfl⟩
        refine le_csInf hne_rec ?_
        rintro _ ⟨R, hR, rfl⟩
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        -- Image of R under eV is a recovery of g i inside Q' = Q \ H, hence has size ≥ t + 1
        set R' : Finset (Fin (n m)) := R.image (fun r => (eV r).1)
        have hR'_rec : IsRecovery g (g i) R' := by
          unfold IsRecovery; rw [← hR, Finset.sum_image (fun r₁ _ r₂ _ h => eV.injective (Subtype.ext h))]
        have hR'_card : R'.card = R.card :=
          Finset.card_image_of_injective R (fun r₁ r₂ h => eV.injective (Subtype.ext h))
        have hR'_big : t + 1 ≤ R.card := by
          by_contra hlt; push Not at hlt
          obtain ⟨a, ha⟩ := hhit R' (by omega) hR'_rec
          rw [Finset.mem_inter] at ha
          rcases Finset.mem_image.mp ha.2 with ⟨r, _, rfl⟩
          exact (Finset.mem_sdiff.mp (eV r).2).2 ha.1
        exact_mod_cast hR'_big
      -- Transport wStar gV ≤ wStar (fun j : ↥Q' => g j.1)
      have hw_eq : wStar gV (g i) (fun _ => 1) ≤ wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) := by
        unfold wStar
        have hne1 : {w : ℝ | ∃ x : Finset (Fin Q'.card) → ℝ, IsFracPacking gV (g i) (fun _ => 1) x ∧ w = ∑ B, x B}.Nonempty :=
          ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun _ => by simp⟩, by simp⟩
        have hbdd2 : BddAbove {w : ℝ | ∃ x : Finset ↥Q' → ℝ, IsFracPacking (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) x ∧ w = ∑ B, x B} := by
          obtain ⟨R, hR⟩ := hspan_V
          refine ⟨(R.card : ℝ), ?_⟩
          rintro _ ⟨x', hx', rfl⟩
          have hS' : ∑ j ∈ R.image eV, g j.1 = g i := by
            rw [Finset.sum_image (fun _ _ _ _ h => eV.injective h)]; exact hR
          have hle := fracPacking_le_recoveryCost (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) hx' hS'
          simpa [Finset.card_image_of_injective _ eV.injective] using hle
        refine csSup_le hne1 ?_
        rintro _ ⟨x, hx, rfl⟩
        let x' : Finset ↥Q' → ℝ := fun B' => x (B'.image eV.symm)
        have hx'_pack : IsFracPacking (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) x' := by
          refine ⟨fun B' => hx.1 _, fun B' hB' => ?_, fun j => ?_⟩
          · have hblk := hx.2.1 (B'.image eV.symm) hB'
            intro hsp2; apply hblk
            have himg : (fun j : ↥Q' => g j.1) '' ((Finset.univ \ B' : Finset ↥Q') : Set ↥Q') =
                gV '' ((Finset.univ \ B'.image eV.symm : Finset (Fin Q'.card)) : Set (Fin Q'.card)) := by
              ext u; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
                true_and, Finset.mem_image, gV]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact ⟨eV.symm j, fun ⟨j', hj', heq⟩ => hj (eV.symm.injective heq ▸ hj'), by simp⟩
              · rintro ⟨r, hr, rfl⟩
                exact ⟨eV r, fun h => hr ⟨eV r, h, by simp⟩, rfl⟩
            rwa [← himg]
          · have hsum_eq : ∑ B' ∈ Finset.univ.filter (fun B' : Finset ↥Q' => j ∈ B'), x' B' =
                ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin Q'.card) => eV.symm j ∈ B), x B := by
              refine Finset.sum_nbij' (fun B' => B'.image eV.symm) (fun B => B.image eV) ?_ ?_ ?_ ?_ ?_
              · intro B' hB'; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hB').2, rfl⟩⟩
              · intro B hB; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨eV.symm j, (Finset.mem_filter.mp hB).2, by simp⟩⟩
              · intro B' _; ext a; simp only [Finset.mem_image]
                exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.apply_symm_apply] at hba; rwa [← hba],
                  fun ha => ⟨eV.symm a, ⟨a, ha, rfl⟩, by simp⟩⟩
              · intro B _; ext a; simp only [Finset.mem_image]
                exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.symm_apply_apply] at hba; rwa [← hba],
                  fun ha => ⟨eV a, ⟨a, ha, rfl⟩, by simp⟩⟩
              · intro B' _; rfl
            rw [hsum_eq]; exact hx.2.2 (eV.symm j)
        have hsum_x : ∑ B, x B = ∑ B', x' B' := by
          symm
          refine Finset.sum_nbij' (fun B' => B'.image eV.symm) (fun B => B.image eV)
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
            (fun B' _ => by ext a; simp only [Finset.mem_image]; exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.apply_symm_apply] at hba; rwa [← hba], fun ha => ⟨eV.symm a, ⟨a, ha, rfl⟩, by simp⟩⟩)
            (fun B _ => by ext a; simp only [Finset.mem_image]; exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by subst hcb; simp only [Equiv.symm_apply_apply] at hba; rwa [← hba], fun ha => ⟨eV a, ⟨a, ha, rfl⟩, by simp⟩⟩)
            (fun _ _ => rfl)
        rw [hsum_x]; exact le_csSup hbdd2 ⟨x', hx'_pack, rfl⟩
      have hw_ge : L ≤ wStar (fun j : ↥Q' => g j.1) (g i) (fun _ => 1) :=
        le_trans (mul_le_mul_of_nonneg_left hmin_ge (by positivity)) (le_trans htrellis hw_eq)
      exact le_trans (le_abs_self _) (leafSignedCorr_le_of_wStar g (g i) H hα0 hα1 hL_pos ℓ hQ_le hw_ge)
    · -- Non-spanning leaf: leafSignedCorr = 0
      let eV : Fin Q'.card ≃ ↥Q' := (Fintype.equivFinOfCardEq (Fintype.card_coe Q')).symm
      have hfac := leafSignedCorr_eq_mul_posteriorBias g (g i) H hα0 hα1 ℓ eV
      have hfk := fk_bsc_to_bec (fun r => g (eV r).1) (g i) (fun _ => α) (fun _ => hα0) (fun _ => hα1)
        (fun r => (ℓ.1 (eV r).1).getD 0)
      have hspan0 : ∀ A : Finset (Fin Q'.card), ¬ InColumnSpan (fun r => g (eV r).1) (g i) A := by
        intro A hA; apply hsp; unfold InColumnSpan at hA ⊢
        refine Submodule.span_mono ?_ hA; rintro _ ⟨r, _, rfl⟩; exact ⟨(eV r).1, Finset.mem_coe.mpr (eV r).2, rfl⟩
      have hsum0 : (∑ A : Finset (Fin Q'.card),
          if InColumnSpan (fun r => g (eV r).1) (g i) A then prodBernProb (fun _ => 1 - α / (1 - α)) A else 0) = 0 :=
        Finset.sum_eq_zero fun A _ => by simp [hspan0 A]
      dsimp only at hfk; rw [hsum0] at hfk
      rw [hfac, abs_nonpos_iff.mp hfk, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le hprob_nn
  -- Sum over leaves and average over ω: ε ≤ exp(-L * bα^(q m / L))
  have hexp_ge : ε ≤ Real.exp (-L * bα ^ ((q m : ℝ) / L)) := by
    have htree_le : ∀ ω : (dec m).Ω i, 0 < ((dec m).μ i).prob ω →
        (((dec m).tree i ω).feasibleLeaves.map (leafSignedCorr g (g i) H α)).sum ≤
          Real.exp (-L * bα ^ ((q m : ℝ) / L)) := by
      intro ω hω
      have hlist : ∀ L_list : List (TreeLeaf (n m)),
          (∀ ℓ ∈ L_list, leafSignedCorr g (g i) H α ℓ ≤ Real.exp (-L * bα ^ ((q m : ℝ) / L)) * leafCylProb g H α ℓ.1) →
          (L_list.map (leafSignedCorr g (g i) H α)).sum ≤
            Real.exp (-L * bα ^ ((q m : ℝ) / L)) * (L_list.map (fun ℓ => leafCylProb g H α ℓ.1)).sum := by
        intro L_list; induction L_list with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hle; simp only [List.map_cons, List.sum_cons, mul_add]
          linarith [hle hd List.mem_cons_self, ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))]
      have htot := hlist _ (fun ℓ => hleaf_le ω ℓ hω)
      rwa [leafCylProb_sum_one g H α ((dec m).tree i ω), mul_one] at htot
    have havg : ∑ ω : (dec m).Ω i, ((dec m).μ i).prob ω *
          (((dec m).tree i ω).feasibleLeaves.map (leafSignedCorr g (g i) H α)).sum ≤
        Real.exp (-L * bα ^ ((q m : ℝ) / L)) := by
      calc _ ≤ ∑ ω : (dec m).Ω i, ((dec m).μ i).prob ω * Real.exp (-L * bα ^ ((q m : ℝ) / L)) :=
              Finset.sum_le_sum fun ω _ => by
                rcases (((dec m).μ i).nonneg ω).eq_or_lt with hz | hω
                · rw [← hz, zero_mul, zero_mul]
                · exact mul_le_mul_of_nonneg_left (htree_le ω hω) hω.le
        _ = Real.exp (-L * bα ^ ((q m : ℝ) / L)) := by rw [← Finset.sum_mul, ((dec m).μ i).sum_one, one_mul]
    linarith
  -- Apply pathwidth_lcc_query_lb
  have hq_lb := pathwidth_lcc_query_lb (w := w) (q := q m) (t := t) hb0 hb1 hε0 (by dsimp [ρ] at hε1; linarith) hexp_ge
  -- Compare L ≥ 2^(-w) * lam * ln(n m) and ln L - ln ln(1/ε) ≥ (1/2) * ln ln(n m)
  have hlogn_pos : 0 < Real.log (n m : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogn_big
  have hloglog_ge : 2 * K_shift ≤ Real.log (Real.log (n m : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogn_big
    rwa [Real.log_exp] at this
  have hloglog_pos : 0 < Real.log (Real.log (n m : ℝ)) := by
    have hK_pos : 0 < K_shift := by dsimp [K_shift]; linarith [abs_nonneg (Real.log (((2 : ℝ) ^ w)⁻¹ * lam)), abs_nonneg (Real.log (Real.log (1 / ε)))]
    linarith
  have hL_ge : ((2 : ℝ) ^ w)⁻¹ * lam * Real.log (n m : ℝ) ≤ L := by
    have ht1 : lam * Real.log (n m : ℝ) ≤ (t : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    dsimp [L]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht1 (by positivity)
  have hlogL_ge : (1 / 2) * Real.log (Real.log (n m : ℝ)) ≤ Real.log L - Real.log (Real.log (1 / ε)) := by
    have h1 := Real.log_le_log (by positivity) hL_ge
    rw [Real.log_mul (by positivity) hlogn_pos.ne'] at h1
    have h2 : -|Real.log (((2 : ℝ) ^ w)⁻¹ * lam)| ≤ Real.log (((2 : ℝ) ^ w)⁻¹ * lam) := neg_abs_le _
    have h3 : Real.log (Real.log (1 / ε)) ≤ |Real.log (Real.log (1 / ε))| := le_abs_self _
    dsimp [K_shift] at hloglog_ge
    linarith
  have hfinal : lam / (2 * Real.log (1 / bα)) * ((2 : ℝ) ^ w)⁻¹ * Real.log (n m : ℝ) *
      Real.log (Real.log (n m : ℝ)) ≤ (L / Real.log (1 / bα)) * (Real.log L - Real.log (Real.log (1 / ε))) := by
    calc lam / (2 * Real.log (1 / bα)) * ((2 : ℝ) ^ w)⁻¹ * Real.log (n m : ℝ) * Real.log (Real.log (n m : ℝ))
        = ((((2 : ℝ) ^ w)⁻¹ * lam * Real.log (n m : ℝ)) / Real.log (1 / bα)) * ((1 / 2) * Real.log (Real.log (n m : ℝ))) := by
            field_simp [hlogb_pos.ne']
      _ ≤ (L / Real.log (1 / bα)) * (Real.log L - Real.log (Real.log (1 / ε))) :=
            mul_le_mul (div_le_div_of_nonneg_right hL_ge hlogb_pos.le) hlogL_ge (by positivity) (div_nonneg hL_pos.le hlogb_pos.le)
  exact le_trans hfinal hq_lb

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
