import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusNetwork
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusDimensionOrder
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusAllReduceConverse
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusAllReduceAchieve
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.ContraPolymatroid
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.AnisotropicGain

/-!
# Exact Multi-Collective Capacity Regions (Theorems 2 & 3, Corollary 1)

This module assembles the exact concurrent multi-collective capacity regions on a
`d`-dimensional full-duplex torus `V = ∏_r ZMod (m r)` (`m r ≥ 3`) with uniform directed link
capacity `B > 0`:

- **Definition 2** (`ConcurrentFeasible` and `ConcurrentFeasibleSymA2A`): operational
  feasibility under separate per-session link budgets (1) for `K` sub-torus AllReduce sessions
  over a finite abelian group `G` (`|G| ≥ 2`), `A` uniform sub-torus All-to-All sessions, and
  one-hop Pipeline Parallelism (PP) shifts `RPPp, RPPm`.
- **Theorem 3 (`thm:asym`)** (`torus_asym_capacity_region`): exact directed-quasimetric
  multi-collective capacity region under arbitrary unidirectional PP and unrestricted
  multicommodity All-to-All routing.
- **Theorem 2 (`thm:3dpar`)** (`torus_3dpar_capacity_region_case1`,
  `torus_3dpar_capacity_region_case2`): exact 3D-parallelism capacity region under either
  (i) PP symmetric on `⋃_a E_a` with unrestricted A2A, or (ii) direction-symmetric (`50/50`)
  shortest-path A2A with arbitrary asymmetric PP.
- **Corollary 1 (`cor:aniso`)** (`aniso_finite_kappa_tendsto`): finite-`κ` convergence of the
  normalized Theorem 2 facets on `m^{⊗(d-1)} × (κ m)` to `AnisoLimitRegion d m`.
-/

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

open Filter Topology

/-! ### 1. Definition 2: Concurrent Multi-Collective Feasibility -/

/-- One-hop Pipeline Parallelism (PP) link load `f^{PP}` on link `l`:
    `RPPp r` on `L_r^+`, `RPPm r` on `L_r^-`, `0` elsewhere. -/
noncomputable def ppLinkBudget {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (RPPp RPPm : Fin d → ℝ) : TorusVertex m × TorusVertex m → ℝ :=
  uniformTorusBudget m RPPp RPPm

/-- **Definition 2 (Concurrent Feasibility, Unrestricted Multicommodity A2A):**
    There exist nonnegative per-session link budgets `fAR k`, `fA2A a` such that:
    1. On every directed link `l ∈ torusLinks m`,
       `∑ k, fAR k l + ∑ a, fA2A a l + ppLinkBudget m RPPp RPPm l ≤ B`.
    2. Each AllReduce session `k` is operationally feasible (`TorusAllReduceFeasible`)
       under its link budget `fAR k`.
    3. Each All-to-All session `a` admits a feasible multicommodity flow (`MultiCommodityFlow`)
       under its link budget `fA2A a`. -/
def ConcurrentFeasible {d K A : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] (B : ℝ)
    (S : Fin K → Finset (Fin d)) (G : Type*) [CommGroup G] [Fintype G] (RAR : Fin K → ℝ)
    (E : Fin A → Finset (Fin d)) (RA2A : Fin A → ℝ)
    (RPPp RPPm : Fin d → ℝ) : Prop :=
  ∃ (fAR : Fin K → TorusVertex m × TorusVertex m → ℝ)
    (fA2A : Fin A → TorusVertex m × TorusVertex m → ℝ),
    (∀ k l, 0 ≤ fAR k l) ∧
    (∀ a l, 0 ≤ fA2A a l) ∧
    (∀ l ∈ torusLinks m,
      (∑ k : Fin K, fAR k l) + (∑ a : Fin A, fA2A a l) + ppLinkBudget m RPPp RPPm l ≤ B) ∧
    (∀ k : Fin K, TorusAllReduceFeasible m (S k) G (RAR k) (fAR k)) ∧
    (∀ a : Fin A, Nonempty (MultiCommodityFlow (torusLinks m) (fA2A a)
      (torusA2ADemand m (E a) (RA2A a))))

/-- **Definition 2, Case (ii) (Direction-Symmetric 50/50 Shortest-Path A2A):**
    Same as `ConcurrentFeasible`, except each All-to-All session `a` is constrained to
    direction-symmetric (`50/50`) shortest-path routing with exact per-direction load
    `(1/2) * L̄_r^{(E_a)} * R_{A2A}^{(a)}` averaged over `L_r^+` and `L_r^-` separately (`r ∈ E_a`,
    `0` for `r ∉ E_a`). -/
def ConcurrentFeasibleSymA2A {d K A : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] (B : ℝ)
    (S : Fin K → Finset (Fin d)) (G : Type*) [CommGroup G] [Fintype G] (RAR : Fin K → ℝ)
    (E : Fin A → Finset (Fin d)) (RA2A : Fin A → ℝ)
    (RPPp RPPm : Fin d → ℝ) : Prop :=
  ∃ (fAR : Fin K → TorusVertex m × TorusVertex m → ℝ)
    (fA2A : Fin A → TorusVertex m × TorusVertex m → ℝ),
    (∀ k l, 0 ≤ fAR k l) ∧
    (∀ a l, 0 ≤ fA2A a l) ∧
    (∀ l ∈ torusLinks m,
      (∑ k : Fin K, fAR k l) + (∑ a : Fin A, fA2A a l) + ppLinkBudget m RPPp RPPm l ≤ B) ∧
    (∀ k : Fin K, TorusAllReduceFeasible m (S k) G (RAR k) (fAR k)) ∧
    (∀ a : Fin A, ∃ F : MultiCommodityFlow (torusLinks m) (fA2A a)
        (torusA2ADemand m (E a) (RA2A a)),
      ∀ (r : Fin d) (dir : Bool),
        (∑ v : TorusVertex m, F.linkLoad (v, torusStep r dir v)) =
          (torusCard m : ℝ) *
            (if r ∈ E a then (1 / 2 : ℝ) * torusLbar m (E a) r * RA2A a else 0))

/-! ### 2. Helper: Splitting Directional Residual Budgets Across `K` AllReduce Sessions -/

/-- Given nonnegative demands `req : Fin K → ℝ` with `∑ k, req k ≤ rp + rm` (`rp, rm ≥ 0`),
    there exist nonnegative splits `fp, fm : Fin K → ℝ` such that
    `∑ k, fp k ≤ rp`, `∑ k, fm k ≤ rm`, and `req k ≤ fp k + fm k` for all `k`. -/
private lemma split_two_budgets {K : ℕ} {req : Fin K → ℝ} {rp rm : ℝ}
    (hreq : ∀ k, 0 ≤ req k) (hrp : 0 ≤ rp) (hrm : 0 ≤ rm)
    (hsum : ∑ k : Fin K, req k ≤ rp + rm) :
    ∃ fp fm : Fin K → ℝ,
      (∀ k, 0 ≤ fp k) ∧ (∀ k, 0 ≤ fm k) ∧
      (∑ k : Fin K, fp k ≤ rp) ∧ (∑ k : Fin K, fm k ≤ rm) ∧
      (∀ k, req k ≤ fp k + fm k) := by
  by_cases h0 : rp + rm = 0
  · have hreq0 : ∀ k, req k = 0 := by
      intro k
      have hle : req k ≤ ∑ k' : Fin K, req k' := Finset.single_le_sum (fun k' _ => hreq k') (Finset.mem_univ k)
      linarith [hreq k]
    refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, fun k => by rw [hreq0 k]; linarith⟩
    · simp [hrp]
    · simp [hrm]
  · have hpos : 0 < rp + rm := lt_of_le_of_ne (add_nonneg hrp hrm) (Ne.symm h0)
    refine ⟨fun k => req k * (rp / (rp + rm)), fun k => req k * (rm / (rp + rm)),
      fun k => mul_nonneg (hreq k) (div_nonneg hrp hpos.le),
      fun k => mul_nonneg (hreq k) (div_nonneg hrm hpos.le), ?_, ?_, ?_⟩
    · rw [← Finset.sum_mul]
      calc (∑ k : Fin K, req k) * (rp / (rp + rm))
          ≤ (rp + rm) * (rp / (rp + rm)) := mul_le_mul_of_nonneg_right hsum (div_nonneg hrp hpos.le)
        _ = rp := mul_div_cancel₀ rp (ne_of_gt hpos)
    · rw [← Finset.sum_mul]
      calc (∑ k : Fin K, req k) * (rm / (rp + rm))
          ≤ (rp + rm) * (rm / (rp + rm)) := mul_le_mul_of_nonneg_right hsum (div_nonneg hrm hpos.le)
        _ = rm := mul_div_cancel₀ rm (ne_of_gt hpos)
    · intro k
      have hne : rp + rm ≠ 0 := ne_of_gt hpos
      have heq : req k * (rp / (rp + rm)) + req k * (rm / (rp + rm)) = req k := by field_simp
      linarith

/-- Helper: evaluate `ppLinkBudget m RPPp RPPm` on `(v, torusStep r true v)` and `(v, torusStep r false v)`. -/
private lemma ppLinkBudget_eval {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (RPPp RPPm : Fin d → ℝ) (r : Fin d) (v : TorusVertex m) :
    ppLinkBudget m RPPp RPPm (v, torusStep r true v) = RPPp r ∧
    ppLinkBudget m RPPp RPPm (v, torusStep r false v) = RPPm r := by
  exact ⟨uniformTorusBudget_eval_plus hm RPPp RPPm r v,
         uniformTorusBudget_eval_minus hm RPPp RPPm r v⟩

/-- Helper: build a `MultiCommodityFlow` from `torusDimOrderFlowFn` given link load bounds. -/
private noncomputable def mkDimOrderFlow {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (E : Finset (Fin d)) {R : ℝ} (hR : 0 ≤ R)
    (θ : Fin d → ℕ → ℝ) (hθ : ∀ r δ, 0 ≤ θ r δ ∧ θ r δ ≤ 1)
    (cap : TorusVertex m × TorusVertex m → ℝ)
    (hcap_p : ∀ r v,
      (if r ∈ E then (axisProd m E / ((m r : ℝ) * (axisProd m E - 1)) * R) *
        ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θ r δ else 0) ≤ cap (v, torusStep r true v))
    (hcap_m : ∀ r v,
      (if r ∈ E then (axisProd m E / ((m r : ℝ) * (axisProd m E - 1)) * R) *
        ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θ r δ) else 0) ≤
        cap (v, torusStep r false v)) :
    MultiCommodityFlow (torusLinks m) cap (torusA2ADemand m E R) where
  flow := torusDimOrderFlowFn m E R θ
  flow_nonneg := fun s t l => by
    unfold torusDimOrderFlowFn
    refine Finset.sum_nonneg fun r _ => ?_
    unfold torusDimOrderAxisFlow
    have hM_ge1 : ∀ r', 1 ≤ m r' := fun r' => by have := hm r'; omega
    split_ifs with h1 h2
    · exact le_rfl
    · by_cases hE : E.Nonempty
      · have hME : (3 : ℝ) ≤ axisProd m E := by
          obtain ⟨r0, hr0⟩ := hE
          have h1' : (m r0 : ℝ) ≤ axisProd m E := by
            unfold axisProd
            have hle : m r0 ≤ ∏ r' ∈ E, m r' :=
              Finset.single_le_prod' (fun r' _ => hM_ge1 r') hr0
            exact_mod_cast hle
          have h3 : (3 : ℝ) ≤ (m r0 : ℝ) := by exact_mod_cast hm r0
          linarith
        have hlam : 0 ≤ R / (axisProd m E - 1) := div_nonneg hR (by linarith)
        dsimp only
        split_ifs
        · exact mul_nonneg (hθ r _).1 hlam
        · exact le_rfl
      · exfalso
        have hemp : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
        apply h1.1
        funext r'
        exact h1.2.1 r' (by simp [hemp])
    · by_cases hE : E.Nonempty
      · have hME : (3 : ℝ) ≤ axisProd m E := by
          obtain ⟨r0, hr0⟩ := hE
          have h1' : (m r0 : ℝ) ≤ axisProd m E := by
            unfold axisProd
            have hle : m r0 ≤ ∏ r' ∈ E, m r' :=
              Finset.single_le_prod' (fun r' _ => hM_ge1 r') hr0
            exact_mod_cast hle
          have h3 : (3 : ℝ) ≤ (m r0 : ℝ) := by exact_mod_cast hm r0
          linarith
        have hlam : 0 ≤ R / (axisProd m E - 1) := div_nonneg hR (by linarith)
        dsimp only
        exact mul_nonneg (sub_nonneg.mpr (hθ r (t r - s r).val).2) hlam
      · exfalso
        have hemp : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
        apply h1.1
        funext r'
        exact h1.2.1 r' (by simp [hemp])
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  flow_support := fun s t l hl => by
    unfold torusDimOrderFlowFn
    refine Finset.sum_eq_zero fun r _ => ?_
    unfold torusDimOrderAxisFlow
    have hne1 : l.2 ≠ torusStep r true l.1 := fun h => hl (by
      unfold torusLinks torusLinksSub
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _ ?_⟩
      refine Finset.mem_image.mpr ⟨l.1, Finset.mem_univ l.1, Prod.ext rfl h.symm⟩)
    have hne2 : l.2 ≠ torusStep r false l.1 := fun h => hl (by
      unfold torusLinks torusLinksSub
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _ ?_⟩
      refine Finset.mem_image.mpr ⟨l.1, Finset.mem_univ l.1, Prod.ext rfl h.symm⟩)
    split_ifs <;> simp_all
  conservation := fun s t v => torusDimOrderFlowFn_conservation hm E R θ s t v
  cap_bound := fun l hl => by
    unfold torusLinks torusLinksSub at hl
    rcases Finset.mem_biUnion.mp hl with ⟨r, _, hr⟩
    rcases Finset.mem_union.mp hr with hp | hm'
    · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      rw [torusDimOrderFlowFn_load hm E R θ r v |>.1]
      exact hcap_p r v
    · rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
      rw [torusDimOrderFlowFn_load hm E R θ r v |>.2]
      exact hcap_m r v

/-- Helper: given `cAvg ∈ Q(∑_k RAR_k g_{S_k})`, build operational AllReduce budgets `fpAR, fmAR`
    for all `K` sessions fitting inside `resP, resM`. -/
private lemma achieve_allreduce_sessions {d K : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r)
    (S : Fin K → Finset (Fin d)) {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {RAR : Fin K → ℝ} (hRAR : ∀ k, 0 ≤ RAR k)
    {resP resM : Fin d → ℝ} (hresP : ∀ r, 0 ≤ resP r) (hresM : ∀ r, 0 ≤ resM r)
    (hfacets : ∀ J : Finset (Fin d), J.Nonempty →
      ∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k ≤
        ∑ r ∈ J, (resP r + resM r)) :
    ∃ (fpAR fmAR : Fin K → Fin d → ℝ),
      (∀ k r, 0 ≤ fpAR k r) ∧ (∀ k r, 0 ≤ fmAR k r) ∧
      (∀ r, ∑ k : Fin K, fpAR k r ≤ resP r) ∧
      (∀ r, ∑ k : Fin K, fmAR k r ≤ resM r) ∧
      (∀ k, TorusAllReduceFeasible m (S k) G (RAR k) (uniformTorusBudget m (fpAR k) (fmAR k))) := by
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by have := hm r; omega
  by_cases hpos_ex : ∃ k : Fin K, 0 < RAR k
  · -- Apply Edmonds' Minkowski sum (`contraPolymatroid_minkowski_sum`) to `cAvg r := (resP r + resM r) / 2`!
    let cAvg : Fin d → ℝ := fun r => (resP r + resM r) / 2
    have hcAvg_mem : cAvg ∈ contraPolymatroid (fun J => ∑ k : Fin K, RAR k * gSubtorus m (S k) J) := by
      refine ⟨fun r => div_nonneg (add_nonneg (hresP r) (hresM r)) zero_le_two, fun J => ?_⟩
      by_cases hJ : J.Nonempty
      · have hf := hfacets J hJ
        have hL : ∑ k : Fin K, RAR k * gSubtorus m (S k) J =
            (∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold gSubtorus axisProd
          ring
        have hR : ∑ r ∈ J, cAvg r = (∑ r ∈ J, (resP r + resM r)) / 2 := by
          simp only [cAvg, Finset.sum_div]
        linarith
      · have hemp : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
        subst hemp
        simp [gSubtorus, axisProd]
    have hmink := contraPolymatroid_minkowski_sum
      (fun k => gSubtorus m (S k)) (fun k => gSubtorus_isSupermodularRank hm_ge1 (S k))
      RAR hRAR hpos_ex
    rw [← hmink] at hcAvg_mem
    rcases hcAvg_mem with ⟨us, hus, hcAvg_eq⟩
    -- Decompose each `us k ∈ contraPolymatroid (g_{S_k})` as `vk + slack_k` with `vk ∈ conv(greedyVertices)`
    have hdecomp : ∀ k : Fin K, ∃ v ∈ convexHull ℝ (Set.range (greedyVertex (gSubtorus m (S k)))),
        ∀ r : Fin d, v r ≤ us k r := by
      intro k
      have hk := hus k
      rw [contraPolymatroid_eq_convexHull_add_nonneg (gSubtorus_isSupermodularRank hm_ge1 (S k))] at hk
      rcases hk with ⟨v, hv, w, hw, heq⟩
      refine ⟨v, hv, fun r => ?_⟩
      have := congrFun heq r
      simp only [Pi.add_apply] at this
      linarith [hw r]
    choose v hv_mem hv_le using hdecomp
    -- For each `r`, `∑ k, 2 * (RAR k * v k r) ≤ resP r + resM r`
    have hreq_nn : ∀ k r, 0 ≤ 2 * (RAR k * v k r) := by
      intro k r
      have hv_nn : 0 ≤ v k r := by
        have hv_mem' := hv_mem k
        rw [convexHull_eq] at hv_mem'
        rcases hv_mem' with ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩
        rw [← hcm, t.centerMass_eq_of_sum_1 z hw1]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun i hi => ?_
        obtain ⟨σ, hσ⟩ := hz i hi
        rw [← hσ]
        exact mul_nonneg (hw0 i hi)
          ((greedyVertex_mem_contraPolymatroid (gSubtorus_isSupermodularRank hm_ge1 (S k)) σ).1 r)
      exact mul_nonneg zero_le_two (mul_nonneg (hRAR k) hv_nn)
    have hreq_sum : ∀ r : Fin d, ∑ k : Fin K, 2 * (RAR k * v k r) ≤ resP r + resM r := by
      intro r
      have h1 : ∑ k : Fin K, RAR k * v k r ≤ cAvg r := by
        rw [hcAvg_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv_le k r) (hRAR k)
      have h2 : ∑ k : Fin K, 2 * (RAR k * v k r) = 2 * ∑ k : Fin K, RAR k * v k r :=
        (Finset.mul_sum _ _ _).symm
      simp only [cAvg] at h1
      linarith
    -- Split `resP r, resM r` across `k : Fin K` using `split_two_budgets`
    have hsplit : ∀ r : Fin d, ∃ fp fm : Fin K → ℝ,
        (∀ k, 0 ≤ fp k) ∧ (∀ k, 0 ≤ fm k) ∧
        (∑ k : Fin K, fp k ≤ resP r) ∧ (∑ k : Fin K, fm k ≤ resM r) ∧
        (∀ k, 2 * (RAR k * v k r) ≤ fp k + fm k) :=
      fun r => split_two_budgets (fun k => hreq_nn k r) (hresP r) (hresM r) (hreq_sum r)
    choose fpR fmR hfpR_nn hfmR_nn hfpR_sum hfmR_sum hreq_le using hsplit
    refine ⟨fun k r => fpR r k, fun k r => fmR r k,
      fun k r => hfpR_nn r k, fun k r => hfmR_nn r k, hfpR_sum, hfmR_sum, fun k => ?_⟩
    exact torus_allreduce_achievable hm (S k) hG (hRAR k) ⟨v k, hv_mem k, rfl⟩
      (fun r => hfpR_nn r k) (fun r => hfmR_nn r k) (fun r => hreq_le r k)
  · -- All `RAR k = 0`: zero budgets suffice!
    push_neg at hpos_ex
    have hRAR0 : ∀ k, RAR k = 0 := fun k => le_antisymm (hpos_ex k) (hRAR k)
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl,
      fun r => by simp [hresP r], fun r => by simp [hresM r], fun k => ?_⟩
    rw [hRAR0 k]
    exact torus_allreduce_achievable hm (S k) hG le_rfl
      (u := (0 : ℝ) • greedyVertex (gSubtorus m (S k)) (Equiv.refl _))
      ⟨greedyVertex (gSubtorus m (S k)) (Equiv.refl _),
       subset_convexHull ℝ _ ⟨Equiv.refl _, rfl⟩, rfl⟩
      (fun _ => le_rfl) (fun _ => le_rfl) (fun r => by simp)

/-! ### 3. Theorem 3: Exact Multi-Collective Capacity Region with Asymmetric PP -/

/-- **Theorem 3 (Exact Multi-Collective Capacity Region with Arbitrary Unidirectional PP):**
    For a `d`-dimensional full-duplex torus (`m_r ≥ 3`) with link capacity `B > 0`, `K` sub-torus
    AllReduces over a finite abelian group `G` (`|G| ≥ 2`), `A` uniform sub-torus All-to-Alls,
    and arbitrary one-hop PP shifts `RPPp, RPPm ≥ 0`, the concurrent workload is feasible if and
    only if:
    1. `RPPp r ≤ B` and `RPPm r ≤ B` for all `r`,
    2. `effectiveDemand m E RA2A r ≤ ringDmax (m r) (B - RPPp r) (B - RPPm r)` for all `r`, and
    3. for every nonempty `J ⊆ Fin d`,
       `∑ k, 2 * (M_{J ∩ S_k} - 1) / M_{S_k} * RAR k ≤ ∑_{r ∈ J} (b_r^+ + b_r^- - Φ_{m_r}(D_r; b_r^+, b_r^-))`,
       where `b_r^± := B - RPP^±_r`. -/
theorem torus_asym_capacity_region {d K A : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) {B : ℝ} (hB : 0 < B)
    (S : Fin K → Finset (Fin d)) {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {RAR : Fin K → ℝ} (hRAR : ∀ k, 0 ≤ RAR k)
    (E : Fin A → Finset (Fin d)) {RA2A : Fin A → ℝ} (hRA2A : ∀ a, 0 ≤ RA2A a)
    {RPPp RPPm : Fin d → ℝ} (hRPPp : ∀ r, 0 ≤ RPPp r) (hRPPm : ∀ r, 0 ≤ RPPm r) :
    ConcurrentFeasible m B S G RAR E RA2A RPPp RPPm ↔
      (∀ r : Fin d, RPPp r ≤ B ∧ RPPm r ≤ B) ∧
      (∀ r : Fin d, effectiveDemand m E RA2A r ≤ ringDmax (m r) (B - RPPp r) (B - RPPm r)) ∧
      (∀ J : Finset (Fin d), J.Nonempty →
        ∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k ≤
          ∑ r ∈ J, ((B - RPPp r) + (B - RPPm r) -
            ringPhi (m r) (effectiveDemand m E RA2A r) (B - RPPp r) (B - RPPm r))) := by
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by have := hm r; omega
  have hN_pos : (0 : ℝ) < (torusCard m : ℝ) := by
    rw [torusCard_cast_eq_axisProd]; exact axisProd_pos hm_ge1 _
  constructor
  · -- Converse
    rintro ⟨fAR, fA2A, hfAR_nn, hfA2A_nn, hbud, hAR_feas, hA2A_feas⟩
    let F : ∀ a : Fin A, MultiCommodityFlow (torusLinks m) (fA2A a) (torusA2ADemand m (E a) (RA2A a)) :=
      fun a => Classical.choice (hA2A_feas a)
    have hPP_le : ∀ r : Fin d, RPPp r ≤ B ∧ RPPm r ≤ B := by
      intro r
      let v0 : TorusVertex m := fun _ => 0
      have hmemP : (v0, torusStep r true v0) ∈ torusLinks m := by
        unfold torusLinks torusLinksSub
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨v0, Finset.mem_univ v0, rfl⟩)⟩
      have hmemM : (v0, torusStep r false v0) ∈ torusLinks m := by
        unfold torusLinks torusLinksSub
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v0, Finset.mem_univ v0, rfl⟩)⟩
      have hbP := hbud _ hmemP
      have hbM := hbud _ hmemM
      rw [(ppLinkBudget_eval hm RPPp RPPm r v0).1] at hbP
      rw [(ppLinkBudget_eval hm RPPp RPPm r v0).2] at hbM
      have hAR_nn_p : 0 ≤ ∑ k : Fin K, fAR k (v0, torusStep r true v0) := Finset.sum_nonneg fun k _ => hfAR_nn k _
      have hA2A_nn_p : 0 ≤ ∑ a : Fin A, fA2A a (v0, torusStep r true v0) := Finset.sum_nonneg fun a _ => hfA2A_nn a _
      have hAR_nn_m : 0 ≤ ∑ k : Fin K, fAR k (v0, torusStep r false v0) := Finset.sum_nonneg fun k _ => hfAR_nn k _
      have hA2A_nn_m : 0 ≤ ∑ a : Fin A, fA2A a (v0, torusStep r false v0) := Finset.sum_nonneg fun a _ => hfA2A_nn a _
      exact ⟨by linarith, by linarith⟩
    -- Axis-projected A2A converse on each axis `r`
    have hA2A_axis : ∀ r : Fin d,
        effectiveDemand m E RA2A r ≤ ringDmax (m r) (B - RPPp r) (B - RPPm r) ∧
        ringPhi (m r) (effectiveDemand m E RA2A r) (B - RPPp r) (B - RPPm r) ≤
          (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)) / (torusCard m : ℝ) +
          (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)) / (torusCard m : ℝ) := by
      intro r
      refine torus_allToAll_axis_converse hm E RA2A hRA2A fA2A F r (bp := B - RPPp r) (bm := B - RPPm r) ?_ ?_
      · rw [div_le_iff₀ hN_pos]
        calc ∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)
            ≤ ∑ _v : TorusVertex m, (B - RPPp r) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hmemP : (v, torusStep r true v) ∈ torusLinks m := by
                unfold torusLinks torusLinksSub
                exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)⟩
              have hload : ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v) ≤
                  ∑ a : Fin A, fA2A a (v, torusStep r true v) :=
                Finset.sum_le_sum fun a _ => (F a).cap_bound _ hmemP
              have hbP := hbud _ hmemP
              rw [(ppLinkBudget_eval hm RPPp RPPm r v).1] at hbP
              have hAR_nn : 0 ≤ ∑ k : Fin K, fAR k (v, torusStep r true v) := Finset.sum_nonneg fun k _ => hfAR_nn k _
              linarith
          _ = (B - RPPp r) * (torusCard m : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← torusCard_eq_card m, mul_comm]
      · rw [div_le_iff₀ hN_pos]
        calc ∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)
            ≤ ∑ _v : TorusVertex m, (B - RPPm r) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hmemM : (v, torusStep r false v) ∈ torusLinks m := by
                unfold torusLinks torusLinksSub
                exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)⟩
              have hload : ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v) ≤
                  ∑ a : Fin A, fA2A a (v, torusStep r false v) :=
                Finset.sum_le_sum fun a _ => (F a).cap_bound _ hmemM
              have hbM := hbud _ hmemM
              rw [(ppLinkBudget_eval hm RPPp RPPm r v).2] at hbM
              have hAR_nn : 0 ≤ ∑ k : Fin K, fAR k (v, torusStep r false v) := Finset.sum_nonneg fun k _ => hfAR_nn k _
              linarith
          _ = (B - RPPm r) * (torusCard m : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← torusCard_eq_card m, mul_comm]
    refine ⟨hPP_le, fun r => (hA2A_axis r).1, fun J _ => ?_⟩
    -- Sum `torus_allreduce_converse` over `k : Fin K`
    have hAR_sum : ∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k ≤
        (∑ l ∈ torusLinksSub m J, ∑ k : Fin K, fAR k l) / (torusCard m : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_le_sum fun k _ =>
        torus_allreduce_converse hm hG (hRAR k) (hfAR_nn k) (hAR_feas k) J
    -- Average link budget over `L_J`
    have hbud_J : ∑ l ∈ torusLinksSub m J, ∑ k : Fin K, fAR k l ≤
        ∑ l ∈ torusLinksSub m J, (B - ppLinkBudget m RPPp RPPm l - ∑ a : Fin A, (F a).linkLoad l) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hl_mem : l ∈ torusLinks m :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ J) hl
      have hb := hbud l hl_mem
      have hload : ∑ a : Fin A, (F a).linkLoad l ≤ ∑ a : Fin A, fA2A a l :=
        Finset.sum_le_sum fun a _ => (F a).cap_bound l hl_mem
      linarith
    have havg_J : (∑ l ∈ torusLinksSub m J, (B - ppLinkBudget m RPPp RPPm l - ∑ a : Fin A, (F a).linkLoad l)) /
        (torusCard m : ℝ) =
        ∑ r ∈ J, ((B - RPPp r) + (B - RPPm r) -
          ((∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)) / (torusCard m : ℝ) +
           (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)) / (torusCard m : ℝ))) := by
      rw [sum_torusLinksSub hm J, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hP : ∑ v : TorusVertex m,
            (B - ppLinkBudget m RPPp RPPm (v, torusStep r true v) -
              ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)) =
          (torusCard m : ℝ) * (B - RPPp r) -
            ∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v) := by
        have h1 : ∀ v : TorusVertex m,
            B - ppLinkBudget m RPPp RPPm (v, torusStep r true v) -
              ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v) =
            (B - RPPp r) - ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v) := fun v => by
          rw [(ppLinkBudget_eval hm RPPp RPPm r v).1]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← torusCard_eq_card m]
      have hM : ∑ v : TorusVertex m,
            (B - ppLinkBudget m RPPp RPPm (v, torusStep r false v) -
              ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)) =
          (torusCard m : ℝ) * (B - RPPm r) -
            ∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v) := by
        have h1 : ∀ v : TorusVertex m,
            B - ppLinkBudget m RPPp RPPm (v, torusStep r false v) -
              ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v) =
            (B - RPPm r) - ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v) := fun v => by
          rw [(ppLinkBudget_eval hm RPPp RPPm r v).2]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← torusCard_eq_card m]
      rw [hP, hM]
      have hN_ne : (torusCard m : ℝ) ≠ 0 := ne_of_gt hN_pos
      field_simp; ring
    have hstep1 := le_trans hAR_sum (div_le_div_of_nonneg_right hbud_J hN_pos.le)
    rw [havg_J] at hstep1
    refine le_trans hstep1 (Finset.sum_le_sum fun r _ => ?_)
    linarith [(hA2A_axis r).2]
  · -- Achievability
    rintro ⟨hPP_le, hDmax, hfacets⟩
    -- Step 1: On each axis `r`, get optimal 1D clockwise routing probabilities `θ r` via Lemma 4!
    have hD_nn : ∀ r : Fin d, 0 ≤ effectiveDemand m E RA2A r := fun r => by
      unfold effectiveDemand
      refine Finset.sum_nonneg fun a _ => ?_
      split_ifs with hrE
      · have hME : (3 : ℝ) ≤ axisProd m (E a) := by
          have h1' : (m r : ℝ) ≤ axisProd m (E a) := by
            unfold axisProd
            exact_mod_cast Finset.single_le_prod' (fun r' _ => hm_ge1 r') hrE
          have h3 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          linarith
        have hmr1 : 0 ≤ (m r : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          linarith
        have hmr : 0 < (m r : ℝ) := by exact_mod_cast (by have := hm r; omega : 0 < m r)
        have hME_nn : 0 ≤ axisProd m (E a) := by linarith
        have hME1_nn : 0 ≤ axisProd m (E a) - 1 := by linarith
        have hRa_nn : 0 ≤ RA2A a := hRA2A a
        positivity
      · exact le_rfl
    have h1D : ∀ r : Fin d, ∃ θr : ℕ → ℝ, (∀ δ, 0 ≤ θr δ ∧ θr δ ≤ 1) ∧
        (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θr δ ≤ B - RPPp r ∧
        (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θr δ) ≤ B - RPPm r ∧
        (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θr δ +
        (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θr δ) =
          ringPhi (m r) (effectiveDemand m E RA2A r) (B - RPPp r) (B - RPPm r) := by
      intro r
      obtain ⟨θr, hθr, F, hFp, hFm, hsum⟩ :=
        ring_allToAll_achievable (hm r) (by linarith [(hPP_le r).1]) (by linarith [(hPP_le r).2])
          (hD_nn r) (hDmax r)
      have hcapP : (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θr δ ≤ B - RPPp r := by
        rw [← hFp 0]
        have hmem : ((0 : ZMod (m r)), (0 : ZMod (m r)) + 1) ∈ ringLinks (m r) := by
          unfold ringLinks; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
        have hb := F.cap_bound _ hmem
        simpa [ringCap, MultiCommodityFlow.linkLoad] using hb
      have hcapM : (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θr δ) ≤ B - RPPm r := by
        rw [← hFm 0]
        have hmem : ((0 : ZMod (m r)), (0 : ZMod (m r)) - 1) ∈ ringLinks (m r) := by
          unfold ringLinks; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
        have hb := F.cap_bound _ hmem
        have hne : (-1 : ZMod (m r)) ≠ (1 : ZMod (m r)) := by
          intro h
          have h2 : (2 : ZMod (m r)) = 0 := by linear_combination -h
          have hv : ((2 : ℕ) : ZMod (m r)).val = 2 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
          simp only [Nat.cast_ofNat] at hv
          rw [h2, ZMod.val_zero] at hv; have := hm r; omega
        simpa [ringCap, MultiCommodityFlow.linkLoad, hne] using hb
      have havgP : ringAvgPlus F = (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θr δ := by
        unfold ringAvgPlus
        simp_rw [hFp, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hne : (m r : ℝ) ≠ 0 := by exact_mod_cast (by have := hm r; omega : m r ≠ 0)
        field_simp
      have havgM : ringAvgMinus F = (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θr δ) := by
        unfold ringAvgMinus
        simp_rw [hFm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hne : (m r : ℝ) ≠ 0 := by exact_mod_cast (by have := hm r; omega : m r ≠ 0)
        field_simp
      rw [havgP, havgM] at hsum
      exact ⟨θr, hθr, hcapP, hcapM, hsum⟩
    choose θ hθ hfp_le hfm_le hphi_eq using h1D
    -- Step 2: Per-session A2A directional budgets via `torusDimOrderFlowFn`
    let fpA2A : Fin A → Fin d → ℝ := fun a r =>
      if r ∈ E a then (axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1)) * RA2A a) *
        ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θ r δ else 0
    let fmA2A : Fin A → Fin d → ℝ := fun a r =>
      if r ∈ E a then (axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1)) * RA2A a) *
        ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θ r δ) else 0
    have hfpA2A_nn : ∀ a r, 0 ≤ fpA2A a r := fun a r => by
      simp only [fpA2A]
      split_ifs with hrE
      · have hME : (3 : ℝ) ≤ axisProd m (E a) := by
          have h1' : (m r : ℝ) ≤ axisProd m (E a) := by
            unfold axisProd; exact_mod_cast Finset.single_le_prod' (fun r' _ => hm_ge1 r') hrE
          have h3 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          linarith
        have hmr : (0 : ℝ) < (m r : ℝ) := by exact_mod_cast (by have := hm r; omega : 0 < m r)
        exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (mul_nonneg hmr.le (by linarith))) (hRA2A a))
          (Finset.sum_nonneg fun δ _ => mul_nonneg (Nat.cast_nonneg _) (hθ r δ).1)
      · exact le_rfl
    have hfmA2A_nn : ∀ a r, 0 ≤ fmA2A a r := fun a r => by
      simp only [fmA2A]
      split_ifs with hrE
      · have hME : (3 : ℝ) ≤ axisProd m (E a) := by
          have h1' : (m r : ℝ) ≤ axisProd m (E a) := by
            unfold axisProd; exact_mod_cast Finset.single_le_prod' (fun r' _ => hm_ge1 r') hrE
          have h3 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          linarith
        have hmr : (0 : ℝ) < (m r : ℝ) := by exact_mod_cast (by have := hm r; omega : 0 < m r)
        refine mul_nonneg (mul_nonneg (div_nonneg (by linarith) (mul_nonneg hmr.le (by linarith))) (hRA2A a))
          (Finset.sum_nonneg fun δ hδ => mul_nonneg ?_ (by linarith [(hθ r δ).2]))
        have hle : δ ≤ m r := by have := (Finset.mem_Icc.mp hδ).2; omega
        have : (δ : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hle
        linarith
      · exact le_rfl
    have hsum_fpA2A : ∀ r, ∑ a : Fin A, fpA2A a r =
        (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θ r δ := by
      intro r
      have hmr1 : (m r : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
        linarith
      unfold effectiveDemand
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [fpA2A]
      split_ifs with hrE
      · field_simp
      · simp
    have hsum_fmA2A : ∀ r, ∑ a : Fin A, fmA2A a r =
        (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θ r δ) := by
      intro r
      have hmr1 : (m r : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
        linarith
      unfold effectiveDemand
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [fmA2A]
      split_ifs with hrE
      · field_simp
      · simp
    -- Step 3: Residual capacities `resP, resM ≥ 0` and AllReduce achievability via Edmonds
    let resP : Fin d → ℝ := fun r => B - RPPp r - ∑ a : Fin A, fpA2A a r
    let resM : Fin d → ℝ := fun r => B - RPPm r - ∑ a : Fin A, fmA2A a r
    have hresP_nn : ∀ r, 0 ≤ resP r := fun r => by
      simp only [resP, hsum_fpA2A]; linarith [hfp_le r]
    have hresM_nn : ∀ r, 0 ≤ resM r := fun r => by
      simp only [resM, hsum_fmA2A]; linarith [hfm_le r]
    have hres_sum : ∀ r, resP r + resM r =
        (B - RPPp r) + (B - RPPm r) -
          ringPhi (m r) (effectiveDemand m E RA2A r) (B - RPPp r) (B - RPPm r) := fun r => by
      simp only [resP, resM, hsum_fpA2A, hsum_fmA2A]; linarith [hphi_eq r]
    obtain ⟨fpAR, fmAR, hfpAR_nn, hfmAR_nn, hfpAR_sum, hfmAR_sum, hAR_feas⟩ :=
      achieve_allreduce_sessions hm S hG hRAR hresP_nn hresM_nn (fun J hJ => by
        simp_rw [hres_sum]; exact hfacets J hJ)
    -- Step 4: Assemble `ConcurrentFeasible`!
    refine ⟨fun k => uniformTorusBudget m (fpAR k) (fmAR k),
            fun a => uniformTorusBudget m (fpA2A a) (fmA2A a),
            fun k l => uniformTorusBudget_nonneg (hfpAR_nn k) (hfmAR_nn k) l,
            fun a l => uniformTorusBudget_nonneg (hfpA2A_nn a) (hfmA2A_nn a) l,
            ?_, hAR_feas, fun a => ⟨mkDimOrderFlow hm (E a) (hRA2A a) θ hθ
              (uniformTorusBudget m (fpA2A a) (fmA2A a))
              (fun r v => by rw [uniformTorusBudget_eval_plus hm])
              (fun r v => by rw [uniformTorusBudget_eval_minus hm])⟩⟩
    intro l hl
    unfold torusLinks torusLinksSub at hl
    rcases Finset.mem_biUnion.mp hl with ⟨r, _, hr⟩
    rcases Finset.mem_union.mp hr with hp | hm'
    · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      simp_rw [uniformTorusBudget_eval_plus hm, (ppLinkBudget_eval hm RPPp RPPm r v).1]
      have := hfpAR_sum r
      simp only [resP] at this
      linarith
    · rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
      simp_rw [uniformTorusBudget_eval_minus hm, (ppLinkBudget_eval hm RPPp RPPm r v).2]
      have := hfmAR_sum r
      simp only [resM] at this
      linarith

/-! ### 4. Theorem 2: Exact Multi-Collective 3D-Parallelism Capacity Region -/

/-- Helper: `((m_r * ellBar m_r) / (m_r - 1)) * effectiveDemand m E RA2A r = ∑_{a : r ∈ E a} L̄_r^{(E_a)} R_{A2A}^{(a)}`. -/
private lemma effectiveDemand_mul_ellBar {d A : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (E : Fin A → Finset (Fin d)) (RA2A : Fin A → ℝ) (r : Fin d) :
    (m r : ℝ) * ringEllBar (m r) / ((m r : ℝ) - 1) * effectiveDemand m E RA2A r =
      ∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0 := by
  have hmr_ne : (m r : ℝ) ≠ 0 := by exact_mod_cast (by have := hm r; omega : m r ≠ 0)
  have hmr1_ne : (m r : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
    linarith
  unfold effectiveDemand
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hrE
  · unfold torusLbar
    field_simp
  · simp

/-- **Theorem 2, Case (i) (Symmetric PP on All-to-All Axes, Unrestricted A2A):**
    When `RPPp r = RPPm r` on every axis `r ∈ ⋃_a E_a` (with arbitrary asymmetric PP on all
    other axes), the concurrent workload is feasible iff `c_r^+ ≥ 0`, `c_r^- ≥ 0` for all `r`,
    and `∑_k 2(M_{J∩S_k} - 1)/M_{S_k} R_{AR}^{(k)} ≤ ∑_{r ∈ J} (c_r^+ + c_r^-)` for all
    nonempty `J ⊆ Fin d`. -/
theorem torus_3dpar_capacity_region_case1 {d K A : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) {B : ℝ} (hB : 0 < B)
    (S : Fin K → Finset (Fin d)) {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {RAR : Fin K → ℝ} (hRAR : ∀ k, 0 ≤ RAR k)
    (E : Fin A → Finset (Fin d)) {RA2A : Fin A → ℝ} (hRA2A : ∀ a, 0 ≤ RA2A a)
    {RPPp RPPm : Fin d → ℝ} (hRPPp : ∀ r, 0 ≤ RPPp r) (hRPPm : ∀ r, 0 ≤ RPPm r)
    (hsym : ∀ r : Fin d, (∃ a : Fin A, r ∈ E a) → RPPp r = RPPm r) :
    let cp : Fin d → ℝ := fun r =>
      B - (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) - RPPp r
    let cm : Fin d → ℝ := fun r =>
      B - (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) - RPPm r
    ConcurrentFeasible m B S G RAR E RA2A RPPp RPPm ↔
      (∀ r : Fin d, 0 ≤ cp r ∧ 0 ≤ cm r) ∧
      (∀ J : Finset (Fin d), J.Nonempty →
        ∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k ≤
          ∑ r ∈ J, (cp r + cm r)) := by
  intro cp cm
  rw [torus_asym_capacity_region hm hB S hG hRAR E hRA2A hRPPp hRPPm]
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by have := hm r; omega
  have hD_nn : ∀ r : Fin d, 0 ≤ effectiveDemand m E RA2A r := fun r => by
    unfold effectiveDemand
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs with hrE
    · have hME : (3 : ℝ) ≤ axisProd m (E a) := by
        have h1' : (m r : ℝ) ≤ axisProd m (E a) := by
          unfold axisProd; exact_mod_cast Finset.single_le_prod' (fun r' _ => hm_ge1 r') hrE
        have h3 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
        linarith
      have hmr1 : 0 ≤ (m r : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
        linarith
      have hmr : 0 < (m r : ℝ) := by exact_mod_cast (by have := hm r; omega : 0 < m r)
      have hME_nn : 0 ≤ axisProd m (E a) := by linarith
      have hME1_nn : 0 ≤ axisProd m (E a) - 1 := by linarith
      have hRa_nn : 0 ≤ RA2A a := hRA2A a
      positivity
    · exact le_rfl
  have hDmax_nn : ∀ (r : Fin d) {bp bm : ℝ}, 0 ≤ bp → 0 ≤ bm → 0 ≤ ringDmax (m r) bp bm := by
    intro r bp bm hbp hbm
    unfold ringDmax
    rw [dif_pos (hm r), Finset.le_inf'_iff]
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkm := (Finset.mem_Icc.mp hk).2
    have hmr1 : (0 : ℝ) < (m r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
      linarith
    have hmk : (0 : ℝ) < (m r : ℝ) - (k : ℝ) := by
      have hlt : k < m r := by omega
      have : (k : ℝ) < (m r : ℝ) := by exact_mod_cast hlt
      linarith
    positivity
  have hPhi_zero : ∀ (r : Fin d) {bp bm : ℝ}, 0 ≤ bp → 0 ≤ bm → ringPhi (m r) 0 bp bm = 0 := by
    intro r bp bm hbp hbm
    unfold ringPhi
    rw [dif_pos (hm r)]
    simp only [mul_zero, zero_sub]
    rw [max_eq_left_iff, Finset.sup'_le_iff]
    intro k hk
    rw [neg_nonpos]
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkh := (Finset.mem_Icc.mp hk).2
    have hm2k : 0 ≤ (m r : ℝ) - 2 * (k : ℝ) := by
      have : 2 * k ≤ m r := by omega
      have : (2 : ℝ) * (k : ℝ) ≤ (m r : ℝ) := by exact_mod_cast this
      linarith
    exact mul_nonneg (div_nonneg hm2k (Nat.cast_nonneg _)) (le_min hbp hbm)
  have hsum_nn : ∀ r : Fin d, 0 ≤ ∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0 := by
    intro r
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs with hrE
    · unfold torusLbar
      have hME : (3 : ℝ) ≤ axisProd m (E a) := by
        have h1' : (m r : ℝ) ≤ axisProd m (E a) := by
          unfold axisProd; exact_mod_cast Finset.single_le_prod' (fun r' _ => hm_ge1 r') hrE
        have h3 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
        linarith
      have hell : 0 ≤ ringEllBar (m r) := by
        unfold ringEllBar; split_ifs
        · positivity
        · have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          exact div_nonneg (by nlinarith) (by positivity)
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) hell) (hRA2A a)
    · exact le_rfl
  constructor
  · rintro ⟨hPP, hDm, hfac⟩
    have hcc : ∀ r, 0 ≤ cp r ∧ 0 ≤ cm r := by
      intro r
      by_cases hex : ∃ a : Fin A, r ∈ E a
      · have hsym_r := hsym r hex
        have hcol := (ring_symmetric_collapse (hm r) (b := B - RPPp r) (by linarith [(hPP r).1]) (hD_nn r)).1
        have hDr := hDm r
        rw [← hsym_r] at hDr
        have hle := hcol.mp hDr
        rw [effectiveDemand_mul_ellBar hm E RA2A r] at hle
        simp only [cp, cm, ← hsym_r]
        exact ⟨by linarith, by linarith⟩
      · have h0 : ∑ a : Fin A, (if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have : r ∉ E a := fun h => hex ⟨a, h⟩
          simp [this]
        simp only [cp, cm, h0, mul_zero, sub_zero]
        exact ⟨by linarith [(hPP r).1], by linarith [(hPP r).2]⟩
    refine ⟨hcc, fun J hJ => ?_⟩
    have hfacJ := hfac J hJ
    refine le_trans hfacJ (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    by_cases hex : ∃ a : Fin A, r ∈ E a
    · have hsym_r := hsym r hex
      have hcol := ring_symmetric_collapse (hm r) (b := B - RPPp r) (by linarith [(hPP r).1]) (hD_nn r)
      have hDr := hDm r
      rw [← hsym_r] at hDr
      have hphi := hcol.2 (hcol.1.mp hDr)
      rw [effectiveDemand_mul_ellBar hm E RA2A r] at hphi
      simp only [cp, cm, ← hsym_r, hphi]
      ring
    · have hD0 : effectiveDemand m E RA2A r = 0 := by
        unfold effectiveDemand
        refine Finset.sum_eq_zero fun a _ => ?_
        have : r ∉ E a := fun h => hex ⟨a, h⟩
        simp [this]
      have h0 : ∑ a : Fin A, (if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have : r ∉ E a := fun h => hex ⟨a, h⟩
        simp [this]
      rw [hD0, hPhi_zero r (by linarith [(hPP r).1]) (by linarith [(hPP r).2])]
      simp only [cp, cm, h0, mul_zero, sub_zero]
  · rintro ⟨hcc, hfac⟩
    have hPP : ∀ r, RPPp r ≤ B ∧ RPPm r ≤ B := fun r => by
      have hc := hcc r
      have hs := hsum_nn r
      simp only [cp, cm] at hc
      exact ⟨by linarith, by linarith⟩
    have hDm : ∀ r, effectiveDemand m E RA2A r ≤ ringDmax (m r) (B - RPPp r) (B - RPPm r) := by
      intro r
      by_cases hex : ∃ a : Fin A, r ∈ E a
      · have hsym_r := hsym r hex
        rw [← hsym_r]
        rw [(ring_symmetric_collapse (hm r) (by linarith [(hPP r).1]) (hD_nn r)).1,
            effectiveDemand_mul_ellBar hm E RA2A r]
        have hc := (hcc r).1
        simp only [cp] at hc
        linarith
      · have hD0 : effectiveDemand m E RA2A r = 0 := by
          unfold effectiveDemand
          refine Finset.sum_eq_zero fun a _ => ?_
          have : r ∉ E a := fun h => hex ⟨a, h⟩
          simp [this]
        rw [hD0]
        exact hDmax_nn r (by linarith [(hPP r).1]) (by linarith [(hPP r).2])
    refine ⟨hPP, hDm, fun J hJ => ?_⟩
    have hfacJ := hfac J hJ
    refine le_trans hfacJ (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    by_cases hex : ∃ a : Fin A, r ∈ E a
    · have hsym_r := hsym r hex
      have hcol := ring_symmetric_collapse (hm r) (b := B - RPPp r) (by linarith [(hPP r).1]) (hD_nn r)
      have hDr := hDm r
      rw [← hsym_r] at hDr
      have hphi := hcol.2 (hcol.1.mp hDr)
      rw [effectiveDemand_mul_ellBar hm E RA2A r] at hphi
      simp only [cp, cm, ← hsym_r, hphi]
      ring
    · have hD0 : effectiveDemand m E RA2A r = 0 := by
        unfold effectiveDemand
        refine Finset.sum_eq_zero fun a _ => ?_
        have : r ∉ E a := fun h => hex ⟨a, h⟩
        simp [this]
      have h0 : ∑ a : Fin A, (if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have : r ∉ E a := fun h => hex ⟨a, h⟩
        simp [this]
      rw [hD0, hPhi_zero r (by linarith [(hPP r).1]) (by linarith [(hPP r).2])]
      simp only [cp, cm, h0, mul_zero, sub_zero]

/-- Direction-symmetric (`50/50`) shortest-path routing probability `θ_sym m_r δ` on `ZMod m_r`:
    `1` if `2 * δ < m_r`, `1/2` if `2 * δ = m_r`, `0` if `2 * δ > m_r`. -/
noncomputable def symShortestTheta (mr : ℕ) (δ : ℕ) : ℝ :=
  if 2 * δ < mr then 1 else if 2 * δ = mr then (1 / 2 : ℝ) else 0

private lemma symShortestTheta_sums {mr : ℕ} (hm : 3 ≤ mr) :
    (∑ δ ∈ Finset.Icc 1 (mr - 1), (δ : ℝ) * symShortestTheta mr δ = (mr : ℝ) * ringEllBar mr / 2) ∧
    (∑ δ ∈ Finset.Icc 1 (mr - 1), ((mr : ℝ) - (δ : ℝ)) * (1 - symShortestTheta mr δ) =
      (mr : ℝ) * ringEllBar mr / 2) := by
  have h1 : ∀ δ ∈ Finset.Icc 1 (mr - 1),
      (δ : ℝ) * symShortestTheta mr δ + ((mr : ℝ) - (δ : ℝ)) * (1 - symShortestTheta mr δ) =
        min (δ : ℝ) ((mr : ℝ) - (δ : ℝ)) := by
    intro δ _
    unfold symShortestTheta
    split_ifs with hlt heq
    · have hle : (δ : ℝ) ≤ (mr : ℝ) - (δ : ℝ) := by
        have : (2 : ℝ) * (δ : ℝ) ≤ (mr : ℝ) := by exact_mod_cast hlt.le
        linarith
      rw [min_eq_left hle]; ring
    · have h2 : (2 : ℝ) * (δ : ℝ) = (mr : ℝ) := by exact_mod_cast heq
      have hle : (δ : ℝ) ≤ (mr : ℝ) - (δ : ℝ) := by linarith
      rw [min_eq_left hle]; linarith
    · have hgt : (mr : ℝ) - (δ : ℝ) ≤ (δ : ℝ) := by
        have : mr ≤ 2 * δ := by omega
        have : (mr : ℝ) ≤ 2 * (δ : ℝ) := by exact_mod_cast this
        linarith
      rw [min_eq_right hgt]; ring
  have hsum_add : (∑ δ ∈ Finset.Icc 1 (mr - 1), (δ : ℝ) * symShortestTheta mr δ) +
      (∑ δ ∈ Finset.Icc 1 (mr - 1), ((mr : ℝ) - (δ : ℝ)) * (1 - symShortestTheta mr δ)) =
      (mr : ℝ) * ringEllBar mr := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1]
    have hsp := sum_ring_shortest hm
    simpa only [one_mul] using hsp
  have hsym_eq : ∑ δ ∈ Finset.Icc 1 (mr - 1), (δ : ℝ) * symShortestTheta mr δ =
      ∑ δ ∈ Finset.Icc 1 (mr - 1), ((mr : ℝ) - (δ : ℝ)) * (1 - symShortestTheta mr δ) := by
    refine Finset.sum_bij (fun δ _ => mr - δ) ?_ ?_ ?_ ?_
    · intro δ hδ; simp only [Finset.mem_Icc] at hδ ⊢; omega
    · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
    · intro δ hδ; refine ⟨mr - δ, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hδ ⊢; omega
      · simp only [Finset.mem_Icc] at hδ; omega
    · intro δ hδ
      have hle : δ ≤ mr := by have := (Finset.mem_Icc.mp hδ).2; omega
      have hcast : ((mr - δ : ℕ) : ℝ) = (mr : ℝ) - (δ : ℝ) := Nat.cast_sub hle
      have hsub : (mr : ℝ) - ((mr - δ : ℕ) : ℝ) = (δ : ℝ) := by rw [hcast]; ring
      rw [hsub]
      congr 1
      unfold symShortestTheta
      by_cases hlt : 2 * δ < mr
      · have hnot1 : ¬ (2 * (mr - δ) < mr) := by omega
        have hnot2 : ¬ (2 * (mr - δ) = mr) := by omega
        simp [hlt, hnot1, hnot2]
      · by_cases heq : 2 * δ = mr
        · have hnot1 : ¬ (2 * (mr - δ) < mr) := by omega
          have heq' : 2 * (mr - δ) = mr := by omega
          simp [hlt, heq, hnot1, heq']; norm_num
        · have hlt' : 2 * (mr - δ) < mr := by omega
          simp [hlt, heq, hlt']
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2, Case (ii) (Direction-Symmetric 50/50 Shortest-Path A2A, Arbitrary Asymmetric PP):**
    Under `50/50` shortest-path All-to-All routing with arbitrary asymmetric PP on all axes,
    the concurrent workload is feasible iff `c_r^+ ≥ 0`, `c_r^- ≥ 0` for all `r`, and
    `∑_k 2(M_{J∩S_k} - 1)/M_{S_k} R_{AR}^{(k)} ≤ ∑_{r ∈ J} (c_r^+ + c_r^-)` for all nonempty `J`. -/
theorem torus_3dpar_capacity_region_case2 {d K A : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) {B : ℝ} (hB : 0 < B)
    (S : Fin K → Finset (Fin d)) {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {RAR : Fin K → ℝ} (hRAR : ∀ k, 0 ≤ RAR k)
    (E : Fin A → Finset (Fin d)) {RA2A : Fin A → ℝ} (hRA2A : ∀ a, 0 ≤ RA2A a)
    {RPPp RPPm : Fin d → ℝ} (hRPPp : ∀ r, 0 ≤ RPPp r) (hRPPm : ∀ r, 0 ≤ RPPm r) :
    let cp : Fin d → ℝ := fun r =>
      B - (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) - RPPp r
    let cm : Fin d → ℝ := fun r =>
      B - (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) - RPPm r
    ConcurrentFeasibleSymA2A m B S G RAR E RA2A RPPp RPPm ↔
      (∀ r : Fin d, 0 ≤ cp r ∧ 0 ≤ cm r) ∧
      (∀ J : Finset (Fin d), J.Nonempty →
        ∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k ≤
          ∑ r ∈ J, (cp r + cm r)) := by
  intro cp cm
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by have := hm r; omega
  have hN_pos : (0 : ℝ) < (torusCard m : ℝ) := by
    rw [torusCard_cast_eq_axisProd]; exact axisProd_pos hm_ge1 _
  constructor
  · -- Converse
    rintro ⟨fAR, fA2A, hfAR_nn, _, hbud, hAR_feas, hA2A_feas⟩
    choose F hF_sym using hA2A_feas
    -- Necessity uses only the directional totals. Individual link loads
    -- need not be uniform, even for shortest paths with balanced ties.
    let rem := fun l => B - ppLinkBudget m RPPp RPPm l - ∑ a : Fin A, (F a).linkLoad l
    have hrem : ∀ l ∈ torusLinks m, (∑ k : Fin K, fAR k l) ≤ rem l := by
      intro l hl
      have hlb : ∑ a : Fin A, (F a).linkLoad l ≤ ∑ a : Fin A, fA2A a l :=
        Finset.sum_le_sum fun a _ => (F a).cap_bound _ hl
      unfold rem
      linarith [hbud l hl]
    have hdir : ∀ (r : Fin d) (dir : Bool),
        (∑ v : TorusVertex m, rem (v, torusStep r dir v)) =
          (torusCard m : ℝ) * (if dir then cp r else cm r) := by
      intro r dir
      have hpp : ∀ v : TorusVertex m, ppLinkBudget m RPPp RPPm (v, torusStep r dir v) =
          (if dir then RPPp r else RPPm r) := by
        intro v
        cases dir
        · exact (ppLinkBudget_eval hm RPPp RPPm r v).2
        · exact (ppLinkBudget_eval hm RPPp RPPm r v).1
      have hsum : (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r dir v)) =
          (torusCard m : ℝ) * ((1 / 2 : ℝ) *
            ∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hF_sym a r dir]
        split_ifs <;> ring
      unfold rem
      simp_rw [hpp]
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← torusCard_eq_card m]
      cases dir <;> simp only [cp, cm, Bool.false_eq_true, ↓reduceIte] <;> ring
    have hcc : ∀ r : Fin d, 0 ≤ cp r ∧ 0 ≤ cm r := by
      intro r
      have hnonneg (dir : Bool) : 0 ≤ (if dir then cp r else cm r) := by
        apply nonneg_of_mul_nonneg_right _ hN_pos
        rw [← hdir r dir]
        refine Finset.sum_nonneg fun v _ => le_trans
          (Finset.sum_nonneg fun k _ => hfAR_nn k _) (hrem _ ?_)
        unfold torusLinks torusLinksSub
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
        cases dir
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      exact ⟨hnonneg true, hnonneg false⟩
    refine ⟨hcc, fun J _ => ?_⟩
    have hAR_sum : ∑ k : Fin K, 2 * (axisProd m (J ∩ S k) - 1) / axisProd m (S k) * RAR k ≤
        (∑ l ∈ torusLinksSub m J, ∑ k : Fin K, fAR k l) / (torusCard m : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_le_sum fun k _ =>
        torus_allreduce_converse hm hG (hRAR k) (hfAR_nn k) (hAR_feas k) J
    have hbud_J : ∑ l ∈ torusLinksSub m J, ∑ k : Fin K, fAR k l ≤
        ∑ l ∈ torusLinksSub m J, rem l :=
      Finset.sum_le_sum fun l hl => hrem l
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ J) hl)
    refine (hAR_sum.trans (div_le_div_of_nonneg_right hbud_J hN_pos.le)).trans_eq ?_
    rw [sum_torusLinksSub hm J, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hdir r true, hdir r false, ← mul_add, mul_div_cancel_left₀ _ hN_pos.ne']
    simp
  · -- Achievability via `torusDimOrderFlowFn` with `symShortestTheta` + `achieve_allreduce_sessions`
    rintro ⟨hcc, hfac⟩
    let θ : Fin d → ℕ → ℝ := fun r => symShortestTheta (m r)
    have hθ : ∀ r δ, 0 ≤ θ r δ ∧ θ r δ ≤ 1 := fun r δ => by
      simp only [θ, symShortestTheta]; split_ifs <;> norm_num
    let fA2A_val : Fin A → Fin d → ℝ := fun a r =>
      if r ∈ E a then (1 / 2 : ℝ) * torusLbar m (E a) r * RA2A a else 0
    have hfA2A_nn : ∀ a r, 0 ≤ fA2A_val a r := fun a r => by
      simp only [fA2A_val]
      split_ifs with hrE
      · unfold torusLbar
        have hME : (3 : ℝ) ≤ axisProd m (E a) := by
          have h1' : (m r : ℝ) ≤ axisProd m (E a) := by
            unfold axisProd; exact_mod_cast Finset.single_le_prod' (fun r' _ => hm_ge1 r') hrE
          have h3 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          linarith
        have hell : 0 ≤ ringEllBar (m r) := by
          unfold ringEllBar; split_ifs
          · positivity
          · have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
            exact div_nonneg (by nlinarith) (by positivity)
        exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (by linarith) (by linarith)) hell)) (hRA2A a)
      · exact le_rfl
    have hload_eq_p : ∀ a r,
        (if r ∈ E a then (axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1)) * RA2A a) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θ r δ else 0) = fA2A_val a r := by
      intro a r
      simp only [fA2A_val, θ, (symShortestTheta_sums (hm r)).1]
      split_ifs with hrE
      · unfold torusLbar
        have hmr_ne : (m r : ℝ) ≠ 0 := by exact_mod_cast (by have := hm r; omega : m r ≠ 0)
        field_simp
      · rfl
    have hload_eq_m : ∀ a r,
        (if r ∈ E a then (axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1)) * RA2A a) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θ r δ) else 0) = fA2A_val a r := by
      intro a r
      simp only [fA2A_val, θ, (symShortestTheta_sums (hm r)).2]
      split_ifs with hrE
      · unfold torusLbar
        have hmr_ne : (m r : ℝ) ≠ 0 := by exact_mod_cast (by have := hm r; omega : m r ≠ 0)
        field_simp
      · rfl
    obtain ⟨fpAR, fmAR, hfpAR_nn, hfmAR_nn, hfpAR_sum, hfmAR_sum, hAR_feas⟩ :=
      achieve_allreduce_sessions hm S hG hRAR (fun r => (hcc r).1) (fun r => (hcc r).2) hfac
    refine ⟨fun k => uniformTorusBudget m (fpAR k) (fmAR k),
            fun a => uniformTorusBudget m (fA2A_val a) (fA2A_val a),
            fun k l => uniformTorusBudget_nonneg (hfpAR_nn k) (hfmAR_nn k) l,
            fun a l => uniformTorusBudget_nonneg (hfA2A_nn a) (hfA2A_nn a) l,
            ?_, hAR_feas, fun a => ?_⟩
    · intro l hl
      unfold torusLinks torusLinksSub at hl
      rcases Finset.mem_biUnion.mp hl with ⟨r, _, hr⟩
      rcases Finset.mem_union.mp hr with hp | hm'
      · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
        simp_rw [uniformTorusBudget_eval_plus hm, (ppLinkBudget_eval hm RPPp RPPm r v).1]
        have hsumA : ∑ a : Fin A, fA2A_val a r =
            (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp only [fA2A_val]; split_ifs <;> ring
        have := hfpAR_sum r
        simp only [cp] at this
        linarith
      · rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
        simp_rw [uniformTorusBudget_eval_minus hm, (ppLinkBudget_eval hm RPPp RPPm r v).2]
        have hsumA : ∑ a : Fin A, fA2A_val a r =
            (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp only [fA2A_val]; split_ifs <;> ring
        have := hfmAR_sum r
        simp only [cm] at this
        linarith
    · refine ⟨mkDimOrderFlow hm (E a) (hRA2A a) θ hθ
        (uniformTorusBudget m (fA2A_val a) (fA2A_val a))
        (fun r v => by rw [uniformTorusBudget_eval_plus hm, hload_eq_p a r])
        (fun r v => by rw [uniformTorusBudget_eval_minus hm, hload_eq_m a r]),
        fun r dir => ?_⟩
      have hpoint (v : TorusVertex m) :
          MultiCommodityFlow.linkLoad (mkDimOrderFlow hm (E a) (hRA2A a) θ hθ
            (uniformTorusBudget m (fA2A_val a) (fA2A_val a))
            (fun r v => by rw [uniformTorusBudget_eval_plus hm, hload_eq_p a r])
            (fun r v => by rw [uniformTorusBudget_eval_minus hm, hload_eq_m a r]))
            (v, torusStep r dir v) = fA2A_val a r := by
        cases dir
        · exact (torusDimOrderFlowFn_load hm (E a) (RA2A a) θ r v).2.trans (hload_eq_m a r)
        · exact (torusDimOrderFlowFn_load hm (E a) (RA2A a) θ r v).1.trans (hload_eq_p a r)
      refine (Finset.sum_congr rfl fun v _ => hpoint v).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← torusCard_eq_card m] <;> rfl

/-! ### 5. Corollary 1: Finite-`κ` Convergence to `AnisoLimitRegion` -/

/-- Side-length vector for the anisotropic `d`-dimensional torus `m^{⊗(d-1)} × (κ m)`. -/
def anisoDims (d m κ : ℕ) : Fin d → ℕ :=
  fun r => if r.val + 1 = d then κ * m else m

/-- **Corollary 1 (Finite-`κ` Limit Bridge):**
    On the anisotropic `d`-dimensional torus `m^{⊗(d-1)} × (κ m)` (`d ≥ 2`, `m ≥ 3`, `κ ≥ 1`)
    with `K = A = 1`, `S_1 = E_1 = Fin d`, `R_PP = 0`, normalizing by standalone capacities
    `R_AR^{\max}(κ) = (d * N(κ) / (N(κ) - 1)) * B` and `R_A2A^{\max}(κ) = 2 * B / L̄_d(κ)`:
    for every nonempty `J ⊆ Fin d` containing the long axis `d - 1` of cardinality `j = |J|`,
    the normalized Theorem 2 facet coefficients converge as `κ → ∞` to the exact coefficients
    `d / (j * m^{d - j})` and `1 / j` of `AnisoLimitRegion d m`. -/
theorem aniso_finite_kappa_tendsto {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (J : Finset (Fin d)) (hlong : (⟨d - 1, by omega⟩ : Fin d) ∈ J) :
    Tendsto (fun κ : ℕ =>
      let dims := anisoDims d m (κ + 1)
      (2 * (axisProd dims J - 1) / axisProd dims Finset.univ *
        ((d : ℝ) * axisProd dims Finset.univ / (axisProd dims Finset.univ - 1))) /
        (2 * (J.card : ℝ))) atTop
      (𝓝 ((d : ℝ) / ((J.card : ℝ) * (m : ℝ) ^ (d - J.card)))) ∧
    Tendsto (fun κ : ℕ =>
      let dims := anisoDims d m (κ + 1)
      ((∑ r ∈ J, ringEllBar (dims r)) / ringEllBar (dims ⟨d - 1, by omega⟩)) / (J.card : ℝ))
      atTop (𝓝 (1 / (J.card : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let rLong : Fin d := ⟨d - 1, by omega⟩
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨rLong, hlong⟩
  have hrLong_eq : ∀ κ : ℕ, anisoDims d m (κ + 1) rLong = (κ + 1) * m := fun κ => by
    unfold anisoDims rLong; simp [show d - 1 + 1 = d by omega]
  have hrShort_eq : ∀ (κ : ℕ) (r : Fin d), r ≠ rLong → anisoDims d m (κ + 1) r = m := fun κ r hne => by
    unfold anisoDims
    have hne' : r.val + 1 ≠ d := fun h => hne (Fin.ext (by dsimp [rLong]; omega))
    simp [hne']
  have hprod_J : ∀ κ : ℕ, axisProd (anisoDims d m (κ + 1)) J =
      ((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ J.card := by
    intro κ
    unfold axisProd
    rw [← Finset.mul_prod_erase J _ hlong, hrLong_eq κ, Nat.cast_mul]
    have her : ∏ r ∈ J.erase rLong, (anisoDims d m (κ + 1) r : ℝ) = (m : ℝ) ^ (J.card - 1) := by
      have h1 : ∀ r ∈ J.erase rLong, (anisoDims d m (κ + 1) r : ℝ) = (m : ℝ) := fun r hr => by
        rw [hrShort_eq κ r (Finset.mem_erase.mp hr).1]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem hlong]
    rw [her, mul_assoc, ← pow_succ']
    have hcard : J.card - 1 + 1 = J.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨rLong, hlong⟩)
    rw [hcard]
  have hprod_U : ∀ κ : ℕ, axisProd (anisoDims d m (κ + 1)) Finset.univ =
      ((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d := by
    intro κ
    have h := hprod_J κ
    unfold axisProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rLong), hrLong_eq κ, Nat.cast_mul]
    have her : ∏ r ∈ Finset.univ.erase rLong, (anisoDims d m (κ + 1) r : ℝ) = (m : ℝ) ^ (d - 1) := by
      have h1 : ∀ r ∈ Finset.univ.erase rLong, (anisoDims d m (κ + 1) r : ℝ) = (m : ℝ) := fun r hr => by
        rw [hrShort_eq κ r (Finset.mem_erase.mp hr).1]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ rLong),
        Finset.card_univ, Fintype.card_fin]
    rw [her, mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]
  constructor
  · -- First limit: `(2(M_J - 1)/N * (d N / (N - 1))) / (2 j) → d / (j * m^{d - j})`
    have hrew : ∀ κ : ℕ,
        let dims := anisoDims d m (κ + 1)
        (2 * (axisProd dims J - 1) / axisProd dims Finset.univ *
          ((d : ℝ) * axisProd dims Finset.univ / (axisProd dims Finset.univ - 1))) /
          (2 * (J.card : ℝ)) =
        ((d : ℝ) / ((J.card : ℝ) * (m : ℝ) ^ (d - J.card))) *
          ((1 - 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ J.card)) /
           (1 - 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d))) := by
      intro κ
      dsimp only
      rw [hprod_J κ, hprod_U κ]
      have hκ_pos : (0 : ℝ) < ((κ + 1 : ℕ) : ℝ) := by positivity
      have hJ_le_d : J.card ≤ d := by
        have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this
      have hpow : (m : ℝ) ^ d = (m : ℝ) ^ J.card * (m : ℝ) ^ (d - J.card) := by
        rw [← pow_add, Nat.add_sub_of_le hJ_le_d]
      have hmJ_ge3 : (3 : ℝ) ≤ (m : ℝ) ^ J.card := by
        have h1 : 1 ≤ J.card := Finset.card_pos.mpr ⟨rLong, hlong⟩
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc (3 : ℝ) ≤ (m : ℝ) ^ 1 := by simpa using h3
          _ ≤ (m : ℝ) ^ J.card := pow_le_pow_right₀ (by linarith) h1
      have hmd_ge3 : (3 : ℝ) ≤ (m : ℝ) ^ d := by
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc (3 : ℝ) ≤ (m : ℝ) ^ 1 := by simpa using h3
          _ ≤ (m : ℝ) ^ d := pow_le_pow_right₀ (by linarith) (by omega)
      have h1_ge : (1 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ + 1)
      have hden_ne : ((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d - 1 ≠ 0 := by nlinarith
      have hden2_ne : 1 - 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d) ≠ 0 := by
        have : 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d) < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith
        linarith
      have hκmJ_ne : ((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ J.card ≠ 0 := by positivity
      have hκmd_ne : ((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d ≠ 0 := by positivity
      have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
      have hmdJ_ne : (m : ℝ) ^ (d - J.card) ≠ 0 := by positivity
      rw [hpow] at *
      field_simp
    simp_rw [hrew]
    have hκ_top : Tendsto (fun κ : ℕ => ((κ + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have ht1 : Tendsto (fun κ : ℕ => 1 - 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ J.card)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun κ : ℕ => 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ J.card)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const (by positivity) hκ_top)
      simpa using tendsto_const_nhds.sub h0
    have ht2 : Tendsto (fun κ : ℕ => 1 - 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun κ : ℕ => 1 / (((κ + 1 : ℕ) : ℝ) * (m : ℝ) ^ d)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const (by positivity) hκ_top)
      simpa using tendsto_const_nhds.sub h0
    have hdiv := ht1.div ht2 one_ne_zero
    simpa using tendsto_const_nhds (x := (d : ℝ) / ((J.card : ℝ) * (m : ℝ) ^ (d - J.card))) |>.mul hdiv
  · -- Second limit: `(∑_{r ∈ J} ellBar(dims r) / ellBar(dims rLong)) / j → 1 / j`
    have hell_top : Tendsto (fun κ : ℕ => ringEllBar ((κ + 1) * m)) atTop atTop := by
      have hlb : ∀ κ : ℕ, (((κ + 1) * m : ℕ) : ℝ) / 4 - 1 ≤ ringEllBar ((κ + 1) * m) := by
        intro κ
        unfold ringEllBar
        split_ifs
        · linarith
        · have hge3 : (3 : ℝ) ≤ (((κ + 1) * m : ℕ) : ℝ) := by
            have : 3 ≤ (κ + 1) * m := by nlinarith
            exact_mod_cast this
          have hne : (((κ + 1) * m : ℕ) : ℝ) ≠ 0 := by linarith
          have hdiv_le : (1 : ℝ) / (4 * (((κ + 1) * m : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have hid : ((((κ + 1) * m : ℕ) : ℝ) ^ 2 - 1) / (4 * (((κ + 1) * m : ℕ) : ℝ)) =
              (((κ + 1) * m : ℕ) : ℝ) / 4 - 1 / (4 * (((κ + 1) * m : ℕ) : ℝ)) := by field_simp
          linarith
      have hlin : Tendsto (fun κ : ℕ => (((κ + 1) * m : ℕ) : ℝ) / 4 - 1) atTop atTop := by
        have h1 : Tendsto (fun κ : ℕ => ((κ + 1 : ℕ) : ℝ) * ((m : ℝ) / 4)) atTop atTop :=
          Tendsto.atTop_mul_const (by positivity) (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : (fun κ : ℕ => (((κ + 1) * m : ℕ) : ℝ) / 4 - 1) =
            fun κ => ((κ + 1 : ℕ) : ℝ) * ((m : ℝ) / 4) - 1 := by
          funext κ; push_cast; ring
        rw [h2]
        exact Tendsto.atTop_add h1 tendsto_const_nhds
      exact tendsto_atTop_mono hlb hlin
    have hrew : ∀ κ : ℕ,
        let dims := anisoDims d m (κ + 1)
        ((∑ r ∈ J, ringEllBar (dims r)) / ringEllBar (dims rLong)) / (J.card : ℝ) =
        (1 + (((J.card - 1 : ℕ) : ℝ) * ringEllBar m) / ringEllBar ((κ + 1) * m)) / (J.card : ℝ) := by
      intro κ
      dsimp only
      rw [← Finset.add_sum_erase J _ hlong, hrLong_eq κ]
      have her : ∑ r ∈ J.erase rLong, ringEllBar (anisoDims d m (κ + 1) r) =
          ((J.card - 1 : ℕ) : ℝ) * ringEllBar m := by
        have h1 : ∀ r ∈ J.erase rLong, ringEllBar (anisoDims d m (κ + 1) r) = ringEllBar m :=
          fun r hr => by rw [hrShort_eq κ r (Finset.mem_erase.mp hr).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hlong, nsmul_eq_mul]
      rw [her]
      have hell_pos : 0 < ringEllBar ((κ + 1) * m) := by
        unfold ringEllBar; split_ifs
        · positivity
        · have hge3 : (3 : ℝ) ≤ (((κ + 1) * m : ℕ) : ℝ) := by
            have : 3 ≤ (κ + 1) * m := by nlinarith
            exact_mod_cast this
          exact div_pos (by nlinarith) (by positivity)
      rw [add_div, div_self (ne_of_gt hell_pos)]
    change Tendsto (fun κ : ℕ =>
      let dims := anisoDims d m (κ + 1)
      ((∑ r ∈ J, ringEllBar (dims r)) / ringEllBar (dims rLong)) / (J.card : ℝ)) atTop _
    simp_rw [hrew]
    have h0 : Tendsto (fun κ : ℕ => (((J.card - 1 : ℕ) : ℝ) * ringEllBar m) / ringEllBar ((κ + 1) * m))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hell_top
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)) |>.add h0).div_const (J.card : ℝ)
    simpa using h1

/-! ### 6. Corollary 1 (Full Finite-`n` / Finite-`κ` Convergence of Optima and Maximizers) -/

/-- Side-length vector for the anisotropic `d`-dimensional torus `m^{⊗(d-1)} × n`
    (generalizing `anisoDims d m κ = anisoDimsN d m (κ * m)` to any long side `n ≥ m`). -/
def anisoDimsN (d m n : ℕ) : Fin d → ℕ :=
  fun r => if r.val + 1 = d then n else m

lemma anisoDims_eq_anisoDimsN (d m κ : ℕ) :
    anisoDims d m κ = anisoDimsN d m (κ * m) := rfl

/-- Normalized All-Reduce constraint coefficient `a_J(n)` for `m^{⊗(d-1)} × n`. -/
noncomputable def anisoCoeffA (d m n : ℕ) (J : Finset (Fin d)) : ℝ :=
  let dims := anisoDimsN d m n
  (2 * (axisProd dims J - 1) / axisProd dims Finset.univ *
    ((d : ℝ) * axisProd dims Finset.univ / (axisProd dims Finset.univ - 1))) /
    (2 * (J.card : ℝ))

/-- Normalized All-to-All constraint coefficient `b_J(n)` for `m^{⊗(d-1)} × n`. -/
noncomputable def anisoCoeffB (d m n : ℕ) (J : Finset (Fin d)) : ℝ :=
  let dims := anisoDimsN d m n
  if h : 0 < d then
    ((∑ r ∈ J, ringEllBar (dims r)) / ringEllBar (dims ⟨d - 1, by omega⟩)) / (J.card : ℝ)
  else 0

/-- Standalone global All-Reduce capacity `R_AR^{\max}(n) = (d N / (N - 1)) B`. -/
noncomputable def anisoARMax (d m n : ℕ) (B : ℝ) : ℝ :=
  let dims := anisoDimsN d m n
  ((d : ℝ) * axisProd dims Finset.univ / (axisProd dims Finset.univ - 1)) * B

/-- Standalone global All-to-All capacity `R_A2A^{\max}(n) = 2 B / L̄_d(n)`. -/
noncomputable def anisoA2AMax (d m n : ℕ) (B : ℝ) : ℝ :=
  let dims := anisoDimsN d m n
  if h : 0 < d then
    2 * B / torusLbar dims Finset.univ ⟨d - 1, by omega⟩
  else 0

/-- Finite-`n` normalized feasible region `R(n) ⊆ [0, 1]^2` for `m^{⊗(d-1)} × n`. -/
def AnisoFiniteRegionN (d m n : ℕ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    ∀ J : Finset (Fin d), J.Nonempty →
      anisoCoeffA d m n J * p.1 + anisoCoeffB d m n J * p.2 ≤ 1 }

/-- Finite-`κ` normalized feasible region `R(κ) := R(κ m)` for `m^{⊗(d-1)} × (κ m)`. -/
def AnisoFiniteRegion (d m κ : ℕ) : Set (ℝ × ℝ) :=
  AnisoFiniteRegionN d m (κ * m)

/-- Maximum normalized sum-utilization `v(n) = max_{(x, y) ∈ R(n)} (x + y)`. -/
noncomputable def anisoFiniteMaxGainN (d m n : ℕ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => p.1 + p.2) '' AnisoFiniteRegionN d m n)

/-- Maximum normalized sum-utilization `v(κ) = max_{(x, y) ∈ R(κ)} (x + y)`. -/
noncomputable def anisoFiniteMaxGain (d m κ : ℕ) : ℝ :=
  anisoFiniteMaxGainN d m (κ * m)

private lemma ringEllBar_pos {k : ℕ} (hk : 3 ≤ k) : 0 < ringEllBar k := by
  unfold ringEllBar
  split_ifs
  · positivity
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by nlinarith) (by positivity)

private lemma ringEllBar_mono {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ringEllBar a ≤ ringEllBar b := by
  have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  unfold ringEllBar
  split_ifs with hea heb heb
  · linarith
  · have hlt : a < b := by
      rcases lt_or_eq_of_le hab with h | rfl
      · exact h
      · exact absurd hea heb
    have hdiff : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : a + 1 ≤ b := hlt
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 0 ≤ ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * (b : ℝ) + 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith

private lemma ringEllBar_tendsto_atTop :
    Tendsto (fun n : ℕ => ringEllBar n) atTop atTop := by
  have hlb : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 - 1 ≤ ringEllBar n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    unfold ringEllBar
    split_ifs
    · linarith
    · have hge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hne : (n : ℝ) ≠ 0 := by linarith
      have hdiv_le : (1 : ℝ) / (4 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hid : ((n : ℝ) ^ 2 - 1) / (4 * (n : ℝ)) = (n : ℝ) / 4 - 1 / (4 * (n : ℝ)) := by
        field_simp
      linarith
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) / 4 - 1) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop
    have h2 : (fun n : ℕ => (n : ℝ) / 4 - 1) = fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) - 1 := by
      funext n; ring
    rw [h2]
    exact Tendsto.atTop_add h1 tendsto_const_nhds
  exact tendsto_atTop_mono' atTop hlb hlin

private lemma anisoDimsN_ge3 {d m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (r : Fin d) :
    3 ≤ anisoDimsN d m n r := by
  unfold anisoDimsN; split_ifs <;> omega

private lemma anisoDimsN_rLong {d m n : ℕ} (hd : 2 ≤ d) :
    anisoDimsN d m n ⟨d - 1, by omega⟩ = n := by
  unfold anisoDimsN; simp [show d - 1 + 1 = d by omega]

private lemma anisoDimsN_rShort {d m n : ℕ} (hd : 2 ≤ d) {r : Fin d}
    (hne : r ≠ ⟨d - 1, by omega⟩) :
    anisoDimsN d m n r = m := by
  unfold anisoDimsN
  have hne' : r.val + 1 ≠ d := fun h => hne (Fin.ext (by dsimp only; omega))
  simp [hne']

private lemma axisProd_anisoDimsN_mem {d m n : ℕ} (hd : 2 ≤ d)
    (J : Finset (Fin d)) (hlong : (⟨d - 1, by omega⟩ : Fin d) ∈ J) :
    axisProd (anisoDimsN d m n) J = (n : ℝ) * (m : ℝ) ^ (J.card - 1) := by
  let rLong : Fin d := ⟨d - 1, by omega⟩
  unfold axisProd
  rw [← Finset.mul_prod_erase J _ hlong, anisoDimsN_rLong hd]
  have her : ∏ r ∈ J.erase rLong, (anisoDimsN d m n r : ℝ) = (m : ℝ) ^ (J.card - 1) := by
    have h1 : ∀ r ∈ J.erase rLong, (anisoDimsN d m n r : ℝ) = (m : ℝ) := fun r hr => by
      rw [anisoDimsN_rShort hd (Finset.mem_erase.mp hr).1]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem hlong]
  rw [her]

private lemma axisProd_anisoDimsN_not_mem {d m n : ℕ} (hd : 2 ≤ d)
    (J : Finset (Fin d)) (hnot : (⟨d - 1, by omega⟩ : Fin d) ∉ J) :
    axisProd (anisoDimsN d m n) J = (m : ℝ) ^ J.card := by
  unfold axisProd
  have h1 : ∀ r ∈ J, (anisoDimsN d m n r : ℝ) = (m : ℝ) := fun r hr => by
    rw [anisoDimsN_rShort hd (fun heq => hnot (heq ▸ hr))]
  rw [Finset.prod_congr rfl h1, Finset.prod_const]

private lemma axisProd_anisoDimsN_univ {d m n : ℕ} (hd : 2 ≤ d) :
    axisProd (anisoDimsN d m n) Finset.univ = (n : ℝ) * (m : ℝ) ^ (d - 1) := by
  have h := axisProd_anisoDimsN_mem (m := m) (n := n) hd Finset.univ (Finset.mem_univ _)
  simpa [Finset.card_univ, Fintype.card_fin] using h

/-- **Operational Bridge for Corollary 1:**
    For any `d ≥ 2`, `m ≥ 3`, `n ≥ m`, and `B > 0`, `(x, y) ∈ AnisoFiniteRegionN d m n`
    holds if and only if `0 ≤ x`, `0 ≤ y`, and the scaled rate pair
    `(x * R_AR^{\max}(n), y * R_A2A^{\max}(n))` is `ConcurrentFeasible` on `m^{⊗(d-1)} × n`
    (by `torus_3dpar_capacity_region_case1`). -/
theorem anisoFiniteRegionN_iff_concurrentFeasible {d m n : ℕ}
    (hd : 2 ≤ d) (hm : 3 ≤ m) (hmn : m ≤ n)
    {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {B : ℝ} (hB : 0 < B) (p : ℝ × ℝ) :
    letI : ∀ r, NeZero (anisoDimsN d m n r) := fun r =>
      ⟨by have := anisoDimsN_ge3 hm (by omega : 3 ≤ n) r; omega⟩
    p ∈ AnisoFiniteRegionN d m n ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ConcurrentFeasible (anisoDimsN d m n) B
        (fun _ : Fin 1 => Finset.univ) G (fun _ => p.1 * anisoARMax d m n B)
        (fun _ : Fin 1 => Finset.univ) (fun _ => p.2 * anisoA2AMax d m n B)
        (fun _ => 0) (fun _ => 0) := by
  let dims := anisoDimsN d m n
  have hdims : ∀ r, 3 ≤ dims r := fun r => anisoDimsN_ge3 hm (by omega : 3 ≤ n) r
  letI : ∀ r, NeZero (dims r) := fun r => ⟨by have := hdims r; omega⟩
  have hd0 : 0 < d := by omega
  let rLong : Fin d := ⟨d - 1, by omega⟩
  have hN_gt1 : (1 : ℝ) < axisProd dims Finset.univ := by
    rw [axisProd_anisoDimsN_univ hd]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
    nlinarith
  have hARMax_pos : 0 < anisoARMax d m n B := by
    unfold anisoARMax
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hN_pos : 0 < axisProd dims Finset.univ := by linarith
    exact mul_pos (div_pos (mul_pos hd_pos hN_pos) (by linarith)) hB
  have hLbar_pos : ∀ r : Fin d, 0 < torusLbar dims Finset.univ r := by
    intro r
    unfold torusLbar
    exact mul_pos (div_pos (by linarith) (by linarith)) (ringEllBar_pos (hdims r))
  have hA2AMax_pos : 0 < anisoA2AMax d m n B := by
    unfold anisoA2AMax
    rw [dif_pos hd0]
    exact div_pos (by linarith) (hLbar_pos rLong)
  have hratio_eq : ∀ r : Fin d,
      torusLbar dims Finset.univ r / torusLbar dims Finset.univ rLong =
        ringEllBar (dims r) / ringEllBar (dims rLong) := by
    intro r
    unfold torusLbar
    have hfac_ne : axisProd dims Finset.univ / (axisProd dims Finset.univ - 1) ≠ 0 :=
      ne_of_gt (div_pos (by linarith) (by linarith))
    rw [mul_div_mul_left _ _ hfac_ne]
  have hratio_le1 : ∀ r : Fin d, ringEllBar (dims r) / ringEllBar (dims rLong) ≤ 1 := by
    intro r
    rw [div_le_one (ringEllBar_pos (hdims rLong))]
    dsimp only [dims, rLong]
    rw [anisoDimsN_rLong hd]
    by_cases hr : r = ⟨d - 1, by omega⟩
    · rw [hr, anisoDimsN_rLong hd]
    · rw [anisoDimsN_rShort hd hr]
      exact ringEllBar_mono hm hmn
  constructor
  · intro hp
    rcases hp with ⟨hp1, hp2, hp2le1, hfac⟩
    refine ⟨hp1, hp2, ?_⟩
    have hthm := torus_3dpar_capacity_region_case1 hdims hB
      (fun _ : Fin 1 => Finset.univ) hG (fun _ : Fin 1 => mul_nonneg hp1 hARMax_pos.le)
      (fun _ : Fin 1 => Finset.univ) (fun _ : Fin 1 => mul_nonneg hp2 hA2AMax_pos.le)
      (fun _ : Fin d => (le_rfl : (0 : ℝ) ≤ 0)) (fun _ : Fin d => (le_rfl : (0 : ℝ) ≤ 0))
      (fun _ _ => rfl)
    dsimp only at hthm
    rw [hthm]
    constructor
    · intro r
      have hterm : (1 / 2 : ℝ) * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)) =
          B * (p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong))) := by
        unfold anisoA2AMax
        rw [dif_pos hd0]
        have hL_ne : torusLbar dims Finset.univ rLong ≠ 0 := ne_of_gt (hLbar_pos rLong)
        have hrat := hratio_eq r
        calc (1 / 2 : ℝ) * (torusLbar dims Finset.univ r * (p.2 * (2 * B / torusLbar dims Finset.univ rLong)))
            = B * (p.2 * (torusLbar dims Finset.univ r / torusLbar dims Finset.univ rLong)) := by
              field_simp
          _ = B * (p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong))) := by rw [hrat]
      have hleB : B * (p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong))) ≤ B := by
        have hprod : p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong)) ≤ 1 := by
          calc p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong))
              ≤ 1 * 1 := mul_le_mul hp2le1 (hratio_le1 r)
                (div_nonneg (ringEllBar_pos (hdims r)).le (ringEllBar_pos (hdims rLong)).le) zero_le_one
            _ = 1 := one_mul 1
        nlinarith
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.mem_univ,
        ↓reduceIte, sub_zero]
      constructor <;> linarith
    · intro J hJ
      have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
      have hJ_ineq := hfac J hJ
      have h2BJ : 0 < 2 * B * (J.card : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hJ_ineq h2BJ.le
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.inter_univ,
        Finset.mem_univ, ↓reduceIte, sub_zero]
      have hL_eq : 2 * (axisProd dims J - 1) / axisProd dims Finset.univ *
            (p.1 * anisoARMax d m n B) =
          (2 * B * (J.card : ℝ)) * (anisoCoeffA d m n J * p.1) := by
        unfold anisoCoeffA anisoARMax
        dsimp only [dims]
        have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
        have hN_ne : axisProd (anisoDimsN d m n) Finset.univ ≠ 0 := by
          change axisProd dims Finset.univ ≠ 0; linarith
        have hN1_ne : axisProd (anisoDimsN d m n) Finset.univ - 1 ≠ 0 := by
          change axisProd dims Finset.univ - 1 ≠ 0; linarith
        field_simp
      have hR_eq : ∑ r ∈ J,
            (B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)) +
            (B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)))) =
          2 * B * (J.card : ℝ) - (2 * B * (J.card : ℝ)) * (anisoCoeffB d m n J * p.2) := by
        have hterm : ∀ r : Fin d,
            B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)) +
            (B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B))) =
            2 * B - 2 * B * p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong)) := by
          intro r
          unfold anisoA2AMax
          rw [dif_pos hd0]
          have hL_ne : torusLbar dims Finset.univ rLong ≠ 0 := ne_of_gt (hLbar_pos rLong)
          have hrat := hratio_eq r
          have h1 : 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * (2 * B / torusLbar dims Finset.univ rLong))) =
              B * p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong)) := by
            rw [← hrat]; field_simp
          linarith
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_div]
        unfold anisoCoeffB
        rw [dif_pos hd0]
        have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
        field_simp
        ring
      rw [hL_eq, hR_eq]
      linarith
  · rintro ⟨hp1, hp2, hcf⟩
    have hthm := torus_3dpar_capacity_region_case1 hdims hB
      (fun _ : Fin 1 => Finset.univ) hG (fun _ : Fin 1 => mul_nonneg hp1 hARMax_pos.le)
      (fun _ : Fin 1 => Finset.univ) (fun _ : Fin 1 => mul_nonneg hp2 hA2AMax_pos.le)
      (fun _ : Fin d => (le_rfl : (0 : ℝ) ≤ 0)) (fun _ : Fin d => (le_rfl : (0 : ℝ) ≤ 0))
      (fun _ _ => rfl)
    dsimp only at hthm
    rw [hthm] at hcf
    rcases hcf with ⟨hcc, hfac⟩
    refine ⟨hp1, hp2, ?_, fun J hJ => ?_⟩
    · have hlong_c := (hcc rLong).1
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.mem_univ,
        ↓reduceIte, sub_zero] at hlong_c
      have hterm : 1 / 2 * (torusLbar dims Finset.univ rLong * (p.2 * anisoA2AMax d m n B)) =
          B * p.2 := by
        unfold anisoA2AMax
        rw [dif_pos hd0]
        have hL_ne : torusLbar dims Finset.univ rLong ≠ 0 := ne_of_gt (hLbar_pos rLong)
        field_simp
        exact mul_div_cancel_left₀ _ hL_ne
      rw [hterm] at hlong_c
      nlinarith
    · have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
      have h2BJ : 0 < 2 * B * (J.card : ℝ) := by positivity
      have hJ_c := hfac J hJ
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.inter_univ,
        Finset.mem_univ, ↓reduceIte, sub_zero] at hJ_c
      have hL_eq : 2 * (axisProd dims J - 1) / axisProd dims Finset.univ *
            (p.1 * anisoARMax d m n B) =
          (2 * B * (J.card : ℝ)) * (anisoCoeffA d m n J * p.1) := by
        unfold anisoCoeffA anisoARMax
        dsimp only [dims]
        have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
        have hN_ne : axisProd (anisoDimsN d m n) Finset.univ ≠ 0 := by
          change axisProd dims Finset.univ ≠ 0; linarith
        have hN1_ne : axisProd (anisoDimsN d m n) Finset.univ - 1 ≠ 0 := by
          change axisProd dims Finset.univ - 1 ≠ 0; linarith
        field_simp
      have hR_eq : ∑ r ∈ J,
            (B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)) +
            (B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)))) =
          2 * B * (J.card : ℝ) - (2 * B * (J.card : ℝ)) * (anisoCoeffB d m n J * p.2) := by
        have hterm : ∀ r : Fin d,
            B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B)) +
            (B - 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * anisoA2AMax d m n B))) =
            2 * B - 2 * B * p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong)) := by
          intro r
          unfold anisoA2AMax
          rw [dif_pos hd0]
          have hL_ne : torusLbar dims Finset.univ rLong ≠ 0 := ne_of_gt (hLbar_pos rLong)
          have hrat := hratio_eq r
          have h1 : 1 / 2 * (torusLbar dims Finset.univ r * (p.2 * (2 * B / torusLbar dims Finset.univ rLong))) =
              B * p.2 * (ringEllBar (dims r) / ringEllBar (dims rLong)) := by
            rw [← hrat]; field_simp
          linarith
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_div]
        unfold anisoCoeffB
        rw [dif_pos hd0]
        have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
        field_simp
        ring
      rw [hL_eq, hR_eq] at hJ_c
      nlinarith

/-- **Corollary 1 (Coefficient Limits for Arbitrary Long Side `n → ∞`, `J ∋ d - 1`):**
    For every `J` containing the long axis `d - 1`, `a_J(n) → d / (|J| m^{d - |J|})` and
    `b_J(n) → 1 / |J|` as `n → ∞`. -/
theorem aniso_finite_n_coeff_tendsto_mem {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (J : Finset (Fin d)) (hlong : (⟨d - 1, by omega⟩ : Fin d) ∈ J) :
    Tendsto (fun n : ℕ => anisoCoeffA d m n J) atTop
      (𝓝 ((d : ℝ) / ((J.card : ℝ) * (m : ℝ) ^ (d - J.card)))) ∧
    Tendsto (fun n : ℕ => anisoCoeffB d m n J) atTop (𝓝 (1 / (J.card : ℝ))) := by
  have hd0 : 0 < d := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let rLong : Fin d := ⟨d - 1, by omega⟩
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨rLong, hlong⟩
  have hJ_le_d : J.card ≤ d := by
    have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this
  constructor
  · have hev : ∀ᶠ n : ℕ in atTop,
        anisoCoeffA d m n J =
          ((d : ℝ) / ((J.card : ℝ) * (m : ℝ) ^ (d - J.card))) *
            ((1 - 1 / ((n : ℝ) * (m : ℝ) ^ (J.card - 1))) /
             (1 - 1 / ((n : ℝ) * (m : ℝ) ^ (d - 1)))) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      unfold anisoCoeffA
      dsimp only
      rw [axisProd_anisoDimsN_mem hd J hlong, axisProd_anisoDimsN_univ hd]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hpow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (J.card - 1) * (m : ℝ) ^ (d - J.card) := by
        rw [← pow_add]
        have h1 : 1 ≤ J.card := Finset.card_pos.mpr ⟨rLong, hlong⟩
        rw [show J.card - 1 + (d - J.card) = d - 1 by omega]
      have hnm1_ge3 : (3 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ (d - 1) := by
        have := one_le_pow₀ hm_ge1 (n := d - 1); nlinarith
      have hden_ne : (n : ℝ) * (m : ℝ) ^ (d - 1) - 1 ≠ 0 := by linarith
      have hden2_ne : 1 - 1 / ((n : ℝ) * (m : ℝ) ^ (d - 1)) ≠ 0 := by
        have : 1 / ((n : ℝ) * (m : ℝ) ^ (d - 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hnmJ_ne : (n : ℝ) * (m : ℝ) ^ (J.card - 1) ≠ 0 := by positivity
      have hnmd_ne : (n : ℝ) * (m : ℝ) ^ (d - 1) ≠ 0 := by positivity
      have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
      have hmdJ_ne : (m : ℝ) ^ (d - J.card) ≠ 0 := by positivity
      rw [hpow] at *
      field_simp
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have ht1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) * (m : ℝ) ^ (J.card - 1))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * (m : ℝ) ^ (J.card - 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have ht2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) * (m : ℝ) ^ (d - 1))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * (m : ℝ) ^ (d - 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    simpa using tendsto_const_nhds (x := (d : ℝ) / ((J.card : ℝ) * (m : ℝ) ^ (d - J.card))) |>.mul
      (ht1.div ht2 one_ne_zero)
  · have hev : ∀ᶠ n : ℕ in atTop,
        anisoCoeffB d m n J =
          (1 + (((J.card - 1 : ℕ) : ℝ) * ringEllBar m) / ringEllBar n) / (J.card : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      unfold anisoCoeffB
      rw [dif_pos hd0, ← Finset.add_sum_erase J _ hlong, anisoDimsN_rLong hd]
      have her : ∑ r ∈ J.erase rLong, ringEllBar (anisoDimsN d m n r) =
          ((J.card - 1 : ℕ) : ℝ) * ringEllBar m := by
        have h1 : ∀ r ∈ J.erase rLong, ringEllBar (anisoDimsN d m n r) = ringEllBar m :=
          fun r hr => by rw [anisoDimsN_rShort hd (Finset.mem_erase.mp hr).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hlong, nsmul_eq_mul]
      rw [her, add_div, div_self (ne_of_gt (ringEllBar_pos hn))]
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have h0 : Tendsto (fun n : ℕ => (((J.card - 1 : ℕ) : ℝ) * ringEllBar m) / ringEllBar n)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ringEllBar_tendsto_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add h0).div_const (J.card : ℝ)

/-- **Corollary 1 (Complementary Coefficient Limits for `J ∌ d - 1`):**
    For every nonempty `J` not containing the long axis `d - 1`, both `a_J(n) → 0` and
    `b_J(n) → 0` as `n → ∞`. -/
theorem aniso_finite_n_coeff_tendsto_not_mem {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (J : Finset (Fin d)) (hJ : J.Nonempty) (hnot : (⟨d - 1, by omega⟩ : Fin d) ∉ J) :
    Tendsto (fun n : ℕ => anisoCoeffA d m n J) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => anisoCoeffB d m n J) atTop (𝓝 0) := by
  have hd0 : 0 < d := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  constructor
  · have hev : ∀ᶠ n : ℕ in atTop,
        anisoCoeffA d m n J =
          ((d : ℝ) * ((m : ℝ) ^ J.card - 1) / (J.card : ℝ)) /
            ((n : ℝ) * (m : ℝ) ^ (d - 1) - 1) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      unfold anisoCoeffA
      dsimp only
      rw [axisProd_anisoDimsN_not_mem hd J hnot, axisProd_anisoDimsN_univ hd]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hnm_ge3 : (3 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ (d - 1) := by
        have := one_le_pow₀ hm_ge1 (n := d - 1); nlinarith
      have hden_ne : (n : ℝ) * (m : ℝ) ^ (d - 1) - 1 ≠ 0 := by linarith
      have hnmd_ne : (n : ℝ) * (m : ℝ) ^ (d - 1) ≠ 0 := by positivity
      have hJ_ne : (J.card : ℝ) ≠ 0 := ne_of_gt hJ_pos
      field_simp
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hden_top : Tendsto (fun n : ℕ => (n : ℝ) * (m : ℝ) ^ (d - 1) - 1) atTop atTop :=
      Tendsto.atTop_add
        (Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden_top
  · have hev : ∀ᶠ n : ℕ in atTop,
        anisoCoeffB d m n J = ringEllBar m / ringEllBar n := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      unfold anisoCoeffB
      rw [dif_pos hd0, anisoDimsN_rLong hd]
      have hsum : ∑ r ∈ J, ringEllBar (anisoDimsN d m n r) = (J.card : ℝ) * ringEllBar m := by
        have h1 : ∀ r ∈ J, ringEllBar (anisoDimsN d m n r) = ringEllBar m := fun r hr => by
          rw [anisoDimsN_rShort hd (fun heq => hnot (heq ▸ hr))]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hJ_pos)]
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    exact tendsto_const_nhds.div_atTop ringEllBar_tendsto_atTop

/-- Complementary integer-`κ` coefficient limit for `J ∌ d - 1`. -/
theorem aniso_finite_kappa_not_mem_tendsto {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (J : Finset (Fin d)) (hJ : J.Nonempty) (hnot : (⟨d - 1, by omega⟩ : Fin d) ∉ J) :
    Tendsto (fun κ : ℕ => anisoCoeffA d m ((κ + 1) * m) J) atTop (𝓝 0) ∧
    Tendsto (fun κ : ℕ => anisoCoeffB d m ((κ + 1) * m) J) atTop (𝓝 0) := by
  have hsub : Tendsto (fun κ : ℕ => (κ + 1) * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun κ hκ => by nlinarith⟩
  exact ⟨(aniso_finite_n_coeff_tendsto_not_mem hd hm J hJ hnot).1.comp hsub,
         (aniso_finite_n_coeff_tendsto_not_mem hd hm J hJ hnot).2.comp hsub⟩

private lemma anisoCoeffA_univ {d m n : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    anisoCoeffA d m n Finset.univ = 1 := by
  unfold anisoCoeffA
  dsimp only
  rw [axisProd_anisoDimsN_univ hd, Finset.card_univ, Fintype.card_fin]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have hnm_ge3 : (3 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ (d - 1) := by nlinarith
  have hden_ne : (n : ℝ) * (m : ℝ) ^ (d - 1) - 1 ≠ 0 := by linarith
  have hnm_ne : (n : ℝ) * (m : ℝ) ^ (d - 1) ≠ 0 := by linarith
  field_simp

private lemma anisoCoeffB_nonneg {d m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (J : Finset (Fin d)) :
    0 ≤ anisoCoeffB d m n J := by
  unfold anisoCoeffB
  split_ifs with hd0
  · refine div_nonneg (div_nonneg ?_ (ringEllBar_pos (anisoDimsN_ge3 hm hn _)).le) (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun r _ => (ringEllBar_pos (anisoDimsN_ge3 hm hn r)).le
  · exact le_rfl

lemma anisoFiniteRegionN_subset_unitSquare {d m n : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    AnisoFiniteRegionN d m n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  rcases hp with ⟨hp1, hp2, hp2le1, hfac⟩
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hu := hfac Finset.univ huniv_ne
  rw [anisoCoeffA_univ hd hm hn, one_mul] at hu
  have hb_nn := mul_nonneg (anisoCoeffB_nonneg (d := d) hm hn Finset.univ) hp2
  exact ⟨⟨hp1, by linarith⟩, ⟨hp2, hp2le1⟩⟩

/-- A proper subset can never impose a tighter standalone All-Reduce bound:
the product over the missing axes grows at least linearly in their number. -/
private lemma axisProd_density {d : ℕ} {m : Fin d → ℕ} (hm : ∀ r, 3 ≤ m r)
    (J : Finset (Fin d)) (hJ : J.Nonempty) :
    (d : ℝ) * (axisProd m J - 1) ≤ (J.card : ℝ) * (axisProd m Finset.univ - 1) := by
  have hg : ∀ S : Finset (Fin d), (S.card : ℝ) + 1 ≤ axisProd m S := by
    intro S
    unfold axisProd
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have ha3 : (3 : ℝ) ≤ m a := by exact_mod_cast hm a
      nlinarith [show (0 : ℝ) ≤ s.card by positivity]
  have hcard : (J.card : ℝ) + ↑(Jᶜ).card = (d : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl J).trans (Fintype.card_fin d)
  have hj : (1 : ℝ) ≤ J.card := by exact_mod_cast (Finset.card_pos.mpr hJ)
  have hjp : 0 ≤ axisProd m J := by linarith [hg J, show (0 : ℝ) ≤ J.card by positivity]
  have hprod : axisProd m J * axisProd m Jᶜ = axisProd m Finset.univ :=
    Finset.prod_mul_prod_compl J (fun r => (m r : ℝ))
  have hc := mul_le_mul_of_nonneg_left (hg Jᶜ) hjp
  rw [hprod] at hc
  have hk : 0 ≤ ((Jᶜ).card : ℝ) := Nat.cast_nonneg _
  have hk' : 0 ≤ ((Jᶜ).card : ℝ) * axisProd m J := mul_nonneg hk hjp
  nlinarith [mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ J.card by positivity),
    mul_le_mul_of_nonneg_right hj hk', congrArg (fun x : ℝ => x * (axisProd m J - 1)) hcard]

/-- The two normalizers used in Corollary 1 really are attained, including
on a cube. Together with the unit-square bound and the operational equivalence
this identifies them as the two standalone capacities. -/
theorem aniso_standalone_endpoints {d m n : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hmn : m ≤ n) :
    (1, 0) ∈ AnisoFiniteRegionN d m n ∧ (0, 1) ∈ AnisoFiniteRegionN d m n := by
  let dims := anisoDimsN d m n
  have hn : 3 ≤ n := le_trans hm hmn
  have hg : ∀ r, 3 ≤ dims r := anisoDimsN_ge3 hm hn
  have hN : 1 < axisProd dims Finset.univ := by
    dsimp only [dims]
    rw [axisProd_anisoDimsN_univ hd]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
    nlinarith
  constructor
  · refine ⟨zero_le_one, le_rfl, zero_le_one, fun J hJ => ?_⟩
    simp only [mul_one, mul_zero, add_zero]
    have hj : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
    have hp : 0 < axisProd dims Finset.univ := by linarith
    have hs : 0 < axisProd dims Finset.univ - 1 := by linarith
    unfold anisoCoeffA
    dsimp only
    change 2 * (axisProd dims J - 1) / axisProd dims Finset.univ * ((d : ℝ) * axisProd dims Finset.univ / (axisProd dims Finset.univ - 1)) / (2 * (J.card : ℝ)) ≤ 1
    field_simp
    nlinarith [axisProd_density hg J hJ]
  · refine ⟨le_rfl, zero_le_one, le_rfl, fun J hJ => ?_⟩
    simp only [mul_zero, zero_add, mul_one]
    have hj : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
    unfold anisoCoeffB
    dsimp only
    rw [dif_pos (by omega : 0 < d), anisoDimsN_rLong hd]
    rw [div_le_iff₀ hj, one_mul, div_le_iff₀ (ringEllBar_pos hn)]
    calc
      _ ≤ ∑ _ ∈ J, ringEllBar n := Finset.sum_le_sum fun r _ =>
        ringEllBar_mono (hg r) (by unfold dims anisoDimsN; split_ifs <;> omega)
      _ = _ := by simp

lemma anisoFiniteRegionN_nonempty {d m n : ℕ} :
    (0, 0) ∈ AnisoFiniteRegionN d m n := by
  refine ⟨le_rfl, le_rfl, zero_le_one, fun _ _ => ?_⟩
  simp

lemma anisoFiniteRegionN_isCompact {d m n : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsCompact (AnisoFiniteRegionN d m n) := by
  have hclosed : IsClosed (AnisoFiniteRegionN d m n) := by
    have heq : AnisoFiniteRegionN d m n =
        { p : ℝ × ℝ | 0 ≤ p.1 } ∩ { p : ℝ × ℝ | 0 ≤ p.2 } ∩ { p : ℝ × ℝ | p.2 ≤ 1 } ∩
        ⋂ (J : Finset (Fin d)) (_ : J.Nonempty),
          { p : ℝ × ℝ | anisoCoeffA d m n J * p.1 + anisoCoeffB d m n J * p.2 ≤ 1 } := by
      ext p; simp [AnisoFiniteRegionN, and_assoc]
    rw [heq]
    refine (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le continuous_snd continuous_const)).inter ?_
    refine isClosed_iInter fun J => isClosed_iInter fun _ => ?_
    exact isClosed_le
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
    (anisoFiniteRegionN_subset_unitSquare hd hm hn)

lemma anisoFiniteMaxGainN_attained {d m n : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ p ∈ AnisoFiniteRegionN d m n, p.1 + p.2 = anisoFiniteMaxGainN d m n := by
  have hne : (AnisoFiniteRegionN d m n).Nonempty := ⟨(0, 0), anisoFiniteRegionN_nonempty⟩
  have hcomp := anisoFiniteRegionN_isCompact hd hm hn
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_fst.add continuous_snd).continuousOn
  refine ⟨p, hp, ?_⟩
  unfold anisoFiniteMaxGainN
  have hgr : IsGreatest ((fun q : ℝ × ℝ => q.1 + q.2) '' AnisoFiniteRegionN d m n) (p.1 + p.2) :=
    ⟨⟨p, hp, rfl⟩, fun y hy => by rcases hy with ⟨q, hq, rfl⟩; exact hmax hq⟩
  exact hgr.csSup_eq.symm

lemma anisoFiniteMaxGainN_le_of_mem {d m n : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (hn : 3 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ AnisoFiniteRegionN d m n) :
    p.1 + p.2 ≤ anisoFiniteMaxGainN d m n := by
  unfold anisoFiniteMaxGainN
  have hbdd : BddAbove ((fun q : ℝ × ℝ => q.1 + q.2) '' AnisoFiniteRegionN d m n) := by
    refine ⟨2, fun y hy => ?_⟩
    rcases hy with ⟨q, hq, rfl⟩
    have hsq := anisoFiniteRegionN_subset_unitSquare hd hm hn hq
    linarith [hsq.1.2, hsq.2.2]
  exact le_csSup hbdd ⟨p, hp, rfl⟩

/-- Helper: any subsequential limit of points `p_k ∈ AnisoFiniteRegionN d m (φ k)` with `φ k → ∞`
    lies in `AnisoLimitRegion m d`. -/
private lemma aniso_subseq_limit_mem_limitRegion {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {q : ℕ → ℝ × ℝ} (hq_mem : ∀ k, q k ∈ AnisoFiniteRegionN d m (φ k))
    {pLim : ℝ × ℝ} (hq_lim : Tendsto q atTop (𝓝 pLim)) :
    pLim ∈ AnisoLimitRegion m d := by
  have hq1 : Tendsto (fun k => (q k).1) atTop (𝓝 pLim.1) := continuous_fst.continuousAt.tendsto.comp hq_lim
  have hq2 : Tendsto (fun k => (q k).2) atTop (𝓝 pLim.2) := continuous_snd.continuousAt.tendsto.comp hq_lim
  refine ⟨ge_of_tendsto hq1 (Eventually.of_forall fun k => (hq_mem k).1),
          ge_of_tendsto hq2 (Eventually.of_forall fun k => (hq_mem k).2.1),
          fun j hj => ?_⟩
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hjd := (Finset.mem_Icc.mp hj).2
  -- Construct a subset `J ⊆ Fin d` of cardinality `j` containing `rLong = ⟨d - 1, _⟩`
  let rLong : Fin d := ⟨d - 1, by omega⟩
  let J : Finset (Fin d) :=
    insert rLong ((Finset.univ : Finset (Fin d)).filter fun r => r.val < j - 1)
  have hlong_mem : rLong ∈ J := Finset.mem_insert_self _ _
  have hnot_in_filt : rLong ∉ (Finset.univ : Finset (Fin d)).filter fun r => r.val < j - 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rLong]; omega
  have hJ_card : J.card = j := by
    rw [Finset.card_insert_of_notMem hnot_in_filt]
    have hfilt_card : ((Finset.univ : Finset (Fin d)).filter fun r => r.val < j - 1).card = j - 1 := by
      have himg : ((Finset.univ : Finset (Fin d)).filter fun r => r.val < j - 1) =
          (Finset.range (j - 1)).attach.image (fun x => (⟨x.1, by
            have := Finset.mem_range.mp x.2; omega⟩ : Fin d)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hr; exact ⟨r.val, Finset.mem_range.mpr hr, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
      rw [himg, Finset.card_image_of_injective]
      · simp [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [hfilt_card]; omega
  have hcoeffs := aniso_finite_n_coeff_tendsto_mem hd hm J hlong_mem
  have hA := hcoeffs.1.comp hφ
  have hB := hcoeffs.2.comp hφ
  have hLHS : Tendsto (fun k => anisoCoeffA d m (φ k) J * (q k).1 + anisoCoeffB d m (φ k) J * (q k).2)
      atTop (𝓝 (anisoFacetLHS m d j pLim.1 pLim.2)) := by
    unfold anisoFacetLHS
    rw [← hJ_card]
    exact (hA.mul hq1).add (hB.mul hq2)
  exact le_of_tendsto hLHS (Eventually.of_forall fun k => (hq_mem k).2.2.2 J ⟨rLong, hlong_mem⟩)

/-- **Corollary 1 (Convergence of Finite-`n` Optimal Sum-Utilization):**
    As the long side `n → ∞`, `max_{(x, y) ∈ R(n)} (x + y) → anisoMaxGain m d`. -/
theorem aniso_finite_n_max_gain_tendsto {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) :
    Tendsto (fun n : ℕ => anisoFiniteMaxGainN d m n) atTop (𝓝 (anisoMaxGain m d)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Lower bound via `(1 - η)`-scaling of `(anisoOptAR m d, anisoOptA2A m d)`
  have hopt_mem := aniso_opt_mem_region hm hd
  have hopt_nn := anisoOpt_nonneg hm hd
  have hgain_pos : 0 < anisoMaxGain m d := by
    rw [← anisoOpt_sum_eq hm hd]
    unfold anisoOptAR
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hpow : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
    have hden : (0 : ℝ) < (m : ℝ) ^ (d - 1) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc (3 : ℝ) ≤ (m : ℝ) ^ 1 := by simpa using hm3
          _ ≤ (m : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hAR_pos : 0 < ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) / ((d : ℝ) * ((m : ℝ) ^ (d - 1) - 1)) :=
      div_pos (mul_pos (by linarith) hpow) (mul_pos (by linarith) hden)
    linarith [hopt_nn.2]
  let η : ℝ := min (1 / 2) (ε / (2 * anisoMaxGain m d))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_eps : η * anisoMaxGain m d < ε := by
    have hle : η ≤ ε / (2 * anisoMaxGain m d) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hgain_pos.le
    have hne : anisoMaxGain m d ≠ 0 := ne_of_gt hgain_pos
    have hsimp : ε / (2 * anisoMaxGain m d) * anisoMaxGain m d = ε / 2 := by field_simp
    linarith
  let pη : ℝ × ℝ := ((1 - η) * anisoOptAR m d, (1 - η) * anisoOptA2A m d)
  have hpη_y_le1 : pη.2 ≤ 1 := by
    have hA2A_le1 : anisoOptA2A m d ≤ 1 := by
      have hc1 := hopt_mem.2.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      unfold anisoFacetLHS at hc1
      have hterm_nn : 0 ≤ (d : ℝ) / ((1 : ℝ) * (m : ℝ) ^ (d - 1)) * anisoOptAR m d :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hopt_nn.1
      simp only [Nat.cast_one, one_mul, div_one] at hc1 hterm_nn
      linarith
    nlinarith
  have hJ_ev : ∀ J : Finset (Fin d), J.Nonempty →
      ∀ᶠ n : ℕ in atTop, anisoCoeffA d m n J * pη.1 + anisoCoeffB d m n J * pη.2 ≤ 1 := by
    intro J hJ
    by_cases hlong : (⟨d - 1, by omega⟩ : Fin d) ∈ J
    · have hcoeffs := aniso_finite_n_coeff_tendsto_mem hd hm J hlong
      have hlim : Tendsto (fun n => anisoCoeffA d m n J * pη.1 + anisoCoeffB d m n J * pη.2)
          atTop (𝓝 ((1 - η) * anisoFacetLHS m d J.card (anisoOptAR m d) (anisoOptA2A m d))) := by
        have h1 := (hcoeffs.1.mul_const pη.1).add (hcoeffs.2.mul_const pη.2)
        convert h1 using 2
        unfold anisoFacetLHS pη; ring
      have hJ_mem_Icc : J.card ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr
        ⟨hJ.card_pos, by have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this⟩
      have hlt1 : (1 - η) * anisoFacetLHS m d J.card (anisoOptAR m d) (anisoOptA2A m d) < 1 := by
        have hle1 := hopt_mem.2.2 J.card hJ_mem_Icc
        nlinarith
      exact (hlim.eventually (gt_mem_nhds hlt1)).mono fun _ h => h.le
    · have hcoeffs := aniso_finite_n_coeff_tendsto_not_mem hd hm J hJ hlong
      have hlim : Tendsto (fun n => anisoCoeffA d m n J * pη.1 + anisoCoeffB d m n J * pη.2)
          atTop (𝓝 0) := by
        simpa using (hcoeffs.1.mul_const pη.1).add (hcoeffs.2.mul_const pη.2)
      exact (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hall_ev : ∀ᶠ n : ℕ in atTop, pη ∈ AnisoFiniteRegionN d m n := by
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ J : Finset (Fin d), J.Nonempty →
        anisoCoeffA d m n J * pη.1 + anisoCoeffB d m n J * pη.2 ≤ 1 := by
      rw [Filter.eventually_all]
      intro J
      by_cases hJ : J.Nonempty
      · exact (hJ_ev J hJ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ hJ' => absurd hJ' hJ
    exact hfin.mono fun n hn =>
      ⟨mul_nonneg (by linarith) hopt_nn.1, mul_nonneg (by linarith) hopt_nn.2, hpη_y_le1, hn⟩
  have hlb_ev : ∀ᶠ n : ℕ in atTop, anisoMaxGain m d - ε < anisoFiniteMaxGainN d m n := by
    filter_upwards [hall_ev, eventually_ge_atTop 3] with n hpη_mem hn3
    have hle := anisoFiniteMaxGainN_le_of_mem hd hm hn3 hpη_mem
    have hsum : pη.1 + pη.2 = (1 - η) * anisoMaxGain m d := by
      rw [← anisoOpt_sum_eq hm hd]; simp only [pη]; ring
    linarith
  -- Step 2: Upper bound by compactness of `[0, 1]^2`
  have hub_ev : ∀ᶠ n : ℕ in atTop, anisoFiniteMaxGainN d m n < anisoMaxGain m d + ε := by
    by_contra hnot
    have hfreq : ∃ᶠ n : ℕ in atTop, 3 ≤ n ∧ anisoMaxGain m d + ε ≤ anisoFiniteMaxGainN d m n := by
      rw [Filter.not_eventually] at hnot
      have hfreq' := hnot.and_eventually (eventually_ge_atTop 3)
      exact hfreq'.mono fun n ⟨h1, h2⟩ => ⟨h2, not_lt.mp h1⟩
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
    have hex : ∀ k, ∃ p ∈ AnisoFiniteRegionN d m (φ k), p.1 + p.2 = anisoFiniteMaxGainN d m (φ k) :=
      fun k => anisoFiniteMaxGainN_attained hd hm (hφ_prop k).1
    choose q hq_mem hq_sum using hex
    have hq_sq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun k => anisoFiniteRegionN_subset_unitSquare hd hm (hφ_prop k).1 (hq_mem k)
    obtain ⟨pLim, _, ψ, hψ_mono, hq_lim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hq_sq
    have hpLim_mem := aniso_subseq_limit_mem_limitRegion hd hm
      (hφ_top.comp hψ_mono.tendsto_atTop) (fun k => hq_mem (ψ k)) hq_lim
    have hpLim_le := (aniso_unique_maximizer hm hd hpLim_mem).1
    have hsum_lim : Tendsto (fun k => (q (ψ k)).1 + (q (ψ k)).2) atTop (𝓝 (pLim.1 + pLim.2)) :=
      (continuous_fst.add continuous_snd).continuousAt.tendsto.comp hq_lim
    have hsum_ge : anisoMaxGain m d + ε ≤ pLim.1 + pLim.2 :=
      ge_of_tendsto hsum_lim (Eventually.of_forall fun k => by
        rw [hq_sum (ψ k)]; exact (hφ_prop (ψ k)).2)
    linarith
  exact Filter.eventually_atTop.mp ((hlb_ev.and hub_ev).mono fun n ⟨hlb, hub⟩ => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩)

/-- **Corollary 1 (Convergence of Finite-`n` Maximizers):**
    Any sequence of maximizers `p n ∈ AnisoFiniteRegionN d m n` attaining `anisoFiniteMaxGainN d m n`
    converges to `(anisoOptAR m d, anisoOptA2A m d)` as `n → ∞`. -/
theorem aniso_finite_n_maximizers_tendsto {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (p : ℕ → ℝ × ℝ)
    (hp_mem : ∀ᶠ n : ℕ in atTop, p n ∈ AnisoFiniteRegionN d m n)
    (hp_opt : ∀ᶠ n : ℕ in atTop, (p n).1 + (p n).2 = anisoFiniteMaxGainN d m n) :
    Tendsto p atTop (𝓝 (anisoOptAR m d, anisoOptA2A m d)) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra hnot
  have hfreq : ∃ᶠ n : ℕ in atTop,
      3 ≤ n ∧ p n ∈ AnisoFiniteRegionN d m n ∧
        (p n).1 + (p n).2 = anisoFiniteMaxGainN d m n ∧ p n ∉ U := by
    rw [Filter.not_eventually] at hnot
    have hcomb := hnot.and_eventually
      ((eventually_ge_atTop 3).and (hp_mem.and hp_opt))
    exact hcomb.mono fun n ⟨hnu, h3, hmem, hopt⟩ => ⟨h3, hmem, hopt, hnu⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hq_sq : ∀ k, p (φ k) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun k => anisoFiniteRegionN_subset_unitSquare hd hm (hφ_prop k).1 (hφ_prop k).2.1
  obtain ⟨pLim, _, ψ, hψ_mono, hq_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hq_sq
  have hφψ_top : Tendsto (φ ∘ ψ) atTop atTop := hφ_top.comp hψ_mono.tendsto_atTop
  have hpLim_mem := aniso_subseq_limit_mem_limitRegion hd hm hφψ_top
    (fun k => (hφ_prop (ψ k)).2.1) hq_lim
  have hsum_lim : Tendsto (fun k => (p (φ (ψ k))).1 + (p (φ (ψ k))).2)
      atTop (𝓝 (pLim.1 + pLim.2)) :=
    (continuous_fst.add continuous_snd).continuousAt.tendsto.comp hq_lim
  have hgain_lim : Tendsto (fun k => anisoFiniteMaxGainN d m (φ (ψ k)))
      atTop (𝓝 (anisoMaxGain m d)) :=
    (aniso_finite_n_max_gain_tendsto hd hm).comp hφψ_top
  have hsum_eq : pLim.1 + pLim.2 = anisoMaxGain m d :=
    tendsto_nhds_unique hsum_lim (hgain_lim.congr fun k => ((hφ_prop (ψ k)).2.2.1).symm)
  have hpLim_eq : pLim = (anisoOptAR m d, anisoOptA2A m d) :=
    (aniso_unique_maximizer hm hd hpLim_mem).2.mp hsum_eq
  rw [hpLim_eq] at hq_lim
  obtain ⟨k, hk⟩ := (hq_lim.eventually hU).exists
  exact (hφ_prop (ψ k)).2.2.2 hk

/-- **Corollary 1 (Integer-`κ` Convergence of Optimal Sum-Utilization):**
    `anisoFiniteMaxGain d m (κ + 1) → anisoMaxGain m d` as `κ → ∞`. -/
theorem aniso_finite_max_gain_tendsto {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) :
    Tendsto (fun κ : ℕ => anisoFiniteMaxGain d m (κ + 1)) atTop (𝓝 (anisoMaxGain m d)) := by
  have hsub : Tendsto (fun κ : ℕ => (κ + 1) * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun κ hκ => by nlinarith⟩
  exact (aniso_finite_n_max_gain_tendsto hd hm).comp hsub

/-- **Corollary 1 (Integer-`κ` Convergence of Maximizers):**
    Any sequence of maximizers `p κ ∈ AnisoFiniteRegion d m (κ + 1)` attaining
    `anisoFiniteMaxGain d m (κ + 1)` converges to `(anisoOptAR m d, anisoOptA2A m d)`. -/
theorem aniso_finite_maximizers_tendsto {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m)
    (p : ℕ → ℝ × ℝ)
    (hp_mem : ∀ᶠ κ : ℕ in atTop, p κ ∈ AnisoFiniteRegion d m (κ + 1))
    (hp_opt : ∀ᶠ κ : ℕ in atTop, (p κ).1 + (p κ).2 = anisoFiniteMaxGain d m (κ + 1)) :
    Tendsto p atTop (𝓝 (anisoOptAR m d, anisoOptA2A m d)) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra hnot
  have hfreq : ∃ᶠ κ : ℕ in atTop,
      p κ ∈ AnisoFiniteRegion d m (κ + 1) ∧
        (p κ).1 + (p κ).2 = anisoFiniteMaxGain d m (κ + 1) ∧ p κ ∉ U := by
    rw [Filter.not_eventually] at hnot
    exact (hnot.and_eventually (hp_mem.and hp_opt)).mono fun κ ⟨hnu, hmem, hopt⟩ => ⟨hmem, hopt, hnu⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsub : Tendsto (fun k : ℕ => (φ k + 1) * m) atTop atTop :=
    (show Tendsto (fun κ : ℕ => (κ + 1) * m) atTop atTop from
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun κ hκ => by nlinarith⟩).comp hφ_mono.tendsto_atTop
  have hq_sq : ∀ k, p (φ k) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun k =>
    anisoFiniteRegionN_subset_unitSquare hd hm (by nlinarith : 3 ≤ (φ k + 1) * m) (hφ_prop k).1
  obtain ⟨pLim, _, ψ, hψ_mono, hq_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hq_sq
  have hpLim_mem := aniso_subseq_limit_mem_limitRegion hd hm
    (hsub.comp hψ_mono.tendsto_atTop) (fun k => (hφ_prop (ψ k)).1) hq_lim
  have hsum_lim : Tendsto (fun k => (p (φ (ψ k))).1 + (p (φ (ψ k))).2)
      atTop (𝓝 (pLim.1 + pLim.2)) :=
    (continuous_fst.add continuous_snd).continuousAt.tendsto.comp hq_lim
  have hgain_lim : Tendsto (fun k => anisoFiniteMaxGain d m (φ (ψ k) + 1))
      atTop (𝓝 (anisoMaxGain m d)) :=
    (aniso_finite_max_gain_tendsto hd hm).comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hsum_eq : pLim.1 + pLim.2 = anisoMaxGain m d :=
    tendsto_nhds_unique hsum_lim (hgain_lim.congr fun k => ((hφ_prop (ψ k)).2.1).symm)
  have hpLim_eq : pLim = (anisoOptAR m d, anisoOptA2A m d) :=
    (aniso_unique_maximizer hm hd hpLim_mem).2.mp hsum_eq
  rw [hpLim_eq] at hq_lim
  obtain ⟨k, hk⟩ := (hq_lim.eventually hU).exists
  exact (hφ_prop (ψ k)).2.2 hk

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
