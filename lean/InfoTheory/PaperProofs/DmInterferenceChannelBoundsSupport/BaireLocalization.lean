import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.HausdorffContinuity

/-!
# Closedness and Baire Depth Localization (Theorem 3, `thm:baire-localization`)

Extends `InfoTheory.PaperProofs.IcDepthBaire` with:
1. Metric, compact, and Baire-space structure on the channel polytope
   `(InterferenceChannel X₁ X₂ Y₁ Y₂, icTvDist)`.
2. Lower semicontinuity of the stabilization depth `k(W) ∈ ℕ∞` and of the
   Hausdorff gap `W ↦ d_H(C(W), H_k(W))`.
3. Hausdorff continuity of `W ↦ C(W)` on `Ω = ⋃_{k≥1} int(F_k)`.
4. Part 3 open-set dense-`Gδ` disproof criterion.
5. Concrete instantiation on `(InterferenceChannel X₁ X₂ Y₁ Y₂, icTvDist)` with the
   `m ↦ m + 1` index shift (`H m W := hanKobayashiKLetterRegion (m + 1) W`) and
   `C(W) = closure (⋃ m, hanKobayashiKLetterRegion (m + 1) W)`.
-/

open Set Filter Topology InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.DmInterferenceChannelCapacity
open InfoTheory.PaperProofs.IcDepthBaire
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

/-! ### 1. Compact metric (hence Baire) structure on the channel polytope -/

/-- Scoped `MetricSpace` instance on `DMC α β` (and hence `InterferenceChannel`) given by
    `icTvDist W W' = max_x TV(W(·|x), W'(·|x))`. -/
noncomputable scoped instance instMetricSpaceDMC {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] :
    MetricSpace (DMC α β) where
  dist := icTvDist
  dist_self := icTvDist_self
  dist_comm := icTvDist_comm
  dist_triangle := icTvDist_triangle
  eq_of_dist_eq_zero := fun h => (icTvDist_eq_zero_iff _ _).mp h

theorem dist_dmc_eq_icTvDist {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (W W' : DMC α β) : dist W W' = icTvDist W W' := rfl

/-- The channel polytope `(DMC α β, icTvDist)` is compact (a closed subset of a finite
    product of `[0, 1]` intervals with an equivalent metric). -/
scoped instance instCompactSpaceDMC {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] :
    CompactSpace (DMC α β) := by
  let emb : DMC α β → (α → β → ℝ) := fun W => W.trans
  have hemb_inj : Function.Injective emb := by
    intro W W' h
    cases W; cases W'; congr
  -- Bi-Lipschitz equivalence between icTvDist and sup-norm on α → β → ℝ.
  have hle1 : ∀ W W' : DMC α β, dist (emb W) (emb W') ≤ 2 * dist W W' := by
    intro W W'
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro x
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro y
    rw [Real.dist_eq]
    have h1 : |W.trans x y - W'.trans x y| ≤ ∑ y' : β, |W.trans x y' - W'.trans x y'| :=
      Finset.single_le_sum (f := fun y' => |W.trans x y' - W'.trans x y'|)
        (fun y' _ => abs_nonneg _) (Finset.mem_univ y)
    have h2 : (1 / 2 : ℝ) * ∑ y' : β, |W.trans x y' - W'.trans x y'| ≤ dist W W' :=
      tvDistance_le_icTvDist W W' x
    have h1' : |W.trans x y - W'.trans x y| ≤ 2 * dist W W' := by linarith
    exact h1'
  have hle2 : ∀ W W' : DMC α β,
      dist W W' ≤ ((Fintype.card β : ℝ) / 2) * dist (emb W) (emb W') := by
    intro W W'
    rw [dist_dmc_eq_icTvDist, icTvDist_le_iff]
    intro x
    unfold tvDistance
    have hsum : ∑ y : β, |W.trans x y - W'.trans x y| ≤
        ∑ _y : β, dist (emb W) (emb W') := by
      refine Finset.sum_le_sum fun y _ => ?_
      have h1 : |W.trans x y - W'.trans x y| = dist (emb W x y) (emb W' x y) :=
        (Real.dist_eq _ _).symm
      rw [h1]
      exact (dist_le_pi_dist (emb W x) (emb W' x) y).trans (dist_le_pi_dist (emb W) (emb W') x)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hmul : (1 / 2 : ℝ) * ∑ y : β, |W.trans x y - W'.trans x y| ≤
        ((Fintype.card β : ℝ) / 2) * dist (emb W) (emb W') := by linarith
    exact hmul
  have hcont : Continuous emb := by
    rw [Metric.continuous_iff]
    intro W ε hε
    exact ⟨ε / 2, half_pos hε, fun W' hW' => (hle1 W' W).trans_lt (by linarith)⟩
  -- Range of emb is closed and contained in the compact cube [0, 1]^{α × β}.
  let S : Set (α → β → ℝ) :=
    { f | (∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) ∧ (∀ x, ∑ y : β, f x y = 1) }
  have hrange : range emb = S := by
    ext f
    constructor
    · rintro ⟨W, rfl⟩
      refine ⟨fun x y => ⟨W.nonneg x y, ?_⟩, W.sum_one⟩
      calc W.trans x y ≤ ∑ y' : β, W.trans x y' :=
            Finset.single_le_sum (fun y' _ => W.nonneg x y') (Finset.mem_univ y)
        _ = 1 := W.sum_one x
    · rintro ⟨h01, hsum⟩
      exact ⟨{ trans := f, nonneg := fun x y => (h01 x y).1, sum_one := hsum }, rfl⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { f : α → β → ℝ | ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1 } := by
      have heq : { f : α → β → ℝ | ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1 } =
          ⋂ x : α, ⋂ y : β, { f : α → β → ℝ | 0 ≤ f x y ∧ f x y ≤ 1 } := by
        ext f; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      exact (isClosed_le continuous_const (by fun_prop : Continuous fun f : α → β → ℝ => f x y)).inter
        (isClosed_le (by fun_prop : Continuous fun f : α → β → ℝ => f x y) continuous_const)
    have h2 : IsClosed { f : α → β → ℝ | ∀ x, ∑ y : β, f x y = 1 } := by
      have heq : { f : α → β → ℝ | ∀ x, ∑ y : β, f x y = 1 } =
          ⋂ x : α, { f : α → β → ℝ | ∑ y : β, f x y = 1 } := by
        ext f; simp
      rw [heq]
      refine isClosed_iInter fun x => ?_
      exact isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hbox_compact : IsCompact { f : α → β → ℝ | ∀ x y, f x y ∈ Icc (0 : ℝ) 1 } := by
    have heq : { f : α → β → ℝ | ∀ x y, f x y ∈ Icc (0 : ℝ) 1 } =
        Set.pi Set.univ (fun _ : α => Set.pi Set.univ (fun _ : β => Icc (0 : ℝ) 1)) := by
      ext f
      simp only [mem_ofPred_eq, mem_Icc, mem_univ_pi]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS_compact : IsCompact S :=
    hbox_compact.of_isClosed_subset hS_closed fun f hf x y => hf.1 x y
  -- emb is inducing (bi-Lipschitz), so univ is compact.
  have hisInd : Topology.IsInducing emb := by
    rw [Topology.isInducing_iff_nhds]
    intro W
    ext s
    rw [Metric.mem_nhds_iff, Filter.mem_comap]
    constructor
    · rintro ⟨ε, hε, hball⟩
      by_cases hβ : Fintype.card β = 0
      · refine ⟨Set.univ, Filter.univ_mem, fun W' _ => hball ?_⟩
        rw [Metric.mem_ball]
        have h0 : dist W' W ≤ 0 := by simpa [hβ] using hle2 W' W
        linarith
      · have hβ_pos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Nat.pos_of_ne_zero hβ
        refine ⟨Metric.ball (emb W) (ε / ((Fintype.card β : ℝ) / 2)),
          Metric.ball_mem_nhds _ (div_pos hε (half_pos hβ_pos)), fun W' hW' => hball ?_⟩
        rw [Set.mem_preimage, Metric.mem_ball] at hW'
        rw [Metric.mem_ball]
        have hmul := hle2 W' W
        have : ((Fintype.card β : ℝ) / 2) * dist (emb W') (emb W) < ε := by
          rwa [lt_div_iff₀' (half_pos hβ_pos)] at hW'
        exact hmul.trans_lt this
    · rintro ⟨t, ht, hts⟩
      rw [Metric.mem_nhds_iff] at ht
      obtain ⟨ε, hε, hball⟩ := ht
      refine ⟨ε / 2, half_pos hε, fun W' hW' => hts (hball ?_)⟩
      change dist (emb W') (emb W) < ε
      exact (hle1 W' W).trans_lt (by linarith [Metric.mem_ball.mp hW'])
  rw [← isCompact_univ_iff, hisInd.isCompact_iff, image_univ, hrange]
  exact hS_compact

/-- Being a compact metric space, `(DMC α β, icTvDist)` is a Baire space. -/
scoped instance instBaireSpaceDMC {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] :
    BaireSpace (DMC α β) :=
  BaireSpace.of_t2Space_locallyCompactSpace

/-! ### 2. Abstract Theorem 3 extensions (lsc of depth & Hausdorff gap, continuity on Ω, Part 3) -/

section AbstractBaire

variable {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]

/-- Directed excess `e(A, B) = sup_{a ∈ A} infDist(a, B)` on a `PseudoMetricSpace E`. -/
noncomputable def dirExcess (A B : Set E) : ℝ :=
  sSup ((fun a => Metric.infDist a B) '' A)

/-- Stabilization depth `k(x) ∈ ℕ∞` for 0-indexed `H : ℕ → X → Set E`
    (with value `k + 1` when `C x = H k x` to match the paper's 1-indexed `k ≥ 1`). -/
noncomputable def stabDepth1 (C : X → Set E) (H : ℕ → X → Set E) (x : X) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, n = ((k + 1 : ℕ) : ℕ∞) ∧ C x = H k x }

/-- Sublevel set `{x | stabDepth1 C H x ≤ K}` equals `⋃ k < K, stabSet C H k`. -/
theorem sublevel_stabDepth1_eq (C : X → Set E) (H : ℕ → X → Set E) (K : ℕ) :
    { x | stabDepth1 C H x ≤ (K : ℕ∞) } = ⋃ k ∈ Finset.range K, stabSet C H k := by
  ext x
  simp only [mem_setOf_eq, mem_iUnion, Finset.mem_range, stabSet]
  constructor
  · intro hle
    by_contra hnone
    push_neg at hnone
    have hgt : ∀ n ∈ { n : ℕ∞ | ∃ k : ℕ, n = ((k + 1 : ℕ) : ℕ∞) ∧ C x = H k x },
        ((K + 1 : ℕ) : ℕ∞) ≤ n := by
      rintro n ⟨k, rfl, hck⟩
      have hk : K ≤ k := by
        by_contra hlt
        exact hnone k (not_le.mp hlt) hck
      exact_mod_cast Nat.succ_le_succ hk
    have hinf : ((K + 1 : ℕ) : ℕ∞) ≤ stabDepth1 C H x := le_sInf hgt
    have hbad : ((K + 1 : ℕ) : ℕ∞) ≤ (K : ℕ∞) := hinf.trans hle
    norm_cast at hbad
    omega
  · rintro ⟨k, hk, hck⟩
    have hmem : ((k + 1 : ℕ) : ℕ∞) ∈
        { n : ℕ∞ | ∃ j : ℕ, n = ((j + 1 : ℕ) : ℕ∞) ∧ C x = H j x } := ⟨k, rfl, hck⟩
    have hle1 : stabDepth1 C H x ≤ ((k + 1 : ℕ) : ℕ∞) := sInf_le hmem
    exact hle1.trans (by exact_mod_cast hk)

/-- **Part 1a**: Sublevel sets `{x | k(x) ≤ K}` are closed, hence `x ↦ k(x)` is lower semicontinuous. -/
theorem isClosed_sublevel_stabDepth1 (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x)) (hHc : ∀ m x, IsClosed (H m x))
    (hl : ∀ m, LowerHC (H m)) (hu : ∀ m, UpperHC (H m)) (K : ℕ) :
    IsClosed { x | stabDepth1 C H x ≤ (K : ℕ∞) } := by
  rw [sublevel_stabDepth1_eq]
  exact isClosed_biUnion_finset fun k _ => isClosed_stabSet C H hC hHc hl hu k

theorem lowerSemicontinuous_stabDepth1 (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x)) (hHc : ∀ m x, IsClosed (H m x))
    (hl : ∀ m, LowerHC (H m)) (hu : ∀ m, UpperHC (H m)) :
    LowerSemicontinuous (stabDepth1 C H) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  cases y with
  | top =>
    have : { x | stabDepth1 C H x ≤ ⊤ } = Set.univ := by ext x; simp
    simpa [Set.preimage, this] using isClosed_univ
  | coe K =>
    simpa [Set.preimage] using isClosed_sublevel_stabDepth1 C H hC hHc hl hu K

/-- **Part 2b**: On `Ω = ⋃ k, interior (stabSet C H k)`, `C` is Hausdorff-continuous
    (both `LowerHC` and `UpperHC` at every point `x ∈ Ω`). -/
theorem continuousAt_C_on_omega (C : X → Set E) (H : ℕ → X → Set E)
    (hl : ∀ m, LowerHC (H m)) (hu : ∀ m, UpperHC (H m))
    {x : X} (hx : x ∈ ⋃ k, interior (stabSet C H k)) :
    (∀ r ∈ C x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∃ s ∈ C y, dist r s < ε) ∧
    (∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ r ∈ C y, ∃ s ∈ C x, dist r s < ε) := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  have hmem : interior (stabSet C H k) ∈ 𝓝 x := isOpen_interior.mem_nhds hk
  have heq : ∀ᶠ y in 𝓝 x, C y = H k y :=
    Filter.mem_of_superset hmem fun y hy => interior_subset hy
  have hcx : C x = H k x := interior_subset hk
  constructor
  · intro r hr ε hε
    rw [hcx] at hr
    filter_upwards [heq, hl k x r hr ε hε] with y hy ⟨s, hs, hdist⟩
    exact ⟨s, hy.symm ▸ hs, hdist⟩
  · intro ε hε
    filter_upwards [heq, hu k x ε hε] with y hy hbound
    intro r hr
    rw [hy] at hr
    obtain ⟨s, hs, hdist⟩ := hbound r hr
    exact ⟨s, hcx.symm ▸ hs, hdist⟩

/-- **Part 3 (Open-set disproof criterion)**:
    If `X` is a Baire space, `O ⊆ X` is nonempty and open, and `O ∩ (stabSet C H k)ᶜ` is dense
    in `O` for every `k`, then `{x ∈ O | ∀ k, C x ≠ H k x}` is a dense `Gδ` subset of `O`
    (hence nonempty). -/
theorem part3_dense_Gdelta_criterion [BaireSpace X] (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x)) (hHc : ∀ m x, IsClosed (H m x))
    (hl : ∀ m, LowerHC (H m)) (hu : ∀ m, UpperHC (H m))
    {O : Set X} (hO_open : IsOpen O) (hO_ne : O.Nonempty)
    (hdense : ∀ k, O ⊆ closure (O ∩ (stabSet C H k)ᶜ)) :
    let infSet := { x ∈ O | ∀ k, C x ≠ H k x }
    IsGδ infSet ∧ O ⊆ closure infSet ∧ infSet.Nonempty := by
  intro infSet
  have hinf_eq : infSet = ⋂ k : ℕ, (O ∩ (stabSet C H k)ᶜ) := by
    ext x
    simp only [infSet, stabSet, mem_setOf_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
    exact ⟨fun ⟨hxO, hall⟩ k => ⟨hxO, hall k⟩, fun h => ⟨(h 0).1, fun k => (h k).2⟩⟩
  have hU_open : ∀ k, IsOpen (O ∩ (stabSet C H k)ᶜ) := fun k =>
    hO_open.inter (isClosed_stabSet C H hC hHc hl hu k).isOpen_compl
  -- Each U_k ∪ Oᶜ is open and dense in X.
  have hV_open : ∀ k, IsOpen ((O ∩ (stabSet C H k)ᶜ) ∪ (closure O)ᶜ) := fun k =>
    (hU_open k).union isClosed_closure.isOpen_compl
  have hV_dense : ∀ k, Dense ((O ∩ (stabSet C H k)ᶜ) ∪ (closure O)ᶜ) := by
    intro k x
    by_cases hx : x ∈ closure O
    · have hsub : closure O ⊆ closure (O ∩ (stabSet C H k)ᶜ) :=
        closure_minimal (hdense k) isClosed_closure
      exact closure_mono subset_union_left (hsub hx)
    · exact subset_closure (Or.inr hx)
  have hGδ_inter : Dense (⋂ k : ℕ, ((O ∩ (stabSet C H k)ᶜ) ∪ (closure O)ᶜ)) :=
    dense_iInter_of_isOpen hV_open hV_dense
  have hO_sub : O ⊆ closure infSet := by
    intro x hxO
    rw [mem_closure_iff]
    intro W hW_open hxW
    have hWO_open : IsOpen (W ∩ O) := hW_open.inter hO_open
    have hWO_ne : (W ∩ O).Nonempty := ⟨x, hxW, hxO⟩
    obtain ⟨y, ⟨hyW, hyO⟩, hyInter⟩ := hGδ_inter.inter_open_nonempty (W ∩ O) hWO_open hWO_ne
    refine ⟨y, hyW, ?_⟩
    rw [hinf_eq, mem_iInter]
    intro k
    have hyk := mem_iInter.mp hyInter k
    rcases hyk with h1 | h2
    · exact h1
    · exact (h2 (subset_closure hyO)).elim
  have hinf_ne : infSet.Nonempty := by
    obtain ⟨x, hxO⟩ := hO_ne
    obtain ⟨y, hyO, hyInf⟩ := (mem_closure_iff.mp (hO_sub hxO)) O hO_open hxO
    exact ⟨y, hyInf⟩
  refine ⟨?_, hO_sub, hinf_ne⟩
  rw [hinf_eq]
  exact IsGδ.iInter_of_isOpen hU_open

/-! ### 3. Lower semicontinuity of `x ↦ Metric.hausdorffDist (C x) (H k x)` -/

/-- Under Hausdorff continuity of every `H m`, `x ↦ Metric.hausdorffDist (C x) (H k x)`
    is lower semicontinuous (assuming nonemptiness and boundedness of `H m x` and `C x`). -/
theorem lowerSemicontinuous_hausdorffDist_C (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x))
    (hH_ne : ∀ m x, (H m x).Nonempty)
    (hC_bdd : ∀ x, Bornology.IsBounded (C x))
    (hH_cont : ∀ m x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, Metric.hausdorffDist (H m y) (H m x) < ε)
    (k : ℕ) :
    LowerSemicontinuous (fun x => Metric.hausdorffDist (C x) (H k x)) := by
  -- Use Metric.hausdorffDist_nonneg and the representation d_H(C x, H k x) > c ↔ ∃ m, ∃ r ∈ H m x, infDist r (H k x) > c.
  intro x c hc
  by_cases hc0 : c < 0
  · exact Filter.Eventually.of_forall fun y => hc0.trans_le Metric.hausdorffDist_nonneg
  have hc_nonneg : 0 ≤ c := not_lt.mp hc0
  have hH_sub_C : ∀ m y, H m y ⊆ C y := fun m y => by
    rw [hC y]; exact (subset_iUnion (fun j => H j y) m).trans subset_closure
  have hH_bdd : ∀ m y, Bornology.IsBounded (H m y) := fun m y =>
    (hC_bdd y).subset (hH_sub_C m y)
  have hC_ne : ∀ y, (C y).Nonempty := fun y => (hH_ne k y).mono (hH_sub_C k y)
  have hex : ∃ m, ∃ r ∈ H m x, c < Metric.infDist r (H k x) := by
    by_contra hall
    push Not at hall
    have hle : Metric.hausdorffDist (C x) (H k x) ≤ c := by
      refine Metric.hausdorffDist_le_of_infDist hc_nonneg ?_ ?_
      · intro r hr
        rw [hC x] at hr
        have hcl : IsClosed { z : E | Metric.infDist z (H k x) ≤ c } :=
          isClosed_le (Metric.continuous_infDist_pt (H k x)) continuous_const
        exact closure_minimal (iUnion_subset fun m z hz => hall m z hz) hcl hr
      · intro r hr
        rw [Metric.infDist_zero_of_mem (hH_sub_C k x hr)]
        exact hc_nonneg
    linarith
  obtain ⟨m, r, hr_mem, hr_gt⟩ := hex
  set δ := (Metric.infDist r (H k x) - c) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h1 := hH_cont m x δ hδ
  have h2 := hH_cont k x δ hδ
  filter_upwards [h1, h2] with y hy_m hy_k
  have hinf_r : Metric.infDist r (H m y) < δ := by
    calc Metric.infDist r (H m y)
        ≤ Metric.hausdorffDist (H m x) (H m y) :=
          Metric.infDist_le_hausdorffDist_of_mem hr_mem
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hH_ne m x) (hH_ne m y)
              (hH_bdd m x) (hH_bdd m y))
      _ = Metric.hausdorffDist (H m y) (H m x) := Metric.hausdorffDist_comm
      _ < δ := hy_m
  obtain ⟨r', hr'_mem, hrr'⟩ := (Metric.infDist_lt_iff (hH_ne m y)).mp hinf_r
  have hinf_r' : Metric.infDist r (H k x) - 2 * δ ≤ Metric.infDist r' (H k y) := by
    rw [Metric.le_infDist (hH_ne k y)]
    intro s hs
    have hinf_s : Metric.infDist s (H k x) < δ :=
      (Metric.infDist_le_hausdorffDist_of_mem hs
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hH_ne k y) (hH_ne k x)
          (hH_bdd k y) (hH_bdd k x))).trans_lt hy_k
    obtain ⟨t, ht_mem, hst⟩ := (Metric.infDist_lt_iff (hH_ne k x)).mp hinf_s
    have hrt : Metric.infDist r (H k x) ≤ dist r t := Metric.infDist_le_dist_of_mem ht_mem
    have htri1 : dist r t ≤ dist r s + dist s t := dist_triangle r s t
    have htri2 : dist r s ≤ dist r r' + dist r' s := dist_triangle r r' s
    linarith
  have hd_ge : Metric.infDist r' (H k y) ≤ Metric.hausdorffDist (C y) (H k y) :=
    Metric.infDist_le_hausdorffDist_of_mem (hH_sub_C m y hr'_mem)
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hC_ne y) (hH_ne k y)
        (hC_bdd y) (hH_bdd k y))
  dsimp [δ] at hinf_r'
  linarith

end AbstractBaire

/-! ### 3b. Euclidean metric on the rate plane `ℝ × ℝ` and Euclidean Hausdorff distance -/

/-- The rate plane `ℝ × ℝ` equipped with the Euclidean distance `euclidDist`. -/
structure EuclidRatePlane where
  val : ℝ × ℝ

/-- Canonical bijection from `ℝ × ℝ` to `EuclidRatePlane`. -/
def toEuclidRate (p : ℝ × ℝ) : EuclidRatePlane := ⟨p⟩

theorem euclidDist_self (r : ℝ × ℝ) : euclidDist r r = 0 := by
  simp [euclidDist]

theorem euclidDist_triangle (r s t : ℝ × ℝ) :
    euclidDist r t ≤ euclidDist r s + euclidDist s t := by
  unfold euclidDist
  set a₁ := r.1 - s.1
  set a₂ := r.2 - s.2
  set b₁ := s.1 - t.1
  set b₂ := s.2 - t.2
  have h1 : r.1 - t.1 = a₁ + b₁ := by dsimp [a₁, b₁]; ring
  have h2 : r.2 - t.2 = a₂ + b₂ := by dsimp [a₂, b₂]; ring
  rw [h1, h2]
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    by_cases hneg : a₁ * b₁ + a₂ * b₂ ≤ 0
    · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hpos : 0 ≤ a₁ * b₁ + a₂ * b₂ := le_of_not_ge hneg
      rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
  have hsq : (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by
    have ha : Real.sqrt (a₁ ^ 2 + a₂ ^ 2) ^ 2 = a₁ ^ 2 + a₂ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hb : Real.sqrt (b₁ ^ 2 + b₂ ^ 2) ^ 2 = b₁ ^ 2 + b₂ ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  calc Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem eq_of_euclidDist_eq_zero {r s : ℝ × ℝ} (h : euclidDist r s = 0) : r = s := by
  unfold euclidDist at h
  have hsq : (r.1 - s.1) ^ 2 + (r.2 - s.2) ^ 2 = 0 := by
    have := congr_arg (fun x => x ^ 2) h
    rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    exact this
  have h1 : r.1 - s.1 = 0 := by nlinarith [sq_nonneg (r.1 - s.1), sq_nonneg (r.2 - s.2)]
  have h2 : r.2 - s.2 = 0 := by nlinarith [sq_nonneg (r.1 - s.1), sq_nonneg (r.2 - s.2)]
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

noncomputable instance instMetricSpaceEuclidRatePlane : MetricSpace EuclidRatePlane where
  dist r s := euclidDist r.val s.val
  dist_self r := euclidDist_self r.val
  dist_comm r s := euclidDist_comm r.val s.val
  dist_triangle r s t := euclidDist_triangle r.val s.val t.val
  eq_of_dist_eq_zero {r s} h := by
    cases r; cases s; congr 1; exact eq_of_euclidDist_eq_zero h

theorem dist_toEuclidRate (r s : ℝ × ℝ) :
    dist (toEuclidRate r) (toEuclidRate s) = euclidDist r s := rfl

theorem prod_dist_le_euclidDist (r s : ℝ × ℝ) : dist r s ≤ euclidDist r s := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold euclidDist
  rw [max_le_iff]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (r.2 - s.2)])
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (r.1 - s.1)])

theorem euclidDist_le_sqrt2_mul_prod_dist (r s : ℝ × ℝ) :
    euclidDist r s ≤ Real.sqrt 2 * dist r s := by
  refine euclidDist_le_of_coord_le dist_nonneg ?_ ?_
  · rw [← Real.dist_eq]; exact le_max_left _ _
  · rw [← Real.dist_eq]; exact le_max_right _ _

/-- Homeomorphism between `(ℝ × ℝ, ℓ_∞)` and `(EuclidRatePlane, ℓ_2)`. -/
noncomputable def toEuclidRateHomeomorph : (ℝ × ℝ) ≃ₜ EuclidRatePlane where
  toFun := toEuclidRate
  invFun := EuclidRatePlane.val
  left_inv := fun _ => rfl
  right_inv := fun ⟨_⟩ => rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro r ε hε
    refine ⟨ε / Real.sqrt 2, div_pos hε (Real.sqrt_pos.mpr two_pos), fun s hs => ?_⟩
    rw [dist_toEuclidRate]
    calc euclidDist s r ≤ Real.sqrt 2 * dist s r := euclidDist_le_sqrt2_mul_prod_dist s r
      _ < Real.sqrt 2 * (ε / Real.sqrt 2) :=
        mul_lt_mul_of_pos_left hs (Real.sqrt_pos.mpr two_pos)
      _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr two_pos).ne'
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro r ε hε
    exact ⟨ε, hε, fun s hs => (prod_dist_le_euclidDist s.val r.val).trans_lt hs⟩

/-- Euclidean Hausdorff distance `d_H(A, B)` on subsets of the rate plane `ℝ × ℝ`,
    computed with respect to the Euclidean norm `‖·‖_2` (`euclidDist`). -/
noncomputable def euclidHausdorffDist (A B : Set (ℝ × ℝ)) : ℝ :=
  Metric.hausdorffDist (toEuclidRate '' A) (toEuclidRate '' B)

/-! ### 4. Concrete instantiation on `(InterferenceChannel X₁ X₂ Y₁ Y₂, icTvDist)` -/

section ConcreteBaire

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂]

/-- 0-indexed family `H_m(W) := hanKobayashiKLetterRegion (m + 1) W` (shifting `m ↦ m + 1`
    so `m = 0` corresponds to `k = 1`, avoiding `k = 0`). -/
def hkHierarchy (m : ℕ) (W : InterferenceChannel X₁ X₂ Y₁ Y₂) : Set (ℝ × ℝ) :=
  hanKobayashiKLetterRegion (m + 1) W

theorem isClosed_hkHierarchy (m : ℕ) (W : InterferenceChannel X₁ X₂ Y₁ Y₂) :
    IsClosed (hkHierarchy m W) :=
  isClosed_closure

theorem nonempty_hkHierarchy (m : ℕ) (W : InterferenceChannel X₁ X₂ Y₁ Y₂) :
    (hkHierarchy m W).Nonempty :=
  ⟨(0, 0),
    InfoTheory.Known.Certificates.DmInterferenceChannelCapacity.zero_mem_hanKobayashiKLetterRegion
      (m + 1) W⟩

theorem isBounded_hkHierarchy_closure (W : InterferenceChannel X₁ X₂ Y₁ Y₂) :
    Bornology.IsBounded (closure (⋃ m : ℕ, hkHierarchy m W)) := by
  have hsub : closure (⋃ m : ℕ, hkHierarchy m W) ⊆
      Icc 0 (log2 (Fintype.card Y₁)) ×ˢ Icc 0 (log2 (Fintype.card Y₂)) :=
    closure_minimal
      (iUnion_subset fun m =>
        InfoTheory.Known.Certificates.DmInterferenceChannelCapacity.hanKobayashiKLetterRegion_subset_box
          (Nat.succ_pos m) W)
      (isClosed_Icc.prod isClosed_Icc)
  exact (Metric.isBounded_Icc _ _ |>.prod (Metric.isBounded_Icc _ _)).subset hsub

/-- `hkModulus M k τ → 0` as `τ → 0⁺`. -/
theorem hkModulus_tendsto_zero (M k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun τ : ℝ => Real.sqrt 2 * hkModulus M k τ) (𝓝[≥] 0) (𝓝 0) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hbin_cont : ContinuousAt binaryEntropy 0 := by
    have h1 : Continuous (fun x : ℝ => -(x * Real.log x) / Real.log 2) :=
      ((Real.continuous_mul_log).neg).div_const _
    have hneg_cont : Continuous negPLogP := by
      have heq : negPLogP = fun x => if x ≤ 0 then 0 else -(x * Real.log x) / Real.log 2 := by
        funext x; unfold negPLogP log2; split_ifs <;> ring
      rw [heq]
      refine continuous_iff_continuousAt.mpr fun x => ?_
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact continuousAt_const.congr
          (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => (if_pos (le_of_lt hy)).symm)
      · rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp h1.continuousAt) ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        by_cases hy0 : y ≤ 0
        · simp [hy0, hε]
        · simp only [hy0, ↓reduceIte, show (0 : ℝ) ≤ 0 from le_rfl]
          simpa using hball hy
      · exact h1.continuousAt.congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (if_neg (not_le.mpr hy)).symm)
    exact (hneg_cont.add (hneg_cont.comp (continuous_const.sub continuous_id))).continuousAt
  have h0 : Real.sqrt 2 * hkModulus M k 0 = 0 := by
    unfold hkModulus binaryEntropy negPLogP log2
    simp
  have hcont : ContinuousAt (fun τ : ℝ => Real.sqrt 2 * hkModulus M k τ) 0 := by
    unfold hkModulus
    have h1 : ContinuousAt (fun τ : ℝ => 6 * (k : ℝ) * τ * log2 (M : ℝ)) 0 :=
      (((continuous_const.mul continuous_id).mul continuous_const)).continuousAt
    have h2 : ContinuousAt (fun τ : ℝ => 6 * binaryEntropy ((k : ℝ) * τ) / (k : ℝ)) 0 := by
      have hmul : ContinuousAt (fun τ : ℝ => (k : ℝ) * τ) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      have hbin0 : ContinuousAt binaryEntropy ((k : ℝ) * (0 : ℝ)) := by simpa using hbin_cont
      have hcomp : ContinuousAt (fun τ : ℝ => binaryEntropy ((k : ℝ) * τ)) 0 :=
        hbin0.comp hmul
      exact (continuousAt_const.mul hcomp).div_const (k : ℝ)
    exact continuousAt_const.mul (h1.add h2)
  have ht : Tendsto (fun τ : ℝ => Real.sqrt 2 * hkModulus M k τ) (𝓝 0) (𝓝 0) := by
    simpa [h0] using hcont.tendsto
  exact ht.mono_left nhdsWithin_le_nhds

/-- Concrete Hausdorff continuity of `hkHierarchy m` in `ℝ × ℝ`. -/
theorem hausdorffDist_hkHierarchy_tendsto (m : ℕ) (W : InterferenceChannel X₁ X₂ Y₁ Y₂) :
    ∀ ε > 0, ∀ᶠ W' in 𝓝 W, Metric.hausdorffDist (hkHierarchy m W') (hkHierarchy m W) < ε := by
  intro ε hε
  let M := max (Fintype.card Y₁) (Fintype.card Y₂)
  have htend := hkModulus_tendsto_zero M (m + 1) (Nat.succ_pos m)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htend (ε / 2) (half_pos hε)
  set δ := min δ₁ (1 / (2 * ((m + 1 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun W' hW' => ?_⟩
  have hτ_le : ((m + 1 : ℕ) : ℝ) * icTvDist W W' ≤ 1 / 2 := by
    have h1 : icTvDist W W' < 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
      have : dist W' W < δ := hW'
      rw [dist_comm] at this
      exact this.trans_le (min_le_right _ _)
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h2 := mul_lt_mul_of_pos_left h1 hm_pos
    have hsimp : ((m + 1 : ℕ) : ℝ) * (1 / (2 * ((m + 1 : ℕ) : ℝ))) = 1 / 2 := by
      field_simp [hm_pos.ne']
    linarith
  have hmod_lt : Real.sqrt 2 * hkModulus M (m + 1) (icTvDist W W') < ε / 2 := by
    have h0 : icTvDist W W' ∈ Ici (0 : ℝ) := icTvDist_nonneg W W'
    have hd : dist (icTvDist W W') 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (icTvDist_nonneg W W')]
      have : dist W' W < δ := hW'
      rw [dist_comm] at this
      exact this.trans_le (min_le_left _ _)
    have hres := hδ₁ h0 hd
    rw [Real.dist_eq, sub_zero] at hres
    exact (le_abs_self _).trans_lt hres
  have hmod_nonneg : 0 ≤ Real.sqrt 2 * hkModulus M (m + 1) (icTvDist W W') := by
    have h := thm_hausdorff_cont W W' (Nat.succ_pos m) hτ_le
    obtain ⟨s, _, hs⟩ := h.1 (0, 0) (nonempty_hkHierarchy m W |>.choose_spec |> fun _ =>
      InfoTheory.Known.Certificates.DmInterferenceChannelCapacity.zero_mem_hanKobayashiKLetterRegion
        (m + 1) W)
    exact (euclidDist_nonneg _ _).trans hs
  have hcont := thm_hausdorff_cont W W' (Nat.succ_pos m) hτ_le
  have hle_prod : ∀ r s : ℝ × ℝ, dist r s ≤ euclidDist r s := fun r s => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    unfold euclidDist
    rw [max_le_iff]
    constructor
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (r.2 - s.2)])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (r.1 - s.1)])
  have hdH_le : Metric.hausdorffDist (hkHierarchy m W') (hkHierarchy m W) ≤
      Real.sqrt 2 * hkModulus M (m + 1) (icTvDist W W') := by
    refine Metric.hausdorffDist_le_of_infDist hmod_nonneg (fun r hr => ?_) (fun r hr => ?_)
    · obtain ⟨s, hs, hdist⟩ := hcont.2 r hr
      exact (Metric.infDist_le_dist_of_mem hs).trans ((hle_prod r s).trans hdist)
    · obtain ⟨s, hs, hdist⟩ := hcont.1 r hr
      exact (Metric.infDist_le_dist_of_mem hs).trans ((hle_prod r s).trans hdist)
  linarith

theorem lowerHC_hkHierarchy (m : ℕ) : LowerHC (hkHierarchy (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) m) := by
  intro W r hr ε hε
  filter_upwards [hausdorffDist_hkHierarchy_tendsto m W ε hε] with W' hW'
  have hinf : Metric.infDist r (hkHierarchy m W') < ε := by
    have hbdd1 : Bornology.IsBounded (hkHierarchy m W) :=
      (isBounded_hkHierarchy_closure W).subset
        ((subset_iUnion (fun j => hkHierarchy j W) m).trans subset_closure)
    have hbdd2 : Bornology.IsBounded (hkHierarchy m W') :=
      (isBounded_hkHierarchy_closure W').subset
        ((subset_iUnion (fun j => hkHierarchy j W') m).trans subset_closure)
    calc Metric.infDist r (hkHierarchy m W')
        ≤ Metric.hausdorffDist (hkHierarchy m W) (hkHierarchy m W') :=
          Metric.infDist_le_hausdorffDist_of_mem hr
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
              (nonempty_hkHierarchy m W) (nonempty_hkHierarchy m W') hbdd1 hbdd2)
      _ = Metric.hausdorffDist (hkHierarchy m W') (hkHierarchy m W) := Metric.hausdorffDist_comm
      _ < ε := hW'
  exact (Metric.infDist_lt_iff (nonempty_hkHierarchy m W')).mp hinf

theorem upperHC_hkHierarchy (m : ℕ) : UpperHC (hkHierarchy (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) m) := by
  intro W ε hε
  filter_upwards [hausdorffDist_hkHierarchy_tendsto m W ε hε] with W' hW'
  intro r hr
  have hbdd1 : Bornology.IsBounded (hkHierarchy m W') :=
    (isBounded_hkHierarchy_closure W').subset
      ((subset_iUnion (fun j => hkHierarchy j W') m).trans subset_closure)
  have hbdd2 : Bornology.IsBounded (hkHierarchy m W) :=
    (isBounded_hkHierarchy_closure W).subset
      ((subset_iUnion (fun j => hkHierarchy j W) m).trans subset_closure)
  have hinf : Metric.infDist r (hkHierarchy m W) < ε :=
    (Metric.infDist_le_hausdorffDist_of_mem hr
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_hkHierarchy m W') (nonempty_hkHierarchy m W) hbdd1 hbdd2)).trans_lt hW'
  exact (Metric.infDist_lt_iff (nonempty_hkHierarchy m W)).mp hinf

/-- Concrete **Euclidean** Hausdorff continuity of `hkHierarchy m` on `ℝ × ℝ`. -/
theorem euclidHausdorffDist_hkHierarchy_tendsto (m : ℕ) (W : InterferenceChannel X₁ X₂ Y₁ Y₂) :
    ∀ ε > 0, ∀ᶠ W' in 𝓝 W, euclidHausdorffDist (hkHierarchy m W') (hkHierarchy m W) < ε := by
  intro ε hε
  let M := max (Fintype.card Y₁) (Fintype.card Y₂)
  have htend := hkModulus_tendsto_zero M (m + 1) (Nat.succ_pos m)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htend (ε / 2) (half_pos hε)
  set δ := min δ₁ (1 / (2 * ((m + 1 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun W' hW' => ?_⟩
  have hτ_le : ((m + 1 : ℕ) : ℝ) * icTvDist W W' ≤ 1 / 2 := by
    have h1 : icTvDist W W' < 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
      have : dist W' W < δ := hW'
      rw [dist_comm] at this
      exact this.trans_le (min_le_right _ _)
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h2 := mul_lt_mul_of_pos_left h1 hm_pos
    have hsimp : ((m + 1 : ℕ) : ℝ) * (1 / (2 * ((m + 1 : ℕ) : ℝ))) = 1 / 2 := by
      field_simp [hm_pos.ne']
    linarith
  have hmod_lt : Real.sqrt 2 * hkModulus M (m + 1) (icTvDist W W') < ε / 2 := by
    have h0 : icTvDist W W' ∈ Ici (0 : ℝ) := icTvDist_nonneg W W'
    have hd : dist (icTvDist W W') 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (icTvDist_nonneg W W')]
      have : dist W' W < δ := hW'
      rw [dist_comm] at this
      exact this.trans_le (min_le_left _ _)
    have hres := hδ₁ h0 hd
    rw [Real.dist_eq, sub_zero] at hres
    exact (le_abs_self _).trans_lt hres
  have hcont := thm_hausdorff_cont W W' (Nat.succ_pos m) hτ_le
  have hmod_nonneg : 0 ≤ Real.sqrt 2 * hkModulus M (m + 1) (icTvDist W W') := by
    obtain ⟨s, _, hs⟩ := hcont.1 (0, 0)
      (InfoTheory.Known.Certificates.DmInterferenceChannelCapacity.zero_mem_hanKobayashiKLetterRegion
        (m + 1) W)
    exact (euclidDist_nonneg _ _).trans hs
  have hdH_le : euclidHausdorffDist (hkHierarchy m W') (hkHierarchy m W) ≤
      Real.sqrt 2 * hkModulus M (m + 1) (icTvDist W W') := by
    unfold euclidHausdorffDist
    refine Metric.hausdorffDist_le_of_infDist hmod_nonneg (fun r hr => ?_) (fun r hr => ?_)
    · rcases hr with ⟨r₀, hr₀, rfl⟩
      obtain ⟨s₀, hs₀, hdist⟩ := hcont.2 r₀ hr₀
      exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem toEuclidRate hs₀)).trans hdist
    · rcases hr with ⟨r₀, hr₀, rfl⟩
      obtain ⟨s₀, hs₀, hdist⟩ := hcont.1 r₀ hr₀
      exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem toEuclidRate hs₀)).trans hdist
  linarith

/-- **Theorem 3 (`thm:baire-localization`)** on the concrete channel polytope
    `(InterferenceChannel X₁ X₂ Y₁ Y₂, icTvDist)` for any capacity-region map `C`
    satisfying the multi-letter exhaustion `C(W) = closure (⋃ m ≥ 1, H_m(W))` (eq. (2)),
    with Euclidean Hausdorff distance `euclidHausdorffDist` matching Section 2. -/
theorem thm_baire_localization
    (C : InterferenceChannel X₁ X₂ Y₁ Y₂ → Set (ℝ × ℝ))
    (hC : ∀ W, C W = closure (⋃ m : ℕ, hkHierarchy m W)) :
    -- Part 1: Closedness of F_k, openness of F_kᶜ, lsc of k(W) and Euclidean d_H(C(W), H_k(W)).
    (∀ k : ℕ, stabSet C hkHierarchy k = ⋂ m : ℕ, { W | hkHierarchy m W ⊆ hkHierarchy k W }) ∧
    (∀ k : ℕ, IsClosed (stabSet C hkHierarchy k)) ∧
    (∀ k : ℕ, IsOpen { W | C W ≠ hkHierarchy k W }) ∧
    LowerSemicontinuous (stabDepth1 C hkHierarchy) ∧
    (∀ k : ℕ, LowerSemicontinuous (fun W => euclidHausdorffDist (C W) (hkHierarchy k W))) ∧
    -- Part 2: Baire localization and Euclidean Hausdorff continuity of C on Ω = ⋃ k, int(F_k).
    ((∀ W, ∃ k : ℕ, C W = hkHierarchy k W) →
      IsOpen (⋃ k : ℕ, interior (stabSet C hkHierarchy k)) ∧
      Dense (⋃ k : ℕ, interior (stabSet C hkHierarchy k))) ∧
    (∀ W ∈ ⋃ k : ℕ, interior (stabSet C hkHierarchy k),
      ∀ ε > 0, ∀ᶠ W' in 𝓝 W, euclidHausdorffDist (C W') (C W) < ε) ∧
    -- Part 3: Open-set dense-Gδ disproof criterion.
    (∀ O : Set (InterferenceChannel X₁ X₂ Y₁ Y₂), IsOpen O → O.Nonempty →
      (∀ k : ℕ, O ⊆ closure (O ∩ (stabSet C hkHierarchy k)ᶜ)) →
      let infSet := { W ∈ O | ∀ k : ℕ, C W ≠ hkHierarchy k W }
      IsGδ infSet ∧ O ⊆ closure infSet ∧ infSet.Nonempty) := by
  have hclosed : ∀ m W, IsClosed (hkHierarchy (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) m W) :=
    isClosed_hkHierarchy
  have hl : ∀ m, LowerHC (hkHierarchy (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) m) :=
    lowerHC_hkHierarchy
  have hu : ∀ m, UpperHC (hkHierarchy (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) m) :=
    upperHC_hkHierarchy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => stabSet_eq_iInter C hkHierarchy hC hclosed k
  · exact fun k => isClosed_stabSet C hkHierarchy hC hclosed hl hu k
  · intro k
    have hEq : { W | C W ≠ hkHierarchy k W } = (stabSet C hkHierarchy k)ᶜ := by
      ext W; simp [stabSet]
    rw [hEq]
    exact (isClosed_stabSet C hkHierarchy hC hclosed hl hu k).isOpen_compl
  · exact lowerSemicontinuous_stabDepth1 C hkHierarchy hC hclosed hl hu
  · intro k
    let CE : InterferenceChannel X₁ X₂ Y₁ Y₂ → Set EuclidRatePlane :=
      fun W => toEuclidRate '' C W
    let HE : ℕ → InterferenceChannel X₁ X₂ Y₁ Y₂ → Set EuclidRatePlane :=
      fun m W => toEuclidRate '' hkHierarchy m W
    have hCE : ∀ W, CE W = closure (⋃ m : ℕ, HE m W) := fun W => by
      dsimp only [CE, HE]
      rw [hC W, ← image_iUnion]
      exact toEuclidRateHomeomorph.image_closure _
    have hHE_ne : ∀ m W, (HE m W).Nonempty := fun m W =>
      (nonempty_hkHierarchy m W).image toEuclidRate
    have hCE_bdd : ∀ W, Bornology.IsBounded (CE W) := fun W => by
      have hbdd : Bornology.IsBounded (C W) := by
        rw [hC W]; exact isBounded_hkHierarchy_closure W
      rw [Metric.isBounded_iff] at hbdd ⊢
      obtain ⟨R, hR⟩ := hbdd
      refine ⟨Real.sqrt 2 * R, ?_⟩
      rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
      rw [dist_toEuclidRate]
      exact (euclidDist_le_sqrt2_mul_prod_dist r s).trans
        (mul_le_mul_of_nonneg_left (hR hr hs) (Real.sqrt_nonneg 2))
    exact lowerSemicontinuous_hausdorffDist_C CE HE hCE hHE_ne hCE_bdd
      euclidHausdorffDist_hkHierarchy_tendsto k
  · intro hstab
    exact ⟨isOpen_iUnion fun _ => isOpen_interior,
      dense_iUnion_interior_stabSet C hkHierarchy hC hclosed hl hu hstab⟩
  · intro W hW ε hε
    obtain ⟨k, hk⟩ := mem_iUnion.mp hW
    have hmem : interior (stabSet C hkHierarchy k) ∈ 𝓝 W := isOpen_interior.mem_nhds hk
    have heq : ∀ᶠ W' in 𝓝 W, C W' = hkHierarchy k W' :=
      Filter.mem_of_superset hmem fun W' hW' => interior_subset hW'
    have hcw : C W = hkHierarchy k W := interior_subset hk
    filter_upwards [heq, euclidHausdorffDist_hkHierarchy_tendsto k W ε hε] with W' hW' hdist
    rwa [hW', hcw]
  · intro O hO_open hO_ne hdense
    exact part3_dense_Gdelta_criterion C hkHierarchy hC hclosed hl hu hO_open hO_ne hdense

end ConcreteBaire

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
