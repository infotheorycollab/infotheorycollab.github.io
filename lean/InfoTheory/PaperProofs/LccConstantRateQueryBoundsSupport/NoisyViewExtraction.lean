import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Preliminaries
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.PivotalRusso
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.FortuinKasteleyn
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Shared Noisy-Input Extraction, Information-Set Basis, and Adaptive Leaf Decomposition

Reusable end-to-end infrastructure shared by:
- Theorem 2 (`VariationalEndToEnd.lean`)
- Theorem 3 (`IdealPortEndToEnd.lean`)
- Corollary 1 (`PathwidthEndToEnd.lean`)

Provides:
1. `exists_generator_with_info_set`: systematic generator columns `g` and information set `I`
   for any binary linear code `C ≤ (Fin n → ZMod 2)` with `g (I j) = Pi.single j 1`.
2. `NonadaptiveCorrector.toAdaptive`: canonical conversion of a nonadaptive `q`-query corrector
   to an adaptive `q`-query corrector.
3. `rate_le_one_sub_binaryEntropy_of_family`: asymptotic Hamming bound `R ≤ 1 - h₂(δ)`.
4. `errProb`, `errProb_tail_le`: noisy-input error distribution (`Bern(1/2)` on `H`,
   `Bern(α)` off `H`) with Hoeffding tail `≤ exp(-(δ - α)² n / 2)`.
5. `AdaptiveTree.feasibleLeaves` and `leaf_signed_corr_eq`: exact partition of `𝔽₂^n` into
   feasible decision-tree leaves and factorization of leafwise correlation via `posteriorBias`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical
open InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

/-! ### 1. Information-Set Generator Matrix Representation -/

/-- Every binary linear code `C ≤ (Fin n → ZMod 2)` of dimension `k = finrank C` admits
generator columns `g : Fin n → (Fin k → ZMod 2)` and an information set `I : Fin k ↪ Fin n`
such that `g (I j) = Pi.single j 1` and `encodeCol g` is a bijection onto `C`. -/
theorem exists_generator_with_info_set {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    let k := Module.finrank (ZMod 2) C
    ∃ (g : Fin n → (Fin k → ZMod 2)) (I : Fin k ↪ Fin n),
      (∀ j : Fin k, g (I j) = Pi.single j 1) ∧
      (∀ x : Fin k → ZMod 2, encodeCol g x ∈ C) ∧
      (∀ c ∈ C, ∃! x : Fin k → ZMod 2, encodeCol g x = c) := by
  intro k
  -- Coordinate evaluation functionals on C
  let ev : Fin n → Module.Dual (ZMod 2) C := fun i =>
    { toFun := fun c => c.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Span of {ev i | i : Fin n} is all of Dual (ZMod 2) C
  have hspan : Submodule.span (ZMod 2) (Set.range ev) = ⊤ := by
    -- The map Dual (Fin n → ZMod 2) → Dual C induced by C.subtype is surjective
    -- because C.subtype is injective, and Dual (Fin n → ZMod 2) is spanned by coordinate evals.
    have hfin_dual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) C) = k :=
      Subspace.dual_finrank_eq
    -- Equivalent: the linear map C → (Fin n → ZMod 2) is injective, so its dual is surjective
    have hsurj : Function.Surjective (LinearMap.dualMap C.subtype) :=
      LinearMap.dualMap_surjective_iff.mpr C.subtype_injective
    rw [eq_top_iff]
    intro φ _
    obtain ⟨ψ, rfl⟩ := hsurj φ
    -- Express ψ as linear combination of coordinate functionals on Fin n → ZMod 2
    have hψ : LinearMap.dualMap C.subtype ψ = ∑ i : Fin n, ψ (Pi.single i 1) • ev i := by
      ext c
      simp only [LinearMap.dualMap_apply, Submodule.coe_subtype, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.coe_mk, AddHom.coe_mk]
      have hc : c.1 = ∑ i : Fin n, c.1 i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hc]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hψ]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Extract a basis of Dual (ZMod 2) C from Set.range ev
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod 2) (Set.range ev)
  rw [hspan] at hs_span
  -- s is finite and has cardinality k
  have hfin_s : Finite s := Set.Finite.subset (Set.finite_range ev) hs_sub
  letI : Fintype s := Fintype.ofFinite s
  let bDual : Module.Basis s (ZMod 2) (Module.Dual (ZMod 2) C) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
  have hcard_s : Fintype.card s = k := by
    rw [← Module.finrank_eq_card_basis bDual, Subspace.dual_finrank_eq]
  let e_sk : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  -- Choose preimage index I : Fin k → Fin n with ev (I j) = (e_sk j).1
  have hmem_range : ∀ j : Fin k, (e_sk j).1 ∈ Set.range ev := fun j => hs_sub (e_sk j).2
  let Ifun : Fin k → Fin n := fun j => (hmem_range j).choose
  have hI_spec : ∀ j : Fin k, ev (Ifun j) = (e_sk j).1 := fun j => (hmem_range j).choose_spec
  have hI_inj : Function.Injective Ifun := by
    intro j₁ j₂ h
    have h1 : (e_sk j₁).1 = (e_sk j₂).1 := by rw [← hI_spec j₁, ← hI_spec j₂, h]
    exact e_sk.injective (Subtype.ext h1)
  let I : Fin k ↪ Fin n := ⟨Ifun, hI_inj⟩
  -- Define coordinate restriction Φ : C →ₗ[ZMod 2] (Fin k → ZMod 2)
  let Φ : C →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun c j => c.1 (I j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Φ is injective: if c.1 (I j) = 0 for all j, then every functional in Dual C vanishes on c
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hzero_basis : ∀ x : s, x.1 c = 0 := by
      intro x
      have hx := congrFun hc (e_sk.symm x)
      have hspec := hI_spec (e_sk.symm x)
      simp only [Equiv.apply_symm_apply] at hspec
      change ev (Ifun (e_sk.symm x)) c = 0 at hx
      rwa [hspec] at hx
    have hzero_all : ∀ φ : Module.Dual (ZMod 2) C, φ c = 0 := by
      intro φ
      have hrepr := bDual.sum_repr φ
      rw [← hrepr, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun x _ => by
        simp [LinearMap.smul_apply, bDual, hzero_basis x]
    ext i
    exact hzero_all (ev i)
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hΦ_inj⟩
    simp [k]
  let eC : C ≃ₗ[ZMod 2] (Fin k → ZMod 2) := LinearEquiv.ofBijective Φ hΦ_bij
  -- Define generator columns g i j = (eC.symm (Pi.single j 1)).1 i
  let g : Fin n → (Fin k → ZMod 2) := fun i j => (eC.symm (Pi.single j 1)).1 i
  have henc_eq : ∀ x : Fin k → ZMod 2, encodeCol g x = (eC.symm x).1 := by
    intro x
    ext i
    have hx : x = ∑ j : Fin k, x j • Pi.single j (1 : ZMod 2) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [encodeCol, Submodule.coe_sum, Finset.sum_apply, map_smul,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul, g]
  refine ⟨g, I, ?_, ?_, ?_⟩
  · intro j
    ext r
    have h1 : (eC.symm (Pi.single r 1)).1 (I j) = (Pi.single r (1 : ZMod 2) : Fin k → ZMod 2) j := by
      change Φ (eC.symm (Pi.single r 1)) j = _
      change eC (eC.symm (Pi.single r 1)) j = _
      simp
    simp only [g, h1, Pi.single_apply]
    by_cases h : j = r <;> simp [h, eq_comm]
  · intro x
    rw [henc_eq x]
    exact (eC.symm x).2
  · intro c hc
    refine ⟨eC ⟨c, hc⟩, ?_, ?_⟩
    · dsimp only; rw [henc_eq]; simp
    · intro x hx
      rw [henc_eq] at hx
      have hsub : eC.symm x = ⟨c, hc⟩ := Subtype.ext hx
      rw [← hsub]; simp

/-! ### 2. Nonadaptive-to-Adaptive Corrector Conversion & Asymptotic Hamming Bound -/

/-- Build a complete decision tree of depth `q` querying `qs 0, …, qs (q - 1)` and evaluating `f`. -/
def nonadaptiveTree {n : ℕ} :
    ∀ (q : ℕ), (Fin q → Fin n) → ((Fin q → ZMod 2) → ZMod 2) → AdaptiveTree n
  | 0, _, f => .leaf (f Fin.elim0)
  | q + 1, qs, f =>
      .branch (qs 0)
        (nonadaptiveTree q (fun j => qs j.succ) (fun v => f (Fin.cons 0 v)))
        (nonadaptiveTree q (fun j => qs j.succ) (fun v => f (Fin.cons 1 v)))

lemma nonadaptiveTree_depth {n : ℕ} :
    ∀ (q : ℕ) (qs : Fin q → Fin n) (f : (Fin q → ZMod 2) → ZMod 2),
      (nonadaptiveTree q qs f).depth = q
  | 0, _, _ => rfl
  | q + 1, qs, f => by
      simp [nonadaptiveTree, AdaptiveTree.depth, nonadaptiveTree_depth q]
      omega

lemma nonadaptiveTree_eval {n : ℕ} :
    ∀ (q : ℕ) (qs : Fin q → Fin n) (f : (Fin q → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2),
      (nonadaptiveTree q qs f).eval y = f (fun j => y (qs j))
  | 0, _, f, _ => by
      simp only [nonadaptiveTree, AdaptiveTree.eval]
      congr 1; ext j; exact Fin.elim0 j
  | q + 1, qs, f, y => by
      simp only [nonadaptiveTree, AdaptiveTree.eval]
      split_ifs with h0
      · rw [nonadaptiveTree_eval q]
        congr 1; ext j; refine Fin.cases ?_ ?_ j <;> simp [h0]
      · have h1 : y (qs 0) = 1 := zmod2_eq_one_of_ne_zero h0
        rw [nonadaptiveTree_eval q]
        congr 1; ext j; refine Fin.cases ?_ ?_ j <;> simp [h1]

/-- Canonical conversion of a nonadaptive corrector to an adaptive corrector of the same query bound. -/
def NonadaptiveCorrector.toAdaptive {n q : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {δ ε : ℝ} (dec : NonadaptiveCorrector C q δ ε) : AdaptiveCorrector C q δ ε where
  Ω := dec.Ω
  instFintype := dec.instFintype
  μ := dec.μ
  tree := fun i ω => nonadaptiveTree q (dec.queries i ω) (dec.eval i ω)
  depth_le := fun i ω => le_of_eq (nonadaptiveTree_depth q _ _)
  correct := fun c hc y hdist i => by
    have h := dec.correct c hc y hdist i
    simp_rw [nonadaptiveTree_eval]
    exact h

/-- Along any infinite family of binary linear `[n_m, k_m]` codes with `k_m ≥ R n_m` admitting
adaptive `(δ, ε)`-local correctors (`δ ∈ [0, 1/2]`, `ε > 0`), the asymptotic Hamming bound
`R ≤ 1 - h₂(δ)` holds. -/
theorem rate_le_one_sub_binaryEntropy_of_family {R δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε)
    (n q : ℕ → ℕ)
    (hn_inf : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (C : ∀ m, Submodule (ZMod 2) (Fin (n m) → ZMod 2))
    (hk_rate : ∀ m, R * (n m : ℝ) ≤ (Module.finrank (ZMod 2) (C m) : ℝ))
    (dec : ∀ m, AdaptiveCorrector (C m) (q m) δ ε) :
    R ≤ 1 - InfoTheory.binaryEntropy δ := by
  by_contra hlt
  push Not at hlt
  set gap := R - (1 - InfoTheory.binaryEntropy δ)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  -- (2 * log(n+1)/log 2 + 2) / n → 0 as n → ∞
  have h_err_tendsto : Filter.Tendsto
      (fun m => (2 * (Real.log ((n m : ℝ) + 1) / Real.log 2) + 2) / (n m : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log (x + 1) / x) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Filter.Tendsto (fun x : ℝ => (Real.log (x + 1) / (x + 1)) * ((x + 1) / x))
          Filter.atTop (nhds (0 * 1)) := by
        refine Filter.Tendsto.mul (h1.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)) ?_
        have hinv : Filter.Tendsto (fun x : ℝ => 1 + 1 / x) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        rw [add_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      rw [zero_mul] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [(by linarith : x + 1 ≠ 0), hx.ne']
    have hcomp := hlog_div.comp hn_inf
    have h2 : Filter.Tendsto (fun m => 2 / (n m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hn_inf
    have hsum : Filter.Tendsto (fun m => (2 / Real.log 2) * (Real.log ((n m : ℝ) + 1) / (n m : ℝ)) +
        2 / (n m : ℝ)) Filter.atTop (nhds ((2 / Real.log 2) * 0 + 0)) :=
      (tendsto_const_nhds.mul hcomp).add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hn_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with m hm
    field_simp [(by linarith : (n m : ℝ) ≠ 0), log_two_pos.ne']
  have hev_small := h_err_tendsto.eventually (Iio_mem_nhds hgap)
  have hev_n1 := hn_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨m, hm_small, hm_n1⟩ := (hev_small.and hev_n1).exists
  have hn1 : 1 ≤ n m := by exact_mod_cast hm_n1
  have hrate := adaptive_lcc_hamming_rate hn1 hδ0 hδ1 hε (dec m)
  have hR_le : R ≤ (Module.finrank (ZMod 2) (C m) : ℝ) / (n m : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    exact hk_rate m
  linarith

/-! ### 3. Noisy-Input Error Distribution & Hoeffding Tail -/

/-- Independent error distribution: uniform `Bern(1/2)` on `H` and `Bern(α)` off `H`. -/
noncomputable def errProb {n : ℕ} (H : Finset (Fin n)) (α : ℝ) (e : Fin n → ZMod 2) : ℝ :=
  ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 1 then α else 1 - α

lemma errProb_nonneg {n : ℕ} (H : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (e : Fin n → ZMod 2) : 0 ≤ errProb H α e := by
  unfold errProb
  exact Finset.prod_nonneg fun j _ => by split_ifs <;> linarith

lemma errProb_sum_one {n : ℕ} (H : Finset (Fin n)) (α : ℝ) :
    ∑ e : Fin n → ZMod 2, errProb H α e = 1 := by
  unfold errProb
  rw [← Fintype.prod_sum (fun (j : Fin n) (ej : ZMod 2) =>
    if j ∈ H then (1 / 2 : ℝ) else if ej = 1 then α else 1 - α)]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [sum_zmod2]
  by_cases hj : j ∈ H <;> simp [hj] <;> ring

/-- Hoeffding upper tail for `errProb H α`: when `|H| ≤ (δ - α) n / 2` and `0 < α < δ`,
`Pr[wt(E) > δ n] ≤ exp(-(δ - α)² n / 2)`. -/
theorem errProb_tail_le {n : ℕ} (hn : 1 ≤ n) (H : Finset (Fin n))
    {α δ : ℝ} (hα0 : 0 ≤ α) (hαδ : α < δ) (hδ1 : δ ≤ 1)
    (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2) :
    ∑ e : Fin n → ZMod 2,
        (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then errProb H α e else 0) ≤
      Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) := by
  set T := (Finset.univ : Finset (Fin n)) \ H
  have hH_lt_n : H.card < n := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : (H.card : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hT_card : T.card = n - H.card := by
    dsimp [T]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hT_pos : 1 ≤ T.card := by omega
  have hT_le_n : (T.card : ℝ) ≤ (n : ℝ) := by
    have : T.card ≤ n := by omega
    exact_mod_cast this
  -- Compare each e with its support S(e) ∩ T
  set t := (δ - α) * (n : ℝ) / 2
  have ht_pos : 0 < t := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  -- If wt(e) > δ n, then |(supp e) ∩ T| ≥ α * |T| + t
  have hwt_imp : ∀ e : Fin n → ZMod 2,
      δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) →
      α * (T.card : ℝ) + t ≤ ((T.filter (fun j => e j ≠ 0)).card : ℝ) := by
    intro e hwt
    have hsplit : InfoTheory.PaperProofs.LccCosetPivotal.wt e ≤
        H.card + (T.filter (fun j => e j ≠ 0)).card := by
      unfold InfoTheory.PaperProofs.LccCosetPivotal.wt
      have hsub : Finset.univ.filter (fun j : Fin n => e j ≠ 0) ⊆
          H ∪ T.filter (fun j => e j ≠ 0) := by
        intro j hj
        by_cases hjH : j ∈ H
        · exact Finset.mem_union_left _ hjH
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩,
              (Finset.mem_filter.mp hj).2⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsplitR : (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) ≤
        (H.card : ℝ) + ((T.filter (fun j => e j ≠ 0)).card : ℝ) := by exact_mod_cast hsplit
    have hT_card_R : (T.card : ℝ) = (n : ℝ) - (H.card : ℝ) := by
      rw [hT_card, Nat.cast_sub hH_lt_n.le]
    rw [hT_card_R]; dsimp [t] at hH ⊢
    nlinarith [mul_nonneg hα0 (Nat.cast_nonneg H.card)]
  have hstep1 :
      ∑ e : Fin n → ZMod 2,
          (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then errProb H α e else 0) ≤
      ∑ e : Fin n → ZMod 2,
          (if α * (T.card : ℝ) + t ≤ ((T.filter (fun j => e j ≠ 0)).card : ℝ) then errProb H α e else 0) := by
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hwt_imp e h1) h2
    · exact errProb_nonneg H hα0 (by linarith) e
    · exact le_rfl
  -- Marginalize over H to get retainExpectation T α
  have hmarg :
      ∑ e : Fin n → ZMod 2,
          (if α * (T.card : ℝ) + t ≤ ((T.filter (fun j => e j ≠ 0)).card : ℝ) then errProb H α e else 0) =
      retainExpectation T α (fun S => if α * (T.card : ℝ) + t ≤ (S.card : ℝ) then 1 else 0) := by
    -- Partition e by S = T.filter (fun j => e j ≠ 0) ∈ T.powerset
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun e : Fin n → ZMod 2 => T.filter (fun j => e j ≠ 0))
      (t := T.powerset) (fun e _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    unfold retainExpectation
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS_sub : S ⊆ T := Finset.mem_powerset.mp hS
    -- Split the sum over e with T.filter (e ≠ 0) = S: coordinates in T are fixed by S,
    -- coordinates in H are free and sum to 1!
    have hsum_fiber :
        ∑ e ∈ Finset.univ.filter (fun e : Fin n → ZMod 2 => T.filter (fun j => e j ≠ 0) = S),
          errProb H α e =
        ∏ j ∈ T, if j ∈ S then α else 1 - α := by
      -- Biject the fiber with (H → ZMod 2)
      let toE : (H → ZMod 2) → (Fin n → ZMod 2) := fun u j =>
        if hj : j ∈ H then u ⟨j, hj⟩ else if j ∈ S then 1 else 0
      have hbij : ∑ e ∈ Finset.univ.filter (fun e : Fin n → ZMod 2 => T.filter (fun j => e j ≠ 0) = S),
            errProb H α e = ∑ u : H → ZMod 2, errProb H α (toE u) := by
        refine Finset.sum_nbij' (fun e => fun j : H => e j.1) toE ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext j
          simp only [Finset.mem_filter, toE]
          constructor
          · rintro ⟨hjT, hne⟩
            have hjH : j ∉ H := (Finset.mem_sdiff.mp hjT).2
            simp only [hjH, ↓reduceDIte] at hne
            by_contra hjS; simp [hjS] at hne
          · intro hjS
            have hjT : j ∈ T := hS_sub hjS
            have hjH : j ∉ H := (Finset.mem_sdiff.mp hjT).2
            exact ⟨hjT, by simp [hjH, hjS]⟩
        · intro e he
          have hfe : T.filter (fun j => e j ≠ 0) = S := (Finset.mem_filter.mp he).2
          ext j
          dsimp [toE]
          split_ifs with hjH hjS
          · rfl
          · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩
            have : j ∈ T.filter (fun j => e j ≠ 0) := hfe.symm ▸ hjS
            exact (zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp this).2).symm
          · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩
            by_contra hne
            have : j ∈ S := hfe ▸ Finset.mem_filter.mpr ⟨hjT, Ne.symm hne⟩
            exact hjS this
        · intro u _
          ext ⟨j, hjH⟩; simp [toE, hjH]
        · intro e he
          congr 1
          have hfe : T.filter (fun j => e j ≠ 0) = S := (Finset.mem_filter.mp he).2
          ext j; dsimp [toE]
          split_ifs with hjH hjS
          · rfl
          · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩
            have : j ∈ T.filter (fun j => e j ≠ 0) := hfe.symm ▸ hjS
            exact zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp this).2
          · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩
            by_contra hne
            have : j ∈ S := hfe ▸ Finset.mem_filter.mpr ⟨hjT, hne⟩
            exact hjS this
      rw [hbij]
      have hfactor : ∀ u : H → ZMod 2,
          errProb H α (toE u) = (∏ _j : H, (1 / 2 : ℝ)) * (∏ j ∈ T, if j ∈ S then α else 1 - α) := by
        intro u
        unfold errProb
        have hunion : (Finset.univ : Finset (Fin n)) = H ∪ T := by
          ext j; simp [T, Classical.em]
        have hdisj : Disjoint H T := disjoint_sdiff_self_right
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        · have h1 : (∏ j ∈ H, if j ∈ H then (1 / 2 : ℝ) else if toE u j = 1 then α else 1 - α) =
              ∏ _j ∈ H, (1 / 2 : ℝ) := Finset.prod_congr rfl fun j hj => by simp [hj]
          rw [h1, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hjH : j ∉ H := (Finset.mem_sdiff.mp hj).2
          by_cases hjS : j ∈ S <;> simp [toE, hjH, hjS]
      simp_rw [hfactor, ← Finset.sum_mul]
      have hhalf : ∑ _u : H → ZMod 2, (∏ _j : H, (1 / 2 : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
            Finset.prod_const, Finset.card_univ, nsmul_eq_mul, one_div, inv_pow,
            Nat.cast_pow, Nat.cast_ofNat]
        have h2 : ((2 : ℝ) ^ Fintype.card H) ≠ 0 := by positivity
        field_simp [h2]
      rw [hhalf, one_mul]
    by_cases hge : α * (T.card : ℝ) + t ≤ (S.card : ℝ)
    · have h1 : ∀ e ∈ Finset.univ.filter (fun e : Fin n → ZMod 2 => T.filter (fun j => e j ≠ 0) = S),
          (if α * (T.card : ℝ) + t ≤ ((T.filter (fun j => e j ≠ 0)).card : ℝ) then errProb H α e else 0) =
            errProb H α e := fun e he => by rw [(Finset.mem_filter.mp he).2, if_pos hge]
      dsimp only
      rw [Finset.sum_congr rfl h1, hsum_fiber, if_pos hge, mul_one]
    · have h0 : ∀ e ∈ Finset.univ.filter (fun e : Fin n → ZMod 2 => T.filter (fun j => e j ≠ 0) = S),
          (if α * (T.card : ℝ) + t ≤ ((T.filter (fun j => e j ≠ 0)).card : ℝ) then errProb H α e else 0) =
            0 := fun e he => by rw [(Finset.mem_filter.mp he).2, if_neg hge]
      dsimp only
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, if_neg hge, mul_zero]
  refine le_trans hstep1 ?_
  rw [hmarg]
  have hhoeff := hoeffding_binom_upper T hT_pos hα0 (by linarith) ht_pos.le
  refine le_trans hhoeff (Real.exp_le_exp.mpr ?_)
  have hT_posR : (0 : ℝ) < T.card := by exact_mod_cast hT_pos
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : -2 * t ^ 2 / (T.card : ℝ) ≤ -2 * t ^ 2 / (n : ℝ) := by
    rw [show -2 * t ^ 2 / (T.card : ℝ) = -(2 * t ^ 2 / (T.card : ℝ)) by ring,
        show -2 * t ^ 2 / (n : ℝ) = -(2 * t ^ 2 / (n : ℝ)) by ring, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hT_posR hT_le_n
  refine le_trans hdiv (le_of_eq ?_)
  dsimp [t]
  field_simp [hn_posR.ne']

/-! ### 4. Adaptive Decision-Tree Feasible Leaf Partition & Posterior Bias Factorization -/

/-- A feasible leaf of an adaptive decision tree: partial assignment `σ : Fin n → Option (ZMod 2)`
and output bit `out : ZMod 2`. -/
abbrev TreeLeaf (n : ℕ) := (Fin n → Option (ZMod 2)) × ZMod 2

/-- Domain of a partial assignment `σ`. -/
def leafDom {n : ℕ} (σ : Fin n → Option (ZMod 2)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (σ j).isSome)

/-- Cylinder event of a partial assignment `σ`: vectors `y` matching `σ` on its domain. -/
def inCyl {n : ℕ} (σ : Fin n → Option (ZMod 2)) (y : Fin n → ZMod 2) : Prop :=
  ∀ j : Fin n, ∀ v : ZMod 2, σ j = some v → y j = v

/-- Enumerate all feasible leaves of `t` starting from partial assignment `σ`. -/
def AdaptiveTree.feasibleLeavesAux {n : ℕ} :
    AdaptiveTree n → (Fin n → Option (ZMod 2)) → List (TreeLeaf n)
  | .leaf b, σ => [(σ, b)]
  | .branch pos t0 t1, σ =>
      match σ pos with
      | some v => if v = 0 then t0.feasibleLeavesAux σ else t1.feasibleLeavesAux σ
      | none =>
          t0.feasibleLeavesAux (Function.update σ pos (some 0)) ++
          t1.feasibleLeavesAux (Function.update σ pos (some 1))

/-- All feasible leaves of `t` from the empty assignment. -/
def AdaptiveTree.feasibleLeaves {n : ℕ} (t : AdaptiveTree n) : List (TreeLeaf n) :=
  t.feasibleLeavesAux (fun _ => none)

lemma card_leafDom_update {n : ℕ} (σ : Fin n → Option (ZMod 2)) (pos : Fin n) (v : ZMod 2)
    (hnone : σ pos = none) :
    (leafDom (Function.update σ pos (some v))).card = (leafDom σ).card + 1 := by
  have heq : leafDom (Function.update σ pos (some v)) = insert pos (leafDom σ) := by
    ext j
    simp only [leafDom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : j = pos
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hnot : pos ∉ leafDom σ := by simp [leafDom, hnone]
  rw [heq, Finset.card_insert_of_notMem hnot]

lemma feasibleLeavesAux_dom_card_le {n : ℕ} :
    ∀ (t : AdaptiveTree n) (σ : Fin n → Option (ZMod 2)) (ℓ : TreeLeaf n),
      ℓ ∈ t.feasibleLeavesAux σ → (leafDom ℓ.1).card ≤ (leafDom σ).card + t.depth
  | .leaf b, σ, ℓ, hℓ => by
      simp only [AdaptiveTree.feasibleLeavesAux, List.mem_singleton] at hℓ
      subst hℓ; simp [AdaptiveTree.depth]
  | .branch pos t0 t1, σ, ℓ, hℓ => by
      simp only [AdaptiveTree.feasibleLeavesAux] at hℓ
      cases hσ : σ pos with
      | some v =>
        rw [hσ] at hℓ
        dsimp only at hℓ
        split_ifs at hℓ with hv
        · have ih := feasibleLeavesAux_dom_card_le t0 σ ℓ hℓ
          simp only [AdaptiveTree.depth]; omega
        · have ih := feasibleLeavesAux_dom_card_le t1 σ ℓ hℓ
          simp only [AdaptiveTree.depth]; omega
      | none =>
        rw [hσ] at hℓ
        dsimp only at hℓ
        rw [List.mem_append] at hℓ
        rcases hℓ with h0 | h1
        · have ih := feasibleLeavesAux_dom_card_le t0 _ ℓ h0
          rw [card_leafDom_update σ pos 0 hσ] at ih
          simp only [AdaptiveTree.depth]; omega
        · have ih := feasibleLeavesAux_dom_card_le t1 _ ℓ h1
          rw [card_leafDom_update σ pos 1 hσ] at ih
          simp only [AdaptiveTree.depth]; omega

lemma feasibleLeavesAux_sum_indicator {n : ℕ} :
    ∀ (t : AdaptiveTree n) (σ : Fin n → Option (ZMod 2)) (y : Fin n → ZMod 2),
      ((t.feasibleLeavesAux σ).map (fun ℓ => if inCyl ℓ.1 y then (1 : ℝ) else 0)).sum =
        if inCyl σ y then 1 else 0
  | .leaf b, σ, y => by simp [AdaptiveTree.feasibleLeavesAux]
  | .branch pos t0 t1, σ, y => by
      simp only [AdaptiveTree.feasibleLeavesAux]
      cases hσ : σ pos with
      | some v =>
        dsimp only
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte]; exact feasibleLeavesAux_sum_indicator t0 σ y
        · simp only [hv, ↓reduceIte]; exact feasibleLeavesAux_sum_indicator t1 σ y
      | none =>
        dsimp only
        rw [List.map_append, List.sum_append,
            feasibleLeavesAux_sum_indicator t0, feasibleLeavesAux_sum_indicator t1]
        by_cases hcyl : inCyl σ y
        · by_cases hy : y pos = 0
          · have h0 : inCyl (Function.update σ pos (some 0)) y := by
              intro j v hj; by_cases hjp : j = pos
              · subst hjp; simp at hj; rw [← hj, hy]
              · rw [Function.update_of_ne hjp] at hj; exact hcyl j v hj
            have h1 : ¬ inCyl (Function.update σ pos (some 1)) y := by
              intro h; have := h pos 1 (by simp); rw [hy] at this; exact absurd this (by decide)
            simp [hcyl, h0, h1]
          · have hy1 : y pos = 1 := zmod2_eq_one_of_ne_zero hy
            have h0 : ¬ inCyl (Function.update σ pos (some 0)) y := by
              intro h; have := h pos 0 (by simp); rw [hy1] at this; exact absurd this (by decide)
            have h1 : inCyl (Function.update σ pos (some 1)) y := by
              intro j v hj; by_cases hjp : j = pos
              · subst hjp; simp at hj; rw [← hj, hy1]
              · rw [Function.update_of_ne hjp] at hj; exact hcyl j v hj
            simp [hcyl, h0, h1]
        · have h0 : ¬ inCyl (Function.update σ pos (some 0)) y := fun h => hcyl fun j v hj => by
            have hjp : j ≠ pos := fun heq => by subst heq; rw [hσ] at hj; cases hj
            exact h j v (by rw [Function.update_of_ne hjp]; exact hj)
          have h1 : ¬ inCyl (Function.update σ pos (some 1)) y := fun h => hcyl fun j v hj => by
            have hjp : j ≠ pos := fun heq => by subst heq; rw [hσ] at hj; cases hj
            exact h j v (by rw [Function.update_of_ne hjp]; exact hj)
          simp [hcyl, h0, h1]

lemma feasibleLeavesAux_eval_eq {n : ℕ} :
    ∀ (t : AdaptiveTree n) (σ : Fin n → Option (ZMod 2)) (ℓ : TreeLeaf n) (y : Fin n → ZMod 2),
      ℓ ∈ t.feasibleLeavesAux σ → inCyl ℓ.1 y → t.eval y = ℓ.2
  | .leaf b, σ, ℓ, y, hℓ, _ => by
      simp only [AdaptiveTree.feasibleLeavesAux, List.mem_singleton] at hℓ
      subst hℓ; rfl
  | .branch pos t0 t1, σ, ℓ, y, hℓ, hcyl => by
      simp only [AdaptiveTree.feasibleLeavesAux] at hℓ
      cases hσ : σ pos with
      | some v =>
        rw [hσ] at hℓ; dsimp only at hℓ
        -- Since σ pos = some v, ℓ extends σ, so y pos = v!
        have hdom_ext : ∀ (t' : AdaptiveTree n) (σ' : Fin n → Option (ZMod 2)) (ℓ' : TreeLeaf n),
            ℓ' ∈ t'.feasibleLeavesAux σ' → σ' pos = some v → ℓ'.1 pos = some v := by
          intro t'
          induction t' with
          | leaf _ => intro σ' ℓ' h h'; simp only [AdaptiveTree.feasibleLeavesAux, List.mem_singleton] at h; subst h; exact h'
          | branch p s0 s1 ih0 ih1 =>
            intro σ' ℓ' h h'
            simp only [AdaptiveTree.feasibleLeavesAux] at h
            cases hsp : σ' p with
            | some u =>
              rw [hsp] at h; dsimp only at h
              split_ifs at h
              · exact ih0 σ' ℓ' h h'
              · exact ih1 σ' ℓ' h h'
            | none =>
              have hne : pos ≠ p := fun heq => by subst heq; rw [hsp] at h'; cases h'
              rw [hsp] at h; dsimp only at h; rw [List.mem_append] at h
              rcases h with h0 | h1
              · exact ih0 _ ℓ' h0 (by rw [Function.update_of_ne hne]; exact h')
              · exact ih1 _ ℓ' h1 (by rw [Function.update_of_ne hne]; exact h')
        split_ifs at hℓ with hv
        · have hy0 : y pos = 0 := by rw [← hv]; exact hcyl pos v (hdom_ext t0 σ ℓ hℓ hσ)
          simp only [AdaptiveTree.eval, hy0, ↓reduceIte]
          exact feasibleLeavesAux_eval_eq t0 σ ℓ y hℓ hcyl
        · have hv1 : v = 1 := zmod2_eq_one_of_ne_zero hv
          have hy1 : y pos = 1 := by rw [← hv1]; exact hcyl pos v (hdom_ext t1 σ ℓ hℓ hσ)
          simp only [AdaptiveTree.eval, hy1, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]
          exact feasibleLeavesAux_eval_eq t1 σ ℓ y hℓ hcyl
      | none =>
        rw [hσ] at hℓ; dsimp only at hℓ; rw [List.mem_append] at hℓ
        have hdom_ext : ∀ (v : ZMod 2) (t' : AdaptiveTree n) (σ' : Fin n → Option (ZMod 2)) (ℓ' : TreeLeaf n),
            ℓ' ∈ t'.feasibleLeavesAux σ' → σ' pos = some v → ℓ'.1 pos = some v := by
          intro v t'
          induction t' with
          | leaf _ => intro σ' ℓ' h h'; simp only [AdaptiveTree.feasibleLeavesAux, List.mem_singleton] at h; subst h; exact h'
          | branch p s0 s1 ih0 ih1 =>
            intro σ' ℓ' h h'
            simp only [AdaptiveTree.feasibleLeavesAux] at h
            cases hsp : σ' p with
            | some u =>
              rw [hsp] at h; dsimp only at h
              split_ifs at h
              · exact ih0 σ' ℓ' h h'
              · exact ih1 σ' ℓ' h h'
            | none =>
              have hne : pos ≠ p := fun heq => by subst heq; rw [hsp] at h'; cases h'
              rw [hsp] at h; dsimp only at h; rw [List.mem_append] at h
              rcases h with h0 | h1
              · exact ih0 _ ℓ' h0 (by rw [Function.update_of_ne hne]; exact h')
              · exact ih1 _ ℓ' h1 (by rw [Function.update_of_ne hne]; exact h')
        rcases hℓ with h0 | h1
        · have hy0 : y pos = 0 := hcyl pos 0 (hdom_ext 0 t0 _ ℓ h0 (by simp))
          simp only [AdaptiveTree.eval, hy0, ↓reduceIte]
          exact feasibleLeavesAux_eval_eq t0 _ ℓ y h0 hcyl
        · have hy1 : y pos = 1 := hcyl pos 1 (hdom_ext 1 t1 _ ℓ h1 (by simp))
          simp only [AdaptiveTree.eval, hy1, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]
          exact feasibleLeavesAux_eval_eq t1 _ ℓ y h1 hcyl

/-- Every vector `y : Fin n → ZMod 2` falls in a unique leaf of `t.feasibleLeaves`, so
summing `f y` over `y` equals summing over `ℓ ∈ t.feasibleLeaves` and `y` in `cyl ℓ`. -/
lemma sum_over_feasibleLeaves {n : ℕ} (t : AdaptiveTree n) (f : (Fin n → ZMod 2) → ℝ) :
    ∑ y : Fin n → ZMod 2, f y =
      ((t.feasibleLeaves).map (fun ℓ => ∑ y : Fin n → ZMod 2, if inCyl ℓ.1 y then f y else 0)).sum := by
  have h1 : ∀ y : Fin n → ZMod 2,
      f y = ((t.feasibleLeaves).map (fun ℓ => if inCyl ℓ.1 y then f y else 0)).sum := by
    intro y
    have hsum := feasibleLeavesAux_sum_indicator t (fun _ => none) y
    have hcyl_empty : inCyl (fun _ : Fin n => (none : Option (ZMod 2))) y := fun _ _ h => by cases h
    rw [if_pos hcyl_empty] at hsum
    have hmul : ((t.feasibleLeaves).map (fun ℓ => if inCyl ℓ.1 y then f y else 0)).sum =
        f y * ((t.feasibleLeaves).map (fun ℓ => if inCyl ℓ.1 y then (1 : ℝ) else 0)).sum := by
      unfold AdaptiveTree.feasibleLeaves
      induction (t.feasibleLeavesAux (fun _ => none)) with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        split_ifs <;> ring
    rw [hmul, AdaptiveTree.feasibleLeaves, hsum, mul_one]
  conv_lhs => rw [Finset.sum_congr rfl fun y _ => h1 y]
  -- Swap Finset.sum and List.sum
  generalize t.feasibleLeaves = L
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- For a leaf partial assignment `σ`, `∑_{y ∈ cyl σ} 1 = 2^{n - |dom σ|}`, so
`∑_{ℓ ∈ t.feasibleLeaves} 2^{-|dom ℓ|} = 1`. -/
lemma sum_feasibleLeaves_two_pow_neg_card {n : ℕ} (t : AdaptiveTree n) :
    ((t.feasibleLeaves).map (fun ℓ => ((2 : ℝ) ^ (leafDom ℓ.1).card)⁻¹)).sum = 1 := by
  have hcyl_card : ∀ σ : Fin n → Option (ZMod 2),
      (∑ y : Fin n → ZMod 2, if inCyl σ y then (1 : ℝ) else 0) =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (leafDom σ).card)⁻¹ := by
    intro σ
    have hprod : (∑ y : Fin n → ZMod 2, if inCyl σ y then (1 : ℝ) else 0) =
        ∏ j : Fin n, if (σ j).isSome then (1 : ℝ) else 2 := by
      have hind : ∀ y : Fin n → ZMod 2,
          (if inCyl σ y then (1 : ℝ) else 0) =
            ∏ j : Fin n, match σ j with | none => (1 : ℝ) | some v => if y j = v then 1 else 0 := by
        intro y
        by_cases h : inCyl σ y
        · rw [if_pos h]
          symm; refine Finset.prod_eq_one fun j _ => ?_
          cases hσ : σ j with
          | none => rfl
          | some v => simp [h j v hσ]
        · rw [if_neg h]
          unfold inCyl at h; push_neg at h
          obtain ⟨j, v, hσ, hne⟩ := h
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hσ, hne])
      simp_rw [hind]
      trans (∏ j : Fin n, ∑ yj : ZMod 2,
        match σ j with | none => (1 : ℝ) | some v => if yj = v then 1 else 0)
      · exact (Fintype.prod_sum (fun (j : Fin n) (yj : ZMod 2) =>
          match σ j with | none => (1 : ℝ) | some v => if yj = v then 1 else 0)).symm
      refine Finset.prod_congr rfl fun j _ => ?_
      cases hσ : σ j with
      | none => rw [sum_zmod2]; norm_num
      | some v =>
        rw [sum_zmod2]; dsimp only
        rcases zmod2_zero_or_one v with rfl | rfl
        · simp [(by decide : (1 : ZMod 2) ≠ 0)]
        · simp [(by decide : (0 : ZMod 2) ≠ 1)]
    rw [hprod]
    have hsplit : (∏ j : Fin n, if (σ j).isSome then (1 : ℝ) else 2) =
        (2 : ℝ) ^ (Finset.univ \ leafDom σ).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 2; ext j; simp [leafDom]
    rw [hsplit, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : (leafDom σ).card ≤ n := by
      simpa using Finset.card_le_univ (leafDom σ)
    have h2 : (2 : ℝ) ^ (leafDom σ).card ≠ 0 := by positivity
    rw [eq_mul_inv_iff_mul_eq₀ h2, ← pow_add, Nat.sub_add_cancel hle]
  have htot := sum_over_feasibleLeaves t (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at htot
  simp_rw [hcyl_card] at htot
  have hpull : ∀ L : List (TreeLeaf n),
      (L.map (fun ℓ => (2 : ℝ) ^ n * ((2 : ℝ) ^ (leafDom ℓ.1).card)⁻¹)).sum =
        (2 : ℝ) ^ n * (L.map (fun ℓ => ((2 : ℝ) ^ (leafDom ℓ.1).card)⁻¹)).sum := by
    intro L; induction L with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hpull] at htot
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact mul_left_cancel₀ h2n (by rw [mul_one]; exact htot.symm)

/-! ### 5. Leafwise Marginal Probability & Posterior Bias Factorization -/

/-- Exact marginal probability of cylinder `inCyl σ` under `Y = encodeCol g X + E`,
`X ~ Unif(𝔽₂^k)`, `E ~ errProb H α`. -/
noncomputable def leafCylProb {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (H : Finset (Fin n)) (α : ℝ) (σ : Fin n → Option (ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
    if inCyl σ (encodeCol g x + e) then errProb H α e else 0

/-- Exact signed correlation contribution of leaf `ℓ = (σ, b)` under `X ~ Unif(𝔽₂^k)`,
`E ~ errProb H α`. -/
noncomputable def leafSignedCorr {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (H : Finset (Fin n)) (α : ℝ) (ℓ : TreeLeaf n) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
    if inCyl ℓ.1 (encodeCol g x + e) then
      errProb H α e * zmod2Sign (dot2 x target + ℓ.2)
    else 0

/-- Key marginalization lemma: for a fixed `x : Fin k → ZMod 2` and cylinder `σ` with
`Q = leafDom σ` and `V = Q \ H`,
`∑ e, 1_{c(x) + e ∈ cyl σ} * errProb H α e = (2^{|Q ∩ H|})⁻¹ * ∏_{j ∈ V} bscKernel α (c_j(x)) (σ j)`. -/
lemma sum_errProb_inCyl {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (H : Finset (Fin n)) (α : ℝ) (σ : Fin n → Option (ZMod 2)) (x : Fin k → ZMod 2) :
    (∑ e : Fin n → ZMod 2, if inCyl σ (encodeCol g x + e) then errProb H α e else 0) =
      ((2 : ℝ) ^ (leafDom σ ∩ H).card)⁻¹ *
        ∏ j ∈ leafDom σ \ H, bscKernel α (dot2 x (g j)) ((σ j).getD 0) := by
  have hind : ∀ e : Fin n → ZMod 2,
      (if inCyl σ (encodeCol g x + e) then errProb H α e else 0) =
        ∏ j : Fin n,
          (match σ j with
           | none => (1 : ℝ)
           | some v => if dot2 x (g j) + e j = v then 1 else 0) *
          (if j ∈ H then (1 / 2 : ℝ) else if e j = 1 then α else 1 - α) := by
    intro e
    unfold errProb
    rw [Finset.prod_mul_distrib]
    by_cases h : inCyl σ (encodeCol g x + e)
    · rw [if_pos h]
      have hone : (∏ j : Fin n, match σ j with
            | none => (1 : ℝ)
            | some v => if dot2 x (g j) + e j = v then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        cases hσ : σ j with
        | none => rfl
        | some v =>
          have hj := h j v hσ
          simp only [Pi.add_apply, encodeCol] at hj
          simp [dot2, hj]
      rw [hone, one_mul]
    · rw [if_neg h]
      unfold inCyl at h; push_neg at h
      obtain ⟨j, v, hσ, hne⟩ := h
      have hzero : (∏ j' : Fin n, match σ j' with
            | none => (1 : ℝ)
            | some v' => if dot2 x (g j') + e j' = v' then 1 else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [Pi.add_apply, encodeCol] at hne
        simp [hσ, dot2, hne]
      rw [hzero, zero_mul]
  simp_rw [hind]
  rw [← Fintype.prod_sum (fun (j : Fin n) (ej : ZMod 2) =>
    (match σ j with
     | none => (1 : ℝ)
     | some v => if dot2 x (g j) + ej = v then 1 else 0) *
    (if j ∈ H then (1 / 2 : ℝ) else if ej = 1 then α else 1 - α))]
  -- Evaluate each coordinate j
  have hcoord : ∀ j : Fin n,
      (∑ ej : ZMod 2,
        (match σ j with
         | none => (1 : ℝ)
         | some v => if dot2 x (g j) + ej = v then 1 else 0) *
        (if j ∈ H then (1 / 2 : ℝ) else if ej = 1 then α else 1 - α)) =
      if j ∈ leafDom σ then
        if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) ((σ j).getD 0)
      else 1 := by
    intro j
    rw [sum_zmod2]
    cases hσ : σ j with
    | none =>
      have hj : j ∉ leafDom σ := by simp [leafDom, hσ]
      by_cases hjH : j ∈ H <;> simp [hj, hjH] <;> ring
    | some v =>
      have hj : j ∈ leafDom σ := by simp [leafDom, hσ]
      simp only [hj, ↓reduceIte, Option.getD_some]
      by_cases hjH : j ∈ H
      · simp only [hjH, ↓reduceIte]
        rcases zmod2_zero_or_one (dot2 x (g j)) with h | h <;>
        rcases zmod2_zero_or_one v with rfl | rfl <;>
        simp only [h, zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
          (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte] <;>
        norm_num
      · simp only [hjH, ↓reduceIte, bscKernel]
        rcases zmod2_zero_or_one (dot2 x (g j)) with h | h <;>
        rcases zmod2_zero_or_one v with rfl | rfl <;>
        simp only [h, zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
          (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte] <;>
        ring
  simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilter : Finset.univ.filter (fun j : Fin n => j ∈ leafDom σ) = leafDom σ := by
    ext j; simp
  rw [hfilter]
  have h1 : (leafDom σ).filter (fun j => j ∈ H) = leafDom σ ∩ H := by ext j; simp
  have h2 : (leafDom σ).filter (fun j => j ∉ H) = leafDom σ \ H := by ext j; simp
  rw [h1, h2, Finset.prod_const, one_div, inv_pow]

/-- **Exact Leafwise Posterior Bias Factorization:**
For any leaf `ℓ = (σ, b)` with `V = leafDom σ \ H` and bijection `eV : Fin V.card ≃ V`,
`leafSignedCorr g target H α ℓ = zmod2Sign ℓ.2 * leafCylProb g H α ℓ.1 * posteriorBias (g ∘ eV) target (fun _ => α) u_V`. -/
theorem leafSignedCorr_eq_mul_posteriorBias {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (H : Finset (Fin n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ℓ : TreeLeaf n) (eV : Fin (leafDom ℓ.1 \ H).card ≃ ↥(leafDom ℓ.1 \ H)) :
    leafSignedCorr g target H α ℓ =
      zmod2Sign ℓ.2 * leafCylProb g H α ℓ.1 *
        posteriorBias (fun r => g (eV r).1) target (fun _ => α) (fun r => (ℓ.1 (eV r).1).getD 0) := by
  set gV : Fin (leafDom ℓ.1 \ H).card → (Fin k → ZMod 2) := fun r => g (eV r).1
  set uV : Fin (leafDom ℓ.1 \ H).card → ZMod 2 := fun r => (ℓ.1 (eV r).1).getD 0
  have hprod_eq : ∀ x : Fin k → ZMod 2,
      (∏ j ∈ leafDom ℓ.1 \ H, bscKernel α (dot2 x (g j)) ((ℓ.1 j).getD 0)) =
        ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r) := by
    intro x
    rw [← Finset.prod_coe_sort (leafDom ℓ.1 \ H)]
    exact (Fintype.prod_equiv eV _ _ (fun _ => rfl)).symm
  have hden_pos : 0 < ∑ x : Fin k → ZMod 2,
      ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r) :=
    Finset.sum_pos (fun x _ => Finset.prod_pos fun r _ => by
      unfold bscKernel; split_ifs <;> linarith) Finset.univ_nonempty
  have hprob : leafCylProb g H α ℓ.1 =
      ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (leafDom ℓ.1 ∩ H).card)⁻¹ *
        ∑ x : Fin k → ZMod 2, ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r) := by
    unfold leafCylProb
    simp_rw [sum_errProb_inCyl, hprod_eq, ← Finset.mul_sum]
    ring
  have hcorr : leafSignedCorr g target H α ℓ =
      zmod2Sign ℓ.2 * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (leafDom ℓ.1 ∩ H).card)⁻¹ *
        ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
          ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r) := by
    unfold leafSignedCorr
    have hinner : ∀ x : Fin k → ZMod 2,
        (∑ e : Fin n → ZMod 2, if inCyl ℓ.1 (encodeCol g x + e) then
            errProb H α e * zmod2Sign (dot2 x target + ℓ.2) else 0) =
        zmod2Sign ℓ.2 * zmod2Sign (dot2 x target) *
          (∑ e : Fin n → ZMod 2, if inCyl ℓ.1 (encodeCol g x + e) then errProb H α e else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [zmod2Sign_add]
      split_ifs <;> ring
    simp_rw [hinner, sum_errProb_inCyl, hprod_eq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hcorr, hprob, posteriorBias]
  change zmod2Sign ℓ.2 * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (leafDom ℓ.1 ∩ H).card)⁻¹ *
      ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
        ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r) =
    zmod2Sign ℓ.2 *
      (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (leafDom ℓ.1 ∩ H).card)⁻¹ *
        ∑ x : Fin k → ZMod 2, ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r)) *
      ((∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
          ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r)) /
        (∑ x : Fin k → ZMod 2, ∏ r : Fin (leafDom ℓ.1 \ H).card, bscKernel α (dot2 x (gV r)) (uV r)))
  field_simp [hden_pos.ne']

lemma tree_corr_eq {n k : ℕ} (g : Fin n → Fin k → ZMod 2) (i : Fin n)
    (H : Finset (Fin n)) (α : ℝ) (T : AdaptiveTree n) :
      ((T.feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e * zmod2Sign (dot2 x (g i) + T.eval (encodeCol g x + e)) := by
    have hswap :
        ((T.feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum =
          ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
            ((T.feasibleLeaves).map (fun ℓ =>
              if inCyl ℓ.1 (encodeCol g x + e) then
                errProb H α e * zmod2Sign (dot2 x (g i) + ℓ.2)
              else 0)).sum := by
      unfold leafSignedCorr
      generalize T.feasibleLeaves = L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
    rw [hswap]
    congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
    set y := encodeCol g x + e
    have hcongr : ∀ ℓ ∈ T.feasibleLeaves,
        (if inCyl ℓ.1 y then errProb H α e * zmod2Sign (dot2 x (g i) + ℓ.2) else 0) =
        (if inCyl ℓ.1 y then errProb H α e * zmod2Sign (dot2 x (g i) + T.eval y) else 0) := by
      intro ℓ hℓ
      split_ifs with hcyl
      · rw [feasibleLeavesAux_eval_eq T (fun _ => none) ℓ y hℓ hcyl]
      · rfl
    rw [List.map_congr_left hcongr]
    have hsum := feasibleLeavesAux_sum_indicator T (fun _ => none) y
    have hcyl_empty : inCyl (fun _ : Fin n => (none : Option (ZMod 2))) y :=
      fun _ _ h => by cases h
    rw [if_pos hcyl_empty] at hsum
    have hpull : ∀ L : List (TreeLeaf n),
        (L.map (fun ℓ => if inCyl ℓ.1 y then
          errProb H α e * zmod2Sign (dot2 x (g i) + T.eval y) else 0)).sum =
        errProb H α e * zmod2Sign (dot2 x (g i) + T.eval y) *
          (L.map (fun ℓ => if inCyl ℓ.1 y then (1 : ℝ) else 0)).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> ring
    rw [hpull, AdaptiveTree.feasibleLeaves, hsum, mul_one]

/-- Unconditional signed correlation of an `AdaptiveCorrector` under `X ~ Unif`, `E ~ errProb H α`
is at least `2ε - 2 exp(-(δ - α)² n / 2)` (for `0 < ε ≤ 1/2`, `|H| ≤ (δ - α) n / 2`). -/
theorem adaptive_uncond_corr_ge {n k q : ℕ} (hn : 1 ≤ n)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α : ℝ} (hα0 : 0 ≤ α) (hαδ : α < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (dec : AdaptiveCorrector C q δ ε) (i : Fin n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2) :
    letI := dec.instFintype i
    2 * ε - 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) ≤
      ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum := by
  letI := dec.instFintype i
  -- Step 1: Identify ∑_ω μ(ω) ∑_ℓ leafSignedCorr(ℓ) with E_{X, E}[∑_ω μ(ω) zmod2Sign(c_i(X) + eval)]
  have htree_corr := fun ω => tree_corr_eq g i H α (dec.tree i ω)
  simp_rw [htree_corr]
  -- Swap ∑_ω inside ∑_x ∑_e
  have hswap_ω :
      (∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e * zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e)))) =
      ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        errProb H α e *
          (∑ ω : dec.Ω i, (dec.μ i).prob ω *
            zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e))) := by
    simp_rw [mul_left_comm _ ((2 : ℝ) ^ k)⁻¹, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hswap_ω]
  -- For each x and e: if wt e ≤ δ n, inner sum ≥ 2ε; otherwise ≥ -1
  have hinner_good : ∀ (x : Fin k → ZMod 2) (e : Fin n → ZMod 2),
      (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) ≤ δ * (n : ℝ) →
      2 * ε ≤ ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e)) := by
    intro x e hwt
    have hdist : (InfoTheory.hammingDistVec (encodeCol g x) (encodeCol g x + e) : ℝ) ≤ δ * (n : ℝ) := by
      have heq : InfoTheory.hammingDistVec (encodeCol g x) (encodeCol g x + e) =
          InfoTheory.PaperProofs.LccCosetPivotal.wt e := by
        unfold InfoTheory.hammingDistVec InfoTheory.PaperProofs.LccCosetPivotal.wt
        congr 1; ext j; simp
      rw [heq]; exact hwt
    have hcorr := dec.correct (encodeCol g x) (hg x) (encodeCol g x + e) hdist i
    have hsign : ∀ ω : dec.Ω i,
        (dec.μ i).prob ω * zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e)) =
        2 * (if (dec.tree i ω).eval (encodeCol g x + e) = encodeCol g x i then (dec.μ i).prob ω else 0) -
          (dec.μ i).prob ω := by
      intro ω
      have hci : encodeCol g x i = dot2 x (g i) := rfl
      rw [hci]
      by_cases heq : (dec.tree i ω).eval (encodeCol g x + e) = dot2 x (g i)
      · rw [if_pos heq, heq, CharTwo.add_self_eq_zero, zmod2Sign_zero]; ring
      · rw [if_neg heq]
        have hne : dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e) ≠ 0 := by
          intro h0
          have := congrArg (fun z => dot2 x (g i) + z) h0
          rw [add_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
          exact heq this
        rw [zmod2_eq_one_of_ne_zero hne, zmod2Sign_one]; ring
    simp_rw [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, (dec.μ i).sum_one]
    linarith
  have hinner_bad : ∀ (x : Fin k → ZMod 2) (e : Fin n → ZMod 2),
      -1 ≤ ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e)) := by
    intro x e
    calc -1 = -(∑ ω : dec.Ω i, (dec.μ i).prob ω) := by rw [(dec.μ i).sum_one]
      _ = ∑ ω : dec.Ω i, (dec.μ i).prob ω * (-1) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (by unfold zmod2Sign; split_ifs <;> norm_num) ((dec.μ i).nonneg ω)
  -- Bound the expectation over e for each x
  set τ := ∑ e : Fin n → ZMod 2,
    if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then errProb H α e else 0
  have hτ_le : τ ≤ Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) :=
    errProb_tail_le hn H hα0 hαδ hδ1 hH
  have hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun e _ => by
    split_ifs; exact errProb_nonneg H hα0 (by linarith) e; exact le_rfl
  have hx_bound : ∀ x : Fin k → ZMod 2,
      2 * ε - 2 * τ ≤ ∑ e : Fin n → ZMod 2, errProb H α e *
        (∑ ω : dec.Ω i, (dec.μ i).prob ω *
          zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e))) := by
    intro x
    have hpt : ∀ e : Fin n → ZMod 2,
        (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then -errProb H α e
          else 2 * ε * errProb H α e) ≤
        errProb H α e * (∑ ω : dec.Ω i, (dec.μ i).prob ω *
          zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e))) := by
      intro e
      have hnn := errProb_nonneg H hα0 (by linarith) e
      split_ifs with hbad
      · nlinarith [hinner_bad x e]
      · push Not at hbad
        nlinarith [hinner_good x e hbad]
    have hsum_lb : ∑ e : Fin n → ZMod 2,
        (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then -errProb H α e
          else 2 * ε * errProb H α e) = 2 * ε - (2 * ε + 1) * τ := by
      have h1 : ∀ e : Fin n → ZMod 2,
          (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then -errProb H α e
            else 2 * ε * errProb H α e) =
          2 * ε * errProb H α e - (2 * ε + 1) *
            (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then errProb H α e else 0) := by
        intro e; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, errProb_sum_one, mul_one]; rfl
    have h2 : 2 * ε - 2 * τ ≤ 2 * ε - (2 * ε + 1) * τ := by nlinarith
    exact le_trans h2 (hsum_lb ▸ Finset.sum_le_sum fun e _ => hpt e)
  have havg : 2 * ε - 2 * τ ≤
      ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        errProb H α e *
          (∑ ω : dec.Ω i, (dec.μ i).prob ω *
            zmod2Sign (dot2 x (g i) + (dec.tree i ω).eval (encodeCol g x + e))) := by
    calc 2 * ε - 2 * τ
        = ((2 : ℝ) ^ k)⁻¹ * ∑ _x : Fin k → ZMod 2, (2 * ε - 2 * τ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx_bound x) (by positivity)
  linarith

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
