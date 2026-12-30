import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.NoisyViewExtraction
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.VariationalBound
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ProductInequalities
import Mathlib.Tactic

/-!
# End-to-End Formalization of Theorem 2 (Unconditional Variational Query Lower Bound)

Wires `NonadaptiveCorrector` and `AdaptiveCorrector` directly into `variational_query_lower_bound`
(from `VariationalBound.lean`) and `variational_strict_improvement` (from `EntropyAux.lean`),
discharging every abstracted hypothesis (`hviews`, `hq_inf`, `R < θ`, `1 ≤ q m`):
- `extract_view_adaptive`: Hoeffding + adaptive leaf bias + Theorem 1 (`fk_bsc_to_bec`)
- `extract_view_nonadaptive`: Hoeffding + binary Fano + Lemma 7 (`lessNoisy_tensorization`)
- `extract_disjoint_views`: greedy extraction of `M ≥ (δ - α) n / (2 q)` pairwise disjoint views
- `query_tendsto_atTop_of_disjoint_views`: proof of `q_m → ∞` via random subset sampling
- `variational_strict_chain`: the strict improvement chain (6) of Theorem 2
- `variational_nonadaptive_end_to_end` & `variational_adaptive_end_to_end`: full Theorem 2!
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical
open InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

/-! ### 1. Adaptive Single-View Extraction via Theorem 1 (`fk_bsc_to_bec`) -/

lemma leafCylProb_nonneg {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (H : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : Fin n → Option (ZMod 2)) : 0 ≤ leafCylProb g H α σ := by
  unfold leafCylProb
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e _ => ?_)
  split_ifs
  · exact errProb_nonneg H hα0 hα1 e
  · exact le_rfl

lemma leafCylProb_sum_one {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (H : Finset (Fin n)) (α : ℝ) (t : AdaptiveTree n) :
    ((t.feasibleLeaves).map (fun ℓ => leafCylProb g H α ℓ.1)).sum = 1 := by
  have hswap :
      ((t.feasibleLeaves).map (fun ℓ => leafCylProb g H α ℓ.1)).sum =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e * ((t.feasibleLeaves).map (fun ℓ =>
            if inCyl ℓ.1 (encodeCol g x + e) then (1 : ℝ) else 0)).sum := by
    unfold leafCylProb
    generalize t.feasibleLeaves = L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
  rw [hswap]
  have h1 : ∀ (x : Fin k → ZMod 2) (e : Fin n → ZMod 2),
      ((t.feasibleLeaves).map (fun ℓ => if inCyl ℓ.1 (encodeCol g x + e) then (1 : ℝ) else 0)).sum = 1 := by
    intro x e
    have hcyl : inCyl (fun _ : Fin n => (none : Option (ZMod 2))) (encodeCol g x + e) :=
      fun _ _ h => by cases h
    rw [AdaptiveTree.feasibleLeaves, feasibleLeavesAux_sum_indicator, if_pos hcyl]
  simp_rw [h1, mul_one, errProb_sum_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]

/-- Convert `prodBernProb` on `Fin V.card` to `retainExpectation V`. -/
lemma prodBernProb_eq_retainExpectation {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (V : Finset (Fin n)) (s : ℝ) (eV : Fin V.card ≃ ↥V) :
    (∑ A : Finset (Fin V.card),
      if InColumnSpan (fun r => g (eV r).1) target A then prodBernProb (fun _ => s) A else 0) =
    retainExpectation V s (fun S => if InColumnSpan g target S then 1 else 0) := by
  unfold retainExpectation prodBernProb
  refine Finset.sum_nbij'
    (fun A => A.image (fun r => (eV r).1))
    (fun S => Finset.univ.filter (fun r => (eV r).1 ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro A _
    rw [Finset.mem_powerset]
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    exact (eV r).2
  · intro _ _; exact Finset.mem_univ _
  · intro A _
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨r', hr', heq⟩
      have : r' = r := eV.injective (Subtype.ext heq)
      rwa [← this]
    · intro hr; exact ⟨r, hr, rfl⟩
  · intro S hS
    have hSV : S ⊆ V := Finset.mem_powerset.mp hS
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hjS
      refine ⟨eV.symm ⟨j, hSV hjS⟩, ?_, ?_⟩
      · simpa using hjS
      · simp
  · intro A _
    have hspan_iff : InColumnSpan (fun r => g (eV r).1) target A ↔
        InColumnSpan g target (A.image (fun r => (eV r).1)) := by
      unfold InColumnSpan
      have himg : ((fun r => g (eV r).1) '' (A : Set (Fin V.card))) =
          g '' ((A.image (fun r => (eV r).1) : Finset (Fin n)) : Set (Fin n)) := by
        ext v; simp [Set.mem_image]
      rw [himg]
    have hprod : (∏ r : Fin V.card, if r ∈ A then s else 1 - s) =
        ∏ j ∈ V, if j ∈ A.image (fun r => (eV r).1) then s else 1 - s := by
      rw [← Finset.prod_coe_sort V]
      refine (Fintype.prod_equiv eV _ _ fun r => ?_)
      have hmem : r ∈ A ↔ (eV r).1 ∈ A.image (fun r' => (eV r').1) := by
        simp only [Finset.mem_image]
        exact ⟨fun hr => ⟨r, hr, rfl⟩, fun ⟨r', hr', h⟩ => by
          have := eV.injective (Subtype.ext h); rwa [← this]⟩
      by_cases hr : r ∈ A <;> simp [hr, hmem]
    rw [hspan_iff, hprod]
    by_cases hsp : InColumnSpan g target (A.image (fun r => (eV r).1)) <;> simp [hsp]

/-- **Adaptive single-view extraction:** Given an adaptive `q`-query `(δ, ε)`-corrector,
forbidden set `H` with `|H| ≤ (δ - α) n / 2`, and `2 exp(-(δ - α)² n / 2) ≤ ε`,
there exists a view `V ⊆ [n] \ H` of size `|V| ≤ q` with `BEC(1 - (1 - 2α)/(1 - α))`
spanning probability at least `ε`. -/
theorem extract_view_adaptive {n k q : ℕ} (hn : 1 ≤ n)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (dec : AdaptiveCorrector C q δ ε) (i : Fin n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2)
    (htail : 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) ≤ ε) :
    ∃ V : Finset (Fin n), Disjoint V H ∧ V.card ≤ q ∧
      ε ≤ retainExpectation V ((1 - 2 * α) / (1 - α))
        (fun S => if InColumnSpan g (g i) S then 1 else 0) := by
  letI := dec.instFintype i
  have hcorr := adaptive_uncond_corr_ge hn g hg hα0.le hαδ (by linarith) hε0 hε1 dec i H hH
  -- Hence ∑ ω, μ(ω) * ∑ ℓ, leafCylProb ℓ.1 * |posteriorBias ℓ| ≥ ε
  have hε_le : ε ≤ ∑ ω : dec.Ω i, (dec.μ i).prob ω *
      (((dec.tree i ω).feasibleLeaves).map (fun ℓ => |leafSignedCorr g (g i) H α ℓ|)).sum := by
    have hstep : ∑ ω : dec.Ω i, (dec.μ i).prob ω *
          (((dec.tree i ω).feasibleLeaves).map (leafSignedCorr g (g i) H α)).sum ≤
        ∑ ω : dec.Ω i, (dec.μ i).prob ω *
          (((dec.tree i ω).feasibleLeaves).map (fun ℓ => |leafSignedCorr g (g i) H α ℓ|)).sum := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((dec.μ i).nonneg ω)
      generalize (dec.tree i ω).feasibleLeaves = L
      induction L with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; linarith [le_abs_self (leafSignedCorr g (g i) H α hd)]
    linarith
  -- Find (ω, ℓ) with |leafSignedCorr ℓ| ≥ ε * leafCylProb ℓ.1 and leafCylProb ℓ.1 > 0
  have hex : ∃ (ω : dec.Ω i) (ℓ : TreeLeaf n), ℓ ∈ (dec.tree i ω).feasibleLeaves ∧
      0 < leafCylProb g H α ℓ.1 ∧ ε * leafCylProb g H α ℓ.1 ≤ |leafSignedCorr g (g i) H α ℓ| := by
    by_contra hno
    push Not at hno
    have hlt_all : ∀ ω : dec.Ω i,
        (((dec.tree i ω).feasibleLeaves).map (fun ℓ => |leafSignedCorr g (g i) H α ℓ|)).sum <
          ε * (((dec.tree i ω).feasibleLeaves).map (fun ℓ => leafCylProb g H α ℓ.1)).sum := by
      intro ω
      have hle_each : ∀ ℓ ∈ (dec.tree i ω).feasibleLeaves,
          |leafSignedCorr g (g i) H α ℓ| ≤ ε * leafCylProb g H α ℓ.1 ∧
          (0 < leafCylProb g H α ℓ.1 → |leafSignedCorr g (g i) H α ℓ| < ε * leafCylProb g H α ℓ.1) := by
        intro ℓ hℓ
        have hnn := leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · -- leafCylProb = 0 implies leafSignedCorr = 0
          have hfac := leafSignedCorr_eq_mul_posteriorBias g (g i) H hα0 (by linarith) ℓ
            ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm)
          rw [← h0] at hfac
          simp only [mul_zero, zero_mul] at hfac
          rw [hfac, ← h0, abs_zero, mul_zero]
          exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
        · exact ⟨(hno ω ℓ hℓ hpos).le, fun _ => hno ω ℓ hℓ hpos⟩
      have hpos_exists : ∃ ℓ ∈ (dec.tree i ω).feasibleLeaves, 0 < leafCylProb g H α ℓ.1 := by
        have hsum1 := leafCylProb_sum_one g H α (dec.tree i ω)
        by_contra hall0
        push Not at hall0
        have hzero : (((dec.tree i ω).feasibleLeaves).map (fun ℓ => leafCylProb g H α ℓ.1)).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro x hx
          rcases List.mem_map.mp hx with ⟨ℓ, hℓ, rfl⟩
          exact le_antisymm (hall0 ℓ hℓ) (leafCylProb_nonneg g H hα0.le (by linarith) ℓ.1)
        linarith
      -- List sum strict inequality
      have hlist_lt : ∀ L : List (TreeLeaf n),
          (∀ ℓ ∈ L, |leafSignedCorr g (g i) H α ℓ| ≤ ε * leafCylProb g H α ℓ.1) →
          (∃ ℓ ∈ L, |leafSignedCorr g (g i) H α ℓ| < ε * leafCylProb g H α ℓ.1) →
          (L.map (fun ℓ => |leafSignedCorr g (g i) H α ℓ|)).sum <
            ε * (L.map (fun ℓ => leafCylProb g H α ℓ.1)).sum := by
        intro L hle hexL
        induction L with
        | nil => rcases hexL with ⟨_, h, _⟩; cases h
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          rcases hexL with ⟨ℓ, hℓ, hlt⟩
          rcases List.mem_cons.mp hℓ with rfl | htl
          · have htl_le : ∀ (L' : List (TreeLeaf n)),
                (∀ x ∈ L', |leafSignedCorr g (g i) H α x| ≤ ε * leafCylProb g H α x.1) →
                (L'.map (fun ℓ => |leafSignedCorr g (g i) H α ℓ|)).sum ≤
                  ε * (L'.map (fun ℓ => leafCylProb g H α ℓ.1)).sum := by
              intro L'
              induction L' with
              | nil => intro _; simp
              | cons a t iht =>
                intro hle'
                simp only [List.map_cons, List.sum_cons, mul_add]
                linarith [hle' a List.mem_cons_self,
                  iht (fun x hx => hle' x (List.mem_cons_of_mem _ hx))]
            linarith [htl_le tl (fun x hx => hle x (List.mem_cons_of_mem _ hx))]
          · have ih' := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)) ⟨ℓ, htl, hlt⟩
            linarith [hle hd List.mem_cons_self]
      obtain ⟨ℓ₀, hℓ₀, hpos₀⟩ := hpos_exists
      exact hlist_lt _ (fun ℓ hℓ => (hle_each ℓ hℓ).1) ⟨ℓ₀, hℓ₀, (hle_each ℓ₀ hℓ₀).2 hpos₀⟩
    -- Sum over ω: strictly < ε * ∑ μ(ω) * 1 = ε
    have hω_pos : ∃ ω : dec.Ω i, 0 < (dec.μ i).prob ω := by
      by_contra h0; push Not at h0
      have : ∑ ω : dec.Ω i, (dec.μ i).prob ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) ((dec.μ i).nonneg ω)
      linarith [(dec.μ i).sum_one]
    obtain ⟨ω₀, hω₀⟩ := hω_pos
    have hsum_lt : ∑ ω : dec.Ω i, (dec.μ i).prob ω *
          (((dec.tree i ω).feasibleLeaves).map (fun ℓ => |leafSignedCorr g (g i) H α ℓ|)).sum <
        ∑ ω : dec.Ω i, (dec.μ i).prob ω * ε := by
      refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
      · have hlt := hlt_all ω
        rw [leafCylProb_sum_one, mul_one] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le ((dec.μ i).nonneg ω)
      · have hlt := hlt_all ω₀
        rw [leafCylProb_sum_one, mul_one] at hlt
        exact mul_lt_mul_of_pos_left hlt hω₀
    rw [← Finset.sum_mul, (dec.μ i).sum_one, one_mul] at hsum_lt
    linarith
  obtain ⟨ω, ℓ, hℓ, hprob_pos, hcorr_ge⟩ := hex
  set V := leafDom ℓ.1 \ H
  let eV : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  have hfac := leafSignedCorr_eq_mul_posteriorBias g (g i) H hα0 (by linarith) ℓ eV
  have hbias_ge : ε ≤ |posteriorBias (fun r => g (eV r).1) (g i) (fun _ => α) (fun r => (ℓ.1 (eV r).1).getD 0)| := by
    rw [hfac, abs_mul, abs_mul, abs_of_pos hprob_pos] at hcorr_ge
    have hsign_abs : |zmod2Sign ℓ.2| = 1 := by unfold zmod2Sign; split_ifs <;> norm_num
    rw [hsign_abs, one_mul, mul_comm ε] at hcorr_ge
    exact le_of_mul_le_mul_left hcorr_ge hprob_pos
  have hfk := fk_bsc_to_bec (fun r => g (eV r).1) (g i) (fun _ => α) (fun _ => hα0) (fun _ => by linarith)
    (fun r => (ℓ.1 (eV r).1).getD 0)
  have h1mb : (1 : ℝ) - α / (1 - α) = (1 - 2 * α) / (1 - α) := by
    have h1mα : 1 - α ≠ 0 := by linarith
    field_simp [h1mα]; ring
  dsimp only at hfk
  rw [h1mb] at hfk
  rw [prodBernProb_eq_retainExpectation g (g i) V ((1 - 2 * α) / (1 - α)) eV] at hfk
  refine ⟨V, disjoint_sdiff_self_left, ?_, le_trans hbias_ge hfk⟩
  have hdom_le := feasibleLeavesAux_dom_card_le (dec.tree i ω) (fun _ => none) ℓ hℓ
  have hempty : (leafDom (fun _ : Fin n => (none : Option (ZMod 2)))).card = 0 := by
    simp [leafDom]
  rw [hempty, zero_add] at hdom_le
  exact le_trans (Finset.card_le_card Finset.sdiff_subset) (le_trans hdom_le (dec.depth_le i ω))

/-! ### 2. Nonadaptive Single-View Extraction via Binary Fano + Lemma 7 -/

/-- Symmetry of finite mutual information: `I(A; B) = I(B; A)`. -/
lemma finMutualInfo_swap {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1) :
    finMutualInfo P = finMutualInfo (fun ba : β × α => P (ba.2, ba.1)) := by
  have h1 := finEntropy_prod_eq_add_cond P hP_nn
  have hP_swap_nn : ∀ x : β × α, 0 ≤ P (x.2, x.1) := fun x => hP_nn (x.2, x.1)
  have h2 := finEntropy_prod_eq_add_cond (fun ba : β × α => P (ba.2, ba.1)) hP_swap_nn
  have hjoint : finEntropy P = finEntropy (fun ba : β × α => P (ba.2, ba.1)) := by
    unfold finEntropy
    exact (Fintype.sum_equiv (Equiv.prodComm β α) _ _ (fun _ => rfl)).symm
  unfold finMutualInfo
  linarith

/-- Binary entropy is concave on `[0, 1]`. -/
lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) InfoTheory.binaryEntropy := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) binaryEntropy_continuousOn ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_binaryEntropy hx.1 hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hderiv_eq : deriv InfoTheory.binaryEntropy =ᶠ[nhds x]
        fun p => Real.log ((1 - p) / p) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with p hp
      exact (hasDerivAt_binaryEntropy hp.1 hp.2).deriv
    exact ((hasDerivAt_binaryEntropy_deriv hx.1 hx.2).congr_of_eventuallyEq
      hderiv_eq).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hderiv_eq : deriv InfoTheory.binaryEntropy =ᶠ[nhds x]
        fun p => Real.log ((1 - p) / p) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with p hp
      exact (hasDerivAt_binaryEntropy hp.1 hp.2).deriv
    have hd2 : HasDerivAt (deriv InfoTheory.binaryEntropy)
        (-1 / (x * (1 - x) * Real.log 2)) x :=
      (hasDerivAt_binaryEntropy_deriv hx.1 hx.2).congr_of_eventuallyEq hderiv_eq
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
    have hpos : 0 < x * (1 - x) * Real.log 2 :=
      mul_pos (mul_pos hx.1 (by linarith [hx.2])) log_two_pos
    rw [neg_div]
    linarith [div_pos one_pos hpos]

/-- Binary Fano inequality: if `T ~ Bern(1/2)` and an estimator `f : Y → ZMod 2` achieves
`Pr[f(Y) = T] ≥ 1/2 + η` (`0 ≤ η ≤ 1/2`), then `I(Y; T) ≥ 1 - h₂(1/2 + η)`. -/
lemma binary_fano_from_estimator {Y : Type*} [Fintype Y]
    (Q : ZMod 2 × Y → ℝ) (hQ_nn : ∀ ty, 0 ≤ Q ty) (hQ_sum : ∑ ty, Q ty = 1)
    (hT_unif : ∀ t : ZMod 2, ∑ y : Y, Q (t, y) = 1 / 2)
    (f : Y → ZMod 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hsucc : 1 / 2 + η ≤ ∑ y : Y, Q (f y, y)) :
    1 - InfoTheory.binaryEntropy (1 / 2 + η) ≤
      finMutualInfo (fun yt : Y × ZMod 2 => Q (yt.2, yt.1)) := by
  have hQ_swap_nn : ∀ yt : Y × ZMod 2, 0 ≤ Q (yt.2, yt.1) := fun yt => hQ_nn (yt.2, yt.1)
  have hQ_swap_sum : ∑ yt : Y × ZMod 2, Q (yt.2, yt.1) = 1 := by
    rw [← hQ_sum]; exact Fintype.sum_equiv (Equiv.prodComm Y (ZMod 2)) _ _ (fun _ => rfl)
  rw [finMutualInfo_swap _ hQ_swap_nn hQ_swap_sum]
  unfold finMutualInfo
  -- H(T) = 1
  have hHT : finEntropy (fun t : ZMod 2 => ∑ y : Y, Q (t, y)) = 1 := by
    simp_rw [hT_unif]
    have h1 := finEntropy_bernoulli_zmod2 (p := 1 / 2) (by norm_num) (by norm_num)
    rw [InfoTheory.Known.binaryEntropy_half] at h1
    convert h1 using 2; ext b; split_ifs <;> norm_num
  rw [hHT]
  -- H(T | Y) = ∑ y, p(y) * h₂(Q(f y, y) / p(y)) ≤ h₂(∑ y, Q(f y, y)) ≤ h₂(1/2 + η)
  set pY : Y → ℝ := fun y => ∑ t : ZMod 2, Q (t, y)
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun t _ => hQ_nn (t, y)
  have hpY_sum : ∑ y : Y, pY y = 1 := by
    dsimp [pY]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hQ_sum
  have hcond_eq : finCondEntropy Q =
      ∑ y : Y, if pY y = 0 then 0 else pY y * InfoTheory.binaryEntropy (Q (f y, y) / pY y) := by
    unfold finCondEntropy
    refine Finset.sum_congr rfl fun y _ => ?_
    change (if pY y = 0 then 0 else pY y * finEntropy (fun t : ZMod 2 => Q (t, y) / pY y)) = _
    by_cases hp0 : pY y = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceIte]
      congr 1
      have hp_pos : 0 < pY y := lt_of_le_of_ne (hpY_nn y) (Ne.symm hp0)
      have hsum_t : Q (0, y) / pY y + Q (1, y) / pY y = 1 := by
        rw [← add_div, show Q (0, y) + Q (1, y) = pY y by dsimp [pY]; rw [sum_zmod2], div_self hp0]
      unfold finEntropy InfoTheory.binaryEntropy
      rw [sum_zmod2]
      rcases zmod2_zero_or_one (f y) with hf | hf
      · rw [hf, show 1 - Q (0, y) / pY y = Q (1, y) / pY y by linarith]
      · rw [hf, show 1 - Q (1, y) / pY y = Q (0, y) / pY y by linarith, add_comm]
  rw [hcond_eq]
  -- Apply Jensen's inequality for concave binaryEntropy
  let qY : Y → ℝ := fun y => if pY y = 0 then 1 / 2 else Q (f y, y) / pY y
  have hqY_mem : ∀ y ∈ (Finset.univ : Finset Y), qY y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y _
    dsimp [qY]
    by_cases hp0 : pY y = 0
    · simp [hp0]; norm_num
    · simp only [hp0, ↓reduceIte]
      have hp_pos : 0 < pY y := lt_of_le_of_ne (hpY_nn y) (Ne.symm hp0)
      have hle : Q (f y, y) ≤ pY y := by
        dsimp [pY]; exact Finset.single_le_sum (fun t _ => hQ_nn (t, y)) (Finset.mem_univ (f y))
      exact ⟨div_nonneg (hQ_nn _) hp_pos.le, (div_le_one hp_pos).mpr hle⟩
  have hsum_eq : (∑ y : Y, if pY y = 0 then 0 else pY y * InfoTheory.binaryEntropy (Q (f y, y) / pY y)) =
      ∑ y : Y, pY y * InfoTheory.binaryEntropy (qY y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [qY]; by_cases hp0 : pY y = 0 <;> simp [hp0]
  have havg_eq : ∑ y : Y, pY y * qY y = ∑ y : Y, Q (f y, y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [qY]
    by_cases hp0 : pY y = 0
    · simp only [hp0, ↓reduceIte, zero_mul]
      have hle : Q (f y, y) ≤ pY y := by
        dsimp [pY]; exact Finset.single_le_sum (fun t _ => hQ_nn (t, y)) (Finset.mem_univ (f y))
      linarith [hQ_nn (f y, y)]
    · simp only [hp0, ↓reduceIte]; exact mul_div_cancel₀ _ hp0
  have hjensen := concaveOn_binaryEntropy.le_map_sum (t := Finset.univ)
    (fun y _ => hpY_nn y) hpY_sum hqY_mem
  simp only [smul_eq_mul] at hjensen
  rw [hsum_eq]
  rw [havg_eq] at hjensen
  -- Monotonicity of binaryEntropy on [1/2, 1]: h₂(∑ Q(f y, y)) ≤ h₂(1/2 + η)
  have hp_le1 : ∑ y : Y, Q (f y, y) ≤ 1 := by
    calc ∑ y : Y, Q (f y, y) ≤ ∑ y : Y, pY y := Finset.sum_le_sum fun y _ =>
            Finset.single_le_sum (fun t _ => hQ_nn (t, y)) (Finset.mem_univ (f y))
      _ = 1 := hpY_sum
  have hmono : InfoTheory.binaryEntropy (∑ y : Y, Q (f y, y)) ≤ InfoTheory.binaryEntropy (1 / 2 + η) := by
    have hsymm : ∀ u : ℝ, InfoTheory.binaryEntropy u = InfoTheory.binaryEntropy (1 - u) := fun u => by
      unfold InfoTheory.binaryEntropy; rw [sub_sub_cancel]; ring
    rw [hsymm (∑ y : Y, Q (f y, y)), hsymm (1 / 2 + η)]
    exact binaryEntropy_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- For a binary linear view `gV : Fin m → (Fin k → ZMod 2)` with `target ≠ 0`, the mutual
information `I(Z; T)` under `BEC(1 - s)^⊗m` equals the spanning probability
`retainExpectation univ s (1_{InColumnSpan gV target})`. -/
lemma bec_mutualInfo_eq_span_prob {m k : ℕ} (gV : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (htarget : target ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let P : ZMod 2 × (Fin m → ZMod 2) → ℝ := fun tx =>
      ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
        dot2 x target = tx.1 ∧ (fun r => dot2 x (gV r)) = tx.2)).card : ℝ)
    let PZ : (Fin m → Option (ZMod 2)) × ZMod 2 → ℝ := fun zt =>
      ∑ xV : Fin m → ZMod 2, P (zt.2, xV) * becProdKernel s xV zt.1
    finMutualInfo PZ =
      retainExpectation (Finset.univ : Finset (Fin m)) s
        (fun S => if InColumnSpan gV target S then 1 else 0) := by
  intro P PZ
  -- Rewrite PZ(z, t) directly as a sum over x : Fin k → ZMod 2
  have hPZ_eq : ∀ (z : Fin m → Option (ZMod 2)) (t : ZMod 2),
      PZ (z, t) = ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2,
        if dot2 x target = t then becProdKernel s (fun r => dot2 x (gV r)) z else 0 := by
    intro z t
    dsimp [PZ, P]
    have h1 : ∀ xV : Fin m → ZMod 2,
        ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x target = t ∧ (fun r => dot2 x (gV r)) = xV)).card : ℝ) * becProdKernel s xV z =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x target = t ∧ (fun r => dot2 x (gV r)) = xV), becProdKernel s (fun r => dot2 x (gV r)) z := by
      intro xV
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x target = t ∧ (fun r => dot2 x (gV r)) = xV), becProdKernel s (fun r => dot2 x (gV r)) z =
          ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x target = t ∧ (fun r => dot2 x (gV r)) = xV)).card : ℝ) * becProdKernel s xV z := by
        rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2],
            Finset.sum_const, nsmul_eq_mul]
      rw [hcongr, mul_assoc]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := fun x : Fin k → ZMod 2 => (fun r => dot2 x (gV r)))
      (fun _ _ => Finset.mem_univ _) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun xV _ => ?_
    congr 1; ext x; simp [and_comm]
  have hbec_nn : ∀ (xV : Fin m → ZMod 2) (z : Fin m → Option (ZMod 2)), 0 ≤ becProdKernel s xV z :=
    fun xV z => Finset.prod_nonneg fun r _ => by
      unfold becKernel
      cases z r with
      | none => linarith
      | some _ => dsimp only; split_ifs <;> linarith
  have hbec_sum : ∀ xV : Fin m → ZMod 2, ∑ z : Fin m → Option (ZMod 2), becProdKernel s xV z = 1 := by
    intro xV
    unfold becProdKernel
    rw [← Fintype.prod_sum (fun r z => becKernel s (xV r) z)]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [Fintype.sum_option, sum_zmod2]
    unfold becKernel
    rcases zmod2_zero_or_one (xV r) with h | h <;> simp [h] <;> ring
  have hPZ_nn : ∀ zt, 0 ≤ PZ zt := fun zt => by
    rw [hPZ_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs; exact hbec_nn _ _; exact le_rfl)
  -- Marginal of T is uniform Bern(1/2) because target ≠ 0
  have hT_unif : ∀ t : ZMod 2, ∑ z : Fin m → Option (ZMod 2), PZ (z, t) = 1 / 2 := by
    intro t
    simp_rw [hPZ_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin k → ZMod 2,
        (∑ z : Fin m → Option (ZMod 2), if dot2 x target = t then becProdKernel s (fun r => dot2 x (gV r)) z else 0) =
        if dot2 x target = t then 1 else 0 := fun x => by
      split_ifs with h
      · exact hbec_sum _
      · exact Finset.sum_const_zero
    simp_rw [hinner]
    -- Count of x with dot2 x target = t is 2^k / 2
    have hsum_sign := sum_zmod2Sign_dot2 target
    rw [if_neg htarget] at hsum_sign
    have hsum01 : (∑ x : Fin k → ZMod 2, if dot2 x target = 0 then (1 : ℝ) else 0) +
        (∑ x : Fin k → ZMod 2, if dot2 x target = 1 then (1 : ℝ) else 0) = (2 : ℝ) ^ k := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x : Fin k → ZMod 2,
          (if dot2 x target = 0 then (1 : ℝ) else 0) + (if dot2 x target = 1 then 1 else 0) = 1 := by
        intro x; rcases zmod2_zero_or_one (dot2 x target) with h | h <;> simp [h]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hdiff01 : (∑ x : Fin k → ZMod 2, if dot2 x target = 0 then (1 : ℝ) else 0) -
        (∑ x : Fin k → ZMod 2, if dot2 x target = 1 then (1 : ℝ) else 0) = 0 := by
      calc (∑ x : Fin k → ZMod 2, if dot2 x target = 0 then (1 : ℝ) else 0) -
            (∑ x : Fin k → ZMod 2, if dot2 x target = 1 then (1 : ℝ) else 0)
          = ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              unfold zmod2Sign
              rcases zmod2_zero_or_one (dot2 x target) with h | h <;>
                simp [h, (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)]
        _ = 0 := hsum_sign
    rcases zmod2_zero_or_one t with rfl | rfl
    · have hc : (∑ x : Fin k → ZMod 2, if dot2 x target = 0 then (1 : ℝ) else 0) = (2 : ℝ) ^ k / 2 := by linarith
      rw [hc]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
    · have hc : (∑ x : Fin k → ZMod 2, if dot2 x target = 1 then (1 : ℝ) else 0) = (2 : ℝ) ^ k / 2 := by linarith
      rw [hc]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hPZ_sum : ∑ zt, PZ zt = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hT_unif, sum_zmod2]; norm_num
  rw [finMutualInfo_swap PZ hPZ_nn hPZ_sum]
  unfold finMutualInfo
  have hHT : finEntropy (fun t : ZMod 2 => ∑ z, PZ (z, t)) = 1 := by
    simp_rw [hT_unif]
    have h1 := finEntropy_bernoulli_zmod2 (p := 1 / 2) (by norm_num) (by norm_num)
    rw [InfoTheory.Known.binaryEntropy_half] at h1
    convert h1 using 2; ext b; split_ifs <;> norm_num
  rw [hHT]
  -- Evaluate finCondEntropy (fun tz => PZ (tz.2, tz.1)) = ∑ z, p(z) * (if InColumnSpan gV target (dom z) then 0 else 1)
  have hcond : finCondEntropy (fun tz : ZMod 2 × (Fin m → Option (ZMod 2)) => PZ (tz.2, tz.1)) =
      ∑ z : Fin m → Option (ZMod 2),
        (∑ t : ZMod 2, PZ (z, t)) *
          (if InColumnSpan gV target (Finset.univ.filter (fun r => (z r).isSome)) then 0 else 1) := by
    unfold finCondEntropy
    refine Finset.sum_congr rfl fun z _ => ?_
    set pz := ∑ t : ZMod 2, PZ (z, t)
    set Sz := Finset.univ.filter (fun r : Fin m => (z r).isSome)
    by_cases hp0 : pz = 0
    · simp [pz, hp0]
    · simp only [hp0, ↓reduceIte]
      congr 1
      by_cases hsp : InColumnSpan gV target Sz
      · rw [if_pos hsp]
        -- When target ∈ span(gV, Sz), dot2 x target is determined by z on all x with becProdKernel ≠ 0!
        obtain ⟨R, hRS, hRsum⟩ := (inColumnSpan_iff_exists_recovery gV target Sz).mp hsp
        let t0 : ZMod 2 := ∑ r ∈ R, (z r).getD 0
        have hzero_other : ∀ t : ZMod 2, t ≠ t0 → PZ (z, t) = 0 := by
          intro t hne
          rw [hPZ_eq]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
          split_ifs with hxt
          · -- If any r ∈ R has dot2 x (gV r) ≠ (z r).getD 0, then becProdKernel = 0
            by_cases hall : ∀ r ∈ R, dot2 x (gV r) = (z r).getD 0
            · exfalso
              have hdet : dot2 x target = t0 := by
                rw [← hRsum]
                have hlin : dot2 x (∑ r ∈ R, gV r) = ∑ r ∈ R, dot2 x (gV r) := by
                  unfold dot2
                  simp_rw [Finset.sum_apply, Finset.mul_sum]
                  exact Finset.sum_comm
                rw [hlin]
                exact Finset.sum_congr rfl fun r hr => hall r hr
              exact hne (hxt.symm.trans hdet)
            · push Not at hall
              obtain ⟨r, hrR, hneq⟩ := hall
              have hrS : r ∈ Sz := hRS hrR
              have hsome : (z r).isSome = true := (Finset.mem_filter.mp hrS).2
              unfold becProdKernel
              refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
              cases hzr : z r with
              | none => simp [hzr] at hsome
              | some v =>
                simp only [hzr, Option.getD_some] at hneq
                simp [becKernel, Ne.symm hneq]
          · rfl
        -- Hence PZ(z, t0) = pz and PZ(z, 1 + t0) = 0, so finEntropy = 0!
        have hpz_t0 : PZ (z, t0) = pz := by
          dsimp [pz]; rw [sum_zmod2]
          rcases zmod2_zero_or_one t0 with ht0 | ht0
          · rw [ht0, hzero_other 1 (by rw [ht0]; decide), add_zero]
          · rw [ht0, hzero_other 0 (by rw [ht0]; decide), zero_add]
        unfold finEntropy
        rw [sum_zmod2]; dsimp only
        rcases zmod2_zero_or_one t0 with ht0 | ht0
        · rw [ht0] at hpz_t0
          rw [hpz_t0, div_self hp0, hzero_other 1 (by rw [ht0]; decide), zero_div]
          simp [InfoTheory.negPLogP, InfoTheory.log2]
        · rw [ht0] at hpz_t0
          rw [hpz_t0, div_self hp0, hzero_other 0 (by rw [ht0]; decide), zero_div]
          simp [InfoTheory.negPLogP, InfoTheory.log2]
      · rw [if_neg hsp]
        -- When target ∉ span(gV, Sz), involution x ↦ x + u gives PZ(z, 0) = PZ(z, 1) = pz / 2
        rw [inColumnSpan_iff_forall_ortho] at hsp
        push Not at hsp
        obtain ⟨u, hu_ortho, hu_target⟩ := hsp
        have hu1 : dot2 u target = 1 := zmod2_eq_one_of_ne_zero hu_target
        have heq01 : PZ (z, 0) = PZ (z, 1) := by
          rw [hPZ_eq, hPZ_eq]
          congr 1
          refine (Equiv.sum_comp (Equiv.addRight u) _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
          have hdot_t : dot2 (x + u) target = 0 ↔ dot2 x target = 1 := by
            rw [dot2_add_left, hu1]
            rcases zmod2_zero_or_one (dot2 x target) with h | h <;>
              simp [h, (by decide : (1 : ZMod 2) + 1 = 0)]
          have hker : becProdKernel s (fun r => dot2 (x + u) (gV r)) z =
              becProdKernel s (fun r => dot2 x (gV r)) z := by
            unfold becProdKernel
            refine Finset.prod_congr rfl fun r _ => ?_
            cases hzr : z r with
            | none => rfl
            | some v =>
              have hrS : r ∈ Sz := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simp [hzr]⟩
              have hu0 : dot2 u (gV r) = 0 := hu_ortho r hrS
              dsimp only
              rw [dot2_add_left, hu0, add_zero]
          simp only [Equiv.coe_addRight, hdot_t, hker]
        have hpz_half : PZ (z, 0) / pz = 1 / 2 ∧ PZ (z, 1) / pz = 1 / 2 := by
          have hsum : PZ (z, 0) + PZ (z, 1) = pz := by dsimp [pz]; rw [sum_zmod2]
          constructor <;> [ (rw [show PZ (z, 0) = pz / 2 by linarith]); (rw [show PZ (z, 1) = pz / 2 by linarith]) ] <;>
            field_simp [hp0]
        unfold finEntropy
        rw [sum_zmod2]; dsimp only
        rw [hpz_half.1, hpz_half.2]
        have h1 := InfoTheory.Known.binaryEntropy_half
        unfold InfoTheory.binaryEntropy at h1
        norm_num at h1 ⊢
        linarith
  rw [hcond]
  -- Now evaluate 1 - ∑ z, (∑ t, PZ(z, t)) * (if InColumnSpan(Sz) then 0 else 1) = retainExpectation univ s (1_{InColumnSpan})
  have hmarg_S : ∀ S : Finset (Fin m),
      ∑ z ∈ Finset.univ.filter (fun z : Fin m → Option (ZMod 2) => Finset.univ.filter (fun r => (z r).isSome) = S),
        (∑ t : ZMod 2, PZ (z, t)) = ∏ r : Fin m, if r ∈ S then s else 1 - s := by
    intro S
    have hsum_t : ∀ z, ∑ t : ZMod 2, PZ (z, t) =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, becProdKernel s (fun r => dot2 x (gV r)) z := by
      intro z
      simp_rw [hPZ_eq, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]
      rcases zmod2_zero_or_one (dot2 x target) with h | h <;> simp [h]
    simp_rw [hsum_t, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_x : ∀ x : Fin k → ZMod 2,
        (∑ z ∈ Finset.univ.filter (fun z : Fin m → Option (ZMod 2) =>
            Finset.univ.filter (fun r => (z r).isSome) = S),
          becProdKernel s (fun r => dot2 x (gV r)) z) = ∏ r : Fin m, if r ∈ S then s else 1 - s := by
      intro x
      -- Only z_x (defined by some (dot2 x (gV r)) on S, none off S) has nonzero becProdKernel!
      let zx : Fin m → Option (ZMod 2) := fun r => if r ∈ S then some (dot2 x (gV r)) else none
      have hzx_mem : zx ∈ Finset.univ.filter (fun z : Fin m → Option (ZMod 2) =>
          Finset.univ.filter (fun r => (z r).isSome) = S) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext r; simp [zx]
      rw [Finset.sum_eq_single zx]
      · unfold becProdKernel
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r ∈ S <;> simp [zx, hr, becKernel]
      · intro z hz hne
        have hdom := (Finset.mem_filter.mp hz).2
        have hex_diff : ∃ r : Fin m, z r ≠ zx r := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨r, hr⟩ := hex_diff
        unfold becProdKernel
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        by_cases hrS : r ∈ S
        · have hsome : (z r).isSome = true := by
            have : r ∈ Finset.univ.filter (fun r => (z r).isSome) := hdom.symm ▸ hrS
            exact (Finset.mem_filter.mp this).2
          cases hzr : z r with
          | none => simp [hzr] at hsome
          | some v =>
            have hne_v : v ≠ dot2 x (gV r) := fun heq => hr (by simp [zx, hrS, hzr, heq])
            simp [becKernel, hne_v]
        · have hnone : (z r).isSome = false := by
            by_contra htrue
            have htrue' : (z r).isSome = true := Bool.eq_true_of_not_eq_false htrue
            have : r ∈ S := hdom ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, htrue'⟩
            exact hrS this
          cases hzr : z r with
          | none => exact absurd (by simp [zx, hrS, hzr]) hr
          | some v => simp [hzr] at hnone
      · intro h; exact absurd hzx_mem h
    simp_rw [hinner_x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  -- Sum over S ∈ univ.powerset
  have hfiber :
      (∑ z : Fin m → Option (ZMod 2), (∑ t : ZMod 2, PZ (z, t)) *
        (if InColumnSpan gV target (Finset.univ.filter (fun r => (z r).isSome)) then 0 else 1)) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ r : Fin m, if r ∈ S then s else 1 - s) * (if InColumnSpan gV target S then 0 else 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : Fin m → Option (ZMod 2) => Finset.univ.filter (fun r => (z r).isSome))
      (t := (Finset.univ : Finset (Fin m)).powerset) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcongr : ∀ z ∈ Finset.univ.filter (fun z : Fin m → Option (ZMod 2) =>
        Finset.univ.filter (fun r => (z r).isSome) = S),
        (∑ t : ZMod 2, PZ (z, t)) *
          (if InColumnSpan gV target (Finset.univ.filter (fun r => (z r).isSome)) then 0 else 1) =
        (∑ t : ZMod 2, PZ (z, t)) * (if InColumnSpan gV target S then 0 else 1) := fun z hz => by
      rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hmarg_S S]
  rw [hfiber]
  unfold retainExpectation
  have hone : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      (∏ r : Fin m, if r ∈ S then s else 1 - s) = 1 := by
    simpa [retainExpectation] using
      retainExpectation_const_one (Finset.univ : Finset (Fin m)) s
  have hadd : (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ r : Fin m, if r ∈ S then s else 1 - s) * (if InColumnSpan gV target S then 0 else 1)) +
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ r : Fin m, if r ∈ S then s else 1 - s) * (if InColumnSpan gV target S then 1 else 0)) = 1 := by
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← hone]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  linarith

/-- **Nonadaptive single-view extraction:** Given a nonadaptive `q`-query `(δ, ε)`-corrector,
target `i` with `g i ≠ 0`, forbidden set `H` with `|H| ≤ (δ - α) n / 2`, and
`2 exp(-(δ - α)² n / 2) ≤ ε`, there exists a view `V ⊆ [n] \ H` of size `|V| ≤ q` with
`BEC(1 - (1 - 2α)²)` spanning probability at least `1 - h₂(1/2 + ε/2) > 0`. -/
theorem extract_view_nonadaptive {n k q : ℕ} (hn : 1 ≤ n)
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (g : Fin n → (Fin k → ZMod 2)) (hg : ∀ x, encodeCol g x ∈ C)
    {δ ε α : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (dec : NonadaptiveCorrector C q δ ε) (i : Fin n) (hgi : g i ≠ 0)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ (δ - α) * (n : ℝ) / 2)
    (htail : 2 * Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) ≤ ε) :
    ∃ V : Finset (Fin n), Disjoint V H ∧ V.card ≤ q ∧
      1 - InfoTheory.binaryEntropy (1 / 2 + ε / 2) ≤
        retainExpectation V ((1 - 2 * α) ^ 2)
          (fun S => if InColumnSpan g (g i) S then 1 else 0) := by
  letI := dec.instFintype i
  -- Step 1: Unconditional success probability ≥ (1/2 + ε)(1 - τ) ≥ 1/2 + ε/2
  set τ := ∑ e : Fin n → ZMod 2,
    if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then errProb H α e else 0
  have hτ_le : τ ≤ Real.exp (-((δ - α) ^ 2 / 2) * (n : ℝ)) :=
    errProb_tail_le hn H hα0.le hαδ (by linarith) hH
  have hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun e _ => by
    split_ifs; exact errProb_nonneg H hα0.le (by linarith) e; exact le_rfl
  have havg_succ : 1 / 2 + ε / 2 ≤
      ∑ ω : dec.Ω i, (dec.μ i).prob ω *
        (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = dot2 x (g i)
          then errProb H α e else 0) := by
    -- Swap ∑ ω inside ∑ x ∑ e
    have hswap :
        (∑ ω : dec.Ω i, (dec.μ i).prob ω *
          (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
            if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = dot2 x (g i)
            then errProb H α e else 0)) =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e *
            (∑ ω : dec.Ω i, if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = encodeCol g x i
              then (dec.μ i).prob ω else 0) := by
      simp_rw [mul_left_comm _ ((2 : ℝ) ^ k)⁻¹, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hci : encodeCol g x i = dot2 x (g i) := rfl
      rw [hci]; split_ifs <;> ring
    rw [hswap]
    have hx_lb : ∀ x : Fin k → ZMod 2,
        (1 / 2 + ε) * (1 - τ) ≤ ∑ e : Fin n → ZMod 2, errProb H α e *
          (∑ ω : dec.Ω i, if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = encodeCol g x i
            then (dec.μ i).prob ω else 0) := by
      intro x
      have hpt : ∀ e : Fin n → ZMod 2,
          (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then 0
            else (1 / 2 + ε) * errProb H α e) ≤
          errProb H α e *
            (∑ ω : dec.Ω i, if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = encodeCol g x i
              then (dec.μ i).prob ω else 0) := by
        intro e
        have hnn := errProb_nonneg H hα0.le (by linarith) e
        split_ifs with hbad
        · exact mul_nonneg hnn (Finset.sum_nonneg fun ω _ => by split_ifs; exact (dec.μ i).nonneg ω; exact le_rfl)
        · push Not at hbad
          have hdist : (InfoTheory.hammingDistVec (encodeCol g x) (encodeCol g x + e) : ℝ) ≤ δ * (n : ℝ) := by
            have heq : InfoTheory.hammingDistVec (encodeCol g x) (encodeCol g x + e) =
                InfoTheory.PaperProofs.LccCosetPivotal.wt e := by
              unfold InfoTheory.hammingDistVec InfoTheory.PaperProofs.LccCosetPivotal.wt
              congr 1; ext j; simp
            rw [heq]; exact hbad
          have hcorr := dec.correct (encodeCol g x) (hg x) (encodeCol g x + e) hdist i
          nlinarith
      have hsum_lb : ∑ e : Fin n → ZMod 2,
          (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then 0
            else (1 / 2 + ε) * errProb H α e) = (1 / 2 + ε) * (1 - τ) := by
        have h1 : ∀ e : Fin n → ZMod 2,
            (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then 0
              else (1 / 2 + ε) * errProb H α e) =
            (1 / 2 + ε) * errProb H α e - (1 / 2 + ε) *
              (if δ * (n : ℝ) < (InfoTheory.PaperProofs.LccCosetPivotal.wt e : ℝ) then errProb H α e else 0) := by
          intro e; split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, errProb_sum_one, mul_one]
        dsimp [τ]; ring
      exact hsum_lb ▸ Finset.sum_le_sum fun e _ => hpt e
    have havg : (1 / 2 + ε) * (1 - τ) ≤
        ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          errProb H α e *
            (∑ ω : dec.Ω i, if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = encodeCol g x i
              then (dec.μ i).prob ω else 0) := by
      calc (1 / 2 + ε) * (1 - τ)
          = ((2 : ℝ) ^ k)⁻¹ * ∑ _x : Fin k → ZMod 2, (1 / 2 + ε) * (1 - τ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx_lb x) (by positivity)
    nlinarith
  -- Step 2: Pick a seed ω achieving success ≥ 1/2 + ε/2
  have hex_ω : ∃ ω : dec.Ω i, 1 / 2 + ε / 2 ≤
      ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = dot2 x (g i)
        then errProb H α e else 0 := by
    by_contra hno; push Not at hno
    have hω_pos : ∃ ω : dec.Ω i, 0 < (dec.μ i).prob ω := by
      by_contra h0; push Not at h0
      have : ∑ ω : dec.Ω i, (dec.μ i).prob ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) ((dec.μ i).nonneg ω)
      linarith [(dec.μ i).sum_one]
    obtain ⟨ω₀, hω₀⟩ := hω_pos
    have hlt := Finset.sum_lt_sum
      (fun ω _ => mul_le_mul_of_nonneg_left (hno ω).le ((dec.μ i).nonneg ω))
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hno ω₀) hω₀⟩
    rw [← Finset.sum_mul, (dec.μ i).sum_one, one_mul] at hlt
    linarith
  obtain ⟨ω, hω_succ⟩ := hex_ω
  -- Step 3: Set V = image(queries i ω) \ H; average over y_H to get deterministic f : (Fin V.card → ZMod 2) → ZMod 2
  set V : Finset (Fin n) := (Finset.univ.image (dec.queries i ω)) \ H
  let eV : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let gV : Fin V.card → (Fin k → ZMod 2) := fun r => g (eV r).1
  -- Joint distribution P_{T, X_V} and channel output PY_{Y_V, T}
  let P : ZMod 2 × (Fin V.card → ZMod 2) → ℝ := fun tx =>
    ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
      dot2 x (g i) = tx.1 ∧ (fun r => dot2 x (gV r)) = tx.2)).card : ℝ)
  let PY : (Fin V.card → ZMod 2) × ZMod 2 → ℝ := fun yt =>
    ∑ xV : Fin V.card → ZMod 2, P (yt.2, xV) * bscProdKernel α xV yt.1
  let PZ : (Fin V.card → Option (ZMod 2)) × ZMod 2 → ℝ := fun zt =>
    ∑ xV : Fin V.card → ZMod 2, P (zt.2, xV) * becProdKernel ((1 - 2 * α) ^ 2) xV zt.1
  -- Rewrite PY(yV, t) as sum over x : Fin k → ZMod 2
  have hPY_eq : ∀ (yV : Fin V.card → ZMod 2) (t : ZMod 2),
      PY (yV, t) = ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2,
        if dot2 x (g i) = t then bscProdKernel α (fun r => dot2 x (gV r)) yV else 0 := by
    intro yV t
    dsimp [PY, P]
    have h1 : ∀ xV : Fin V.card → ZMod 2,
        ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x (g i) = t ∧ (fun r => dot2 x (gV r)) = xV)).card : ℝ) * bscProdKernel α xV yV =
        ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x (g i) = t ∧ (fun r => dot2 x (gV r)) = xV), bscProdKernel α (fun r => dot2 x (gV r)) yV := by
      intro xV
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x (g i) = t ∧ (fun r => dot2 x (gV r)) = xV), bscProdKernel α (fun r => dot2 x (gV r)) yV =
          ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x (g i) = t ∧ (fun r => dot2 x (gV r)) = xV)).card : ℝ) * bscProdKernel α xV yV := by
        rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2],
            Finset.sum_const, nsmul_eq_mul]
      rw [hcongr, mul_assoc]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    symm
    refine (Finset.sum_fiberwise_of_maps_to (g := fun x : Fin k → ZMod 2 => (fun r => dot2 x (gV r)))
      (fun _ _ => Finset.mem_univ _) _).symm.trans ?_
    refine Finset.sum_congr rfl fun xV _ => ?_
    congr 1; ext x; simp [and_comm]
  -- Marginalize the success probability of ω over coordinates outside V ∪ H and over y_H ∈ (H → ZMod 2)
  let evalWith (yH : H → ZMod 2) (yV : Fin V.card → ZMod 2) : ZMod 2 :=
    dec.eval i ω (fun r =>
      let j := dec.queries i ω r
      if hjH : j ∈ H then yH ⟨j, hjH⟩
      else yV (eV.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, hjH⟩⟩))
  have hmarg_ω :
      (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = dot2 x (g i)
        then errProb H α e else 0) =
      ((2 : ℝ) ^ H.card)⁻¹ * ∑ yH : H → ZMod 2, ∑ yV : Fin V.card → ZMod 2,
        PY (yV, evalWith yH yV) := by
    -- For each fixed x, marginalize e into (yH, yV) by substituting y = encodeCol g x + e
    have hinner_x : ∀ x : Fin k → ZMod 2,
        (∑ e : Fin n → ZMod 2,
          if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = dot2 x (g i)
          then errProb H α e else 0) =
        ((2 : ℝ) ^ H.card)⁻¹ * ∑ yH : H → ZMod 2, ∑ yV : Fin V.card → ZMod 2,
          if evalWith yH yV = dot2 x (g i) then bscProdKernel α (fun r => dot2 x (gV r)) yV else 0 := by
      intro x
      -- Change variable y = encodeCol g x + e (bijection on Fin n → ZMod 2)
      have hsub_y : (∑ e : Fin n → ZMod 2,
            if dec.eval i ω (fun r => (encodeCol g x + e) (dec.queries i ω r)) = dot2 x (g i)
            then errProb H α e else 0) =
          ∑ y : Fin n → ZMod 2,
            if dec.eval i ω (fun r => y (dec.queries i ω r)) = dot2 x (g i)
            then ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (y j) else 0 := by
        refine (Equiv.sum_comp (Equiv.addLeft (encodeCol g x)) _).symm.trans (Finset.sum_congr rfl fun e _ => ?_)
        have hinv : encodeCol g x + (encodeCol g x + e) = e := by
          ext j; simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        simp only [Equiv.coe_addLeft, hinv]
        congr 1
        unfold errProb
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjH : j ∈ H
        · simp [hjH]
        · simp only [hjH, ↓reduceIte, bscKernel, Pi.add_apply, encodeCol]
          change (if dot2 x (g j) + e j = 1 then α else 1 - α) = if e j = dot2 x (g j) then 1 - α else α
          rcases zmod2_zero_or_one (dot2 x (g j)) with h | h <;>
          rcases zmod2_zero_or_one (e j) with he | he <;>
          rw [h, he] <;>
          simp [(by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
            (by decide : (0 : ZMod 2) ≠ 1)]
      rw [hsub_y]
      -- Partition y by (y|_H, y|_V)
      have hpart : ∀ (yH : H → ZMod 2) (yV : Fin V.card → ZMod 2),
          (∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 =>
              (fun j : H => y j.1) = yH ∧ (fun r : Fin V.card => y (eV r).1) = yV),
            ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (y j)) =
          ((2 : ℝ) ^ H.card)⁻¹ * bscProdKernel α (fun r => dot2 x (gV r)) yV := by
        intro yH yV
        set U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ (H ∪ V)
        let toY : (U → ZMod 2) → (Fin n → ZMod 2) := fun u j =>
          if hjH : j ∈ H then yH ⟨j, hjH⟩
          else if hjV : j ∈ V then yV (eV.symm ⟨j, hjV⟩)
          else u ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hjH, hjV]⟩⟩
        have hbij :
            (∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 =>
                (fun j : H => y j.1) = yH ∧ (fun r : Fin V.card => y (eV r).1) = yV),
              ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (y j)) =
            ∑ u : U → ZMod 2,
              ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (toY u j) := by
          refine Finset.sum_nbij' (fun y => fun j : U => y j.1) toY ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u _
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · ext ⟨j, hjH⟩; simp [toY, hjH]
            · ext r
              have hjV : (eV r).1 ∈ V := (eV r).2
              have hjH : (eV r).1 ∉ H := (Finset.mem_sdiff.mp hjV).2
              simp [toY, hjH, hjV]
          · intro y hy
            have ⟨hyH, hyV⟩ := (Finset.mem_filter.mp hy).2
            ext j; dsimp [toY]
            split_ifs with hjH hjV
            · exact (congrFun hyH ⟨j, hjH⟩).symm
            · have := congrFun hyV (eV.symm ⟨j, hjV⟩)
              simpa using this.symm
            · rfl
          · intro u _
            ext ⟨j, hjU⟩
            have hnot : j ∉ H ∧ j ∉ V := by
              have := (Finset.mem_sdiff.mp hjU).2
              simpa [Finset.mem_union] using this
            simp [toY, hnot.1, hnot.2]
          · intro y hy
            have ⟨hyH, hyV⟩ := (Finset.mem_filter.mp hy).2
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hjH : j ∈ H
            · simp [hjH]
            · by_cases hjV : j ∈ V
              · have := congrFun hyV (eV.symm ⟨j, hjV⟩)
                simp [toY, hjH, hjV, ← this]
              · simp [toY, hjH, hjV]
        rw [hbij]
        have huniv_eq : (Finset.univ : Finset (Fin n)) = H ∪ V ∪ U := by
          ext j; simp [U, Classical.em]
        have hdisj_HV : Disjoint H V := disjoint_sdiff_self_right
        have hdisj_HVU : Disjoint (H ∪ V) U := disjoint_sdiff_self_right
        have hprod_split : ∀ u : U → ZMod 2,
            (∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (toY u j)) =
            ((2 : ℝ) ^ H.card)⁻¹ * bscProdKernel α (fun r => dot2 x (gV r)) yV *
              (∏ j : U, bscKernel α (dot2 x (g j.1)) (u j)) := by
          intro u
          conv_lhs => rw [huniv_eq, Finset.prod_union hdisj_HVU, Finset.prod_union hdisj_HV]
          congr 1
          · congr 1
            · have h1 : (∏ j ∈ H, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (toY u j)) =
                  ∏ _j ∈ H, (1 / 2 : ℝ) := Finset.prod_congr rfl fun j hj => by simp [hj]
              rw [h1, Finset.prod_const, one_div, inv_pow]
            · rw [← Finset.prod_coe_sort V]
              refine (Fintype.prod_equiv eV _ _ fun r => ?_).symm
              have hjV : (eV r).1 ∈ V := (eV r).2
              have hjH : (eV r).1 ∉ H := (Finset.mem_sdiff.mp hjV).2
              simp [toY, hjH, hjV, gV]
          · rw [← Finset.prod_coe_sort U]
            refine Finset.prod_congr rfl fun ⟨j, hjU⟩ _ => ?_
            have hnot : j ∉ H ∧ j ∉ V := by
              have := (Finset.mem_sdiff.mp hjU).2
              simpa [Finset.mem_union] using this
            simp [toY, hnot.1, hnot.2]
        simp_rw [hprod_split, ← Finset.mul_sum]
        have hU_sum : ∑ u : U → ZMod 2, ∏ j : U, bscKernel α (dot2 x (g j.1)) (u j) = 1 := by
          rw [← Fintype.prod_sum (fun (j : U) (uj : ZMod 2) => bscKernel α (dot2 x (g j.1)) uj)]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [sum_zmod2]; unfold bscKernel
          rcases zmod2_zero_or_one (dot2 x (g j.1)) with h | h <;> simp [h] <;> ring
        rw [hU_sum, mul_one]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun y : Fin n → ZMod 2 => ((fun j : H => y j.1), (fun r : Fin V.card => y (eV r).1)))
        (t := (Finset.univ : Finset ((H → ZMod 2) × (Fin V.card → ZMod 2))))
        (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun yH _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yV _ => ?_
      have hcongr_ev : ∀ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 =>
            ((fun j : H => y j.1), (fun r : Fin V.card => y (eV r).1)) = (yH, yV)),
          dec.eval i ω (fun r => y (dec.queries i ω r)) = evalWith yH yV := by
        intro y hy
        have hpair := (Finset.mem_filter.mp hy).2
        have hyH : (fun j : H => y j.1) = yH := congrArg Prod.fst hpair
        have hyV : (fun r : Fin V.card => y (eV r).1) = yV := congrArg Prod.snd hpair
        dsimp [evalWith]; congr 1; ext r
        split_ifs with hjH
        · exact congrFun hyH ⟨dec.queries i ω r, hjH⟩
        · have := congrFun hyV (eV.symm ⟨dec.queries i ω r,
            Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, hjH⟩⟩)
          simpa using this
      have hfilt_eq : Finset.univ.filter (fun y : Fin n → ZMod 2 =>
            ((fun j : H => y j.1), (fun r : Fin V.card => y (eV r).1)) = (yH, yV)) =
          Finset.univ.filter (fun y : Fin n → ZMod 2 =>
            (fun j : H => y j.1) = yH ∧ (fun r : Fin V.card => y (eV r).1) = yV) := by
        ext y; simp [Prod.mk.injEq]
      by_cases hev : evalWith yH yV = dot2 x (g i)
      · rw [if_pos hev]
        have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 =>
              ((fun j : H => y j.1), (fun r : Fin V.card => y (eV r).1)) = (yH, yV)),
            (if dec.eval i ω (fun r => y (dec.queries i ω r)) = dot2 x (g i)
              then ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (y j) else 0) =
            ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else bscKernel α (dot2 x (g j)) (y j) := fun y hy => by
          rw [hcongr_ev y hy, if_pos hev]
        rw [Finset.sum_congr rfl h1, hfilt_eq, hpart yH yV]
      · rw [if_neg hev, mul_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [hcongr_ev y hy, if_neg hev]
    simp_rw [hinner_x, ← Finset.mul_sum, mul_left_comm ((2 : ℝ) ^ k)⁻¹]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun yH _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun yV _ => ?_
    rw [hPY_eq yV (evalWith yH yV)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : evalWith yH yV = dot2 x (g i)
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [hmarg_ω] at hω_succ
  -- Pick yH achieving ∑ yV, PY (yV, evalWith yH yV) ≥ 1/2 + ε/2
  have hex_yH : ∃ yH : H → ZMod 2, 1 / 2 + ε / 2 ≤ ∑ yV : Fin V.card → ZMod 2, PY (yV, evalWith yH yV) := by
    by_contra hno; push Not at hno
    have hlt : ∑ yH : H → ZMod 2, ∑ yV : Fin V.card → ZMod 2, PY (yV, evalWith yH yV) <
        ∑ _yH : H → ZMod 2, (1 / 2 + ε / 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun yH _ => hno yH
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < ((2 : ℝ) ^ H.card)⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    linarith
  obtain ⟨yH, hyH_succ⟩ := hex_yH
  -- Step 4: Binary Fano + Lemma 7 (lessNoisy_tensorization) + bec_mutualInfo_eq_span_prob
  have hP_nn : ∀ tx, 0 ≤ P tx := fun tx => mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hP_sum : ∑ tx, P tx = 1 := by
    dsimp [P]
    rw [← Finset.mul_sum]
    have hcard : (∑ tx : ZMod 2 × (Fin V.card → ZMod 2),
        ((Finset.univ.filter (fun x : Fin k → ZMod 2 =>
          dot2 x (g i) = tx.1 ∧ (fun r => dot2 x (gV r)) = tx.2)).card : ℝ)) = (2 : ℝ) ^ k := by
      have hnat : ∑ tx : ZMod 2 × (Fin V.card → ZMod 2),
          (Finset.univ.filter (fun x : Fin k → ZMod 2 =>
            dot2 x (g i) = tx.1 ∧ (fun r => dot2 x (gV r)) = tx.2)).card =
          (Finset.univ : Finset (Fin k → ZMod 2)).card := by
        have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin k → ZMod 2)))
          (t := (Finset.univ : Finset (ZMod 2 × (Fin V.card → ZMod 2))))
          (g := fun x : Fin k → ZMod 2 => (dot2 x (g i), fun r => dot2 x (gV r)))
        simp only [Finset.mem_univ, Finset.filter_true] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun tx _ => ?_
        congr 1
      rw [← Nat.cast_sum, hnat, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
      norm_cast
    rw [hcard]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hbsc_nn : ∀ (xV yV : Fin V.card → ZMod 2), 0 ≤ bscProdKernel α xV yV := fun xV yV =>
    Finset.prod_nonneg fun r _ => by unfold bscKernel; split_ifs <;> linarith
  have hbsc_sum : ∀ xV : Fin V.card → ZMod 2, ∑ yV : Fin V.card → ZMod 2, bscProdKernel α xV yV = 1 := by
    intro xV; unfold bscProdKernel
    rw [← Fintype.prod_sum (fun r y => bscKernel α (xV r) y)]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [sum_zmod2]; unfold bscKernel
    rcases zmod2_zero_or_one (xV r) with h | h <;> simp [h] <;> ring
  have hQ_nn : ∀ ty : ZMod 2 × (Fin V.card → ZMod 2), 0 ≤ PY (ty.2, ty.1) := fun ty =>
    Finset.sum_nonneg fun xV _ => mul_nonneg (hP_nn _) (hbsc_nn _ _)
  have hT_unif : ∀ t : ZMod 2, ∑ yV : Fin V.card → ZMod 2, PY (yV, t) = 1 / 2 := by
    intro t
    simp_rw [hPY_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin k → ZMod 2,
        (∑ yV : Fin V.card → ZMod 2, if dot2 x (g i) = t then bscProdKernel α (fun r => dot2 x (gV r)) yV else 0) =
        if dot2 x (g i) = t then 1 else 0 := fun x => by
      split_ifs with h; exact hbsc_sum _; exact Finset.sum_const_zero
    simp_rw [hinner]
    have hsum_sign := sum_zmod2Sign_dot2 (g i)
    rw [if_neg hgi] at hsum_sign
    have hsum01 : (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 0 then (1 : ℝ) else 0) +
        (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 1 then (1 : ℝ) else 0) = (2 : ℝ) ^ k := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x : Fin k → ZMod 2,
          (if dot2 x (g i) = 0 then (1 : ℝ) else 0) + (if dot2 x (g i) = 1 then 1 else 0) = 1 := by
        intro x; rcases zmod2_zero_or_one (dot2 x (g i)) with h | h <;> simp [h]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hdiff01 : (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 0 then (1 : ℝ) else 0) -
        (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 1 then (1 : ℝ) else 0) = 0 := by
      calc (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 0 then (1 : ℝ) else 0) -
            (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 1 then (1 : ℝ) else 0)
          = ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x (g i)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              unfold zmod2Sign
              rcases zmod2_zero_or_one (dot2 x (g i)) with h | h <;>
                simp [h, (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)]
        _ = 0 := hsum_sign
    rcases zmod2_zero_or_one t with rfl | rfl
    · have hc : (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 0 then (1 : ℝ) else 0) = (2 : ℝ) ^ k / 2 := by linarith
      rw [hc]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
    · have hc : (∑ x : Fin k → ZMod 2, if dot2 x (g i) = 1 then (1 : ℝ) else 0) = (2 : ℝ) ^ k / 2 := by linarith
      rw [hc]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hQ_sum : ∑ ty : ZMod 2 × (Fin V.card → ZMod 2), PY (ty.2, ty.1) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hT_unif, sum_zmod2]; norm_num
  have hfano := binary_fano_from_estimator (fun ty : ZMod 2 × (Fin V.card → ZMod 2) => PY (ty.2, ty.1))
    hQ_nn hQ_sum hT_unif (evalWith yH) (by linarith) (by linarith) hyH_succ
  have hln := lessNoisy_tensorization V.card P hP_nn hP_sum hα0 (by linarith)
  have hbec := bec_mutualInfo_eq_span_prob gV (g i) hgi (s := (1 - 2 * α) ^ 2) (sq_nonneg _) (by nlinarith)
  have hret_eq : retainExpectation (Finset.univ : Finset (Fin V.card)) ((1 - 2 * α) ^ 2)
      (fun S => if InColumnSpan gV (g i) S then 1 else 0) =
      retainExpectation V ((1 - 2 * α) ^ 2) (fun S => if InColumnSpan g (g i) S then 1 else 0) := by
    rw [← prodBernProb_eq_retainExpectation g (g i) V ((1 - 2 * α) ^ 2) eV]
    unfold retainExpectation prodBernProb
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ => by dsimp only [gV]; split_ifs <;> ring
  refine ⟨V, disjoint_sdiff_self_left, ?_, ?_⟩
  · exact le_trans (Finset.card_le_card Finset.sdiff_subset)
      (le_trans Finset.card_image_le (by simp))
  · rw [← hret_eq, ← hbec]
    exact le_trans hfano hln

/-! ### 3. Greedy Disjoint View Extraction & Unboundedness `q_m → ∞` -/

/-- Greedy extraction of `M` pairwise disjoint views of size `≤ q` whenever any forbidden set
`H` of size `≤ (M - 1) * q` admits a disjoint view of size `≤ q` satisfying `P`. -/
lemma extract_disjoint_views {n q : ℕ} (P : Finset (Fin n) → Prop) {B : ℝ}
    (horacle : ∀ H : Finset (Fin n), (H.card : ℝ) ≤ B →
      ∃ V : Finset (Fin n), Disjoint V H ∧ V.card ≤ q ∧ P V) :
    ∀ M : ℕ, ((M - 1) * q : ℝ) ≤ B →
      ∃ V : Fin M → Finset (Fin n),
        Pairwise (fun r₁ r₂ => Disjoint (V r₁) (V r₂)) ∧
        (∀ r, (V r).card ≤ q) ∧ (∀ r, P (V r)) := by
  intro M
  induction M with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ M ih =>
    intro hB
    by_cases hM0 : M = 0
    · subst hM0
      have h0 : ((∅ : Finset (Fin n)).card : ℝ) ≤ B := by
        simp only [Finset.card_empty, Nat.cast_zero]
        simpa using hB
      obtain ⟨V₀, _, hcard₀, hP₀⟩ := horacle ∅ h0
      refine ⟨fun _ => V₀, ?_, fun _ => hcard₀, fun _ => hP₀⟩
      intro r₁ r₂ hne
      exact absurd (Fin.ext (by omega)) hne
    · have hB' : ((M - 1) * q : ℝ) ≤ B := by
        have hle : (M - 1 : ℕ) ≤ M := Nat.sub_le M 1
        have hleR : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        push_cast at hB
        nlinarith [Nat.cast_nonneg (α := ℝ) q]
      obtain ⟨V, hdisj, hcard, hP⟩ := ih hB'
      let H : Finset (Fin n) := Finset.univ.biUnion V
      have hH_card : (H.card : ℝ) ≤ B := by
        have hle : H.card ≤ M * q := by
          calc H.card ≤ ∑ r : Fin M, (V r).card := Finset.card_biUnion_le
            _ ≤ ∑ _r : Fin M, q := Finset.sum_le_sum fun r _ => hcard r
            _ = M * q := by simp [Finset.sum_const, Fintype.card_fin]
        have hleR : (H.card : ℝ) ≤ (M * q : ℝ) := by exact_mod_cast hle
        push_cast at hB
        linarith
      obtain ⟨Vnew, hdisj_new, hcard_new, hP_new⟩ := horacle H hH_card
      refine ⟨Fin.snoc V Vnew, ?_, ?_, ?_⟩
      · intro r₁ r₂
        refine Fin.lastCases ?_ (fun i₁ => ?_) r₁
        · refine Fin.lastCases (fun h => absurd rfl h) (fun i₂ _ => ?_) r₂
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact Disjoint.mono_right (Finset.subset_biUnion_of_mem V (Finset.mem_univ i₂)) hdisj_new
        · refine Fin.lastCases (fun _ => ?_) (fun i₂ hne' => ?_) r₂
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem V (Finset.mem_univ i₁)) hdisj_new).symm
          · simp only [Fin.snoc_castSucc]
            exact hdisj (fun h => hne' (congrArg Fin.castSucc h))
      · intro r
        refine Fin.lastCases ?_ (fun i => ?_) r
        · simpa using hcard_new
        · simpa using hcard i
      · intro r
        refine Fin.lastCases ?_ (fun i => ?_) r
        · simpa using hP_new
        · simpa using hP i

/-- **Unboundedness of `q_m → ∞` (Step 2 of Theorem 2):**
If each basis target admits `M_m ≥ (δ - α) n_m / (2 q_m)` disjoint spanning views of size `≤ q_m`
with `k_m ≥ R n_m` and `n_m → ∞`, then `q_m → ∞`. -/
theorem query_tendsto_atTop_of_disjoint_views {R δ α : ℝ}
    (hR : 0 < R) (hR1 : R < 1) (hαδ : α < δ)
    (n k q : ℕ → ℕ)
    (hn_inf : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (hk_rate : ∀ m, R * (n m : ℝ) ≤ (k m : ℝ))
    (hq_pos : ∀ m, 1 ≤ q m)
    (hviews : ∀ᶠ m in Filter.atTop,
      ∃ (g : Fin (n m) → (Fin (k m) → ZMod 2)) (M : ℕ)
        (V : Fin (k m) → Fin M → Finset (Fin (n m))),
        (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) ≤ (M : ℝ) ∧
        (∀ j, Pairwise (fun r₁ r₂ => Disjoint (V j r₁) (V j r₂))) ∧
        (∀ j r, (V j r).card ≤ q m) ∧
        (∀ j r, InColumnSpan g (Pi.single j 1) (V j r))) :
    Filter.Tendsto (fun m => (q m : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  by_contra hnot
  push Not at hnot
  -- There exist arbitrarily large m with (q m : ℝ) < B; let q₀ = Nat.ceil (max B 1)
  set q₀ : ℕ := Nat.ceil (max B 1)
  have hq₀_pos : 1 ≤ q₀ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : max B 1 ≤ (0 : ℝ) := by exact_mod_cast (Nat.ceil_eq_zero.mp h0)
    linarith [le_max_right B 1])
  set a : ℝ := R / 2
  have ha0 : 0 < a := half_pos hR
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hpow_pos : 0 < a ^ q₀ := pow_pos ha0 q₀
  have h1m_lt1 : 1 - a ^ q₀ < 1 := by linarith
  have h1m_nn : 0 ≤ 1 - a ^ q₀ := by
    have : a ^ q₀ ≤ 1 := pow_le_one₀ ha0.le ha1.le
    linarith
  -- Choose N₀ so large that for m ≥ N₀: views exist, n m ≥ 1, and (1 - a^q₀)^M < 1/2 whenever q m ≤ q₀
  have hlim : Filter.Tendsto (fun M : ℕ => (1 - a ^ q₀) ^ M) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn h1m_lt1
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  have hM₀_val : ∀ M ≥ M₀, (1 - a ^ q₀) ^ M < 1 / 2 := fun M hM => by
    have := hM₀ M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h1m_nn M)] at this
    exact this
  have hbig : ∀ᶠ m in Filter.atTop,
      (M₀ : ℝ) ≤ (δ - α) * (n m : ℝ) / (2 * (q₀ : ℝ)) ∧ 1 ≤ (n m : ℝ) := by
    have h1 : ∀ᶠ m in Filter.atTop, (M₀ : ℝ) * (2 * (q₀ : ℝ)) / (δ - α) ≤ (n m : ℝ) :=
      hn_inf.eventually (Filter.eventually_ge_atTop _)
    have h2 : ∀ᶠ m in Filter.atTop, (1 : ℝ) ≤ (n m : ℝ) :=
      hn_inf.eventually (Filter.eventually_ge_atTop 1)
    filter_upwards [h1, h2] with m hm1 hm2
    refine ⟨?_, hm2⟩
    have hden : 0 < 2 * (q₀ : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    have hδα : 0 < δ - α := by linarith
    have := mul_le_mul_of_nonneg_left hm1 hδα.le
    rwa [mul_div_cancel₀ _ hδα.ne'] at this
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hviews.and hbig)
  obtain ⟨m, hm_ge, hqm_lt⟩ := hnot N₀
  obtain ⟨⟨g, M, V, hM_lb, hdisj, hcard, hspan⟩, hM₀_le, hn1⟩ := hN₀ m hm_ge
  have hqm_le : q m ≤ q₀ := by
    have : (q m : ℝ) ≤ (q₀ : ℝ) := le_trans (le_trans hqm_lt.le (le_max_left B 1)) (Nat.le_ceil _)
    exact_mod_cast this
  have hM_ge : M₀ ≤ M := by
    have hqm_pos : (0 : ℝ) < q m := by exact_mod_cast hq_pos m
    have hq₀_posR : (0 : ℝ) < q₀ := by exact_mod_cast hq₀_pos
    have hle : (δ - α) * (n m : ℝ) / (2 * (q₀ : ℝ)) ≤ (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) :=
      div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by gcongr)
    exact_mod_cast le_trans hM₀_le (le_trans hle hM_lb)
  -- Now compare E_{A ~ Bern(a)^n}[#{j | e_j ∈ span(G_A)}] ≤ E[|A|] = a * n m
  have hprob_j : ∀ j : Fin (k m),
      1 - (1 - a ^ q₀) ^ M ≤ retainExpectation (Finset.univ : Finset (Fin (n m))) a
        (fun A => if InColumnSpan g (Pi.single j 1) A then 1 else 0) := by
    intro j
    have hVj_nonempty : ∀ r : Fin M, (V j r).Nonempty := by
      intro r
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsp := hspan j r
      rw [hempty] at hsp
      unfold InColumnSpan at hsp
      simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hsp
      have := congrFun hsp j; simp at this
    have hVj_inj : Function.Injective (V j) := by
      intro r₁ r₂ heq
      by_contra hne
      have hd := hdisj j hne
      dsimp only at hd
      rw [heq] at hd
      exact (hVj_nonempty r₂).ne_empty (disjoint_self.mp hd)
    set ℱ : Finset (Finset (Fin (n m))) := Finset.univ.image (V j)
    have hmiss := retainExpectation_disjoint_miss (Finset.univ : Finset (Fin (n m))) a ℱ
      (fun U hU => Finset.subset_univ U)
      (by
        intro U₁ hU₁ U₂ hU₂ hne
        rcases Finset.mem_image.mp hU₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hU₂ with ⟨r₂, _, rfl⟩
        exact hdisj j (fun h => hne (congrArg (V j) h)))
    -- If A contains some U ∈ ℱ, then InColumnSpan g (Pi.single j 1) A
    have hcompl : 1 ≤ retainExpectation (Finset.univ : Finset (Fin (n m))) a
          (fun A => if InColumnSpan g (Pi.single j 1) A then 1 else 0) +
        retainExpectation (Finset.univ : Finset (Fin (n m))) a
          (fun A => if ∀ U ∈ ℱ, ¬ U ⊆ A then 1 else 0) := by
      have hone := retainExpectation_const_one (Finset.univ : Finset (Fin (n m))) a
      unfold retainExpectation at hone ⊢
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [← hone]
      refine Finset.sum_le_sum fun A _ => ?_
      have hw : 0 ≤ ∏ x ∈ (Finset.univ : Finset (Fin (n m))), if x ∈ A then a else 1 - a :=
        Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hw
      by_cases hall : ∀ U ∈ ℱ, ¬ U ⊆ A
      · simp [hall]; split_ifs <;> norm_num
      · push Not at hall
        obtain ⟨U, hUℱ, hr⟩ := hall
        rcases Finset.mem_image.mp hUℱ with ⟨r, _, rfl⟩
        have hsp : InColumnSpan g (Pi.single j 1) A := inColumnSpan_mono g (Pi.single j 1) hr (hspan j r)
        simp only [hsp, ↓reduceIte]; split_ifs <;> norm_num
    have hprod_le : (∏ U ∈ ℱ, (1 - a ^ U.card)) ≤ (1 - a ^ q₀) ^ M := by
      rw [Finset.prod_image (fun r₁ _ r₂ _ h => hVj_inj h)]
      have hle_each : ∀ r : Fin M, 0 ≤ 1 - a ^ (V j r).card ∧ 1 - a ^ (V j r).card ≤ 1 - a ^ q₀ := by
        intro r
        have h1 : a ^ (V j r).card ≤ 1 := pow_le_one₀ ha0.le ha1.le
        have h2 : a ^ q₀ ≤ a ^ (V j r).card := pow_le_pow_of_le_one ha0.le ha1.le (le_trans (hcard j r) hqm_le)
        exact ⟨by linarith, by linarith⟩
      have hprod_ind : ∀ s : Finset (Fin M), (∏ r ∈ s, (1 - a ^ (V j r).card)) ≤ (1 - a ^ q₀) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hrs ih =>
          rw [Finset.prod_insert hrs, Finset.card_insert_of_notMem hrs, pow_succ']
          exact mul_le_mul (hle_each r).2 ih (Finset.prod_nonneg fun x _ => (hle_each x).1) h1m_nn
      simpa using hprod_ind Finset.univ
    have hmiss' : retainExpectation (Finset.univ : Finset (Fin (n m))) a
        (fun A => if ∀ U ∈ ℱ, ¬ U ⊆ A then 1 else 0) = ∏ U ∈ ℱ, (1 - a ^ U.card) := by
      convert hmiss using 1
      unfold retainExpectation
      refine Finset.sum_congr rfl fun A _ => ?_
      congr 1
      by_cases h : ∀ U ∈ ℱ, ¬ U ⊆ A <;> simp [h]
    linarith
  -- For every A, #{j | e_j ∈ span(G_A)} ≤ |A|
  have hcount_le_card : ∀ A : Finset (Fin (n m)),
      ((Finset.univ.filter (fun j : Fin (k m) => InColumnSpan g (Pi.single j 1) A)).card : ℝ) ≤ (A.card : ℝ) := by
    intro A
    set S := Finset.univ.filter (fun j : Fin (k m) => InColumnSpan g (Pi.single j 1) A)
    have hsub : Submodule.span (ZMod 2) ((fun j : Fin (k m) => (Pi.single j 1 : Fin (k m) → ZMod 2)) '' (S : Set (Fin (k m)))) ≤
        Submodule.span (ZMod 2) (g '' (A : Set (Fin (n m)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    have hli : LinearIndependent (ZMod 2) (fun j : S => (Pi.single j.1 1 : Fin (k m) → ZMod 2)) := by
      have hfun : (fun j : Fin (k m) => (Pi.single j 1 : Fin (k m) → ZMod 2)) =
          ⇑(Pi.basisFun (ZMod 2) (Fin (k m))) := by
        ext j r; simp [Pi.basisFun_apply]
      have hstd : LinearIndependent (ZMod 2) (fun j : Fin (k m) => (Pi.single j 1 : Fin (k m) → ZMod 2)) := by
        rw [hfun]; exact (Pi.basisFun (ZMod 2) (Fin (k m))).linearIndependent
      exact hstd.comp Subtype.val Subtype.val_injective
    have hrank_S : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        ((fun j : Fin (k m) => (Pi.single j 1 : Fin (k m) → ZMod 2)) '' (S : Set (Fin (k m))))) = S.card := by
      have hrange : Set.range (fun j : S => (Pi.single j.1 1 : Fin (k m) → ZMod 2)) =
          (fun j : Fin (k m) => (Pi.single j 1 : Fin (k m) → ZMod 2)) '' (S : Set (Fin (k m))) := by
        ext v; simp [Set.mem_image]
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    have hrank_A : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A : Set (Fin (n m))))) ≤ A.card := by
      have himg : (g '' (A : Set (Fin (n m)))) = ((A.image g : Finset (Fin (k m) → ZMod 2)) : Set (Fin (k m) → ZMod 2)) := by
        ext v; simp
      rw [himg]
      have hle1 := finrank_span_le_card (R := ZMod 2) ((A.image g : Finset (Fin (k m) → ZMod 2)) : Set (Fin (k m) → ZMod 2))
      have hcard_eq : (((A.image g : Finset (Fin (k m) → ZMod 2)) : Set (Fin (k m) → ZMod 2))).toFinset.card = (A.image g).card := by
        simp
      rw [hcard_eq] at hle1
      exact le_trans hle1 Finset.card_image_le
    have hnat : S.card ≤ A.card := by
      rw [← hrank_S]
      exact le_trans (Submodule.finrank_mono hsub) hrank_A
    exact_mod_cast hnat
  -- Take expectations over A ~ Bern(a)^n: (k m) * (1 - (1 - a^q₀)^M) ≤ a * n m = (R/2) * n m ≤ (1/2) * k m
  have hmean_A : retainExpectation (Finset.univ : Finset (Fin (n m))) a (fun A => (A.card : ℝ)) = a * (n m : ℝ) := by
    have h0 := retainExpectation_centered_card_mean (Finset.univ : Finset (Fin (n m))) a
    have h1 := retainExpectation_const_one (Finset.univ : Finset (Fin (n m))) a
    unfold retainExpectation at h0 h1 ⊢
    have hcard_univ : ((Finset.univ : Finset (Fin (n m))).card : ℝ) = (n m : ℝ) := by simp
    have hsub : (∑ S ∈ (Finset.univ : Finset (Fin (n m))).powerset,
          (∏ i ∈ Finset.univ, if i ∈ S then a else 1 - a) * (S.card : ℝ)) -
        a * (n m : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin (n m))).powerset,
          (∏ i ∈ Finset.univ, if i ∈ S then a else 1 - a) * 1) =
        ∑ S ∈ (Finset.univ : Finset (Fin (n m))).powerset,
          (∏ i ∈ Finset.univ, if i ∈ S then a else 1 - a) * ((S.card : ℝ) - a * ((Finset.univ : Finset (Fin (n m))).card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hcard_univ]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [h1, mul_one, h0] at hsub; linarith
  have hsum_j_le : ∑ j : Fin (k m), retainExpectation (Finset.univ : Finset (Fin (n m))) a
      (fun A => if InColumnSpan g (Pi.single j 1) A then 1 else 0) ≤ a * (n m : ℝ) := by
    rw [← hmean_A]
    unfold retainExpectation
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun A _ => ?_
    have hw : 0 ≤ ∏ x ∈ (Finset.univ : Finset (Fin (n m))), if x ∈ A then a else 1 - a :=
      Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have hcard_eq : (∑ j : Fin (k m), if InColumnSpan g (Pi.single j 1) A then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun j : Fin (k m) => InColumnSpan g (Pi.single j 1) A)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    exact hcount_le_card A
  have hlb : (k m : ℝ) * (1 - (1 - a ^ q₀) ^ M) ≤ a * (n m : ℝ) := by
    calc (k m : ℝ) * (1 - (1 - a ^ q₀) ^ M)
        = ∑ _j : Fin (k m), (1 - (1 - a ^ q₀) ^ M) := by simp [Finset.sum_const, Fintype.card_fin]; ring
      _ ≤ ∑ j : Fin (k m), retainExpectation (Finset.univ : Finset (Fin (n m))) a
            (fun A => if InColumnSpan g (Pi.single j 1) A then 1 else 0) :=
          Finset.sum_le_sum fun j _ => hprob_j j
      _ ≤ a * (n m : ℝ) := hsum_j_le
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by linarith [hk_rate m, mul_pos hR (by linarith : (0 : ℝ) < n m)]
  have hlt_half : (1 - a ^ q₀) ^ M < 1 / 2 := hM₀_val M hM_ge
  have ha_le : a * (n m : ℝ) ≤ (1 / 2) * (k m : ℝ) := by dsimp [a]; linarith [hk_rate m]
  nlinarith

/-! ### 4. End-to-End Theorem 2 (Nonadaptive & Adaptive) + Strict Improvement Chain (6) -/

/-- **Theorem 2, eq. (6) (Explicit chain of strict inequalities):**
For `0 < R < θ < 1 - δ` with `δ ∈ (0, 1/2)`:
`2 / ((1 - δ) ln(1/R)) < 2 / (θ ln(1/R)) < 2 / (θ ln(θ/R)) < 2 / (θ Γ(h₂⁻¹(R/θ))) < varSup R θ`. -/
theorem variational_strict_chain {R δ θ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hRθ : R < θ) (hθ_lt : θ < 1 - δ) :
    2 / ((1 - δ) * Real.log (1 / R)) < 2 / (θ * Real.log (1 / R)) ∧
    2 / (θ * Real.log (1 / R)) < 2 / (θ * Real.log (θ / R)) ∧
    2 / (θ * Real.log (θ / R)) < 2 / (θ * bhattExp (h2Inv (R / θ))) ∧
    2 / (θ * bhattExp (h2Inv (R / θ))) < varSup R θ := by
  have hθ0 : 0 < θ := lt_trans hR hRθ
  have hθ1 : θ < 1 := by linarith
  have hR1 : R < 1 := lt_trans hRθ hθ1
  have hlog1R : 0 < Real.log (1 / R) := Real.log_pos ((one_lt_div hR).mpr hR1)
  have hlogθR : 0 < Real.log (θ / R) := Real.log_pos ((one_lt_div hR).mpr hRθ)
  have hlog_lt : Real.log (θ / R) < Real.log (1 / R) :=
    Real.log_lt_log (div_pos hθ0 hR) (div_lt_div_of_pos_right hθ1 hR)
  have h1 : 2 / ((1 - δ) * Real.log (1 / R)) < 2 / (θ * Real.log (1 / R)) :=
    div_lt_div_of_pos_left (by norm_num) (mul_pos hθ0 hlog1R) (mul_lt_mul_of_pos_right hθ_lt hlog1R)
  have h2 : 2 / (θ * Real.log (1 / R)) < 2 / (θ * Real.log (θ / R)) :=
    div_lt_div_of_pos_left (by norm_num) (mul_pos hθ0 hlogθR) (mul_lt_mul_of_pos_left hlog_lt hθ0)
  obtain ⟨_, h3, h4⟩ := variational_strict_improvement hR hRθ hθ1
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 2 (End-to-End Adaptive Variational Query Lower Bound):**
Starting directly from an infinite family of binary linear `[n_m, k_m]` codes with `k_m ≥ R n_m`
admitting adaptive `q_m`-query `(δ, ε)`-local correctors:
1. `R ≤ 1 - h₂(δ) < θ_na < θ_ad < 1 - δ`;
2. For every `v < varSup R θ_ad`, eventually `v ≤ q_m / ln n_m`;
3. The full strict improvement chain (6) holds with `θ = θ_ad = (1 - 2δ)/(1 - δ)`. -/
theorem variational_adaptive_end_to_end {R δ ε : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (n q : ℕ → ℕ)
    (hn_inf : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (C : ∀ m, Submodule (ZMod 2) (Fin (n m) → ZMod 2))
    (hk_rate : ∀ m, R * (n m : ℝ) ≤ (Module.finrank (ZMod 2) (C m) : ℝ))
    (dec : ∀ m, AdaptiveCorrector (C m) (q m) δ ε) :
    let θ_ad := (1 - 2 * δ) / (1 - δ)
    (R ≤ 1 - InfoTheory.binaryEntropy δ ∧
      1 - InfoTheory.binaryEntropy δ < (1 - 2 * δ) ^ 2 ∧
      (1 - 2 * δ) ^ 2 < θ_ad ∧ θ_ad < 1 - δ) ∧
    (∀ v < varSup R θ_ad, ∀ᶠ m in Filter.atTop, v ≤ (q m : ℝ) / Real.log (n m : ℝ)) ∧
    (2 / ((1 - δ) * Real.log (1 / R)) < 2 / (θ_ad * Real.log (1 / R)) ∧
      2 / (θ_ad * Real.log (1 / R)) < 2 / (θ_ad * Real.log (θ_ad / R)) ∧
      2 / (θ_ad * Real.log (θ_ad / R)) < 2 / (θ_ad * bhattExp (h2Inv (R / θ_ad))) ∧
      2 / (θ_ad * bhattExp (h2Inv (R / θ_ad))) < varSup R θ_ad) := by
  intro θ_ad
  have hR_le := rate_le_one_sub_binaryEntropy_of_family hδ0.le hδ1.le hε0 n q hn_inf C hk_rate dec
  have hchain := one_sub_binaryEntropy_lt_chain hδ0 hδ1
  have hRθ : R < θ_ad := lt_of_le_of_lt hR_le (lt_trans hchain.1 hchain.2.1)
  have hθ1 : θ_ad < 1 := by linarith [hchain.2.2]
  have hR1 : R < 1 := lt_trans hRθ hθ1
  -- Disjoint view extraction for every α ∈ (0, δ)
  let sFun : ℝ → ℝ := fun α => (1 - 2 * α) / (1 - α)
  have hs_range : ∀ α, 0 < α → α < δ → θ_ad < sFun α ∧ sFun α < 1 := by
    intro α hα0 hαδ
    have h1mα : 0 < 1 - α := by linarith
    have h1mδ : 0 < 1 - δ := by linarith
    constructor
    · dsimp [θ_ad, sFun]; rw [div_lt_div_iff₀ h1mδ h1mα]; nlinarith
    · dsimp [sFun]; rw [div_lt_one h1mα]; linarith
  have hs_tendsto : Filter.Tendsto sFun (nhdsWithin δ (Set.Iio δ)) (nhds θ_ad) := by
    have hcont : ContinuousAt sFun δ := by
      have h1mδ : 1 - δ ≠ 0 := by linarith
      dsimp [sFun]; fun_prop (disch := simp [h1mδ])
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- Eventually q m ≥ 1 (since n m ≥ 1 and k m ≥ R n m > 0, a 0-query corrector has ≤ 1/2 success)
  have hq_ev_pos : ∀ᶠ m in Filter.atTop, 1 ≤ q m := by
    have htail_ev : ∀ᶠ m in Filter.atTop,
        2 * Real.exp (-((δ - δ / 2) ^ 2 / 2) * (n m : ℝ)) ≤ ε ∧ 1 ≤ (n m : ℝ) := by
      have hlim : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (-((δ - δ / 2) ^ 2 / 2) * x)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => -((δ - δ / 2) ^ 2 / 2) * x) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
      filter_upwards [(hlim.comp hn_inf).eventually (Iio_mem_nhds hε0),
        hn_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with m hm1 hm2
      exact ⟨hm1.le, hm2⟩
    filter_upwards [htail_ev] with m ⟨htail, hn1R⟩
    have hn1 : 1 ≤ n m := by exact_mod_cast hn1R
    have hk_pos : 1 ≤ Module.finrank (ZMod 2) (C m) := by
      have : (0 : ℝ) < (Module.finrank (ZMod 2) (C m) : ℝ) := lt_of_lt_of_le (mul_pos hR (by linarith)) (hk_rate m)
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    obtain ⟨g, I, hI, hg, _⟩ := exists_generator_with_info_set (C m)
    obtain ⟨V, _, hVcard, hVspan⟩ := extract_view_adaptive hn1 g hg (half_pos hδ0) (by linarith) hδ1
      hε0 hε1 (dec m) (I ⟨0, hk_pos⟩) ∅ (by simp; nlinarith) htail
    have hV_nonempty : 1 ≤ V.card := by
      by_contra h0
      have hV0 : V = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hV0
      have hnot : ¬ InColumnSpan g (g (I ⟨0, hk_pos⟩)) ∅ := by
        rw [hI ⟨0, hk_pos⟩]
        unfold InColumnSpan
        simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
        intro h0'; have := congrFun h0' ⟨0, hk_pos⟩; simp at this
      have hret0 : retainExpectation (∅ : Finset (Fin (n m))) ((1 - 2 * (δ / 2)) / (1 - δ / 2))
          (fun S => if InColumnSpan g (g (I ⟨0, hk_pos⟩)) S then 1 else 0) = 0 := by
        simp [retainExpectation, hnot]
      linarith
    omega
  -- Extract views for any α ∈ (0, δ)
  have hviews : ∀ α, 0 < α → α < δ → ∃ c > 0, ∀ᶠ m in Filter.atTop,
      ∃ (g : Fin (n m) → (Fin (Module.finrank (ZMod 2) (C m)) → ZMod 2)) (M : ℕ)
        (V : Fin (Module.finrank (ZMod 2) (C m)) → Fin M → Finset (Fin (n m))),
        (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) ≤ (M : ℝ) ∧
        (∀ j, Pairwise (fun r₁ r₂ => Disjoint (V j r₁) (V j r₂))) ∧
        (∀ j r, (V j r).card ≤ q m) ∧
        (∀ j r, c ≤ retainExpectation (V j r) (sFun α)
          (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0)) := by
    intro α hα0 hαδ
    refine ⟨ε, hε0, ?_⟩
    have htail_ev : ∀ᶠ m in Filter.atTop,
        2 * Real.exp (-((δ - α) ^ 2 / 2) * (n m : ℝ)) ≤ ε ∧ 1 ≤ (n m : ℝ) := by
      have hlim : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (-((δ - α) ^ 2 / 2) * x)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => -((δ - α) ^ 2 / 2) * x) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
      filter_upwards [(hlim.comp hn_inf).eventually (Iio_mem_nhds hε0),
        hn_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with m hm1 hm2
      exact ⟨hm1.le, hm2⟩
    filter_upwards [htail_ev, hq_ev_pos] with m ⟨htail, hn1R⟩ hqm1
    have hn1 : 1 ≤ n m := by exact_mod_cast hn1R
    obtain ⟨g, I, hI, hg, _⟩ := exists_generator_with_info_set (C m)
    set M := Nat.floor (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) + 1
    have hM_lb : (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) ≤ (M : ℝ) := by
      have h1 := (Nat.lt_floor_add_one (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ))).le
      have hdiv : ((δ - α) * (n m : ℝ) / 2) / (q m : ℝ) = (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) := by ring
      conv_lhs at h1 => rw [hdiv]
      dsimp [M]; push_cast; exact h1
    have hM_B : ((M - 1) * q m : ℝ) ≤ (δ - α) * (n m : ℝ) / 2 := by
      have hqm_pos : (0 : ℝ) < q m := by exact_mod_cast hqm1
      have hnum_nn : 0 ≤ (δ - α) * (n m : ℝ) / 2 := by nlinarith
      have hfl := Nat.floor_le (div_nonneg hnum_nn hqm_pos.le)
      have hsub : (M : ℝ) - 1 = (Nat.floor (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) : ℝ) := by
        dsimp [M]; push_cast; ring
      rw [hsub]
      calc (Nat.floor (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) : ℝ) * (q m : ℝ)
          ≤ (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) * (q m : ℝ) := mul_le_mul_of_nonneg_right hfl hqm_pos.le
        _ = (δ - α) * (n m : ℝ) / 2 := div_mul_cancel₀ _ hqm_pos.ne'
    have hex_j : ∀ j : Fin (Module.finrank (ZMod 2) (C m)),
        ∃ Vj : Fin M → Finset (Fin (n m)),
          Pairwise (fun r₁ r₂ => Disjoint (Vj r₁) (Vj r₂)) ∧
          (∀ r, (Vj r).card ≤ q m) ∧
          (∀ r, ε ≤ retainExpectation (Vj r) (sFun α)
            (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0)) := by
      intro j
      refine extract_disjoint_views
        (fun V => ε ≤ retainExpectation V (sFun α) (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0))
        (fun H hH => ?_) M hM_B
      obtain ⟨V, hdisj, hcard, hspan⟩ := extract_view_adaptive hn1 g hg hα0 hαδ hδ1 hε0 hε1 (dec m) (I j) H hH htail
      rw [hI j] at hspan
      exact ⟨V, hdisj, hcard, hspan⟩
    choose V hV_disj hV_card hV_span using hex_j
    exact ⟨g, M, V, hM_lb, hV_disj, hV_card, hV_span⟩
  -- Deduce q m → ∞ using α = δ / 2
  have hq_inf : Filter.Tendsto (fun m => (q m : ℝ)) Filter.atTop Filter.atTop := by
    obtain ⟨c, hc0, hviews_half⟩ := hviews (δ / 2) (half_pos hδ0) (by linarith)
    -- Shift to an index where q m ≥ 1 everywhere, or use max (q m) 1
    let q' : ℕ → ℕ := fun m => max (q m) 1
    have hq'_tendsto : Filter.Tendsto (fun m => (q' m : ℝ)) Filter.atTop Filter.atTop := by
      refine query_tendsto_atTop_of_disjoint_views hR hR1 (by linarith : δ / 2 < δ)
        n (fun m => Module.finrank (ZMod 2) (C m)) q' hn_inf hk_rate (fun m => le_max_right _ _) ?_
      filter_upwards [hviews_half, hq_ev_pos] with m ⟨g, M, V, hM, hdisj, hcard, hspan⟩ hqm1
      have hqq : q' m = q m := max_eq_left hqm1
      refine ⟨g, M, V, hqq ▸ hM, hdisj, fun j r => hqq ▸ hcard j r, fun j r => ?_⟩
      -- Since retainExpectation V s (1_{InColumnSpan}) ≥ c > 0, some S ⊆ V has InColumnSpan, hence V does!
      have hpos : 0 < retainExpectation (V j r) (sFun (δ / 2))
          (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0) := lt_of_lt_of_le hc0 (hspan j r)
      unfold retainExpectation at hpos
      obtain ⟨S, hS_pow, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hS_sub : S ⊆ V j r := Finset.mem_powerset.mp hS_pow
      by_cases hsp : InColumnSpan g (Pi.single j 1) S
      · exact inColumnSpan_mono g (Pi.single j 1) hS_sub hsp
      · simp [hsp] at hS_ne
    refine hq'_tendsto.congr' ?_
    filter_upwards [hq_ev_pos] with m hqm1
    simp [q', max_eq_left hqm1]
  -- Wire into variational_query_lower_bound (using q' m = max (q m) 1, equal to q m eventually)
  let q' : ℕ → ℕ := fun m => max (q m) 1
  have hvar := variational_query_lower_bound hR hδ0 hδ1 hRθ hθ1 sFun hs_range hs_tendsto
    n (fun m => Module.finrank (ZMod 2) (C m)) q' hn_inf hk_rate (fun m => le_max_right _ _)
    (hq_inf.congr' (by filter_upwards [hq_ev_pos] with m hqm1; simp [q', max_eq_left hqm1]))
    (fun α hα0 hαδ => by
      obtain ⟨c, hc0, hv⟩ := hviews α hα0 hαδ
      refine ⟨c, hc0, ?_⟩
      filter_upwards [hv, hq_ev_pos] with m ⟨g, M, V, hM, hdisj, hcard, hspan⟩ hqm1
      have hqq : q' m = q m := max_eq_left hqm1
      exact ⟨g, M, V, hqq ▸ hM, hdisj, fun j r => hqq ▸ hcard j r, hspan⟩)
  refine ⟨⟨hR_le, hchain.1, hchain.2.1, hchain.2.2⟩, ?_, variational_strict_chain hR hδ0 hδ1 hRθ hchain.2.2⟩
  intro v hv
  filter_upwards [hvar v hv, hq_ev_pos] with m hm hqm1
  have hqq : q' m = q m := max_eq_left hqm1
  rwa [hqq] at hm

/-- **Theorem 2 (End-to-End Nonadaptive Variational Query Lower Bound):**
Starting directly from an infinite family of binary linear `[n_m, k_m]` codes with `k_m ≥ R n_m`
admitting nonadaptive `q_m`-query `(δ, ε)`-local correctors:
1. `R ≤ 1 - h₂(δ) < θ_na < θ_ad < 1 - δ`;
2. For every `v < varSup R θ_na`, eventually `v ≤ q_m / ln n_m`;
3. The full strict improvement chain (6) holds with `θ = θ_na = (1 - 2δ)²`. -/
theorem variational_nonadaptive_end_to_end {R δ ε : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (n q : ℕ → ℕ)
    (hn_inf : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (C : ∀ m, Submodule (ZMod 2) (Fin (n m) → ZMod 2))
    (hk_rate : ∀ m, R * (n m : ℝ) ≤ (Module.finrank (ZMod 2) (C m) : ℝ))
    (dec : ∀ m, NonadaptiveCorrector (C m) (q m) δ ε) :
    let θ_na := (1 - 2 * δ) ^ 2
    (R ≤ 1 - InfoTheory.binaryEntropy δ ∧
      1 - InfoTheory.binaryEntropy δ < θ_na ∧
      θ_na < (1 - 2 * δ) / (1 - δ) ∧ (1 - 2 * δ) / (1 - δ) < 1 - δ) ∧
    (∀ v < varSup R θ_na, ∀ᶠ m in Filter.atTop, v ≤ (q m : ℝ) / Real.log (n m : ℝ)) ∧
    (2 / ((1 - δ) * Real.log (1 / R)) < 2 / (θ_na * Real.log (1 / R)) ∧
      2 / (θ_na * Real.log (1 / R)) < 2 / (θ_na * Real.log (θ_na / R)) ∧
      2 / (θ_na * Real.log (θ_na / R)) < 2 / (θ_na * bhattExp (h2Inv (R / θ_na))) ∧
      2 / (θ_na * bhattExp (h2Inv (R / θ_na))) < varSup R θ_na) := by
  intro θ_na
  have hR_le := rate_le_one_sub_binaryEntropy_of_family hδ0.le hδ1.le hε0 n q hn_inf C hk_rate
    (fun m => (dec m).toAdaptive)
  have hchain := one_sub_binaryEntropy_lt_chain hδ0 hδ1
  have hRθ : R < θ_na := lt_of_le_of_lt hR_le hchain.1
  have hθ_lt : θ_na < 1 - δ := lt_trans hchain.2.1 hchain.2.2
  have hθ1 : θ_na < 1 := by linarith
  have hR1 : R < 1 := lt_trans hRθ hθ1
  let sFun : ℝ → ℝ := fun α => (1 - 2 * α) ^ 2
  have hs_range : ∀ α, 0 < α → α < δ → θ_na < sFun α ∧ sFun α < 1 := by
    intro α hα0 hαδ
    constructor <;> [ (dsimp [θ_na, sFun]; nlinarith); (dsimp [sFun]; nlinarith) ]
  have hs_tendsto : Filter.Tendsto sFun (nhdsWithin δ (Set.Iio δ)) (nhds θ_na) := by
    have hcont : ContinuousAt sFun δ := by dsimp [sFun]; fun_prop
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  set c_na : ℝ := 1 - InfoTheory.binaryEntropy (1 / 2 + ε / 2)
  have hc_na_pos : 0 < c_na := by
    dsimp [c_na]
    have hsymm : InfoTheory.binaryEntropy (1 / 2 + ε / 2) = InfoTheory.binaryEntropy (1 / 2 - ε / 2) := by
      unfold InfoTheory.binaryEntropy
      rw [show 1 - (1 / 2 + ε / 2) = 1 / 2 - ε / 2 by ring,
          show 1 - (1 / 2 - ε / 2) = 1 / 2 + ε / 2 by ring]; ring
    have hhalf := InfoTheory.Known.binaryEntropy_half
    have hlt := binaryEntropy_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      (by linarith : 1 / 2 - ε / 2 < 1 / 2)
    linarith
  have hq_ev_pos : ∀ᶠ m in Filter.atTop, 1 ≤ q m := by
    have htail_ev : ∀ᶠ m in Filter.atTop,
        2 * Real.exp (-((δ - δ / 2) ^ 2 / 2) * (n m : ℝ)) ≤ ε ∧ 1 ≤ (n m : ℝ) := by
      have hlim : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (-((δ - δ / 2) ^ 2 / 2) * x)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => -((δ - δ / 2) ^ 2 / 2) * x) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
      filter_upwards [(hlim.comp hn_inf).eventually (Iio_mem_nhds hε0),
        hn_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with m hm1 hm2
      exact ⟨hm1.le, hm2⟩
    filter_upwards [htail_ev] with m ⟨htail, hn1R⟩
    have hn1 : 1 ≤ n m := by exact_mod_cast hn1R
    have hk_pos : 1 ≤ Module.finrank (ZMod 2) (C m) := by
      have : (0 : ℝ) < (Module.finrank (ZMod 2) (C m) : ℝ) := lt_of_lt_of_le (mul_pos hR (by linarith)) (hk_rate m)
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    obtain ⟨g, I, hI, hg, _⟩ := exists_generator_with_info_set (C m)
    have hgi : g (I ⟨0, hk_pos⟩) ≠ 0 := by
      rw [hI ⟨0, hk_pos⟩]; intro h0'; have := congrFun h0' ⟨0, hk_pos⟩; simp at this
    obtain ⟨V, _, hVcard, hVspan⟩ := extract_view_nonadaptive hn1 g hg (half_pos hδ0) (by linarith) hδ1
      hε0 hε1 (dec m) (I ⟨0, hk_pos⟩) hgi ∅ (by simp; nlinarith) htail
    have hV_nonempty : 1 ≤ V.card := by
      by_contra h0
      have hV0 : V = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hV0
      have hnot : ¬ InColumnSpan g (g (I ⟨0, hk_pos⟩)) ∅ := by
        unfold InColumnSpan
        simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
        exact hgi
      have hret0 : retainExpectation (∅ : Finset (Fin (n m))) ((1 - 2 * (δ / 2)) ^ 2)
          (fun S => if InColumnSpan g (g (I ⟨0, hk_pos⟩)) S then 1 else 0) = 0 := by
        simp [retainExpectation, hnot]
      linarith
    omega
  have hviews : ∀ α, 0 < α → α < δ → ∃ c > 0, ∀ᶠ m in Filter.atTop,
      ∃ (g : Fin (n m) → (Fin (Module.finrank (ZMod 2) (C m)) → ZMod 2)) (M : ℕ)
        (V : Fin (Module.finrank (ZMod 2) (C m)) → Fin M → Finset (Fin (n m))),
        (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) ≤ (M : ℝ) ∧
        (∀ j, Pairwise (fun r₁ r₂ => Disjoint (V j r₁) (V j r₂))) ∧
        (∀ j r, (V j r).card ≤ q m) ∧
        (∀ j r, c ≤ retainExpectation (V j r) (sFun α)
          (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0)) := by
    intro α hα0 hαδ
    refine ⟨c_na, hc_na_pos, ?_⟩
    have htail_ev : ∀ᶠ m in Filter.atTop,
        2 * Real.exp (-((δ - α) ^ 2 / 2) * (n m : ℝ)) ≤ ε ∧ 1 ≤ (n m : ℝ) := by
      have hlim : Filter.Tendsto (fun x : ℝ => 2 * Real.exp (-((δ - α) ^ 2 / 2) * x)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => -((δ - α) ^ 2 / 2) * x) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
      filter_upwards [(hlim.comp hn_inf).eventually (Iio_mem_nhds hε0),
        hn_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with m hm1 hm2
      exact ⟨hm1.le, hm2⟩
    filter_upwards [htail_ev, hq_ev_pos] with m ⟨htail, hn1R⟩ hqm1
    have hn1 : 1 ≤ n m := by exact_mod_cast hn1R
    obtain ⟨g, I, hI, hg, _⟩ := exists_generator_with_info_set (C m)
    set M := Nat.floor (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) + 1
    have hM_lb : (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) ≤ (M : ℝ) := by
      have h1 := (Nat.lt_floor_add_one (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ))).le
      have hdiv : ((δ - α) * (n m : ℝ) / 2) / (q m : ℝ) = (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) := by ring
      conv_lhs at h1 => rw [hdiv]
      dsimp [M]; push_cast; exact h1
    have hM_B : ((M - 1) * q m : ℝ) ≤ (δ - α) * (n m : ℝ) / 2 := by
      have hqm_pos : (0 : ℝ) < q m := by exact_mod_cast hqm1
      have hnum_nn : 0 ≤ (δ - α) * (n m : ℝ) / 2 := by nlinarith
      have hfl := Nat.floor_le (div_nonneg hnum_nn hqm_pos.le)
      have hsub : (M : ℝ) - 1 = (Nat.floor (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) : ℝ) := by
        dsimp [M]; push_cast; ring
      rw [hsub]
      calc (Nat.floor (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) : ℝ) * (q m : ℝ)
          ≤ (((δ - α) * (n m : ℝ) / 2) / (q m : ℝ)) * (q m : ℝ) := mul_le_mul_of_nonneg_right hfl hqm_pos.le
        _ = (δ - α) * (n m : ℝ) / 2 := div_mul_cancel₀ _ hqm_pos.ne'
    have hex_j : ∀ j : Fin (Module.finrank (ZMod 2) (C m)),
        ∃ Vj : Fin M → Finset (Fin (n m)),
          Pairwise (fun r₁ r₂ => Disjoint (Vj r₁) (Vj r₂)) ∧
          (∀ r, (Vj r).card ≤ q m) ∧
          (∀ r, c_na ≤ retainExpectation (Vj r) (sFun α)
            (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0)) := by
      intro j
      have hgj : g (I j) ≠ 0 := by rw [hI j]; intro h0'; have := congrFun h0' j; simp at this
      refine extract_disjoint_views
        (fun V => c_na ≤ retainExpectation V (sFun α) (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0))
        (fun H hH => ?_) M hM_B
      obtain ⟨V, hdisj, hcard, hspan⟩ := extract_view_nonadaptive hn1 g hg hα0 hαδ hδ1 hε0 hε1
        (dec m) (I j) hgj H hH htail
      rw [hI j] at hspan
      exact ⟨V, hdisj, hcard, hspan⟩
    choose V hV_disj hV_card hV_span using hex_j
    exact ⟨g, M, V, hM_lb, hV_disj, hV_card, hV_span⟩
  have hq_inf : Filter.Tendsto (fun m => (q m : ℝ)) Filter.atTop Filter.atTop := by
    obtain ⟨c, hc0, hviews_half⟩ := hviews (δ / 2) (half_pos hδ0) (by linarith)
    let q' : ℕ → ℕ := fun m => max (q m) 1
    have hq'_tendsto : Filter.Tendsto (fun m => (q' m : ℝ)) Filter.atTop Filter.atTop := by
      refine query_tendsto_atTop_of_disjoint_views hR hR1 (by linarith : δ / 2 < δ)
        n (fun m => Module.finrank (ZMod 2) (C m)) q' hn_inf hk_rate (fun m => le_max_right _ _) ?_
      filter_upwards [hviews_half, hq_ev_pos] with m ⟨g, M, V, hM, hdisj, hcard, hspan⟩ hqm1
      have hqq : q' m = q m := max_eq_left hqm1
      refine ⟨g, M, V, hqq ▸ hM, hdisj, fun j r => hqq ▸ hcard j r, fun j r => ?_⟩
      have hpos : 0 < retainExpectation (V j r) (sFun (δ / 2))
          (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0) := lt_of_lt_of_le hc0 (hspan j r)
      unfold retainExpectation at hpos
      obtain ⟨S, hS_pow, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hS_sub : S ⊆ V j r := Finset.mem_powerset.mp hS_pow
      by_cases hsp : InColumnSpan g (Pi.single j 1) S
      · exact inColumnSpan_mono g (Pi.single j 1) hS_sub hsp
      · simp [hsp] at hS_ne
    refine hq'_tendsto.congr' ?_
    filter_upwards [hq_ev_pos] with m hqm1
    simp [q', max_eq_left hqm1]
  let q' : ℕ → ℕ := fun m => max (q m) 1
  have hvar := variational_query_lower_bound hR hδ0 hδ1 hRθ hθ1 sFun hs_range hs_tendsto
    n (fun m => Module.finrank (ZMod 2) (C m)) q' hn_inf hk_rate (fun m => le_max_right _ _)
    (hq_inf.congr' (by filter_upwards [hq_ev_pos] with m hqm1; simp [q', max_eq_left hqm1]))
    (fun α hα0 hαδ => by
      obtain ⟨c, hc0, hv⟩ := hviews α hα0 hαδ
      refine ⟨c, hc0, ?_⟩
      filter_upwards [hv, hq_ev_pos] with m ⟨g, M, V, hM, hdisj, hcard, hspan⟩ hqm1
      have hqq : q' m = q m := max_eq_left hqm1
      exact ⟨g, M, V, hqq ▸ hM, hdisj, fun j r => hqq ▸ hcard j r, hspan⟩)
  refine ⟨⟨hR_le, hchain.1, hchain.2.1, hchain.2.2⟩, ?_, variational_strict_chain hR hδ0 hδ1 hRθ hθ_lt⟩
  intro v hv
  filter_upwards [hvar v hv, hq_ev_pos] with m hm hqm1
  have hqq : q' m = q m := max_eq_left hqm1
  rwa [hqq] at hm

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
