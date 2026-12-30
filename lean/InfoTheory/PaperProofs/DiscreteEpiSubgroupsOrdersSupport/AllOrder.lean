import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.EntropicChang
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.BlockGrouping
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Reduction
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.SubgroupTransfer

/-!
# Theorems 5 & 6: Single-Exponential Approximate Period and All-Order Quantitative Discrete EPI

This module formalizes **Theorem 5** (`thm:approx-period`) and **Theorem 6** (`thm:all-order`) of
*Discrete Entropy Power Inequalities: Subgroup Transfer, All-Order Thresholds, and Discrete
Gaussian Obstructions*, conditional on explicit inverse-additive hypotheses (`InverseAdditiveHypotheses`,
bundling Tao 2010 Theorem 1.11(ii) at doubling `≤ √e` and Tao–Vu 2008 Corollary 1.11 at `t = 1`
with ZERO custom axioms).
-/

open MeasureTheory Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

section InverseAdditiveStructure

/-- Symmetric generalized arithmetic progression `P_sym = {∑_{i=1}^{d'} n_i v_i : |n_i| ≤ M_i}` in `ℤ`. -/
def symGAPFinset {d' : ℕ} (v : Fin d' → ℤ) (M : Fin d' → ℕ) : Finset ℤ :=
  (Fintype.piFinset fun i : Fin d' => Finset.Icc (-(M i : ℤ)) (M i : ℤ)).image
    (fun n => ∑ i : Fin d', n i * v i)

/-- Affine generalized arithmetic progression `P = {x₀ + ∑_{i=1}^{d'} n_i v_i : 0 ≤ n_i < N_i}` in `ℤ`. -/
def affineGAPFinset {d' : ℕ} (x₀ : ℤ) (v : Fin d' → ℤ) (N : Fin d' → ℕ) : Finset ℤ :=
  (Fintype.piFinset fun i : Fin d' => Finset.range (N i)).image
    (fun n => x₀ + ∑ i : Fin d', (n i : ℤ) * v i)

/-- Explicit hypothesis bundle for the two external inverse-additive theorems cited in Section IV:
    1. Tao (2010, Theorem 1.11(ii)) at doubling `≤ √e` on `ℤ`,
    2. Tao–Vu (2008, Corollary 1.11) at `t = 1` (proper GAP containment).
    Bundled as an explicit theorem hypothesis (never an `axiom`). -/
structure InverseAdditiveHypotheses where
  /-- Absolute rank bound `d ≥ 1` from Tao (2010, Thm 1.11(ii)) at doubling `≤ √e`. -/
  d : ℕ
  hd : 1 ≤ d
  /-- Absolute transport entropy bound `B ≥ 1` from Tao (2010, Thm 1.11(ii)). -/
  B : ℝ
  hB : 1 ≤ B
  /-- Absolute proper-GAP dilate parameter `s ≥ 1` from Tao–Vu (2008, Cor 1.11) at rank `≤ d`. -/
  s : ℕ
  hs : 1 ≤ s
  /-- Tao (2010, Thm 1.11(ii)) at doubling `≤ √e` on `ℤ`:
      every finitely supported `q : GroupPMF ℤ` with `H(q * q) - H(q) ≤ 1/2` admits a rank-`d'` (`d' ≤ d`)
      GAP `P` and a finitely supported coupling `(U, Z)` on `P × ℤ` with `U ~ Unif(P)`, `H(Z) ≤ B`,
      and `U + Z ~ q`. -/
  tao_doubling_gap :
    ∀ (q : GroupPMF ℤ), (∃ Sq : Finset ℤ, ∀ z ∉ Sq, q.pmf z = 0) → (q.conv q).entropy - q.entropy ≤ 1 / 2 →
      ∃ (d' : ℕ) (_ : d' ≤ d) (x₀ : ℤ) (v : Fin d' → ℤ) (N : Fin d' → ℕ)
        (_ : ∀ i, 1 ≤ N i) (suppZ : Finset ℤ) (J : ℤ × ℤ → ℝ),
        let P := affineGAPFinset x₀ v N
        (∀ u z, 0 ≤ J (u, z)) ∧
        (∀ u z, J (u, z) ≠ 0 → u ∈ P ∧ z ∈ suppZ) ∧
        (∑ u ∈ P, ∑ z ∈ suppZ, J (u, z) = 1) ∧
        (∀ u ∈ P, ∑ z ∈ suppZ, J (u, z) = 1 / (P.card : ℝ)) ∧
        (∀ x : ℤ, q.pmf x = ∑ u ∈ P, ∑ z ∈ suppZ, if u + z = x then J (u, z) else 0) ∧
        (∑ z ∈ suppZ, entTerm (∑ u ∈ P, J (u, z)) ≤ B)
  /-- Tao–Vu (2008, Cor 1.11) at `t = 1`:
      every symmetric GAP `P_sym` of rank `d' ≤ d` with `M_i ≥ 1` is contained in a proper symmetric GAP
      `Q_prop` of rank `d'' ≤ d'` inside the `s`-dilate `(P_sym)_s`. -/
  tao_vu_proper_gap :
    ∀ {d' : ℕ} (_ : d' ≤ d) (v : Fin d' → ℤ) (M : Fin d' → ℕ) (_ : ∀ i, 1 ≤ M i),
      ∃ (d'' : ℕ) (_ : d'' ≤ d') (w : Fin d'' → ℤ) (L : Fin d'' → ℕ),
        (∀ i, 1 ≤ L i) ∧
        Function.Injective (fun n : (i : Fin d'') → Fin (2 * L i + 1) =>
          ∑ i : Fin d'', ((n i : ℤ) - (L i : ℤ)) * w i) ∧
        symGAPFinset v M ⊆ symGAPFinset w L ∧
        symGAPFinset w L ⊆ symGAPFinset v (fun i => s * M i)

private lemma continuous_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (T : Finset ι) (f : ι → ℝ → β) (hf : ∀ i ∈ T, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ T, f i x) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : β))
  | insert a s ha ih =>
    have hrew : (fun x : ℝ => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Plancherel identity on `ℤ`** for any finitely supported real function `g : ℤ → ℝ`:
    `∑ x ∈ S, (g x)^2 = ∫ ξ in (0 : ℝ)..1, ‖∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * π * I * x * ξ)‖^2`. -/
lemma plancherel_finset (S : Finset ℤ) (g : ℤ → ℝ) :
    ∑ x ∈ S, (g x) ^ 2 =
      ∫ ξ in (0 : ℝ)..1,
        ‖∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ ^ 2 := by
  -- Expand `‖∑_x g(x) e^{2π i x ξ}‖^2 = ∑_{x, y ∈ S} g(x) g(y) cos(2π (x - y) ξ)`!
  have hpt : ∀ ξ : ℝ,
      ‖∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, g x * g y * Real.cos (2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ) := by
    intro ξ
    have hmul : (starRingEnd ℂ (∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))) *
        (∑ y ∈ S, (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))) =
        ∑ x ∈ S, ∑ y ∈ S, (g x * g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((y - x : ℤ) : ℂ) * (ξ : ℂ)) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) = -(2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) := by
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]; ring
      rw [hconj]
      calc (g x : ℂ) * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑x * ↑ξ)) *
            ((g y : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑y * ↑ξ))
          = (g x * g y : ℂ) * (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑x * ↑ξ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑y * ↑ξ)) := by ring
        _ = (g x * g y : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * ((y - x : ℤ) : ℂ) * ↑ξ) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hre : ((starRingEnd ℂ (∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))) *
        (∑ y ∈ S, (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)))).re =
        ∑ x ∈ S, ∑ y ∈ S, g x * g y * Real.cos (2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ) := by
      rw [hmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : (g x * g y : ℂ) = ((g x * g y : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul]
      congr 1
      have harg : (2 * ↑Real.pi * Complex.I * ((y - x : ℤ) : ℂ) * ↑ξ : ℂ) =
          (((2 * Real.pi * ((y - x : ℤ) : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have hneg : 2 * Real.pi * ((y - x : ℤ) : ℝ) * ξ = -(2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ) := by
        push_cast; ring
      rw [hneg, Real.cos_neg]
    have hnsq : Complex.normSq (∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
        ((starRingEnd ℂ (∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))) *
          (∑ y ∈ S, (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)))).re := by
      have h := Complex.mul_conj (∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))
      have h' := congrArg Complex.re h
      rw [mul_comm] at h'
      simpa using h'.symm
    rw [← Complex.normSq_eq_norm_sq, hnsq, hre]
  simp_rw [hpt]
  -- Swap finite sums and integral on `[0, 1]`, and use `∫_0^1 cos(2π k ξ) dξ = if k = 0 then 1 else 0`!
  have hcos_int : ∀ k : ℤ, ∫ ξ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * ξ) = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk]
      have hkR : (2 * Real.pi * (k : ℝ)) ≠ 0 := by
        have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
      have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
            (Real.cos (2 * Real.pi * (k : ℝ) * ξ)) ξ := fun ξ _ => by
        have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) ξ := by
          have := (hasDerivAt_id ξ).const_mul (2 * Real.pi * (k : ℝ))
          rwa [mul_one] at this
        have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * ξ)).comp ξ h1
        have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
        rwa [mul_div_cancel_right₀ _ hkR] at h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 1)]
      simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero]
      have hsin0 : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
        have h : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [h]; exact Real.sin_int_mul_pi (2 * k)
      rw [hsin0, zero_div]
  have hint_sum_aux : ∀ (s : Finset ℤ) (f : ℤ → ℝ → ℝ),
      (∀ y ∈ s, IntervalIntegrable (f y) volume 0 1) →
      IntervalIntegrable (fun ξ => ∑ y ∈ s, f y ξ) volume 0 1 := by
    intro s f hfs
    induction s using Finset.induction with
    | empty => simp
    | insert b t hb iht =>
      have hr : (fun ξ => ∑ y ∈ insert b t, f y ξ) = fun ξ => f b ξ + ∑ y ∈ t, f y ξ :=
        funext fun ξ => Finset.sum_insert hb
      rw [hr]
      exact (hfs b (Finset.mem_insert_self b t)).add (iht (fun y hy => hfs y (Finset.mem_insert_of_mem hy)))
  have hint_sum : ∀ (T : Finset ℤ) (f : ℤ → ℝ → ℝ),
      (∀ y ∈ T, IntervalIntegrable (f y) volume 0 1) →
      ∫ ξ in (0 : ℝ)..1, ∑ y ∈ T, f y ξ = ∑ y ∈ T, ∫ ξ in (0 : ℝ)..1, f y ξ := by
    intro T f hf
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have hrew : (fun ξ => ∑ y ∈ insert a s, f y ξ) = fun ξ => f a ξ + ∑ y ∈ s, f y ξ :=
        funext fun ξ => Finset.sum_insert ha
      have hs_int : IntervalIntegrable (fun ξ => ∑ y ∈ s, f y ξ) volume 0 1 :=
        hint_sum_aux s f (fun y hy => hf y (Finset.mem_insert_of_mem hy))
      rw [hrew, intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
          Finset.sum_insert ha, ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))]
  rw [hint_sum S (fun x ξ => ∑ y ∈ S, g x * g y * Real.cos (2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ)) (fun x _ => by
    have hcont : Continuous (fun ξ : ℝ => ∑ y ∈ S, g x * g y * Real.cos (2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ)) :=
      continuous_finset_sum' S _ fun y _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable (μ := volume) 0 1)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hint_sum S (fun y ξ => g x * g y * Real.cos (2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ)) (fun y _ =>
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) 0 1)]
  have hinner : ∀ y ∈ S, ∫ ξ in (0 : ℝ)..1, g x * g y * Real.cos (2 * Real.pi * ((x - y : ℤ) : ℝ) * ξ) =
      if y = x then (g x) ^ 2 else 0 := by
    intro y _
    rw [intervalIntegral.integral_const_mul, hcos_int]
    by_cases hyx : y = x
    · subst hyx; simp [sq]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hx]

end InverseAdditiveStructure

section ApproxPeriodHelpers

/-- Doubling bound from `δ_n ≤ b_n`: if `p : GroupPMF ℤ` has finite entropy and `p.deltaSeq n ≤ bSeq n`
    (`1 ≤ n`), then `((p.convPow n).conv (p.convPow n)).entropy - (p.convPow n).entropy ≤ 1 / 2`. -/
private lemma doubling_le_half (p : GroupPMF ℤ) (hp : p.HasFiniteEntropy) {n : ℕ} (hn : 1 ≤ n)
    (hδ : p.deltaSeq n ≤ bSeq n) :
    ((p.convPow n).conv (p.convPow n)).entropy - (p.convPow n).entropy ≤ 1 / 2 := by
  have hconv2 : (p.convPow n).conv (p.convPow n) = p.convPow (n + n) := (convPow_add p n n).symm
  rw [hconv2]
  have htel : ∀ d : ℕ, (p.convPow (n + d)).entropy - (p.convPow n).entropy =
      ∑ j ∈ Finset.range d, p.deltaSeq (n + j) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← ih, show n + (d + 1) = (n + d) + 1 by omega]
      unfold GroupPMF.deltaSeq; ring
  rw [htel n]
  have hanti : ∀ j ∈ Finset.range n, p.deltaSeq (n + j) ≤ p.deltaSeq n := fun j _ =>
    deltaSeq_antitone p hp (Nat.le_add_right n j)
  have hsum : ∑ j ∈ Finset.range n, p.deltaSeq (n + j) ≤ (n : ℝ) * bSeq n := by
    calc ∑ j ∈ Finset.range n, p.deltaSeq (n + j)
        ≤ ∑ _j ∈ Finset.range n, p.deltaSeq n := Finset.sum_le_sum hanti
      _ = (n : ℝ) * p.deltaSeq n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * bSeq n := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg n)
  have hnb : (n : ℝ) * bSeq n ≤ 1 / 2 := by
    unfold bSeq
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
    have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    rw [hsub] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have hEq : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    linarith
  linarith

/-- Dropping singleton sides (`N i = 1`) from an affine GAP preserves the finset `affineGAPFinset x₀ v N`. -/
private lemma drop_singleton_sides {d' : ℕ} (x₀ : ℤ) (v : Fin d' → ℤ) (N : Fin d' → ℕ)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ (d₁ : ℕ) (_ : d₁ ≤ d') (v₁ : Fin d₁ → ℤ) (N₁ : Fin d₁ → ℕ),
      (∀ i, 2 ≤ N₁ i) ∧ affineGAPFinset x₀ v N = affineGAPFinset x₀ v₁ N₁ := by
  classical
  let active : Finset (Fin d') := Finset.univ.filter fun i => 2 ≤ N i
  let d₁ := active.card
  let e : Fin d₁ ≃ {i : Fin d' // i ∈ active} := (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm
  refine ⟨d₁, le_trans (Finset.card_le_univ active) (by simp), fun j => v (e j).1, fun j => N (e j).1,
    fun j => (Finset.mem_filter.mp (e j).2).2, ?_⟩
  ext x
  simp only [affineGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨fun j => n (e j).1, fun j => hn (e j).1, ?_⟩
    congr 1
    have hsplit : ∑ i : Fin d', (n i : ℤ) * v i = ∑ i ∈ active, (n i : ℤ) * v i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ active) fun i _ hi => ?_
      have hni : N i = 1 := by
        have hnot : ¬ 2 ≤ N i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have h1 := hN i; omega
      have h0 : n i = 0 := by have := hn i; omega
      simp [h0]
    rw [hsplit]
    have hcoe : ∑ i ∈ active, (n i : ℤ) * v i = ∑ i : {i : Fin d' // i ∈ active}, (n i.1 : ℤ) * v i.1 :=
      (Finset.sum_coe_sort active (fun i => (n i : ℤ) * v i)).symm
    rw [hcoe]
    exact Fintype.sum_equiv e (fun j => (n (e j).1 : ℤ) * v (e j).1) (fun i => (n i.1 : ℤ) * v i.1) (fun _ => rfl)
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i => if hi : i ∈ active then m (e.symm ⟨i, hi⟩) else 0, fun i => ?_, ?_⟩
    · dsimp only
      by_cases hi : i ∈ active
      · rw [dif_pos hi]
        have h1 := hm (e.symm ⟨i, hi⟩)
        have h2 : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
        rwa [h2] at h1
      · rw [dif_neg hi]; exact hN i
    · congr 1
      have hsplit : ∑ i : Fin d', ((if hi : i ∈ active then m (e.symm ⟨i, hi⟩) else 0 : ℕ) : ℤ) * v i =
          ∑ i ∈ active, ((if hi : i ∈ active then m (e.symm ⟨i, hi⟩) else 0 : ℕ) : ℤ) * v i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ active) fun i _ hi => by simp [hi]
      rw [hsplit, ← Finset.sum_coe_sort active]
      refine (Fintype.sum_equiv e (fun j => (m j : ℤ) * v (e j).1)
        (fun i : {i // i ∈ active} => ((if hi : i.1 ∈ active then m (e.symm ⟨i.1, hi⟩) else 0 : ℕ) : ℤ) * v i.1) ?_).symm
      intro j
      simp [dif_pos (e j).2]

/-- Covering bound for dilated symmetric GAPs:
    `(symGAPFinset v (fun i => s * (N i - 1))).card ≤ (2 * s + 1) ^ d * (affineGAPFinset x₀ v N).card`
    whenever `d' ≤ d`, `1 ≤ s`, and `∀ i, 2 ≤ N i`. -/
private lemma symGAP_covering_card {d d' : ℕ} (hd' : d' ≤ d) (x₀ : ℤ) (v : Fin d' → ℤ)
    (N : Fin d' → ℕ) (hN : ∀ i, 2 ≤ N i) (s : ℕ) (hs : 1 ≤ s) :
    (symGAPFinset v (fun i => s * (N i - 1))).card ≤ (2 * s + 1) ^ d * (affineGAPFinset x₀ v N).card := by
  classical
  let Kset : Finset (Fin d' → ℤ) := Fintype.piFinset fun _ : Fin d' => Finset.Icc (-(s : ℤ)) (s : ℤ)
  let P0 : Finset ℤ := affineGAPFinset 0 v N
  have hP0_card : P0.card = (affineGAPFinset x₀ v N).card := by
    have himg : affineGAPFinset x₀ v N = P0.image (fun y => x₀ + y) := by
      ext y; simp only [affineGAPFinset, P0, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨∑ i, (n i : ℤ) * v i, ⟨n, hn, by simp⟩, rfl⟩
      · rintro ⟨z, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, by simp⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by linarith)]
  -- Show `symGAPFinset v (fun i => s * (N i - 1)) ⊆ Kset.biUnion (fun k => P0.image (fun y => (∑ i, k i * ((N i - 1 : ℕ) : ℤ) * v i) + y))`!
  have hcov : symGAPFinset v (fun i => s * (N i - 1)) ⊆
      Kset.biUnion fun k => P0.image fun y => (∑ i : Fin d', k i * ((N i - 1 : ℕ) : ℤ) * v i) + y := by
    intro x hx
    simp only [symGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    rcases hx with ⟨n, hn, rfl⟩
    -- For each `i`, write `n i = k_i * (N i - 1) + r_i` with `k_i ∈ [-s, s]` and `0 ≤ r_i < N i`!
    -- Specifically: if `n i = s * (N i - 1)`, take `k_i = s, r_i = 0`; else `k_i = n i / (N i - 1)` (Euclidean div), `r_i = (n i % (N i - 1)).toNat`!
    have hex_i : ∀ i : Fin d', ∃ (ki : ℤ) (ri : ℕ),
        -(s : ℤ) ≤ ki ∧ ki ≤ (s : ℤ) ∧ ri < N i ∧ n i = ki * ((N i - 1 : ℕ) : ℤ) + (ri : ℤ) := by
      intro i
      have hMi : 1 ≤ N i - 1 := by have := hN i; omega
      have hMi_pos : (0 : ℤ) < ((N i - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < N i - 1)
      have hni := hn i
      push_cast at hni
      let ki : ℤ := n i / ((N i - 1 : ℕ) : ℤ)
      let rem : ℤ := n i % ((N i - 1 : ℕ) : ℤ)
      have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hMi_pos.ne'
      have hrem_lt : rem < ((N i - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hMi_pos
      have hdiv : ki * ((N i - 1 : ℕ) : ℤ) + rem = n i := by
        have := Int.mul_ediv_add_emod (n i) ((N i - 1 : ℕ) : ℤ)
        dsimp only [ki, rem]; linarith
      have hki_lo : -(s : ℤ) ≤ ki := by
        by_contra hlt; push Not at hlt
        have h1 : ki ≤ -(s : ℤ) - 1 := by omega
        have h2 : ki * ((N i - 1 : ℕ) : ℤ) ≤ (-(s : ℤ) - 1) * ((N i - 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right h1 hMi_pos.le
        nlinarith
      have hki_hi : ki ≤ (s : ℤ) := by
        by_contra hgt; push Not at hgt
        have h1 : (s : ℤ) + 1 ≤ ki := by omega
        have h2 : ((s : ℤ) + 1) * ((N i - 1 : ℕ) : ℤ) ≤ ki * ((N i - 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right h1 hMi_pos.le
        nlinarith
      refine ⟨ki, rem.toNat, hki_lo, hki_hi, ?_, ?_⟩
      · have hto : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
        have : (rem.toNat : ℤ) < (N i : ℤ) := by omega
        exact_mod_cast this
      · rw [Int.toNat_of_nonneg hrem0]; linarith
    choose k r hklo hkhi hrlt hkr using hex_i
    rw [Finset.mem_biUnion]
    refine ⟨k, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨hklo i, hkhi i⟩, Finset.mem_image.mpr ?_⟩
    refine ⟨∑ i : Fin d', (r i : ℤ) * v i, ?_, ?_⟩
    · simp only [P0, affineGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
      exact ⟨r, hrlt, by simp⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hkr i]; ring
  calc (symGAPFinset v (fun i => s * (N i - 1))).card
      ≤ (Kset.biUnion fun k => P0.image fun y => (∑ i : Fin d', k i * ((N i - 1 : ℕ) : ℤ) * v i) + y).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ k ∈ Kset, (P0.image fun y => (∑ i : Fin d', k i * ((N i - 1 : ℕ) : ℤ) * v i) + y).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Kset, P0.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = Kset.card * P0.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * s + 1) ^ d' * (affineGAPFinset x₀ v N).card := by
        rw [hP0_card]; congr 1
        simp only [Kset, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; omega
    _ ≤ (2 * s + 1) ^ d * (affineGAPFinset x₀ v N).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd')

/-- Exact cardinality of a proper symmetric GAP `symGAPFinset w L`: equals `∏ i, (2 * L i + 1)`. -/
private lemma proper_symGAP_card {d'' : ℕ} (w : Fin d'' → ℤ) (L : Fin d'' → ℕ)
    (hinj : Function.Injective (fun n : (i : Fin d'') → Fin (2 * L i + 1) =>
      ∑ i : Fin d'', ((n i : ℤ) - (L i : ℤ)) * w i)) :
    (symGAPFinset w L).card = ∏ i : Fin d'', (2 * L i + 1) := by
  classical
  let f : ((i : Fin d'') → Fin (2 * L i + 1)) → ℤ := fun n => ∑ i : Fin d'', ((n i : ℤ) - (L i : ℤ)) * w i
  have himg : symGAPFinset w L = Finset.univ.image f := by
    ext x
    simp only [symGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨fun i => ⟨(n i + (L i : ℤ)).toNat, ?_⟩, ?_⟩
      · have h1 := hn i
        have hnn : 0 ≤ n i + (L i : ℤ) := by linarith
        have hto : ((n i + (L i : ℤ)).toNat : ℤ) = n i + (L i : ℤ) := Int.toNat_of_nonneg hnn
        have hlt : ((n i + (L i : ℤ)).toNat : ℤ) < (2 * L i + 1 : ℕ) := by push_cast; linarith
        exact_mod_cast hlt
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hnn : 0 ≤ n i + (L i : ℤ) := by linarith [(hn i).1]
        have hto : ((n i + (L i : ℤ)).toNat : ℤ) = n i + (L i : ℤ) := Int.toNat_of_nonneg hnn
        dsimp only; rw [hto]; ring
    · rintro ⟨m, rfl⟩
      refine ⟨fun i => (m i : ℤ) - (L i : ℤ), fun i => ?_, rfl⟩
      have hlt : (m i : ℤ) < (2 * L i + 1 : ℕ) := by exact_mod_cast (m i).2
      push_cast at hlt
      exact ⟨by linarith [Int.natCast_nonneg (m i).1], by linarith⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
  simp

/-- Doubling cardinality bound for a proper affine GAP `A = x₀ + symGAPFinset w L` of rank `d'' ≤ d`:
    `(A.biUnion fun a => A.image fun b => a + b).card ≤ 2 ^ d * A.card`. -/
private lemma proper_symGAP_doubling_card {d d'' : ℕ} (hd'' : d'' ≤ d) (x₀ : ℤ)
    (w : Fin d'' → ℤ) (L : Fin d'' → ℕ)
    (hinj : Function.Injective (fun n : (i : Fin d'') → Fin (2 * L i + 1) =>
      ∑ i : Fin d'', ((n i : ℤ) - (L i : ℤ)) * w i)) :
    let A := (symGAPFinset w L).image (fun x => x₀ + x)
    (A.biUnion fun a => A.image fun b => a + b).card ≤ 2 ^ d * A.card := by
  classical
  intro A
  have hA_card : A.card = ∏ i : Fin d'', (2 * L i + 1) := by
    rw [Finset.card_image_of_injective _ (fun a b h => by linarith), proper_symGAP_card w L hinj]
  have hsub : (A.biUnion fun a => A.image fun b => a + b) ⊆
      (symGAPFinset w (fun i => 2 * L i)).image (fun x => 2 * x₀ + x) := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_image, A, symGAPFinset, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
    rcases hy with ⟨a, ⟨u, ⟨n₁, hn₁, rfl⟩, rfl⟩, b, ⟨v, ⟨n₂, hn₂, rfl⟩, rfl⟩, rfl⟩
    refine ⟨∑ i : Fin d'', (n₁ i + n₂ i) * w i, ⟨fun i => n₁ i + n₂ i, fun i => ?_, rfl⟩, ?_⟩
    · have h1 := hn₁ i; have h2 := hn₂ i; push_cast; constructor <;> linarith
    · simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have h2_card : (symGAPFinset w (fun i => 2 * L i)).card ≤ ∏ i : Fin d'', (4 * L i + 1) := by
    calc (symGAPFinset w (fun i => 2 * L i)).card
        ≤ (Fintype.piFinset fun i : Fin d'' => Finset.Icc (-((2 * L i : ℕ) : ℤ)) ((2 * L i : ℕ) : ℤ)).card :=
          Finset.card_image_le
      _ = ∏ i : Fin d'', (4 * L i + 1) := by
          simp only [Fintype.card_piFinset, Int.card_Icc]
          refine Finset.prod_congr rfl fun i _ => ?_; omega
  have hprod_le : ∏ i : Fin d'', (4 * L i + 1) ≤ 2 ^ d'' * ∏ i : Fin d'', (2 * L i + 1) := by
    have h1 : ∏ i : Fin d'', (4 * L i + 1) ≤ ∏ i : Fin d'', (2 * (2 * L i + 1)) :=
      Finset.prod_le_prod' fun i _ => by omega
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  calc (A.biUnion fun a => A.image fun b => a + b).card
      ≤ ((symGAPFinset w (fun i => 2 * L i)).image (fun x => 2 * x₀ + x)).card := Finset.card_le_card hsub
    _ ≤ (symGAPFinset w (fun i => 2 * L i)).card := Finset.card_image_le
    _ ≤ ∏ i : Fin d'', (4 * L i + 1) := h2_card
    _ ≤ 2 ^ d'' * ∏ i : Fin d'', (2 * L i + 1) := hprod_le
    _ ≤ 2 ^ d * ∏ i : Fin d'', (2 * L i + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd'')
    _ = 2 ^ d * A.card := by rw [hA_card]

/-- Longest-side proper decomposition of a proper affine GAP `A = x₀ + symGAPFinset w L`:
    if `d'' ≤ d`, `L₀ ≥ 2`, and `A.card ≥ L₀ ^ d`, then there exists `i₀ : Fin d''` with
    `L₀ ≤ 2 * L i₀ + 1`, `w i₀ ≠ 0`, and `ProperSideDecomp A (2 * L i₀ + 1) (w i₀)`. -/
private lemma proper_symGAP_longest_side {d d'' : ℕ} (hd : 1 ≤ d) (hd'' : d'' ≤ d) (x₀ : ℤ)
    (w : Fin d'' → ℤ) (L : Fin d'' → ℕ)
    (hinj : Function.Injective (fun n : (i : Fin d'') → Fin (2 * L i + 1) =>
      ∑ i : Fin d'', ((n i : ℤ) - (L i : ℤ)) * w i))
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hcard : L₀ ^ d ≤ ((symGAPFinset w L).image (fun x => x₀ + x)).card) :
    ∃ i₀ : Fin d'', L₀ ≤ 2 * L i₀ + 1 ∧ w i₀ ≠ 0 ∧
      Nonempty (ProperSideDecomp ((symGAPFinset w L).image (fun x => x₀ + x)) (2 * L i₀ + 1) (w i₀)) := by
  classical
  let A := (symGAPFinset w L).image (fun x => x₀ + x)
  have hA_card : A.card = ∏ i : Fin d'', (2 * L i + 1) := by
    rw [Finset.card_image_of_injective _ (fun a b h => by linarith), proper_symGAP_card w L hinj]
  have hex : ∃ i₀ : Fin d'', L₀ ≤ 2 * L i₀ + 1 := by
    by_contra h
    push Not at h
    have hcard' : L₀ ^ d ≤ A.card := hcard
    cases d'' with
    | zero =>
      have h1 : A.card = 1 := by rw [hA_card]; simp
      have h2 : 2 ≤ L₀ ^ d := le_trans hL₀ (Nat.le_self_pow (by omega) L₀)
      omega
    | succ m =>
      have hprod_lt : ∏ i : Fin (m + 1), (2 * L i + 1) < L₀ ^ (m + 1) := by
        have hle_each : ∀ i : Fin (m + 1), 2 * L i + 1 ≤ L₀ - 1 := fun i => by have := h i; omega
        have h1 : ∏ i : Fin (m + 1), (2 * L i + 1) ≤ (L₀ - 1) ^ (m + 1) := by
          calc ∏ i : Fin (m + 1), (2 * L i + 1) ≤ ∏ _i : Fin (m + 1), (L₀ - 1) := Finset.prod_le_prod' fun i _ => hle_each i
            _ = (L₀ - 1) ^ (m + 1) := by simp
        have h2 : (L₀ - 1) ^ (m + 1) < L₀ ^ (m + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      have hpow : L₀ ^ (m + 1) ≤ L₀ ^ d := Nat.pow_le_pow_right (by omega) hd''
      omega
  rcases hex with ⟨i₀, hi₀⟩
  have hwi₀_ne : w i₀ ≠ 0 := by
    intro h0
    let n₀ : (i : Fin d'') → Fin (2 * L i + 1) := fun i => ⟨0, by omega⟩
    let n₁ : (i : Fin d'') → Fin (2 * L i + 1) := fun i =>
      if h : i = i₀ then ⟨1, by subst h; omega⟩ else ⟨0, by omega⟩
    have heq : (∑ i : Fin d'', ((n₀ i : ℤ) - (L i : ℤ)) * w i) =
        ∑ i : Fin d'', ((n₁ i : ℤ) - (L i : ℤ)) * w i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [h0]
      · simp [n₀, n₁, hi]
    have hne : n₀ ≠ n₁ := fun h => by
      have := congrFun h i₀
      simp [n₀, n₁] at this
    exact hne (hinj heq)
  -- Construct `base := {x₀ - L i₀ * w i₀ + ∑_{i ≠ i₀} (n i - L i) * w i}`!
  let coords : Finset ((i : Fin d'') → Fin (2 * L i + 1)) :=
    Finset.univ.filter fun n => (n i₀).1 = 0
  let baseOf : ((i : Fin d'') → Fin (2 * L i + 1)) → ℤ := fun n =>
    x₀ + ∑ i : Fin d'', ((n i : ℤ) - (L i : ℤ)) * w i
  let B : Finset ℤ := coords.image baseOf
  have hB_ne : B.Nonempty := by
    refine ⟨baseOf (fun i => ⟨0, by omega⟩), Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    simp [coords]
  have hmem : ∀ u : ℤ, u ∈ A ↔ ∃ u' ∈ B, ∃ s : Fin (2 * L i₀ + 1), u = u' + (s : ℤ) * w i₀ := by
    intro u
    constructor
    · intro hu
      simp only [A, symGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc] at hu
      rcases hu with ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      let m : (i : Fin d'') → Fin (2 * L i + 1) := fun i =>
        ⟨(n i + (L i : ℤ)).toNat, by
          have hnn : 0 ≤ n i + (L i : ℤ) := by linarith [(hn i).1]
          have hto : ((n i + (L i : ℤ)).toNat : ℤ) = n i + (L i : ℤ) := Int.toNat_of_nonneg hnn
          have hlt : ((n i + (L i : ℤ)).toNat : ℤ) < (2 * L i + 1 : ℕ) := by push_cast; linarith [(hn i).2]
          exact_mod_cast hlt⟩
      let m0 : (i : Fin d'') → Fin (2 * L i + 1) := fun i =>
        if h : i = i₀ then ⟨0, by omega⟩ else m i
      refine ⟨baseOf m0, Finset.mem_image.mpr ⟨m0, by simp [coords, m0], rfl⟩, m i₀, ?_⟩
      dsimp only [baseOf]
      have hsum_diff : (∑ i : Fin d'', n i * w i) =
          (∑ i : Fin d'', ((m0 i : ℤ) - (L i : ℤ)) * w i) + ((m i₀ : ℤ)) * w i₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, n i * w i =
            ∑ i ∈ Finset.univ.erase i₀, ((m0 i : ℤ) - (L i : ℤ)) * w i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hnn : 0 ≤ n i + (L i : ℤ) := by linarith [(hn i).1]
          have hto : ((n i + (L i : ℤ)).toNat : ℤ) = n i + (L i : ℤ) := Int.toNat_of_nonneg hnn
          simp only [m0, dif_neg hne, m, hto]; ring
        have h0 : n i₀ * w i₀ = (((m0 i₀ : ℤ) - (L i₀ : ℤ)) * w i₀) + ((m i₀ : ℤ)) * w i₀ := by
          have hnn : 0 ≤ n i₀ + (L i₀ : ℤ) := by linarith [(hn i₀).1]
          have hto : ((n i₀ + (L i₀ : ℤ)).toNat : ℤ) = n i₀ + (L i₀ : ℤ) := Int.toNat_of_nonneg hnn
          simp only [m0, dif_pos rfl, m, hto, Fin.val_mk, Nat.cast_zero]; ring
        linarith
      linarith
    · rintro ⟨u', hu', s, rfl⟩
      rcases Finset.mem_image.mp hu' with ⟨m0, hm0, rfl⟩
      have hm0_0 : (m0 i₀).1 = 0 := (Finset.mem_filter.mp hm0).2
      let m : (i : Fin d'') → Fin (2 * L i + 1) := fun i =>
        if h : i = i₀ then h ▸ s else m0 i
      simp only [A, symGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨∑ i : Fin d'', ((m i : ℤ) - (L i : ℤ)) * w i,
        ⟨fun i => (m i : ℤ) - (L i : ℤ), fun i => ?_, rfl⟩, ?_⟩
      · have hlt : (m i : ℤ) < (2 * L i + 1 : ℕ) := by exact_mod_cast (m i).2
        push_cast at hlt
        exact ⟨by linarith [Int.natCast_nonneg (m i).1], by linarith⟩
      · dsimp only [baseOf]
        have hsum_eq : (∑ i : Fin d'', ((m i : ℤ) - (L i : ℤ)) * w i) =
            (∑ i : Fin d'', ((m0 i : ℤ) - (L i : ℤ)) * w i) + (s : ℤ) * w i₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, ((m i : ℤ) - (L i : ℤ)) * w i =
              ∑ i ∈ Finset.univ.erase i₀, ((m0 i : ℤ) - (L i : ℤ)) * w i :=
            Finset.sum_congr rfl fun i hi => by simp [m, (Finset.mem_erase.mp hi).1]
          have h0 : ((m i₀ : ℤ) - (L i₀ : ℤ)) * w i₀ = ((m0 i₀ : ℤ) - (L i₀ : ℤ)) * w i₀ + (s : ℤ) * w i₀ := by
            simp only [m, dif_pos rfl, hm0_0, Nat.cast_zero]; ring
          linarith
        linarith
  have hinj_decomp : ∀ u₁ ∈ B, ∀ s₁ : Fin (2 * L i₀ + 1), ∀ u₂ ∈ B, ∀ s₂ : Fin (2 * L i₀ + 1),
      u₁ + (s₁ : ℤ) * w i₀ = u₂ + (s₂ : ℤ) * w i₀ → u₁ = u₂ ∧ s₁ = s₂ := by
    intro u₁ hu₁ s₁ u₂ hu₂ s₂ heq
    rcases Finset.mem_image.mp hu₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨m₂, hm₂, rfl⟩
    have hm1_0 : (m₁ i₀).1 = 0 := (Finset.mem_filter.mp hm₁).2
    have hm2_0 : (m₂ i₀).1 = 0 := (Finset.mem_filter.mp hm₂).2
    let n₁ : (i : Fin d'') → Fin (2 * L i + 1) := fun i => if h : i = i₀ then h ▸ s₁ else m₁ i
    let n₂ : (i : Fin d'') → Fin (2 * L i + 1) := fun i => if h : i = i₀ then h ▸ s₂ else m₂ i
    have hsum1 : x₀ + ∑ i : Fin d'', ((n₁ i : ℤ) - (L i : ℤ)) * w i = baseOf m₁ + (s₁ : ℤ) * w i₀ := by
      dsimp only [baseOf]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, ((n₁ i : ℤ) - (L i : ℤ)) * w i =
          ∑ i ∈ Finset.univ.erase i₀, ((m₁ i : ℤ) - (L i : ℤ)) * w i :=
        Finset.sum_congr rfl fun i hi => by simp [n₁, (Finset.mem_erase.mp hi).1]
      have h0 : ((n₁ i₀ : ℤ) - (L i₀ : ℤ)) * w i₀ = ((m₁ i₀ : ℤ) - (L i₀ : ℤ)) * w i₀ + (s₁ : ℤ) * w i₀ := by
        simp only [n₁, dif_pos rfl, hm1_0, Nat.cast_zero]; ring
      linarith
    have hsum2 : x₀ + ∑ i : Fin d'', ((n₂ i : ℤ) - (L i : ℤ)) * w i = baseOf m₂ + (s₂ : ℤ) * w i₀ := by
      dsimp only [baseOf]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, ((n₂ i : ℤ) - (L i : ℤ)) * w i =
          ∑ i ∈ Finset.univ.erase i₀, ((m₂ i : ℤ) - (L i : ℤ)) * w i :=
        Finset.sum_congr rfl fun i hi => by simp [n₂, (Finset.mem_erase.mp hi).1]
      have h0 : ((n₂ i₀ : ℤ) - (L i₀ : ℤ)) * w i₀ = ((m₂ i₀ : ℤ) - (L i₀ : ℤ)) * w i₀ + (s₂ : ℤ) * w i₀ := by
        simp only [n₂, dif_pos rfl, hm2_0, Nat.cast_zero]; ring
      linarith
    have hn_eq : n₁ = n₂ := hinj (by linarith)
    have hs_eq : s₁ = s₂ := by
      have := congrFun hn_eq i₀
      simpa [n₁, n₂] using this
    subst hs_eq
    exact ⟨by linarith, rfl⟩
  exact ⟨i₀, hi₀, hwi₀_ne, ⟨⟨B, hB_ne, hmem, hinj_decomp⟩⟩⟩

/-- **Fourier `L²` shift bound via Plancherel**:
    For finitely supported `p : GroupPMF ℤ`, finitely supported `μ : ℤ → ℝ` (supported on `A`),
    `s : ℤ`, and `ε ≥ 0`, if `‖1 - exp(2π i s ξ)‖ * ‖charFn p ξ‖ ≤ ε` for all `ξ ∈ [0, 1]`, then
    `∑ x ∈ S, ((p * μ)(x) - (p * μ)(x - s))^2 ≤ ε^2 * ∑ u ∈ A, (μ u)^2`
    whenever `S` contains the supports of `p * μ` and `τ_s(p * μ)`. -/
private lemma fourier_shift_l2_bound (p : GroupPMF ℤ) (Sp A S : Finset ℤ)
    (hSp : ∀ x ∉ Sp, p.pmf x = 0) (μ : ℤ → ℝ) (hμ : ∀ u ∉ A, μ u = 0)
    (s : ℤ) (ε : ℝ) (hε : 0 ≤ ε)
    (hS : ∀ x : ℤ, (∑ u ∈ A, p.pmf (x - u) * μ u) - (∑ u ∈ A, p.pmf (x - s - u) * μ u) ≠ 0 → x ∈ S)
    (hfreq : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (ξ : ℂ))‖ * ‖charFn p ξ‖ ≤ ε) :
    ∑ x ∈ S, ((∑ u ∈ A, p.pmf (x - u) * μ u) - (∑ u ∈ A, p.pmf (x - s - u) * μ u)) ^ 2 ≤
      ε ^ 2 * ∑ u ∈ A, (μ u) ^ 2 := by
  let g : ℤ → ℝ := fun x => (∑ u ∈ A, p.pmf (x - u) * μ u) - (∑ u ∈ A, p.pmf (x - s - u) * μ u)
  rw [plancherel_finset S g, plancherel_finset A μ, ← intervalIntegral.integral_const_mul]
  -- Pointwise Fourier factorization: `ĝ(ξ) = (1 - e^{2π i s ξ}) * p̂(ξ) * μ̂(ξ)`!
  have hfac : ∀ ξ : ℝ,
      (∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
      ((1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (ξ : ℂ))) *
        charFn p ξ * (∑ u ∈ A, (μ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) := by
    intro ξ
    let e : ℤ → ℂ := fun z => Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (ξ : ℂ))
    have he_add : ∀ a b : ℤ, e (a + b) = e a * e b := fun a b => by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hchar : charFn p ξ = ∑ y ∈ Sp, (p.pmf y : ℂ) * e y := by
      unfold charFn
      rw [tsum_eq_sum (s := Sp) fun y hy => by rw [hSp y hy]; simp]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [e]; congr 1; congr 1; ring
    rw [hchar]
    let T : Finset ℤ := S ∪ (Sp.biUnion fun y => A.image fun u => y + u) ∪
      (Sp.biUnion fun y => A.image fun u => y + u + s)
    have hS_eq : ∑ x ∈ S, (g x : ℂ) * e x = ∑ x ∈ T, (g x : ℂ) * e x := by
      refine Finset.sum_subset (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) fun x _ hx => ?_
      have hg0 : g x = 0 := by by_contra hne; exact hx (hS x hne)
      simp [hg0]
    rw [hS_eq]
    have hsplit : ∑ x ∈ T, (g x : ℂ) * e x =
        (∑ x ∈ T, (∑ u ∈ A, (p.pmf (x - u) * μ u : ℂ)) * e x) -
        (∑ x ∈ T, (∑ u ∈ A, (p.pmf (x - s - u) * μ u : ℂ)) * e x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]; push_cast; ring
    have h1 : (∑ x ∈ T, (∑ u ∈ A, (p.pmf (x - u) * μ u : ℂ)) * e x) =
        (∑ y ∈ Sp, (p.pmf y : ℂ) * e y) * (∑ u ∈ A, (μ u : ℂ) * e u) := by
      have hlhs : (∑ x ∈ T, (∑ u ∈ A, (p.pmf (x - u) * μ u : ℂ)) * e x) =
          ∑ u ∈ A, ∑ x ∈ T, (p.pmf (x - u) * μ u : ℂ) * e x := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hrhs : (∑ y ∈ Sp, (p.pmf y : ℂ) * e y) * (∑ u ∈ A, (μ u : ℂ) * e u) =
          ∑ u ∈ A, ∑ y ∈ Sp, (p.pmf y : ℂ) * e y * ((μ u : ℂ) * e u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hbij : ∑ x ∈ T, (p.pmf (x - u) * μ u : ℂ) * e x =
          ∑ y ∈ Sp, (p.pmf y : ℂ) * e y * ((μ u : ℂ) * e u) := by
        have hsub : ∀ x ∈ T, (p.pmf (x - u) * μ u : ℂ) * e x =
            if x - u ∈ Sp then (p.pmf (x - u) : ℂ) * e (x - u) * ((μ u : ℂ) * e u) else 0 := fun x _ => by
          by_cases hxu : x - u ∈ Sp
          · rw [if_pos hxu]
            have hx_eq : e x = e (x - u) * e u := by rw [← he_add]; congr 1; ring
            rw [hx_eq]; push_cast; ring
          · rw [if_neg hxu, hSp _ hxu]; simp
        rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ => x - u) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x₁ _ x₂ _ h => by linarith)
          (fun y hy => ⟨y + u, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩)), by simpa using hy⟩, by ring⟩)
          (fun x _ => rfl)
      exact hbij
    have h2 : (∑ x ∈ T, (∑ u ∈ A, (p.pmf (x - s - u) * μ u : ℂ)) * e x) =
        e s * (∑ y ∈ Sp, (p.pmf y : ℂ) * e y) * (∑ u ∈ A, (μ u : ℂ) * e u) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      have hsub : ∀ x ∈ T, (p.pmf (x - s - u) * μ u : ℂ) * e x =
          if x - s - u ∈ Sp then e s * ((p.pmf (x - s - u) : ℂ) * e (x - s - u)) * ((μ u : ℂ) * e u) else 0 := fun x _ => by
        by_cases hxu : x - s - u ∈ Sp
        · rw [if_pos hxu]
          have hx_eq : e x = e s * e (x - s - u) * e u := by
            rw [← he_add, ← he_add]; congr 1; ring
          rw [hx_eq]; push_cast; ring
        · rw [if_neg hxu, hSp _ hxu]; simp
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x - s - u) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h => by linarith)
        (fun y hy => ⟨y + u + s, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩), by
            have : y + u + s - s - u = y := by ring
            rw [this]; exact hy⟩, by ring⟩)
        (fun x _ => rfl)
    rw [hsplit, h1, h2]; ring
  have hcont_g : Continuous (fun ξ : ℝ =>
      ‖∑ x ∈ S, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ ^ 2) :=
    ((continuous_finset_sum' S _ fun x _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm).pow 2
  have hcont_μ : Continuous (fun ξ : ℝ =>
      ε ^ 2 * ‖∑ u ∈ A, (μ u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))‖ ^ 2) :=
    continuous_const.mul (((continuous_finset_sum' A _ fun u _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm).pow 2)
  refine intervalIntegral.integral_mono_on zero_le_one
    (hcont_g.intervalIntegrable (μ := volume) 0 1) (hcont_μ.intervalIntegrable (μ := volume) 0 1) fun ξ hξ => ?_
  rw [hfac ξ, norm_mul, norm_mul, mul_pow, mul_pow]
  have hle : (‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (ξ : ℂ))‖ * ‖charFn p ξ‖) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hfreq ξ hξ) 2
  rw [mul_pow] at hle
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Characteristic function of `p.convPow n` equals `(charFn p ξ) ^ n`. -/
private lemma charFn_convPow (p : GroupPMF ℤ) (Sp : Finset ℤ) (hSp : ∀ x ∉ Sp, p.pmf x = 0)
    (n : ℕ) (ξ : ℝ) :
    charFn (p.convPow n) ξ = (charFn p ξ) ^ n := by
  induction n with
  | zero =>
    unfold charFn GroupPMF.convPow GroupPMF.dirac
    rw [tsum_eq_single (0 : ℤ) (fun x hx => by simp [hx])]
    simp
  | succ m ih =>
    rw [pow_succ, ← ih, GroupPMF.convPow]
    -- Finite support of `p.convPow m`:
    have hfin_m : ∃ Sm : Finset ℤ, ∀ x ∉ Sm, (p.convPow m).pmf x = 0 := by
      clear ih
      induction m with
      | zero => exact ⟨{0}, fun x hx => by simp only [Finset.mem_singleton] at hx; simp [GroupPMF.convPow, GroupPMF.dirac, hx]⟩
      | succ k ihk =>
        rcases ihk with ⟨Sk, hSk⟩
        refine ⟨Sk.biUnion fun a => Sp.image fun b => a + b, fun x hx => ?_⟩
        rw [GroupPMF.convPow, GroupPMF.conv_pmf_eq]
        rw [show (fun a : ℤ => (p.convPow k).pmf a * p.pmf (x - a)) = fun _ => 0 from funext fun a => by
          by_cases ha : a ∈ Sk
          · by_cases hb : x - a ∈ Sp
            · exfalso; apply hx; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨x - a, hb, by ring⟩⟩
            · rw [hSp _ hb, mul_zero]
          · rw [hSk a ha, zero_mul], tsum_zero]
    rcases hfin_m with ⟨Sm, hSm⟩
    let T := Sm.biUnion fun a => Sp.image fun b => a + b
    have hT : ∀ x ∉ T, ((p.convPow m).conv p).pmf x = 0 := fun x hx => by
      rw [GroupPMF.conv_pmf_eq]
      rw [show (fun a : ℤ => (p.convPow m).pmf a * p.pmf (x - a)) = fun _ => 0 from funext fun a => by
        by_cases ha : a ∈ Sm
        · by_cases hb : x - a ∈ Sp
          · exfalso; apply hx; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨x - a, hb, by ring⟩⟩
          · rw [hSp _ hb, mul_zero]
        · rw [hSm a ha, zero_mul], tsum_zero]
    let e : ℤ → ℂ := fun z => Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (z : ℂ))
    have he_add : ∀ a b : ℤ, e (a + b) = e a * e b := fun a b => by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    unfold charFn
    rw [tsum_eq_sum (s := T) fun x hx => by rw [hT x hx]; simp,
        tsum_eq_sum (s := Sm) fun a ha => by rw [hSm a ha]; simp,
        tsum_eq_sum (s := Sp) fun b hb => by rw [hSp b hb]; simp]
    change ∑ x ∈ T, (((p.convPow m).conv p).pmf x : ℂ) * e x =
      (∑ a ∈ Sm, ((p.convPow m).pmf a : ℂ) * e a) * (∑ b ∈ Sp, (p.pmf b : ℂ) * e b)
    have hconv_sum : ∀ x ∈ T, (((p.convPow m).conv p).pmf x : ℂ) * e x =
        ∑ a ∈ Sm, ((p.convPow m).pmf a : ℂ) * (p.pmf (x - a) : ℂ) * e x := fun x _ => by
      rw [GroupPMF.conv_pmf_eq, tsum_eq_sum (s := Sm) fun a ha => by rw [hSm a ha, zero_mul]]
      push_cast; rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl hconv_sum, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    have hsub : ∀ x ∈ T, ((p.convPow m).pmf a : ℂ) * (p.pmf (x - a) : ℂ) * e x =
        if x - a ∈ Sp then ((p.convPow m).pmf a : ℂ) * e a * ((p.pmf (x - a) : ℂ) * e (x - a)) else 0 := fun x _ => by
      by_cases hxa : x - a ∈ Sp
      · rw [if_pos hxa]
        have hx_eq : e x = e a * e (x - a) := by rw [← he_add]; congr 1; ring
        rw [hx_eq]; ring
      · rw [if_neg hxa, hSp _ hxa]; simp
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    exact Finset.sum_bij (fun x _ => x - a) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x₁ _ x₂ _ h => by linarith)
      (fun b hb => ⟨a + b, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, by simpa using hb⟩, by ring⟩)
      (fun x _ => rfl)

end ApproxPeriodHelpers

section TheoremsFiveAndSix

/-- Elementary `e^y ≥ y + 1` helper: for `y ≥ 0`, `y ≤ Real.exp y`. -/
private lemma self_le_exp (y : ℝ) : y ≤ Real.exp y := by
  linarith [Real.add_one_le_exp y]

/-- Telescoping phase bound on `ℂ`: `‖1 - exp(2π i (ℓ * r) ξ)‖ ≤ ℓ * ‖1 - exp(2π i r₀ ξ)‖`
    when `r = r₀.natAbs`. -/
private lemma norm_one_sub_exp_mul_le (r₀ : ℤ) (ℓ : ℕ) (ξ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * ((ℓ : ℂ) * (r₀.natAbs : ℂ)) * (ξ : ℂ))‖ ≤
      (ℓ : ℝ) * ‖Complex.exp (2 * Real.pi * Complex.I * (r₀ : ℂ) * (ξ : ℂ)) - 1‖ := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r₀.natAbs : ℂ) * (ξ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I * (r₀.natAbs : ℂ) * (ξ : ℂ)) =
        (((2 * Real.pi * (r₀.natAbs : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [show z = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hpow : Complex.exp (2 * Real.pi * Complex.I * ((ℓ : ℂ) * (r₀.natAbs : ℂ)) * (ξ : ℂ)) = z ^ ℓ := by
    rw [show z = Complex.exp _ from rfl, ← Complex.exp_nat_mul]; congr 1; ring
  rw [hpow]
  have htel : ∀ k : ℕ, ‖(1 : ℂ) - z ^ k‖ ≤ (k : ℝ) * ‖(1 : ℂ) - z‖ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (1 : ℂ) - z ^ (k + 1) = ((1 : ℂ) - z ^ k) + z ^ k * ((1 : ℂ) - z) := by ring
      rw [hsplit]
      calc ‖((1 : ℂ) - z ^ k) + z ^ k * ((1 : ℂ) - z)‖
          ≤ ‖(1 : ℂ) - z ^ k‖ + ‖z ^ k * ((1 : ℂ) - z)‖ := norm_add_le _ _
        _ = ‖(1 : ℂ) - z ^ k‖ + ‖(1 : ℂ) - z‖ := by rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
        _ ≤ (k : ℝ) * ‖(1 : ℂ) - z‖ + ‖(1 : ℂ) - z‖ := add_le_add ih (le_refl _)
        _ = ((k + 1 : ℕ) : ℝ) * ‖(1 : ℂ) - z‖ := by push_cast; ring
  have hsym : ‖(1 : ℂ) - z‖ = ‖Complex.exp (2 * Real.pi * Complex.I * (r₀ : ℂ) * (ξ : ℂ)) - 1‖ := by
    rcases Int.natAbs_eq r₀ with hpos | hneg
    · have hcast : (r₀ : ℂ) = (r₀.natAbs : ℂ) := by rw [hpos]; simp
      rw [hcast, norm_sub_rev]
    · have hcast : (r₀ : ℂ) = -(r₀.natAbs : ℂ) := by rw [hneg]; simp
      rw [hcast]
      have hinv : Complex.exp (2 * Real.pi * Complex.I * -(r₀.natAbs : ℂ) * (ξ : ℂ)) = z⁻¹ := by
        rw [show z = Complex.exp _ from rfl, ← Complex.exp_neg]; congr 1; ring
      rw [hinv]
      have hfact : z⁻¹ - 1 = z⁻¹ * ((1 : ℂ) - z) := by
        have hz0 : z ≠ 0 := Complex.exp_ne_zero _
        field_simp [hz0]
      rw [hfact, norm_mul, norm_inv, hz_norm, inv_one, one_mul]
  rw [← hsym]
  exact htel ℓ

private lemma entropy_map_le_finSupp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (P : GroupPMF α) (S : Finset α) (hS : ∀ a ∉ S, P.pmf a = 0) :
    (P.map f).entropy ≤ P.entropy := by
  classical
  have hmap_sum : ∀ b : β, (P.map f).pmf b = ∑ a ∈ S, if f a = b then P.pmf a else 0 := fun b => by
    unfold GroupPMF.map; dsimp only
    rw [tsum_eq_sum (s := S) fun a ha => by split_ifs; exact hS a ha; rfl]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
  have hmap_zero : ∀ b ∉ S.image f, (P.map f).pmf b = 0 := fun b hb => by
    rw [hmap_sum b]
    exact Finset.sum_eq_zero fun a ha => if_neg fun h => hb (Finset.mem_image.mpr ⟨a, ha, h⟩)
  unfold GroupPMF.entropy
  rw [tsum_eq_sum (s := S.image f) fun b hb => by rw [hmap_zero b hb]; simp [entTerm]]
  rw [tsum_eq_sum (s := S) fun a ha => by rw [hS a ha]; simp [entTerm]]
  have hpart : ∑ a ∈ S, entTerm (P.pmf a) =
      ∑ b ∈ S.image f, ∑ a ∈ S.filter (fun a => f a = b), entTerm (P.pmf a) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ha => ⟨f a, ⟨a, ha, rfl⟩, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  rw [hpart]
  refine Finset.sum_le_sum fun b _ => ?_
  have hpb_eq : (P.map f).pmf b = ∑ a ∈ S.filter (fun a => f a = b), P.pmf a := by
    rw [hmap_sum b, ← Finset.sum_filter]
  by_cases hpb0 : (P.map f).pmf b ≤ 0
  · have : entTerm ((P.map f).pmf b) = 0 := if_pos hpb0
    rw [this]
    exact Finset.sum_nonneg fun a _ => entTerm_nonneg (P.nonneg a) (P.le_one a)
  · have hpb_pos : 0 < (P.map f).pmf b := lt_of_not_ge hpb0
    unfold entTerm; rw [if_neg hpb0, hpb_eq, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases ha0 : P.pmf a ≤ 0
    · have haeq : P.pmf a = 0 := le_antisymm ha0 (P.nonneg a)
      simp [haeq]
    · have ha_pos : 0 < P.pmf a := lt_of_not_ge ha0
      rw [if_neg ha0]
      have hle : P.pmf a ≤ (P.map f).pmf b := by
        rw [hpb_eq]; exact Finset.single_le_sum (fun x _ => P.nonneg x) ha
      have hlog : Real.log (P.pmf a) ≤ Real.log ((P.map f).pmf b) := Real.log_le_log ha_pos hle
      rw [← hpb_eq]; nlinarith

private lemma map_addHom_conv_finSupp {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (P Q : GroupPMF G)
    (SP : Finset G) (hSP : ∀ a ∉ SP, P.pmf a = 0)
    (SQ : Finset G) (hSQ : ∀ b ∉ SQ, Q.pmf b = 0) :
    (P.conv Q).map f = (P.map f).conv (Q.map f) := by
  classical
  ext z
  have hPQ_supp : ∀ x ∉ SP.biUnion (fun a => SQ.image fun b => a + b), (P.conv Q).pmf x = 0 := fun x hx => by
    rw [GroupPMF.conv_pmf_eq]
    rw [show (fun a : G => P.pmf a * Q.pmf (x - a)) = fun _ => 0 from funext fun a => by
      by_cases ha : a ∈ SP
      · by_cases hb : x - a ∈ SQ
        · exfalso; apply hx; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨x - a, hb, by abel⟩⟩
        · rw [hSQ _ hb, mul_zero]
      · rw [hSP a ha, zero_mul], tsum_zero]
  have hL : ((P.conv Q).map f).pmf z = ∑ a ∈ SP, ∑ b ∈ SQ, if f a + f b = z then P.pmf a * Q.pmf b else 0 := by
    unfold GroupPMF.map; dsimp only
    rw [tsum_eq_sum (s := SP.biUnion fun a => SQ.image fun b => a + b) fun x hx => by
      split_ifs; exact hPQ_supp x hx; rfl]
    have hterm : ∀ x ∈ SP.biUnion fun a => SQ.image fun b => a + b,
        (if f x = z then (P.conv Q).pmf x else 0) =
        ∑ a ∈ SP, ∑ b ∈ SQ, if a + b = x ∧ f a + f b = z then P.pmf a * Q.pmf b else 0 := fun x _ => by
      rw [GroupPMF.conv_pmf_eq, tsum_eq_sum (s := SP) fun a ha => by rw [hSP a ha, zero_mul]]
      by_cases hfx : f x = z
      · rw [if_pos hfx]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hxa : x - a ∈ SQ
        · rw [Finset.sum_eq_single (x - a)]
          · have hadd : a + (x - a) = x := by abel
            have hf : f a + f (x - a) = z := by rw [← map_add, hadd, hfx]
            rw [if_pos ⟨hadd, hf⟩]
          · intro b _ hb; rw [if_neg fun h => hb (by rw [← h.1]; abel)]
          · intro h; exact absurd hxa h
        · rw [hSQ _ hxa, mul_zero]; symm
          exact Finset.sum_eq_zero fun b hb => if_neg fun h => hxa (by convert hb using 1; rw [← h.1]; abel)
      · rw [if_neg hfx]; symm
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => hfx ?_
        rw [← h.1, map_add, h.2]
    refine (Finset.sum_congr rfl (g := fun x => ∑ a ∈ SP, ∑ b ∈ SQ, if a + b = x ∧ f a + f b = z then P.pmf a * Q.pmf b else 0) fun x hx => ?_).trans ?_
    · rw [← hterm x hx]; by_cases hfx : f x = z <;> simp [hfx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_eq_single (a + b)]
    · by_cases hfab : f a + f b = z
      · rw [if_pos ⟨rfl, hfab⟩, if_pos hfab]
      · rw [if_neg (fun h => hfab h.2), if_neg hfab]
    · intro x _ hx; rw [if_neg fun h => hx h.1.symm]
    · intro h; exfalso; apply h
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  have hR : ((P.map f).conv (Q.map f)).pmf z = ∑ a ∈ SP, ∑ b ∈ SQ, if f a + f b = z then P.pmf a * Q.pmf b else 0 := by
    rw [GroupPMF.conv_pmf_eq]
    have hPf : ∀ u : H, (P.map f).pmf u = ∑ a ∈ SP, if f a = u then P.pmf a else 0 := fun u => by
      unfold GroupPMF.map; dsimp only
      rw [tsum_eq_sum (s := SP) fun a ha => by split_ifs; exact hSP a ha; rfl]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    have hQf : ∀ v : H, (Q.map f).pmf v = ∑ b ∈ SQ, if f b = v then Q.pmf b else 0 := fun v => by
      unfold GroupPMF.map; dsimp only
      rw [tsum_eq_sum (s := SQ) fun b hb => by split_ifs; exact hSQ b hb; rfl]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
    rw [tsum_eq_sum (s := SP.image f) fun u hu => by
      rw [hPf u, Finset.sum_eq_zero fun a ha => if_neg fun h => hu (Finset.mem_image.mpr ⟨a, ha, h⟩), zero_mul]]
    have hterm : ∀ u ∈ SP.image f, (P.map f).pmf u * (Q.map f).pmf (z - u) =
        ∑ a ∈ SP, ∑ b ∈ SQ, if f a = u ∧ f b = z - u then P.pmf a * Q.pmf b else 0 := fun u _ => by
      rw [hPf u, hQf (z - u), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : f a = u <;> by_cases hb : f b = z - u <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · by_cases hfab : f a + f b = z
      · rw [if_pos ⟨rfl, by rw [← hfab]; abel⟩, if_pos hfab]
      · rw [if_neg (fun h => hfab (by rw [h.2]; abel)), if_neg hfab]
    · intro u _ hu; rw [if_neg fun h => hu h.1.symm]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨a, ha, rfl⟩) h
  exact hL.trans hR.symm

set_option maxHeartbeats 400000 in
private lemma approx_period_param_bound (H : InverseAdditiveHypotheses)
    (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let c : ℕ := (2 * H.s + 1) ^ H.d
    let D₀ : ℝ := H.B + Real.log (c : ℝ)
    let K₁ : ℝ := H.B + ((H.d : ℝ) + 1) + (c : ℝ)
    let K₂ : ℝ := 2 * (K₁ + 2) + 2 * (D₀ + 3)
    let K₃ : ℝ := K₁ + 20
    let C_per : ℝ := 2 * K₂ + K₃ + 10 + H.B + (H.d : ℝ) + 1
    let m : ℕ := Nat.ceil (Real.exp (H.B / δ))
    let C₁ : ℝ := (2 : ℝ) ^ H.d * (c : ℝ) * (m : ℝ)
    let a : ℝ := (δ / (2 * C₁)) ^ n
    let K₀ : ℕ := Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2)
    let J : ℕ := max 2 (Nat.ceil (4 * Real.pi * (n : ℝ) * C₁ / δ))
    let R : ℕ := max 1 ((K₀ * J) ^ K₀)
    let L₀ : ℕ := max 2 (Nat.ceil ((1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ))))
    H.B + (H.d : ℝ) * Real.log (L₀ : ℝ) ≤ Real.exp (C_per * (n : ℝ) / δ) := by
  intro c D₀ K₁ K₂ K₃ C_per m C₁ a K₀ J R L₀
  have hB_pos : 0 < H.B := by linarith [H.hB]
  have hc_ge1 : 1 ≤ c := Nat.one_le_pow H.d (2 * H.s + 1) (by omega)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hD₀_ge1 : 1 ≤ D₀ := by
    have hlog0 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc_ge1)
    dsimp only [D₀]; linarith [H.hB]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ Real.exp (H.B / δ) := Real.one_le_exp (by positivity)
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hC₁_ge1 : 1 ≤ C₁ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ H.d := one_le_pow₀ (by norm_num)
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    dsimp only [C₁]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (2 : ℝ) ^ H.d * (c : ℝ) * (m : ℝ) :=
        mul_le_mul (mul_le_mul h2 hc1 zero_le_one (by positivity)) hm1 zero_le_one (by positivity)
  have hC₁_pos : 0 < C₁ := by linarith
  have ha_pos : 0 < a := pow_pos (div_pos hδ0 (by linarith)) n
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hL₀2 : 2 ≤ L₀ := le_max_left _ _
  let x : ℝ := (n : ℝ) / δ
  have hx4 : 4 ≤ x := by
    dsimp only [x]; rw [le_div_iff₀ hδ0]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hx_pos : 0 < x := by linarith
  have hinvδ : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hm_le : (m : ℝ) ≤ 2 * Real.exp (H.B / δ) := by
    have h1 : (m : ℝ) < Real.exp (H.B / δ) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (H.B / δ) := Real.one_le_exp (by positivity)
    linarith
  have hC₁_le : C₁ ≤ Real.exp (K₁ / δ) := by
    have h2d : (2 : ℝ) ^ (H.d + 1) ≤ Real.exp ((H.d : ℝ) + 1) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (H.d + 1) ≤ (Real.exp 1) ^ (H.d + 1) := pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp ((H.d : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hc_le : (c : ℝ) ≤ Real.exp (c : ℝ) := self_le_exp _
    have hmul : C₁ ≤ Real.exp (((H.d : ℝ) + 1) + (c : ℝ) + H.B / δ) := by
      calc C₁ = (2 : ℝ) ^ H.d * (c : ℝ) * (m : ℝ) := rfl
        _ ≤ (2 : ℝ) ^ H.d * (c : ℝ) * (2 * Real.exp (H.B / δ)) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (2 : ℝ) ^ (H.d + 1) * (c : ℝ) * Real.exp (H.B / δ) := by rw [pow_succ]; ring
        _ ≤ Real.exp ((H.d : ℝ) + 1) * Real.exp (c : ℝ) * Real.exp (H.B / δ) := by
            have h1 := mul_le_mul h2d hc_le (Nat.cast_nonneg c) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (((H.d : ℝ) + 1) + (c : ℝ) + H.B / δ) := by rw [← Real.exp_add, ← Real.exp_add]
    refine le_trans hmul (Real.exp_le_exp.mpr ?_)
    have h1 : (1 : ℝ) ≤ 1 / δ := by linarith
    have h2 : ((H.d : ℝ) + 1 + (c : ℝ)) * 1 ≤ ((H.d : ℝ) + 1 + (c : ℝ)) * (1 / δ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hrew : K₁ / δ = H.B / δ + ((H.d : ℝ) + 1 + (c : ℝ)) * (1 / δ) := by
      dsimp only [K₁]; ring
    linarith
  have hinv_a_le : a⁻¹ ≤ Real.exp ((K₁ + 2) * x) := by
    have hbase : 2 * C₁ / δ ≤ Real.exp ((K₁ + 2) / δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp (1 / δ) := by linarith [Real.add_one_le_exp (1 / δ)]
      have h1δ : 1 / δ ≤ Real.exp (1 / δ) := self_le_exp _
      calc 2 * C₁ / δ = 2 * (1 / δ) * C₁ := by ring
        _ ≤ Real.exp (1 / δ) * Real.exp (1 / δ) * Real.exp (K₁ / δ) := by
            have ha1 := mul_le_mul h2 h1δ (by positivity) (Real.exp_pos _).le
            exact mul_le_mul ha1 hC₁_le hC₁_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp ((K₁ + 2) / δ) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have ha_inv : a⁻¹ = (2 * C₁ / δ) ^ n := by dsimp only [a]; rw [← inv_pow, inv_div]
    rw [ha_inv]
    calc (2 * C₁ / δ) ^ n ≤ (Real.exp ((K₁ + 2) / δ)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp ((K₁ + 2) * x) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [x]; ring
  have hK₀_le : (K₀ : ℝ) ≤ Real.exp (K₂ * x) := by
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h8
        _ = 3 := Real.log_exp 3
    have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have h1 : (K₀ : ℝ) ≤ 2 * (D₀ + Real.log 8) / a ^ 2 := Nat.floor_le (by positivity)
    have h2 : 2 * (D₀ + Real.log 8) ≤ Real.exp (2 * (D₀ + 3) * x) := by
      calc 2 * (D₀ + Real.log 8) ≤ 2 * (D₀ + 3) := by linarith
        _ ≤ 2 * (D₀ + 3) * x := by nlinarith [hD₀_ge1]
        _ ≤ Real.exp (2 * (D₀ + 3) * x) := self_le_exp _
    have h3 : (a ^ 2)⁻¹ ≤ Real.exp (2 * (K₁ + 2) * x) := by
      rw [← inv_pow]
      calc (a⁻¹) ^ 2 ≤ (Real.exp ((K₁ + 2) * x)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) hinv_a_le 2
        _ = Real.exp (2 * (K₁ + 2) * x) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc (K₀ : ℝ) ≤ 2 * (D₀ + Real.log 8) * (a ^ 2)⁻¹ := by rw [div_eq_mul_inv] at h1; exact h1
      _ ≤ Real.exp (2 * (D₀ + 3) * x) * Real.exp (2 * (K₁ + 2) * x) :=
          mul_le_mul h2 h3 (inv_nonneg.mpr (sq_nonneg a)) (Real.exp_pos _).le
      _ = Real.exp (K₂ * x) := by rw [← Real.exp_add]; congr 1; dsimp only [K₂]; ring
  have hJ_le : (J : ℝ) ≤ Real.exp (K₃ * x) := by
    have hJ_ub : (J : ℝ) ≤ 4 * Real.pi * (n : ℝ) * C₁ / δ + 2 := by
      dsimp only [J]
      have h1 : (Nat.ceil (4 * Real.pi * (n : ℝ) * C₁ / δ) : ℝ) < 4 * Real.pi * (n : ℝ) * C₁ / δ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (2 : ℝ) ≤ 4 * Real.pi * (n : ℝ) * C₁ / δ + 2 := by
        linarith [show (0 : ℝ) ≤ 4 * Real.pi * (n : ℝ) * C₁ / δ by positivity]
      rw [Nat.cast_max]; exact max_le h2 (by linarith)
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hC₁_x : C₁ ≤ Real.exp (K₁ * x) := by
      refine le_trans hC₁_le (Real.exp_le_exp.mpr ?_)
      have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; linarith [H.hB, hc_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [show K₁ * x = (K₁ / δ) * (n : ℝ) by dsimp only [x]; ring]
      exact le_mul_of_one_le_right (div_nonneg hK₁_nn hδ0.le) hn1
    have hpre : 4 * Real.pi * x + 2 ≤ Real.exp (20 * x) := by
      have h1 : 4 * Real.pi * x + 2 ≤ 20 * x := by nlinarith
      exact le_trans h1 (self_le_exp _)
    calc (J : ℝ) ≤ (4 * Real.pi * x + 2) * C₁ := by
          have : 4 * Real.pi * (n : ℝ) * C₁ / δ = 4 * Real.pi * x * C₁ := by dsimp only [x]; ring
          nlinarith
      _ ≤ Real.exp (20 * x) * Real.exp (K₁ * x) := mul_le_mul hpre hC₁_x hC₁_pos.le (Real.exp_pos _).le
      _ = Real.exp (K₃ * x) := by rw [← Real.exp_add]; congr 1; dsimp only [K₃]; ring
  have hlogL₀ : Real.log (L₀ : ℝ) ≤ Real.exp ((2 * K₂ + K₃ + 6) * x) := by
    have hR_le : (R : ℝ) ≤ ((K₀ + 1 : ℝ) * (J : ℝ)) ^ K₀ := by
      dsimp only [R]; rw [Nat.cast_max]; push_cast
      refine max_le ?_ ?_
      · exact one_le_pow₀ (by
          have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
          nlinarith [Nat.cast_nonneg (α := ℝ) K₀])
      · exact pow_le_pow_left₀ (by positivity) (by nlinarith) K₀
    have hpow2 : (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (K₀ + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (K₀ + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (K₀ + 1)])
    have hK₀1 : (K₀ : ℝ) + 1 ≤ Real.exp ((K₂ + 1) * x) := by
      have h1 : (1 : ℝ) ≤ Real.exp (K₂ * x) := Real.one_le_exp (by
        have : 0 ≤ K₂ := by dsimp only [K₂, K₁]; linarith [H.hB, hD₀_ge1, hc_pos]
        positivity)
      have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc (K₀ : ℝ) + 1 ≤ 2 * Real.exp (K₂ * x) := by linarith
        _ ≤ Real.exp x * Real.exp (K₂ * x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp ((K₂ + 1) * x) := by rw [← Real.exp_add]; congr 1; ring
    have hL₀_ub : (L₀ : ℝ) ≤ Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 4) * x) + (K₃ + 4) * x) := by
      have hceil : (L₀ : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ)) + 2 := by
        dsimp only [L₀]; rw [Nat.cast_max, Nat.cast_ofNat]
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ)) := by positivity
        refine max_le (by linarith) ?_
        have h1 := Nat.ceil_lt_add_one hnn
        linarith
      have hR_exp : (R : ℝ) ≤ Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 1) * x)) := by
        have hKJ : ((K₀ : ℝ) + 1) * (J : ℝ) ≤ Real.exp ((K₂ + K₃ + 1) * x) := by
          calc ((K₀ : ℝ) + 1) * (J : ℝ) ≤ Real.exp ((K₂ + 1) * x) * Real.exp (K₃ * x) :=
                mul_le_mul hK₀1 hJ_le hJ_pos.le (Real.exp_pos _).le
            _ = Real.exp ((K₂ + K₃ + 1) * x) := by rw [← Real.exp_add]; congr 1; ring
        calc (R : ℝ) ≤ (((K₀ : ℝ) + 1) * (J : ℝ)) ^ K₀ := hR_le
          _ ≤ (Real.exp ((K₂ + K₃ + 1) * x)) ^ K₀ := pow_le_pow_left₀ (by positivity) hKJ K₀
          _ = Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 1) * x)) := by rw [← Real.exp_nat_mul]
      have h2_exp : (2 : ℝ) ^ (K₀ + 1) ≤ Real.exp (((K₀ : ℝ) + 1) * x) := by
        have h2e : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        calc (2 : ℝ) ^ (K₀ + 1) ≤ (Real.exp x) ^ (K₀ + 1) := pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp (((K₀ : ℝ) + 1) * x) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      have hmain_prod : (2 : ℝ) ^ (K₀ + 1) * ((J : ℝ) * (R : ℝ)) ≤
          Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 2) * x) + (K₃ + 1) * x) := by
        calc (2 : ℝ) ^ (K₀ + 1) * ((J : ℝ) * (R : ℝ))
            ≤ Real.exp (((K₀ : ℝ) + 1) * x) * (Real.exp (K₃ * x) * Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 1) * x))) := by
              have hJR := mul_le_mul hJ_le hR_exp (Nat.cast_nonneg R) (Real.exp_pos _).le
              exact mul_le_mul h2_exp hJR (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 2) * x) + (K₃ + 1) * x) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 2) * x) + (K₃ + 1) * x) :=
        Real.one_le_exp (by
          have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; linarith [H.hB, hc_pos]
          have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; linarith [hD₀_ge1]
          have hK₃_nn : 0 ≤ K₃ := by dsimp only [K₃]; linarith
          positivity)
      have h3le : (3 : ℝ) ≤ Real.exp (3 * x) := by linarith [Real.add_one_le_exp (3 * x)]
      calc (L₀ : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) * ((J : ℝ) * (R : ℝ)) + 2 := by
            have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (K₀ + 1) := by
              linarith [hpow2, show (0 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) by positivity]
            have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (J : ℝ) * (R : ℝ) by positivity)
            linarith
        _ ≤ 3 * Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 2) * x) + (K₃ + 1) * x) := by linarith
        _ ≤ Real.exp (3 * x) * Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 2) * x) + (K₃ + 1) * x) :=
            mul_le_mul_of_nonneg_right h3le (Real.exp_pos _).le
        _ = Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 2) * x) + (K₃ + 4) * x) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 4) * x) + (K₃ + 4) * x) :=
            Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K₀])
    have hlog_le : Real.log (L₀ : ℝ) ≤ ((K₀ : ℝ) + 1) * ((K₂ + K₃ + 4) * x) := by
      have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (by omega : 0 < L₀)
      have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂, K₁]; linarith [H.hB, hD₀_ge1, hc_pos]
      calc Real.log (L₀ : ℝ) ≤ Real.log (Real.exp ((K₀ : ℝ) * ((K₂ + K₃ + 4) * x) + (K₃ + 4) * x)) :=
            Real.log_le_log hL₀_pos hL₀_ub
        _ = (K₀ : ℝ) * ((K₂ + K₃ + 4) * x) + (K₃ + 4) * x := Real.log_exp _
        _ ≤ ((K₀ : ℝ) + 1) * ((K₂ + K₃ + 4) * x) := by nlinarith
    have hfac : (K₂ + K₃ + 4) * x ≤ Real.exp ((K₂ + K₃ + 5) * x) :=
      le_trans (by nlinarith) (self_le_exp _)
    calc Real.log (L₀ : ℝ) ≤ ((K₀ : ℝ) + 1) * ((K₂ + K₃ + 4) * x) := hlog_le
      _ ≤ Real.exp ((K₂ + 1) * x) * Real.exp ((K₂ + K₃ + 5) * x) :=
          mul_le_mul hK₀1 hfac (by
            have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; linarith [H.hB, hc_pos]
            have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; linarith [hD₀_ge1]
            have hK₃_nn : 0 ≤ K₃ := by dsimp only [K₃]; linarith
            positivity) (Real.exp_pos _).le
      _ = Real.exp ((2 * K₂ + K₃ + 6) * x) := by rw [← Real.exp_add]; congr 1; ring
  have hK_nn : 0 ≤ 2 * K₂ + K₃ + 6 := by
    dsimp only [K₂, K₃, K₁]; linarith [H.hB, hD₀_ge1, hc_pos]
  have hge1_e : (1 : ℝ) ≤ Real.exp ((2 * K₂ + K₃ + 6) * x) := Real.one_le_exp (by positivity)
  have hcoeff : H.B + (H.d : ℝ) ≤ Real.exp ((H.B + (H.d : ℝ) + 1) * x) :=
    le_trans (by nlinarith [H.hB, Nat.cast_nonneg (α := ℝ) H.d]) (self_le_exp _)
  calc H.B + (H.d : ℝ) * Real.log (L₀ : ℝ)
      ≤ H.B * Real.exp ((2 * K₂ + K₃ + 6) * x) + (H.d : ℝ) * Real.exp ((2 * K₂ + K₃ + 6) * x) :=
        add_le_add (le_mul_of_one_le_right (by linarith [H.hB]) hge1_e)
          (mul_le_mul_of_nonneg_left hlogL₀ (Nat.cast_nonneg H.d))
    _ = (H.B + (H.d : ℝ)) * Real.exp ((2 * K₂ + K₃ + 6) * x) := by ring
    _ ≤ Real.exp ((H.B + (H.d : ℝ) + 1) * x) * Real.exp ((2 * K₂ + K₃ + 6) * x) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = Real.exp ((2 * K₂ + K₃ + 6 + H.B + (H.d : ℝ) + 1) * x) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (C_per * (n : ℝ) / δ) := Real.exp_le_exp.mpr (by
        have hrew : C_per * (n : ℝ) / δ = C_per * x := by dsimp only [x]; ring
        rw [hrew]; dsimp only [C_per]; nlinarith)

set_option maxHeartbeats 1200000 in
/-- **Theorem 5 (Single-Exponential Multi-Shift Approximate Period, `thm:approx-period`)**:
    Conditional on `H : InverseAdditiveHypotheses` (Tao 2010 Thm 1.11(ii) at doubling `≤ √e` and
    Tao–Vu 2008 Cor 1.11 at `t = 1`), there exists an absolute constant `C_per > 0` (depending only
    on `H`) such that for every `n ≥ 1`, every `δ ∈ (0, 1/4]`, and every finitely supported
    `p : GroupPMF ℤ` with `H(p) ≥ exp(C_per * n / δ)` and `δ_n(p) ≤ b_n`, there exists `r ≥ 1` with
    `θ_n(S_{n+1}, r) ≤ 3 * δ`. -/
theorem approx_period_of_inverse_hypotheses (H : InverseAdditiveHypotheses) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∀ (p : GroupPMF ℤ), (∃ Sp : Finset ℤ, ∀ z ∉ Sp, p.pmf z = 0) →
        Real.exp (C_per * (n : ℝ) / δ) ≤ p.entropy →
        p.deltaSeq n ≤ bSeq n →
        ∃ r : ℕ, 1 ≤ r ∧ multiShiftTV n (p.convPow (n + 1)) r ≤ 3 * δ := by
  classical
  have hB_pos : 0 < H.B := by linarith [H.hB]
  let c : ℕ := (2 * H.s + 1) ^ H.d
  have hc_ge1 : 1 ≤ c := Nat.one_le_pow H.d (2 * H.s + 1) (by omega)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  let D₀ : ℝ := H.B + Real.log (c : ℝ)
  have hD₀_ge1 : 1 ≤ D₀ := by
    have hlog0 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc_ge1)
    linarith [H.hB]
  let K₁ : ℝ := H.B + ((H.d : ℝ) + 1) + (c : ℝ)
  let K₂ : ℝ := 2 * (K₁ + 2) + 2 * (D₀ + 3)
  let K₃ : ℝ := K₁ + 20
  let C_per : ℝ := 2 * K₂ + K₃ + 10 + H.B + (H.d : ℝ) + 1
  have hC_pos : 0 < C_per := by
    have h2 : (0 : ℝ) ≤ (H.d : ℝ) := Nat.cast_nonneg H.d
    dsimp only [C_per, K₂, K₃, K₁]; linarith [hD₀_ge1]
  refine ⟨C_per, hC_pos, fun n hn δ hδ0 hδ4 p ⟨Sp, hSp⟩ hEnt hδn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_ent : p.HasFiniteEntropy := by
    refine summable_of_ne_finset_zero (s := Sp) fun z hz => ?_
    rw [hSp z hz]; simp [entTerm]
  let q := p.convPow n
  have hq_fin : ∃ Sq : Finset ℤ, ∀ z ∉ Sq, q.pmf z = 0 := by
    dsimp only [q]
    clear hn hn_pos hEnt hδn
    induction n with
    | zero => exact ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [GroupPMF.convPow, GroupPMF.dirac, hz]⟩
    | succ k ih =>
      rcases ih with ⟨Sk, hSk⟩
      refine ⟨Sk.biUnion fun a => Sp.image fun b => a + b, fun z hz => ?_⟩
      change ((p.convPow k).conv p).pmf z = 0
      rw [GroupPMF.conv_pmf_eq]
      rw [show (fun a : ℤ => (p.convPow k).pmf a * p.pmf (z - a)) = fun _ => 0 from funext fun a => by
        by_cases ha : a ∈ Sk
        · by_cases hb : z - a ∈ Sp
          · exfalso; apply hz; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨z - a, hb, by ring⟩⟩
          · rw [hSp _ hb, mul_zero]
        · rw [hSk a ha, zero_mul], tsum_zero]
  have hdoub : (q.conv q).entropy - q.entropy ≤ 1 / 2 := doubling_le_half p hp_ent hn hδn
  -- Apply Tao (2010, Thm 1.11(ii)) at doubling `≤ √e`:
  obtain ⟨d', hd', x₀, v, N, hN, suppZ, J_coup, hJ_nn, hJ_supp, hJ_sum1, hJ_unif, hJ_add, hZ_ent⟩ :=
    H.tao_doubling_gap q hq_fin hdoub
  let P : Finset ℤ := affineGAPFinset x₀ v N
  -- Define parameters:
  let m : ℕ := Nat.ceil (Real.exp (H.B / δ))
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ Real.exp (H.B / δ) := Real.one_le_exp (by positivity)
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let C₁ : ℝ := (2 : ℝ) ^ H.d * (c : ℝ) * (m : ℝ)
  have hC₁_ge1 : 1 ≤ C₁ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ H.d := one_le_pow₀ (by norm_num)
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    dsimp only [C₁]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (2 : ℝ) ^ H.d * (c : ℝ) * (m : ℝ) :=
        mul_le_mul (mul_le_mul h2 hc1 zero_le_one (by positivity)) hm1 zero_le_one (by positivity)
  have hC₁_pos : 0 < C₁ := by linarith
  let a : ℝ := (δ / (2 * C₁)) ^ n
  have ha_pos : 0 < a := pow_pos (div_pos hδ0 (by linarith)) n
  let K₀ : ℕ := Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2)
  let J : ℕ := max 2 (Nat.ceil (4 * Real.pi * (n : ℝ) * C₁ / δ))
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hJ_ge : 4 * Real.pi * (n : ℝ) * C₁ / δ ≤ (J : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 (Nat.ceil (4 * Real.pi * (n : ℝ) * C₁ / δ)))
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  let R : ℕ := max 1 ((K₀ * J) ^ K₀)
  let L₀ : ℕ := max 2 (Nat.ceil ((1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ))))
  have hL₀2 : 2 ≤ L₀ := le_max_left _ _
  have hL₀_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ)) ≤ (L₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 2 _))
  -- Step 1: Parameter bound `H.B + H.d * Real.log L₀ ≤ Real.exp (C_per * n / δ) ≤ p.entropy`!
  have hparam : H.B + (H.d : ℝ) * Real.log (L₀ : ℝ) ≤ Real.exp (C_per * (n : ℝ) / δ) :=
    approx_period_param_bound H n hn δ hδ0 hδ4
  -- Step 2: Bundle the coupling `(U, Z)` as `P_joint : GroupPMF (ℤ × ℤ)` and bound `P.card ≥ L₀ ^ H.d`!
  let P_joint : GroupPMF (ℤ × ℤ) := {
    pmf := fun uz => if uz.1 ∈ P ∧ uz.2 ∈ suppZ then J_coup uz else 0
    nonneg := fun uz => by split_ifs; exact hJ_nn uz.1 uz.2; exact le_refl 0
    summable := summable_of_ne_finset_zero (s := P ×ˢ suppZ) fun uz huz => by
      rw [if_neg (by simpa [Finset.mem_product] using huz)]
    tsum_one := by
      rw [tsum_eq_sum (s := P ×ˢ suppZ) fun uz huz => by rw [if_neg (by simpa [Finset.mem_product] using huz)]]
      rw [Finset.sum_product]
      have hcongr : ∀ u ∈ P, ∑ z ∈ suppZ, (if u ∈ P ∧ z ∈ suppZ then J_coup (u, z) else 0) =
          ∑ z ∈ suppZ, J_coup (u, z) := fun u hu => Finset.sum_congr rfl fun z hz => if_pos ⟨hu, hz⟩
      rw [Finset.sum_congr rfl hcongr, hJ_sum1]
  }
  have hPj_supp : P_joint.support ⊆ ((P ×ˢ suppZ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro uz huz
    simp only [GroupPMF.support, Set.mem_setOf_eq, P_joint] at huz
    by_contra hnot
    have h0 : (if uz.1 ∈ P ∧ uz.2 ∈ suppZ then J_coup uz else 0) = 0 :=
      if_neg (by simpa [Finset.mem_product] using hnot)
    linarith
  have hPj_add : P_joint.map (fun uz => uz.1 + uz.2) = q := by
    ext x
    unfold GroupPMF.map; dsimp only [P_joint]
    rw [tsum_eq_sum (s := P ×ˢ suppZ) fun uz huz => by
      by_cases h1 : uz.1 + uz.2 = x
      · rw [if_pos h1, if_neg (by simpa [Finset.mem_product] using huz)]
      · rw [if_neg h1]]
    rw [Finset.sum_product, hJ_add x]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun z hz => ?_
    by_cases hux : u + z = x
    · rw [if_pos hux, if_pos ⟨hu, hz⟩, if_pos hux]
    · rw [if_neg hux, if_neg hux]
  have hPj_fst : ∀ u : ℤ, (P_joint.map Prod.fst).pmf u = if u ∈ P then 1 / (P.card : ℝ) else 0 := fun u => by
    unfold GroupPMF.map; dsimp only [P_joint]
    rw [tsum_eq_sum (s := P ×ˢ suppZ) fun uz huz => by
      by_cases h1 : uz.1 = u
      · rw [if_pos h1, if_neg (by simpa [Finset.mem_product] using huz)]
      · rw [if_neg h1]]
    rw [Finset.sum_product]
    by_cases hu : u ∈ P
    · rw [if_pos hu, Finset.sum_eq_single u]
      · rw [Finset.sum_congr rfl fun z hz => by rw [if_pos rfl, if_pos ⟨hu, hz⟩], hJ_unif u hu]
      · intro u' _ hu'; exact Finset.sum_eq_zero fun z _ => if_neg hu'
      · intro h; exact absurd hu h
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun z _ => by
        by_cases h : u' = u
        · subst h; exact absurd hu' hu
        · exact if_neg h
  have hPj_snd : ∀ z : ℤ, (P_joint.map Prod.snd).pmf z = if z ∈ suppZ then ∑ u ∈ P, J_coup (u, z) else 0 := fun z => by
    unfold GroupPMF.map; dsimp only [P_joint]
    rw [tsum_eq_sum (s := P ×ˢ suppZ) fun uz huz => by
      by_cases h1 : uz.2 = z
      · rw [if_pos h1, if_neg (by simpa [Finset.mem_product] using huz)]
      · rw [if_neg h1]]
    rw [Finset.sum_product, Finset.sum_comm]
    by_cases hz : z ∈ suppZ
    · rw [if_pos hz, Finset.sum_eq_single z]
      · exact Finset.sum_congr rfl fun u hu => by rw [if_pos rfl, if_pos ⟨hu, hz⟩]
      · intro z' _ hz'; exact Finset.sum_eq_zero fun u _ => if_neg hz'
      · intro h; exact absurd hz h
    · rw [if_neg hz]
      exact Finset.sum_eq_zero fun z' hz' => Finset.sum_eq_zero fun u _ => by
        by_cases h : z' = z
        · subst h; exact absurd hz' hz
        · exact if_neg h
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    dsimp only [P] at h
    rw [h] at hJ_sum1
    simp at hJ_sum1
  have hsuppZ_ne : suppZ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hJ_sum1
  have hU_ent : (P_joint.map Prod.fst).entropy = Real.log (P.card : ℝ) := by
    unfold GroupPMF.entropy
    rw [tsum_eq_sum (s := P) fun u hu => by rw [hPj_fst u, if_neg hu]; simp [entTerm]]
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
    have hterm : ∀ u ∈ P, entTerm ((P_joint.map Prod.fst).pmf u) = Real.log (P.card : ℝ) / (P.card : ℝ) := fun u hu => by
      rw [hPj_fst u, if_pos hu]; unfold entTerm
      rw [if_neg (not_le.mpr (div_pos zero_lt_one hP_pos)), one_div, Real.log_inv]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp [hP_pos.ne']
  have hZ_ent' : (P_joint.map Prod.snd).entropy ≤ H.B := by
    unfold GroupPMF.entropy
    rw [tsum_eq_sum (s := suppZ) fun z hz => by rw [hPj_snd z, if_neg hz]; simp [entTerm]]
    have hcongr : ∀ z ∈ suppZ, entTerm ((P_joint.map Prod.snd).pmf z) = entTerm (∑ u ∈ P, J_coup (u, z)) := fun z hz => by
      rw [hPj_snd z, if_pos hz]
    rw [Finset.sum_congr rfl hcongr]
    exact hZ_ent
  -- `p.entropy ≤ q.entropy ≤ P_joint.entropy ≤ H(U) + H(Z) ≤ log |P| + B`:
  have hp_le_q : p.entropy ≤ q.entropy := by
    have hpow_mono : ∀ k : ℕ, 1 ≤ k → p.entropy ≤ (p.convPow k).entropy := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => rw [convPow_one]
      | succ m _ ih =>
        rw [GroupPMF.convPow]
        exact le_trans ih (entropy_conv_ge_left (p.convPow m) p (hasFiniteEntropy_convPow p hp_ent m) hp_ent)
    exact hpow_mono n hn
  have hq_le_Pj : q.entropy ≤ P_joint.entropy := by
    rw [← hPj_add]
    exact entropy_map_le_finSupp (fun uz : ℤ × ℤ => uz.1 + uz.2) P_joint (P ×ˢ suppZ)
      (fun uz huz => by dsimp only [P_joint]; exact if_neg (by simpa [Finset.mem_product] using huz))
  have hPj_le_UZ : P_joint.entropy ≤ (P_joint.map Prod.fst).entropy + (P_joint.map Prod.snd).entropy := by
    -- `H(U) + H(Z) - H(U, Z) = ∑_{(u,z) ∈ P ×ˢ suppZ} J(u,z) log(J(u,z) / (p_U(u) p_Z(z))) ≥ 0`!
    have hkl_nn : 0 ≤ ∑ p' ∈ P ×ˢ suppZ,
        if P_joint.pmf p' = 0 then 0 else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2)) := by
      have hterm_ge : ∀ p' ∈ P ×ˢ suppZ,
          P_joint.pmf p' - (P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2 ≤
          if P_joint.pmf p' = 0 then 0 else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2)) := fun p' hp' => by
        by_cases h0 : P_joint.pmf p' = 0
        · rw [if_pos h0, h0, zero_sub, neg_nonpos]
          exact mul_nonneg ((P_joint.map Prod.fst).nonneg _) ((P_joint.map Prod.snd).nonneg _)
        · rw [if_neg h0]
          have hpos : 0 < P_joint.pmf p' := lt_of_le_of_ne (P_joint.nonneg p') (Ne.symm h0)
          have hpu : 0 < (P_joint.map Prod.fst).pmf p'.1 := by
            rw [hPj_fst p'.1, if_pos (Finset.mem_product.mp hp').1]
            exact div_pos zero_lt_one (by exact_mod_cast hP_ne.card_pos)
          have hpz : 0 < (P_joint.map Prod.snd).pmf p'.2 := by
            rw [hPj_snd p'.2, if_pos (Finset.mem_product.mp hp').2]
            have hle := Finset.single_le_sum (f := fun u => J_coup (u, p'.2)) (fun u _ => hJ_nn u p'.2) (Finset.mem_product.mp hp').1
            have h1 : P_joint.pmf p' = J_coup (p'.1, p'.2) := if_pos (Finset.mem_product.mp hp')
            linarith
          have hneg := Real.log_inv (P_joint.pmf p' / ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2))
          rw [inv_div] at hneg
          have hlog2 : -Real.log (P_joint.pmf p' / ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2)) ≤
              ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2) / P_joint.pmf p' - 1 := by
            rw [← hneg]; exact Real.log_le_sub_one_of_pos (div_pos (mul_pos hpu hpz) hpos)
          have hmul := mul_le_mul_of_nonneg_left hlog2 hpos.le
          have hEq : P_joint.pmf p' * (((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2) / P_joint.pmf p' - 1) =
              (P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2 - P_joint.pmf p' := by
            field_simp [hpos.ne']
          linarith
      have hsum_zero : ∑ p' ∈ P ×ˢ suppZ, (P_joint.pmf p' - (P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_product, Finset.sum_product]
        have h1 : ∑ u ∈ P, ∑ z ∈ suppZ, P_joint.pmf (u, z) = 1 := by
          rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun z hz => if_pos ⟨hu, hz⟩, hJ_sum1]
        have h2 : ∑ u ∈ P, ∑ z ∈ suppZ, (P_joint.map Prod.fst).pmf u * (P_joint.map Prod.snd).pmf z = 1 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have hU1 : ∑ u ∈ P, (P_joint.map Prod.fst).pmf u = 1 := by
            rw [← (P_joint.map Prod.fst).tsum_one, tsum_eq_sum (s := P) fun u hu => by rw [hPj_fst u, if_neg hu]]
          have hZ1 : ∑ z ∈ suppZ, (P_joint.map Prod.snd).pmf z = 1 := by
            rw [← (P_joint.map Prod.snd).tsum_one, tsum_eq_sum (s := suppZ) fun z hz => by rw [hPj_snd z, if_neg hz]]
          rw [hU1, hZ1, mul_one]
        linarith
      linarith [Finset.sum_le_sum hterm_ge]
    -- Expand `∑ p' ∈ P ×ˢ suppZ, P_joint.pmf p' * log (P_joint.pmf p' / (p_U * p_Z)) = H(U) + H(Z) - H(U, Z)`:
    have hkl_eq : (∑ p' ∈ P ×ˢ suppZ,
        if P_joint.pmf p' = 0 then 0 else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2))) =
        (P_joint.map Prod.fst).entropy + (P_joint.map Prod.snd).entropy - P_joint.entropy := by
      have hterm : ∀ p' ∈ P ×ˢ suppZ,
          (if P_joint.pmf p' = 0 then 0 else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((P_joint.map Prod.fst).pmf p'.1 * (P_joint.map Prod.snd).pmf p'.2))) =
          -entTerm (P_joint.pmf p') +
            (if (P_joint.map Prod.fst).pmf p'.1 = 0 then 0 else -P_joint.pmf p' * Real.log ((P_joint.map Prod.fst).pmf p'.1)) +
            (if (P_joint.map Prod.snd).pmf p'.2 = 0 then 0 else -P_joint.pmf p' * Real.log ((P_joint.map Prod.snd).pmf p'.2)) := fun p' hp' => by
        by_cases h0 : P_joint.pmf p' = 0
        · simp [h0, entTerm]
        · have hpos : 0 < P_joint.pmf p' := lt_of_le_of_ne (P_joint.nonneg p') (Ne.symm h0)
          have hpu : 0 < (P_joint.map Prod.fst).pmf p'.1 := by
            rw [hPj_fst p'.1, if_pos (Finset.mem_product.mp hp').1]
            exact div_pos zero_lt_one (by exact_mod_cast hP_ne.card_pos)
          have hpz : 0 < (P_joint.map Prod.snd).pmf p'.2 := by
            rw [hPj_snd p'.2, if_pos (Finset.mem_product.mp hp').2]
            have hle := Finset.single_le_sum (f := fun u => J_coup (u, p'.2)) (fun u _ => hJ_nn u p'.2) (Finset.mem_product.mp hp').1
            have h1 : P_joint.pmf p' = J_coup (p'.1, p'.2) := if_pos (Finset.mem_product.mp hp')
            linarith
          rw [if_neg h0, if_neg hpu.ne', if_neg hpz.ne', Real.log_div hpos.ne' (mul_pos hpu hpz).ne',
              Real.log_mul hpu.ne' hpz.ne']
          unfold entTerm; rw [if_neg (not_le.mpr hpos)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have h1 : ∑ p' ∈ P ×ˢ suppZ, entTerm (P_joint.pmf p') = P_joint.entropy := by
        unfold GroupPMF.entropy
        rw [tsum_eq_sum (s := P ×ˢ suppZ) fun uz huz => by
          dsimp only [P_joint]; rw [if_neg (by simpa [Finset.mem_product] using huz)]; simp [entTerm]]
      have h2 : ∑ p' ∈ P ×ˢ suppZ, (if (P_joint.map Prod.fst).pmf p'.1 = 0 then 0 else -P_joint.pmf p' * Real.log ((P_joint.map Prod.fst).pmf p'.1)) =
          (P_joint.map Prod.fst).entropy := by
        rw [Finset.sum_product]
        unfold GroupPMF.entropy
        rw [tsum_eq_sum (s := P) fun u hu => by rw [hPj_fst u, if_neg hu]; simp [entTerm]]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hpu : 0 < (P_joint.map Prod.fst).pmf u := by
          rw [hPj_fst u, if_pos hu]; exact div_pos zero_lt_one (by exact_mod_cast hP_ne.card_pos)
        simp_rw [if_neg hpu.ne', neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
        have hsum_u : ∑ z ∈ suppZ, P_joint.pmf (u, z) = (P_joint.map Prod.fst).pmf u := by
          rw [Finset.sum_congr rfl fun z hz => if_pos ⟨hu, hz⟩, hJ_unif u hu, hPj_fst u, if_pos hu]
        rw [hsum_u]; unfold entTerm; rw [if_neg (not_le.mpr hpu)]; ring
      have h3 : ∑ p' ∈ P ×ˢ suppZ, (if (P_joint.map Prod.snd).pmf p'.2 = 0 then 0 else -P_joint.pmf p' * Real.log ((P_joint.map Prod.snd).pmf p'.2)) =
          (P_joint.map Prod.snd).entropy := by
        rw [Finset.sum_product, Finset.sum_comm]
        unfold GroupPMF.entropy
        rw [tsum_eq_sum (s := suppZ) fun z hz => by rw [hPj_snd z, if_neg hz]; simp [entTerm]]
        refine Finset.sum_congr rfl fun z hz => ?_
        by_cases hpz0 : (P_joint.map Prod.snd).pmf z = 0
        · simp [hpz0, entTerm]
        · have hpz : 0 < (P_joint.map Prod.snd).pmf z := lt_of_le_of_ne ((P_joint.map Prod.snd).nonneg z) (Ne.symm hpz0)
          simp_rw [if_neg hpz0, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
          have hsum_z : ∑ u ∈ P, P_joint.pmf (u, z) = (P_joint.map Prod.snd).pmf z := by
            rw [Finset.sum_congr rfl fun u hu => if_pos ⟨hu, hz⟩, hPj_snd z, if_pos hz]
          rw [hsum_z]; unfold entTerm; rw [if_neg (not_le.mpr hpz)]; ring
      rw [h1, h2, h3]; ring
    linarith
  have hP_card_ge : L₀ ^ H.d ≤ P.card := by
    have hlog_le : (H.d : ℝ) * Real.log (L₀ : ℝ) ≤ Real.log (P.card : ℝ) := by
      linarith [hparam, hEnt, hp_le_q, hq_le_Pj, hPj_le_UZ, hU_ent, hZ_ent']
    have hlog_pow : Real.log ((L₀ ^ H.d : ℕ) : ℝ) ≤ Real.log (P.card : ℝ) := by
      push_cast; rw [Real.log_pow]; exact hlog_le
    have hL₀d_pos : (0 : ℝ) < ((L₀ ^ H.d : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < L₀) H.d
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
    exact_mod_cast (Real.log_le_log_iff hL₀d_pos hP_pos).mp hlog_pow
  -- Drop singleton sides from `P` and apply Tao–Vu (2008, Cor 1.11) at `t = 1`:
  obtain ⟨d₁, hd₁, v₁, N₁, hN₁, hP_eq⟩ := drop_singleton_sides x₀ v N hN
  have hd₁_le : d₁ ≤ H.d := le_trans hd₁ hd'
  obtain ⟨d'', hd'', w, L, hL1, hinj, hsub1, hsub2⟩ :=
    H.tao_vu_proper_gap hd₁_le v₁ (fun i => N₁ i - 1) (fun i => by have := hN₁ i; omega)
  let A : Finset ℤ := (symGAPFinset w L).image (fun x => x₀ + x)
  have hP_sub_A : P ⊆ A := by
    intro x hx
    change x ∈ affineGAPFinset x₀ v N at hx
    rw [hP_eq] at hx
    simp only [affineGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range] at hx
    rcases hx with ⟨n, hn, rfl⟩
    refine Finset.mem_image.mpr ⟨∑ i : Fin d₁, (n i : ℤ) * v₁ i, hsub1 ?_, rfl⟩
    simp only [symGAPFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => (n i : ℤ), fun i => ?_, rfl⟩
    have hni := hn i
    have hni2 := hN₁ i
    dsimp only
    constructor <;> omega
  have hA_card_le : A.card ≤ c * P.card := by
    calc A.card ≤ (symGAPFinset w L).card := Finset.card_image_le
      _ ≤ (symGAPFinset v₁ (fun i => H.s * (N₁ i - 1))).card := Finset.card_le_card hsub2
      _ ≤ c * (affineGAPFinset x₀ v₁ N₁).card := symGAP_covering_card hd₁_le x₀ v₁ N₁ hN₁ H.s H.hs
      _ = c * P.card := by rw [← hP_eq]
  have hA_card_ge : L₀ ^ H.d ≤ A.card := le_trans hP_card_ge (Finset.card_le_card hP_sub_A)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
    have hL₀1 : 1 ≤ L₀ := by dsimp only [L₀]; exact le_trans (by norm_num) (le_max_left 2 _)
    have h1 : 1 ≤ A.card := le_trans (Nat.one_le_pow H.d L₀ hL₀1) hA_card_ge
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  -- Longest side of `A` gives `ProperSideDecomp A L_max (w i₀)` with `L_max ≥ L₀`:
  obtain ⟨i₀, hi₀_ge, hwi₀_ne, ⟨hDecomp⟩⟩ :=
    proper_symGAP_longest_side H.hd (le_trans hd'' hd₁_le) x₀ w L hinj hL₀2 hA_card_ge
  let L_max : ℕ := 2 * L i₀ + 1
  -- Step 3: KL bound for `P_joint` relative to `Unif(A) ⊗ Z`, and Entropic Chang (Theorem 4)!
  have hPj_suppA : P_joint.support ⊆ ((A ×ˢ suppZ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
    Set.Subset.trans hPj_supp (by intro p' hp'; exact Finset.mem_product.mpr ⟨hP_sub_A (Finset.mem_product.mp hp').1, (Finset.mem_product.mp hp').2⟩)
  have hKL_D₀ : ∑ p' ∈ A ×ˢ suppZ,
      (if P_joint.pmf p' ≤ 0 then 0
       else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((1 / (A.card : ℝ)) * (P_joint.map Prod.snd).pmf p'.2))) ≤ D₀ := by
    -- Sum over `A ×ˢ suppZ` equals sum over `P ×ˢ suppZ`:
    have hsub_sum : ∑ p' ∈ A ×ˢ suppZ,
        (if P_joint.pmf p' ≤ 0 then 0
         else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((1 / (A.card : ℝ)) * (P_joint.map Prod.snd).pmf p'.2))) =
        ∑ p' ∈ P ×ˢ suppZ,
        (if P_joint.pmf p' ≤ 0 then 0
         else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((1 / (A.card : ℝ)) * (P_joint.map Prod.snd).pmf p'.2))) := by
      symm
      refine Finset.sum_subset (Finset.product_subset_product_left hP_sub_A) fun p' _ hp' => ?_
      have h0 : P_joint.pmf p' = 0 := if_neg (by simpa [Finset.mem_product] using hp')
      rw [h0, if_pos (le_refl 0)]
    rw [hsub_sum]
    have hterm : ∀ p' ∈ P ×ˢ suppZ,
        (if P_joint.pmf p' ≤ 0 then 0
         else P_joint.pmf p' * Real.log (P_joint.pmf p' / ((1 / (A.card : ℝ)) * (P_joint.map Prod.snd).pmf p'.2))) =
        -entTerm (P_joint.pmf p') + P_joint.pmf p' * Real.log (A.card : ℝ) +
          (if (P_joint.map Prod.snd).pmf p'.2 = 0 then 0 else -P_joint.pmf p' * Real.log ((P_joint.map Prod.snd).pmf p'.2)) := fun p' hp' => by
      by_cases h0 : P_joint.pmf p' ≤ 0
      · have heq0 : P_joint.pmf p' = 0 := le_antisymm h0 (P_joint.nonneg p')
        simp [heq0, entTerm]
      · have hpos : 0 < P_joint.pmf p' := lt_of_not_ge h0
        have hpz : 0 < (P_joint.map Prod.snd).pmf p'.2 := by
          rw [hPj_snd p'.2, if_pos (Finset.mem_product.mp hp').2]
          have hle := Finset.single_le_sum (f := fun u => J_coup (u, p'.2)) (fun u _ => hJ_nn u p'.2) (Finset.mem_product.mp hp').1
          have h1 : P_joint.pmf p' = J_coup (p'.1, p'.2) := if_pos (Finset.mem_product.mp hp')
          linarith
        rw [if_neg h0, if_neg hpz.ne', Real.log_div hpos.ne' (mul_pos (div_pos zero_lt_one hA_pos) hpz).ne',
            Real.log_mul (div_pos zero_lt_one hA_pos).ne' hpz.ne', one_div, Real.log_inv]
        unfold entTerm; rw [if_neg h0]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    have h1 : ∑ p' ∈ P ×ˢ suppZ, entTerm (P_joint.pmf p') = P_joint.entropy := by
      unfold GroupPMF.entropy
      rw [tsum_eq_sum (s := P ×ˢ suppZ) fun uz huz => by
        dsimp only [P_joint]; rw [if_neg (by simpa [Finset.mem_product] using huz)]; simp [entTerm]]
    have h2 : ∑ p' ∈ P ×ˢ suppZ, P_joint.pmf p' = 1 := by
      rw [Finset.sum_product, Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun z hz => if_pos ⟨hu, hz⟩, hJ_sum1]
    have h3 : ∑ p' ∈ P ×ˢ suppZ, (if (P_joint.map Prod.snd).pmf p'.2 = 0 then 0 else -P_joint.pmf p' * Real.log ((P_joint.map Prod.snd).pmf p'.2)) =
        (P_joint.map Prod.snd).entropy := by
      rw [Finset.sum_product, Finset.sum_comm]
      unfold GroupPMF.entropy
      rw [tsum_eq_sum (s := suppZ) fun z hz => by rw [hPj_snd z, if_neg hz]; simp [entTerm]]
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases hpz0 : (P_joint.map Prod.snd).pmf z = 0
      · simp [hpz0, entTerm]
      · have hpz : 0 < (P_joint.map Prod.snd).pmf z := lt_of_le_of_ne ((P_joint.map Prod.snd).nonneg z) (Ne.symm hpz0)
        simp_rw [if_neg hpz0, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
        have hsum_z : ∑ u ∈ P, P_joint.pmf (u, z) = (P_joint.map Prod.snd).pmf z := by
          rw [Finset.sum_congr rfl fun u hu => if_pos ⟨hu, hz⟩, hPj_snd z, if_pos hz]
        rw [hsum_z]; unfold entTerm; rw [if_neg (not_le.mpr hpz)]; ring
    have hU_le_Pj : (P_joint.map Prod.fst).entropy ≤ P_joint.entropy :=
      entropy_map_le_finSupp Prod.fst P_joint (P ×ˢ suppZ)
        (fun uz huz => by dsimp only [P_joint]; exact if_neg (by simpa [Finset.mem_product] using huz))
    have hlog_ratio : Real.log (A.card : ℝ) - Real.log (P.card : ℝ) ≤ Real.log (c : ℝ) := by
      have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
      rw [← Real.log_div hA_pos.ne' hP_pos.ne']
      exact Real.log_le_log (div_pos hA_pos hP_pos) ((div_le_iff₀ hP_pos).mpr (by exact_mod_cast hA_card_le))
    rw [h1, h2, one_mul, h3]
    dsimp only [D₀]; linarith [hU_le_Pj, hU_ent, hZ_ent', hlog_ratio]
  -- Apply Theorem 4 (`entropic_chang_approx_period`)!
  have hLmax_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ)) ≤ (L_max : ℝ) :=
    le_trans hL₀_ge (by exact_mod_cast hi₀_ge)
  obtain ⟨u, hu1, _, hchang⟩ := entropic_chang_approx_period (by omega : 1 ≤ L_max) hDecomp hsuppZ_ne
    P_joint hPj_suppA (by linarith [hD₀_ge1]) ha_pos hKL_D₀ hJ2 hLmax_ge
  let r₀ : ℤ := (u : ℤ) * w i₀
  have hr₀_ne : r₀ ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : u ≠ 0)) hwi₀_ne
  let r : ℕ := r₀.natAbs
  have hr1 : 1 ≤ r := by
    have : 0 < r₀.natAbs := Int.natAbs_pos.mpr hr₀_ne
    omega
  refine ⟨r, hr1, ?_⟩
  -- Step 4: Frequency bound for all `1 ≤ ℓ ≤ n` and `ξ ∈ [0, 1]`:
  have hfreq : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n → ∀ ξ : ℝ,
      ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (((ℓ : ℤ) * (r : ℤ) : ℤ) : ℂ) * (ξ : ℂ))‖ * ‖charFn p ξ‖ ≤ δ / C₁ := by
    intro ℓ hℓ1 hℓn ξ
    by_cases hbig : a ≤ ‖charFn q ξ‖
    · have h1 := hchang ξ (by rwa [hPj_add])
      have hphase : ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (((ℓ : ℤ) * (r : ℤ) : ℤ) : ℂ) * (ξ : ℂ))‖ ≤ δ / C₁ := by
        have htel := norm_one_sub_exp_mul_le r₀ ℓ ξ
        have hcast : (((ℓ : ℤ) * (r : ℤ) : ℤ) : ℂ) = (ℓ : ℂ) * (r₀.natAbs : ℂ) := by push_cast; rfl
        rw [hcast]
        have hchang_e : ‖Complex.exp (2 * Real.pi * Complex.I * (r₀ : ℂ) * (ξ : ℂ)) - 1‖ < 4 * Real.pi / (J : ℝ) := by
          simpa [r₀, mul_comm, mul_left_comm, mul_assoc] using h1
        have hℓ_le : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn
        calc ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * ((ℓ : ℂ) * (r₀.natAbs : ℂ)) * (ξ : ℂ))‖
            ≤ (ℓ : ℝ) * ‖Complex.exp (2 * Real.pi * Complex.I * (r₀ : ℂ) * (ξ : ℂ)) - 1‖ := htel
          _ ≤ (ℓ : ℝ) * (4 * Real.pi / (J : ℝ)) := mul_le_mul_of_nonneg_left hchang_e.le (Nat.cast_nonneg ℓ)
          _ ≤ (n : ℝ) * (4 * Real.pi / (J : ℝ)) := mul_le_mul_of_nonneg_right hℓ_le (by positivity)
          _ ≤ δ / C₁ := by
              rw [mul_div_assoc', div_le_div_iff₀ hJ_pos hC₁_pos]
              have := (div_le_iff₀ hδ0).mp hJ_ge
              linarith
      have hchar_le1 : ‖charFn p ξ‖ ≤ 1 := by
        unfold charFn
        rw [tsum_eq_sum (s := Sp) fun y hy => by rw [hSp y hy]; simp]
        calc ‖∑ y ∈ Sp, (p.pmf y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))‖
            ≤ ∑ y ∈ Sp, ‖(p.pmf y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))‖ :=
              norm_sum_le _ _
          _ = ∑ y ∈ Sp, p.pmf y := Finset.sum_congr rfl fun y _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg y)]
              have harg : (2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) =
                  (((2 * Real.pi * ξ * (y : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
          _ = 1 := by rw [← p.tsum_one, tsum_eq_sum (s := Sp) fun y hy => hSp y hy]
      calc ‖(1 : ℂ) - Complex.exp _‖ * ‖charFn p ξ‖ ≤ (δ / C₁) * 1 :=
            mul_le_mul hphase hchar_le1 (norm_nonneg _) (by positivity)
        _ = δ / C₁ := mul_one _
    · push Not at hbig
      have hpow_lt : ‖charFn p ξ‖ ^ n < (δ / (2 * C₁)) ^ n := by
        rw [← norm_pow, ← charFn_convPow p Sp hSp n ξ]; exact hbig
      have hp_le : ‖charFn p ξ‖ ≤ δ / (2 * C₁) := by
        by_contra hgt; push Not at hgt
        have := pow_le_pow_left₀ (by positivity) hgt.le n
        linarith
      have hphase2 : ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (((ℓ : ℤ) * (r : ℤ) : ℤ) : ℂ) * (ξ : ℂ))‖ ≤ 2 := by
        have harg : (2 * Real.pi * Complex.I * (((ℓ : ℤ) * (r : ℤ) : ℤ) : ℂ) * (ξ : ℂ)) =
            (((2 * Real.pi * ((ℓ : ℤ) * (r : ℤ) : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        calc ‖(1 : ℂ) - Complex.exp _‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp _‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_one, harg, Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      calc ‖(1 : ℂ) - Complex.exp _‖ * ‖charFn p ξ‖ ≤ 2 * (δ / (2 * C₁)) :=
            mul_le_mul hphase2 hp_le (norm_nonneg _) (by norm_num)
        _ = δ / C₁ := by ring
  -- Step 5: Spatial truncation + Plancherel L² + Cauchy–Schwarz for each `ℓ ∈ Finset.Icc 1 n`!
  unfold multiShiftTV
  rw [dif_pos hn]
  refine Finset.sup'_le ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩ _ fun ℓ hℓ => ?_
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hℓn : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
  let s : ℤ := (ℓ : ℤ) * (r : ℤ)
  -- Heavy set `E := {z ∈ suppZ : exp(-B/δ) ≤ π(z)}`:
  let π : ℤ → ℝ := fun z => (P_joint.map Prod.snd).pmf z
  let E : Finset ℤ := suppZ.filter fun z => Real.exp (-H.B / δ) ≤ π z
  have hE_card : E.card ≤ m := by
    have hsum_E : (E.card : ℝ) * Real.exp (-H.B / δ) ≤ 1 := by
      calc (E.card : ℝ) * Real.exp (-H.B / δ)
          = ∑ _z ∈ E, Real.exp (-H.B / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ E, π z := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
        _ ≤ ∑' z : ℤ, π z := (P_joint.map Prod.snd).summable.sum_le_tsum E (fun z _ => (P_joint.map Prod.snd).nonneg z)
        _ = 1 := (P_joint.map Prod.snd).tsum_one
    have hE_le : (E.card : ℝ) ≤ Real.exp (H.B / δ) := by
      have hmul := mul_le_mul_of_nonneg_right hsum_E (Real.exp_pos (H.B / δ)).le
      rw [mul_assoc, ← Real.exp_add, show -H.B / δ + H.B / δ = 0 by ring, Real.exp_zero, mul_one, one_mul] at hmul
      exact hmul
    exact_mod_cast le_trans hE_le (Nat.le_ceil _)
  have hE_tail : ∑ z ∈ suppZ \ E, π z ≤ δ := by
    have hBδ_pos : 0 < H.B / δ := div_pos (by linarith [H.hB]) hδ0
    have hmarkov : (H.B / δ) * ∑ z ∈ suppZ \ E, π z ≤ H.B := by
      rw [Finset.mul_sum]
      calc ∑ z ∈ suppZ \ E, (H.B / δ) * π z
          ≤ ∑ z ∈ suppZ \ E, entTerm (π z) := Finset.sum_le_sum fun z hz => by
            have hzS : z ∈ suppZ := (Finset.mem_sdiff.mp hz).1
            have hzlt : π z < Real.exp (-H.B / δ) := by
              by_contra hge; push Not at hge
              exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzS, hge⟩)
            by_cases h0 : π z ≤ 0
            · have heq0 : π z = 0 := le_antisymm h0 ((P_joint.map Prod.snd).nonneg z)
              simp [heq0, entTerm]
            · have hpos : 0 < π z := lt_of_not_ge h0
              have hlog : Real.log (π z) ≤ -H.B / δ := by
                calc Real.log (π z) ≤ Real.log (Real.exp (-H.B / δ)) := Real.log_le_log hpos hzlt.le
                  _ = -H.B / δ := Real.log_exp _
              unfold entTerm; rw [if_neg h0]
              have hmul_log := mul_le_mul_of_nonneg_left hlog hpos.le
              have hneg_eq : (-H.B / δ) * π z = -((H.B / δ) * π z) := by ring
              nlinarith
        _ ≤ ∑ z ∈ suppZ, entTerm (π z) := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun z _ _ => entTerm_nonneg ((P_joint.map Prod.snd).nonneg z) ((P_joint.map Prod.snd).le_one z))
        _ = (P_joint.map Prod.snd).entropy := by
            unfold GroupPMF.entropy
            rw [tsum_eq_sum (s := suppZ) fun z hz => by
              change entTerm (π z) = 0; dsimp only [π]; rw [hPj_snd z, if_neg hz]; simp [entTerm]]
        _ ≤ H.B := hZ_ent'
    have hmul := mul_le_mul_of_nonneg_left hmarkov (div_nonneg hδ0.le hB_pos.le)
    have hB_ne : H.B ≠ 0 := by linarith [H.hB]
    have hL : (δ / H.B) * ((H.B / δ) * ∑ z ∈ suppZ \ E, π z) = ∑ z ∈ suppZ \ E, π z := by
      field_simp [hB_ne, hδ0.ne']
    have hR : (δ / H.B) * H.B = δ := by field_simp [hB_ne]
    linarith
  -- For each `z ∈ E`, define `μ z u := if u ∈ P then J_coup (u, z) else 0`:
  let μ : ℤ → ℤ → ℝ := fun z u => if u ∈ P then J_coup (u, z) else 0
  have hμ_nn : ∀ z u, 0 ≤ μ z u := fun z u => by dsimp only [μ]; split_ifs; exact hJ_nn u z; exact le_refl 0
  have hμ_suppA : ∀ z u, u ∉ A → μ z u = 0 := fun z u hu => if_neg (fun h => hu (hP_sub_A h))
  have hμ_sum : ∀ z ∈ E, ∑ u ∈ A, μ z u = π z := fun z hz => by
    rw [← Finset.sum_subset hP_sub_A (fun u _ hu => if_neg hu),
        Finset.sum_congr rfl fun u hu => if_pos hu]
    dsimp only [π]; rw [hPj_snd z, if_pos (Finset.mem_filter.mp hz).1]
  have hμ_max : ∀ z ∈ E, ∀ u ∈ A, μ z u ≤ (c : ℝ) / (A.card : ℝ) := fun z hz u _ => by
    dsimp only [μ]
    by_cases hu : u ∈ P
    · rw [if_pos hu]
      have h1 : J_coup (u, z) ≤ 1 / (P.card : ℝ) := by
        rw [← hJ_unif u hu]
        exact Finset.single_le_sum (fun z' _ => hJ_nn u z') (Finset.mem_filter.mp hz).1
      have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
      calc J_coup (u, z) ≤ 1 / (P.card : ℝ) := h1
        _ ≤ (c : ℝ) / (A.card : ℝ) := by
            rw [div_le_div_iff₀ hP_pos hA_pos, one_mul]; exact_mod_cast hA_card_le
    · rw [if_neg hu]; positivity
  -- Good mass set `AE := A + E`, and find `t₀ ∈ ℤ` with `p(AE - t₀) ≥ 1 - δ`:
  let AE : Finset ℤ := A.biUnion fun a => E.image fun z => a + z
  have hq_AE : 1 - δ ≤ ∑ x ∈ AE, q.pmf x := by
    have hq_ge_h : ∀ x : ℤ, (∑ z ∈ E, μ z (x - z)) ≤ q.pmf x := fun x => by
      rw [hJ_add x, Finset.sum_comm]
      have hstep : ∀ z ∈ suppZ, ∑ u ∈ P, (if u + z = x then J_coup (u, z) else 0) = μ z (x - z) := fun z _ => by
        by_cases hxz : x - z ∈ P
        · rw [Finset.sum_eq_single (x - z)]
          · rw [if_pos (by ring)]; exact (if_pos hxz).symm
          · intro u _ hu; rw [if_neg (fun h => hu (by linarith))]
          · intro h; exact absurd hxz h
        · dsimp only [μ]; rw [if_neg hxz]
          exact Finset.sum_eq_zero fun u hu => if_neg (fun h => hxz (by convert hu using 1; linarith))
      rw [Finset.sum_congr rfl hstep]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _ => hμ_nn z _)
    have hsum_h : 1 - δ ≤ ∑ x ∈ AE, ∑ z ∈ E, μ z (x - z) := by
      rw [Finset.sum_comm]
      have hinner : ∀ z ∈ E, ∑ x ∈ AE, μ z (x - z) = π z := fun z hz => by
        have hsub : ∀ x ∈ AE, μ z (x - z) = if x - z ∈ A then μ z (x - z) else 0 := fun x _ => by
          by_cases hxa : x - z ∈ A; rw [if_pos hxa]; rw [if_neg hxa, hμ_suppA z _ hxa]
        rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter, ← hμ_sum z hz]
        exact Finset.sum_bij (fun x _ => x - z) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x₁ _ x₂ _ h => by linarith)
          (fun u hu => ⟨u + z, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩, by simpa using hu⟩, by ring⟩)
          (fun x _ => rfl)
      rw [Finset.sum_congr rfl hinner]
      have htot : (∑ z ∈ E, π z) + (∑ z ∈ suppZ \ E, π z) = 1 := by
        rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
        rw [← (P_joint.map Prod.snd).tsum_one, tsum_eq_sum (s := suppZ) fun z hz => by
          rw [hPj_snd z, if_neg hz]]
      linarith
    exact le_trans hsum_h (Finset.sum_le_sum fun x _ => hq_ge_h x)
  -- Find `t₀ ∈ ℤ` with `1 - δ ≤ ∑ y ∈ AE.image (· - t₀), p.pmf y` by averaging over `q = p * p^{*(n-1)}`:
  have ht₀_ex : ∃ t₀ : ℤ, 1 - δ ≤ ∑ y ∈ AE.image (fun x => x - t₀), p.pmf y := by
    let q' := p.convPow (n - 1)
    have hq_eq : q = p.conv q' := by
      dsimp only [q, q']
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, GroupPMF.convPow, GroupPMF.conv_comm]
    have hq'_fin : ∃ Sq' : Finset ℤ, ∀ z ∉ Sq', q'.pmf z = 0 := by
      dsimp only [q']; clear hEnt hδn hq_AE hq_fin hdoub
      induction (n - 1) with
      | zero => exact ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [GroupPMF.convPow, GroupPMF.dirac, hz]⟩
      | succ k ih =>
        rcases ih with ⟨Sk, hSk⟩
        refine ⟨Sk.biUnion fun a => Sp.image fun b => a + b, fun z hz => ?_⟩
        rw [GroupPMF.convPow, GroupPMF.conv_pmf_eq]
        rw [show (fun a : ℤ => (p.convPow k).pmf a * p.pmf (z - a)) = fun _ => 0 from funext fun a => by
          by_cases ha : a ∈ Sk
          · by_cases hb : z - a ∈ Sp
            · exfalso; apply hz; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨z - a, hb, by ring⟩⟩
            · rw [hSp _ hb, mul_zero]
          · rw [hSk a ha, zero_mul], tsum_zero]
    rcases hq'_fin with ⟨Sq', hSq'⟩
    have havg : ∑ x ∈ AE, q.pmf x = ∑ t ∈ Sq', q'.pmf t * ∑ y ∈ AE.image (fun x => x - t), p.pmf y := by
      have hterm : ∀ x ∈ AE, q.pmf x = ∑ t ∈ Sq', q'.pmf t * p.pmf (x - t) := fun x _ => by
        rw [hq_eq, GroupPMF.conv_comm, GroupPMF.conv_pmf_eq, tsum_eq_sum (s := Sq') fun t ht => by rw [hSq' t ht, zero_mul]]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => by linarith)]
    by_contra hnot; push Not at hnot
    have hq'_sum1 : ∑ t ∈ Sq', q'.pmf t = 1 := by
      rw [← q'.tsum_one, tsum_eq_sum (s := Sq') fun t ht => hSq' t ht]
    have hSq'_ne : Sq'.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hq'_sum1
    have hlt : ∑ t ∈ Sq', q'.pmf t * ∑ y ∈ AE.image (fun x => x - t), p.pmf y < 1 - δ := by
      have hex_pos : ∃ t ∈ Sq', 0 < q'.pmf t := by
        by_contra h0; push Not at h0
        have : ∑ t ∈ Sq', q'.pmf t = 0 := Finset.sum_eq_zero fun t ht => le_antisymm (h0 t ht) (q'.nonneg t)
        linarith
      rcases hex_pos with ⟨t₁, ht₁, ht₁_pos⟩
      calc ∑ t ∈ Sq', q'.pmf t * ∑ y ∈ AE.image (fun x => x - t), p.pmf y
          < ∑ t ∈ Sq', q'.pmf t * (1 - δ) :=
            Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (hnot t).le (q'.nonneg t))
              ⟨t₁, ht₁, mul_lt_mul_of_pos_left (hnot t₁) ht₁_pos⟩
        _ = (∑ t ∈ Sq', q'.pmf t) * (1 - δ) := by rw [← Finset.sum_mul]
        _ = 1 - δ := by rw [hq'_sum1, one_mul]
    linarith
  rcases ht₀_ex with ⟨t₀, ht₀⟩
  -- Define `p_g(y) := if y ∈ AE - t₀ then p.pmf y else 0`, `S₀ := ((A + A) + E - t₀) ∪ ((A + A) + E - t₀ + s)`:
  let AEt : Finset ℤ := AE.image (fun x => x - t₀)
  let AA : Finset ℤ := A.biUnion fun a => A.image fun b => a + b
  let B₀ : Finset ℤ := AA.biUnion fun y => E.image fun z => y + z - t₀
  let S₀ : Finset ℤ := B₀ ∪ B₀.image (fun x => x + s)
  have hS₀_card : S₀.card ≤ 2 ^ (H.d + 1) * m * A.card := by
    have hAA_le : AA.card ≤ 2 ^ H.d * A.card :=
      proper_symGAP_doubling_card (le_trans hd'' hd₁_le) x₀ w L hinj
    have hB₀_le : B₀.card ≤ AA.card * E.card := by
      calc B₀.card ≤ ∑ _y ∈ AA, E.card := le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        _ = AA.card * E.card := by rw [Finset.sum_const, smul_eq_mul]
    calc S₀.card ≤ B₀.card + (B₀.image (fun x => x + s)).card := Finset.card_union_le _ _
      _ ≤ B₀.card + B₀.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * B₀.card := by ring
      _ ≤ 2 * (AA.card * E.card) := Nat.mul_le_mul_left 2 hB₀_le
      _ ≤ 2 * (2 ^ H.d * A.card * m) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hAA_le hE_card)
      _ = 2 ^ (H.d + 1) * m * A.card := by rw [pow_succ]; ring
  -- Finite support `F_tot` containing `f = p.convPow (n + 1) = p.conv q`, `τ_s f`, and all `p * μ_z` / `τ_s(p * μ_z)`:
  let f := p.convPow (n + 1)
  have hf_eq : f = p.conv q := by dsimp only [f, q]; rw [GroupPMF.convPow, GroupPMF.conv_comm]
  rcases hq_fin with ⟨Sq, hSq⟩
  let Sf : Finset ℤ := Sp.biUnion fun a => Sq.image fun b => a + b
  have hSf : ∀ x ∉ Sf, f.pmf x = 0 := fun x hx => by
    rw [hf_eq, GroupPMF.conv_pmf_eq]
    rw [show (fun a : ℤ => p.pmf a * q.pmf (x - a)) = fun _ => 0 from funext fun a => by
      by_cases ha : a ∈ Sp
      · by_cases hb : x - a ∈ Sq
        · exfalso; apply hx; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨x - a, hb, by ring⟩⟩
        · rw [hSq _ hb, mul_zero]
      · rw [hSp a ha, zero_mul], tsum_zero]
  let F_tot : Finset ℤ := S₀ ∪ Sf ∪ Sf.image (fun x => x + s) ∪
    (Sp.biUnion fun y => A.image fun u => y + u) ∪ (Sp.biUnion fun y => A.image fun u => y + u + s)
  -- Express `2 * shiftTV f s = ∑ x ∈ F_tot, |f(x) - f(x - s)|` and bound it by `4 δ + 2 δ = 6 δ`!
  have htv_eq : 2 * shiftTV f s = ∑ x ∈ F_tot, |f.pmf x - f.pmf (x - s)| := by
    rw [← tvDist_shift_eq_shiftTV]; unfold tvDist shiftPMF; dsimp only
    rw [show 2 * ((1 / 2 : ℝ) * ∑' x : ℤ, |f.pmf x - f.pmf (x - s)|) = ∑' x : ℤ, |f.pmf x - f.pmf (x - s)| by ring]
    rw [tsum_eq_sum (s := F_tot) fun x hx => by
      have h1 : f.pmf x = 0 := hSf x fun h => hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
      have h2 : f.pmf (x - s) = 0 := hSf (x - s) fun h => hx (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - s, h, by ring⟩))))
      simp [h1, h2]]
  -- Step 5a: `∑ x ∈ F_tot, |f(x) - f(x - s)| ≤ 2 * δ + ∑ z ∈ E, ∑ x ∈ F_tot, |(p * μ_z)(x) - (p * μ_z)(x - s)|`!
  let h_fn : ℤ → ℝ := fun x => ∑ z ∈ E, μ z (x - z)
  let w_fn : ℤ → ℝ := fun x => ∑ z ∈ E, ∑ u ∈ A, p.pmf (x - z - u) * μ z u
  have hf_sub_w : ∀ x : ℤ, 0 ≤ f.pmf x - w_fn x := fun x => by
    rw [hf_eq, GroupPMF.conv_pmf_eq, tsum_eq_sum (s := Sp) fun y hy => by rw [hSp y hy, zero_mul]]
    have hw_eq : w_fn x = ∑ y ∈ Sp, p.pmf y * h_fn (x - y) := by
      dsimp only [w_fn, h_fn]
      have hstep : ∀ z ∈ E, ∑ u ∈ A, p.pmf (x - z - u) * μ z u = ∑ y ∈ Sp, p.pmf y * μ z (x - y - z) := fun z _ => by
        have hL : ∀ u ∈ A, p.pmf (x - z - u) * μ z u = if x - z - u ∈ Sp then p.pmf (x - z - u) * μ z u else 0 := fun u _ => by
          by_cases h1 : x - z - u ∈ Sp; rw [if_pos h1]; rw [if_neg h1, hSp _ h1, zero_mul]
        have hR : ∀ y ∈ Sp, p.pmf y * μ z (x - y - z) = if x - y - z ∈ A then p.pmf y * μ z (x - y - z) else 0 := fun y _ => by
          by_cases h1 : x - y - z ∈ A; rw [if_pos h1]; rw [if_neg h1, hμ_suppA z _ h1, mul_zero]
        rw [Finset.sum_congr rfl hL, ← Finset.sum_filter, Finset.sum_congr rfl hR, ← Finset.sum_filter]
        refine Finset.sum_bij (fun u _ => x - z - u) (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by
            have : x - (x - z - u) - z = u := by ring
            rw [this]; exact (Finset.mem_filter.mp hu).1⟩)
          (fun u₁ _ u₂ _ h => by linarith)
          (fun y hy => ⟨x - y - z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, by
            have : x - z - (x - y - z) = y := by ring
            rw [this]; exact (Finset.mem_filter.mp hy).1⟩, by ring⟩)
          (fun u _ => by congr 2; ring)
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [hw_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun y _ => ?_
    rw [← mul_sub]
    refine mul_nonneg (p.nonneg y) ?_
    -- `h_fn (x - y) ≤ q.pmf (x - y)`:
    dsimp only [h_fn]
    rw [hJ_add (x - y), Finset.sum_comm]
    have hstep : ∀ z ∈ suppZ, ∑ u ∈ P, (if u + z = x - y then J_coup (u, z) else 0) = μ z (x - y - z) := fun z _ => by
      by_cases hxz : x - y - z ∈ P
      · rw [Finset.sum_eq_single (x - y - z)]
        · rw [if_pos (by ring)]; exact (if_pos hxz).symm
        · intro u _ hu; rw [if_neg (fun h => hu (by linarith))]
        · intro h; exact absurd hxz h
      · dsimp only [μ]; rw [if_neg hxz]
        exact Finset.sum_eq_zero fun u hu => if_neg (fun h => hxz (by convert hu using 1; linarith))
    rw [Finset.sum_congr rfl hstep, sub_nonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _ => hμ_nn z _)
  have hsum_fw : ∑ x ∈ F_tot, (f.pmf x - w_fn x) ≤ δ := by
    have hf_sum1 : ∑ x ∈ F_tot, f.pmf x = 1 := by
      rw [← f.tsum_one, tsum_eq_sum (s := F_tot) fun x hx =>
        hSf x fun h => hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))]
    have hw_sum : ∑ x ∈ F_tot, w_fn x = ∑ z ∈ E, π z := by
      dsimp only [w_fn]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.sum_comm, ← hμ_sum z hz]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_mul]
      by_cases hμ0 : μ z u = 0
      · rw [hμ0, mul_zero]
      · have hp1 : ∑ x ∈ F_tot, p.pmf (x - z - u) = 1 := by
          have hsub : ∀ x ∈ F_tot, p.pmf (x - z - u) = if x - z - u ∈ Sp then p.pmf (x - z - u) else 0 := fun x _ => by
            by_cases h1 : x - z - u ∈ Sp; rw [if_pos h1]; rw [if_neg h1, hSp _ h1]
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter, ← p.tsum_one, tsum_eq_sum (s := Sp) fun y hy => hSp y hy]
          exact Finset.sum_bij (fun x _ => x - z - u) (fun x hx => (Finset.mem_filter.mp hx).2)
            (fun x₁ _ x₂ _ h => by linarith)
            (fun y hy => ⟨y + u + z, Finset.mem_filter.mpr ⟨by
              have huz_Sq : u + z ∈ Sq := by
                by_contra hnot
                have hq0 := hSq (u + z) hnot
                have hge : μ z u ≤ q.pmf (u + z) := by
                  rw [hJ_add (u + z)]
                  have huP : u ∈ P := by by_contra h; exact hμ0 (if_neg h)
                  have hzS : z ∈ suppZ := (Finset.mem_filter.mp hz).1
                  have hle1 : J_coup (u, z) ≤ ∑ z' ∈ suppZ, if u + z' = u + z then J_coup (u, z') else 0 := by
                    have h0 := Finset.single_le_sum (f := fun z' => if u + z' = u + z then J_coup (u, z') else 0)
                      (fun z' _ => by split_ifs; exact hJ_nn u z'; exact le_refl 0) hzS
                    rwa [if_pos rfl] at h0
                  have hle2 := Finset.single_le_sum (f := fun u' => ∑ z' ∈ suppZ, if u' + z' = u + z then J_coup (u', z') else 0)
                    (fun u' _ => Finset.sum_nonneg fun z' _ => by split_ifs; exact hJ_nn u' z'; exact le_refl 0) huP
                  have hμ_eq : μ z u = J_coup (u, z) := if_pos huP
                  exact le_trans hμ_eq.le (le_trans hle1 hle2)
                have hpos : 0 < μ z u := lt_of_le_of_ne (hμ_nn z u) (Ne.symm hμ0)
                linarith
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨u + z, huz_Sq, by ring⟩⟩))))
            , by rw [show y + u + z - z - u = y by ring]; exact hy⟩, by ring⟩)
            (fun _ _ => rfl)
        rw [hp1, one_mul]
    rw [Finset.sum_sub_distrib, hf_sum1, hw_sum]
    have htot : (∑ z ∈ E, π z) + (∑ z ∈ suppZ \ E, π z) = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
      rw [← (P_joint.map Prod.snd).tsum_one, tsum_eq_sum (s := suppZ) fun z hz => by
        rw [hPj_snd z, if_neg hz]]
    linarith
  -- Wait: let's also prove the exact same bound for `f(x - s) - w_fn(x - s)` and the `p - p_g` tail!
  -- Actually notice: for ANY `z ∈ E`, let `g_z(x) := ∑ u ∈ A, p.pmf (x - u) * μ z u`.
  -- Then `w_fn x = ∑ z ∈ E, g_z (x - z)`, and shifting `x ↦ x - z` preserves `∑_{x ∈ F_tot}`!
  -- Even better: for each `z ∈ E`, split `p = p_g + (p - p_g)` inside `g_z`!
  -- Wait: `(p_g * μ_z)(x)` vanishes for `x ∉ B₀` (since `y ∈ AE - t₀ ⊆ A + E - t₀`, `u ∈ A`, so `y + u ∈ (A + A) + E - t₀ = B₀`!)!
  -- And `(p_g * μ_z)(x - s)` vanishes for `x ∉ B₀ + s`!
  -- So BOTH `(p_g * μ_z)(x)` and `(p_g * μ_z)(x - s)` vanish outside `S₀ = B₀ ∪ (B₀ + s)`!
  -- Therefore:
  -- `∑ x ∈ F_tot, |f(x) - f(x - s)|`
  -- `≤ ∑ x ∈ F_tot, (f(x) - w_fn x) + ∑ x ∈ F_tot, (f(x - s) - w_fn(x - s)) + ∑ z ∈ E, ∑ x, |g_z(x) - g_z(x - s)|`
  -- And `∑ x, |g_z(x) - g_z(x - s)| ≤ 2 * (∑_{y ∉ AEt} p.pmf y) * π(z) + ∑ x ∈ S₀, |g_z(x) - g_z(x - s)|`!
  -- Sum over `z ∈ E`: `2 * δ + 2 * δ * (∑_{z ∈ E} π(z)) + ∑ z ∈ E, ∑ x ∈ S₀, |g_z(x) - g_z(x - s)| ≤ 4 * δ + ...`!
  -- Let's write this cleanly using a single finite set `G_tot` containing `F_tot` and all shifts by `z ∈ E`!
  let G_tot : Finset ℤ := F_tot ∪ F_tot.biUnion (fun x => E.image fun z => x - z) ∪
    F_tot.biUnion (fun x => E.image fun z => x - z - s) ∪
    (Sp.biUnion fun y => A.image fun u => y + u) ∪ (Sp.biUnion fun y => A.image fun u => y + u + s)
  have hS₀_sub_G : S₀ ⊆ G_tot := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))))))
  have hstep1 : ∑ x ∈ F_tot, |f.pmf x - f.pmf (x - s)| ≤
      2 * δ + ∑ z ∈ E, ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by
    have htri : ∀ x ∈ F_tot, |f.pmf x - f.pmf (x - s)| ≤
        (f.pmf x - w_fn x) + (f.pmf (x - s) - w_fn (x - s)) +
        ∑ z ∈ E, |(∑ u ∈ A, p.pmf (x - z - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - z - u) * μ z u)| := fun x _ => by
      have h1 : f.pmf x - f.pmf (x - s) = (f.pmf x - w_fn x) - (f.pmf (x - s) - w_fn (x - s)) + (w_fn x - w_fn (x - s)) := by ring
      have h2 : |w_fn x - w_fn (x - s)| ≤ ∑ z ∈ E, |(∑ u ∈ A, p.pmf (x - z - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - z - u) * μ z u)| := by
        dsimp only [w_fn]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      have h3 : |f.pmf x - f.pmf (x - s)| ≤ |(f.pmf x - w_fn x) - (f.pmf (x - s) - w_fn (x - s))| + |w_fn x - w_fn (x - s)| := by
        rw [h1]; exact abs_add_le _ _
      have h4 : |(f.pmf x - w_fn x) - (f.pmf (x - s) - w_fn (x - s))| ≤ (f.pmf x - w_fn x) + (f.pmf (x - s) - w_fn (x - s)) := by
        calc |(f.pmf x - w_fn x) - (f.pmf (x - s) - w_fn (x - s))|
            ≤ |f.pmf x - w_fn x| + |f.pmf (x - s) - w_fn (x - s)| := abs_sub _ _
          _ = (f.pmf x - w_fn x) + (f.pmf (x - s) - w_fn (x - s)) := by
              rw [abs_of_nonneg (hf_sub_w x), abs_of_nonneg (hf_sub_w (x - s))]
      linarith
    have hsum_fws : ∑ x ∈ F_tot, (f.pmf (x - s) - w_fn (x - s)) ≤ δ := by
      have h1 : ∑ x ∈ F_tot, (f.pmf (x - s) - w_fn (x - s)) = ∑ x ∈ F_tot.image (fun x => x - s), (f.pmf x - w_fn x) :=
        (Finset.sum_image (f := fun y => f.pmf y - w_fn y) (g := fun x => x - s) (fun a _ b _ h => by linarith)).symm
      rw [h1]
      -- Every `y` with `f.pmf y > 0` is in `Sf ⊆ F_tot`, and `f.pmf y - w_fn y ≥ 0`!
      have hsub_sum : ∑ y ∈ F_tot.image (fun x => x - s), (f.pmf y - w_fn y) ≤ ∑ y ∈ F_tot, (f.pmf y - w_fn y) := by
        have hzero : ∀ y ∉ F_tot, f.pmf y - w_fn y = 0 := fun y hy => by
          have hf0 : f.pmf y = 0 := hSf y fun h => hy (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
          have hw0 : 0 ≤ w_fn y := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ => mul_nonneg (p.nonneg _) (hμ_nn z u)
          linarith [hf_sub_w y]
        calc ∑ y ∈ F_tot.image (fun x => x - s), (f.pmf y - w_fn y)
            ≤ ∑ y ∈ F_tot ∪ F_tot.image (fun x => x - s), (f.pmf y - w_fn y) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun y _ _ => hf_sub_w y)
          _ = ∑ y ∈ F_tot, (f.pmf y - w_fn y) :=
              (Finset.sum_subset Finset.subset_union_left (fun y _ hy => hzero y hy)).symm
      exact le_trans hsub_sum hsum_fw
    have hshift_z : ∀ z ∈ E,
        ∑ x ∈ F_tot, |(∑ u ∈ A, p.pmf (x - z - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - z - u) * μ z u)| ≤
        ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := fun z hz => by
      have heq : ∑ x ∈ F_tot, |(∑ u ∈ A, p.pmf (x - z - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - z - u) * μ z u)| =
          ∑ x ∈ F_tot.image (fun x => x - z), |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by
        rw [Finset.sum_image (fun a _ b _ h => by linarith)]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 2; refine Finset.sum_congr rfl fun u _ => by congr 2; ring
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => abs_nonneg _)
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩))))
    calc ∑ x ∈ F_tot, |f.pmf x - f.pmf (x - s)|
        ≤ ∑ x ∈ F_tot, ((f.pmf x - w_fn x) + (f.pmf (x - s) - w_fn (x - s)) +
            ∑ z ∈ E, |(∑ u ∈ A, p.pmf (x - z - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - z - u) * μ z u)|) :=
          Finset.sum_le_sum htri
      _ = (∑ x ∈ F_tot, (f.pmf x - w_fn x)) + (∑ x ∈ F_tot, (f.pmf (x - s) - w_fn (x - s))) +
            ∑ z ∈ E, ∑ x ∈ F_tot, |(∑ u ∈ A, p.pmf (x - z - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - z - u) * μ z u)| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ δ + δ + ∑ z ∈ E, ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by
          linarith [Finset.sum_le_sum hshift_z]
      _ = 2 * δ + ∑ z ∈ E, ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by ring
  -- Step 5b: Outside `S₀`, `g_z(x)` only gets contributions from `p` outside `AEt`, which has total mass `≤ δ`!
  have hstep2 : ∑ z ∈ E, ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| ≤
      2 * δ + ∑ z ∈ E, ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by
    have hsplit_z : ∀ z ∈ E,
        ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| ≤
        2 * δ * π z + ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := fun z hz => by
      rw [← Finset.sum_sdiff hS₀_sub_G]
      refine add_le_add ?_ (le_refl _)
      -- On `G_tot \ S₀`, `x ∉ B₀` and `x - s ∉ B₀`, so `x - u ∉ AEt` and `x - s - u ∉ AEt` for all `u ∈ A`!
      have hout1 : ∀ x ∈ G_tot \ S₀, ∀ u ∈ A, x - u ∉ AEt := fun x hx u hu hmem => by
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        rcases Finset.mem_biUnion.mp hy with ⟨a, ha, hya⟩
        rcases Finset.mem_image.mp hya with ⟨z', hz', rfl⟩
        apply (Finset.mem_sdiff.mp hx).2
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a + u, ?_, Finset.mem_image.mpr ⟨z', hz', ?_⟩⟩)
        · exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        · linarith
      have hout2 : ∀ x ∈ G_tot \ S₀, ∀ u ∈ A, x - s - u ∉ AEt := fun x hx u hu hmem => by
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        rcases Finset.mem_biUnion.mp hy with ⟨a, ha, hya⟩
        rcases Finset.mem_image.mp hya with ⟨z', hz', rfl⟩
        apply (Finset.mem_sdiff.mp hx).2
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - s, ?_, by ring⟩)
        refine Finset.mem_biUnion.mpr ⟨a + u, ?_, Finset.mem_image.mpr ⟨z', hz', ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        · linarith
      have htail_p : ∑ y ∈ Sp \ AEt, p.pmf y ≤ δ := by
        have h1 : (∑ y ∈ Sp ∩ AEt, p.pmf y) + (∑ y ∈ Sp \ AEt, p.pmf y) = 1 := by
          have hdisj : Disjoint (Sp ∩ AEt) (Sp \ AEt) :=
            Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hunion : (Sp ∩ AEt) ∪ (Sp \ AEt) = Sp := by
            ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← Finset.sum_union hdisj, hunion, ← p.tsum_one, tsum_eq_sum (s := Sp) fun y hy => hSp y hy]
        have h2 : ∑ y ∈ Sp ∩ AEt, p.pmf y = ∑ y ∈ AEt, p.pmf y := by
          refine Finset.sum_subset Finset.inter_subset_right fun y _ hy => ?_
          have hySp : y ∉ Sp := fun h => hy (Finset.mem_inter.mpr ⟨h, by assumption⟩)
          exact hSp y hySp
        linarith
      have hterm_le : ∀ x ∈ G_tot \ S₀,
          |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| ≤
          (∑ u ∈ A, p.pmf (x - u) * μ z u) + (∑ u ∈ A, p.pmf (x - s - u) * μ z u) := fun x _ => by
        calc |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)|
            ≤ |∑ u ∈ A, p.pmf (x - u) * μ z u| + |∑ u ∈ A, p.pmf (x - s - u) * μ z u| := abs_sub _ _
          _ = (∑ u ∈ A, p.pmf (x - u) * μ z u) + (∑ u ∈ A, p.pmf (x - s - u) * μ z u) := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (p.nonneg _) (hμ_nn z u)),
                  abs_of_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (p.nonneg _) (hμ_nn z u))]
      have hpart1 : ∑ x ∈ G_tot \ S₀, ∑ u ∈ A, p.pmf (x - u) * μ z u ≤ δ * π z := by
        rw [Finset.sum_comm, ← hμ_sum z hz, Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hμ_nn z u)
        have h1 : ∑ x ∈ G_tot \ S₀, p.pmf (x - u) = ∑ y ∈ (G_tot \ S₀).image (fun x => x - u), p.pmf y :=
          (Finset.sum_image (fun a _ b _ h => by linarith)).symm
        rw [h1]
        have hsub : ((G_tot \ S₀).image (fun x => x - u)) ∩ Sp ⊆ Sp \ AEt := fun y hy => by
          rcases Finset.mem_inter.mp hy with ⟨hy1, hySp⟩
          rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨hySp, hout1 x hx u hu⟩
        have heq_inter : ∑ y ∈ (G_tot \ S₀).image (fun x => x - u), p.pmf y =
            ∑ y ∈ ((G_tot \ S₀).image (fun x => x - u)) ∩ Sp, p.pmf y := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun y hy hnot => ?_
          exact hSp y fun h => hnot (Finset.mem_inter.mpr ⟨hy, h⟩)
        rw [heq_inter]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => p.nonneg y) htail_p
      have hpart2 : ∑ x ∈ G_tot \ S₀, ∑ u ∈ A, p.pmf (x - s - u) * μ z u ≤ δ * π z := by
        rw [Finset.sum_comm, ← hμ_sum z hz, Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hμ_nn z u)
        have h1 : ∑ x ∈ G_tot \ S₀, p.pmf (x - s - u) = ∑ y ∈ (G_tot \ S₀).image (fun x => x - s - u), p.pmf y :=
          (Finset.sum_image (fun a _ b _ h => by linarith)).symm
        rw [h1]
        have hsub : ((G_tot \ S₀).image (fun x => x - s - u)) ∩ Sp ⊆ Sp \ AEt := fun y hy => by
          rcases Finset.mem_inter.mp hy with ⟨hy1, hySp⟩
          rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨hySp, hout2 x hx u hu⟩
        have heq_inter : ∑ y ∈ (G_tot \ S₀).image (fun x => x - s - u), p.pmf y =
            ∑ y ∈ ((G_tot \ S₀).image (fun x => x - s - u)) ∩ Sp, p.pmf y := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun y hy hnot => ?_
          exact hSp y fun h => hnot (Finset.mem_inter.mpr ⟨hy, h⟩)
        rw [heq_inter]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => p.nonneg y) htail_p
      calc ∑ x ∈ G_tot \ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)|
          ≤ ∑ x ∈ G_tot \ S₀, ((∑ u ∈ A, p.pmf (x - u) * μ z u) + (∑ u ∈ A, p.pmf (x - s - u) * μ z u)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ x ∈ G_tot \ S₀, ∑ u ∈ A, p.pmf (x - u) * μ z u) + (∑ x ∈ G_tot \ S₀, ∑ u ∈ A, p.pmf (x - s - u) * μ z u) :=
            Finset.sum_add_distrib
        _ ≤ δ * π z + δ * π z := add_le_add hpart1 hpart2
        _ = 2 * δ * π z := by ring
    have hE_sum_le1 : ∑ z ∈ E, π z ≤ 1 := by
      rw [← (P_joint.map Prod.snd).tsum_one]
      exact (P_joint.map Prod.snd).summable.sum_le_tsum E (fun z _ => (P_joint.map Prod.snd).nonneg z)
    calc ∑ z ∈ E, ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)|
        ≤ ∑ z ∈ E, (2 * δ * π z + ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)|) :=
          Finset.sum_le_sum hsplit_z
      _ = 2 * δ * (∑ z ∈ E, π z) + ∑ z ∈ E, ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * δ + ∑ z ∈ E, ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := by
          nlinarith
  -- Step 5c: Cauchy–Schwarz + Plancherel L² bound (`fourier_shift_l2_bound`) on `S₀` gives `≤ 2 * δ`!
  have hstep3 : ∑ z ∈ E, ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| ≤ 2 * δ := by
    let g_z : ℤ → ℤ → ℝ := fun z x => (∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)
    have hcs_sq : (∑ z ∈ E, ∑ x ∈ S₀, |g_z z x|) ^ 2 ≤
        (S₀.card : ℝ) * ∑ z ∈ E, (1 / π z) * ∑ x ∈ S₀, (g_z z x) ^ 2 := by
      -- Weighted Cauchy–Schwarz on `E ×ˢ S₀`: `a(z,x) = √(π z)`, `b(z,x) = |g_z z x| / √(π z)`!
      have hπ_pos : ∀ z ∈ E, 0 < π z := fun z hz => lt_of_lt_of_le (Real.exp_pos _) (Finset.mem_filter.mp hz).2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (E ×ˢ S₀)
        (fun p' => Real.sqrt (π p'.1))
        (fun p' => |g_z p'.1 p'.2| / Real.sqrt (π p'.1))
      have hL : ∑ p' ∈ E ×ˢ S₀, Real.sqrt (π p'.1) * (|g_z p'.1 p'.2| / Real.sqrt (π p'.1)) =
          ∑ z ∈ E, ∑ x ∈ S₀, |g_z z x| := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun x _ => ?_
        have hs : Real.sqrt (π z) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos z hz)).ne'
        field_simp [hs]
      have hR1 : ∑ p' ∈ E ×ˢ S₀, (Real.sqrt (π p'.1)) ^ 2 ≤ (S₀.card : ℝ) := by
        rw [Finset.sum_product]
        have hinner : ∀ z ∈ E, ∑ _x ∈ S₀, (Real.sqrt (π z)) ^ 2 = (S₀.card : ℝ) * π z := fun z hz => by
          rw [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (hπ_pos z hz).le]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        have hE_le1 : ∑ z ∈ E, π z ≤ 1 := by
          rw [← (P_joint.map Prod.snd).tsum_one]
          exact (P_joint.map Prod.snd).summable.sum_le_tsum E (fun z _ => (P_joint.map Prod.snd).nonneg z)
        nlinarith [Nat.cast_nonneg (α := ℝ) S₀.card]
      have hR2 : ∑ p' ∈ E ×ˢ S₀, (|g_z p'.1 p'.2| / Real.sqrt (π p'.1)) ^ 2 =
          ∑ z ∈ E, (1 / π z) * ∑ x ∈ S₀, (g_z z x) ^ 2 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_pow, sq_abs, Real.sq_sqrt (hπ_pos z hz).le]; ring
      rw [hL, hR2] at hcs
      have hR2_nn : 0 ≤ ∑ z ∈ E, (1 / π z) * ∑ x ∈ S₀, (g_z z x) ^ 2 :=
        Finset.sum_nonneg fun z hz => mul_nonneg (div_nonneg zero_le_one (hπ_pos z hz).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact le_trans hcs (mul_le_mul_of_nonneg_right hR1 hR2_nn)
    -- Apply `fourier_shift_l2_bound` for each `z ∈ E`!
    have hl2_z : ∀ z ∈ E, ∑ x ∈ S₀, (g_z z x) ^ 2 ≤ (δ / C₁) ^ 2 * ((c : ℝ) / (A.card : ℝ)) * π z := fun z hz => by
      have hpl := fourier_shift_l2_bound p Sp A G_tot hSp (μ z) (hμ_suppA z) s (δ / C₁) (by positivity)
        (fun x hx => by
          by_contra hnot
          have h1 : ∑ u ∈ A, p.pmf (x - u) * μ z u = 0 := Finset.sum_eq_zero fun u hu => by
            by_cases hxu : x - u ∈ Sp
            · exfalso; apply hnot
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨x - u, hxu, Finset.mem_image.mpr ⟨u, hu, by ring⟩⟩))
            · rw [hSp _ hxu, zero_mul]
          have h2 : ∑ u ∈ A, p.pmf (x - s - u) * μ z u = 0 := Finset.sum_eq_zero fun u hu => by
            by_cases hxu : x - s - u ∈ Sp
            · exfalso; apply hnot
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨x - s - u, hxu, Finset.mem_image.mpr ⟨u, hu, by ring⟩⟩)
            · rw [hSp _ hxu, zero_mul]
          exact hx (by linarith))
        (fun ξ _ => hfreq ℓ hℓ1 hℓn ξ)
      have hS₀_le_G : ∑ x ∈ S₀, (g_z z x) ^ 2 ≤ ∑ x ∈ G_tot, (g_z z x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub_G fun _ _ _ => sq_nonneg _
      have hμ_l2 : ∑ u ∈ A, (μ z u) ^ 2 ≤ ((c : ℝ) / (A.card : ℝ)) * π z := by
        calc ∑ u ∈ A, (μ z u) ^ 2
            = ∑ u ∈ A, μ z u * μ z u := Finset.sum_congr rfl fun _ _ => sq _
          _ ≤ ∑ u ∈ A, ((c : ℝ) / (A.card : ℝ)) * μ z u :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hμ_max z hz u hu) (hμ_nn z u)
          _ = ((c : ℝ) / (A.card : ℝ)) * ∑ u ∈ A, μ z u := by rw [← Finset.mul_sum]
          _ = ((c : ℝ) / (A.card : ℝ)) * π z := by rw [hμ_sum z hz]
      calc ∑ x ∈ S₀, (g_z z x) ^ 2 ≤ ∑ x ∈ G_tot, (g_z z x) ^ 2 := hS₀_le_G
        _ ≤ (δ / C₁) ^ 2 * ∑ u ∈ A, (μ z u) ^ 2 := hpl
        _ ≤ (δ / C₁) ^ 2 * (((c : ℝ) / (A.card : ℝ)) * π z) := mul_le_mul_of_nonneg_left hμ_l2 (sq_nonneg _)
        _ = (δ / C₁) ^ 2 * ((c : ℝ) / (A.card : ℝ)) * π z := by ring
    have hsum_l2 : ∑ z ∈ E, (1 / π z) * ∑ x ∈ S₀, (g_z z x) ^ 2 ≤ (δ / C₁) ^ 2 * ((c : ℝ) * (m : ℝ) / (A.card : ℝ)) := by
      have hπ_pos : ∀ z ∈ E, 0 < π z := fun z hz => lt_of_lt_of_le (Real.exp_pos _) (Finset.mem_filter.mp hz).2
      calc ∑ z ∈ E, (1 / π z) * ∑ x ∈ S₀, (g_z z x) ^ 2
          ≤ ∑ z ∈ E, (1 / π z) * ((δ / C₁) ^ 2 * ((c : ℝ) / (A.card : ℝ)) * π z) :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hl2_z z hz) (div_nonneg zero_le_one (hπ_pos z hz).le)
        _ = ∑ _z ∈ E, ((δ / C₁) ^ 2 * ((c : ℝ) / (A.card : ℝ))) :=
            Finset.sum_congr rfl fun z hz => by
              have hne := (hπ_pos z hz).ne'
              rw [one_div, mul_comm (π z)⁻¹, mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (E.card : ℝ) * ((δ / C₁) ^ 2 * ((c : ℝ) / (A.card : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * ((δ / C₁) ^ 2 * ((c : ℝ) / (A.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hE_card) (mul_nonneg (sq_nonneg _) (div_nonneg hc_pos.le hA_pos.le))
        _ = (δ / C₁) ^ 2 * ((c : ℝ) * (m : ℝ) / (A.card : ℝ)) := by ring
    have hsq_le : (∑ z ∈ E, ∑ x ∈ S₀, |g_z z x|) ^ 2 ≤ (2 * δ) ^ 2 := by
      have hS₀_R : (S₀.card : ℝ) ≤ (2 : ℝ) ^ (H.d + 1) * (m : ℝ) * (A.card : ℝ) := by exact_mod_cast hS₀_card
      calc (∑ z ∈ E, ∑ x ∈ S₀, |g_z z x|) ^ 2
          ≤ (S₀.card : ℝ) * ((δ / C₁) ^ 2 * ((c : ℝ) * (m : ℝ) / (A.card : ℝ))) :=
            le_trans hcs_sq (mul_le_mul_of_nonneg_left hsum_l2 (Nat.cast_nonneg _))
        _ ≤ ((2 : ℝ) ^ (H.d + 1) * (m : ℝ) * (A.card : ℝ)) * ((δ / C₁) ^ 2 * ((c : ℝ) * (m : ℝ) / (A.card : ℝ))) :=
            mul_le_mul_of_nonneg_right hS₀_R (by positivity)
        _ = (2 : ℝ) ^ (H.d + 1) * (c : ℝ) * (m : ℝ) ^ 2 * (δ / C₁) ^ 2 := by
            field_simp [hA_pos.ne']
        _ ≤ (2 * C₁) ^ 2 * (δ / C₁) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            dsimp only [C₁]
            have h2d : (2 : ℝ) ^ (H.d + 1) ≤ 4 * ((2 : ℝ) ^ H.d) ^ 2 := by
              rw [pow_succ, sq]
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ H.d := one_le_pow₀ (by norm_num)
              have h2 : (2 : ℝ) ^ H.d ≤ (2 : ℝ) ^ H.d * (2 : ℝ) ^ H.d := le_mul_of_one_le_right (by positivity) h1
              calc (2 : ℝ) ^ H.d * 2 ≤ (2 : ℝ) ^ H.d * (2 : ℝ) ^ H.d * 2 := mul_le_mul_of_nonneg_right h2 (by norm_num)
                _ ≤ 4 * ((2 : ℝ) ^ H.d * (2 : ℝ) ^ H.d) := by
                  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ H.d * (2 : ℝ) ^ H.d := by positivity
                  linarith
            have hc_sq : (c : ℝ) ≤ (c : ℝ) ^ 2 := by
              have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge1
              rw [sq]; exact le_mul_of_one_le_right hc_pos.le hc1
            have hmul := mul_le_mul h2d hc_sq (Nat.cast_nonneg c) (by positivity)
            have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg (m : ℝ))
            have hrew : 4 * ((2 : ℝ) ^ H.d) ^ 2 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 =
                (2 * ((2 : ℝ) ^ H.d * (c : ℝ) * (m : ℝ))) ^ 2 := by ring
            exact hrew ▸ hmul2
        _ = (2 * δ) ^ 2 := by field_simp [hC₁_pos.ne']
    exact (sq_le_sq₀ (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun x _ => abs_nonneg _) (by positivity)).mp hsq_le
  have h2tv : 2 * shiftTV f s ≤ 6 * δ := by
    calc 2 * shiftTV f s = ∑ x ∈ F_tot, |f.pmf x - f.pmf (x - s)| := htv_eq
      _ ≤ 2 * δ + ∑ z ∈ E, ∑ x ∈ G_tot, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)| := hstep1
      _ ≤ 2 * δ + (2 * δ + ∑ z ∈ E, ∑ x ∈ S₀, |(∑ u ∈ A, p.pmf (x - u) * μ z u) - (∑ u ∈ A, p.pmf (x - s - u) * μ z u)|) :=
          add_le_add (le_refl _) hstep2
      _ ≤ 2 * δ + (2 * δ + 2 * δ) := add_le_add (le_refl _) (add_le_add (le_refl _) hstep3)
      _ = 6 * δ := by ring
  linarith [h2tv]

private lemma all_order_part_a_G_fin {G : Type*} [AddCommGroup G] [DecidableEq G] [Module.IsTorsionFree ℤ G]
    (C_per : ℝ)
    (hpart_a_int_fin : ∀ (p : GroupPMF ℤ), (∃ Sp : Finset ℤ, ∀ z ∉ Sp, p.pmf z = 0) →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → Real.exp (6 * C_per / ε) ≤ p.entropy →
      ∀ (n : ℕ), 1 ≤ n → bSeq n - ε ≤ p.deltaSeq n)
    (P : GroupPMF G) (hS_ex : ∃ S : Finset G, ∀ x ∉ S, P.pmf x = 0)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hEnt : Real.exp (6 * C_per / ε) ≤ P.entropy)
    (n : ℕ) (hn : 1 ≤ n) : bSeq n - ε ≤ P.deltaSeq n := by
  classical
  rcases hS_ex with ⟨S, hS⟩
  obtain ⟨ψ, hψ_add, _, hψ_ent⟩ := freeAbelian_projection_preserves_entropy S (n + 1)
  let p := P.map ψ
  have hp_supp : ∃ Sp : Finset ℤ, ∀ z ∉ Sp, p.pmf z = 0 := by
    refine ⟨S.image ψ, fun z hz => ?_⟩
    unfold p GroupPMF.map; dsimp only
    rw [tsum_congr fun x => by
      by_cases hxS : x ∈ S
      · by_cases h1 : ψ x = z
        · exfalso; exact hz (Finset.mem_image.mpr ⟨x, hxS, h1⟩)
        · exact if_neg h1
      · split_ifs; exact hS x hxS; rfl, tsum_zero]
  have hP_pow_supp : ∀ k : ℕ, 1 ≤ k → (P.convPow k).support ⊆ (kFoldSumset S k : Set G) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [convPow_one]
      intro x hx; simp only [GroupPMF.support, Set.mem_setOf_eq] at hx
      have hxS : x ∈ S := by by_contra h; rw [hS x h] at hx; linarith
      simpa [kFoldSumset] using hxS
    | succ m hm ih =>
      intro x hx; simp only [GroupPMF.support, Set.mem_setOf_eq] at hx
      rw [GroupPMF.convPow, GroupPMF.conv_pmf_eq] at hx
      have hex : ∃ a : G, (P.convPow m).pmf a * P.pmf (x - a) ≠ 0 := by
        by_contra h0; push Not at h0
        rw [show (fun a : G => (P.convPow m).pmf a * P.pmf (x - a)) = fun _ => 0 from funext h0, tsum_zero] at hx
        linarith
      rcases hex with ⟨a, ha⟩
      have ha1 : a ∈ kFoldSumset S m := ih (lt_of_le_of_ne ((P.convPow m).nonneg a) (Ne.symm (left_ne_zero_of_mul ha)))
      have ha2 : x - a ∈ S := by by_contra h; exact right_ne_zero_of_mul ha (hS _ h)
      have hmem : a + (x - a) ∈ kFoldSumset S (m + 1) := by
        simp only [kFoldSumset, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨a, ha1, x - a, ha2, rfl⟩
      simpa using hmem
  have hmap_pow : ∀ k : ℕ, 1 ≤ k → (P.convPow k).map ψ = p.convPow k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [convPow_one, convPow_one]
    | succ m hm ih =>
      rw [GroupPMF.convPow, GroupPMF.convPow, ← ih]
      ext z
      unfold GroupPMF.map; dsimp only
      rw [GroupPMF.conv_pmf_eq]
      have hSm := hP_pow_supp m hm
      have hcl_m : ∀ a ∈ kFoldSumset S m, a ∈ AddSubgroup.closure (S : Set G) := by
        clear ih hSm hm
        induction m with
        | zero => intro a ha; simp [kFoldSumset] at ha; subst ha; exact AddSubgroup.zero_mem _
        | succ j ihj =>
          intro a ha; simp only [kFoldSumset, Finset.mem_biUnion, Finset.mem_image] at ha
          rcases ha with ⟨u, hu, v, hv, rfl⟩
          exact AddSubgroup.add_mem _ (ihj u hu) (AddSubgroup.subset_closure hv)
      have hSm0 : ∀ a ∉ kFoldSumset S m, (P.convPow m).pmf a = 0 := fun a ha => by
        by_contra hne; exact ha (hSm (lt_of_le_of_ne ((P.convPow m).nonneg a) (Ne.symm hne)))
      have hSm10 : ∀ x ∉ kFoldSumset S (m + 1), ((P.convPow m).conv P).pmf x = 0 := fun x hx => by
        by_contra hne; exact hx (hP_pow_supp (m + 1) (by omega) (lt_of_le_of_ne (((P.convPow m).conv P).nonneg x) (Ne.symm hne)))
      have hL : (∑' x : G, if ψ x = z then ((P.convPow m).conv P).pmf x else 0) =
          ∑ a ∈ kFoldSumset S m, ∑ b ∈ S, if ψ a + ψ b = z then (P.convPow m).pmf a * P.pmf b else 0 := by
        rw [tsum_eq_sum (s := kFoldSumset S (m + 1)) fun x hx => by split_ifs; exact hSm10 x hx; rfl]
        have hterm : ∀ x ∈ kFoldSumset S (m + 1),
            (if ψ x = z then ((P.convPow m).conv P).pmf x else 0) =
            ∑ a ∈ kFoldSumset S m, ∑ b ∈ S, if a + b = x ∧ ψ a + ψ b = z then (P.convPow m).pmf a * P.pmf b else 0 := fun x _ => by
          rw [GroupPMF.conv_pmf_eq, tsum_eq_sum (s := kFoldSumset S m) fun a ha => by rw [hSm0 a ha, zero_mul]]
          by_cases hxz : ψ x = z
          · rw [if_pos hxz]
            refine Finset.sum_congr rfl fun a ha => ?_
            by_cases hxa : x - a ∈ S
            · rw [Finset.sum_eq_single (x - a)]
              · have hadd : a + (x - a) = x := by abel
                have hψ : ψ a + ψ (x - a) = z := by
                  rw [← hψ_add a (x - a) (hcl_m a ha) (AddSubgroup.subset_closure hxa), hadd, hxz]
                rw [if_pos ⟨hadd, hψ⟩]
              · intro b _ hb; rw [if_neg fun h => hb (by rw [← h.1]; abel)]
              · intro h; exact absurd hxa h
            · rw [hS (x - a) hxa, mul_zero]; symm
              exact Finset.sum_eq_zero fun b hb => if_neg fun h => hxa (by convert hb using 1; rw [← h.1]; abel)
          · rw [if_neg hxz]; symm
            refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg fun h => hxz ?_
            rw [← h.1, hψ_add a b (hcl_m a ha) (AddSubgroup.subset_closure hb), h.2]
        rw [Finset.sum_congr rfl fun x _ => (by split_ifs <;> rfl : _ = if ψ x = z then ((P.convPow m).conv P).pmf x else 0)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_eq_single (a + b)]
        · by_cases hψ : ψ a + ψ b = z; rw [if_pos ⟨rfl, hψ⟩, if_pos hψ]; rw [if_neg (fun h => hψ h.2), if_neg hψ]
        · intro x _ hx; rw [if_neg fun h => hx h.1.symm]
        · intro h; exfalso; apply h
          simp only [kFoldSumset, Finset.mem_biUnion, Finset.mem_image]; exact ⟨a, ha, b, hb, rfl⟩
      have hR : (∑' u : ℤ, (∑' a : G, if ψ a = u then (P.convPow m).pmf a else 0) *
            (∑' b : G, if ψ b = z - u then P.pmf b else 0)) =
          ∑ a ∈ kFoldSumset S m, ∑ b ∈ S, if ψ a + ψ b = z then (P.convPow m).pmf a * P.pmf b else 0 := by
        rw [tsum_eq_sum (s := (kFoldSumset S m).image ψ) fun u hu => by
          have h0 : (∑' a : G, if ψ a = u then (P.convPow m).pmf a else 0) = 0 := by
            rw [show (fun a : G => if ψ a = u then (P.convPow m).pmf a else 0) = fun _ => 0 from funext fun a => by
              by_cases ha : a ∈ kFoldSumset S m
              · rw [if_neg fun h => hu (Finset.mem_image.mpr ⟨a, ha, h⟩)]
              · split_ifs; exact hSm0 a ha; rfl, tsum_zero]
          rw [h0, zero_mul]]
        have hterm : ∀ u ∈ (kFoldSumset S m).image ψ,
            (∑' a : G, if ψ a = u then (P.convPow m).pmf a else 0) *
              (∑' b : G, if ψ b = z - u then P.pmf b else 0) =
            ∑ a ∈ kFoldSumset S m, ∑ b ∈ S, if ψ a = u ∧ ψ b = z - u then (P.convPow m).pmf a * P.pmf b else 0 := fun u _ => by
          rw [tsum_eq_sum (s := kFoldSumset S m) fun a ha => by split_ifs; exact hSm0 a ha; rfl,
              tsum_eq_sum (s := S) fun b hb => by split_ifs; exact hS b hb; rfl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases ha : ψ a = u <;> by_cases hb : ψ b = z - u <;> simp [ha, hb]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (ψ a)]
        · by_cases hψ : ψ a + ψ b = z
          · rw [if_pos ⟨rfl, by linarith⟩, if_pos hψ]
          · rw [if_neg (fun h => hψ (by linarith [h.2])), if_neg hψ]
        · intro u _ hu; rw [if_neg fun h => hu h.1.symm]
        · intro h; exact absurd (Finset.mem_image.mpr ⟨a, ha, rfl⟩) h
      exact (tsum_congr fun _ => by split_ifs <;> rfl).trans (hL.trans (hR.symm.trans (tsum_congr fun _ => by
        congr 1 <;> exact tsum_congr fun _ => by split_ifs <;> rfl)))
  have hE1 : p.entropy = P.entropy :=
    hψ_ent 1 (le_refl 1) (by omega) P (by simpa [convPow_one] using hP_pow_supp 1 (le_refl 1))
  have hEn : (p.convPow n).entropy = (P.convPow n).entropy := by
    rw [← hmap_pow n hn]
    exact hψ_ent n hn (by omega) (P.convPow n) (hP_pow_supp n hn)
  have hEn1 : (p.convPow (n + 1)).entropy = (P.convPow (n + 1)).entropy := by
    rw [← hmap_pow (n + 1) (by omega)]
    exact hψ_ent (n + 1) (by omega) (le_refl _) (P.convPow (n + 1)) (hP_pow_supp (n + 1) (by omega))
  have hres := hpart_a_int_fin p hp_supp ε hε0 hε1 (by rwa [hE1]) n hn
  unfold GroupPMF.deltaSeq at hres ⊢
  rw [hEn, hEn1] at hres; exact hres

private lemma all_order_part_a_G {G : Type*} [AddCommGroup G] [DecidableEq G] [Module.IsTorsionFree ℤ G]
    (C_per : ℝ)
    (hpart_a_int_fin : ∀ (p : GroupPMF ℤ), (∃ Sp : Finset ℤ, ∀ z ∉ Sp, p.pmf z = 0) →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → Real.exp (6 * C_per / ε) ≤ p.entropy →
      ∀ (n : ℕ), 1 ≤ n → bSeq n - ε ≤ p.deltaSeq n)
    (P : GroupPMF G) (hP : P.HasFiniteEntropy)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hEnt : Real.exp ((6 * C_per + 1) / ε) ≤ P.entropy)
    (n : ℕ) (hn : 1 ≤ n) : bSeq n - ε ≤ P.deltaSeq n := by
  have hsupp_cnt : P.support.Countable := P.summable.countable_support.mono (fun x hx => hx.ne')
  have hex_x0 : ∃ x₀ : G, 0 < P.pmf x₀ := by
    by_contra h; push Not at h
    have h0 : P.pmf = fun _ => 0 := funext fun x => le_antisymm (h x) (P.nonneg x)
    have := P.tsum_one; rw [h0, tsum_zero] at this; norm_num at this
  rcases hex_x0 with ⟨x₀, hx₀⟩
  have hne_supp : P.support.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨f_enum, hf_surj⟩ := hsupp_cnt.exists_eq_range hne_supp
  let E : ℕ → Finset G := fun N => insert x₀ ((Finset.range (N + 1)).image f_enum)
  have hmono : ∀ N : ℕ, E N ⊆ E (N + 1) := fun N x hx => by
    simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, by omega, rfl⟩
  have hcover : ∀ x : G, x ∈ P.support → ∃ N : ℕ, x ∈ E N := fun x hx => by
    rw [hf_surj] at hx; rcases hx with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)⟩
  have hpos : ∀ N : ℕ, 0 < ∑ x ∈ E N, P.pmf x := fun N =>
    lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_insert_self x₀ _))
  let PN : ℕ → GroupPMF G := fun N => condPMF P (E N) (hpos N)
  have hPN_supp : ∀ N : ℕ, ∃ S : Finset G, ∀ x ∉ S, (PN N).pmf x = 0 := fun N =>
    ⟨E N, fun x hx => by unfold PN condPMF; dsimp only; rw [if_neg hx]⟩
  have hconvFin_pow : ∀ (Q : GroupPMF G) (k : ℕ), convFin (fun _ : Fin k => Q) = Q.convPow k := by
    intro Q k; induction k with | zero => rfl | succ k ih => simp only [convFin, GroupPMF.convPow, ih]
  have ht1 := (countable_truncation_tendsto (fun _ : Fin 1 => P) (fun _ => hP)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)).1
  have htn := (countable_truncation_tendsto (fun _ : Fin n => P) (fun _ => hP)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)).1
  have htn1 := (countable_truncation_tendsto (fun _ : Fin (n + 1) => P) (fun _ => hP)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)).1
  simp_rw [hconvFin_pow, convPow_one] at ht1
  simp_rw [hconvFin_pow] at htn htn1
  have hstrict : Real.exp (6 * C_per / ε) < P.entropy := by
    have hlt : 6 * C_per / ε < (6 * C_per + 1) / ε := by
      rw [div_lt_div_iff_of_pos_right hε0]; linarith
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hlt) hEnt
  have hev : ∀ᶠ N in atTop, Real.exp (6 * C_per / ε) ≤ (PN N).entropy :=
    (ht1.eventually (Ioi_mem_nhds hstrict)).mono fun N hN => le_of_lt hN
  have hev_ineq : ∀ᶠ N in atTop, bSeq n - ε ≤ (PN N).deltaSeq n :=
    hev.mono fun N hN => all_order_part_a_G_fin C_per hpart_a_int_fin (PN N) (hPN_supp N) ε hε0 hε1 hN n hn
  have hδ_tend : Tendsto (fun N => (PN N).deltaSeq n) atTop (𝓝 (P.deltaSeq n)) := htn1.sub htn
  exact ge_of_tendsto hδ_tend hev_ineq

set_option maxHeartbeats 600000 in
/-- **Theorem 6 (Order-Uniform and Simultaneous All-Order Discrete EPI, `thm:all-order`)**:
    Conditional on `H : InverseAdditiveHypotheses` (Tao 2010 Thm 1.11(ii) and Tao–Vu 2008 Cor 1.11),
    there exists an absolute constant `C > 0` such that for every discrete torsion-free abelian group `G`
    and every finite-entropy `P : GroupPMF G`:
    - **(a) Order-uniform threshold**: for every `ε ∈ (0, 1]`, `exp(C / ε) ≤ H(P) → ∀ n ≥ 1, δ_n(P) ≥ b_n - ε`;
      equivalently, `exp 2 ≤ H(P) → ∀ n ≥ 1, δ_n(P) ≥ b_n - C / log H(P)`.
    - **(b) Simultaneous all-order `O(1/n)` threshold**: for every `η ∈ (0, 1]`,
      `exp(C / η^2) ≤ H(P) → ∀ n ≥ 1, δ_n(P) ≥ b_n - η / n`;
      equivalently, `exp C ≤ H(P) → ∀ n ≥ 1, δ_n(P) ≥ b_n - √C / (n * √(log H(P)))`. -/
theorem all_order_discrete_epi_of_inverse_hypotheses (H : InverseAdditiveHypotheses) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] [Module.IsTorsionFree ℤ G]
        (P : GroupPMF G), P.HasFiniteEntropy →
        ((∀ ε : ℝ, 0 < ε → ε ≤ 1 → Real.exp (C / ε) ≤ P.entropy →
            ∀ n : ℕ, 1 ≤ n → bSeq n - ε ≤ P.deltaSeq n) ∧
         (Real.exp 2 ≤ P.entropy →
            ∀ n : ℕ, 1 ≤ n → bSeq n - C / Real.log P.entropy ≤ P.deltaSeq n)) ∧
        ((∀ η : ℝ, 0 < η → η ≤ 1 → Real.exp (C / η ^ 2) ≤ P.entropy →
            ∀ n : ℕ, 1 ≤ n → bSeq n - η / (n : ℝ) ≤ P.deltaSeq n) ∧
         (Real.exp C ≤ P.entropy →
            ∀ n : ℕ, 1 ≤ n → bSeq n - Real.sqrt C / ((n : ℝ) * Real.sqrt (Real.log P.entropy)) ≤ P.deltaSeq n)) := by
  obtain ⟨C_per, hC_per_pos, hper⟩ := approx_period_of_inverse_hypotheses H
  let C₀ : ℝ := 6 * C_per + 1
  have hC₀_pos : 0 < C₀ := by linarith
  let C : ℝ := 16 * C₀
  have hC_pos : 0 < C := by linarith
  -- Step 1: Part (a) for finitely supported `p : GroupPMF ℤ` with threshold `exp(C₀ / ε)` (actually `exp(6 C_per / ε) + 1 ≤ exp(C₀ / ε)`)!
  have hpart_a_int_fin : ∀ (p : GroupPMF ℤ), (∃ Sp : Finset ℤ, ∀ z ∉ Sp, p.pmf z = 0) →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → Real.exp (6 * C_per / ε) ≤ p.entropy →
      ∀ (n : ℕ), 1 ≤ n → bSeq n - ε ≤ p.deltaSeq n := by
    intro p ⟨Sp, hSp⟩ ε hε0 hε1 hEnt n hn
    have hp_ent : p.HasFiniteEntropy := summable_of_ne_finset_zero (s := Sp) fun z hz => by rw [hSp z hz]; simp [entTerm]
    by_cases hbig : bSeq n ≤ ε
    · have hδ_nn : 0 ≤ p.deltaSeq n := by
        unfold GroupPMF.deltaSeq
        have := entropy_conv_ge_left (p.convPow n) p (hasFiniteEntropy_convPow p hp_ent n) hp_ent
        rw [← GroupPMF.convPow] at this; linarith
      linarith
    · push Not at hbig
      by_cases hδ_big : bSeq n < p.deltaSeq n
      · linarith
      · push Not at hδ_big
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnb : (n : ℝ) * bSeq n ≤ 1 / 2 := by
          unfold bSeq
          have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
          have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
          rw [hsub] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
          have hEq : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
          linarith
        let δ : ℝ := (n : ℝ) * ε / 6
        have hδ0 : 0 < δ := by positivity
        have hδ4 : δ ≤ 1 / 4 := by dsimp only [δ]; nlinarith
        have hratio : C_per * (n : ℝ) / δ = 6 * C_per / ε := by
          dsimp only [δ]; field_simp [hn_pos.ne', hε0.ne']
        rw [← hratio] at hEnt
        obtain ⟨r, hr1, hθ⟩ := hper n hn δ hδ0 hδ4 p ⟨Sp, hSp⟩ hEnt hδ_big
        -- Apply Theorem 3(c) (`multi_shift_subgroup_transfer_finSupp` + `irwinHallDiffEntropy_diff_lt_two_div`)!
        haveI : NeZero r := ⟨by omega⟩
        have htr := multi_shift_subgroup_transfer_finSupp p ⟨Sp, hSp⟩ n hn r hr1
        have hih := irwinHallDiffEntropy_diff_lt_two_div n hn
        have hih_nn : 0 ≤ irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n := by
          have h1 := irwinHallDiffEntropy_ge_half_log (n + 1) (by omega)
          have h2 := irwinHallDiffEntropy_diff_antitone
          -- Even simpler: `d_n(diracZeroPMF) ≥ 0`!
          have hdirac : ∃ S : Finset ℤ, ∀ z ∉ S, diracZeroPMF.pmf z = 0 :=
            ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [diracZeroPMF, hz]⟩
          have hd := carryDiff_nonneg_finSupp n hn 1 diracZeroPMF hdirac
          unfold carryDiff at hd
          rw [carryJitterOverhead_diracZero_eq (n + 1) (by omega), carryJitterOverhead_diracZero_eq n hn] at hd
          exact hd
        have hmod_ge : ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy ≤
            ((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy := by
          have hqn_fin : ∃ Sq : Finset ℤ, ∀ z ∉ Sq, (p.convPow n).pmf z = 0 := by
            clear hn hn_pos hnb hEnt hδ_big hbig hper htr hih hih_nn hθ hratio hδ0 hδ4
            induction n with
            | zero => exact ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [GroupPMF.convPow, GroupPMF.dirac, hz]⟩
            | succ k ih =>
              rcases ih with ⟨Sk, hSk⟩
              refine ⟨Sk.biUnion fun a => Sp.image fun b => a + b, fun z hz => ?_⟩
              rw [GroupPMF.convPow, GroupPMF.conv_pmf_eq]
              rw [show (fun a : ℤ => (p.convPow k).pmf a * p.pmf (z - a)) = fun _ => 0 from funext fun a => by
                by_cases ha : a ∈ Sk
                · by_cases hb : z - a ∈ Sp
                  · exfalso; apply hz; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨z - a, hb, by ring⟩⟩
                  · rw [hSp _ hb, mul_zero]
                · rw [hSk a ha, zero_mul], tsum_zero]
          rcases hqn_fin with ⟨Sq, hSq⟩
          have hmap_conv : (p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r) =
              ((p.convPow n).map (Int.cast : ℤ → ZMod r)).conv (p.map (Int.cast : ℤ → ZMod r)) := by
            rw [GroupPMF.convPow]
            exact map_addHom_conv_finSupp (Int.castAddHom (ZMod r)) (p.convPow n) p Sq hSq Sp hSp
          rw [hmap_conv]
          exact entropy_conv_ge_left _ _ (hasSum_fintype _).summable (hasSum_fintype _).summable
        have hθ_nn : 0 ≤ multiShiftTV n (p.convPow (n + 1)) r := multiShiftTV_nonneg n (p.convPow (n + 1)) r
        have hmul_le : multiShiftTV n (p.convPow (n + 1)) r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) ≤ ε := by
          calc multiShiftTV n (p.convPow (n + 1)) r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n)
              ≤ (3 * δ) * (2 / (n : ℝ)) := mul_le_mul hθ hih.le hih_nn (by linarith)
            _ = ε := by dsimp only [δ]; field_simp [hn_pos.ne']; ring
        unfold GroupPMF.deltaSeq; linarith
  -- Step 4: Assemble Part (a) and Part (b) (via Lemma 3 `block_grouping_all_order`) with constant `C = 16 * C₀`!
  refine ⟨C, hC_pos, fun {G} _ _ _ P hP => ?_⟩
  have hpart_a : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Real.exp (C / ε) ≤ P.entropy →
      ∀ n : ℕ, 1 ≤ n → bSeq n - ε ≤ P.deltaSeq n := fun ε hε0 hε1 hEnt n hn => by
    have hle : Real.exp (C₀ / ε) ≤ P.entropy :=
      le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hε0.le)) hEnt
    exact all_order_part_a_G C_per hpart_a_int_fin P hP ε hε0 hε1 hle n hn
  have hpart_a_inv : Real.exp 2 ≤ P.entropy →
      ∀ n : ℕ, 1 ≤ n → bSeq n - C / Real.log P.entropy ≤ P.deltaSeq n := fun hEnt n hn => by
    have hP_pos : 0 < P.entropy := lt_of_lt_of_le (Real.exp_pos 2) hEnt
    have hlog_ge2 : 2 ≤ Real.log P.entropy := by
      have := Real.log_le_log (Real.exp_pos 2) hEnt; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log P.entropy := by linarith
    by_cases h1 : C / Real.log P.entropy ≤ 1
    · refine hpart_a (C / Real.log P.entropy) (div_pos hC_pos hlog_pos) h1 ?_ n hn
      have hrew : C / (C / Real.log P.entropy) = Real.log P.entropy := by field_simp [hC_pos.ne', hlog_pos.ne']
      rw [hrew, Real.exp_log hP_pos]
    · push Not at h1
      have hδ_nn : 0 ≤ P.deltaSeq n := by
        unfold GroupPMF.deltaSeq
        have := entropy_conv_ge_left (P.convPow n) P (hasFiniteEntropy_convPow P hP n) hP
        rw [← GroupPMF.convPow] at this; linarith
      have hb_le : bSeq n ≤ 1 / 2 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnb : (n : ℝ) * bSeq n ≤ 1 / 2 := by
          unfold bSeq
          have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
          have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
          rw [hsub] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
          have hEq : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
          linarith
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hb_nn : 0 ≤ bSeq n := by unfold bSeq; exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hn_pos).mpr (by linarith)))
        nlinarith
      linarith
  have hpart_b : ∀ η : ℝ, 0 < η → η ≤ 1 → Real.exp (C / η ^ 2) ≤ P.entropy →
      ∀ n : ℕ, 1 ≤ n → bSeq n - η / (n : ℝ) ≤ P.deltaSeq n := fun η hη0 hη1 hEnt => by
    let J₀ : ℕ := Nat.ceil (2 / η)
    have hJ₀_ge : 2 / η ≤ (J₀ : ℝ) := Nat.le_ceil (2 / η)
    have hJ₀2 : 2 ≤ J₀ := by
      have : (2 : ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
      exact_mod_cast le_trans this hJ₀_ge
    have hJ₀_le : (J₀ : ℝ) ≤ 3 / η := by
      have h1 : (J₀ : ℝ) < 2 / η + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr hη1
      have h3 : 2 / η + 1 / η = 3 / η := by ring
      linarith
    have hJ₀_pos : (0 : ℝ) < (J₀ : ℝ) := by exact_mod_cast (by omega : 0 < J₀)
    let e : ℝ := η / (4 * (J₀ : ℝ))
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := by
      have hJ₀1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ J₀)
      dsimp only [e]; rw [div_le_one (by positivity)]; nlinarith
    have hblock : ∀ s : ℕ, 1 ≤ s → ∀ j : ℕ, 1 ≤ j → j ≤ 2 * J₀ →
        (P.convPow s).deltaSeq j ≥ bSeq j - e := by
      intro s hs j hj _
      have hPs_ent : (P.convPow s).HasFiniteEntropy := hasFiniteEntropy_convPow P hP s
      have hPs_ge : P.entropy ≤ (P.convPow s).entropy := by
        clear hPs_ent
        induction s, hs using Nat.le_induction with
        | base => rw [convPow_one]
        | succ k hk ih =>
          rw [GroupPMF.convPow]
          exact le_trans ih (entropy_conv_ge_left (P.convPow k) P (hasFiniteEntropy_convPow P hP k) hP)
      have hC₀_e : C₀ / e ≤ C / η ^ 2 := by
        dsimp only [e, C]
        have h1 : C₀ / (η / (4 * (J₀ : ℝ))) = 4 * (J₀ : ℝ) * C₀ / η := by field_simp [hη0.ne', hJ₀_pos.ne']
        rw [h1, div_le_div_iff₀ hη0 (sq_pos_of_pos hη0)]
        have h2 : (J₀ : ℝ) * η ≤ 3 := (le_div_iff₀ hη0).mp hJ₀_le
        have h3 : 4 * (J₀ : ℝ) * C₀ * η ^ 2 ≤ 12 * C₀ * η := by
          have hrew : 4 * (J₀ : ℝ) * C₀ * η ^ 2 = (4 * C₀ * η) * ((J₀ : ℝ) * η) := by ring
          rw [hrew]
          have h4 : 0 ≤ 4 * C₀ * η := by positivity
          calc (4 * C₀ * η) * ((J₀ : ℝ) * η) ≤ (4 * C₀ * η) * 3 := mul_le_mul_of_nonneg_left h2 h4
            _ = 12 * C₀ * η := by ring
        nlinarith [hC₀_pos, hη0]
      have hEnt_s : Real.exp (C₀ / e) ≤ (P.convPow s).entropy :=
        le_trans (Real.exp_le_exp.mpr hC₀_e) (le_trans hEnt hPs_ge)
      exact all_order_part_a_G C_per hpart_a_int_fin (P.convPow s) hPs_ent e he0 he1 hEnt_s j hj
    have hall := block_grouping_all_order P hP J₀ hJ₀2 e he0 hblock
    intro n hn
    have h1 := hall n hn
    have hterm : 1 / ((J₀ : ℝ) + 1) + 2 * (J₀ : ℝ) * e ≤ η := by
      have ha : 1 / ((J₀ : ℝ) + 1) ≤ η / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ hη0).mp hJ₀_ge
        linarith
      have hb : 2 * (J₀ : ℝ) * e = η / 2 := by dsimp only [e]; field_simp [hJ₀_pos.ne']; ring
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv : (1 / (n : ℝ)) * (1 / ((J₀ : ℝ) + 1) + 2 * (J₀ : ℝ) * e) ≤ η / (n : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hterm hn_pos.le
    linarith
  have hpart_b_inv : Real.exp C ≤ P.entropy →
      ∀ n : ℕ, 1 ≤ n → bSeq n - Real.sqrt C / ((n : ℝ) * Real.sqrt (Real.log P.entropy)) ≤ P.deltaSeq n := fun hEnt n hn => by
    have hP_pos : 0 < P.entropy := lt_of_lt_of_le (Real.exp_pos C) hEnt
    have hlog_ge : C ≤ Real.log P.entropy := by
      have := Real.log_le_log (Real.exp_pos C) hEnt; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log P.entropy := by linarith
    let η : ℝ := Real.sqrt C / Real.sqrt (Real.log P.entropy)
    have hη0 : 0 < η := div_pos (Real.sqrt_pos.mpr hC_pos) (Real.sqrt_pos.mpr hlog_pos)
    have hη1 : η ≤ 1 := by
      dsimp only [η]; rw [div_le_one (Real.sqrt_pos.mpr hlog_pos)]
      exact Real.sqrt_le_sqrt hlog_ge
    have hη_sq : C / η ^ 2 = Real.log P.entropy := by
      dsimp only [η]; rw [div_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt hlog_pos.le]
      field_simp [hC_pos.ne', hlog_pos.ne']
    have hres := hpart_b η hη0 hη1 (by rw [hη_sq, Real.exp_log hP_pos]) n hn
    have hrew : η / (n : ℝ) = Real.sqrt C / ((n : ℝ) * Real.sqrt (Real.log P.entropy)) := by
      dsimp only [η]; ring
    rwa [hrew] at hres
  exact ⟨⟨hpart_a, hpart_a_inv⟩, ⟨hpart_b, hpart_b_inv⟩⟩

end TheoremsFiveAndSix

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
