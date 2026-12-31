import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Ell2Exact
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 5, Part 3 (`thm:ell2-and-entropic`): Entropic BL Branch and Exact `(2, 4)` Crossover

Formalizes Theorem 5(3) of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
1. Discrete entropic Brascamp–Lieb inequality (via `bl_max_tight_or_single` and Shannon
   conditional-mutual-information submodularity):
   `∑_i w_i * H(X | X mod K_i) ≤ H(X)` for any finite distribution `X` and BL-feasible `(K_i, w_i)`.
2. Convexity / Jensen chain for `g(u) = u * log_2(M * u / ℓ)` giving the finite-`s` FRS
   list-recoverability bound (eq. (18)).
3. Unique entropic radius `ρ_ent(R, ℓ, a) ∈ (0, 1 - ℓ/M)` and asymptotic bound
   `ρ*(R, ℓ, a) ≥ ρ_ent(R, ℓ, a) > 0` for all `0 < R < (a - 1) / a`.
4. Exact `(2, 4)` crossover at `(R, ρ) = (1/4, 1/2)`, strict dominance
   `ρ_ent(R, 2, 4) > 7/8 - 3/2 * R` on `(1/4, 3/4)`, and full-range envelope (eq. (19)).
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module Real

/-! ### 1. Discrete Shannon Entropy and Submodularity Splitting -/

section DiscreteEntropy

/-- Natural-log Shannon entropy `H(μ) = - ∑ a ∈ S, μ a * log (μ a)` of a finite distribution. -/
def natEnt {α : Type*} (μ : α → ℝ) (S : Finset α) : ℝ :=
  - ∑ a ∈ S, μ a * Real.log (μ a)

/-- Pushforward of weights `μ` on `S` along `f : α → β`. -/
def pushWeight {α β : Type*} [DecidableEq β] (S : Finset α) (μ : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ S.filter (fun a => f a = b), μ a

/-- Conditional entropy `H(X | f(X)) = H(X) - H(f(X))` in nats. -/
def condNatEnt {α β : Type*} [DecidableEq β] (μ : α → ℝ) (S : Finset α) (f : α → β) : ℝ :=
  natEnt μ S - natEnt (pushWeight S μ f) (S.image f)

lemma pushWeight_nonneg {α β : Type*} [DecidableEq β] {S : Finset α} {μ : α → ℝ}
    (hμ : ∀ a ∈ S, 0 ≤ μ a) (f : α → β) (b : β) :
    0 ≤ pushWeight S μ f b :=
  Finset.sum_nonneg fun a ha => hμ a (Finset.mem_filter.mp ha).1

lemma sum_pushWeight {α β : Type*} [DecidableEq β] (S : Finset α) (μ : α → ℝ) (f : α → β) :
    ∑ b ∈ S.image f, pushWeight S μ f b = ∑ a ∈ S, μ a := by
  unfold pushWeight
  exact Finset.sum_fiberwise_of_maps_to (fun _ ha => Finset.mem_image_of_mem f ha) μ

/-- Elementary Gibbs inequality: for `p_i ≥ 0`, `q_i ≥ 0` with `p_i > 0 → q_i > 0`,
`∑ p_i * log (p_i / q_i) ≥ ∑ p_i - ∑ q_i` (written in the form `∑ p_i * log (q_i / p_i) ≤ ∑ q_i - ∑ p_i`). -/
lemma sum_mul_log_div_le {ι : Type*} (I : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, 0 ≤ q i)
    (hsupp : ∀ i ∈ I, 0 < p i → 0 < q i) :
    ∑ i ∈ I, p i * Real.log (q i / p i) ≤ ∑ i ∈ I, q i - ∑ i ∈ I, p i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hp0 : p i = 0
  · rw [hp0, zero_mul, sub_zero]; exact hq i hi
  · have hpi : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hp0)
    have hqi : 0 < q i := hsupp i hi hpi
    have hdiv_pos : 0 < q i / p i := div_pos hqi hpi
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpi)
    have heq : p i * (q i / p i - 1) = q i - p i := by field_simp [ne_of_gt hpi]
    linarith

/-- Conditional entropy is nonnegative: `0 ≤ condNatEnt μ S f`. -/
lemma condNatEnt_nonneg {α β : Type*} [DecidableEq β] {S : Finset α} {μ : α → ℝ}
    (hμ : ∀ a ∈ S, 0 ≤ μ a) (f : α → β) :
    0 ≤ condNatEnt μ S f := by
  unfold condNatEnt natEnt
  -- Show ∑ a ∈ S, μ a * log (μ a) ≤ ∑ b ∈ S.image f, (pushWeight b) * log (pushWeight b)
  suffices h : ∑ a ∈ S, μ a * Real.log (μ a) ≤
      ∑ b ∈ S.image f, pushWeight S μ f b * Real.log (pushWeight S μ f b) by linarith
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
    (fun _ ha => Finset.mem_image_of_mem f ha)]
  refine Finset.sum_le_sum fun b _ => ?_
  let Fb := S.filter (fun a => f a = b)
  have hPb : pushWeight S μ f b = ∑ a ∈ Fb, μ a := rfl
  rw [hPb, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases ha0 : μ a = 0
  · rw [ha0, zero_mul, zero_mul]
  · have ha_pos : 0 < μ a := lt_of_le_of_ne (hμ a (Finset.mem_filter.mp ha).1) (Ne.symm ha0)
    have hle : μ a ≤ ∑ x ∈ Fb, μ x :=
      Finset.single_le_sum (fun x hx => hμ x (Finset.mem_filter.mp hx).1) ha
    exact mul_le_mul_of_nonneg_left (Real.log_le_log ha_pos hle) (le_of_lt ha_pos)

/-- If `f` is injective on `S`, then `condNatEnt μ S f = 0`. -/
lemma condNatEnt_eq_zero_of_injOn {α β : Type*} [DecidableEq β] {S : Finset α} {μ : α → ℝ}
    {f : α → β} (hinj : Set.InjOn f (S : Set α)) :
    condNatEnt μ S f = 0 := by
  unfold condNatEnt natEnt
  have hpush : ∀ a ∈ S, pushWeight S μ f (f a) = μ a := by
    intro a ha
    unfold pushWeight
    have hfilt : S.filter (fun x => f x = f a) = {a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hfx⟩ => hinj hx ha hfx, fun h => by subst h; exact ⟨ha, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]
  have hsum : ∑ b ∈ S.image f, pushWeight S μ f b * Real.log (pushWeight S μ f b) =
      ∑ a ∈ S, μ a * Real.log (μ a) := by
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    exact Finset.sum_congr rfl fun a ha => by rw [hpush a ha]
  linarith

/-- For any probability distribution `μ` on `S`, `condNatEnt μ S f ≤ natEnt μ S`. -/
lemma condNatEnt_le_natEnt {α β : Type*} [DecidableEq β] {S : Finset α} {μ : α → ℝ}
    (hμ : ∀ a ∈ S, 0 ≤ μ a) (hsum1 : ∑ a ∈ S, μ a = 1) (f : α → β) :
    condNatEnt μ S f ≤ natEnt μ S := by
  unfold condNatEnt
  suffices h : 0 ≤ natEnt (pushWeight S μ f) (S.image f) by linarith
  unfold natEnt
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun b hb => ?_
  have hb_nn : 0 ≤ pushWeight S μ f b := pushWeight_nonneg hμ f b
  have hb_le1 : pushWeight S μ f b ≤ 1 := by
    calc pushWeight S μ f b ≤ ∑ c ∈ S.image f, pushWeight S μ f c :=
          Finset.single_le_sum (fun c _ => pushWeight_nonneg hμ f c) hb
      _ = ∑ a ∈ S, μ a := sum_pushWeight S μ f
      _ = 1 := hsum1
  by_cases hb0 : pushWeight S μ f b = 0
  · rw [hb0, zero_mul]
  · have hb_pos : 0 < pushWeight S μ f b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    exact mul_nonpos_of_nonneg_of_nonpos hb_nn (Real.log_nonpos (le_of_lt hb_pos) hb_le1)

/-- Scaling identity: for a positive scalar `c > 0`, `natEnt (fun a => μ a / c) S = (natEnt μ S + (∑ μ) * log c) / c`. -/
lemma natEnt_div_const {α : Type*} (S : Finset α) (μ : α → ℝ) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    c * natEnt (fun a => μ a / c) S = natEnt μ S + (∑ a ∈ S, μ a) * Real.log c := by
  unfold natEnt
  rw [mul_neg, Finset.mul_sum]
  have hterm : ∀ a ∈ S, c * (μ a / c * Real.log (μ a / c)) =
      μ a * Real.log (μ a) - μ a * Real.log c := by
    intro a ha
    by_cases ha0 : μ a = 0
    · simp [ha0]
    · have hapos : 0 < μ a := lt_of_le_of_ne (hμ a ha) (Ne.symm ha0)
      rw [Real.log_div (ne_of_gt hapos) (ne_of_gt hc)]
      field_simp [ne_of_gt hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Conditional entropy scaling: `c * condNatEnt (fun a => μ a / c) S f = condNatEnt μ S f`. -/
lemma condNatEnt_div_const {α β : Type*} [DecidableEq β] (S : Finset α) (μ : α → ℝ) (f : α → β)
    {c : ℝ} (hc : 0 < c) (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    c * condNatEnt (fun a => μ a / c) S f = condNatEnt μ S f := by
  unfold condNatEnt
  rw [mul_sub, natEnt_div_const S μ hc hμ]
  have hpush_div : pushWeight S (fun a => μ a / c) f = fun b => pushWeight S μ f b / c := by
    ext b; unfold pushWeight; rw [← Finset.sum_div]
  rw [hpush_div, natEnt_div_const (S.image f) (pushWeight S μ f) hc (fun b _ => pushWeight_nonneg hμ f b)]
  rw [sum_pushWeight S μ f]
  ring

/-- Exact chain rule for `natEnt`:
`natEnt μ S = ∑ x ∈ S.image h, pushWeight S μ h x * natEnt (cond μ_x) (S_x) + natEnt (pushWeight S μ h) (S.image h)`. -/
lemma natEnt_chain_rule {α δ : Type*} [DecidableEq δ] (S : Finset α) (μ : α → ℝ)
    (hμ : ∀ a ∈ S, 0 ≤ μ a) (h : α → δ) :
    natEnt μ S =
      (∑ x ∈ S.image h, pushWeight S μ h x *
        natEnt (fun a => μ a / pushWeight S μ h x) (S.filter fun a => h a = x)) +
      natEnt (pushWeight S μ h) (S.image h) := by
  have hterm : ∀ x ∈ S.image h,
      pushWeight S μ h x *
        natEnt (fun a => μ a / pushWeight S μ h x) (S.filter fun a => h a = x) =
      natEnt μ (S.filter fun a => h a = x) + pushWeight S μ h x * Real.log (pushWeight S μ h x) := by
    intro x _
    by_cases hx0 : pushWeight S μ h x = 0
    · rw [hx0, zero_mul, zero_mul, add_zero]
      have hall0 : ∀ a ∈ S.filter (fun a => h a = x), μ a = 0 := by
        intro a ha
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hμ y (Finset.mem_filter.mp hy).1)).mp hx0 a ha
      unfold natEnt; rw [Finset.sum_eq_zero (fun a ha => by rw [hall0 a ha, zero_mul]), neg_zero]
    · have hxpos : 0 < pushWeight S μ h x := lt_of_le_of_ne (pushWeight_nonneg hμ h x) (Ne.symm hx0)
      exact natEnt_div_const _ μ hxpos (fun a ha => hμ a (Finset.mem_filter.mp ha).1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  unfold natEnt
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image h) (g := h)
    (f := fun a => μ a * Real.log (μ a)) (fun _ ha => Finset.mem_image_of_mem h ha)
  rw [← hfib, ← Finset.sum_neg_distrib]
  ring

/-- **Core Entropic Splitting Inequality (Submodularity / Conditional Data Processing)**:
Given `h : α → δ`, `f : α → β`, `g : δ → γ`, `π : β → γ` with `π ∘ f = g ∘ h`,
`condNatEnt μ S f ≤ ∑ x ∈ S.image h, p(x) * condNatEnt μ_x S_x f + condNatEnt p (S.image h) g`. -/
lemma condNatEnt_splitting {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (S : Finset α) (μ : α → ℝ) (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (h : α → δ) (f : α → β) (g : δ → γ) (proj : β → γ)
    (hcomm : ∀ a ∈ S, proj (f a) = g (h a)) :
    condNatEnt μ S f ≤
      (∑ x ∈ S.image h, pushWeight S μ h x *
        condNatEnt (fun a => μ a / pushWeight S μ h x) (S.filter fun a => h a = x) f) +
      condNatEnt (pushWeight S μ h) (S.image h) g := by
  classical
  -- Step 1: Simplify the first RHS term to `natEnt μ S - natEnt (pushWeight (h, f)) (S.image (h, f))`
  let hf : α → δ × β := fun a => (h a, f a)
  have hrhs1 : (∑ x ∈ S.image h, pushWeight S μ h x *
        condNatEnt (fun a => μ a / pushWeight S μ h x) (S.filter fun a => h a = x) f) =
      condNatEnt μ S hf := by
    have hterm : ∀ x ∈ S.image h,
        pushWeight S μ h x *
          condNatEnt (fun a => μ a / pushWeight S μ h x) (S.filter fun a => h a = x) f =
        condNatEnt μ (S.filter fun a => h a = x) f := by
      intro x _
      by_cases hx0 : pushWeight S μ h x = 0
      · rw [hx0, zero_mul]
        have hall0 : ∀ a ∈ S.filter (fun a => h a = x), μ a = 0 := fun a ha =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hμ y (Finset.mem_filter.mp hy).1)).mp hx0 a ha
        unfold condNatEnt natEnt pushWeight
        rw [Finset.sum_eq_zero (fun a ha => by rw [hall0 a ha, zero_mul]),
            Finset.sum_eq_zero (fun b _ => by
              rw [Finset.sum_eq_zero (fun a ha => hall0 a (Finset.mem_filter.mp ha).1), zero_mul])]
        ring
      · have hxpos : 0 < pushWeight S μ h x := lt_of_le_of_ne (pushWeight_nonneg hμ h x) (Ne.symm hx0)
        exact condNatEnt_div_const _ μ f hxpos (fun a ha => hμ a (Finset.mem_filter.mp ha).1)
    rw [Finset.sum_congr rfl hterm]
    unfold condNatEnt natEnt
    simp_rw [sub_eq_add_neg, neg_neg, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image h) (g := h)
      (fun _ ha => Finset.mem_image_of_mem h ha)]
    congr 1
    -- Show ∑ x ∈ S.image h, ∑ y ∈ S_x.image f, p(x, y) * log p(x, y) = ∑ (x, y) ∈ S.image hf, p(x, y) * log p(x, y)
    have hbi : S.image hf = (S.image h).biUnion (fun x => ((S.filter fun a => h a = x).image f).map
        ⟨fun y => (x, y), fun _ _ h' => (Prod.mk.inj h').2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
        hf, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        subst h1; subst h2
        exact ⟨h a, ⟨a, ha, rfl⟩, f a, ⟨a, ⟨ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨x', _, y', ⟨a, ⟨ha, rfl⟩, rfl⟩, h⟩
        cases h
        exact ⟨a, ha, rfl, rfl⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpeq : pushWeight (S.filter fun a => h a = x) μ f y = pushWeight S μ hf (x, y) := by
        unfold pushWeight
        congr 1; ext a; simp [hf, and_assoc]
      rw [hpeq]; rfl
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [hrhs1]
  -- Step 2: Now goal is `condNatEnt μ S f ≤ condNatEnt μ S hf + condNatEnt (pushWeight S μ h) (S.image h) g`
  -- Let pH := pushWeight S μ h, pF := pushWeight S μ f, pHF := pushWeight S μ hf, pG := pushWeight (S.image h) pH g
  let pH := pushWeight S μ h
  let pF := pushWeight S μ f
  let pHF := pushWeight S μ hf
  let pG := pushWeight (S.image h) pH g
  have hpG_eq_f : ∀ c : γ, pG c = pushWeight (S.image f) pF proj c := by
    intro c
    have h1 : pG c = ∑ a ∈ S.filter (fun a => g (h a) = c), μ a := by
      unfold pG pH pushWeight
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨x, ⟨_, hgx⟩, ha, hax⟩ => ⟨ha, hax.symm ▸ hgx⟩,
               fun ⟨ha, hga⟩ => ⟨h a, ⟨⟨a, ha, rfl⟩, hga⟩, ha, rfl⟩⟩
      · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    have h2 : pushWeight (S.image f) pF proj c = ∑ a ∈ S.filter (fun a => proj (f a) = c), μ a := by
      unfold pF pushWeight
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨y, ⟨_, hπy⟩, ha, hay⟩ => ⟨ha, hay.symm ▸ hπy⟩,
               fun ⟨ha, hπa⟩ => ⟨f a, ⟨⟨a, ha, rfl⟩, hπa⟩, ha, rfl⟩⟩
      · intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    rw [h1, h2]
    congr 1; ext a; simp only [Finset.mem_filter]
    exact ⟨fun ⟨ha, hga⟩ => ⟨ha, (hcomm a ha).trans hga⟩, fun ⟨ha, hπa⟩ => ⟨ha, (hcomm a ha).symm.trans hπa⟩⟩
  -- Apply Gibbs' inequality to I := S.image hf, p(x, y) := pHF (x, y), q(x, y) := pH x * pF y / pG (g x)
  let q : δ × β → ℝ := fun z => if pG (g z.1) = 0 then 0 else pH z.1 * pF z.2 / pG (g z.1)
  have hpHF_nn : ∀ z ∈ S.image hf, 0 ≤ pHF z := fun z _ => pushWeight_nonneg hμ hf z
  have hq_nn : ∀ z ∈ S.image hf, 0 ≤ q z := fun z _ => by
    dsimp only [q]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (pushWeight_nonneg hμ h z.1) (pushWeight_nonneg hμ f z.2))
        (pushWeight_nonneg (fun x _ => pushWeight_nonneg hμ h x) g (g z.1))
  have hsupp : ∀ z ∈ S.image hf, 0 < pHF z → 0 < q z := by
    intro ⟨x, y⟩ hz hpos
    have hx_le : pHF (x, y) ≤ pH x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
        simp only [Finset.mem_filter, hf, Prod.mk.injEq] at ha ⊢; exact ⟨ha.1, ha.2.1⟩)
        (fun a ha _ => hμ a (Finset.mem_filter.mp ha).1)
    have hy_le : pHF (x, y) ≤ pF y :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
        simp only [Finset.mem_filter, hf, Prod.mk.injEq] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
        (fun a ha _ => hμ a (Finset.mem_filter.mp ha).1)
    have hx_mem : x ∈ S.image h := by
      rcases Finset.mem_image.mp hz with ⟨a, ha, hxy⟩
      exact (Prod.mk.inj hxy).1 ▸ Finset.mem_image_of_mem h ha
    have hg_le : pH x ≤ pG (g x) :=
      Finset.single_le_sum (fun x' _ => pushWeight_nonneg hμ h x') (Finset.mem_filter.mpr ⟨hx_mem, rfl⟩)
    have hg_pos : 0 < pG (g x) := lt_of_lt_of_le (lt_of_lt_of_le hpos hx_le) hg_le
    dsimp only [q]; rw [if_neg (ne_of_gt hg_pos)]
    exact div_pos (mul_pos (lt_of_lt_of_le hpos hx_le) (lt_of_lt_of_le hpos hy_le)) hg_pos
  have hgibbs := sum_mul_log_div_le (S.image hf) pHF q hpHF_nn hq_nn hsupp
  -- Show ∑ z ∈ S.image hf, q z ≤ ∑ z ∈ S.image hf, pHF z = ∑ a ∈ S, μ a
  have hsum_q_le : ∑ z ∈ S.image hf, q z ≤ ∑ z ∈ S.image hf, pHF z := by
    have hsub : S.image hf ⊆ ((S.image h).image g).biUnion (fun c =>
        ((S.image h).filter fun x => g x = c) ×ˢ ((S.image f).filter fun y => proj y = c)) := by
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_image.mp hxy with ⟨a, ha, heq⟩
      have hx : h a = x := (Prod.mk.inj heq).1
      have hy : f a = y := (Prod.mk.inj heq).2
      refine Finset.mem_biUnion.mpr ⟨g x, Finset.mem_image_of_mem g (hx ▸ Finset.mem_image_of_mem h ha), ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx ▸ Finset.mem_image_of_mem h ha, rfl⟩,
        Finset.mem_filter.mpr ⟨hy ▸ Finset.mem_image_of_mem f ha, by rw [← hx, ← hy, hcomm a ha]⟩⟩
    have hle1 : ∑ z ∈ S.image hf, q z ≤
        ∑ z ∈ ((S.image h).image g).biUnion (fun c =>
          ((S.image h).filter fun x => g x = c) ×ˢ ((S.image f).filter fun y => proj y = c)), q z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by
        dsimp only [q]; split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (pushWeight_nonneg hμ h z.1) (pushWeight_nonneg hμ f z.2))
            (pushWeight_nonneg (fun x _ => pushWeight_nonneg hμ h x) g (g z.1)))
    rw [Finset.sum_biUnion] at hle1
    · have hblock : ∀ c ∈ (S.image h).image g,
          ∑ z ∈ ((S.image h).filter fun x => g x = c) ×ˢ ((S.image f).filter fun y => proj y = c), q z = pG c := by
        intro c _
        rw [Finset.sum_product]
        have hinner : ∀ x ∈ (S.image h).filter (fun x => g x = c),
            ∑ y ∈ (S.image f).filter (fun y => proj y = c), q (x, y) =
            if pG c = 0 then 0 else pH x := by
          intro x hx
          have hgx : g x = c := (Finset.mem_filter.mp hx).2
          by_cases hc0 : pG c = 0
          · rw [if_pos hc0]; apply Finset.sum_eq_zero; intro y _; simp [q, hgx, hc0]
          · rw [if_neg hc0]
            have h1 : ∀ y ∈ (S.image f).filter (fun y => proj y = c),
                q (x, y) = pH x * pF y / pG c := fun y _ => by simp [q, hgx, hc0]
            rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Finset.mul_sum]
            have hsumF : ∑ y ∈ (S.image f).filter (fun y => proj y = c), pF y = pG c := (hpG_eq_f c).symm
            rw [hsumF, mul_div_cancel_right₀ _ hc0]
        rw [Finset.sum_congr rfl hinner]
        by_cases hc0 : pG c = 0
        · simp [hc0]
        · rw [Finset.sum_congr rfl (fun _ _ => if_neg hc0)]; rfl
      rw [Finset.sum_congr rfl hblock] at hle1
      have hsumG : ∑ c ∈ (S.image h).image g, pG c = ∑ a ∈ S, μ a := by
        rw [sum_pushWeight (S.image h) pH g, sum_pushWeight S μ h]
      rw [hsumG, ← sum_pushWeight S μ hf] at hle1
      exact hle1
    · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hz1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp hz2).1).2)
  -- Expand log (q z / pHF z) = log (pH z.1) + log (pF z.2) - log (pG (g z.1)) - log (pHF z)
  have hexpand : ∑ z ∈ S.image hf, pHF z * Real.log (q z / pHF z) =
      (∑ x ∈ S.image h, pH x * Real.log (pH x)) +
      (∑ y ∈ S.image f, pF y * Real.log (pF y)) -
      (∑ c ∈ (S.image h).image g, pG c * Real.log (pG c)) -
      (∑ z ∈ S.image hf, pHF z * Real.log (pHF z)) := by
    have hsplit : ∀ z ∈ S.image hf, pHF z * Real.log (q z / pHF z) =
        pHF z * Real.log (pH z.1) + pHF z * Real.log (pF z.2) -
        pHF z * Real.log (pG (g z.1)) - pHF z * Real.log (pHF z) := by
      intro ⟨x, y⟩ hz
      by_cases h0 : pHF (x, y) = 0
      · simp [h0]
      · have hpos : 0 < pHF (x, y) := lt_of_le_of_ne (hpHF_nn _ hz) (Ne.symm h0)
        have hqpos : 0 < q (x, y) := hsupp _ hz hpos
        have hx_le : pHF (x, y) ≤ pH x :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
            simp only [Finset.mem_filter, hf, Prod.mk.injEq] at ha ⊢; exact ⟨ha.1, ha.2.1⟩)
            (fun a ha _ => hμ a (Finset.mem_filter.mp ha).1)
        have hy_le : pHF (x, y) ≤ pF y :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
            simp only [Finset.mem_filter, hf, Prod.mk.injEq] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
            (fun a ha _ => hμ a (Finset.mem_filter.mp ha).1)
        have hx_mem : x ∈ S.image h := by
          rcases Finset.mem_image.mp hz with ⟨a, ha, hxy⟩
          exact (Prod.mk.inj hxy).1 ▸ Finset.mem_image_of_mem h ha
        have hg_le : pH x ≤ pG (g x) :=
          Finset.single_le_sum (fun x' _ => pushWeight_nonneg hμ h x') (Finset.mem_filter.mpr ⟨hx_mem, rfl⟩)
        have hxpos : 0 < pH x := lt_of_lt_of_le hpos hx_le
        have hypos : 0 < pF y := lt_of_lt_of_le hpos hy_le
        have hgpos : 0 < pG (g x) := lt_of_lt_of_le hxpos hg_le
        dsimp only [q]
        rw [if_neg (ne_of_gt hgpos),
            Real.log_div (ne_of_gt (div_pos (mul_pos hxpos hypos) hgpos)) (ne_of_gt hpos),
            Real.log_div (ne_of_gt (mul_pos hxpos hypos)) (ne_of_gt hgpos),
            Real.log_mul (ne_of_gt hxpos) (ne_of_gt hypos)]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- Marginalize each of the first three sums!
    have hmH : ∑ z ∈ S.image hf, pHF z * Real.log (pH z.1) = ∑ x ∈ S.image h, pH x * Real.log (pH x) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S.image hf) (t := S.image h) (g := Prod.fst)
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩; exact Finset.mem_image_of_mem h ha)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), ← Finset.sum_mul]
      congr 1
      -- ∑ z ∈ (S.image hf).filter (z.1 = x), pHF z = pH x
      unfold pHF pH pushWeight
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, hf]
        exact ⟨fun ⟨z, ⟨_, hzx⟩, ha, haz⟩ => ⟨ha, by rw [← hzx, ← haz]⟩,
               fun ⟨ha, hax⟩ => ⟨(h a, f a), ⟨⟨a, ha, rfl⟩, hax⟩, ha, rfl⟩⟩
      · intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    have hmF : ∑ z ∈ S.image hf, pHF z * Real.log (pF z.2) = ∑ y ∈ S.image f, pF y * Real.log (pF y) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S.image hf) (t := S.image f) (g := Prod.snd)
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩; exact Finset.mem_image_of_mem f ha)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), ← Finset.sum_mul]
      congr 1
      unfold pHF pF pushWeight
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, hf]
        exact ⟨fun ⟨z, ⟨_, hzy⟩, ha, haz⟩ => ⟨ha, by rw [← hzy, ← haz]⟩,
               fun ⟨ha, hay⟩ => ⟨(h a, f a), ⟨⟨a, ha, rfl⟩, hay⟩, ha, rfl⟩⟩
      · intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    have hmG : ∑ z ∈ S.image hf, pHF z * Real.log (pG (g z.1)) =
        ∑ c ∈ (S.image h).image g, pG c * Real.log (pG c) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S.image hf) (t := (S.image h).image g)
        (g := fun z => g z.1)
        (fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          exact Finset.mem_image_of_mem g (Finset.mem_image_of_mem h ha))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), ← Finset.sum_mul]
      congr 1
      unfold pHF pG pH pushWeight
      rw [← Finset.sum_biUnion, ← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, hf]
        exact ⟨fun ⟨z, ⟨_, hgz⟩, ha, haz⟩ => ⟨h a, ⟨⟨a, ha, rfl⟩, by rw [← hgz, ← haz]⟩, ha, rfl⟩,
               fun ⟨x, ⟨_, hgx⟩, ha, hax⟩ => ⟨(h a, f a), ⟨⟨a, ha, rfl⟩, hax.symm ▸ hgx⟩, ha, rfl⟩⟩
      · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
      · intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    rw [hmH, hmF, hmG]
  unfold condNatEnt natEnt
  change -∑ a ∈ S, μ a * Real.log (μ a) - -∑ y ∈ S.image f, pF y * Real.log (pF y) ≤
    (-∑ a ∈ S, μ a * Real.log (μ a) - -∑ z ∈ S.image hf, pHF z * Real.log (pHF z)) +
    (-∑ x ∈ S.image h, pH x * Real.log (pH x) - -∑ c ∈ (S.image h).image g, pG c * Real.log (pG c))
  linarith

end DiscreteEntropy

/-! ### 2. Discrete Entropic Brascamp–Lieb Inequality -/

section DiscreteEntropicBL

open Classical

/-- **Discrete Entropic Brascamp–Lieb Inequality** (Brakensiek–Chen–Dhar–Zhang 2026):
For any field `F`, finite-dimensional `V`, finite probability distribution `(S, μ)` on `V`,
and BL-feasible system `(K_i, w_i)_{i=1}^N`,
`∑ i, w i * condNatEnt μ S (K i).mkQ ≤ natEnt μ S`. -/
theorem discrete_entropic_bl.{u, v} {F : Type u} [Field F] :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      finrank F V = d →
      ∀ (S : Finset V) (μ : V → ℝ),
        (∀ a ∈ S, 0 ≤ μ a) → (∑ a ∈ S, μ a = 1) →
        ∀ (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
          BLFeasible K w →
          ∑ i : Fin N, w i * condNatEnt μ S (K i).mkQ ≤ natEnt μ S := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih_d =>
    intro V _ _ _ hVd S μ hμ hsum1 N K w hBL
    classical
    have hc_nn : ∀ i : Fin N, 0 ≤ condNatEnt μ S (K i).mkQ := fun i => condNatEnt_nonneg hμ _
    have hc_bot : ∀ i : Fin N, K i = ⊥ → condNatEnt μ S (K i).mkQ = 0 := fun i hi => by
      rw [hi]
      apply condNatEnt_eq_zero_of_injOn
      intro a _ b _ hab
      exact sub_eq_zero.mp ((Submodule.mem_bot F).mp (sub_mem_of_mkQ_eq hab))
    obtain ⟨w', hBL', hle_w', hcase⟩ := bl_max_tight_or_single K w hBL _ hc_nn hc_bot
    refine le_trans hle_w' ?_
    rcases hcase with ⟨hw'_le1, hcard_le1⟩ | ⟨W, hWne, hWtop, hWtight⟩
    · -- Single-weight case: ∑ w' i * H(X | X mod K_i) ≤ H(X)
      let P := Finset.univ.filter fun i : Fin N => 0 < w' i
      have hsumP : ∑ i : Fin N, w' i * condNatEnt μ S (K i).mkQ =
          ∑ i ∈ P, w' i * condNatEnt μ S (K i).mkQ := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hw0 : w' i = 0 := le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hBL'.1 i)
        simp [hw0]
      rw [hsumP]
      rcases P.eq_empty_or_nonempty with hPe | ⟨i₀, hi₀⟩
      · rw [hPe, Finset.sum_empty]
        have hle := condNatEnt_le_natEnt hμ hsum1 (⊥ : Submodule F V).mkQ
        have hnn := condNatEnt_nonneg hμ (⊥ : Submodule F V).mkQ
        linarith
      · have hPeq : P = {i₀} := by
          ext i; simp only [Finset.mem_singleton]
          exact ⟨fun hi => Finset.card_le_one.mp hcard_le1 i hi i₀ hi₀, fun h => h ▸ hi₀⟩
        rw [hPeq, Finset.sum_singleton]
        have hle := condNatEnt_le_natEnt hμ hsum1 (K i₀).mkQ
        have hnn := hc_nn i₀
        nlinarith [hw'_le1 i₀, hBL'.1 i₀]
    · -- Tight proper subspace W: split via condNatEnt_splitting + induction on finrank!
      have hW_lt : finrank F W < d := by rw [← hVd]; exact Submodule.finrank_lt hWtop
      have hQ_lt : finrank F (V ⧸ W) < d := by
        have hpos : 0 < finrank F W :=
          (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hWne)
        have h := Submodule.finrank_quotient_add_finrank W; omega
      have hBL_W : BLFeasible (fun i => (K i).comap W.subtype) w' := blFeasible_restrict hBL' W
      have hBL_Q : BLFeasible (fun i => (K i).map W.mkQ) w' := blFeasible_quotient hBL' W hWtight
      let X := S.image W.mkQ
      let Sx : (V ⧸ W) → Finset V := fun x => S.filter (fun p => W.mkQ p = x)
      let pW := pushWeight S μ W.mkQ
      let H : Fin N → Submodule F (V ⧸ W) := fun i => (K i).map W.mkQ
      -- Splitting at each i
      have hsplit : ∀ i : Fin N, condNatEnt μ S (K i).mkQ ≤
          (∑ x ∈ X, pW x * condNatEnt (fun a => μ a / pW x) (Sx x) (K i).mkQ) +
          condNatEnt pW X (H i).mkQ := by
        intro i
        let proj : (V ⧸ K i) →ₗ[F] ((V ⧸ W) ⧸ H i) :=
          Submodule.liftQ (K i) ((H i).mkQ.comp W.mkQ) (fun v hv => by
            simp only [LinearMap.mem_ker, LinearMap.comp_apply]
            exact mkQ_eq_zero_of_mem (Submodule.mem_map_of_mem hv))
        exact condNatEnt_splitting S μ hμ W.mkQ (K i).mkQ (H i).mkQ proj (fun _ _ => rfl)
      -- Bound each W-coset Sx x by ih_d on W!
      have hbound_W : ∀ x ∈ X,
          ∑ i : Fin N, w' i * (pW x * condNatEnt (fun a => μ a / pW x) (Sx x) (K i).mkQ) ≤
          pW x * natEnt (fun a => μ a / pW x) (Sx x) := by
        intro x hx
        by_cases hx0 : pW x = 0
        · simp [hx0]
        have hxpos : 0 < pW x := lt_of_le_of_ne (pushWeight_nonneg hμ W.mkQ x) (Ne.symm hx0)
        rcases Finset.mem_image.mp hx with ⟨p₀, hp₀S, hp₀x⟩
        have hSx_mem : ∀ p ∈ Sx x, p - p₀ ∈ W := fun p hp =>
          sub_mem_of_mkQ_eq ((Finset.mem_filter.mp hp).2.trans hp₀x.symm)
        let SxW : Finset W := (Sx x).attach.image fun p => ⟨p.val - p₀, hSx_mem p.val p.property⟩
        let μx : W → ℝ := fun w0 => μ (w0.val + p₀) / pW x
        have hμx_nn : ∀ w0 ∈ SxW, 0 ≤ μx w0 := by
          intro w0 hw0; rcases Finset.mem_image.mp hw0 with ⟨p, _, rfl⟩
          dsimp only [μx]; rw [sub_add_cancel]
          exact div_nonneg (hμ p.val (Finset.mem_filter.mp p.property).1) (le_of_lt hxpos)
        have hμx_sum : ∑ w0 ∈ SxW, μx w0 = 1 := by
          have hinj : Function.Injective (fun p : Sx x =>
              (⟨p.val - p₀, hSx_mem p.val p.property⟩ : W)) :=
            fun a b h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          have h1 : ∑ p ∈ (Sx x).attach, μx ⟨p.val - p₀, hSx_mem p.val p.property⟩ = ∑ p ∈ Sx x, μ p / pW x := by
            rw [← Finset.sum_attach (Sx x) (fun p => μ p / pW x)]
            exact Finset.sum_congr rfl fun p _ => by simp [μx]
          rw [h1, ← Finset.sum_div]
          exact div_self (ne_of_gt hxpos)
        have hnat_eq : natEnt μx SxW = natEnt (fun a => μ a / pW x) (Sx x) := by
          unfold natEnt
          have hinj : Function.Injective (fun p : Sx x =>
              (⟨p.val - p₀, sub_mem_of_mkQ_eq ((Finset.mem_filter.mp p.property).2.trans hp₀x.symm)⟩ : W)) :=
            fun a b h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          congr 1
          rw [← Finset.sum_attach (Sx x)]
          exact Finset.sum_congr rfl fun p _ => by simp [μx]
        have hcond_eq : ∀ i : Fin N,
            condNatEnt (fun a => μ a / pW x) (Sx x) (K i).mkQ =
            condNatEnt μx SxW ((K i).comap W.subtype).mkQ := by
          intro i
          unfold condNatEnt
          rw [← hnat_eq]; congr 1
          -- Show natEnt of pushforwards match via the injection ψ : (W ⧸ (K i).comap W.subtype) → (V ⧸ K i) shifted by K i.mkQ p₀
          let KiW := (K i).comap W.subtype
          let φ : (W ⧸ KiW) → (V ⧸ K i) := fun c =>
            Submodule.mapQ KiW (K i) W.subtype (fun _ h => h) c + (K i).mkQ p₀
          have hφ_inj : Function.Injective φ := by
            intro c₁ c₂ h12
            have h0 : Submodule.mapQ KiW (K i) W.subtype (fun _ h => h) (c₁ - c₂) = 0 := by
              rw [map_sub, sub_eq_zero]; exact add_right_cancel h12
            obtain ⟨w0, hw0⟩ := Submodule.Quotient.mk_surjective KiW (c₁ - c₂)
            rw [← hw0] at h0
            have hmem : w0 ∈ KiW := by
              change W.subtype w0 ∈ K i
              exact mem_of_mkQ_eq_zero h0
            exact sub_eq_zero.mp (hw0 ▸ mkQ_eq_zero_of_mem hmem)
          have him_eq : (Sx x).image (K i).mkQ = (SxW.image KiW.mkQ).image φ := by
            ext q; simp only [Finset.mem_image, SxW, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨p, hp, rfl⟩
              refine ⟨KiW.mkQ ⟨p - p₀, hSx_mem p hp⟩, ⟨⟨p - p₀, hSx_mem p hp⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩, ?_⟩
              change (K i).mkQ (p - p₀) + (K i).mkQ p₀ = (K i).mkQ p
              rw [← map_add, sub_add_cancel]
            · rintro ⟨_, ⟨w0, ⟨⟨p, hp⟩, rfl⟩, rfl⟩, rfl⟩
              refine ⟨p, hp, ?_⟩
              change (K i).mkQ p = (K i).mkQ (p - p₀) + (K i).mkQ p₀
              rw [← map_add, sub_add_cancel]
          have hpw_eq : ∀ c ∈ SxW.image KiW.mkQ,
              pushWeight (Sx x) (fun a => μ a / pW x) (K i).mkQ (φ c) = pushWeight SxW μx KiW.mkQ c := by
            intro c _
            unfold pushWeight
            have hbij : (SxW.filter fun w0 => KiW.mkQ w0 = c).image (fun w0 => w0.val + p₀) =
                (Sx x).filter fun p => (K i).mkQ p = φ c := by
              ext p; simp only [Finset.mem_image, Finset.mem_filter, SxW, Finset.mem_attach, true_and]
              constructor
              · rintro ⟨w0, ⟨⟨⟨r, hr⟩, rfl⟩, hwc⟩, rfl⟩
                rw [sub_add_cancel]
                refine ⟨hr, ?_⟩
                rw [← hwc]; change (K i).mkQ r = (K i).mkQ (r - p₀) + (K i).mkQ p₀
                rw [← map_add, sub_add_cancel]
              · rintro ⟨hp, hpq⟩
                refine ⟨⟨p - p₀, hSx_mem p hp⟩, ⟨⟨⟨p, hp⟩, rfl⟩, ?_⟩, sub_add_cancel p p₀⟩
                apply hφ_inj
                change (K i).mkQ (p - p₀) + (K i).mkQ p₀ = φ c
                rw [← map_add, sub_add_cancel]; exact hpq
            rw [← hbij, Finset.sum_image (fun a _ b _ h => Subtype.ext (add_right_cancel h))]
          unfold natEnt
          rw [him_eq, Finset.sum_image (fun a _ b _ h => hφ_inj h)]
          congr 1
          exact Finset.sum_congr rfl fun c hc => by rw [hpw_eq c hc]
        have hih := ih_d (finrank F W) hW_lt rfl SxW μx hμx_nn hμx_sum N _ w' hBL_W
        calc ∑ i : Fin N, w' i * (pW x * condNatEnt (fun a => μ a / pW x) (Sx x) (K i).mkQ)
            = pW x * ∑ i : Fin N, w' i * condNatEnt μx SxW ((K i).comap W.subtype).mkQ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hcond_eq i]; ring
          _ ≤ pW x * natEnt μx SxW := mul_le_mul_of_nonneg_left hih (le_of_lt hxpos)
          _ = pW x * natEnt (fun a => μ a / pW x) (Sx x) := by rw [hnat_eq]
      -- Bound quotient V/W by ih_d on V/W!
      have hbound_Q : ∑ i : Fin N, w' i * condNatEnt pW X (H i).mkQ ≤ natEnt pW X :=
        ih_d (finrank F (V ⧸ W)) hQ_lt rfl X pW (fun x _ => pushWeight_nonneg hμ W.mkQ x)
          ((sum_pushWeight S μ W.mkQ).trans hsum1) N H w' hBL_Q
      -- Combine via chain rule!
      calc ∑ i : Fin N, w' i * condNatEnt μ S (K i).mkQ
          ≤ ∑ i : Fin N, w' i * ((∑ x ∈ X, pW x * condNatEnt (fun a => μ a / pW x) (Sx x) (K i).mkQ) +
              condNatEnt pW X (H i).mkQ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsplit i) (hBL'.1 i)
        _ = (∑ x ∈ X, ∑ i : Fin N, w' i * (pW x * condNatEnt (fun a => μ a / pW x) (Sx x) (K i).mkQ)) +
            ∑ i : Fin N, w' i * condNatEnt pW X (H i).mkQ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ (∑ x ∈ X, pW x * natEnt (fun a => μ a / pW x) (Sx x)) + natEnt pW X :=
            add_le_add (Finset.sum_le_sum hbound_W) hbound_Q
        _ = natEnt μ S := (natEnt_chain_rule S μ hμ W.mkQ).symm

/-- Specialized uniform form of `discrete_entropic_bl` in base 2:
`(1 / |S|) * ∑_i w_i * ∑_{q ∈ S.image K_i.mkQ} f_i(q) * log_2(f_i(q)) ≤ log_2(|S|)`. -/
theorem discrete_entropic_bl_unif {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Finset V} (hSne : S.Nonempty)
    {N : ℕ} {K : Fin N → Submodule F V} {w : Fin N → ℝ} (hBL : BLFeasible K w) :
    ∑ i : Fin N, w i *
      ((1 / (S.card : ℝ)) * ∑ q ∈ S.image (K i).mkQ,
        (fiberCard S (K i) q : ℝ) * Real.logb 2 (fiberCard S (K i) q : ℝ)) ≤
    Real.logb 2 (S.card : ℝ) := by
  classical
  let M : ℝ := (S.card : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  let μ : V → ℝ := fun _ => 1 / M
  have hμ_nn : ∀ a ∈ S, 0 ≤ μ a := fun _ _ => div_nonneg zero_le_one (le_of_lt hM_pos)
  have hμ_sum : ∑ a ∈ S, μ a = 1 := by
    simp only [μ, Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel (ne_of_gt hM_pos)
  have hnat_S : natEnt μ S = Real.log M := by
    unfold natEnt
    simp only [μ, Finset.sum_const, nsmul_eq_mul, one_div, Real.log_inv]
    dsimp only [M]
    field_simp [ne_of_gt hM_pos]
  have hcond_eq : ∀ i : Fin N,
      condNatEnt μ S (K i).mkQ =
      (1 / M) * ∑ q ∈ S.image (K i).mkQ, (fiberCard S (K i) q : ℝ) * Real.log (fiberCard S (K i) q : ℝ) := by
    intro i
    unfold condNatEnt natEnt
    have hpw : ∀ q, pushWeight S μ (K i).mkQ q = (fiberCard S (K i) q : ℝ) / M := by
      intro q; unfold pushWeight fiberCard
      simp only [μ, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hlog_S : -∑ a ∈ S, μ a * Real.log (μ a) = Real.log M := hnat_S
    rw [hlog_S]
    have hsum_q : ∑ q ∈ S.image (K i).mkQ, pushWeight S μ (K i).mkQ q * Real.log (pushWeight S μ (K i).mkQ q) =
        (1 / M) * (∑ q ∈ S.image (K i).mkQ, (fiberCard S (K i) q : ℝ) * Real.log (fiberCard S (K i) q : ℝ)) -
        Real.log M := by
      have hterm : ∀ q ∈ S.image (K i).mkQ,
          pushWeight S μ (K i).mkQ q * Real.log (pushWeight S μ (K i).mkQ q) =
          (1 / M) * ((fiberCard S (K i) q : ℝ) * Real.log (fiberCard S (K i) q : ℝ)) -
          ((fiberCard S (K i) q : ℝ) / M) * Real.log M := by
        intro q hq
        rw [hpw q]
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hfpos : (0 : ℝ) < (fiberCard S (K i) ((K i).mkQ p) : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
        rw [Real.log_div (ne_of_gt hfpos) (ne_of_gt hM_pos)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.sum_div]
      have hfib_sum : (∑ q ∈ S.image (K i).mkQ, (fiberCard S (K i) q : ℝ)) = M := by
        have hnat : ∑ q ∈ S.image (K i).mkQ, fiberCard S (K i) q = S.card :=
          (Finset.card_eq_sum_card_fiberwise (f := (K i).mkQ) (t := S.image (K i).mkQ)
            (fun _ hp => Finset.mem_image_of_mem _ hp)).symm
        dsimp only [M]; exact_mod_cast hnat
      rw [hfib_sum, div_self (ne_of_gt hM_pos), one_mul]
    rw [hsum_q]; ring
  have hbl := discrete_entropic_bl (finrank F V) rfl S μ hμ_nn hμ_sum N K w hBL
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : ∀ i : Fin N,
      (1 / M) * ∑ q ∈ S.image (K i).mkQ, (fiberCard S (K i) q : ℝ) * Real.logb 2 (fiberCard S (K i) q : ℝ) =
      condNatEnt μ S (K i).mkQ / Real.log 2 := by
    intro i; rw [hcond_eq i]
    have hsum : ∑ q ∈ S.image (K i).mkQ, (fiberCard S (K i) q : ℝ) * Real.logb 2 (fiberCard S (K i) q : ℝ) =
        (∑ q ∈ S.image (K i).mkQ, (fiberCard S (K i) q : ℝ) * Real.log (fiberCard S (K i) q : ℝ)) / Real.log 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ => by unfold Real.logb; ring
    rw [hsum]; ring
  have hsum_eq : ∑ i : Fin N, w i * ((1 / M) * ∑ q ∈ S.image (K i).mkQ,
        (fiberCard S (K i) q : ℝ) * Real.logb 2 (fiberCard S (K i) q : ℝ)) =
      (∑ i : Fin N, w i * condNatEnt μ S (K i).mkQ) / Real.log 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by rw [hrew i]; ring
  rw [hsum_eq]
  change (∑ i : Fin N, w i * condNatEnt μ S (K i).mkQ) / Real.log 2 ≤ Real.log M / Real.log 2
  exact div_le_div_of_nonneg_right (hnat_S ▸ hbl) (le_of_lt hlog2_pos)

end DiscreteEntropicBL

/-! ### 3. Entropic Function `g(u)`, Finite-`s` Achievability (eq. (18)), and `ρ_ent(R, ℓ, a)` -/

section EntropicFRS

open Classical

/-- The entropic function `g_{M, ℓ}(u) = u * log_2(M * u / ℓ)` (eq. (18) LHS). -/
def gEnt (M ℓ : ℕ) (u : ℝ) : ℝ :=
  u * Real.logb 2 ((M : ℝ) * u / (ℓ : ℝ))

lemma gEnt_eq_log_div (M ℓ : ℕ) (u : ℝ) :
    gEnt M ℓ u = (u * Real.log ((M : ℝ) * u / (ℓ : ℝ))) / Real.log 2 := by
  unfold gEnt Real.logb; ring

/-- Elementary Jensen inequality for `x ↦ x * log x` on `[0, ∞)`, proved directly from
`Real.log_le_sub_one_of_pos`. -/
lemma mul_log_jensen {ι : Type*} (t : Finset ι) (w p : ι → ℝ)
    (hw_nn : ∀ i ∈ t, 0 ≤ w i) (hw_sum : ∑ i ∈ t, w i = 1) (hp_nn : ∀ i ∈ t, 0 ≤ p i) :
    (∑ i ∈ t, w i * p i) * Real.log (∑ i ∈ t, w i * p i) ≤
      ∑ i ∈ t, w i * (p i * Real.log (p i)) := by
  let m := ∑ i ∈ t, w i * p i
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hp_nn i hi)
  by_cases hm0 : m = 0
  · have hzero : ∀ i ∈ t, w i * p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hp_nn i hi)).mp hm0
    have hrhs : ∑ i ∈ t, w i * (p i * Real.log (p i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [← mul_assoc, hzero i hi, zero_mul]
    rw [show (∑ i ∈ t, w i * p i) = m from rfl, hm0, hrhs]; simp
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    have hpt : ∀ i ∈ t, w i * (p i - m) ≤ w i * (p i * Real.log (p i) - p i * Real.log m) := by
      intro i hi
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn i hi)
      by_cases hp0 : p i = 0
      · simp [hp0]; linarith
      · have hp_pos : 0 < p i := lt_of_le_of_ne (hp_nn i hi) (Ne.symm hp0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hp_pos)
        rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hp_pos)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
        have hdiv : p i * (m / p i - 1) = m - p i := by field_simp [ne_of_gt hp_pos]
        linarith
    have hsum := Finset.sum_le_sum hpt
    have hlhs : ∑ i ∈ t, w i * (p i - m) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]; exact sub_self m
    have hrhs : ∑ i ∈ t, w i * (p i * Real.log (p i) - p i * Real.log m) =
        (∑ i ∈ t, w i * (p i * Real.log (p i))) - m * Real.log m := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      have : ∑ i ∈ t, w i * (p i * Real.log m) = (∑ i ∈ t, w i * p i) * Real.log m := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      exact this
    linarith

lemma gEnt_jensen {ι : Type*} (M ℓ : ℕ) (hM : 0 < M) (hℓ : 0 < ℓ)
    (t : Finset ι) (w p : ι → ℝ)
    (hw_nn : ∀ i ∈ t, 0 ≤ w i) (hw_sum : ∑ i ∈ t, w i = 1) (hp_nn : ∀ i ∈ t, 0 ≤ p i) :
    gEnt M ℓ (∑ i ∈ t, w i * p i) ≤ ∑ i ∈ t, w i * gEnt M ℓ (p i) := by
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hℓ' : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hc_pos : 0 < (M : ℝ) / (ℓ : ℝ) := div_pos hM' hℓ'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : ∀ u ≥ 0, gEnt M ℓ u = (u * Real.log u + u * Real.log ((M : ℝ) / (ℓ : ℝ))) / Real.log 2 := by
    intro u hu
    rw [gEnt_eq_log_div]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have harg : (M : ℝ) * u / (ℓ : ℝ) = u * ((M : ℝ) / (ℓ : ℝ)) := by ring
      rw [harg, Real.log_mul (ne_of_gt hupos) (ne_of_gt hc_pos)]; ring
  have hm_nn : 0 ≤ ∑ i ∈ t, w i * p i := Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hp_nn i hi)
  rw [hrew _ hm_nn]
  have hrhs : ∑ i ∈ t, w i * gEnt M ℓ (p i) =
      ((∑ i ∈ t, w i * (p i * Real.log (p i))) +
       (∑ i ∈ t, w i * p i) * Real.log ((M : ℝ) / (ℓ : ℝ))) / Real.log 2 := by
    rw [add_div, Finset.sum_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hrew (p i) (hp_nn i hi)]; ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right (add_le_add (mul_log_jensen t w p hw_nn hw_sum hp_nn) le_rfl) (le_of_lt hlog2_pos)

lemma gEnt_strictMonoOn (M ℓ : ℕ) (hM : 0 < M) (hℓ : 0 < ℓ) :
    StrictMonoOn (gEnt M ℓ) (Set.Ici ((ℓ : ℝ) / (M : ℝ))) := by
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hℓ' : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hℓ' hM') hx
  have hy_pos : 0 < y := lt_trans hx_pos hxy
  have hx_ge1 : 1 ≤ (M : ℝ) * x / (ℓ : ℝ) := by
    rw [le_div_iff₀ hℓ']; have := (div_le_iff₀ hM').mp hx; linarith
  have harg_lt : (M : ℝ) * x / (ℓ : ℝ) < (M : ℝ) * y / (ℓ : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hM') hℓ'
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) * x / (ℓ : ℝ)) := Real.log_nonneg hx_ge1
  have hlog_lt : Real.log ((M : ℝ) * x / (ℓ : ℝ)) < Real.log ((M : ℝ) * y / (ℓ : ℝ)) :=
    Real.log_lt_log (by linarith) harg_lt
  rw [gEnt_eq_log_div, gEnt_eq_log_div]
  apply div_lt_div_of_pos_right _ hlog2_pos
  calc x * Real.log ((M : ℝ) * x / (ℓ : ℝ))
      ≤ y * Real.log ((M : ℝ) * x / (ℓ : ℝ)) := mul_le_mul_of_nonneg_right (le_of_lt hxy) hlog_nn
    _ < y * Real.log ((M : ℝ) * y / (ℓ : ℝ)) := mul_lt_mul_of_pos_left hlog_lt hy_pos

lemma gEnt_continuousOn (M ℓ : ℕ) (hM : 0 < M) (hℓ : 0 < ℓ) :
    ContinuousOn (gEnt M ℓ) (Set.Ici ((ℓ : ℝ) / (M : ℝ))) := by
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hℓ' : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hfun : gEnt M ℓ = fun u => u * (Real.log ((M : ℝ) * u / (ℓ : ℝ)) / Real.log 2) := by
    ext u; unfold gEnt Real.logb; rfl
  rw [hfun]
  refine ContinuousOn.mul continuousOn_id ?_
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.log ?_ ?_
  · exact (continuousOn_const.mul continuousOn_id).div_const _
  · intro u hu
    have hupos : 0 < u := lt_of_lt_of_le (div_pos hℓ' hM') hu
    exact ne_of_gt (div_pos (mul_pos hM' hupos) hℓ')

/-- Per-block entropy lower bound: if a size-`≤ ℓ` list hits `h` messages of `S` (`|S| = M`)
under kernel `K`, then `gEnt M ℓ (h / M) ≤ (1 / M) * ∑_{q ∈ S.image K.mkQ} f(q) * log_2(f(q))`. -/
lemma gEnt_le_block_condEnt {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset V} {K : Submodule F V} {ℓ h : ℕ} (hM : 0 < S.card) (hℓ : 0 < ℓ)
    (T : Finset (V ⧸ K)) (hTsub : T ⊆ S.image K.mkQ) (hTcard : T.card ≤ ℓ)
    (hh_le : h ≤ ∑ q ∈ T, fiberCard S K q) :
    gEnt S.card ℓ ((h : ℝ) / (S.card : ℝ)) ≤
      (1 / (S.card : ℝ)) * ∑ q ∈ S.image K.mkQ,
        (fiberCard S K q : ℝ) * Real.logb 2 (fiberCard S K q : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hM
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs_nn : 0 ≤ (1 / (S.card : ℝ)) * ∑ q ∈ S.image K.mkQ,
      (fiberCard S K q : ℝ) * Real.logb 2 (fiberCard S K q : ℝ) := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hf1 : (1 : ℝ) ≤ (fiberCard S K (K.mkQ p) : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
    exact mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hf1)
  by_cases hhℓ : h ≤ ℓ
  · -- gEnt M ℓ (h / M) ≤ 0 ≤ RHS
    have hle0 : gEnt S.card ℓ ((h : ℝ) / (S.card : ℝ)) ≤ 0 := by
      unfold gEnt
      have harg : (S.card : ℝ) * ((h : ℝ) / (S.card : ℝ)) / (ℓ : ℝ) = (h : ℝ) / (ℓ : ℝ) := by
        field_simp [ne_of_gt hM_pos]
      rw [harg]
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh0)
        have hle1 : (h : ℝ) / (ℓ : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr (by exact_mod_cast hhℓ)
        apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hh_pos) (le_of_lt hM_pos))
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (le_of_lt (div_pos hh_pos hℓ_pos)) hle1) (le_of_lt hlog2_pos)
    exact le_trans hle0 hrhs_nn
  · -- h > ℓ: Jensen on x ↦ x * log x over T (with T.card ≤ ℓ)
    have hℓ_lt_h : ℓ < h := by omega
    let Hsum : ℕ := ∑ q ∈ T, fiberCard S K q
    have hH_ge : ℓ < Hsum := lt_of_lt_of_le hℓ_lt_h hh_le
    have hT_pos : 0 < T.card := by
      by_contra h0; push Not at h0
      have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [Hsum, hTe] at hH_ge
    -- Jensen on T: (∑_{q ∈ T} f(q) / |T|) * log (∑ f(q) / |T|) ≤ (1/|T|) * ∑_{q ∈ T} f(q) * log f(q)
    have hT_pos_r : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_pos
    have hconv := mul_log_jensen T (fun _ => 1 / (T.card : ℝ)) (fun q => (fiberCard S K q : ℝ))
      (fun _ _ => div_nonneg zero_le_one (le_of_lt hT_pos_r))
      (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel (ne_of_gt hT_pos_r))
      (fun _ _ => Nat.cast_nonneg _)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hconv
    have hmul_T := mul_le_mul_of_nonneg_left hconv (le_of_lt hT_pos_r)
    have hH_pos : (0 : ℝ) < (Hsum : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_cast : (∑ q ∈ T, (fiberCard S K q : ℝ)) = (Hsum : ℝ) := by
      dsimp [Hsum]; rw [Nat.cast_sum]
    have hLHS_jensen : (Hsum : ℝ) * Real.log ((Hsum : ℝ) / (T.card : ℝ)) ≤
        ∑ q ∈ T, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ) := by
      have h1 : (T.card : ℝ) * (1 / (T.card : ℝ) * ∑ q ∈ T, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ)) =
          ∑ q ∈ T, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ) := by
        field_simp [ne_of_gt hT_pos_r]
      have h2 : (T.card : ℝ) * ((1 / (T.card : ℝ) * ∑ q ∈ T, (fiberCard S K q : ℝ)) *
          Real.log (1 / (T.card : ℝ) * ∑ q ∈ T, (fiberCard S K q : ℝ))) =
          (Hsum : ℝ) * Real.log ((Hsum : ℝ) / (T.card : ℝ)) := by
        rw [hsum_cast]; field_simp [ne_of_gt hT_pos_r]
      linarith
    -- Since T.card ≤ ℓ and h ≤ Hsum, h * log(h / ℓ) ≤ Hsum * log(Hsum / ℓ) ≤ Hsum * log(Hsum / T.card)
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep1 : (h : ℝ) * Real.log ((h : ℝ) / (ℓ : ℝ)) ≤ (Hsum : ℝ) * Real.log ((Hsum : ℝ) / (ℓ : ℝ)) := by
      have hhleH : (h : ℝ) ≤ (Hsum : ℝ) := by exact_mod_cast hh_le
      have h1le : 1 ≤ (h : ℝ) / (ℓ : ℝ) := (one_le_div hℓ_pos).mpr (by exact_mod_cast le_of_lt hℓ_lt_h)
      calc (h : ℝ) * Real.log ((h : ℝ) / (ℓ : ℝ))
          ≤ (Hsum : ℝ) * Real.log ((h : ℝ) / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hhleH (Real.log_nonneg h1le)
        _ ≤ (Hsum : ℝ) * Real.log ((Hsum : ℝ) / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hh_pos hℓ_pos)
              (div_le_div_of_nonneg_right hhleH (le_of_lt hℓ_pos))) (le_of_lt hH_pos)
    have hstep2 : (Hsum : ℝ) * Real.log ((Hsum : ℝ) / (ℓ : ℝ)) ≤
        (Hsum : ℝ) * Real.log ((Hsum : ℝ) / (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hH_pos hℓ_pos)
        (div_le_div_of_nonneg_left (le_of_lt hH_pos) hT_pos_r (by exact_mod_cast hTcard))) (le_of_lt hH_pos)
    have hstep3 : ∑ q ∈ T, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ) ≤
        ∑ q ∈ S.image K.mkQ, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hTsub fun q hq _ => ?_
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hf1 : (1 : ℝ) ≤ (fiberCard S K (K.mkQ p) : ℝ) :=
        Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
      exact mul_nonneg (by linarith) (Real.log_nonneg hf1)
    have hcomb : (h : ℝ) * Real.log ((h : ℝ) / (ℓ : ℝ)) ≤
        ∑ q ∈ S.image K.mkQ, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ) :=
      le_trans hstep1 (le_trans hstep2 (le_trans hLHS_jensen hstep3))
    rw [gEnt_eq_log_div]
    have harg : (S.card : ℝ) * ((h : ℝ) / (S.card : ℝ)) / (ℓ : ℝ) = (h : ℝ) / (ℓ : ℝ) := by
      field_simp [ne_of_gt hM_pos]
    rw [harg]
    have hrew_rhs : (1 / (S.card : ℝ)) * ∑ q ∈ S.image K.mkQ,
        (fiberCard S K q : ℝ) * Real.logb 2 (fiberCard S K q : ℝ) =
        (∑ q ∈ S.image K.mkQ, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ)) / ((S.card : ℝ) * Real.log 2) := by
      have hsum : ∑ q ∈ S.image K.mkQ, (fiberCard S K q : ℝ) * Real.logb 2 (fiberCard S K q : ℝ) =
          (∑ q ∈ S.image K.mkQ, (fiberCard S K q : ℝ) * Real.log (fiberCard S K q : ℝ)) / Real.log 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ => by unfold Real.logb; ring
      rw [hsum]; ring
    rw [hrew_rhs]
    have hLHS_rew : ((h : ℝ) / (S.card : ℝ) * Real.log ((h : ℝ) / (ℓ : ℝ))) / Real.log 2 =
        ((h : ℝ) * Real.log ((h : ℝ) / (ℓ : ℝ))) / ((S.card : ℝ) * Real.log 2) := by ring
    rw [hLHS_rew]
    exact div_le_div_of_nonneg_right hcomb (mul_nonneg (le_of_lt hM_pos) (le_of_lt hlog2_pos))

/-- **Theorem 5, Part 3a (Finite-`s` Entropic BL Achievability, eq. (18))**:
For all `ℓ, a ≥ 2` (`M = ℓ^a`), `0 < R < (a - 1) / a`, `s ≥ M - 1`, and any valid FRS code
`FRS_{q, γ, s}[n, ⌊Rsn⌋]`, any `ρ ∈ (0, 1 - ℓ / M)` satisfying
`(1 - ρ) * log_2(M * (1 - ρ) / ℓ) > (s / (s - M + 2)) * R * log_2 M`
is `(ρ, ℓ, M - 1)`-list-recoverable. -/
theorem theorem_entropic_finite_s {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ℓ a s n : ℕ} (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a) (hs : ℓ ^ a - 1 ≤ s)
    {R ρ : ℝ} (hR0 : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ))
    {γ : F} {α : Fin n → F}
    (hvalid : ValidFRS F s n (Nat.floor (R * (s : ℝ) * (n : ℝ))) γ α)
    (hent : ((s : ℝ) / ((s + 2 - ℓ ^ a : ℕ) : ℝ)) * R * Real.logb 2 ((ℓ ^ a : ℕ) : ℝ) <
      gEnt (ℓ ^ a) ℓ (1 - ρ)) :
    IsFRSListRecoverable F s n (Nat.floor (R * (s : ℝ) * (n : ℝ))) γ α ρ ℓ (ℓ ^ a - 1) := by
  classical
  let M := ℓ ^ a
  have hM_ge4 : 4 ≤ M := by
    have : 2 ^ 2 ≤ ℓ ^ a := le_trans (Nat.pow_le_pow_left hℓ 2) (Nat.pow_le_pow_right (by omega) ha)
    exact this
  have hℓ_lt_M : ℓ < M := by
    have : ℓ ^ 1 < ℓ ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
    simpa using this
  let k := Nat.floor (R * (s : ℝ) * (n : ℝ))
  intro Slist hSlist Mset hMdeg hMmiss
  by_contra hgt; push Not at hgt
  have hM_le : M ≤ Mset.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hM_le
  have hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k := fun f hf => hMdeg f (hS_sub hf)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hS_ne
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hvalid.hn
  by_cases hk1 : k = 1
  · -- k = 1: distinct degree-0 polynomials never collide at any block, so each block hits ≤ ℓ messages!
    have hhit_block : ∀ i : Fin n, (S.filter fun f => frsCodeword γ α f i ∈ Slist i).card ≤ ℓ := by
      intro i
      have hinj : Set.InjOn (fun f => frsCodeword (s := s) γ α f i) (S : Set (Polynomial F)) := by
        intro f hf g hg heq
        have hf0 : (f - g).degree < (1 : ℕ) := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT F 1).sub_mem (hk1 ▸ hS_deg f hf) (hk1 ▸ hS_deg g hg))
        by_contra hne
        have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
        have hdeg0 : (f - g).natDegree = 0 := by
          rw [Polynomial.degree_eq_natDegree hsub_ne] at hf0
          have : (f - g).natDegree < 1 := by exact_mod_cast hf0
          omega
        have hroot : (f - g).IsRoot (γ ^ (0 : ℕ) * α i) := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
          exact congrFun heq ⟨0, by have := hvalid.hs; omega⟩
        have hle := Polynomial.card_roots' (f - g)
        have hpos : 0 < (f - g).roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, (Polynomial.mem_roots hsub_ne).mpr hroot⟩
        omega
      calc (S.filter fun f => frsCodeword γ α f i ∈ Slist i).card
          = ((S.filter fun f => frsCodeword γ α f i ∈ Slist i).image fun f => frsCodeword γ α f i).card :=
            (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
        _ ≤ (Slist i).card := Finset.card_le_card (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩; exact (Finset.mem_filter.mp hf).2)
        _ ≤ ℓ := hSlist i
    have hsum_hits : ∑ f ∈ S, frsHitCount (frsCodeword γ α f) Slist ≤ n * ℓ := by
      unfold frsHitCount
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp only [← Finset.card_filter]
      calc ∑ i : Fin n, (S.filter fun f => frsCodeword γ α f i ∈ Slist i).card
          ≤ ∑ _i : Fin n, ℓ := Finset.sum_le_sum fun i _ => hhit_block i
        _ = n * ℓ := by simp
    have hsum_hits_lb : (M : ℝ) * (1 - ρ) * (n : ℝ) ≤ ∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ) := by
      have hf_lb : ∀ f ∈ S, (1 - ρ) * (n : ℝ) ≤ (frsHitCount (frsCodeword γ α f) Slist : ℝ) := by
        intro f hf
        have hm := hMmiss f (hS_sub hf)
        have hadd : (frsMissCount (frsCodeword γ α f) Slist : ℝ) + (frsHitCount (frsCodeword γ α f) Slist : ℝ) = (n : ℝ) := by
          exact_mod_cast frsMissCount_add_frsHitCount (frsCodeword γ α f) Slist
        linarith
      calc (M : ℝ) * (1 - ρ) * (n : ℝ) = ∑ _f ∈ S, (1 - ρ) * (n : ℝ) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hf_lb
    have hsum_ub : ∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ) ≤ (n : ℝ) * (ℓ : ℝ) := by exact_mod_cast hsum_hits
    have h1 : (M : ℝ) * (1 - ρ) ≤ (ℓ : ℝ) := by nlinarith
    have h2 : (ℓ : ℝ) / (M : ℝ) < 1 - ρ := by linarith
    have h3 := (div_lt_iff₀ hM_pos).mp h2
    linarith
  · -- k ≥ 2: apply Lemma 1 (Wronskian BL feasibility) + discrete_entropic_bl_unif + Jensen!
    have hk2 : 2 ≤ k := by have := hvalid.hk_pos; omega
    haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
    haveI : FiniteDimensional F ↥(affDiffSpan F S) :=
      Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
    let V := ↥(affDiffSpan F S)
    let T_sub : Finset V := S.attach.image fun f =>
      ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
    have hT_card : T_sub.card = M := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
        have := congrArg Subtype.val h; dsimp at this; exact sub_left_injective this)),
        Finset.card_attach, hS_card]
    have hT_ne : T_sub.Nonempty := Finset.card_pos.mp (by omega)
    let d₀ := finrank F V
    have hd₀_le : d₀ ≤ M - 1 := by
      have hsub : affDiffSpan F S ≤ Submodule.span F (((S.erase p₀).image (fun p => p - p₀) : Finset _) : Set _) := by
        apply Submodule.span_le.mpr
        rintro v ⟨p, hp, q, hq, rfl⟩
        have hmem : ∀ x ∈ S, x - p₀ ∈ Submodule.span F (((S.erase p₀).image (fun p => p - p₀) : Finset _) : Set _) := by
          intro x hx
          by_cases hxp : x = p₀
          · subst hxp; simp
          · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxp, hx⟩)))
        have : p - q = (p - p₀) - (q - p₀) := by abel
        exact this ▸ Submodule.sub_mem _ (hmem p hp) (hmem q hq)
      calc d₀ ≤ finrank F ↥(Submodule.span F (((S.erase p₀).image (fun p => p - p₀) : Finset _) : Set _)) :=
            Submodule.finrank_mono hsub
        _ ≤ ((S.erase p₀).image (fun p => p - p₀)).card :=
            finrank_span_finset_le_card ((S.erase p₀).image (fun p => p - p₀))
        _ ≤ (S.erase p₀).card := Finset.card_image_le
        _ = M - 1 := by rw [Finset.card_erase_of_mem hp₀, hS_card]
    -- BL-feasible folded kernels K_i on V with uniform weight w_i = (s - d₀ + 1) / (k - 1)
    let K : Fin n → Submodule F V := frsEvalKernel (s := s) γ α (affDiffSpan F S)
    let w_val : ℝ := ((s - d₀ + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)
    have hBL : BLFeasible K (fun _ : Fin n => w_val) :=
      lemma_wronskian_bl_feasible hvalid hk2 S hS_deg (by omega : d₀ ≤ s)
    have hent_bl := discrete_entropic_bl_unif hT_ne hBL
    rw [hT_card] at hent_bl
    -- At each block i, relate h_i = |{f ∈ S : frsCodeword f i ∈ Slist i}| to fiberCard T_sub (K i)
    let h_block : Fin n → ℕ := fun i => (S.filter fun f => frsCodeword γ α f i ∈ Slist i).card
    have hblock_ent : ∀ i : Fin n,
        gEnt M ℓ ((h_block i : ℝ) / (M : ℝ)) ≤
        (1 / (M : ℝ)) * ∑ q ∈ T_sub.image (K i).mkQ,
          (fiberCard T_sub (K i) q : ℝ) * Real.logb 2 (fiberCard T_sub (K i) q : ℝ) := by
      intro i
      -- Map Slist i elements hitting S into a Finset T_i ⊆ T_sub.image (K i).mkQ of size ≤ ℓ
      let hitS := S.filter fun f => frsCodeword γ α f i ∈ Slist i
      let T_i : Finset (V ⧸ K i) :=
        (hitS.attach.image fun f =>
          (⟨f.val - p₀, Submodule.subset_span ⟨f.val, (Finset.mem_filter.mp f.property).1, p₀, hp₀, rfl⟩⟩ : V)).image (K i).mkQ
      have hTi_sub : T_i ⊆ T_sub.image (K i).mkQ := by
        apply Finset.image_subset_image
        intro v hv; rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨f.val, (Finset.mem_filter.mp f.property).1⟩)
      have hTi_card : T_i.card ≤ ℓ := by
        -- Distinct cosets in T_i give distinct values in Slist i!
        let ev : (V ⧸ K i) → (Fin s → F) := fun c =>
          frsCodeword (s := s) γ α (Quotient.out c).val i
        have hev_mk : ∀ v : V, ev ((K i).mkQ v) = frsCodeword (s := s) γ α v.val i := by
          intro v
          have hmem : Quotient.out ((K i).mkQ v) - v ∈ K i :=
            sub_mem_of_mkQ_eq (Quotient.out_eq ((K i).mkQ v))
          funext j
          have hzero : (Quotient.out ((K i).mkQ v) - v).val.eval (γ ^ j.val * α i) = 0 := hmem j
          change (Quotient.out ((K i).mkQ v)).val.eval (γ ^ j.val * α i) = v.val.eval (γ ^ j.val * α i)
          rw [← sub_eq_zero, ← Polynomial.eval_sub]; exact hzero
        have hev_inj : Function.Injective ev := by
          intro c₁ c₂ heq
          obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective (K i) c₁
          obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective (K i) c₂
          change ev ((K i).mkQ v₁) = ev ((K i).mkQ v₂) at heq
          rw [hev_mk, hev_mk] at heq
          apply mkQ_eq_of_sub_mem
          intro j
          change (v₁.val - v₂.val).eval (γ ^ j.val * α i) = 0
          rw [Polynomial.eval_sub, sub_eq_zero]
          exact congrFun heq j
        have hev_im : T_i.image (fun c => ev c + frsCodeword γ α p₀ i) ⊆ Slist i := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
          rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
          have heq : ev ((K i).mkQ ⟨f.val - p₀, Submodule.subset_span ⟨f.val, (Finset.mem_filter.mp f.property).1, p₀, hp₀, rfl⟩⟩) +
              frsCodeword γ α p₀ i = frsCodeword γ α f.val i := by
            rw [hev_mk]
            funext j; change (f.val - p₀).eval _ + p₀.eval _ = f.val.eval _
            rw [Polynomial.eval_sub, sub_add_cancel]
          rw [heq]; exact (Finset.mem_filter.mp f.property).2
        calc T_i.card = (T_i.image (fun c => ev c + frsCodeword γ α p₀ i)).card :=
              (Finset.card_image_of_injective _ (fun a b h => hev_inj (add_right_cancel h))).symm
          _ ≤ (Slist i).card := Finset.card_le_card hev_im
          _ ≤ ℓ := hSlist i
      have hhi_le : h_block i ≤ ∑ q ∈ T_i, fiberCard T_sub (K i) q := by
        have hfib_sum : ∑ q ∈ T_i, fiberCard T_sub (K i) q = (T_sub.filter fun v => (K i).mkQ v ∈ T_i).card := by
          symm
          rw [Finset.card_eq_sum_card_fiberwise (f := (K i).mkQ) (s := T_sub.filter fun v => (K i).mkQ v ∈ T_i)
            (t := T_i) (fun _ hv => (Finset.mem_filter.mp hv).2)]
          refine Finset.sum_congr rfl fun q hq => congrArg Finset.card (Finset.ext fun v => ?_)
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hv, _⟩, h⟩ => ⟨hv, h⟩, fun ⟨hv, h⟩ => ⟨⟨hv, h ▸ hq⟩, h⟩⟩
        rw [hfib_sum]
        have hinj : Function.Injective (fun f : hitS =>
            (⟨f.val - p₀, Submodule.subset_span ⟨f.val, (Finset.mem_filter.mp f.property).1, p₀, hp₀, rfl⟩⟩ : V)) :=
          fun a b h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))
        calc h_block i = hitS.attach.card := (Finset.card_attach).symm
          _ = (hitS.attach.image fun f =>
                (⟨f.val - p₀, Submodule.subset_span ⟨f.val, (Finset.mem_filter.mp f.property).1, p₀, hp₀, rfl⟩⟩ : V)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (T_sub.filter fun v => (K i).mkQ v ∈ T_i).card := Finset.card_le_card (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨f.val, (Finset.mem_filter.mp f.property).1⟩),
                Finset.mem_image_of_mem _ hv⟩)
      have h := gEnt_le_block_condEnt (S := T_sub) (K := K i) (ℓ := ℓ) (h := h_block i)
        (by omega) (by omega) T_i hTi_sub hTi_card hhi_le
      rwa [hT_card] at h
    -- Apply Jensen's inequality to gEnt M ℓ over i ∈ Fin n
    let u_bar : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (h_block i : ℝ) / (M : ℝ)
    have hjensen : gEnt M ℓ u_bar ≤ (1 / (n : ℝ)) * ∑ i : Fin n, gEnt M ℓ ((h_block i : ℝ) / (M : ℝ)) := by
      have h := gEnt_jensen M ℓ (by omega) (by omega)
        (Finset.univ : Finset (Fin n)) (fun _ => 1 / (n : ℝ))
        (fun i => (h_block i : ℝ) / (M : ℝ))
        (fun _ _ => div_nonneg zero_le_one (le_of_lt hn_pos))
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_one_div_cancel (ne_of_gt hn_pos))
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos))
      rwa [← Finset.mul_sum, ← Finset.mul_sum] at h
    -- Compare w_val > (s + 2 - M) / (R * s * n)
    have hw_pos : 0 < w_val := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hsum_ent_le : (1 / (n : ℝ)) * ∑ i : Fin n, gEnt M ℓ ((h_block i : ℝ) / (M : ℝ)) ≤
        Real.logb 2 (M : ℝ) / ((n : ℝ) * w_val) := by
      have h1 : ∑ i : Fin n, gEnt M ℓ ((h_block i : ℝ) / (M : ℝ)) ≤ Real.logb 2 (M : ℝ) / w_val := by
        rw [le_div_iff₀ hw_pos, mul_comm, Finset.mul_sum]
        exact le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hblock_ent i) (le_of_lt hw_pos)) hent_bl
      calc (1 / (n : ℝ)) * ∑ i : Fin n, gEnt M ℓ ((h_block i : ℝ) / (M : ℝ))
          ≤ (1 / (n : ℝ)) * (Real.logb 2 (M : ℝ) / w_val) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.logb 2 (M : ℝ) / ((n : ℝ) * w_val) := by ring
    have hw_lb : ((s + 2 - M : ℕ) : ℝ) / (R * (s : ℝ) * (n : ℝ)) < w_val := by
      dsimp [w_val]
      have hnum : ((s + 2 - M : ℕ) : ℝ) ≤ ((s - d₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 2 - M ≤ s - d₀ + 1)
      have hden : ((k - 1 : ℕ) : ℝ) < R * (s : ℝ) * (n : ℝ) := by
        have hk_le : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        linarith
      have hden_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hRsn_pos : 0 < R * (s : ℝ) * (n : ℝ) := mul_pos (mul_pos hR0 hs_pos) hn_pos
      calc ((s + 2 - M : ℕ) : ℝ) / (R * (s : ℝ) * (n : ℝ))
          < ((s + 2 - M : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) :=
            div_lt_div_of_pos_left (Nat.cast_pos.mpr (by omega)) hden_pos hden
        _ ≤ ((s - d₀ + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
    have hlogM_pos : 0 < Real.logb 2 (M : ℝ) :=
      div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < M))) (Real.log_pos (by norm_num))
    have hnw_lb : ((s + 2 - M : ℕ) : ℝ) / (R * (s : ℝ)) < (n : ℝ) * w_val := by
      have h := mul_lt_mul_of_pos_left hw_lb hn_pos
      have heq : (n : ℝ) * (((s + 2 - M : ℕ) : ℝ) / (R * (s : ℝ) * (n : ℝ))) =
          ((s + 2 - M : ℕ) : ℝ) / (R * (s : ℝ)) := by field_simp [ne_of_gt hn_pos]
      linarith
    have hdiv_lt : Real.logb 2 (M : ℝ) / ((n : ℝ) * w_val) <
        ((s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) * R * Real.logb 2 (M : ℝ) := by
      have hRs_pos : 0 < R * (s : ℝ) := mul_pos hR0 (Nat.cast_pos.mpr (by omega))
      have h1 := div_lt_div_of_pos_left hlogM_pos (div_pos (Nat.cast_pos.mpr (by omega)) hRs_pos) hnw_lb
      have heq : Real.logb 2 (M : ℝ) / (((s + 2 - M : ℕ) : ℝ) / (R * (s : ℝ))) =
          ((s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) * R * Real.logb 2 (M : ℝ) := by
        field_simp [ne_of_gt (Nat.cast_pos.mpr (by omega : 0 < s + 2 - M))]
      linarith
    -- Finally, 1 - ρ ≤ u_bar, so gEnt M ℓ (1 - ρ) ≤ gEnt M ℓ u_bar < RHS, contradicting hent!
    have hu_ge : 1 - ρ ≤ u_bar := by
      have hsum_eq : ∑ i : Fin n, h_block i = ∑ f ∈ S, frsHitCount (frsCodeword γ α f) Slist := by
        unfold h_block frsHitCount
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      have hsum_lb : (M : ℝ) * (1 - ρ) * (n : ℝ) ≤ ∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ) := by
        have hf_lb : ∀ f ∈ S, (1 - ρ) * (n : ℝ) ≤ (frsHitCount (frsCodeword γ α f) Slist : ℝ) := by
          intro f hf
          have hm := hMmiss f (hS_sub hf)
          have hadd : (frsMissCount (frsCodeword γ α f) Slist : ℝ) + (frsHitCount (frsCodeword γ α f) Slist : ℝ) = (n : ℝ) := by
            exact_mod_cast frsMissCount_add_frsHitCount (frsCodeword γ α f) Slist
          linarith
        calc (M : ℝ) * (1 - ρ) * (n : ℝ) = ∑ _f ∈ S, (1 - ρ) * (n : ℝ) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum hf_lb
      have hcast : (∑ i : Fin n, (h_block i : ℝ)) = ∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ) := by
        exact_mod_cast hsum_eq
      dsimp only [u_bar]
      rw [← Finset.sum_div, hcast]
      have h1 : (1 - ρ) * ((n : ℝ) * (M : ℝ)) ≤ ∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ) := by linarith
      have h2 := (le_div_iff₀ (mul_pos hn_pos hM_pos)).mpr h1
      have h3 : (1 / (n : ℝ)) * ((∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ)) / (M : ℝ)) =
          (∑ f ∈ S, (frsHitCount (frsCodeword γ α f) Slist : ℝ)) / ((n : ℝ) * (M : ℝ)) := by ring
      linarith
    have h1mρ_ge : (ℓ : ℝ) / (M : ℝ) ≤ 1 - ρ := by linarith
    have hg_mono : gEnt M ℓ (1 - ρ) ≤ gEnt M ℓ u_bar :=
      (gEnt_strictMonoOn M ℓ (by omega) (by omega)).monotoneOn h1mρ_ge (le_trans h1mρ_ge hu_ge) hu_ge
    linarith

/-- Existence and uniqueness of the entropic radius `ρ_ent(R, ℓ, a) ∈ (0, 1 - ℓ / ℓ^a)` solving
`gEnt (ℓ^a) ℓ (1 - ρ) = R * log_2(ℓ^a)` for `0 < R < (a - 1) / a`. -/
theorem existsUnique_rhoEnt (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    (R : ℝ) (hR0 : 0 < R) (hR1 : R < ((a : ℝ) - 1) / (a : ℝ)) :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ < 1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) ∧
      gEnt (ℓ ^ a) ℓ (1 - ρ) = R * Real.logb 2 ((ℓ ^ a : ℕ) : ℝ) := by
  let M := ℓ ^ a
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_lt_M : (ℓ : ℝ) < (M : ℝ) := by
    exact_mod_cast (by simpa using Nat.pow_lt_pow_right (by omega : 1 < ℓ) (by omega : 1 < a) : ℓ < M)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  -- Values of gEnt M ℓ at endpoints ℓ/M and 1
  have hg_lo : gEnt M ℓ ((ℓ : ℝ) / (M : ℝ)) = 0 := by
    unfold gEnt
    have : (M : ℝ) * ((ℓ : ℝ) / (M : ℝ)) / (ℓ : ℝ) = 1 := by field_simp [ne_of_gt hM_pos, ne_of_gt hℓ_pos]
    rw [this, Real.logb_one, mul_zero]
  have hg_hi : gEnt M ℓ 1 = ((a : ℝ) - 1) / (a : ℝ) * Real.logb 2 (M : ℝ) := by
    unfold gEnt Real.logb
    have hM_eq : ((M : ℕ) : ℝ) = (ℓ : ℝ) ^ a := by dsimp [M]; push_cast; rfl
    rw [hM_eq, mul_one, Real.log_div (ne_of_gt (pow_pos hℓ_pos a)) (ne_of_gt hℓ_pos), Real.log_pow]
    field_simp [ne_of_gt ha_pos, ne_of_gt hlog2_pos]
  have hM_gt1 : 1 < M := by dsimp [M]; exact one_lt_pow₀ (by omega) (by omega)
  have hlogM_pos : 0 < Real.logb 2 (M : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast hM_gt1)) hlog2_pos
  have htarget_gt : 0 < R * Real.logb 2 (M : ℝ) := mul_pos hR0 hlogM_pos
  have htarget_lt : R * Real.logb 2 (M : ℝ) < gEnt M ℓ 1 := by
    rw [hg_hi]; exact mul_lt_mul_of_pos_right hR1 hlogM_pos
  -- Apply IVT on [ℓ/M, 1]
  have hlo_lt_hi : (ℓ : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr hℓ_lt_M
  have hcont : ContinuousOn (gEnt M ℓ) (Set.Icc ((ℓ : ℝ) / (M : ℝ)) 1) :=
    (gEnt_continuousOn M ℓ (by positivity) (by omega)).mono Set.Icc_subset_Ici_self
  have hmem : R * Real.logb 2 (M : ℝ) ∈ Set.Ioo (gEnt M ℓ ((ℓ : ℝ) / (M : ℝ))) (gEnt M ℓ 1) := by
    rw [hg_lo]; exact ⟨htarget_gt, htarget_lt⟩
  obtain ⟨u, ⟨hu_lo, hu_hi⟩, hu_eq⟩ := intermediate_value_Ioo (le_of_lt hlo_lt_hi) hcont hmem
  refine ⟨1 - u, ⟨by linarith, by linarith, ?_⟩, ?_⟩
  · dsimp only [M] at hu_eq; rw [sub_sub_cancel]; exact hu_eq
  intro ρ' ⟨hρ'0, hρ'1, hρ'eq⟩
  have hu'_lo : (ℓ : ℝ) / (M : ℝ) ≤ 1 - ρ' := by linarith
  have hmono := gEnt_strictMonoOn M ℓ (by positivity) (by omega)
  have heq : 1 - ρ' = u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hmono hu'_lo (le_of_lt hu_lo) hlt) (hρ'eq.trans hu_eq.symm)
    · exact ne_of_gt (hmono (le_of_lt hu_lo) hu'_lo hgt) (hρ'eq.trans hu_eq.symm)
  linarith

/-- The entropic BL radius `ρ_ent(R, ℓ, a)` (defined via `Classical.choose` on `(0, (a-1)/a)`). -/
def rhoEnt (R : ℝ) (ℓ a : ℕ) : ℝ :=
  if h : 2 ≤ ℓ ∧ 2 ≤ a ∧ 0 < R ∧ R < ((a : ℝ) - 1) / (a : ℝ) then
    (existsUnique_rhoEnt ℓ a h.1 h.2.1 R h.2.2.1 h.2.2.2).choose
  else 0

lemma rhoEnt_spec {ℓ a : ℕ} (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < ((a : ℝ) - 1) / (a : ℝ)) :
    0 < rhoEnt R ℓ a ∧
    rhoEnt R ℓ a < 1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) ∧
    gEnt (ℓ ^ a) ℓ (1 - rhoEnt R ℓ a) = R * Real.logb 2 ((ℓ ^ a : ℕ) : ℝ) := by
  unfold rhoEnt
  rw [dif_pos ⟨hℓ, ha, hR0, hR1⟩]
  exact (existsUnique_rhoEnt ℓ a hℓ ha R hR0 hR1).choose_spec.1

lemma rhoEnt_eq_of_eq {ℓ a : ℕ} (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < ((a : ℝ) - 1) / (a : ℝ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ))
    (heq : gEnt (ℓ ^ a) ℓ (1 - ρ) = R * Real.logb 2 ((ℓ ^ a : ℕ) : ℝ)) :
    rhoEnt R ℓ a = ρ := by
  have huniq := (existsUnique_rhoEnt ℓ a hℓ ha R hR0 hR1).choose_spec.2
  unfold rhoEnt; rw [dif_pos ⟨hℓ, ha, hR0, hR1⟩]
  exact (huniq ρ ⟨hρ0, hρ1, heq⟩).symm

/-- **Theorem 5, Part 3b (Asymptotic Entropic BL Lower Bound)**:
For all `ℓ, a ≥ 2` and `0 < R < (a - 1) / a`, `0 < rhoEnt R ℓ a ≤ rhoStar R ℓ a`. -/
theorem theorem_rhoStar_ge_rhoEnt (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    (R : ℝ) (hR0 : 0 < R) (hR1 : R < ((a : ℝ) - 1) / (a : ℝ)) :
    0 < rhoEnt R ℓ a ∧ rhoEnt R ℓ a ≤ rhoStar R ℓ a := by
  obtain ⟨hpos, hlt, heq⟩ := rhoEnt_spec hℓ ha hR0 hR1
  refine ⟨hpos, ?_⟩
  have hlt1 : rhoEnt R ℓ a < 1 := by
    have : (0 : ℝ) < (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) := by positivity
    linarith
  have hmin : min (rhoEnt R ℓ a) 1 = rhoEnt R ℓ a := min_eq_left (le_of_lt hlt1)
  rw [← hmin]
  apply le_rhoStar_of_forall_lt (le_of_lt hpos)
  intro ρ' hρ_pos hρ_lt hρ1
  let M := ℓ ^ a
  let ρ'' := max ρ' (rhoEnt R ℓ a / 2)
  have hρ''_pos : 0 < ρ'' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hρ''_lt : ρ'' < rhoEnt R ℓ a := max_lt hρ_lt (by linarith)
  have hρ''1 : ρ'' < 1 - (ℓ : ℝ) / (M : ℝ) := lt_trans hρ''_lt hlt
  have hgap : R * Real.logb 2 (M : ℝ) < gEnt M ℓ (1 - ρ'') := by
    have hltM : rhoEnt R ℓ a < 1 - (ℓ : ℝ) / (M : ℝ) := hlt
    rw [← heq]
    exact gEnt_strictMonoOn M ℓ (by positivity) (by omega)
      (show (ℓ : ℝ) / (M : ℝ) ≤ 1 - rhoEnt R ℓ a by linarith)
      (show (ℓ : ℝ) / (M : ℝ) ≤ 1 - ρ'' by linarith) (by linarith)
  let δ : ℝ := gEnt M ℓ (1 - ρ'') - R * Real.logb 2 (M : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let s₀ : ℕ := max (M - 1) (Nat.ceil ((M : ℝ) - 2 + ((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ) / δ) + 1)
  refine ⟨hρ_pos, hρ1, s₀, fun s hs => ?_⟩
  refine ⟨1, fun n _ F _ _ _ γ α hvalid => ?_⟩
  have hsM : M - 1 ≤ s := le_trans (le_max_left _ _) hs
  have hM2_pos : (0 : ℝ) < ((s + 2 - M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_gt : ((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ) / δ < ((s + 2 - M : ℕ) : ℝ) := by
    have h1 : (M : ℝ) - 2 + ((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ) / δ < (s : ℝ) := by
      have hceil := Nat.le_ceil ((M : ℝ) - 2 + ((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ) / δ)
      have hs2 : Nat.ceil ((M : ℝ) - 2 + ((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ) / δ) + 1 ≤ s :=
        le_trans (le_max_right _ _) hs
      have hs2r : (Nat.ceil ((M : ℝ) - 2 + ((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ) / δ) : ℝ) + 1 ≤ (s : ℝ) := by
        exact_mod_cast hs2
      linarith
    have hcast : ((s + 2 - M : ℕ) : ℝ) = (s : ℝ) + 2 - (M : ℝ) := by
      rw [Nat.cast_sub (by omega : M ≤ s + 2), Nat.cast_add]; norm_num
    linarith
  have hent : ((s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) * R * Real.logb 2 (M : ℝ) < gEnt M ℓ (1 - ρ'') := by
    have hcast : ((s + 2 - M : ℕ) : ℝ) = (s : ℝ) - ((M : ℝ) - 2) := by
      rw [Nat.cast_sub (by omega : M ≤ s + 2), Nat.cast_add]; push_cast; ring
    have hdiff : ((s : ℝ) / ((s + 2 - M : ℕ) : ℝ)) * R * Real.logb 2 (M : ℝ) - R * Real.logb 2 (M : ℝ) =
        (((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ)) / ((s + 2 - M : ℕ) : ℝ) := by
      field_simp [ne_of_gt hM2_pos]; rw [hcast]; ring
    have hlt_δ : (((M : ℝ) - 2) * R * Real.logb 2 (M : ℝ)) / ((s + 2 - M : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hM2_pos]
      have := (div_lt_iff₀ hδ_pos).mp hs_gt
      linarith
    dsimp [δ] at hlt_δ; linarith
  have hlr := theorem_entropic_finite_s hℓ ha hsM hR0 hρ''_pos hρ''1 hvalid hent
  intro Slist hSlist Mset hMdeg hMmiss
  refine hlr Slist hSlist Mset hMdeg fun f hf => le_trans (hMmiss f hf) ?_
  have : ρ' ≤ ρ'' := le_max_left _ _
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### 4. Exact `(2, 4)` Crossing at `(1/4, 1/2)` and Full-Range Envelope (eq. (19)) -/

/-- Exact value `rhoEnt (1/4) 2 4 = 1/2 = 7/8 - 3/2 * (1/4)`. -/
theorem rhoEnt_2_4_at_quarter :
    rhoEnt (1 / 4) 2 4 = 1 / 2 ∧ (7 : ℝ) / 8 - 3 / 2 * (1 / 4) = 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  apply rhoEnt_eq_of_eq (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold gEnt
  have h1 : ((2 ^ 4 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (4 : ℕ) * (1 - 1 / 2) / ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h1, h2, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- **Theorem 5, Part 3c (Strict Dominance on `(1/4, 3/4)` and Full-Range Envelope eq. (19))**:
1. For every `R ∈ (1/4, 3/4)`, `rhoEnt R 2 4 > 7/8 - 3/2 * R`.
2. For every `R ∈ (0, 3/4)`, `0 < max (7/8 - 3/2 * R) (rhoEnt R 2 4) ≤ rhoStar R 2 4`. -/
theorem theorem_24_full_range_envelope (R : ℝ) (hR0 : 0 < R) (hR1 : R < 3 / 4) :
    (1 / 4 < R → 7 / 8 - 3 / 2 * R < rhoEnt R 2 4) ∧
    0 < max (7 / 8 - 3 / 2 * R) (rhoEnt R 2 4) ∧
    max (7 / 8 - 3 / 2 * R) (rhoEnt R 2 4) ≤ rhoStar R 2 4 := by
  have hcomb := theorem_rhoStar_2_4_comb_lb R hR0 hR1
  have ⟨hent_pos, hent_le⟩ := theorem_rhoStar_ge_rhoEnt 2 4 (by omega) (by omega) R hR0 (by norm_num; exact hR1)
  refine ⟨?_, lt_of_lt_of_le hent_pos (le_max_right _ _), max_le hcomb hent_le⟩
  intro hR_gt
  by_cases hcomb_nonpos : 7 / 8 - 3 / 2 * R ≤ 0
  · linarith
  · -- Now 1/4 < R < 7/12, so u := 1 - (7/8 - 3/2 * R) = 1/8 + 3/2 * R ∈ (1/2, 1)!
    -- We want gEnt 16 2 u > 4 * R = gEnt 16 2 (1 - rhoEnt R 2 4), since gEnt is strictly increasing!
    -- Wait: u = 1/8 + 3/2 * R > 1/2, and R(u) = (1/4) * u * log_2(8 * u) is STRICTLY CONVEX on [1/8, 1]
    -- with R(1/8) = 0 and R(1/2) = 1/4!
    -- Secant line through (1/8, 0) and (1/2, 1/4) has value (2/3) * (u - 1/8) = R!
    -- By strict convexity of R(u), for every u > 1/2, R(u) > secant(u) = R!
    -- Hence gEnt 16 2 u = 4 * R(u) > 4 * R = gEnt 16 2 (1 - rhoEnt R 2 4), so u > 1 - rhoEnt R 2 4,
    -- i.e. rhoEnt R 2 4 > 1 - u = 7/8 - 3/2 * R!
    let u : ℝ := 1 - (7 / 8 - 3 / 2 * R)
    have hu_gt : 1 / 2 < u := by dsimp [u]; linarith
    have hu_lt1 : u < 1 := by dsimp [u]; linarith
    -- Prove strict inequality gEnt 16 2 u > 4 * R via strict convexity of x ↦ x * log x on (0, ∞)!
    -- Specifically, write 1/2 = (1 - t) * (1/8) + t * u with t = (3/8) / (u - 1/8) ∈ (0, 1):
    let t : ℝ := (3 / 8) / (u - 1 / 8)
    have ht0 : 0 < t := div_pos (by norm_num) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb_pt : (1 - t) * (1 / 8 : ℝ) + t * u = 1 / 2 := by
      dsimp [t]; have hne : u - 1 / 8 ≠ 0 := by linarith
      rw [show (1 - (3 / 8 : ℝ) / (u - 1 / 8)) * (1 / 8) + (3 / 8) / (u - 1 / 8) * u =
          1 / 8 + (3 / 8) * ((u - 1 / 8) / (u - 1 / 8)) by ring]
      rw [div_self hne]; norm_num
    -- Direct 5-line proof of strict convexity of x ↦ x * log x at (1/8, u) via log y < y - 1:
    have hstrict : (1 / 2 : ℝ) * Real.log (1 / 2) <
        (1 - t) * ((1 / 8 : ℝ) * Real.log (1 / 8)) + t * (u * Real.log u) := by
      have h1 : Real.log ((1 / 2 : ℝ) / (1 / 8 : ℝ)) < (1 / 2 : ℝ) / (1 / 8 : ℝ) - 1 :=
        Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      have h2 : Real.log ((1 / 2 : ℝ) / u) < (1 / 2 : ℝ) / u - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos (by norm_num) (by linarith))
          (ne_of_lt ((div_lt_one (by linarith)).mpr hu_gt))
      rw [Real.log_div (by norm_num) (by norm_num)] at h1
      rw [Real.log_div (by norm_num) (by linarith)] at h2
      have hm1 := mul_lt_mul_of_pos_left h1 (mul_pos (by linarith : 0 < 1 - t) (by norm_num : (0 : ℝ) < 1 / 8))
      have hm2 := mul_lt_mul_of_pos_left h2 (mul_pos ht0 (by linarith : 0 < u))
      have hdiv2 : u * ((1 / 2 : ℝ) / u - 1) = 1 / 2 - u := by field_simp [show u ≠ 0 by linarith]
      have hsum_rhs : (1 - t) * (1 / 8 : ℝ) * ((1 / 2 : ℝ) / (1 / 8 : ℝ) - 1) +
          t * u * ((1 / 2 : ℝ) / u - 1) = 0 := by
        have h1' : (1 / 8 : ℝ) * ((1 / 2 : ℝ) / (1 / 8 : ℝ) - 1) = 3 / 8 := by norm_num
        calc (1 - t) * (1 / 8 : ℝ) * ((1 / 2 : ℝ) / (1 / 8 : ℝ) - 1) +
              t * u * ((1 / 2 : ℝ) / u - 1)
            = (1 - t) * ((1 / 8 : ℝ) * ((1 / 2 : ℝ) / (1 / 8 : ℝ) - 1)) +
              t * (u * ((1 / 2 : ℝ) / u - 1)) := by ring
          _ = (1 - t) * (3 / 8) + t * (1 / 2 - u) := by rw [h1', hdiv2]
          _ = 1 / 2 - ((1 - t) * (1 / 8) + t * u) := by ring
          _ = 0 := by rw [hcomb_pt]; ring
      have hsum_lhs : (1 - t) * (1 / 8 : ℝ) * (Real.log (1 / 2) - Real.log (1 / 8)) +
          t * u * (Real.log (1 / 2) - Real.log u) =
          (1 / 2 : ℝ) * Real.log (1 / 2) - ((1 - t) * ((1 / 8 : ℝ) * Real.log (1 / 8)) + t * (u * Real.log u)) := by
        calc (1 - t) * (1 / 8 : ℝ) * (Real.log (1 / 2) - Real.log (1 / 8)) +
              t * u * (Real.log (1 / 2) - Real.log u)
            = ((1 - t) * (1 / 8 : ℝ) + t * u) * Real.log (1 / 2) -
              ((1 - t) * ((1 / 8 : ℝ) * Real.log (1 / 8)) + t * (u * Real.log u)) := by ring
          _ = _ := by rw [hcomb_pt]
      linarith
    -- Translate strict convexity of x * log x into gEnt 16 2 (1/2) < (1 - t) * gEnt 16 2 (1/8) + t * gEnt 16 2 u
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hg_rew : ∀ x > 0, gEnt 16 2 x = (x * Real.log x + x * Real.log 8) / Real.log 2 := by
      intro x hx
      rw [gEnt_eq_log_div]
      have harg : ((16 : ℕ) : ℝ) * x / ((2 : ℕ) : ℝ) = x * 8 := by norm_num; ring
      rw [harg, Real.log_mul (ne_of_gt hx) (by norm_num)]; ring
    have hg_half : gEnt 16 2 (1 / 2) = 1 := by
      unfold gEnt
      have harg : ((16 : ℕ) : ℝ) * (1 / 2) / ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [harg, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have hg_eighth : gEnt 16 2 (1 / 8) = 0 := by
      unfold gEnt
      have harg : ((16 : ℕ) : ℝ) * (1 / 8) / ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [harg, Real.logb_one, mul_zero]
    have hg_strict : gEnt 16 2 (1 / 2) < (1 - t) * gEnt 16 2 (1 / 8) + t * gEnt 16 2 u := by
      rw [hg_rew (1 / 2) (by norm_num), hg_rew (1 / 8) (by norm_num), hg_rew u (by linarith)]
      have hlin : (1 / 2 : ℝ) * Real.log 8 = (1 - t) * ((1 / 8 : ℝ) * Real.log 8) + t * (u * Real.log 8) := by
        rw [← hcomb_pt]; ring
      have hnum : (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log 8 <
          (1 - t) * ((1 / 8 : ℝ) * Real.log (1 / 8) + (1 / 8 : ℝ) * Real.log 8) +
          t * (u * Real.log u + u * Real.log 8) := by linarith
      have hdiv := div_lt_div_of_pos_right hnum hlog2_pos
      have hrhs : ((1 - t) * ((1 / 8 : ℝ) * Real.log (1 / 8) + (1 / 8 : ℝ) * Real.log 8) +
          t * (u * Real.log u + u * Real.log 8)) / Real.log 2 =
          (1 - t) * (((1 / 8 : ℝ) * Real.log (1 / 8) + (1 / 8 : ℝ) * Real.log 8) / Real.log 2) +
          t * ((u * Real.log u + u * Real.log 8) / Real.log 2) := by ring
      linarith
    rw [hg_half, hg_eighth, mul_zero, zero_add] at hg_strict
    have h4R_eq : 1 / t = 4 * R := by
      dsimp [t, u]; field_simp [show R ≠ 0 by linarith]; ring
    have hgt_4R : 4 * R < gEnt 16 2 u := by
      have h1 := (div_lt_iff₀ ht0).mpr (by linarith : 1 < gEnt 16 2 u * t)
      linarith
    -- Now compare with gEnt 16 2 (1 - rhoEnt R 2 4) = R * log_2 16 = 4 * R!
    have hspec := (rhoEnt_spec (by omega : 2 ≤ 2) (by omega : 2 ≤ 4) hR0 (by norm_num; exact hR1))
    have hlog16 : Real.logb 2 ((2 ^ 4 : ℕ) : ℝ) = 4 := by
      have : ((2 ^ 4 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have htarget : gEnt 16 2 (1 - rhoEnt R 2 4) = 4 * R := by
      have h := hspec.2.2; rw [hlog16] at h; norm_num at h ⊢; linarith
    have hu_gt_ent : 1 - rhoEnt R 2 4 < u := by
      by_contra hle; push Not at hle
      have hmono := (gEnt_strictMonoOn 16 2 (by norm_num) (by norm_num)).monotoneOn
        (by dsimp [u]; norm_num; linarith : (2 : ℝ) / (16 : ℝ) ≤ u)
        (by have := hspec.2.1; norm_num at this ⊢; linarith : (2 : ℝ) / (16 : ℝ) ≤ 1 - rhoEnt R 2 4) hle
      linarith
    dsimp [u] at hu_gt_ent; linarith

end EntropicFRS

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
