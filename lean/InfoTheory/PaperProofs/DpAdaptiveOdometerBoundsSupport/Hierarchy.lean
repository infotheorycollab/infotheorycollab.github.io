import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Model

/-!
# Proposition 1: Four-Tier Odometer Hierarchy and Operational Semantics of (D2)

Formalizes `prop:hierarchy` from `main.tex`:
- `(D1) ⇒ (D3) ⇒ (D2) ⇒ Truncated-View`
- `(D1) ⇔ (D3)` for pure-DP adversaries (`δᵢ ≡ 0`)
- Operational property (i): every `(D2)` odometer yields a valid `(ε_g, δ_g)`-DP filter
  simultaneously across all `ε_g ≥ 0`
- Operational property (ii): `(D2)` is closed under arbitrary post-processing
  `Z = f(Y_{1:τ}, U_τ)` preserving `U_τ`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-! ## Basic properties of `CoupledAdversary` -/

lemma coupledP_nonneg {A : AdaptiveAdversary} (C : CoupledAdversary A) (g : List (ℕ × Bool)) :
    0 ≤ coupledP C g := by
  induction g with
  | nil => exact zero_le_one
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    simp only [coupledP]
    apply mul_nonneg ih
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (A.param _).delta_lt_one)) ((C.decomp _).p'.nonneg y)
    · exact mul_nonneg (A.param _).delta_nonneg ((C.decomp _).rp.nonneg y)

lemma coupledQ_nonneg {A : AdaptiveAdversary} (C : CoupledAdversary A) (g : List (ℕ × Bool)) :
    0 ≤ coupledQ C g := by
  induction g with
  | nil => exact zero_le_one
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    simp only [coupledQ]
    apply mul_nonneg ih
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (A.param _).delta_lt_one)) ((C.decomp _).q'.nonneg y)
    · exact mul_nonneg (A.param _).delta_nonneg ((C.decomp _).rq.nonneg y)

lemma pureTransP_nonneg {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    0 ≤ pureTransP C h := by
  induction h with
  | nil => exact zero_le_one
  | cons y h ih => exact mul_nonneg ih ((C.decomp h).p'.nonneg y)

lemma pureTransQ_nonneg {A : AdaptiveAdversary} (C : CoupledAdversary A) (h : List ℕ) :
    0 ≤ pureTransQ C h := by
  induction h with
  | nil => exact zero_le_one
  | cons y h ih => exact mul_nonneg ih ((C.decomp h).q'.nonneg y)

/-- On `G_t` (`allGood g = true`), `coupledP` factors as `schedSurv * pureTransP`. -/
lemma coupledP_of_allGood {A : AdaptiveAdversary} (C : CoupledAdversary A)
    {g : List (ℕ × Bool)} (hg : allGood g = true) :
    coupledP C g = schedSurv (sched A (g.map Prod.fst)) * pureTransP C (g.map Prod.fst) := by
  induction g with
  | nil => simp [coupledP, sched, schedSurv, pureTransP]
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    simp only [allGood, List.all_cons, Bool.and_eq_true] at hg
    have hb : b = true := hg.1
    subst hb
    simp only [coupledP, ↓reduceIte, List.map_cons, sched, schedSurv_append, pureTransP]
    rw [ih hg.2]
    simp only [schedSurv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring

/-- On `G_t` (`allGood g = true`), `coupledQ` factors as `schedSurv * pureTransQ`. -/
lemma coupledQ_of_allGood {A : AdaptiveAdversary} (C : CoupledAdversary A)
    {g : List (ℕ × Bool)} (hg : allGood g = true) :
    coupledQ C g = schedSurv (sched A (g.map Prod.fst)) * pureTransQ C (g.map Prod.fst) := by
  induction g with
  | nil => simp [coupledQ, sched, schedSurv, pureTransQ]
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    simp only [allGood, List.all_cons, Bool.and_eq_true] at hg
    have hb : b = true := hg.1
    subst hb
    simp only [coupledQ, ↓reduceIte, List.map_cons, sched, schedSurv_append, pureTransQ]
    rw [ih hg.2]
    simp only [schedSurv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring

lemma coupledPrivLoss_le_iff {A : AdaptiveAdversary} (C : CoupledAdversary A)
    {h : List ℕ} {u : ENNReal} (hu : u ≠ ⊤)
    (hle : ¬ (coupledPrivLoss C h > (u : EReal))) :
    pureTransP C h ≤ Real.exp u.toReal * pureTransQ C h := by
  have hcast : (u : EReal) = (u.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hu]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hcast] at hle
  by_cases hp : pureTransP C h = 0
  · rw [hp]; exact mul_nonneg (Real.exp_nonneg _) (pureTransQ_nonneg C h)
  · have hppos : 0 < pureTransP C h := lt_of_le_of_ne (pureTransP_nonneg C h) (Ne.symm hp)
    by_cases hq : pureTransQ C h = 0
    · exfalso; apply hle
      simp [coupledPrivLoss, hp, hq]
    · have hqpos : 0 < pureTransQ C h := lt_of_le_of_ne (pureTransQ_nonneg C h) (Ne.symm hq)
      simp only [coupledPrivLoss, hp, hq, ↓reduceIte, gt_iff_lt, EReal.coe_lt_coe_iff, not_lt] at hle
      rw [Real.log_le_iff_le_exp (div_pos hppos hqpos), div_le_iff₀ hqpos] at hle
      exact hle

/-! ## `(D1) ⇒ (D3)` via the Lifted Adversary -/

/-- Lifted output distributions on `ℕ`:
- `3*y` encodes `(y, E = 1, ∅)` (pure component)
- `3*y + 1` encodes `(y, E = 0, ⊤)` (`P`-only failure atom)
- `3*y + 2` encodes `(y, E = 0, ⊥)` (`Q`-only failure atom). -/
noncomputable def liftDistP {ε δ : ℝ} {p q : FinDist} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (d : PureDecomp ε δ p q) : FinDist where
  supp := (d.p'.supp.image (fun y => 3 * y)) ∪ (d.rp.supp.image (fun y => 3 * y + 1))
  pmf n :=
    if n % 3 = 0 then (1 - δ) * d.p'.pmf (n / 3)
    else if n % 3 = 1 then δ * d.rp.pmf (n / 3)
    else 0
  nonneg n := by
    split_ifs
    · exact mul_nonneg (by linarith) (d.p'.nonneg _)
    · exact mul_nonneg hδ0 (d.rp.nonneg _)
    · exact le_rfl
  zero_of_not_mem n hn := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
    split_ifs with h0 h1
    · have hnd : n / 3 ∉ d.p'.supp := fun h => hn.1 (n / 3) h (by omega)
      simp [d.p'.zero_of_not_mem _ hnd]
    · have hnd : n / 3 ∉ d.rp.supp := fun h => hn.2 (n / 3) h (by omega)
      simp [d.rp.zero_of_not_mem _ hnd]
    · rfl
  sum_eq_one := by
    rw [Finset.sum_union]
    · rw [Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega)]
      have h1 : ∑ y ∈ d.p'.supp,
          (if 3 * y % 3 = 0 then (1 - δ) * d.p'.pmf (3 * y / 3)
           else if 3 * y % 3 = 1 then δ * d.rp.pmf (3 * y / 3) else 0) = 1 - δ := by
        have : ∀ y, 3 * y % 3 = 0 ∧ 3 * y / 3 = y := fun y => ⟨by omega, by omega⟩
        simp only [fun y => (this y).1, fun y => (this y).2, ↓reduceIte, ← Finset.mul_sum,
          d.p'.sum_eq_one, mul_one]
      have h2 : ∑ y ∈ d.rp.supp,
          (if (3 * y + 1) % 3 = 0 then (1 - δ) * d.p'.pmf ((3 * y + 1) / 3)
           else if (3 * y + 1) % 3 = 1 then δ * d.rp.pmf ((3 * y + 1) / 3) else 0) = δ := by
        have : ∀ y, (3 * y + 1) % 3 = 1 ∧ (3 * y + 1) / 3 = y := fun y => ⟨by omega, by omega⟩
        simp only [fun y => (this y).1, fun y => (this y).2, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, ← Finset.mul_sum, d.rp.sum_eq_one, mul_one]
      linarith
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_image] at hn1 hn2
      rcases hn1 with ⟨a, _, rfl⟩
      rcases hn2 with ⟨b, _, h⟩
      omega

noncomputable def liftDistQ {ε δ : ℝ} {p q : FinDist} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (d : PureDecomp ε δ p q) : FinDist where
  supp := (d.q'.supp.image (fun y => 3 * y)) ∪ (d.rq.supp.image (fun y => 3 * y + 2))
  pmf n :=
    if n % 3 = 0 then (1 - δ) * d.q'.pmf (n / 3)
    else if n % 3 = 2 then δ * d.rq.pmf (n / 3)
    else 0
  nonneg n := by
    split_ifs
    · exact mul_nonneg (by linarith) (d.q'.nonneg _)
    · exact mul_nonneg hδ0 (d.rq.nonneg _)
    · exact le_rfl
  zero_of_not_mem n hn := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
    split_ifs with h0 h2
    · have hnd : n / 3 ∉ d.q'.supp := fun h => hn.1 (n / 3) h (by omega)
      simp [d.q'.zero_of_not_mem _ hnd]
    · have hnd : n / 3 ∉ d.rq.supp := fun h => hn.2 (n / 3) h (by omega)
      simp [d.rq.zero_of_not_mem _ hnd]
    · rfl
  sum_eq_one := by
    rw [Finset.sum_union]
    · rw [Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega)]
      have h1 : ∑ y ∈ d.q'.supp,
          (if 3 * y % 3 = 0 then (1 - δ) * d.q'.pmf (3 * y / 3)
           else if 3 * y % 3 = 2 then δ * d.rq.pmf (3 * y / 3) else 0) = 1 - δ := by
        have : ∀ y, 3 * y % 3 = 0 ∧ 3 * y / 3 = y := fun y => ⟨by omega, by omega⟩
        simp only [fun y => (this y).1, fun y => (this y).2, ↓reduceIte, ← Finset.mul_sum,
          d.q'.sum_eq_one, mul_one]
      have h2 : ∑ y ∈ d.rq.supp,
          (if (3 * y + 2) % 3 = 0 then (1 - δ) * d.q'.pmf ((3 * y + 2) / 3)
           else if (3 * y + 2) % 3 = 2 then δ * d.rq.pmf ((3 * y + 2) / 3) else 0) = δ := by
        have : ∀ y, (3 * y + 2) % 3 = 2 ∧ (3 * y + 2) / 3 = y := fun y => ⟨by omega, by omega⟩
        simp only [fun y => (this y).1, fun y => (this y).2, ↓reduceIte,
          show (2 : ℕ) ≠ 0 by decide, ← Finset.mul_sum, d.rq.sum_eq_one, mul_one]
      linarith
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_image] at hn1 hn2
      rcases hn1 with ⟨a, _, rfl⟩
      rcases hn2 with ⟨b, _, h⟩
      omega

lemma liftDist_isDP {ε δ : ℝ} {p q : FinDist} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (d : PureDecomp ε δ p q) :
    IsDP ε δ (liftDistP hδ0 hδ1 d) (liftDistQ hδ0 hδ1 d) := by
  have hpure := (isDP_zero_iff ε d.p' d.q').mp d.pureDP
  rw [isDP_iff_forall_event]
  constructor
  · intro S
    have hle : ∀ n, (liftDistP hδ0 hδ1 d).pmf n ≤
        Real.exp ε * (liftDistQ hδ0 hδ1 d).pmf n +
        (if n % 3 = 1 then δ * d.rp.pmf (n / 3) else 0) := by
      intro n
      simp only [liftDistP, liftDistQ]
      by_cases h0 : n % 3 = 0
      · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, add_zero]
        have := (hpure (n / 3)).1
        have h1m : 0 ≤ 1 - δ := by linarith
        nlinarith
      · by_cases h1 : n % 3 = 1
        · simp [h1]
        · simp only [h0, h1, ↓reduceIte, add_zero]
          split_ifs
          · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hδ0 (d.rq.nonneg _))
          · simp
    calc (liftDistP hδ0 hδ1 d).prob S
        ≤ ∑ n ∈ S, (Real.exp ε * (liftDistQ hδ0 hδ1 d).pmf n +
            if n % 3 = 1 then δ * d.rp.pmf (n / 3) else 0) :=
          Finset.sum_le_sum (fun n _ => hle n)
      _ = Real.exp ε * (liftDistQ hδ0 hδ1 d).prob S +
            ∑ n ∈ S, (if n % 3 = 1 then δ * d.rp.pmf (n / 3) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ Real.exp ε * (liftDistQ hδ0 hδ1 d).prob S + δ := by
          gcongr
          let T := d.rp.supp.image (fun y => 3 * y + 1)
          calc ∑ n ∈ S, (if n % 3 = 1 then δ * d.rp.pmf (n / 3) else 0)
              ≤ ∑ n ∈ S ∪ T, (if n % 3 = 1 then δ * d.rp.pmf (n / 3) else 0) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                intro n _ _; split_ifs
                · exact mul_nonneg hδ0 (d.rp.nonneg _)
                · exact le_rfl
            _ = ∑ n ∈ T, (if n % 3 = 1 then δ * d.rp.pmf (n / 3) else 0) := by
                symm
                apply Finset.sum_subset Finset.subset_union_right
                intro n _ hn
                split_ifs with h1
                · have : n / 3 ∉ d.rp.supp := fun h => hn (Finset.mem_image.mpr ⟨n / 3, h, by omega⟩)
                  simp [d.rp.zero_of_not_mem _ this]
                · rfl
            _ = δ := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
                have : ∀ y, (3 * y + 1) % 3 = 1 ∧ (3 * y + 1) / 3 = y := fun y => ⟨by omega, by omega⟩
                simp only [fun y => (this y).1, fun y => (this y).2, ↓reduceIte,
                  ← Finset.mul_sum, d.rp.sum_eq_one, mul_one]
  · intro S
    have hle : ∀ n, (liftDistQ hδ0 hδ1 d).pmf n ≤
        Real.exp ε * (liftDistP hδ0 hδ1 d).pmf n +
        (if n % 3 = 2 then δ * d.rq.pmf (n / 3) else 0) := by
      intro n
      simp only [liftDistP, liftDistQ]
      by_cases h0 : n % 3 = 0
      · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, add_zero]
        have := (hpure (n / 3)).2
        have h1m : 0 ≤ 1 - δ := by linarith
        nlinarith
      · by_cases h2 : n % 3 = 2
        · simp [h2]
        · simp only [h0, h2, ↓reduceIte, add_zero]
          split_ifs
          · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hδ0 (d.rp.nonneg _))
          · simp
    calc (liftDistQ hδ0 hδ1 d).prob S
        ≤ ∑ n ∈ S, (Real.exp ε * (liftDistP hδ0 hδ1 d).pmf n +
            if n % 3 = 2 then δ * d.rq.pmf (n / 3) else 0) :=
          Finset.sum_le_sum (fun n _ => hle n)
      _ = Real.exp ε * (liftDistP hδ0 hδ1 d).prob S +
            ∑ n ∈ S, (if n % 3 = 2 then δ * d.rq.pmf (n / 3) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ Real.exp ε * (liftDistP hδ0 hδ1 d).prob S + δ := by
          gcongr
          let T := d.rq.supp.image (fun y => 3 * y + 2)
          calc ∑ n ∈ S, (if n % 3 = 2 then δ * d.rq.pmf (n / 3) else 0)
              ≤ ∑ n ∈ S ∪ T, (if n % 3 = 2 then δ * d.rq.pmf (n / 3) else 0) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                intro n _ _; split_ifs
                · exact mul_nonneg hδ0 (d.rq.nonneg _)
                · exact le_rfl
            _ = ∑ n ∈ T, (if n % 3 = 2 then δ * d.rq.pmf (n / 3) else 0) := by
                symm
                apply Finset.sum_subset Finset.subset_union_right
                intro n _ hn
                split_ifs with h2
                · have : n / 3 ∉ d.rq.supp := fun h => hn (Finset.mem_image.mpr ⟨n / 3, h, by omega⟩)
                  simp [d.rq.zero_of_not_mem _ this]
                · rfl
            _ = δ := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
                have : ∀ y, (3 * y + 2) % 3 = 2 ∧ (3 * y + 2) / 3 = y := fun y => ⟨by omega, by omega⟩
                simp only [fun y => (this y).1, fun y => (this y).2, ↓reduceIte,
                  ← Finset.mul_sum, d.rq.sum_eq_one, mul_one]

/-- The lifted adversary of Proposition 1 (`(D1) ⇒ (D3)`). -/
noncomputable def liftAdv (A : AdaptiveAdversary) (C : CoupledAdversary A) : AdaptiveAdversary where
  param hL := A.param (hL.map (· / 3))
  p hL := liftDistP (A.param (hL.map (· / 3))).delta_nonneg
            (A.param (hL.map (· / 3))).delta_lt_one (C.decomp (hL.map (· / 3)))
  q hL := liftDistQ (A.param (hL.map (· / 3))).delta_nonneg
            (A.param (hL.map (· / 3))).delta_lt_one (C.decomp (hL.map (· / 3)))
  isDP _ := liftDist_isDP _ _ _

/-- Embed an augmented history `g` into the lifted `P`-transcript space. -/
def toLiftedP (g : List (ℕ × Bool)) : List ℕ :=
  g.map (fun xb => if xb.2 then 3 * xb.1 else 3 * xb.1 + 1)

lemma toLiftedP_decode (g : List (ℕ × Bool)) :
    (toLiftedP g).map (· / 3) = g.map Prod.fst := by
  induction g with
  | nil => rfl
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    change ((if b then 3 * y else 3 * y + 1) / 3) :: (toLiftedP g).map (· / 3) = y :: g.map Prod.fst
    rw [ih]
    cases b <;> simp [show (3 * y) / 3 = y by omega, show (3 * y + 1) / 3 = y by omega]

lemma toLiftedP_injective : Function.Injective toLiftedP := by
  intro g₁ g₂ h
  induction g₁ generalizing g₂ with
  | nil =>
    cases g₂ with
    | nil => rfl
    | cons _ _ => simp [toLiftedP] at h
  | cons x₁ g₁ ih =>
    cases g₂ with
    | nil => simp [toLiftedP] at h
    | cons x₂ g₂ =>
      simp only [toLiftedP, List.map_cons, List.cons.injEq] at h
      have htail := ih h.2
      rcases x₁ with ⟨y₁, b₁⟩; rcases x₂ with ⟨y₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp at h
      · exact congrArg₂ List.cons (by ext <;> [omega; rfl]) htail
      · omega
      · omega
      · exact congrArg₂ List.cons (by ext <;> [omega; rfl]) htail

lemma sched_liftAdv_toLiftedP (A : AdaptiveAdversary) (C : CoupledAdversary A)
    (g : List (ℕ × Bool)) :
    sched (liftAdv A C) (toLiftedP g) = sched A (g.map Prod.fst) := by
  induction g with
  | nil => rfl
  | cons xb g ih =>
    change sched (liftAdv A C) (toLiftedP g) ++ [A.param ((toLiftedP g).map (· / 3))] =
      sched A (g.map Prod.fst) ++ [A.param (g.map Prod.fst)]
    rw [ih, toLiftedP_decode]

lemma transP_liftAdv_toLiftedP (A : AdaptiveAdversary) (C : CoupledAdversary A)
    (g : List (ℕ × Bool)) :
    transP (liftAdv A C) (toLiftedP g) = coupledP C g := by
  induction g with
  | nil => rfl
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    change transP (liftAdv A C) (toLiftedP g) *
        ((liftAdv A C).p (toLiftedP g)).pmf (if b then 3 * y else 3 * y + 1) =
      coupledP C g * (if b then (1 - (A.param (g.map Prod.fst)).delta) * (C.decomp (g.map Prod.fst)).p'.pmf y
        else (A.param (g.map Prod.fst)).delta * (C.decomp (g.map Prod.fst)).rp.pmf y)
    rw [ih]
    congr 1
    simp only [liftAdv, liftDistP]
    rw [toLiftedP_decode]
    cases b
    · simp [show (3 * y + 1) % 3 = 1 by omega, show (3 * y + 1) / 3 = y by omega]
    · simp [show (3 * y) % 3 = 0 by omega, show (3 * y) / 3 = y by omega]

lemma transQ_liftAdv_toLiftedP_allGood (A : AdaptiveAdversary) (C : CoupledAdversary A)
    {g : List (ℕ × Bool)} (hg : allGood g = true) :
    transQ (liftAdv A C) (toLiftedP g) =
      schedSurv (sched A (g.map Prod.fst)) * pureTransQ C (g.map Prod.fst) := by
  rw [← coupledQ_of_allGood C hg]
  induction g with
  | nil => rfl
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    simp only [allGood, List.all_cons, Bool.and_eq_true] at hg
    have hb : b = true := hg.1
    subst hb
    change transQ (liftAdv A C) (toLiftedP g) * ((liftAdv A C).q (toLiftedP g)).pmf (3 * y) =
      coupledQ C g * ((1 - (A.param (g.map Prod.fst)).delta) * (C.decomp (g.map Prod.fst)).q'.pmf y)
    rw [ih hg.2]
    congr 1
    simp only [liftAdv, liftDistQ]
    rw [toLiftedP_decode]
    simp [show (3 * y) % 3 = 0 by omega, show (3 * y) / 3 = y by omega]

lemma transQ_liftAdv_toLiftedP_not_allGood (A : AdaptiveAdversary) (C : CoupledAdversary A)
    {g : List (ℕ × Bool)} (hg : allGood g = false) :
    transQ (liftAdv A C) (toLiftedP g) = 0 := by
  induction g with
  | nil => simp [allGood] at hg
  | cons xb g ih =>
    rcases xb with ⟨y, b⟩
    simp only [allGood, List.all_cons, Bool.and_eq_false_iff] at hg
    change transQ (liftAdv A C) (toLiftedP g) *
      ((liftAdv A C).q (toLiftedP g)).pmf (if b then 3 * y else 3 * y + 1) = 0
    rcases hg with hb | htail
    · subst hb
      simp only [liftAdv, toLiftedP_decode, liftDistQ, Bool.false_eq_true, ↓reduceIte]
      simp [show (3 * y + 1) % 3 = 1 by omega]
    · rw [ih htail, zero_mul]

lemma toLiftedP_mem_histSupp_of_pos (A : AdaptiveAdversary) (C : CoupledAdversary A)
    {T : ℕ} {g : List (ℕ × Bool)} (hlen : g.length = T) (hpos : 0 < coupledP C g) :
    toLiftedP g ∈ histSupp (liftAdv A C) T := by
  by_contra hnot
  have hlenL : (toLiftedP g).length = T := by simp [toLiftedP, hlen]
  have hz := transP_zero_of_not_mem_histSupp hlenL hnot
  rw [transP_liftAdv_toLiftedP] at hz
  linarith

lemma coupledSupp_length {A : AdaptiveAdversary} (C : CoupledAdversary A) {T : ℕ}
    {g : List (ℕ × Bool)} (hg : g ∈ coupledSupp C T) : g.length = T := by
  induction T generalizing g with
  | zero => simp [coupledSupp] at hg; simp [hg]
  | succ T ih =>
    simp only [coupledSupp, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at hg
    rcases hg with ⟨g', hg', ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩⟩ <;> simp [ih hg']

/-- **Proposition 1 (Part 1): `(D1) ⇒ (D3)`.** -/
theorem d1_implies_d3 {δ_g : ℝ} {U : Odometer} (hD1 : D1ValidOneSided δ_g U) :
    D3Valid δ_g U := by
  intro A
  let C : CoupledAdversary A :=
    ⟨fun h => pureDecomp_exists (A.param h).eps_nonneg (A.param h).delta_nonneg
                (A.param h).delta_lt_one (A.isDP h)⟩
  refine ⟨C, fun T => ?_⟩
  let badD3 := (coupledSupp C T).filter (fun g =>
    ∃ t ∈ Finset.Icc 1 T,
      let gt := g.drop (T - t)
      let ht := gt.map Prod.fst
      U (sched A ht) ≠ ⊤ ∧
        (allGood gt = false ∨ coupledPrivLoss C ht > (U (sched A ht) : EReal)))
  let badD3Pos := badD3.filter (fun g => 0 < coupledP C g)
  let badD1 := (histSupp (liftAdv A C) T).filter (fun h =>
    ∃ t ∈ Finset.Icc 1 T,
      privLoss (liftAdv A C) (h.drop (T - t)) >
        (U (sched (liftAdv A C) (h.drop (T - t))) : EReal))
  have hsum_eq : ∑ g ∈ badD3, coupledP C g = ∑ g ∈ badD3Pos, coupledP C g := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro g hg hnot
    simp only [badD3Pos, Finset.mem_filter, not_and, not_lt] at hnot
    exact le_antisymm (hnot hg) (coupledP_nonneg C g)
  rw [hsum_eq]
  have himg : badD3Pos.image toLiftedP ⊆ badD1 := by
    intro hL hhL
    simp only [Finset.mem_image] at hhL
    rcases hhL with ⟨g, hg, rfl⟩
    simp only [badD3Pos, badD3, Finset.mem_filter] at hg
    rcases hg with ⟨⟨hgSupp, ⟨t, ht, hUfin, hbad⟩⟩, hgPos⟩
    have hlen : g.length = T := coupledSupp_length C hgSupp
    simp only [badD1, Finset.mem_filter]
    refine ⟨toLiftedP_mem_histSupp_of_pos A C hlen hgPos, t, ht, ?_⟩
    have hdrop : (toLiftedP g).drop (T - t) = toLiftedP (g.drop (T - t)) := by
      simp [toLiftedP, List.map_drop]
    rw [hdrop, sched_liftAdv_toLiftedP]
    have hgtPos : 0 < transP (liftAdv A C) (toLiftedP (g.drop (T - t))) := by
      rw [transP_liftAdv_toLiftedP]
      -- `coupledP C g > 0` implies `coupledP C (g.drop k) > 0`
      have hdrop_pos : ∀ k (g' : List (ℕ × Bool)), 0 < coupledP C g' → 0 < coupledP C (g'.drop k) := by
        intro k
        induction k with
        | zero => intro g' h'; simpa using h'
        | succ k ihk =>
          intro g' h'
          cases g' with
          | nil => simp [coupledP]
          | cons xb g'' =>
            simp only [List.drop_succ_cons]
            apply ihk
            simp only [coupledP] at h'
            by_contra hle
            have hz : coupledP C g'' = 0 := le_antisymm (not_lt.mp hle) (coupledP_nonneg C g'')
            rw [hz, zero_mul] at h'
            exact lt_irrefl _ h'
      exact hdrop_pos (T - t) g hgPos
    rcases hbad with hnotGood | hloss
    · -- `allGood gt = false`: `transQ = 0`, so `privLoss = ⊤ > U`
      rw [privLoss_gt_iff hgtPos]
      refine ⟨hUfin, ?_⟩
      rw [transQ_liftAdv_toLiftedP_not_allGood A C hnotGood, mul_zero]
      exact hgtPos
    · -- `allGood gt = true` (or false): if false, same as above; if true, `privLoss = coupledPrivLoss`
      by_cases hgood : allGood (g.drop (T - t)) = true
      · have hpl : privLoss (liftAdv A C) (toLiftedP (g.drop (T - t))) =
            coupledPrivLoss C ((g.drop (T - t)).map Prod.fst) := by
          unfold privLoss coupledPrivLoss
          rw [transP_liftAdv_toLiftedP, coupledP_of_allGood C hgood,
              transQ_liftAdv_toLiftedP_allGood A C hgood]
          set ht := (g.drop (T - t)).map Prod.fst
          have hsurv : 0 < schedSurv (sched A ht) := schedSurv_pos _
          have hsurv0 : schedSurv (sched A ht) ≠ 0 := ne_of_gt hsurv
          change (if schedSurv (sched A ht) * pureTransP C ht = 0 then
              if schedSurv (sched A ht) * pureTransQ C ht = 0 then 0 else ⊥
            else if schedSurv (sched A ht) * pureTransQ C ht = 0 then ⊤
              else (Real.log ((schedSurv (sched A ht) * pureTransP C ht) /
                (schedSurv (sched A ht) * pureTransQ C ht)) : EReal)) =
            (if pureTransP C ht = 0 then
              if pureTransQ C ht = 0 then 0 else ⊥
            else if pureTransQ C ht = 0 then ⊤
              else (Real.log (pureTransP C ht / pureTransQ C ht) : EReal))
          by_cases hp : pureTransP C ht = 0
          · by_cases hq : pureTransQ C ht = 0
            · simp [hp, hq]
            · simp [hp, hq, hsurv0]
          · by_cases hq : pureTransQ C ht = 0
            · simp [hp, hq, hsurv0]
            · simp only [mul_eq_zero, hsurv0, hp, hq, or_self, ↓reduceIte]
              rw [mul_div_mul_left _ _ hsurv0]
        rw [hpl]
        exact hloss
      · have hng : allGood (g.drop (T - t)) = false := by
          cases h : allGood (g.drop (T - t)) <;> simp_all
        rw [privLoss_gt_iff hgtPos]
        refine ⟨hUfin, ?_⟩
        rw [transQ_liftAdv_toLiftedP_not_allGood A C hng, mul_zero]
        exact hgtPos
  calc ∑ g ∈ badD3Pos, coupledP C g
      = ∑ g ∈ badD3Pos, transP (liftAdv A C) (toLiftedP g) := by
        apply Finset.sum_congr rfl; intro g _; rw [transP_liftAdv_toLiftedP]
    _ = ∑ hL ∈ badD3Pos.image toLiftedP, transP (liftAdv A C) hL := by
        rw [Finset.sum_image (fun a _ b _ h => toLiftedP_injective h)]
    _ ≤ ∑ hL ∈ badD1, transP (liftAdv A C) hL :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun h _ _ => transP_nonneg _ h)
    _ ≤ δ_g := hD1 (liftAdv A C) T

/-! ## `(D3) ⇒ (D2)` via Stopped Augmented Trees -/

/-- Stopped augmented leaves at horizon `T`. -/
def coupledStoppedLeaves {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) : ℕ → Finset (List (ℕ × Bool))
  | 0 => {[]}
  | T + 1 =>
    (coupledStoppedLeaves C stop T).biUnion (fun g =>
      if stop (g.map Prod.fst) then {g}
      else
        let h := g.map Prod.fst
        let d := C.decomp h
        let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
        (ys.image (fun y => (y, true) :: g)) ∪ (ys.image (fun y => (y, false) :: g)))

lemma coupledStoppedLeaves_len_le {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) :
    ∀ g ∈ coupledStoppedLeaves C stop T, g.length ≤ T := by
  induction T with
  | zero => intro g hg; simp [coupledStoppedLeaves] at hg; simp [hg]
  | succ T ih =>
    intro g hg
    simp only [coupledStoppedLeaves, Finset.mem_biUnion] at hg
    rcases hg with ⟨g', hg', hg⟩
    split_ifs at hg
    · simp only [Finset.mem_singleton] at hg; rw [hg]; exact Nat.le_succ_of_le (ih g' hg')
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      rcases hg with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> exact Nat.succ_le_succ (ih g' hg')

lemma coupledStoppedLeaves_len_eq {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) :
    ∀ g ∈ coupledStoppedLeaves C stop T, stop (g.map Prod.fst) = false → g.length = T := by
  induction T with
  | zero => intro g hg _; simp [coupledStoppedLeaves] at hg; simp [hg]
  | succ T ih =>
    intro g hg hsg
    simp only [coupledStoppedLeaves, Finset.mem_biUnion] at hg
    rcases hg with ⟨g', hg', hg⟩
    split_ifs at hg with hsp
    · simp only [Finset.mem_singleton] at hg; rw [hg] at hsg; simp [hsp] at hsg
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      have hsp' : stop (g'.map Prod.fst) = false := by cases h : stop (g'.map Prod.fst) <;> simp_all
      rcases hg with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> simp [ih g' hg' hsp']

lemma coupledStoppedLeaves_disjoint_step {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) :
    ∀ g₁ ∈ coupledStoppedLeaves C stop T, ∀ g₂ ∈ coupledStoppedLeaves C stop T, g₁ ≠ g₂ →
      Disjoint
        (if stop (g₁.map Prod.fst) then {g₁}
         else
           let h := g₁.map Prod.fst
           let d := C.decomp h
           let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
           (ys.image (fun y => (y, true) :: g₁)) ∪ (ys.image (fun y => (y, false) :: g₁)))
        (if stop (g₂.map Prod.fst) then {g₂}
         else
           let h := g₂.map Prod.fst
           let d := C.decomp h
           let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
           (ys.image (fun y => (y, true) :: g₂)) ∪ (ys.image (fun y => (y, false) :: g₂))) := by
  intro g₁ hg1 g₂ hg2 hne
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  by_cases s₁ : stop (g₁.map Prod.fst) = true <;> by_cases s₂ : stop (g₂.map Prod.fst) = true
  · simp [s₁, s₂] at hx1 hx2; exact hne (hx1.symm.trans hx2)
  · simp [s₁, s₂] at hx1 hx2
    have hs2' : stop (g₂.map Prod.fst) = false := by cases h : stop (g₂.map Prod.fst) <;> simp_all
    have h2eq := coupledStoppedLeaves_len_eq C stop T g₂ hg2 hs2'
    have h1le := coupledStoppedLeaves_len_le C stop T g₁ hg1
    rcases hx2 with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
    · have := congrArg List.length hx1; simp [h2eq] at this; omega
    · have := congrArg List.length hx1; simp [h2eq] at this; omega
  · simp [s₁, s₂] at hx1 hx2
    have hs1' : stop (g₁.map Prod.fst) = false := by cases h : stop (g₁.map Prod.fst) <;> simp_all
    have h1eq := coupledStoppedLeaves_len_eq C stop T g₁ hg1 hs1'
    have h2le := coupledStoppedLeaves_len_le C stop T g₂ hg2
    rcases hx1 with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
    · have := congrArg List.length hx2; simp [h1eq] at this; omega
    · have := congrArg List.length hx2; simp [h1eq] at this; omega
  · simp [s₁, s₂] at hx1 hx2
    rcases hx1 with ⟨y₁, _, rfl⟩ | ⟨y₁, _, rfl⟩ <;>
    rcases hx2 with ⟨y₂, _, h2⟩ | ⟨y₂, _, h2⟩ <;>
    exact hne (List.cons.inj h2).2.symm

/-- Marginalizing `coupledP` over `coupledStoppedLeaves` recovers `transP` on `stoppedLeaves`. -/
lemma sum_coupledStoppedLeaves_coupledP {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) (f : List ℕ → ℝ) :
    ∑ g ∈ coupledStoppedLeaves C stop T, coupledP C g * f (g.map Prod.fst) =
      ∑ h ∈ stoppedLeaves A stop T, transP A h * f h := by
  induction T generalizing f with
  | zero => simp [coupledStoppedLeaves, stoppedLeaves, coupledP, transP]
  | succ T ih =>
    unfold coupledStoppedLeaves stoppedLeaves
    rw [Finset.sum_biUnion (coupledStoppedLeaves_disjoint_step C stop T),
        Finset.sum_biUnion (stoppedLeaves_disjoint_step A stop T)]
    have hstep : ∀ g ∈ coupledStoppedLeaves C stop T,
        ∑ x ∈ (if stop (g.map Prod.fst) then {g}
               else
                 let h := g.map Prod.fst
                 let d := C.decomp h
                 let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
                 (ys.image (fun y => (y, true) :: g)) ∪ (ys.image (fun y => (y, false) :: g))),
          coupledP C x * f (x.map Prod.fst) =
        coupledP C g *
          (if stop (g.map Prod.fst) then f (g.map Prod.fst)
           else ∑ y ∈ (A.p (g.map Prod.fst)).supp ∪ (A.q (g.map Prod.fst)).supp,
                  (A.p (g.map Prod.fst)).pmf y * f (y :: g.map Prod.fst)) := by
      intro g _
      by_cases hs : stop (g.map Prod.fst) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        set h := g.map Prod.fst
        set d := C.decomp h
        set ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
        rw [Finset.sum_union]
        · rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1),
              Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1)]
          simp only [coupledP, ↓reduceIte, Bool.false_eq_true, List.map_cons]
          rw [← Finset.sum_add_distrib]
          have hcombine : ∀ y,
              coupledP C g * ((1 - (A.param h).delta) * d.p'.pmf y) * f (y :: h) +
              coupledP C g * ((A.param h).delta * d.rp.pmf y) * f (y :: h) =
              coupledP C g * ((A.p h).pmf y * f (y :: h)) := by
            intro y; rw [d.decompP y]; ring
          have hsum_eq : ∑ y ∈ ys,
              (coupledP C g * ((1 - (A.param h).delta) * d.p'.pmf y) * f (y :: h) +
               coupledP C g * ((A.param h).delta * d.rp.pmf y) * f (y :: h)) =
              ∑ y ∈ ys, coupledP C g * ((A.p h).pmf y * f (y :: h)) :=
            Finset.sum_congr rfl (fun y _ => hcombine y)
          rw [hsum_eq, ← Finset.mul_sum]
          congr 1
          have hzero_ys : ∀ y, y ∉ ys → (A.p h).pmf y = 0 := by
            intro y hy
            have h1 : y ∉ d.p'.supp := fun h' =>
              hy (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
            have h2 : y ∉ d.rp.supp := fun h' =>
              hy (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
            rw [d.decompP y, d.p'.zero_of_not_mem y h1, d.rp.zero_of_not_mem y h2]; ring
          have h1 : ∑ y ∈ ys, (A.p h).pmf y * f (y :: h) =
              ∑ y ∈ ys ∪ ((A.p h).supp ∪ (A.q h).supp), (A.p h).pmf y * f (y :: h) :=
            Finset.sum_subset Finset.subset_union_left (fun y _ hy => by simp [hzero_ys y hy])
          have h2 : ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, (A.p h).pmf y * f (y :: h) =
              ∑ y ∈ ys ∪ ((A.p h).supp ∪ (A.q h).supp), (A.p h).pmf y * f (y :: h) :=
            Finset.sum_subset Finset.subset_union_right (fun y _ hy => by
              simp only [Finset.mem_union, not_or] at hy
              simp [(A.p h).zero_of_not_mem y hy.1])
          rw [h1, ← h2]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨a, _, rfl⟩; rcases hx2 with ⟨b, _, hab⟩
          have := (Prod.mk.inj (List.cons.inj hab).1).2
          simp at this
    rw [Finset.sum_congr rfl hstep]
    rw [ih (fun h => if stop h then f h
          else ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, (A.p h).pmf y * f (y :: h))]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hs : stop h = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
      simp only [transP, Finset.mul_sum, mul_assoc]

/-- Marginalizing `coupledQ` over `coupledStoppedLeaves` recovers `transQ` on `stoppedLeaves`. -/
lemma sum_coupledStoppedLeaves_coupledQ {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) (f : List ℕ → ℝ) :
    ∑ g ∈ coupledStoppedLeaves C stop T, coupledQ C g * f (g.map Prod.fst) =
      ∑ h ∈ stoppedLeaves A stop T, transQ A h * f h := by
  induction T generalizing f with
  | zero => simp [coupledStoppedLeaves, stoppedLeaves, coupledQ, transQ]
  | succ T ih =>
    unfold coupledStoppedLeaves stoppedLeaves
    rw [Finset.sum_biUnion (coupledStoppedLeaves_disjoint_step C stop T),
        Finset.sum_biUnion (stoppedLeaves_disjoint_step A stop T)]
    have hstep : ∀ g ∈ coupledStoppedLeaves C stop T,
        ∑ x ∈ (if stop (g.map Prod.fst) then {g}
               else
                 let h := g.map Prod.fst
                 let d := C.decomp h
                 let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
                 (ys.image (fun y => (y, true) :: g)) ∪ (ys.image (fun y => (y, false) :: g))),
          coupledQ C x * f (x.map Prod.fst) =
        coupledQ C g *
          (if stop (g.map Prod.fst) then f (g.map Prod.fst)
           else ∑ y ∈ (A.p (g.map Prod.fst)).supp ∪ (A.q (g.map Prod.fst)).supp,
                  (A.q (g.map Prod.fst)).pmf y * f (y :: g.map Prod.fst)) := by
      intro g _
      by_cases hs : stop (g.map Prod.fst) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        set h := g.map Prod.fst
        set d := C.decomp h
        set ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
        rw [Finset.sum_union]
        · rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1),
              Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1)]
          simp only [coupledQ, ↓reduceIte, Bool.false_eq_true, List.map_cons]
          rw [← Finset.sum_add_distrib]
          have hcombine : ∀ y,
              coupledQ C g * ((1 - (A.param h).delta) * d.q'.pmf y) * f (y :: h) +
              coupledQ C g * ((A.param h).delta * d.rq.pmf y) * f (y :: h) =
              coupledQ C g * ((A.q h).pmf y * f (y :: h)) := by
            intro y; rw [d.decompQ y]; ring
          have hsum_eq : ∑ y ∈ ys,
              (coupledQ C g * ((1 - (A.param h).delta) * d.q'.pmf y) * f (y :: h) +
               coupledQ C g * ((A.param h).delta * d.rq.pmf y) * f (y :: h)) =
              ∑ y ∈ ys, coupledQ C g * ((A.q h).pmf y * f (y :: h)) :=
            Finset.sum_congr rfl (fun y _ => hcombine y)
          rw [hsum_eq, ← Finset.mul_sum]
          congr 1
          have hzero_ys : ∀ y, y ∉ ys → (A.q h).pmf y = 0 := by
            intro y hy
            have h1 : y ∉ d.q'.supp := fun h' =>
              hy (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
            have h2 : y ∉ d.rq.supp := fun h' =>
              hy (Finset.mem_union_right _ h')
            rw [d.decompQ y, d.q'.zero_of_not_mem y h1, d.rq.zero_of_not_mem y h2]; ring
          have h1 : ∑ y ∈ ys, (A.q h).pmf y * f (y :: h) =
              ∑ y ∈ ys ∪ ((A.p h).supp ∪ (A.q h).supp), (A.q h).pmf y * f (y :: h) :=
            Finset.sum_subset Finset.subset_union_left (fun y _ hy => by simp [hzero_ys y hy])
          have h2 : ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, (A.q h).pmf y * f (y :: h) =
              ∑ y ∈ ys ∪ ((A.p h).supp ∪ (A.q h).supp), (A.q h).pmf y * f (y :: h) :=
            Finset.sum_subset Finset.subset_union_right (fun y _ hy => by
              simp only [Finset.mem_union, not_or] at hy
              simp [(A.q h).zero_of_not_mem y hy.2])
          rw [h1, ← h2]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨a, _, rfl⟩; rcases hx2 with ⟨b, _, hab⟩
          have := (Prod.mk.inj (List.cons.inj hab).1).2
          simp at this
    rw [Finset.sum_congr rfl hstep]
    rw [ih (fun h => if stop h then f h
          else ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, (A.q h).pmf y * f (y :: h))]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hs : stop h = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
      simp only [transQ, Finset.mul_sum, mul_assoc]

/-- One-step coupled expansion of an augmented history `g`. -/
def coupledStep {A : AdaptiveAdversary} (C : CoupledAdversary A) (g : List (ℕ × Bool)) :
    Finset (List (ℕ × Bool)) :=
  let h := g.map Prod.fst
  let d := C.decomp h
  let ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
  (ys.image (fun y => (y, true) :: g)) ∪ (ys.image (fun y => (y, false) :: g))

/-- All `k`-step coupled extensions of an augmented history `g₀`. -/
def extCoupled {A : AdaptiveAdversary} (C : CoupledAdversary A) (g₀ : List (ℕ × Bool)) :
    ℕ → Finset (List (ℕ × Bool))
  | 0 => {g₀}
  | k + 1 => (extCoupled C g₀ k).biUnion (coupledStep C)

lemma extCoupled_drop {A : AdaptiveAdversary} (C : CoupledAdversary A) (g₀ : List (ℕ × Bool))
    (k : ℕ) : ∀ g ∈ extCoupled C g₀ k, g.drop k = g₀ ∧ g.length = g₀.length + k := by
  induction k with
  | zero => intro g hg; simp [extCoupled] at hg; simp [hg]
  | succ k ih =>
    intro g hg
    simp only [extCoupled, Finset.mem_biUnion, coupledStep, Finset.mem_union,
      Finset.mem_image] at hg
    rcases hg with ⟨g', hg', ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩⟩
    · exact ⟨by simpa using (ih g' hg').1, by simp [(ih g' hg').2]; omega⟩
    · exact ⟨by simpa using (ih g' hg').1, by simp [(ih g' hg').2]; omega⟩

lemma sum_coupledStep_coupledP {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (g : List (ℕ × Bool)) :
    ∑ x ∈ coupledStep C g, coupledP C x = coupledP C g := by
  unfold coupledStep
  set h := g.map Prod.fst
  set d := C.decomp h
  set ys := d.p'.supp ∪ d.q'.supp ∪ d.rp.supp ∪ d.rq.supp
  rw [Finset.sum_union]
  · rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1),
        Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (List.cons.inj hab).1).1)]
    simp only [coupledP, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
    rw [d.p'.sum_of_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
        d.rp.sum_of_subset (Finset.subset_union_right.trans Finset.subset_union_left)]
    ring
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨a, _, rfl⟩; rcases hx2 with ⟨b, _, hab⟩
    have := (Prod.mk.inj (List.cons.inj hab).1).2
    simp at this

lemma sum_extCoupled_coupledP {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (g₀ : List (ℕ × Bool)) (k : ℕ) :
    ∑ g ∈ extCoupled C g₀ k, coupledP C g = coupledP C g₀ := by
  induction k with
  | zero => simp [extCoupled]
  | succ k ih =>
    unfold extCoupled
    rw [Finset.sum_biUnion]
    · simp_rw [sum_coupledStep_coupledP]; exact ih
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [coupledStep, Finset.mem_union, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y₁, _, rfl⟩ | ⟨y₁, _, rfl⟩ <;>
      rcases hx2 with ⟨y₂, _, h2⟩ | ⟨y₂, _, h2⟩ <;>
      exact hne (List.cons.inj h2).2.symm

lemma extCoupled_subset_coupledSupp {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) :
    ∀ g₀ ∈ coupledStoppedLeaves C stop T,
      extCoupled C g₀ (T - g₀.length) ⊆ coupledSupp C T := by
  -- First prove: if `g₀ ∈ coupledSupp C m`, then `extCoupled C g₀ k ⊆ coupledSupp C (m + k)`
  have hext : ∀ m k, ∀ g₀ ∈ coupledSupp C m, extCoupled C g₀ k ⊆ coupledSupp C (m + k) := by
    intro m k
    induction k with
    | zero =>
      intro g₀ hg₀ g hg
      simp only [extCoupled, Finset.mem_singleton] at hg
      simpa [hg] using hg₀
    | succ k ihk =>
      intro g₀ hg₀ g hg
      simp only [extCoupled, Finset.mem_biUnion] at hg
      rcases hg with ⟨g', hg', hstep⟩
      have hg'm : g' ∈ coupledSupp C (m + k) := ihk g₀ hg₀ hg'
      rw [← Nat.add_assoc]
      simp only [coupledSupp, Finset.mem_biUnion]
      exact ⟨g', hg'm, hstep⟩
  -- Next prove: every `g₀ ∈ coupledStoppedLeaves C stop T` lies in `coupledSupp C g₀.length`
  have hmem : ∀ n, ∀ g₀ ∈ coupledStoppedLeaves C stop n, g₀ ∈ coupledSupp C g₀.length := by
    intro n
    induction n with
    | zero =>
      intro g₀ hg₀; simp [coupledStoppedLeaves] at hg₀; simp [hg₀, coupledSupp]
    | succ n ihn =>
      intro g₀ hg₀
      simp only [coupledStoppedLeaves, Finset.mem_biUnion] at hg₀
      rcases hg₀ with ⟨g', hg', hg₀⟩
      by_cases hs : stop (g'.map Prod.fst) = true
      · simp [hs] at hg₀; rw [hg₀]; exact ihn g' hg'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hg₀
        have hg'm := ihn g' hg'
        rcases Finset.mem_union.mp hg₀ with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
          simp only [List.length_cons, coupledSupp, Finset.mem_biUnion]
          exact ⟨g', hg'm, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)⟩
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
          simp only [List.length_cons, coupledSupp, Finset.mem_biUnion]
          exact ⟨g', hg'm, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)⟩
  intro g₀ hg₀
  have hle := coupledStoppedLeaves_len_le C stop T g₀ hg₀
  have hsub := hext g₀.length (T - g₀.length) g₀ (hmem T g₀ hg₀)
  rwa [Nat.add_sub_of_le hle] at hsub

lemma coupledStoppedLeaves_ext_disjoint {A : AdaptiveAdversary} (C : CoupledAdversary A)
    (stop : StoppingRule) (T : ℕ) :
    ∀ g₁ ∈ coupledStoppedLeaves C stop T, ∀ g₂ ∈ coupledStoppedLeaves C stop T, g₁ ≠ g₂ →
      Disjoint (extCoupled C g₁ (T - g₁.length)) (extCoupled C g₂ (T - g₂.length)) := by
  -- Every leaf in `coupledStoppedLeaves` is prefix-free (no leaf is a strict drop of another)
  have hpf : ∀ n, ∀ g₁ ∈ coupledStoppedLeaves C stop n, ∀ g₂ ∈ coupledStoppedLeaves C stop n,
      ∀ k, g₁.drop k = g₂ → g₁ = g₂ := by
    intro n
    induction n with
    | zero =>
      intro g₁ h1 g₂ h2 _ _
      simp [coupledStoppedLeaves] at h1 h2; rw [h1, h2]
    | succ n ih =>
      intro g₁ h1 g₂ h2 k hdrop
      by_cases hk : k = 0
      · subst hk; simpa using hdrop
      · -- `k ≥ 1`, so `g₁.length > g₂.length`, hence `g₁` was expanded at step `n + 1`
        -- or both were stopped earlier (handled by IH)
        have hlen1 := coupledStoppedLeaves_len_le C stop (n + 1) g₁ h1
        have hlen2 := coupledStoppedLeaves_len_le C stop (n + 1) g₂ h2
        simp only [coupledStoppedLeaves, Finset.mem_biUnion] at h1 h2
        rcases h1 with ⟨p₁, hp1, h1⟩
        rcases h2 with ⟨p₂, hp2, h2⟩
        by_cases s₁ : stop (p₁.map Prod.fst) = true
        · simp [s₁] at h1; rw [h1] at hdrop ⊢
          by_cases s₂ : stop (p₂.map Prod.fst) = true
          · simp [s₂] at h2; rw [h2] at hdrop ⊢; exact ih p₁ hp1 p₂ hp2 k hdrop
          · simp only [s₂, ↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_image] at h2
            have hs2' : stop (p₂.map Prod.fst) = false := by
              cases h : stop (p₂.map Prod.fst) <;> simp_all
            have hp2eq := coupledStoppedLeaves_len_eq C stop n p₂ hp2 hs2'
            have hp1le := coupledStoppedLeaves_len_le C stop n p₁ hp1
            rcases h2 with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
            · have := congrArg List.length hdrop; simp [hp2eq] at this; omega
            · have := congrArg List.length hdrop; simp [hp2eq] at this; omega
        · simp only [s₁, ↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_image] at h1
          have hs1' : stop (p₁.map Prod.fst) = false := by
            cases h : stop (p₁.map Prod.fst) <;> simp_all
          have hp1eq := coupledStoppedLeaves_len_eq C stop n p₁ hp1 hs1'
          rcases h1 with ⟨y₁, _, rfl⟩ | ⟨y₁, _, rfl⟩
          · cases k with
            | zero => exact absurd rfl hk
            | succ k' =>
              simp only [List.drop_succ_cons] at hdrop
              by_cases s₂ : stop (p₂.map Prod.fst) = true
              · simp [s₂] at h2; rw [h2] at hdrop
                have hp_eq := ih p₁ hp1 p₂ hp2 k' hdrop
                rw [hp_eq] at s₁; exact absurd s₂ s₁
              · simp only [s₂, ↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_image] at h2
                have hs2' : stop (p₂.map Prod.fst) = false := by
                  cases h : stop (p₂.map Prod.fst) <;> simp_all
                have hp2eq := coupledStoppedLeaves_len_eq C stop n p₂ hp2 hs2'
                rcases h2 with ⟨y₂, _, rfl⟩ | ⟨y₂, _, rfl⟩
                · have := congrArg List.length hdrop; simp [hp1eq, hp2eq] at this; omega
                · have := congrArg List.length hdrop; simp [hp1eq, hp2eq] at this; omega
          · cases k with
            | zero => exact absurd rfl hk
            | succ k' =>
              simp only [List.drop_succ_cons] at hdrop
              by_cases s₂ : stop (p₂.map Prod.fst) = true
              · simp [s₂] at h2; rw [h2] at hdrop
                have hp_eq := ih p₁ hp1 p₂ hp2 k' hdrop
                rw [hp_eq] at s₁; exact absurd s₂ s₁
              · simp only [s₂, ↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_image] at h2
                have hs2' : stop (p₂.map Prod.fst) = false := by
                  cases h : stop (p₂.map Prod.fst) <;> simp_all
                have hp2eq := coupledStoppedLeaves_len_eq C stop n p₂ hp2 hs2'
                rcases h2 with ⟨y₂, _, rfl⟩ | ⟨y₂, _, rfl⟩
                · have := congrArg List.length hdrop; simp [hp1eq, hp2eq] at this; omega
                · have := congrArg List.length hdrop; simp [hp1eq, hp2eq] at this; omega
  intro g₁ hg1 g₂ hg2 hne
  rw [Finset.disjoint_left]
  intro g h1 h2
  have hd1 := (extCoupled_drop C g₁ (T - g₁.length) g h1).1
  have hd2 := (extCoupled_drop C g₂ (T - g₂.length) g h2).1
  have hle1 := coupledStoppedLeaves_len_le C stop T g₁ hg1
  have hle2 := coupledStoppedLeaves_len_le C stop T g₂ hg2
  rcases le_total g₁.length g₂.length with hlen | hlen
  · have harith : T - g₂.length + (g₂.length - g₁.length) = T - g₁.length := by omega
    have hdrop : g₂.drop (g₂.length - g₁.length) = g₁ := by
      conv_lhs => rw [← hd2]
      rw [List.drop_drop, hd2, harith, hd1]
    exact hne (hpf T g₂ hg2 g₁ hg1 (g₂.length - g₁.length) hdrop).symm
  · have harith : T - g₁.length + (g₁.length - g₂.length) = T - g₂.length := by omega
    have hdrop : g₁.drop (g₁.length - g₂.length) = g₂ := by
      conv_lhs => rw [← hd1]
      rw [List.drop_drop, hd1, harith, hd2]
    exact hne (hpf T g₁ hg1 g₂ hg2 (g₁.length - g₂.length) hdrop)

/-- **Proposition 1 (Part 2): `(D3) ⇒ (D2)`.** -/
theorem d3_implies_d2 {δ_g : ℝ} {U : Odometer} (hD3 : D3Valid δ_g U) :
    D2Valid δ_g U := by
  intro A stop T S hsub hfin
  rcases hD3 A with ⟨C, hC⟩
  have hP := sum_coupledStoppedLeaves_coupledP C stop T (fun h => if h ∈ S then 1 else 0)
  have hQ := sum_coupledStoppedLeaves_coupledQ C stop T
    (fun h => if h ∈ S then Real.exp (U (sched A h)).toReal else 0)
  have hP_rhs : ∑ h ∈ stoppedLeaves A stop T, transP A h * (if h ∈ S then 1 else 0) =
      ∑ h ∈ S, transP A h := by
    rw [← Finset.sum_filter_add_sum_filter_not (stoppedLeaves A stop T) (fun h => h ∈ S)]
    have hz : ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => h ∉ S),
        transP A h * (if h ∈ S then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => by simp [(Finset.mem_filter.mp hh).2])
    rw [hz, add_zero]
    have hfilt : (stoppedLeaves A stop T).filter (fun h => h ∈ S) = S :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
    rw [hfilt]
    apply Finset.sum_congr rfl; intro h hh; simp [hh]
  have hQ_rhs : ∑ h ∈ stoppedLeaves A stop T,
      transQ A h * (if h ∈ S then Real.exp (U (sched A h)).toReal else 0) =
      ∑ h ∈ S, Real.exp (U (sched A h)).toReal * transQ A h := by
    rw [← Finset.sum_filter_add_sum_filter_not (stoppedLeaves A stop T) (fun h => h ∈ S)]
    have hz : ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => h ∉ S),
        transQ A h * (if h ∈ S then Real.exp (U (sched A h)).toReal else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => by simp [(Finset.mem_filter.mp hh).2])
    rw [hz, add_zero]
    have hfilt : (stoppedLeaves A stop T).filter (fun h => h ∈ S) = S :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
    rw [hfilt]
    apply Finset.sum_congr rfl; intro h hh; simp [hh, mul_comm]
  rw [← hP_rhs, ← hQ_rhs, ← hP, ← hQ]
  let CS := (coupledStoppedLeaves C stop T).filter (fun g => g.map Prod.fst ∈ S)
  let Etau := CS.filter (fun g =>
    allGood g = false ∨ coupledPrivLoss C (g.map Prod.fst) > (U (sched A (g.map Prod.fst)) : EReal))
  have hP_lhs : ∑ g ∈ coupledStoppedLeaves C stop T,
      coupledP C g * (if g.map Prod.fst ∈ S then 1 else 0) = ∑ g ∈ CS, coupledP C g := by
    rw [← Finset.sum_filter_add_sum_filter_not (coupledStoppedLeaves C stop T)
      (fun g => g.map Prod.fst ∈ S)]
    have hz : ∑ g ∈ (coupledStoppedLeaves C stop T).filter (fun g => g.map Prod.fst ∉ S),
        coupledP C g * (if g.map Prod.fst ∈ S then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun g hg => by simp [(Finset.mem_filter.mp hg).2])
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro g hg; simp [(Finset.mem_filter.mp hg).2]
  have hQ_lhs : ∑ g ∈ coupledStoppedLeaves C stop T,
      coupledQ C g * (if g.map Prod.fst ∈ S then Real.exp (U (sched A (g.map Prod.fst))).toReal else 0) =
      ∑ g ∈ CS, Real.exp (U (sched A (g.map Prod.fst))).toReal * coupledQ C g := by
    rw [← Finset.sum_filter_add_sum_filter_not (coupledStoppedLeaves C stop T)
      (fun g => g.map Prod.fst ∈ S)]
    have hz : ∑ g ∈ (coupledStoppedLeaves C stop T).filter (fun g => g.map Prod.fst ∉ S),
        coupledQ C g * (if g.map Prod.fst ∈ S then Real.exp (U (sched A (g.map Prod.fst))).toReal else 0) = 0 :=
      Finset.sum_eq_zero (fun g hg => by simp [(Finset.mem_filter.mp hg).2])
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro g hg; simp [(Finset.mem_filter.mp hg).2, mul_comm]
  rw [hP_lhs, hQ_lhs, ← Finset.sum_sub_distrib]
  -- Split `CS` into `Etau` and `CS \ Etau`; on `CS \ Etau`, `coupledP ≤ e^U * coupledQ`
  rw [← Finset.sum_filter_add_sum_filter_not CS
    (fun g => allGood g = false ∨
      coupledPrivLoss C (g.map Prod.fst) > (U (sched A (g.map Prod.fst)) : EReal))]
  have hgood_nonpos : ∑ g ∈ CS.filter (fun g => ¬(allGood g = false ∨
      coupledPrivLoss C (g.map Prod.fst) > (U (sched A (g.map Prod.fst)) : EReal))),
      (coupledP C g - Real.exp (U (sched A (g.map Prod.fst))).toReal * coupledQ C g) ≤ 0 := by
    calc ∑ g ∈ CS.filter _, _
        ≤ ∑ _g ∈ CS.filter _, (0 : ℝ) := by
          apply Finset.sum_le_sum
          intro g hg
          simp only [Finset.mem_filter, not_or] at hg
          have hmemS : g.map Prod.fst ∈ S := (Finset.mem_filter.mp hg.1).2
          have hgood : allGood g = true := by cases h : allGood g <;> simp_all
          rw [coupledP_of_allGood C hgood, coupledQ_of_allGood C hgood]
          have hle := coupledPrivLoss_le_iff C (hfin _ hmemS) hg.2.2
          have hsurv : 0 ≤ schedSurv (sched A (g.map Prod.fst)) := le_of_lt (schedSurv_pos _)
          nlinarith
      _ = 0 := by simp
  have hEtau_le : ∑ g ∈ Etau,
      (coupledP C g - Real.exp (U (sched A (g.map Prod.fst))).toReal * coupledQ C g) ≤
      ∑ g ∈ Etau, coupledP C g := by
    apply Finset.sum_le_sum
    intro g _
    have : 0 ≤ Real.exp (U (sched A (g.map Prod.fst))).toReal * coupledQ C g :=
      mul_nonneg (Real.exp_nonneg _) (coupledQ_nonneg C g)
    linarith
  -- Bound `∑ g ∈ Etau, coupledP C g` by the `(D3)` event probability at horizon `T`
  let badD3 := (coupledSupp C T).filter (fun g =>
    ∃ t ∈ Finset.Icc 1 T,
      let gt := g.drop (T - t)
      let ht := gt.map Prod.fst
      U (sched A ht) ≠ ⊤ ∧
        (allGood gt = false ∨ coupledPrivLoss C ht > (U (sched A ht) : EReal)))
  have hEtau_sub : Etau.biUnion (fun g₀ => extCoupled C g₀ (T - g₀.length)) ⊆ badD3 := by
    intro g hg
    simp only [Finset.mem_biUnion] at hg
    rcases hg with ⟨g₀, hg₀, hgin⟩
    have hg₀CS : g₀ ∈ CS := (Finset.mem_filter.mp hg₀).1
    have hg₀Leaf : g₀ ∈ coupledStoppedLeaves C stop T := (Finset.mem_filter.mp hg₀CS).1
    have hg₀S : g₀.map Prod.fst ∈ S := (Finset.mem_filter.mp hg₀CS).2
    have hg₀Bad := (Finset.mem_filter.mp hg₀).2
    have hg₀Len : g₀.length ≤ T := coupledStoppedLeaves_len_le C stop T g₀ hg₀Leaf
    have hg₀Pos : 1 ≤ g₀.length := by
      cases g₀ with
      | nil =>
        simp only [allGood, List.all_nil, List.map_nil, coupledPrivLoss, pureTransP, pureTransQ,
          one_ne_zero, ↓reduceIte, div_one, Real.log_one, EReal.coe_zero, Bool.true_eq_false,
          false_or] at hg₀Bad
        exact absurd hg₀Bad (not_lt.mpr (EReal.coe_ennreal_nonneg _))
      | cons _ _ => simp
    simp only [badD3, Finset.mem_filter]
    refine ⟨extCoupled_subset_coupledSupp C stop T g₀ hg₀Leaf hgin, g₀.length,
      Finset.mem_Icc.mpr ⟨hg₀Pos, hg₀Len⟩, ?_⟩
    rw [(extCoupled_drop C g₀ (T - g₀.length) g hgin).1]
    exact ⟨hfin _ hg₀S, hg₀Bad⟩
  have hEtau_bound : ∑ g₀ ∈ Etau, coupledP C g₀ ≤ δ_g := by
    calc ∑ g₀ ∈ Etau, coupledP C g₀
        = ∑ g₀ ∈ Etau, ∑ g ∈ extCoupled C g₀ (T - g₀.length), coupledP C g := by
          apply Finset.sum_congr rfl; intro g₀ _; exact (sum_extCoupled_coupledP C g₀ _).symm
      _ = ∑ g ∈ Etau.biUnion (fun g₀ => extCoupled C g₀ (T - g₀.length)), coupledP C g := by
          symm
          apply Finset.sum_biUnion
          intro g₁ h1 g₂ h2 hne
          exact coupledStoppedLeaves_ext_disjoint C stop T g₁
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1 g₂
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 hne
      _ ≤ ∑ g ∈ badD3, coupledP C g :=
          Finset.sum_le_sum_of_subset_of_nonneg hEtau_sub (fun g _ _ => coupledP_nonneg C g)
      _ ≤ δ_g := hC T
  linarith

/-! ## `(D1) ⇔ (D3)` for Pure DP (`δᵢ ≡ 0`) -/

/-- Pure-DP specialization of **(D3)**. -/
def D3ValidPure (δ_g : ℝ) (U : Odometer) : Prop :=
  ∀ A : AdaptiveAdversary, A.IsPure → ∃ C : CoupledAdversary A, ∀ T : ℕ,
    ∑ g ∈ (coupledSupp C T).filter (fun g =>
      ∃ t ∈ Finset.Icc 1 T,
        let gt := g.drop (T - t)
        let ht := gt.map Prod.fst
        U (sched A ht) ≠ ⊤ ∧
          (allGood gt = false ∨ coupledPrivLoss C ht > (U (sched A ht) : EReal))),
      coupledP C g ≤ δ_g

/-- **Proposition 1 (Pure-DP equivalence): `(D1) ⇔ (D3)` when `δᵢ ≡ 0`.** -/
theorem d1_iff_d3_pure {δ_g : ℝ} {U : Odometer} :
    D1ValidPure δ_g U ↔ D3ValidPure δ_g U := by
  constructor
  · intro hD1 A hA
    -- For pure `A`, take the trivial decomposition `p' = p, q' = q`
    let C : CoupledAdversary A :=
      ⟨fun h =>
        have hδ : (A.param h).delta = 0 := hA h
        ⟨A.p h, A.q h, A.p h, A.q h, hδ ▸ A.isDP h,
          fun y => by simp [hδ], fun y => by simp [hδ]⟩⟩
    refine ⟨C, fun T => ?_⟩
    have hpureP : ∀ h, pureTransP C h = transP A h := by
      intro h; induction h with | nil => rfl | cons y h ih => simp [pureTransP, transP, C, ih]
    have hpureQ : ∀ h, pureTransQ C h = transQ A h := by
      intro h; induction h with | nil => rfl | cons y h ih => simp [pureTransQ, transQ, C, ih]
    have hloss : ∀ h, coupledPrivLoss C h = privLoss A h := by
      intro h; simp [coupledPrivLoss, privLoss, hpureP, hpureQ]
    have hnotGood_zero : ∀ g, allGood g = false → coupledP C g = 0 := by
      intro g hg
      induction g with
      | nil => simp [allGood] at hg
      | cons xb g ih =>
        rcases xb with ⟨y, b⟩
        simp only [allGood, List.all_cons, Bool.and_eq_false_iff] at hg
        simp only [coupledP]
        rcases hg with hb | htail
        · subst hb
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : (A.param (g.map Prod.fst)).delta * (C.decomp (g.map Prod.fst)).rp.pmf y = 0 := by
            have hd := hA (g.map Prod.fst)
            exact mul_eq_zero_of_left hd _
          rw [h0, mul_zero]
        · rw [ih htail, zero_mul]
    let badD3 := (coupledSupp C T).filter (fun g =>
      ∃ t ∈ Finset.Icc 1 T,
        let gt := g.drop (T - t)
        let ht := gt.map Prod.fst
        U (sched A ht) ≠ ⊤ ∧
          (allGood gt = false ∨ coupledPrivLoss C ht > (U (sched A ht) : EReal)))
    let badD3Good := badD3.filter (fun g => allGood g = true ∧ 0 < coupledP C g)
    have hsum_eq : ∑ g ∈ badD3, coupledP C g = ∑ g ∈ badD3Good, coupledP C g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g hg hnot
      simp only [badD3Good, Finset.mem_filter, not_and, not_lt] at hnot
      by_cases hall : allGood g = true
      · exact le_antisymm (hnot hg hall) (coupledP_nonneg C g)
      · exact hnotGood_zero g (by cases h : allGood g <;> simp_all)
    rw [hsum_eq]
    have hinj : Set.InjOn (fun g : List (ℕ × Bool) => g.map Prod.fst) (badD3Good : Set _) := by
      intro g₁ h1 g₂ h2 heq
      have ha1 : allGood g₁ = true := (Finset.mem_filter.mp h1).2.1
      have ha2 : allGood g₂ = true := (Finset.mem_filter.mp h2).2.1
      clear h1 h2
      induction g₁ generalizing g₂ with
      | nil => cases g₂ <;> simp_all
      | cons x₁ g₁ ih =>
        cases g₂ with
        | nil => simp at heq
        | cons x₂ g₂ =>
          simp only [allGood, List.all_cons, Bool.and_eq_true] at ha1 ha2
          simp only [List.map_cons, List.cons.injEq] at heq
          congr 1
          · exact Prod.ext heq.1 (ha1.1.trans ha2.1.symm)
          · exact ih heq.2 ha1.2 ha2.2
    let badD1 := (histSupp A T).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 T,
        privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal))
    have himg : badD3Good.image (fun g => g.map Prod.fst) ⊆ badD1 := by
      intro h hh
      simp only [Finset.mem_image] at hh
      rcases hh with ⟨g, hg, rfl⟩
      simp only [badD3Good, badD3, Finset.mem_filter] at hg
      rcases hg with ⟨⟨hgSupp, ⟨t, ht, _, hbad⟩⟩, hgood, hpos⟩
      have hlen : (g.map Prod.fst).length = T := by simp [coupledSupp_length C hgSupp]
      have hPeq : coupledP C g = transP A (g.map Prod.fst) := by
        rw [coupledP_of_allGood C hgood, schedSurv_eq_one_of_pure (sched_isPure_of_pure hA _),
            one_mul, hpureP]
      have hmemSupp : g.map Prod.fst ∈ histSupp A T := by
        by_contra hnot
        have hz := transP_zero_of_not_mem_histSupp hlen hnot
        linarith
      have hgtGood : allGood (g.drop (T - t)) = true := by
        simp only [allGood, List.all_eq_true] at hgood ⊢
        intro x hx; exact hgood x (List.mem_of_mem_drop hx)
      rcases hbad with hng | hpl
      · simp [hgtGood] at hng
      · simp only [badD1, Finset.mem_filter]
        refine ⟨hmemSupp, t, ht, ?_⟩
        rw [← List.map_drop, ← hloss]
        exact hpl
    calc ∑ g ∈ badD3Good, coupledP C g
        = ∑ g ∈ badD3Good, transP A (g.map Prod.fst) := by
          apply Finset.sum_congr rfl
          intro g hg
          have hgood := (Finset.mem_filter.mp hg).2.1
          rw [coupledP_of_allGood C hgood, schedSurv_eq_one_of_pure (sched_isPure_of_pure hA _),
              one_mul, hpureP]
      _ = ∑ h ∈ badD3Good.image (fun g => g.map Prod.fst), transP A h := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ h ∈ badD1, transP A h :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun h _ _ => transP_nonneg A h)
      _ ≤ δ_g := hD1 A hA T
  · intro hD3 A hA T
    rcases hD3 A hA with ⟨C, hC⟩
    -- For pure `A`, `(1 - 0) p' + 0 * rp = p`, so `p' = p` and `q' = q` everywhere!
    have hp'_eq : ∀ h y, (C.decomp h).p'.pmf y = (A.p h).pmf y := by
      intro h y; have := (C.decomp h).decompP y; simp [hA h] at this; exact this.symm
    have hq'_eq : ∀ h y, (C.decomp h).q'.pmf y = (A.q h).pmf y := by
      intro h y; have := (C.decomp h).decompQ y; simp [hA h] at this; exact this.symm
    have hpureP : ∀ h, pureTransP C h = transP A h := by
      intro h; induction h with | nil => rfl | cons y h ih => simp [pureTransP, transP, hp'_eq, ih]
    have hpureQ : ∀ h, pureTransQ C h = transQ A h := by
      intro h; induction h with | nil => rfl | cons y h ih => simp [pureTransQ, transQ, hq'_eq, ih]
    have hloss : ∀ h, coupledPrivLoss C h = privLoss A h := by
      intro h; simp [coupledPrivLoss, privLoss, hpureP, hpureQ]
    let toGood : List ℕ → List (ℕ × Bool) := fun h => h.map (fun y => (y, true))
    have htoGood_inj : Function.Injective toGood := by
      intro h₁ h₂ heq
      have := congrArg (List.map Prod.fst) heq
      simpa [toGood, Function.comp_def] using this
    have htoGood_good : ∀ h, allGood (toGood h) = true := by
      intro h; simp [toGood, allGood]
    have htoGood_P : ∀ h, coupledP C (toGood h) = transP A h := by
      intro h
      rw [coupledP_of_allGood C (htoGood_good h)]
      have hfst : (toGood h).map Prod.fst = h := by simp [toGood, Function.comp_def]
      rw [hfst, schedSurv_eq_one_of_pure (sched_isPure_of_pure hA h), one_mul, hpureP]
    let badD1 := (histSupp A T).filter (fun h =>
      ∃ t ∈ Finset.Icc 1 T,
        privLoss A (h.drop (T - t)) > (U (sched A (h.drop (T - t))) : EReal))
    let badD1Pos := badD1.filter (fun h => 0 < transP A h)
    have hsum_eq : ∑ h ∈ badD1, transP A h = ∑ h ∈ badD1Pos, transP A h := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro h hh hnot
      simp only [badD1Pos, Finset.mem_filter, not_and, not_lt] at hnot
      exact le_antisymm (hnot hh) (transP_nonneg A h)
    rw [hsum_eq]
    let badD3 := (coupledSupp C T).filter (fun g =>
      ∃ t ∈ Finset.Icc 1 T,
        let gt := g.drop (T - t)
        let ht := gt.map Prod.fst
        U (sched A ht) ≠ ⊤ ∧
          (allGood gt = false ∨ coupledPrivLoss C ht > (U (sched A ht) : EReal)))
    have hmem_csupp : ∀ m (h : List ℕ), h.length = m → 0 < transP A h → toGood h ∈ coupledSupp C m := by
      intro m
      induction m with
      | zero => intro h hlen _; cases h <;> simp_all [toGood, coupledSupp]
      | succ m ih =>
        intro h hlen hpos
        cases h with
        | nil => simp at hlen
        | cons y h' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [transP] at hpos
          have hh'pos : 0 < transP A h' := by
            by_contra hle
            have hz : transP A h' = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg A h')
            rw [hz, zero_mul] at hpos; exact lt_irrefl _ hpos
          have hypos : 0 < (A.p h').pmf y := by
            by_contra hle
            have hz : (A.p h').pmf y = 0 := le_antisymm (not_lt.mp hle) ((A.p h').nonneg y)
            rw [hz, mul_zero] at hpos; exact lt_irrefl _ hpos
          have hy_supp : y ∈ (C.decomp h').p'.supp := by
            by_contra hnot
            have hz := (C.decomp h').p'.zero_of_not_mem y hnot
            rw [hp'_eq] at hz; linarith
          simp only [toGood, List.map_cons, coupledSupp, Finset.mem_biUnion]
          refine ⟨toGood h', ih h' hlen hh'pos, Finset.mem_union_left _ ?_⟩
          have hfst : (toGood h').map Prod.fst = h' := by simp [toGood, Function.comp_def]
          rw [hfst]
          exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hy_supp)))
    have himg : badD1Pos.image toGood ⊆ badD3 := by
      intro g hg
      simp only [Finset.mem_image] at hg
      rcases hg with ⟨h, hh, rfl⟩
      simp only [badD1Pos, badD1, Finset.mem_filter] at hh
      rcases hh with ⟨⟨hhSupp, ⟨t, ht, hpl⟩⟩, hpos⟩
      have hUfin : U (sched A (h.drop (T - t))) ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top] at hpl
        exact not_lt.mpr le_top hpl
      simp only [badD3, Finset.mem_filter]
      refine ⟨hmem_csupp T h (mem_histSupp_length hhSupp) hpos, t, ht, ?_⟩
      have hdrop : ((toGood h).drop (T - t)).map Prod.fst = h.drop (T - t) := by
        simp [toGood, List.map_drop, Function.comp_def]
      rw [hdrop, hloss]
      exact ⟨hUfin, Or.inr hpl⟩
    calc ∑ h ∈ badD1Pos, transP A h
        = ∑ h ∈ badD1Pos, coupledP C (toGood h) := by
          apply Finset.sum_congr rfl; intro h _; exact (htoGood_P h).symm
      _ = ∑ g ∈ badD1Pos.image toGood, coupledP C g := by
          rw [Finset.sum_image (fun a _ b _ h => htoGood_inj h)]
      _ ≤ ∑ g ∈ badD3, coupledP C g :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun g _ _ => coupledP_nonneg C g)
      _ ≤ δ_g := hC T

/-! ## `(D2) ⇒ Truncated-View` and Operational Properties -/

lemma truncStop_bound {U : Odometer} (hU0 : U [] = 0) {A : AdaptiveAdversary}
    {ε_g : ℝ} (hε : 0 ≤ ε_g) (T : ℕ) :
    ∀ h ∈ stoppedLeaves A (truncStop U A ε_g) T, U (sched A h) ≤ ENNReal.ofReal ε_g := by
  induction T with
  | zero =>
    intro h hh
    simp only [stoppedLeaves, Finset.mem_singleton] at hh
    rw [hh, sched, hU0]
    exact bot_le
  | succ T ih =>
    intro h hh
    simp only [stoppedLeaves, Finset.mem_biUnion] at hh
    rcases hh with ⟨h', hh', hh⟩
    by_cases hs : truncStop U A ε_g h' = true
    · simp only [hs, ↓reduceIte, Finset.mem_singleton] at hh
      rw [hh]; exact ih h' hh'
    · simp [hs] at hh
      rcases hh with ⟨y, _, rfl⟩
      simp only [truncStop, decide_eq_true_eq, not_lt] at hs
      simpa [sched] using hs

/-- **Proposition 1 (Part 3 & Operational Property (i)): `(D2) ⇒ Truncated-View`**
(halting before `U_t` exceeds `ε_g` yields a valid `(ε_g, δ_g)`-DP filter simultaneously for all `ε_g ≥ 0`). -/
theorem d2_implies_truncatedView {δ_g : ℝ} {U : Odometer} (hU0 : U [] = 0)
    (hD2 : D2Valid δ_g U) : TruncatedViewValid δ_g U := by
  intro A ε_g hε T S hsub
  have hfin : ∀ h ∈ S, U (sched A h) ≠ ⊤ := by
    intro h hh
    have hle := truncStop_bound hU0 hε T h (hsub hh)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hbound := hD2 A (truncStop U A ε_g) T S hsub hfin
  have hexp_le : ∑ h ∈ S, Real.exp (U (sched A h)).toReal * transQ A h ≤
      Real.exp ε_g * ∑ h ∈ S, transQ A h := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    apply mul_le_mul_of_nonneg_right _ (transQ_nonneg A h)
    apply Real.exp_le_exp.mpr
    have hle := truncStop_bound hU0 hε T h (hsub hh)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hε] at this
  linarith

/-- **Proposition 1 (Operational Property (ii)): Post-processing closure of `(D2)`.**
For any post-processing map `f : List ℕ → ENNReal → β` preserving `U_τ` and any measurable
target event `B : Set β`, the induced `(Z, U_τ)` pair satisfies the exact `(D2)` bound. -/
theorem d2_post_processing {δ_g : ℝ} {U : Odometer} (hD2 : D2Valid δ_g U)
    {β : Type*} (f : List ℕ → ENNReal → β) (B : Set β)
    (A : AdaptiveAdversary) (stop : StoppingRule) (T : ℕ) :
    let S := (stoppedLeaves A stop T).filter (fun h =>
      U (sched A h) ≠ ⊤ ∧ f h (U (sched A h)) ∈ B)
    ∑ h ∈ S, transP A h - ∑ h ∈ S, Real.exp (U (sched A h)).toReal * transQ A h ≤ δ_g := by
  intro S
  exact hD2 A stop T S (Finset.filter_subset _ _) (fun h hh => (Finset.mem_filter.mp hh).2.1)

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
