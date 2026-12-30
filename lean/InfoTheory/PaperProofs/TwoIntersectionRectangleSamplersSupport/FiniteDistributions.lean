import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.RectangleLaws

/-! Finite probability combinators: monadic bind and independent Bernoulli product laws. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

/-- Mixture (monadic bind) of a family of finite distributions. -/
noncomputable def bindLaw {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : ProbDist Ω) (Q : Ω → ProbDist A) : ProbDist A where
  pmf a := ∑ ω : Ω, P.pmf ω * (Q ω).pmf a
  nonneg a := Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) ((Q ω).nonneg a)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]
    exact P.sum_one

theorem eventProb_bindLaw {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : ProbDist Ω) (Q : Ω → ProbDist A) (E : A → Prop) :
    eventProb (bindLaw P Q) E = ∑ ω : Ω, P.pmf ω * eventProb (Q ω) E := by
  classical
  unfold eventProb bindLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem acceptance_bindLaw {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    (P : ProbDist Ω) (Q : Ω → ProbDist (Rectangle X Y)) (x : X) (y : Y) :
    acceptance (bindLaw P Q) x y = ∑ ω : Ω, P.pmf ω * acceptance (Q ω) x y :=
  eventProb_bindLaw P Q (fun R => Contains R x y)

/-- Independent Bernoulli product distribution on `X → Bool`. -/
noncomputable def bernoulliVec {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : ProbDist (X → Bool) where
  pmf b := ∏ x : X, if b x then f x else 1 - f x
  nonneg b := Finset.prod_nonneg fun x _ => by
    cases b x
    · simp; linarith [(hf x).2]
    · simp; exact (hf x).1
  sum_one := by
    classical
    have h := (Fintype.prod_sum (fun (x : X) (v : Bool) => if v then f x else 1 - f x)).symm
    rw [h]
    apply Finset.prod_eq_one
    intro x _
    simp

theorem eventProb_bernoulliVec_coord {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x₀ : X) :
    eventProb (bernoulliVec f hf) (fun b => b x₀ = true) = f x₀ := by
  classical
  simp only [eventProb, bernoulliVec]
  let g : X → Bool → ℝ := fun x v =>
    if x = x₀ then (if v then f x₀ else 0) else (if v then f x else 1 - f x)
  have hterm (b : X → Bool) :
      (∏ x : X, if b x then f x else 1 - f x) * (if b x₀ = true then 1 else 0) =
        ∏ x : X, g x (b x) := by
    by_cases h0 : b x₀ = true
    · simp only [h0, ↓reduceIte, mul_one]
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x = x₀
      · subst hx; simp [g, h0]
      · simp [g, hx]
    · rw [ite_eq_right h0, mul_zero]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ x₀)
      have hfalse : b x₀ = false := by
        cases hb : b x₀
        · rfl
        · exact absurd hb h0
      dsimp only [g]
      simp [hfalse]
  trans (∑ b : X → Bool, ∏ x : X, g x (b x))
  · exact Finset.sum_congr rfl fun b _ => by convert hterm b
  rw [← Fintype.prod_sum g]
  rw [Finset.prod_eq_single x₀]
  · simp [g]
  · intro x _ hx
    simp [g, hx]
  · intro h; exact absurd (Finset.mem_univ x₀) h

/-- Independent Bernoulli random subset of `X`, where each `x` is included with probability `f x`. -/
noncomputable def bernoulliSetLaw {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : ProbDist (Finset X) :=
  (bernoulliVec f hf).map (fun b => Finset.univ.filter (fun x => b x = true))

theorem eventProb_bernoulliSetLaw_mem {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x₀ : X) :
    eventProb (bernoulliSetLaw f hf) (fun A => x₀ ∈ A) = f x₀ := by
  classical
  unfold bernoulliSetLaw
  rw [eventProb_map]
  have hcongr : ∀ b : X → Bool,
      (x₀ ∈ Finset.univ.filter (fun x => b x = true)) ↔ b x₀ = true := by
    intro b; simp
  rw [eventProb_congr _ hcongr]
  exact eventProb_bernoulliVec_coord f hf x₀

/-- Product of two independent Bernoulli set laws has exact acceptance probability `f x * g y`. -/
theorem acceptance_bernoulliProd {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (x : X) (y : Y) :
    acceptance ((bernoulliSetLaw f hf).prod (bernoulliSetLaw g hg)) x y = f x * g y := by
  unfold acceptance Contains
  rw [eventProb_prod (bernoulliSetLaw f hf) (bernoulliSetLaw g hg) (fun A => x ∈ A) (fun B => y ∈ B)]
  rw [eventProb_bernoulliSetLaw_mem, eventProb_bernoulliSetLaw_mem]

/-- Exact probability of a specific subset under `bernoulliSetLaw`. -/
theorem bernoulliSetLaw_pmf {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (M : Finset X) :
    (bernoulliSetLaw f hf).pmf M = ∏ x : X, if x ∈ M then f x else 1 - f x := by
  classical
  simp only [bernoulliSetLaw, ProbDist.map, bernoulliVec]
  let bM : X → Bool := fun x => decide (x ∈ M)
  rw [Finset.sum_eq_single bM]
  · have hfilt : Finset.univ.filter (fun x => bM x = true) = M := by
      ext x; simp [bM]
    simp only [hfilt, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro x _
    by_cases hx : x ∈ M <;> simp [bM, hx]
  · intro b _ hb
    have hne : Finset.univ.filter (fun x => b x = true) ≠ M := by
      intro heq
      apply hb
      funext x
      have := Finset.ext_iff.mp heq x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases hbx : b x
      · simp [bM, ← this, hbx]
      · simp [bM, ← this, hbx]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ bM) h

/-- Probability that a Bernoulli random subset is disjoint from `S` and contains a fixed `x₀ ∉ S` (or just disjoint from `S`). -/
theorem eventProb_bernoulliSetLaw_disjoint {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (S : Finset X) :
    eventProb (bernoulliSetLaw f hf) (fun M => Disjoint M S) = ∏ x ∈ S, (1 - f x) := by
  classical
  unfold bernoulliSetLaw
  rw [eventProb_map]
  have hcongr : ∀ b : X → Bool,
      Disjoint (Finset.univ.filter (fun x => b x = true)) S ↔ ∀ x ∈ S, b x = false := by
    intro b
    rw [Finset.disjoint_left]
    constructor
    · intro h x hx
      cases hbx : b x
      · rfl
      · exact absurd hx (h (by simp [hbx]))
    · intro h x hx hxS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [h x hxS] at hx
      exact Bool.false_ne_true hx
  rw [eventProb_congr _ hcongr]
  simp only [eventProb, bernoulliVec]
  let g : X → Bool → ℝ := fun x v =>
    if x ∈ S then (if v then 0 else 1 - f x) else (if v then f x else 1 - f x)
  have hterm (b : X → Bool) :
      (∏ x : X, if b x then f x else 1 - f x) * (if ∀ x ∈ S, b x = false then 1 else 0) =
        ∏ x : X, g x (b x) := by
    by_cases hS : ∀ x ∈ S, b x = false
    · rw [ite_eq_left hS, mul_one]
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ S
      · simp [g, hx, hS x hx]
      · simp [g, hx]
    · rw [ite_eq_right hS, mul_zero]
      push Not at hS
      obtain ⟨x₀, hx₀S, hbx₀⟩ := hS
      have htrue : b x₀ = true := by
        cases h : b x₀
        · exact absurd h hbx₀
        · rfl
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ x₀)
      dsimp only [g]
      simp [hx₀S, htrue]
  trans (∑ b : X → Bool, ∏ x : X, g x (b x))
  · exact Finset.sum_congr rfl fun b _ => by convert hterm b
  rw [← Fintype.prod_sum g]
  have hfactor : ∀ x : X, (∑ v : Bool, g x v) = if x ∈ S then 1 - f x else 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [g, hx, Fintype.sum_bool]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext x; simp

theorem eventProb_bernoulliSetLaw_mem_and_disjoint {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (S : Finset X) {x₀ : X} (hx₀ : x₀ ∉ S) :
    eventProb (bernoulliSetLaw f hf) (fun M => x₀ ∈ M ∧ Disjoint M S) =
      f x₀ * ∏ x ∈ S, (1 - f x) := by
  classical
  unfold bernoulliSetLaw
  rw [eventProb_map]
  have hcongr : ∀ b : X → Bool,
      (x₀ ∈ Finset.univ.filter (fun x => b x = true) ∧
        Disjoint (Finset.univ.filter (fun x => b x = true)) S) ↔
        (b x₀ = true ∧ ∀ x ∈ S, b x = false) := by
    intro b
    rw [Finset.disjoint_left]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, hS⟩
      refine ⟨h0, fun x hx => ?_⟩
      cases hbx : b x
      · rfl
      · exact absurd hx (hS hbx)
    · rintro ⟨h0, hS⟩
      refine ⟨h0, fun x hbx hxS => ?_⟩
      rw [hS x hxS] at hbx
      exact Bool.false_ne_true hbx
  rw [eventProb_congr _ hcongr]
  simp only [eventProb, bernoulliVec]
  let g : X → Bool → ℝ := fun x v =>
    if x = x₀ then (if v then f x₀ else 0)
    else if x ∈ S then (if v then 0 else 1 - f x)
    else (if v then f x else 1 - f x)
  have hterm (b : X → Bool) :
      (∏ x : X, if b x then f x else 1 - f x) *
        (if b x₀ = true ∧ ∀ x ∈ S, b x = false then 1 else 0) =
        ∏ x : X, g x (b x) := by
    by_cases hcond : b x₀ = true ∧ ∀ x ∈ S, b x = false
    · rw [ite_eq_left hcond, mul_one]
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x = x₀
      · subst hx; simp [g, hcond.1]
      · by_cases hxS : x ∈ S
        · simp [g, hx, hxS, hcond.2 x hxS]
        · simp [g, hx, hxS]
    · rw [ite_eq_right hcond, mul_zero]
      symm
      by_cases h0 : b x₀ = true
      · have hS : ¬ ∀ x ∈ S, b x = false := fun h => hcond ⟨h0, h⟩
        push Not at hS
        obtain ⟨x₁, hx₁S, hbx₁⟩ := hS
        have hx₁ne : x₁ ≠ x₀ := fun heq => hx₀ (heq ▸ hx₁S)
        have htrue : b x₁ = true := by
          cases h : b x₁
          · exact absurd h hbx₁
          · rfl
        apply Finset.prod_eq_zero (Finset.mem_univ x₁)
        dsimp only [g]
        simp [hx₁ne, hx₁S, htrue]
      · have hfalse : b x₀ = false := by
          cases h : b x₀
          · rfl
          · exact absurd h h0
        apply Finset.prod_eq_zero (Finset.mem_univ x₀)
        dsimp only [g]
        simp [hfalse]
  trans (∑ b : X → Bool, ∏ x : X, g x (b x))
  · exact Finset.sum_congr rfl fun b _ => by convert hterm b
  rw [← Fintype.prod_sum g]
  have hfactor : ∀ x : X, (∑ v : Bool, g x v) =
      if x = x₀ then f x₀ else if x ∈ S then 1 - f x else 1 := by
    intro x
    by_cases hx : x = x₀
    · subst hx; simp [g, Fintype.sum_bool]
    · by_cases hxS : x ∈ S <;> simp [g, hx, hxS, Fintype.sum_bool]
  simp_rw [hfactor]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
  simp only [↓reduceIte]
  congr 1
  have hrest : ∀ x ∈ Finset.univ.erase x₀,
      (if x = x₀ then f x₀ else if x ∈ S then 1 - f x else 1) =
        if x ∈ S then 1 - f x else 1 := by
    intro x hx
    simp [Finset.ne_of_mem_erase hx]
  rw [Finset.prod_congr rfl hrest, Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨And.right, fun hxS => ⟨fun heq => hx₀ (heq ▸ hxS), hxS⟩⟩

/-- `rectangleCost ≥ 1` whenever the promise is nonempty and disjoint. -/
theorem rectangleCost_ge_one {X Y : Type*} [Fintype X] [Fintype Y]
    (yes no : X → Y → Prop) (hne : ∃ x y, yes x y) (hdisj : ∀ x y, yes x y → ¬ no x y) :
    1 ≤ rectangleCost yes no := by
  unfold rectangleCost
  apply le_csInf
  · obtain ⟨P, α, h⟩ := sampler_of_disjoint yes no hne hdisj
    exact ⟨thresholdCost α, P, α, h, rfl⟩
  · rintro _ ⟨_, α, h, rfl⟩
    exact thresholdCost_ge_one h.1 h.2.1

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
