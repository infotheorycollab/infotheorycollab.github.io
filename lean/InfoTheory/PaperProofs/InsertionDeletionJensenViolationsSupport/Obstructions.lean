import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.ChannelBasics
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Data-Processing Obstructions to Fragment Simulation and Resampling (Proposition 2)

Formalizes Proposition 2 of *Fixed-Blocklength Jensen Violations, Exact Asymptotics, and Boundary
Convexity for the Insertion--Deletion Channel*:
1. **Interleaving obstruction for fixed routing:** Routing 3 bits `(x1, x2, x3)` to `(A, B, A)`
   where `A = BDC(1/2)` and `B = Id`. For inputs `011` and `110`,
   `tvDistance(P_{Y_A, Y_B | 011}, P_{Y_A, Y_B | 110}) = 1/4 < 1/2 = tvDistance(P_{Y | 011}, P_{Y | 110})`,
   so no stochastic kernel can simulate `Y` from `(Y_A, Y_B)`.
2. **Position--value coupling obstruction:** For `n = 2`, `x = 01`, `IDS(0, s)` (`s ∈ (0, 1)`)
   conditioned on `k = 1` kept bit (i.e., output length `|y| = 3`), the exact conditional law on
   `{0, 1}^3` is `P_Gal(y1 y2 y3 | 01, k=1) = (1/8) * (1_{y1=0} + 1_{y3=1})`, which has total
   variation distance `1/4` from the uniform distribution `U_3`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators
open InfoTheory InfoTheory.Problems.InsertionDeletionChannel

/-! ## Part 1: Three-bit routing interleaving obstruction -/

/-- Branch-A outputs on 2 bits under BDC(1/2), paired with branch-B output (1 bit). -/
abbrev BranchOut := OutType 2 × Bool

/-- Concatenated output on 3 bits routed to `(A, B, A)` where `A = BDC(1/2)`, `B = Id`. -/
abbrev ConcatOut := OutType 3

/-- Law of `(Y_A, Y_B)` for 3-bit input `x` routed to `(A, B, A)` with `A = BDC(1/2)`, `B = Id`. -/
noncomputable def routingBranchDist (x : Fin 3 → Bool) : ProbDist BranchOut :=
  let m0 : Bool × Bool → BranchOut := fun s =>
    let yA : List Bool := (if s.1 then [x 0] else []) ++ (if s.2 then [x 2] else [])
    let k : Fin 5 := ⟨yA.length, by rcases s with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [yA]⟩
    (⟨k, fun i => yA.get ⟨i.val, i.isLt⟩⟩, x 1)
  (ProbDist.uniform : ProbDist (Bool × Bool)).map m0

/-- Law of concatenated output `Y` for 3-bit input `x` routed to `(A, B, A)` with `A = BDC(1/2)`, `B = Id`. -/
noncomputable def routingConcatDist (x : Fin 3 → Bool) : ProbDist ConcatOut :=
  let m0 : Bool × Bool → ConcatOut := fun s =>
    let y : List Bool := (if s.1 then [x 0] else []) ++ [x 1] ++ (if s.2 then [x 2] else [])
    let k : Fin 7 := ⟨y.length, by rcases s with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [y]⟩
    ⟨k, fun i => y.get ⟨i.val, i.isLt⟩⟩
  (ProbDist.uniform : ProbDist (Bool × Bool)).map m0

/-- Input `011 : Fin 3 → Bool`. -/
def x011 : Fin 3 → Bool := ![false, true, true]

/-- Input `110 : Fin 3 → Bool`. -/
def x110 : Fin 3 → Bool := ![true, true, false]

private lemma tvDistance_eq_half_sum {α : Type*} [Fintype α] (P Q : ProbDist α) :
    tvDistance P Q = (1 / 2 : ℝ) * ∑ a : α, |P.pmf a - Q.pmf a| := rfl

/-- Data-processing inequality for total variation under any stochastic kernel `K : α → ProbDist β`. -/
lemma tvDistance_postprocess_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : ProbDist α) (K : α → ProbDist β)
    (PK QK : ProbDist β)
    (hPK : ∀ b, PK.pmf b = ∑ a, P.pmf a * (K a).pmf b)
    (hQK : ∀ b, QK.pmf b = ∑ a, Q.pmf a * (K a).pmf b) :
    tvDistance PK QK ≤ tvDistance P Q := by
  rw [tvDistance_eq_half_sum, tvDistance_eq_half_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : β, |PK.pmf b - QK.pmf b|
      = ∑ b : β, |∑ a : α, (P.pmf a - Q.pmf a) * (K a).pmf b| := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [hPK, hQK, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl (fun a _ => by ring)
    _ ≤ ∑ b : β, ∑ a : α, |(P.pmf a - Q.pmf a) * (K a).pmf b| :=
        Finset.sum_le_sum (fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ a : α, ∑ b : β, |P.pmf a - Q.pmf a| * (K a).pmf b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg ((K a).nonneg b)]
    _ = ∑ a : α, |P.pmf a - Q.pmf a| := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.mul_sum, (K a).sum_one, mul_one]

/-- Helper: compute TV distance between two pushforwards of `uniform (Bool × Bool)` when we know
their support explicitly. -/
private lemma tvDistance_map_uniform_bool2 {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Bool × Bool → α) :
    tvDistance ((ProbDist.uniform : ProbDist (Bool × Bool)).map f)
               ((ProbDist.uniform : ProbDist (Bool × Bool)).map g) =
      (1 / 2 : ℝ) * ∑ a ∈ ({f (false, false), f (false, true), f (true, false), f (true, true),
                           g (false, false), g (false, true), g (true, false), g (true, true)} : Finset α),
        |((ProbDist.uniform : ProbDist (Bool × Bool)).map f).pmf a -
         ((ProbDist.uniform : ProbDist (Bool × Bool)).map g).pmf a| := by
  rw [tvDistance_eq_half_sum]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_)
  have hf : ∀ s : Bool × Bool, f s ≠ a := by
    intro ⟨b1, b2⟩ h; apply ha
    cases b1 <;> cases b2 <;> simp [h]
  have hg : ∀ s : Bool × Bool, g s ≠ a := by
    intro ⟨b1, b2⟩ h; apply ha
    cases b1 <;> cases b2 <;> simp [h]
  have h1 : ((ProbDist.uniform : ProbDist (Bool × Bool)).map f).pmf a = 0 := by
    simp only [ProbDist.map]
    refine Finset.sum_eq_zero (fun s _ => by simp [hf s])
  have h2 : ((ProbDist.uniform : ProbDist (Bool × Bool)).map g).pmf a = 0 := by
    simp only [ProbDist.map]
    refine Finset.sum_eq_zero (fun s _ => by simp [hg s])
  simp [h1, h2]

private lemma map_uniform_bool2_pmf {α : Type*} [Fintype α] [DecidableEq α]
    (f : Bool × Bool → α) (a : α) :
    ((ProbDist.uniform : ProbDist (Bool × Bool)).map f).pmf a =
      ((if f (false, false) = a then (1 / 4 : ℝ) else 0) +
       (if f (false, true) = a then (1 / 4 : ℝ) else 0)) +
      ((if f (true, false) = a then (1 / 4 : ℝ) else 0) +
       (if f (true, true) = a then (1 / 4 : ℝ) else 0)) := by
  simp only [ProbDist.map, ProbDist.uniform, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  norm_num
  split_ifs <;> ring

/-- Proposition 2(1): `tvDistance(P_{Y_A, Y_B | 011}, P_{Y_A, Y_B | 110}) = 1/4` and
`tvDistance(P_{Y | 011}, P_{Y | 110}) = 1/2`. -/
theorem prop2_routing_tv :
    tvDistance (routingBranchDist x011) (routingBranchDist x110) = 1 / 4 ∧
    tvDistance (routingConcatDist x011) (routingConcatDist x110) = 1 / 2 := by
  constructor
  · unfold routingBranchDist
    rw [tvDistance_map_uniform_bool2]
    -- The 4 outputs for `011` are `(ε,1), (1,1), (0,1), (01,1)` and for `110` are `(ε,1), (0,1), (1,1), (10,1)`.
    -- Only `(01,1)` and `(10,1)` differ!
    set f : Bool × Bool → BranchOut := fun s =>
      let yA : List Bool := (if s.1 then [x011 0] else []) ++ (if s.2 then [x011 2] else [])
      (⟨⟨yA.length, by rcases s with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [yA]⟩, fun i => yA.get ⟨i.val, i.isLt⟩⟩, x011 1)
    set g : Bool × Bool → BranchOut := fun s =>
      let yA : List Bool := (if s.1 then [x110 0] else []) ++ (if s.2 then [x110 2] else [])
      (⟨⟨yA.length, by rcases s with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [yA]⟩, fun i => yA.get ⟨i.val, i.isLt⟩⟩, x110 1)
    have h00 : g (false, false) = f (false, false) := by decide
    have h01 : g (false, true) = f (true, false) := by decide
    have h10 : g (true, false) = f (false, true) := by decide
    have hset : ({f (false, false), f (false, true), f (true, false), f (true, true),
                  g (false, false), g (false, true), g (true, false), g (true, true)} : Finset BranchOut) =
        {f (false, false), f (false, true), f (true, false), f (true, true), g (true, true)} := by
      rw [h00, h01, h10]
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    have hne1 : f (false, false) ∉ ({f (false, true), f (true, false), f (true, true), g (true, true)} : Finset BranchOut) := by decide
    have hne2 : f (false, true) ∉ ({f (true, false), f (true, true), g (true, true)} : Finset BranchOut) := by decide
    have hne3 : f (true, false) ∉ ({f (true, true), g (true, true)} : Finset BranchOut) := by decide
    have hne4 : f (true, true) ∉ ({g (true, true)} : Finset BranchOut) := by decide
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_insert hne4,
      Finset.sum_singleton]
    simp_rw [map_uniform_bool2_pmf]
    -- All `if` conditions are decidable on `BranchOut`!
    have d1 : f (false, false) = f (false, false) := rfl
    have d2 : f (false, true) ≠ f (false, false) := by decide
    have d3 : f (true, false) ≠ f (false, false) := by decide
    have d4 : f (true, true) ≠ f (false, false) := by decide
    have d5 : g (false, true) ≠ f (false, false) := by decide
    have d6 : g (true, false) ≠ f (false, false) := by decide
    have d7 : g (true, true) ≠ f (false, false) := by decide
    have d8 : f (false, false) ≠ f (false, true) := by decide
    have d9 : f (true, false) ≠ f (false, true) := by decide
    have d10 : f (true, true) ≠ f (false, true) := by decide
    have d11 : g (false, false) ≠ f (false, true) := by decide
    have d12 : g (false, true) ≠ f (false, true) := by decide
    have d13 : g (true, true) ≠ f (false, true) := by decide
    have d14 : f (false, false) ≠ f (true, false) := by decide
    have d15 : f (false, true) ≠ f (true, false) := by decide
    have d16 : f (true, true) ≠ f (true, false) := by decide
    have d17 : g (false, false) ≠ f (true, false) := by decide
    have d18 : g (true, false) ≠ f (true, false) := by decide
    have d19 : g (true, true) ≠ f (true, false) := by decide
    have d20 : f (false, false) ≠ f (true, true) := by decide
    have d21 : f (false, true) ≠ f (true, true) := by decide
    have d22 : f (true, false) ≠ f (true, true) := by decide
    have d23 : g (false, false) ≠ f (true, true) := by decide
    have d24 : g (false, true) ≠ f (true, true) := by decide
    have d25 : g (true, false) ≠ f (true, true) := by decide
    have d26 : g (true, true) ≠ f (true, true) := by decide
    have d27 : f (false, false) ≠ g (true, true) := by decide
    have d28 : f (false, true) ≠ g (true, true) := by decide
    have d29 : f (true, false) ≠ g (true, true) := by decide
    have d30 : f (true, true) ≠ g (true, true) := by decide
    have d31 : g (false, false) ≠ g (true, true) := by decide
    have d32 : g (false, true) ≠ g (true, true) := by decide
    have d33 : g (true, false) ≠ g (true, true) := by decide
    simp only [h00, h01, h10, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16,
      d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, ↓reduceIte]
    norm_num
  · unfold routingConcatDist
    rw [tvDistance_map_uniform_bool2]
    set f : Bool × Bool → ConcatOut := fun s =>
      let y : List Bool := (if s.1 then [x011 0] else []) ++ [x011 1] ++ (if s.2 then [x011 2] else [])
      ⟨⟨y.length, by rcases s with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [y]⟩, fun i => y.get ⟨i.val, i.isLt⟩⟩
    set g : Bool × Bool → ConcatOut := fun s =>
      let y : List Bool := (if s.1 then [x110 0] else []) ++ [x110 1] ++ (if s.2 then [x110 2] else [])
      ⟨⟨y.length, by rcases s with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [y]⟩, fun i => y.get ⟨i.val, i.isLt⟩⟩
    have h00 : g (false, false) = f (false, false) := by decide
    have h10 : g (true, false) = f (false, true) := by decide
    have hset : ({f (false, false), f (false, true), f (true, false), f (true, true),
                  g (false, false), g (false, true), g (true, false), g (true, true)} : Finset ConcatOut) =
        {f (false, false), f (false, true), f (true, false), f (true, true), g (false, true), g (true, true)} := by
      rw [h00, h10]
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    have hne1 : f (false, false) ∉ ({f (false, true), f (true, false), f (true, true), g (false, true), g (true, true)} : Finset ConcatOut) := by decide
    have hne2 : f (false, true) ∉ ({f (true, false), f (true, true), g (false, true), g (true, true)} : Finset ConcatOut) := by decide
    have hne3 : f (true, false) ∉ ({f (true, true), g (false, true), g (true, true)} : Finset ConcatOut) := by decide
    have hne4 : f (true, true) ∉ ({g (false, true), g (true, true)} : Finset ConcatOut) := by decide
    have hne5 : g (false, true) ∉ ({g (true, true)} : Finset ConcatOut) := by decide
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_insert hne4,
      Finset.sum_insert hne5, Finset.sum_singleton]
    simp_rw [map_uniform_bool2_pmf]
    -- Reduce every equality/inequality via `decide`
    have e : ∀ a b : Bool × Bool, f a ≠ g b → (f a = g b ↔ False) := fun _ _ h => iff_false_intro h
    have hf_ne : ∀ a b : Bool × Bool, a ≠ b → f a ≠ f b := by decide
    have hg_ne : ∀ a b : Bool × Bool, a ≠ b → g a ≠ g b := by decide
    have hfg1 : f (false, false) ≠ g (false, true) := by decide
    have hfg2 : f (false, false) ≠ g (true, true) := by decide
    have hfg3 : f (false, true) ≠ g (false, true) := by decide
    have hfg4 : f (false, true) ≠ g (true, true) := by decide
    have hfg5 : f (true, false) ≠ g (false, true) := by decide
    have hfg6 : f (true, false) ≠ g (true, true) := by decide
    have hfg7 : f (true, true) ≠ g (false, true) := by decide
    have hfg8 : f (true, true) ≠ g (true, true) := by decide
    have hgf1 : g (false, true) ≠ f (false, false) := hfg1.symm
    have hgf2 : g (true, true) ≠ f (false, false) := hfg2.symm
    have hgf3 : g (false, true) ≠ f (false, true) := hfg3.symm
    have hgf4 : g (true, true) ≠ f (false, true) := hfg4.symm
    have hgf5 : g (false, true) ≠ f (true, false) := hfg5.symm
    have hgf6 : g (true, true) ≠ f (true, false) := hfg6.symm
    have hgf7 : g (false, true) ≠ f (true, true) := hfg7.symm
    have hgf8 : g (true, true) ≠ f (true, true) := hfg8.symm
    simp only [h00, h10, hfg1, hfg2, hfg3, hfg4, hfg5, hfg6, hfg7, hfg8,
      hgf1, hgf2, hgf3, hgf4, hgf5, hgf6, hgf7, hgf8,
      hf_ne (false, false) (false, true) (by decide),
      hf_ne (false, false) (true, false) (by decide),
      hf_ne (false, false) (true, true) (by decide),
      hf_ne (false, true) (false, false) (by decide),
      hf_ne (false, true) (true, false) (by decide),
      hf_ne (false, true) (true, true) (by decide),
      hf_ne (true, false) (false, false) (by decide),
      hf_ne (true, false) (false, true) (by decide),
      hf_ne (true, false) (true, true) (by decide),
      hf_ne (true, true) (false, false) (by decide),
      hf_ne (true, true) (false, true) (by decide),
      hf_ne (true, true) (true, false) (by decide),
      hg_ne (false, true) (true, true) (by decide),
      hg_ne (true, true) (false, true) (by decide),
      ↓reduceIte]
    norm_num

/-- Corollary of Proposition 2(1): no stochastic kernel `K` can simulate `Y` from `(Y_A, Y_B)`. -/
theorem prop2_no_routing_kernel :
    ¬ ∃ K : BranchOut → ProbDist ConcatOut,
      (∀ y, (routingConcatDist x011).pmf y = ∑ ab, (routingBranchDist x011).pmf ab * (K ab).pmf y) ∧
      (∀ y, (routingConcatDist x110).pmf y = ∑ ab, (routingBranchDist x110).pmf ab * (K ab).pmf y) := by
  rintro ⟨K, h1, h2⟩
  have hdp := tvDistance_postprocess_le (routingBranchDist x011) (routingBranchDist x110) K
    (routingConcatDist x011) (routingConcatDist x110) h1 h2
  have ⟨hA, hB⟩ := prop2_routing_tv
  linarith

/-! ## Part 2: Position--value coupling obstruction for replacement simulation -/

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun y := (y 0, y 1, y 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

/-- Conditional output law on `{0, 1}^3` for `n = 2`, `x = 01`, `IDS(0, s)` given `k = 1` kept bit. -/
noncomputable def galCond01Dist : ProbDist (Fin 3 → Bool) where
  pmf y := (1 / 8 : ℝ) * ((if y 0 = false then 1 else 0) + (if y 2 = true then 1 else 0))
  nonneg y := by split_ifs <;> norm_num
  sum_one := by
    rw [Fintype.sum_equiv fin3BoolEquiv _
      (fun t : Bool × Bool × Bool =>
        (1 / 8 : ℝ) * ((if t.1 = false then 1 else 0) + (if t.2.2 = true then 1 else 0)))
      (fun y => by
        change (1 / 8 : ℝ) * ((if y 0 = false then 1 else 0) + (if y 2 = true then 1 else 0)) =
               (1 / 8 : ℝ) * ((if y 0 = false then 1 else 0) + (if y 2 = true then 1 else 0))
        rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- Proposition 2(2a): For `s ∈ (0, 1)`, `idsProb 0 s [false, true] [y0, y1, y2]` equals
`2 s (1 - s) * galCond01Dist.pmf y` (so conditioning on `|Y| = 3`, i.e., `k = 1` kept bit,
yields `galCond01Dist` identically). -/
theorem prop2_gal_cond_law (s : ℝ) (y : Fin 3 → Bool) :
    idsProb 0 s [false, true] [y 0, y 1, y 2] =
      (2 * s * (1 - s)) * galCond01Dist.pmf y := by
  simp only [idsProb, galCond01Dist]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> norm_num <;> ring

/-- Proposition 2(2b): The total variation distance between `galCond01Dist` and `U_3` is `1/4`. -/
theorem prop2_resampling_tv :
    tvDistance galCond01Dist (ProbDist.uniform : ProbDist (Fin 3 → Bool)) = 1 / 4 := by
  rw [tvDistance_eq_half_sum]
  rw [Fintype.sum_equiv fin3BoolEquiv _
    (fun t : Bool × Bool × Bool =>
      |(1 / 8 : ℝ) * ((if t.1 = false then 1 else 0) + (if t.2.2 = true then 1 else 0)) - (1 / 8 : ℝ)|)
    (fun y => by
      simp only [galCond01Dist, ProbDist.uniform, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
      rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
