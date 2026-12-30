import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.CitedInputs
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.ExtInfo

/-! Small proved instances of the two cited theorems. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

section OneCoordinate

variable {Ω : Type} [Fintype Ω]

theorem prodMean_unit (ν : ProbDist Ω) (F : (Unit → Ω) → ℝ) :
    prodMean ν F = ∑ a, ν.pmf a * F (fun _ => a) := by
  unfold prodMean
  refine Fintype.sum_equiv (Equiv.funUnique Unit Ω) _ _ fun u => ?_
  have h : (fun _ : Unit => (Equiv.funUnique Unit Ω) u) = u := funext fun _ => rfl
  rw [h]
  simp

theorem coordAvg_unit (ν : ProbDist Ω) (F : (Unit → Ω) → ℝ) (u : Unit → Ω) :
    coordAvg ν () F u = prodMean ν F := by
  rw [prodMean_unit]
  unfold coordAvg
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2

/-- The cited level inequality holds on every one-coordinate space, with constant `1` and any
logarithm base larger than one. -/
theorem globalLevelBound_one_coordinate (ν : ProbDist Ω) (f : (Unit → Ω) → ℝ) {b₀ r : ℝ} {d : ℕ}
    (hf : ∀ u, f u = 0 ∨ f u = 1) (hd : 1 ≤ d)
    (hsmall : (d : ℝ) ≤ 1 / 4 * Real.logb b₀ (1 / prodMean ν f))
    (hglob : ∀ T : Finset Unit, T.card ≤ d → ∀ t : Unit → Ω,
      restrictedMean ν T t f ≤ r ^ T.card * prodMean ν f) :
    prodMean ν (fun u => levelPart ν d f u ^ 2) ≤
      prodMean ν f ^ 2 * (1 * r ^ 2 * Real.logb b₀ (1 / prodMean ν f) / d) ^ d := by
  set p := prodMean ν f with hp
  set L := Real.logb b₀ (1 / p) with hL
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL4 : 4 ≤ L := by linarith
  have hp0 : p ≠ 0 := by
    intro h0
    rw [hL, h0] at hL4
    norm_num at hL4
  rcases hd.eq_or_lt with h1 | h1
  · subst h1
    have hlev (u : Unit → Ω) : levelPart ν 1 f u = f u - p := by
      have hS : Finset.powersetCard 1 (Finset.univ : Finset Unit) = {{()}} := by decide
      unfold levelPart efronStein
      rw [hS, Finset.sum_singleton]
      have hl : (Finset.univ : Finset Unit).toList = [()] := by simp
      rw [hl]
      simp only [List.foldr_cons, List.foldr_nil, coordOp, Finset.mem_singleton, ↓reduceIte,
        coordDiff, coordAvg_unit, hp]
    have hsq (u : Unit → Ω) : (f u - p) ^ 2 = f u - 2 * p * f u + p ^ 2 := by
      rcases hf u with h | h <;> rw [h] <;> ring
    have hval : prodMean ν (fun u => levelPart ν 1 f u ^ 2) = p - p ^ 2 := by
      simp only [hlev, hsq, prodMean_unit]
      have h2 (a : Ω) : ν.pmf a * (f (fun _ => a) - 2 * p * f (fun _ => a) + p ^ 2) =
          (1 - 2 * p) * (ν.pmf a * f (fun _ => a)) + p ^ 2 * ν.pmf a := by ring
      simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ν.sum_one, ← prodMean_unit, ← hp]
      ring
    obtain ⟨a, ha⟩ : ∃ a, f (fun _ => a) = 1 := by
      by_contra! hno
      apply hp0
      rw [hp, prodMean_unit]
      exact Finset.sum_eq_zero fun a _ => by
        rw [(hf _).resolve_right (hno a), mul_zero]
    have h3 := hglob {()} (by simp) (fun _ => a)
    have h4 : restrictedMean ν {()} (fun _ => a) f = 1 := by
      unfold restrictedMean
      rw [prodMean_unit]
      simp only [Finset.mem_singleton, ↓reduceIte, ha, mul_one, ν.sum_one]
    rw [h4, Finset.card_singleton, pow_one] at h3
    have hple : p ≤ 1 := by
      rw [hp, prodMean_unit, ← ν.sum_one]
      refine Finset.sum_le_sum fun a _ => ?_
      rcases hf (fun _ => a) with h | h <;> rw [h]
      · simpa using ν.nonneg a
      · rw [mul_one]
    have h5 : 1 ≤ (r * p) ^ 2 := one_le_pow₀ h3
    have h6 : p ^ 2 * (1 * r ^ 2 * L / ((1 : ℕ) : ℝ)) ^ 1 = (r * p) ^ 2 * L := by
      push_cast
      ring
    rw [hval, h6]
    nlinarith [sq_nonneg p]
  · have hS : Finset.powersetCard d (Finset.univ : Finset Unit) = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simpa using h1
    have hlev (u : Unit → Ω) : levelPart ν d f u = 0 := by
      simp only [levelPart, hS, Finset.sum_empty]
    simp only [hlev, prodMean_unit]
    have h2 : 0 ≤ 1 * r ^ 2 * L / d := by positivity
    simp
    positivity

/-- The hypotheses of the cited level inequality are satisfiable: a point of mass `1/2` on one
coordinate, at level one with `r = 2` and logarithm base `2^{1/4}`. -/
theorem globalLevelBound_instance :
    ∃ (ν : ProbDist Bool) (f : (Unit → Bool) → ℝ) (b₀ : ℝ), 1 < b₀ ∧
      (∀ u, f u = 0 ∨ f u = 1) ∧
      ((1 : ℕ) : ℝ) ≤ 1 / 4 * Real.logb b₀ (1 / prodMean ν f) ∧
      ∀ T : Finset Unit, T.card ≤ 1 → ∀ t : Unit → Bool,
        restrictedMean ν T t f ≤ 2 ^ T.card * prodMean ν f := by
  let f : (Unit → Bool) → ℝ := fun u => if u () then 1 else 0
  have hp : prodMean (ProbDist.uniform : ProbDist Bool) f = 1 / 2 := by
    rw [prodMean_unit]
    simp [f, ProbDist.uniform]
  refine ⟨ProbDist.uniform, f, (2 : ℝ) ^ (1 / 4 : ℝ), Real.one_lt_rpow (by norm_num) (by norm_num),
    fun u => ?_, ?_, fun T _ t => ?_⟩
  · simp only [f]
    split_ifs <;> simp
  · rw [hp, Real.logb, Real.log_rpow (by norm_num)]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num
    field_simp
    norm_num
  · rw [hp]
    by_cases hT : () ∈ T
    · have hT1 : T = {()} := by
        ext x
        simp [hT]
      have h1 : restrictedMean ProbDist.uniform T t f = f t := by
        unfold restrictedMean
        rw [prodMean_unit]
        simp only [hT1, Finset.mem_singleton, ↓reduceIte, ← Finset.sum_mul, ProbDist.sum_one,
          one_mul]
      rw [h1, hT1, Finset.card_singleton]
      simp only [f]
      split_ifs <;> norm_num
    · have hT0 : T = ∅ := by
        ext x
        simp [hT]
      have h1 : restrictedMean ProbDist.uniform T t f = 1 / 2 := by
        unfold restrictedMean
        rw [← hp, hT0]
        simp
      rw [h1, hT0]
      norm_num

end OneCoordinate

section ZeroLength

/-- A uniform function takes a prescribed value at a point with probability `1/|β|`. -/
theorem mean_eval_indicator {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] (a : α) (b : β) :
    mean (fun σ : α → β => if σ a = b then (1 : ℝ) else 0) = (Fintype.card β : ℝ)⁻¹ := by
  have h2 (σ : α → β) : (if σ a = b then (1 : ℝ) else 0) =
      ∏ j, if j = a then (if σ j = b then (1 : ℝ) else 0) else 1 := by
    rw [Finset.prod_ite_eq' Finset.univ a (fun j => if σ j = b then (1 : ℝ) else 0)]
    simp
  simp only [h2]
  rw [mean_pi (fun j u => if j = a then (if u = b then (1 : ℝ) else 0) else 1)]
  have h3 (j : α) : mean (fun u : β => if j = a then
      (if u = b then (1 : ℝ) else 0) else 1) =
        if j = a then (Fintype.card β : ℝ)⁻¹ else 1 := by
    split_ifs
    · simp [mean]
    · exact mean_const 1
  simp only [h3, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem map_sum_mul {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (g : α → β)
    (φ : β → ℝ) : (∑ b, (P.map g).pmf b * φ b) = ∑ a, P.pmf a * φ (g a) := by
  classical
  simp only [map_pmf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- The cited hardness statement holds for protocols that exchange no bits: for the hidden layers
`0` and `1` and a uniform prescription of Bob, two silent parties succeed with probability at most
`2^{-4k}`. -/
theorem hidden_layers_silent (k h : ℕ) (hh : 2 ≤ h) :
    ∃ η : ProbDist (AliceInput k h × BobInput k h), ∀ (Pub : Type) [Fintype Pub]
      (σ : SearchProtocol (AliceInput k h) (BobInput k h) (Leaf k h) 0 Pub Unit Unit),
      σ.success η (validLeaves k h) ≤ ((2 : ℝ) ^ (4 * k))⁻¹ := by
  classical
  let x₀ : AliceInput k h := ⟨⟨⟨0, by omega⟩, Even.zero⟩, fun _ _ => false⟩
  let y₀ : ((Fin 1 → Label k) → Label k) → BobInput k h :=
    fun s => ⟨⟨⟨1, by omega⟩, odd_one⟩, s⟩
  refine ⟨ProbDist.uniform.map (fun s => (x₀, y₀ s)), fun Pub _ σ => ?_⟩
  unfold SearchProtocol.success
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hbound (c : Pub × Unit × Unit) :
      (∑ xy : AliceInput k h × BobInput k h,
        ((ProbDist.uniform.map (fun s => (x₀, y₀ s))).prod σ.coins).pmf (xy, c) *
          @ite ℝ (σ.Succeeds (validLeaves k h) c xy.1 xy.2) (Classical.propDecidable _) 1 0) ≤
        σ.coins.pmf c * ((2 : ℝ) ^ (4 * k))⁻¹ := by
    let i₀ := σ.outA c.1 c.2.1 x₀ (fun i => i.elim0)
    let w := leafPath k h i₀
    have hsucc (s : (Fin 1 → Label k) → Label k) :
        σ.Succeeds (validLeaves k h) c x₀ (y₀ s) →
          s (takeBits w 1 (by omega)) = w ⟨1, by omega⟩ := by
      rintro ⟨_, h2⟩
      have h3 : σ.run c x₀ (y₀ s) 0 = fun i => i.elim0 := funext fun i => i.elim0
      rw [h3, mem_validLeaves] at h2
      exact h2.2.symm
    have hsum := map_sum_mul (ProbDist.uniform (α := (Fin 1 → Label k) → Label k))
      (fun s => (x₀, y₀ s)) (fun xy : AliceInput k h × BobInput k h => σ.coins.pmf c *
        @ite ℝ (σ.Succeeds (validLeaves k h) c xy.1 xy.2) (Classical.propDecidable _) 1 0)
    simp only [ProbDist.prod, mul_assoc]
    rw [hsum]
    have hle : (∑ s : (Fin 1 → Label k) → Label k, ProbDist.uniform.pmf s * (σ.coins.pmf c *
        @ite ℝ (σ.Succeeds (validLeaves k h) c x₀ (y₀ s)) (Classical.propDecidable _) 1 0)) ≤
        σ.coins.pmf c * mean (fun s : (Fin 1 → Label k) → Label k =>
          if s (takeBits w 1 (by omega)) = w ⟨1, by omega⟩ then (1 : ℝ) else 0) := by
      unfold mean
      rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      simp only [ProbDist.uniform, one_div]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (σ.coins.nonneg c)
      by_cases hs : σ.Succeeds (validLeaves k h) c x₀ (y₀ s)
      · rw [ite_eq_left hs, ite_eq_left (hsucc s hs)]
      · rw [ite_eq_right hs]
        split_ifs <;> norm_num
    refine hle.trans (le_of_eq ?_)
    rw [mean_eval_indicator]
    simp
  refine (Finset.sum_le_sum fun c _ => hbound c).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, σ.coins.sum_one, one_mul]

end ZeroLength

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
