import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.ShiftJensen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sharpened Product-Distribution Rectangle Corruption (Lemma 1)

Self-contained proof of Lemma 1: for every `n ≥ 1`, every combinatorial rectangle
`A × B ⊆ {0, 1}^n × {0, 1}^n` with `R = μ₀(A × B) > 0`, and every `D ⊆ Fin n`,
```
(1 / n) ∑ i ∈ D, μ_i(A × B)
  ≥ R * (|D| / n - 3 * √2 * √(|D| / n) * √(ln (1 / R) / n))
  ≥ R * (|D| / n - 3 * √2 * √(ln (1 / R) / n)).
```
-/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset Real
open scoped BigOperators

/-- Single-coordinate disjoint distribution `π` on `Bool × Bool`:
    `π(0, 0) = 1/2`, `π(1, 0) = 1/4`, `π(0, 1) = 1/4`, `π(1, 1) = 0`. -/
noncomputable def piCoord : ProbDist (Bool × Bool) where
  pmf := fun xy => match xy with
    | (false, false) => 1 / 2
    | (true, false) => 1 / 4
    | (false, true) => 1 / 4
    | (true, true) => 0
  nonneg := by rintro ⟨a, b⟩; cases a <;> cases b <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    norm_num

/-- The `n`-fold product disjoint distribution `μ₀ = π^{⊗ n}` on `{0, 1}^n × {0, 1}^n`. -/
noncomputable def mu0 (n : ℕ) : ProbDist ((Fin n → Bool) × (Fin n → Bool)) where
  pmf := fun xy => ∏ j : Fin n, piCoord.pmf (xy.1 j, xy.2 j)
  nonneg := fun xy => Finset.prod_nonneg fun j _ => piCoord.nonneg _
  sum_one := by
    let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun xy j => (xy.1 j, xy.2 j)
        invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    have hpi := Finset.sum_prod_piFinset (Finset.univ : Finset (Bool × Bool))
      (fun (_ : Fin n) p => piCoord.pmf p)
    simpa only [e, Equiv.coe_fn_symm_mk, Fintype.piFinset_univ, piCoord.sum_one,
      Finset.prod_const_one] using hpi

/-- The corrupted distribution `μ_i`: coordinate `i` is fixed to `(true, true)`,
    and all other coordinates `j ≠ i` are drawn independently from `π`. -/
noncomputable def muI (n : ℕ) (i : Fin n) : ProbDist ((Fin n → Bool) × (Fin n → Bool)) where
  pmf := fun xy =>
    if xy.1 i = true ∧ xy.2 i = true then
      ∏ j ∈ Finset.univ.erase i, piCoord.pmf (xy.1 j, xy.2 j)
    else 0
  nonneg := fun xy => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ => piCoord.nonneg _
    · exact le_rfl
  sum_one := by
    let e : ((Fin n → Bool) × (Fin n → Bool)) ≃
        ((Bool × Bool) × ({j : Fin n // j ≠ i} → Bool × Bool)) :=
      { toFun := fun xy => ((xy.1 i, xy.2 i), fun j => (xy.1 j.1, xy.2 j.1))
        invFun := fun p =>
          (fun j => if h : j = i then p.1.1 else (p.2 ⟨j, h⟩).1,
           fun j => if h : j = i then p.1.2 else (p.2 ⟨j, h⟩).2)
        left_inv := fun ⟨x, y⟩ => by
          ext j <;> by_cases h : j = i <;> simp [h]
        right_inv := fun ⟨⟨a, b⟩, f⟩ => by
          ext j
          · simp
          · simp
          · simp [j.2]
          · simp [j.2] }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hsimp : ∀ ab : Bool × Bool, ∀ f : {j : Fin n // j ≠ i} → Bool × Bool,
        (if (e.symm (ab, f)).1 i = true ∧ (e.symm (ab, f)).2 i = true then
          ∏ j ∈ Finset.univ.erase i, piCoord.pmf ((e.symm (ab, f)).1 j, (e.symm (ab, f)).2 j)
        else 0) =
        if ab = (true, true) then ∏ j : {j : Fin n // j ≠ i}, piCoord.pmf (f j) else 0 := by
      intro ⟨a, b⟩ f
      simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Prod.mk.injEq]
      split_ifs with h
      · rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i)
          (by intro j; simp)]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [j.2]
      · rfl
    simp_rw [hsimp]
    rw [Finset.sum_eq_single (true, true)]
    · simp only [↓reduceIte]
      have hpi := Finset.sum_prod_piFinset (Finset.univ : Finset (Bool × Bool))
        (fun (_ : {j : Fin n // j ≠ i}) p => piCoord.pmf p)
      simpa only [Fintype.piFinset_univ, piCoord.sum_one, Finset.prod_const_one] using hpi
    · intro ab _ hab
      simp [hab]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform singleton mixture `ν = (1/n) ∑_i μ_i`. -/
noncomputable def nuDist (n : ℕ) (hn : 0 < n) : ProbDist ((Fin n → Bool) × (Fin n → Bool)) where
  pmf := fun xy => (1 / (n : ℝ)) * ∑ i : Fin n, (muI n i).pmf xy
  nonneg := fun xy => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (muI n i).nonneg xy)
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [(muI n _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp

/-- Mass of a combinatorial rectangle `A × B` under a distribution `P`. -/
noncomputable def rectMass {n : ℕ} (P : ProbDist ((Fin n → Bool) × (Fin n → Bool)))
    (A B : Finset (Fin n → Bool)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, P.pmf (x, y)

/-! ### Binary Pinsker inequality and uniform-subset entropy subadditivity -/

/-- Natural-log binary entropy `h_e(p) = -p ln p - (1 - p) ln (1 - p)` with `0 ln 0 = 0`. -/
noncomputable def natBinEnt (p : ℝ) : ℝ :=
  -(p * Real.log p) - ((1 - p) * Real.log (1 - p))

/-- Binary Pinsker inequality in nats: `ln 2 - h_e(p) ≥ (1/2) * (2p - 1)^2` for `p ∈ [0, 1]`. -/
theorem binary_pinsker_nat {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2 : ℝ) * (2 * p - 1) ^ 2 ≤ Real.log 2 - natBinEnt p := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp only [natBinEnt, zero_mul, Real.log_zero, sub_zero, Real.log_one, mul_zero, neg_zero]
    linarith
  rcases hp1.eq_or_lt with rfl | hp1'
  · simp only [natBinEnt, sub_self, Real.log_zero, mul_zero, Real.log_one, neg_zero, sub_zero]
    linarith
  -- Interior case: p ∈ (0, 1). Set g(x) = ln 2 + x ln x + (1 - x) ln (1 - x) - (1/2) (2x - 1)^2.
  -- Notice g(1/2) = 0, g'(x) = ln(x / (1 - x)) - 2(2x - 1), g'(1/2) = 0,
  -- g''(x) = 1/(x(1-x)) - 4 = (2x - 1)^2 / (x(1-x)) ≥ 0.
  let g : ℝ → ℝ := fun x =>
    Real.log 2 + x * Real.log x + (1 - x) * Real.log (1 - x) - (1 / 2) * (2 * x - 1) ^ 2
  let g' : ℝ → ℝ := fun x => Real.log x - Real.log (1 - x) - 2 * (2 * x - 1)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
        HasDerivAt.comp x (Real.hasDerivAt_log hx1) hsub
      exact hsub.mul hlog
    have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (2 * t - 1) ^ 2) (2 * (2 * x - 1)) x := by
      have hl : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
      have hsq : HasDerivAt (fun t : ℝ => (2 * t - 1) ^ 2) (2 * (2 * x - 1) ^ (2 - 1) * 2) x :=
        hl.pow 2
      convert hsq.const_mul (1 / 2 : ℝ) using 1
      ring
    have htot := (((hasDerivAt_const x (Real.log 2)).add h1).add h2).sub h3
    convert htot using 1
    field_simp [hx0, hx1]
    ring
  have hderiv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' (x⁻¹ + (1 - x)⁻¹ - 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hx1) hsub
    have h3 : HasDerivAt (fun t : ℝ => 2 * (2 * t - 1)) 4 x := by
      have hl : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
      convert hl.const_mul 2 using 1
      ring
    convert (h1.sub h2).sub h3 using 1
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx => (hderiv2 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv2 x (by simpa [interior_Ioo] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using hx
      rw [(hderiv2 x hx').deriv]
      have hx0 : 0 < x := hx'.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx'.2
      have hpos : 0 < x * (1 - x) := mul_pos hx0 hx1
      have hrewrite : x⁻¹ + (1 - x)⁻¹ - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
        field_simp [hx0.ne', hx1.ne']
        ring
      rw [hrewrite]
      exact div_nonneg (sq_nonneg _) hpos.le
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hg'_half : g' (1 / 2) = 0 := by
    simp only [g']
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    ring
  have hg_half : g (1 / 2) = 0 := by
    simp only [g]
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hg_nonneg : 0 ≤ g p := by
    rcases le_total (1 / 2 : ℝ) p with hle | hle
    · -- g is monotone on [1/2, p]
      have hmono : MonotoneOn g (Set.Icc (1 / 2) p) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro x hx
          exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hderiv x hx').differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [(hderiv x hx').deriv, ← hg'_half]
          exact hg'_mono hhalf_mem hx' hx.1.le
      rw [← hg_half]
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · -- g is antitone on [p, 1/2]
      have hanti : AntitoneOn g (Set.Icc p (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro x hx
          exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hderiv x hx').differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [(hderiv x hx').deriv, ← hg'_half]
          exact hg'_mono hx' hhalf_mem hx.2.le
      rw [← hg_half]
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp only [g, natBinEnt] at hg_nonneg ⊢
  linarith

/-- Entropy subadditivity for the uniform distribution on a nonempty subset of `{0, 1}^S`:
    `ln |A| ≤ ∑ i ∈ S, h_e(p_i)`, where `p_i = |{x ∈ A : x i = true}| / |A|`. -/
theorem uniform_subset_entropy_subadd {n : ℕ} (S : Finset (Fin n))
    (A : Finset (S → Bool)) (hA : A.Nonempty) :
    Real.log (A.card : ℝ) ≤
      ∑ i : S, natBinEnt (((A.filter fun x => x i = true).card : ℝ) / (A.card : ℝ)) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let p : S → ℝ := fun i => ((A.filter fun x => x i = true).card : ℝ) / (A.card : ℝ)
  let q : S → Bool → ℝ := fun i b => if b then p i else 1 - p i
  let Q : (S → Bool) → ℝ := fun x => ∏ i : S, q i (x i)
  have hq_sum : ∀ i : S, ∑ b : Bool, q i b = 1 := by
    intro i; simp [q]
  have hQ_sum : ∑ x : (S → Bool), Q x = 1 := by
    have hpi := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun (i : S) b => q i b)
    simpa only [Q, Fintype.piFinset_univ, hq_sum, Finset.prod_const_one] using hpi
  have hq_nonneg : ∀ i b, 0 ≤ q i b := by
    intro i b
    have hle : ((A.filter fun x => x i = true).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    cases b <;> simp only [q, p, ↓reduceIte, Bool.false_eq_true]
    · rw [sub_nonneg, div_le_one hApos]; exact hle
    · positivity
  have hQ_nonneg : ∀ x, 0 ≤ Q x := fun x => Finset.prod_nonneg fun i _ => hq_nonneg i (x i)
  have hq_pos_of_mem : ∀ x ∈ A, ∀ i : S, 0 < q i (x i) := by
    intro x hx i
    cases hxi : x i with
    | true =>
      simp only [q, p, ↓reduceIte]
      have hne : (A.filter fun y => y i = true).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
      exact div_pos (Nat.cast_pos.mpr hne.card_pos) hApos
    | false =>
      simp only [q, p, Bool.false_eq_true, ↓reduceIte]
      have hcard_lt : (A.filter fun y => y i = true).card < A.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨x, hx, by simp [hxi]⟩
      rw [sub_pos, div_lt_one hApos]
      exact Nat.cast_lt.mpr hcard_lt
  -- Gibbs inequality: ∑_{x ∈ A} ln(|A| * Q(x)) ≤ ∑_{x ∈ A} (|A| * Q(x) - 1) ≤ 0
  have hgibbs : ∑ x ∈ A, Real.log ((A.card : ℝ) * Q x) ≤ 0 := by
    calc ∑ x ∈ A, Real.log ((A.card : ℝ) * Q x)
        ≤ ∑ x ∈ A, ((A.card : ℝ) * Q x - 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hQx : 0 < Q x := Finset.prod_pos fun i _ => hq_pos_of_mem x hx i
          exact Real.log_le_sub_one_of_pos (mul_pos hApos hQx)
      _ = (A.card : ℝ) * (∑ x ∈ A, Q x) - (A.card : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (A.card : ℝ) * 1 - (A.card : ℝ) := by
          have hsub : ∑ x ∈ A, Q x ≤ ∑ x : S → Bool, Q x :=
            Finset.sum_le_univ_sum_of_nonneg hQ_nonneg
          rw [hQ_sum] at hsub
          nlinarith
      _ = 0 := by ring
  -- Expand LHS = |A| * ln |A| - |A| * ∑_i h_e(p_i)
  have hexpand : ∑ x ∈ A, Real.log ((A.card : ℝ) * Q x) =
      (A.card : ℝ) * (Real.log (A.card : ℝ) - ∑ i : S, natBinEnt (p i)) := by
    have hterm : ∀ x ∈ A, Real.log ((A.card : ℝ) * Q x) =
        Real.log (A.card : ℝ) + ∑ i : S, Real.log (q i (x i)) := by
      intro x hx
      have hQx : Q x ≠ 0 := (Finset.prod_pos fun i _ => hq_pos_of_mem x hx i).ne'
      rw [Real.log_mul hApos.ne' hQx, Real.log_prod fun i _ => (hq_pos_of_mem x hx i).ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm]
    have hcoord : ∀ i : S, ∑ x ∈ A, Real.log (q i (x i)) = -((A.card : ℝ) * natBinEnt (p i)) := by
      intro i
      let At := A.filter fun x => x i = true
      let Af := A.filter fun x => x i = false
      have hsplit : ∑ x ∈ A, Real.log (q i (x i)) =
          ∑ x ∈ At, Real.log (p i) + ∑ x ∈ Af, Real.log (1 - p i) := by
        rw [← Finset.sum_filter_add_sum_filter_not A (fun x => x i = true)]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp [q, (Finset.mem_filter.mp hx).2]
        · have hAf : A.filter (fun x => ¬x i = true) = Af := by
            ext x; simp [Af]
          rw [hAf]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [q, (Finset.mem_filter.mp hx).2]
      rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcard_add : At.card + Af.card = A.card := by
        have := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x i = true)
        have hAf : A.filter (fun x => ¬x i = true) = Af := by ext x; simp [Af]
        rw [hAf] at this
        exact this
      have hAt : (At.card : ℝ) = (A.card : ℝ) * p i := by
        dsimp [p, At]; field_simp [hApos.ne']
      have hAf : (Af.card : ℝ) = (A.card : ℝ) * (1 - p i) := by
        have : (Af.card : ℝ) = (A.card : ℝ) - (At.card : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hcard_add
          push_cast at this; linarith
        rw [this, hAt]; ring
      rw [hAt, hAf]
      dsimp [natBinEnt]
      ring
    simp_rw [hcoord, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hexpand] at hgibbs
  have hle : Real.log (A.card : ℝ) - ∑ i : S, natBinEnt (p i) ≤ 0 :=
    nonpos_of_mul_nonpos_right hgibbs hApos
  linarith

/-! ### Random-subset coupling for Lemma 1 -/

/-- Support-restricted slice of `A`: vectors `x ∈ A` with `x j = false` for all `j ∉ S`. -/
def sliceSet {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  A.filter fun x => ∀ j, j ∉ S → x j = false

/-- Conditional probability `a(S) = Pr[X ∈ A | S] = 2^{-|S|} * |sliceSet A S|`. -/
noncomputable def aProbS {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) : ℝ :=
  ((sliceSet A S).card : ℝ) / (2 : ℝ) ^ S.card

/-- Conditional probability `b(S) = Pr[Y ∈ B | S] = 2^{-|S^c|} * |sliceSet B S^c|`. -/
noncomputable def bProbS {n : ℕ} (B : Finset (Fin n → Bool)) (S : Finset (Fin n)) : ℝ :=
  ((sliceSet B Sᶜ).card : ℝ) / (2 : ℝ) ^ Sᶜ.card

/-- Slice of `A` with coordinate `i` fixed to `bit` and coordinates outside `S' ∪ {i}` fixed to `false`. -/
def sliceBit {n : ℕ} (A : Finset (Fin n → Bool)) (i : Fin n) (S' : Finset (Fin n)) (bit : Bool) :
    Finset (Fin n → Bool) :=
  A.filter fun x => x i = bit ∧ ∀ j, j ∉ insert i S' → x j = false

/-- Conditional probability `a_j^{(i)}(S')` for `j ∈ {false, true}` (with `i ∉ S'`). -/
noncomputable def aBitProb {n : ℕ} (A : Finset (Fin n → Bool)) (i : Fin n)
    (S' : Finset (Fin n)) (bit : Bool) : ℝ :=
  ((sliceBit A i S' bit).card : ℝ) / (2 : ℝ) ^ S'.card

/-- Conditional probability `b_j^{(i)}(S')` for `j ∈ {false, true}` (with `i ∉ S'`). -/
noncomputable def bBitProb {n : ℕ} (B : Finset (Fin n → Bool)) (i : Fin n)
    (S' : Finset (Fin n)) (bit : Bool) : ℝ :=
  ((sliceBit B i ((Finset.univ.erase i) \ S') bit).card : ℝ) /
    (2 : ℝ) ^ ((Finset.univ.erase i) \ S').card

private theorem piCoord_as_subset_avg (a b : Bool) :
    piCoord.pmf (a, b) =
      (1 / 2 : ℝ) * ((if a = false then (1 / 2 : ℝ) else 0) * (if b = false then 1 else 0) +
        (if a = false then 1 else 0) * (if b = false then (1 / 2 : ℝ) else 0) +
        (if a = true then (1 / 2 : ℝ) else 0) * (if b = false then 1 else 0) +
        (if a = false then 1 else 0) * (if b = true then (1 / 2 : ℝ) else 0)) := by
  cases a <;> cases b <;> norm_num [piCoord]

private theorem piCoord_eq_half_sum (a b : Bool) :
    piCoord.pmf (a, b) =
      ∑ s : Bool, (1 / 2 : ℝ) *
        ((if s then (1 / 2 : ℝ) else if a = false then 1 else 0) *
         (if s then (if b = false then 1 else 0) else (1 / 2 : ℝ))) := by
  cases a <;> cases b <;> norm_num [piCoord]

/-- Step 1a: `μ₀(A × B) = 2^{-n} ∑_S a(S) b(S)`. -/
theorem rectMass_mu0_eq_avg {n : ℕ} (A B : Finset (Fin n → Bool)) :
    rectMass (mu0 n) A B =
      (1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n), aProbS A S * bProbS B S := by
  unfold rectMass mu0 aProbS bProbS
  have hprod_id : ∀ x y : Fin n → Bool,
      (∏ j : Fin n, piCoord.pmf (x j, y j)) =
      (1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
        ((if ∀ j, j ∉ S → x j = false then (1 : ℝ) / (2 : ℝ) ^ S.card else 0) *
         (if ∀ j, j ∉ Sᶜ → y j = false then (1 : ℝ) / (2 : ℝ) ^ Sᶜ.card else 0)) := by
    intro x y
    simp_rw [piCoord_eq_half_sum]
    rw [Fintype.prod_sum]
    let e : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun f => Finset.univ.filter fun j => f j = true
        invFun := fun S j => decide (j ∈ S)
        left_inv := fun f => by ext j; simp
        right_inv := fun S => by ext j; simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div_pow]
    congr 1
    rw [Finset.prod_mul_distrib]
    congr 1
    · by_cases hx : ∀ j, j ∉ S → x j = false
      · rw [if_pos hx]
        have hsplit : ∏ j : Fin n, (if e.symm S j = true then (1 / 2 : ℝ) else if x j = false then 1 else 0) =
            (∏ j ∈ S, (1 / 2 : ℝ)) * (∏ j ∈ Sᶜ, (1 : ℝ)) := by
          rw [← Finset.prod_mul_prod_compl S]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_; simp [e, hj]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hnj : j ∉ S := Finset.mem_compl.mp hj
            simp [e, hnj, hx j hnj]
        rw [hsplit, Finset.prod_const, Finset.prod_const_one, mul_one, one_div_pow]
      · rw [if_neg hx]
        push_neg at hx
        obtain ⟨j₀, hj₀, hxj₀⟩ := hx
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [e, hj₀, hxj₀]
    · by_cases hy : ∀ j, j ∉ Sᶜ → y j = false
      · rw [if_pos hy]
        have hsplit : ∏ j : Fin n, (if e.symm S j = true then (if y j = false then 1 else 0) else (1 / 2 : ℝ)) =
            (∏ j ∈ S, (1 : ℝ)) * (∏ j ∈ Sᶜ, (1 / 2 : ℝ)) := by
          rw [← Finset.prod_mul_prod_compl S]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hyj : y j = false := hy j (by simp [hj])
            simp [e, hj, hyj]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hnj : j ∉ S := Finset.mem_compl.mp hj
            simp [e, hnj]
        rw [hsplit, Finset.prod_const_one, one_mul, Finset.prod_const, one_div_pow]
      · rw [if_neg hy]
        push_neg at hy
        obtain ⟨j₀, hj₀, hyj₀⟩ := hy
        have hj₀S : j₀ ∈ S := by simpa using hj₀
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [e, hj₀S, hyj₀]
  simp_rw [hprod_id, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hA : ∑ x ∈ A, (if ∀ j, j ∉ S → x j = false then (1 : ℝ) / (2 : ℝ) ^ S.card else 0) =
      ((sliceSet A S).card : ℝ) / (2 : ℝ) ^ S.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rfl
  have hB : ∑ y ∈ B, (if ∀ j, j ∉ Sᶜ → y j = false then (1 : ℝ) / (2 : ℝ) ^ Sᶜ.card else 0) =
      ((sliceSet B Sᶜ).card : ℝ) / (2 : ℝ) ^ Sᶜ.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rfl
  simp_rw [← Finset.sum_mul, hA, ← Finset.mul_sum, hB]

/-- Step 1b: For fixed `i`, `μ_i(A × B) = 2^{-(n-1)} ∑_{S' ⊆ univ.erase i} a_1^{(i)}(S') b_1^{(i)}(S')`. -/
theorem rectMass_muI_eq_avg {n : ℕ} (i : Fin n) (A B : Finset (Fin n → Bool)) :
    rectMass (muI n i) A B =
      (1 / (2 : ℝ) ^ (n - 1)) *
        ∑ S' ∈ (Finset.univ.erase i).powerset, aBitProb A i S' true * bBitProb B i S' true := by
  unfold rectMass muI aBitProb bBitProb
  have hcard_erase : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprod_id : ∀ x y : Fin n → Bool,
      (if x i = true ∧ y i = true then
        ∏ j ∈ Finset.univ.erase i, piCoord.pmf (x j, y j)
      else 0) =
      (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
        ((if x i = true ∧ ∀ j, j ∉ insert i S' → x j = false then (1 : ℝ) / (2 : ℝ) ^ S'.card else 0) *
         (if y i = true ∧ ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false then
            (1 : ℝ) / (2 : ℝ) ^ ((Finset.univ.erase i) \ S').card else 0)) := by
    intro x y
    by_cases hxy : x i = true ∧ y i = true
    · rw [if_pos hxy]
      simp_rw [piCoord_eq_half_sum]
      rw [Finset.prod_sum]
      -- Biject functions on `univ.erase i` to subsets `S' ⊆ univ.erase i`
      have hsum_eq : ∑ f ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset Bool)) |>.image
          (fun _ => (∅ : Finset (Fin n))), (0 : ℝ) = 0 := by simp
      let T := Finset.univ.erase i
      have hbi : ∑ f ∈ Finset.pi T (fun _ => (Finset.univ : Finset Bool)),
          ∏ j ∈ T.attach, (1 / 2 : ℝ) *
            ((if f j.1 j.2 then (1 / 2 : ℝ) else if x j.1 = false then 1 else 0) *
             (if f j.1 j.2 then (if y j.1 = false then 1 else 0) else (1 / 2 : ℝ))) =
          (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ T.powerset,
            ((if x i = true ∧ ∀ j, j ∉ insert i S' → x j = false then (1 : ℝ) / (2 : ℝ) ^ S'.card else 0) *
             (if y i = true ∧ ∀ j, j ∉ insert i (T \ S') → y j = false then
                (1 : ℝ) / (2 : ℝ) ^ (T \ S').card else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij'
          (fun f => T.attach.filter (fun j => f j.1 j.2 = true) |>.image Subtype.val)
          (fun S' => fun j _ => decide (j ∈ S'))
          ?_ ?_ ?_ ?_ ?_
        · intro f _
          rw [Finset.mem_powerset]
          intro j hj
          obtain ⟨⟨j', hj'⟩, _, rfl⟩ := Finset.mem_image.mp hj
          exact hj'
        · intro S' _
          rw [Finset.mem_pi]
          intro a _
          exact Finset.mem_univ _
        · intro f _
          ext j hj
          simp [hj]
        · intro S' hS'
          have hsub : S' ⊆ T := Finset.mem_powerset.mp hS'
          ext j
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists, decide_eq_true_eq, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hj⟩ => hj, fun hj => ⟨hsub hj, hj⟩⟩
        · intro f _
          let S' := (T.attach.filter (fun j => f j.1 j.2 = true)).image Subtype.val
          have hmemS' : ∀ j (hj : j ∈ T), j ∈ S' ↔ f j hj = true := by
            intro j hj
            simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
          have hS'sub : S' ⊆ T := by
            intro j hj
            obtain ⟨⟨j', hj'⟩, _, rfl⟩ := Finset.mem_image.mp hj
            exact hj'
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach, hcard_erase,
            one_div_pow]
          congr 1
          rw [Finset.prod_mul_distrib]
          congr 1
          · by_cases hx : ∀ j, j ∉ insert i S' → x j = false
            · rw [if_pos ⟨hxy.1, hx⟩]
              have h1 : ∏ j ∈ T.attach,
                  (if f j.1 j.2 = true then (1 / 2 : ℝ) else if x j.1 = false then 1 else 0) =
                  ∏ j ∈ T, (if j ∈ S' then (1 / 2 : ℝ) else if x j = false then 1 else 0) := by
                rw [← Finset.prod_attach T]
                refine Finset.prod_congr rfl fun j _ => by simp [hmemS' j.1 j.2]
              rw [h1, ← Finset.prod_sdiff hS'sub]
              have hL : ∏ j ∈ T \ S', (if j ∈ S' then (1 / 2 : ℝ) else if x j = false then 1 else 0) = 1 := by
                refine Finset.prod_eq_one fun j hj => ?_
                have hnj : j ∉ S' := (Finset.mem_sdiff.mp hj).2
                have hni : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
                have hx0 : x j = false := hx j (by simp [hni, hnj])
                simp [hnj, hx0]
              have hR : ∏ j ∈ S', (if j ∈ S' then (1 / 2 : ℝ) else if x j = false then 1 else 0) =
                  1 / (2 : ℝ) ^ S'.card := by
                trans ∏ _j ∈ S', (1 / 2 : ℝ)
                · exact Finset.prod_congr rfl (fun j hj => by simp [hj])
                · rw [Finset.prod_const, one_div_pow]
              rw [hL, hR, one_mul]
            · rw [if_neg (by tauto)]
              push_neg at hx
              obtain ⟨j₀, hj₀, hxj₀⟩ := hx
              have hj₀i : j₀ ≠ i := fun h => hj₀ (by simp [h])
              have hj₀T : j₀ ∈ T := Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_univ _⟩
              have hj₀nS' : j₀ ∉ S' := fun h => hj₀ (by simp [h])
              refine Finset.prod_eq_zero (Finset.mem_attach T ⟨j₀, hj₀T⟩) ?_
              have hf0 : ¬(f j₀ hj₀T = true) := by rwa [← hmemS' j₀ hj₀T]
              simp [hf0, hxj₀]
          · by_cases hy : ∀ j, j ∉ insert i (T \ S') → y j = false
            · rw [if_pos ⟨hxy.2, hy⟩]
              have h1 : ∏ j ∈ T.attach,
                  (if f j.1 j.2 = true then (if y j.1 = false then 1 else 0) else (1 / 2 : ℝ)) =
                  ∏ j ∈ T, (if j ∈ S' then (if y j = false then 1 else 0) else (1 / 2 : ℝ)) := by
                rw [← Finset.prod_attach T]
                refine Finset.prod_congr rfl fun j _ => by simp [hmemS' j.1 j.2]
              rw [h1, ← Finset.prod_sdiff hS'sub]
              have hL : ∏ j ∈ T \ S', (if j ∈ S' then (if y j = false then 1 else 0) else (1 / 2 : ℝ)) =
                  1 / (2 : ℝ) ^ (T \ S').card := by
                trans ∏ _j ∈ T \ S', (1 / 2 : ℝ)
                · exact Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_sdiff.mp hj).2])
                · rw [Finset.prod_const, one_div_pow]
              have hR : ∏ j ∈ S', (if j ∈ S' then (if y j = false then 1 else 0) else (1 / 2 : ℝ)) = 1 := by
                refine Finset.prod_eq_one fun j hj => ?_
                have hni : j ≠ i := (Finset.mem_erase.mp (hS'sub hj)).1
                have hy0 : y j = false := hy j (by simp [hni, hj])
                simp [hj, hy0]
              rw [hL, hR, mul_one]
            · rw [if_neg (by tauto)]
              push_neg at hy
              obtain ⟨j₀, hj₀, hyj₀⟩ := hy
              have hj₀i : j₀ ≠ i := fun h => hj₀ (by simp [h])
              have hj₀T : j₀ ∈ T := Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_univ _⟩
              have hj₀S' : j₀ ∈ S' := by
                by_contra h
                exact hj₀ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hj₀T, h⟩))
              refine Finset.prod_eq_zero (Finset.mem_attach T ⟨j₀, hj₀T⟩) ?_
              have hf1 : f j₀ hj₀T = true := (hmemS' j₀ hj₀T).mp hj₀S'
              simp [hf1, hyj₀]
      exact hbi
    · rw [if_neg hxy]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun S' _ => ?_
      by_cases hx : x i = true
      · have hy : ¬(y i = true) := fun h => hxy ⟨hx, h⟩
        simp [hy]
      · simp [hx]
  simp_rw [hprod_id, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' _ => ?_
  have hA : ∑ x ∈ A, (if x i = true ∧ ∀ j, j ∉ insert i S' → x j = false then
      (1 : ℝ) / (2 : ℝ) ^ S'.card else 0) =
      ((sliceBit A i S' true).card : ℝ) / (2 : ℝ) ^ S'.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]; rfl
  have hB : ∑ y ∈ B, (if y i = true ∧ ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false then
      (1 : ℝ) / (2 : ℝ) ^ ((Finset.univ.erase i) \ S').card else 0) =
      ((sliceBit B i ((Finset.univ.erase i) \ S') true).card : ℝ) /
        (2 : ℝ) ^ ((Finset.univ.erase i) \ S').card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]; rfl
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB, ← Finset.sum_mul, hA]

/-- Relating `aProbS` and `bProbS` to `aBitProb` and `bBitProb` when `i ∉ S'`. -/
private theorem aProbS_insert {n : ℕ} (A : Finset (Fin n → Bool)) (i : Fin n)
    (S' : Finset (Fin n)) (hi : i ∉ S') :
    aProbS A (insert i S') = (aBitProb A i S' false + aBitProb A i S' true) / 2 := by
  unfold aProbS aBitProb sliceSet sliceBit
  rw [Finset.card_insert_of_notMem hi, pow_succ]
  have hcard : (A.filter fun x => ∀ j, j ∉ insert i S' → x j = false).card =
      (A.filter fun x => x i = false ∧ ∀ j, j ∉ insert i S' → x j = false).card +
      (A.filter fun x => x i = true ∧ ∀ j, j ∉ insert i S' → x j = false).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A.filter fun x => ∀ j, j ∉ insert i S' → x j = false)
      (p := fun x => x i = false)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have h1 : (A.filter fun x => (∀ j, j ∉ insert i S' → x j = false) ∧ x i = false) =
        (A.filter fun x => x i = false ∧ ∀ j, j ∉ insert i S' → x j = false) := by
      ext x; simp [and_comm]
    have h2 : (A.filter fun x => (∀ j, j ∉ insert i S' → x j = false) ∧ ¬x i = false) =
        (A.filter fun x => x i = true ∧ ∀ j, j ∉ insert i S' → x j = false) := by
      ext x; simp [and_comm]
    rw [h1, h2] at hsplit
    exact hsplit.symm
  rw [hcard, Nat.cast_add]
  ring

private theorem aProbS_not_mem {n : ℕ} (A : Finset (Fin n → Bool)) (i : Fin n)
    (S' : Finset (Fin n)) (hi : i ∉ S') :
    aProbS A S' = aBitProb A i S' false := by
  unfold aProbS aBitProb sliceSet sliceBit
  congr 3
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hxA, hx⟩
    exact ⟨hxA, hx i hi, fun j ⟨_, hj⟩ => hx j hj⟩
  · rintro ⟨hxA, hxi, hx⟩
    refine ⟨hxA, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact hxi
    · exact hx j ⟨hji, hj⟩

private theorem bProbS_insert {n : ℕ} (B : Finset (Fin n → Bool)) (i : Fin n)
    (S' : Finset (Fin n)) (hi : i ∉ S') :
    bProbS B (insert i S') = bBitProb B i S' false := by
  unfold bProbS bBitProb sliceSet sliceBit
  have hcompl : (insert i S')ᶜ = (Finset.univ.erase i) \ S' := by
    ext j; simp [and_comm]
  rw [hcompl]
  congr 3
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
    Finset.mem_univ, and_true, not_or]
  constructor
  · rintro ⟨hyB, hy⟩
    refine ⟨hyB, hy i (by simp), fun j ⟨hji, hj⟩ => hy j hj⟩
  · rintro ⟨hyB, hyi, hy⟩
    refine ⟨hyB, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact hyi
    · exact hy j ⟨hji, hj⟩

private theorem bProbS_not_mem {n : ℕ} (B : Finset (Fin n → Bool)) (i : Fin n)
    (S' : Finset (Fin n)) (hi : i ∉ S') :
    bProbS B S' = (bBitProb B i S' false + bBitProb B i S' true) / 2 := by
  unfold bProbS bBitProb sliceSet sliceBit
  have hcompl : S'ᶜ = insert i ((Finset.univ.erase i) \ S') := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  have hi_not : i ∉ (Finset.univ.erase i) \ S' := by simp
  rw [hcompl, Finset.card_insert_of_notMem hi_not, pow_succ]
  have hcard : (B.filter fun y => ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false).card =
      (B.filter fun y => y i = false ∧ ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false).card +
      (B.filter fun y => y i = true ∧ ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := B.filter fun y => ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false)
      (p := fun y => y i = false)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have h1 : (B.filter fun y => (∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false) ∧ y i = false) =
        (B.filter fun y => y i = false ∧ ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false) := by
      ext y; simp [and_comm]
    have h2 : (B.filter fun y => (∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false) ∧ ¬y i = false) =
        (B.filter fun y => y i = true ∧ ∀ j, j ∉ insert i ((Finset.univ.erase i) \ S') → y j = false) := by
      ext y; simp [and_comm]
    rw [h1, h2] at hsplit
    exact hsplit.symm
  rw [hcard, Nat.cast_add]
  ring

/-- Splitting a sum over all `S : Finset (Fin n)` by whether `i ∈ S`. -/
private theorem sum_finset_split_coord {n : ℕ} (i : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), f S =
      ∑ S' ∈ (Finset.univ.erase i).powerset, (f (insert i S') + f S') := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S)]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_nbij' (fun S => S.erase i) (fun S' => insert i S') ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    · intro S' _
      simp
    · intro S hS
      exact Finset.insert_erase (Finset.mem_filter.mp hS).2
    · intro S' hS'
      have hi : i ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' h)).1 rfl
      exact Finset.erase_insert hi
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro hi j hj
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), Finset.mem_univ _⟩
    · intro hsub hi
      exact (Finset.mem_erase.mp (hsub hi)).1 rfl

/-- Coordinate bias `p_i(S)` for `i ∈ S`. -/
noncomputable def pCoord {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if aProbS A S = 0 then 1 / 2
  else (((sliceSet A S).filter fun x => x i = true).card : ℝ) / ((sliceSet A S).card : ℝ)

/-- Coordinate bias `q_i(S)` for `i ∈ S^c`. -/
noncomputable def qCoord {n : ℕ} (B : Finset (Fin n → Bool)) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if bProbS B S = 0 then 1 / 2
  else (((sliceSet B Sᶜ).filter fun y => y i = true).card : ℝ) / ((sliceSet B Sᶜ).card : ℝ)

/-- Step 3 (eq. `eq:pinsker-a`): `∑_{i ∈ S} (2 p_i(S) - 1)^2 ≤ 2 ln(1 / a(S))` when `a(S) > 0`. -/
private theorem sum_sq_bias_le_two_log_inv {n : ℕ} (A : Finset (Fin n → Bool))
    (S : Finset (Fin n)) (ha : 0 < aProbS A S) :
    ∑ i ∈ S, (2 * pCoord A S i - 1) ^ 2 ≤ 2 * Real.log (1 / aProbS A S) := by
  have hne : (sliceSet A S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [aProbS, h] at ha
  -- Biject `sliceSet A S` with a subset `A_S ⊆ (S → Bool)` via restriction
  let restrict : (Fin n → Bool) → (S → Bool) := fun x j => x j.1
  let AS : Finset (S → Bool) := (sliceSet A S).image restrict
  have hinj : Set.InjOn restrict (sliceSet A S : Set (Fin n → Bool)) := by
    intro x hx y hy hxy
    funext j
    by_cases hj : j ∈ S
    · exact congrFun hxy ⟨j, hj⟩
    · have hx' := (Finset.mem_filter.mp hx).2 j hj
      have hy' := (Finset.mem_filter.mp hy).2 j hj
      rw [hx', hy']
  have hcard_AS : AS.card = (sliceSet A S).card := Finset.card_image_of_injOn hinj
  have hAS_ne : AS.Nonempty := hne.image restrict
  have hsubadd := uniform_subset_entropy_subadd S AS hAS_ne
  -- Match marginals of `AS` with `pCoord A S i`
  have hmarg : ∀ i : S,
      (((AS.filter fun x => x i = true).card : ℝ) / (AS.card : ℝ)) = pCoord A S i.1 := by
    intro i
    rw [pCoord, if_neg ha.ne', hcard_AS]
    congr 1
    have hfilt : AS.filter (fun x => x i = true) =
        ((sliceSet A S).filter (fun x => x i.1 = true)).image restrict := by
      ext y
      simp only [AS, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hxi⟩
    rw [hfilt, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hpin : ∑ i : S, (1 / 2 : ℝ) * (2 * pCoord A S i.1 - 1) ^ 2 ≤
      ∑ i : S, (Real.log 2 - natBinEnt (pCoord A S i.1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hp0 : 0 ≤ pCoord A S i.1 := by
      rw [← hmarg i]; positivity
    have hp1 : pCoord A S i.1 ≤ 1 := by
      rw [← hmarg i]
      exact (div_le_one (Nat.cast_pos.mpr hAS_ne.card_pos)).mpr
        (Nat.cast_le.mpr (Finset.card_filter_le _ _))
    exact binary_pinsker_nat hp0 hp1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at hpin
  simp_rw [hmarg] at hsubadd
  have hlog_eq : (S.card : ℝ) * Real.log 2 - Real.log (AS.card : ℝ) =
      Real.log (1 / aProbS A S) := by
    rw [hcard_AS, aProbS, one_div_div, Real.log_div (by positivity) (Nat.cast_pos.mpr hne.card_pos).ne',
      Real.log_pow]
  have hsum_eq : ∑ i ∈ S, (2 * pCoord A S i - 1) ^ 2 =
      ∑ i : S, (2 * pCoord A S i.1 - 1) ^ 2 := by
    rw [← Finset.sum_attach S]
    rfl
  rw [hsum_eq]
  linarith

/-- Finite-sum version of Lemma 4 (`two_step_jensen`) over any nonempty `Fintype α`. -/
theorem two_step_jensen_fintype {α : Type*} [Fintype α] [Nonempty α]
    (Z : α → ℝ) (hZ : ∀ a, Z a ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 < (1 / (Fintype.card α : ℝ)) * ∑ a : α, Z a) :
    (1 / (Fintype.card α : ℝ)) * ∑ a : α, rootLogEntropy (Z a) ≤
      rootLogEntropy ((1 / (Fintype.card α : ℝ)) * ∑ a : α, Z a) := by
  set R := (1 / (Fintype.card α : ℝ)) * ∑ a : α, Z a
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hRle : R ≤ 1 := by
    calc R ≤ (1 / (Fintype.card α : ℝ)) * ∑ _a : α, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hZ a).2) (by positivity)
      _ = 1 := by simp [hcard_pos.ne']
  by_cases he : R = 1
  · have hsum_zero : ∑ a : α, (1 - Z a) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hsumZ : ∑ a : α, Z a = (Fintype.card α : ℝ) := by
        have := congrArg ((Fintype.card α : ℝ) * ·) he
        dsimp [R] at this
        field_simp [hcard_pos.ne'] at this
        linarith
      linarith
    have hall : ∀ a : α, Z a = 1 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sub_nonneg.mpr (hZ a).2)).mp hsum_zero
      intro a; linarith [h0 a (Finset.mem_univ a)]
    have hL : ∑ a : α, rootLogEntropy (Z a) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hall a, rootLogEntropy]
    rw [hL, mul_zero, he]; simp [rootLogEntropy]
  · have hRlt : R < 1 := lt_of_le_of_ne hRle he
    set a := Real.log (1 / R)
    have ha : 0 < a := Real.log_pos ((lt_div_iff₀ hR).mpr (by linarith))
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hpt : ∀ x : α,
        rootLogEntropy (Z x) ≤ ((2 * a - 1) / (2 * Real.sqrt a)) * Z x + R / (2 * Real.sqrt a) := by
      intro x
      set z := Z x
      have hz := hZ x
      have hlog_tan : z * Real.log (1 / z) ≤ R * a + (a - 1) * (z - R) := by
        rcases hz.1.eq_or_lt with h0 | hpos
        · have hz0 : z = 0 := h0.symm
          rw [hz0]; simp; linarith
        · have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hR hpos)) hpos.le
          rw [Real.log_div hR.ne' hpos.ne'] at ht
          have hm : z * (R / z - 1) = R - z := by dsimp [z]; field_simp [hpos.ne']
          rw [hm] at ht
          simp only [a, one_div, Real.log_inv] at ht ⊢
          linarith
      have hb : 0 ≤ Real.log (1 / z) := by
        rcases hz.1.eq_or_lt with h0 | hpos
        · have hz0 : z = 0 := h0.symm; simp [hz0]
        · exact Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa using hz.2))
      have hab : Real.sqrt (Real.log (1 / z)) * (2 * Real.sqrt a) ≤ Real.log (1 / z) + a := by
        nlinarith [sq_nonneg (Real.sqrt (Real.log (1 / z)) - Real.sqrt a),
          Real.sq_sqrt ha.le, Real.sq_sqrt hb]
      rw [show ((2 * a - 1) / (2 * Real.sqrt a)) * z + R / (2 * Real.sqrt a) =
          ((2 * a - 1) * z + R) / (2 * Real.sqrt a) by ring]
      apply (le_div_iff₀ (by positivity)).mpr
      have hm := mul_le_mul_of_nonneg_left hab hz.1
      unfold rootLogEntropy
      nlinarith
    calc (1 / (Fintype.card α : ℝ)) * ∑ x : α, rootLogEntropy (Z x)
        ≤ (1 / (Fintype.card α : ℝ)) *
          ∑ x : α, (((2 * a - 1) / (2 * Real.sqrt a)) * Z x + R / (2 * Real.sqrt a)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = ((2 * a - 1) / (2 * Real.sqrt a)) * R + R / (2 * Real.sqrt a) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_add]
          have h1 : (1 / (Fintype.card α : ℝ)) * ((Fintype.card α : ℝ) * (R / (2 * Real.sqrt a))) =
              R / (2 * Real.sqrt a) := by field_simp [hcard_pos.ne']
          rw [h1]
          dsimp [R]; ring
      _ = rootLogEntropy R := by
          unfold rootLogEntropy
          change ((2 * a - 1) / (2 * Real.sqrt a)) * R + R / (2 * Real.sqrt a) = R * Real.sqrt a
          field_simp [hsa.ne']
          nlinarith [Real.sq_sqrt ha.le]

/-- **Lemma 1 (Sharpened Product-Distribution Rectangle Corruption).**
    For every `n ≥ 1`, every combinatorial rectangle `A × B ⊆ {0, 1}^n × {0, 1}^n` with
    `R = μ₀(A × B) > 0`, and every subset `D ⊆ Fin n`,
    `(1/n) ∑_{i ∈ D} μ_i(A × B) ≥ R * (|D|/n - 3√2 √(|D|/n) √(ln(1/R)/n))
      ≥ R * (|D|/n - 3√2 √(ln(1/R)/n))`. -/
theorem rectangle_corruption_sharp {n : ℕ} (hn : 0 < n)
    (A B : Finset (Fin n → Bool)) (D : Finset (Fin n))
    (hR : 0 < rectMass (mu0 n) A B) :
    let R := rectMass (mu0 n) A B
    (1 / (n : ℝ)) * ∑ i ∈ D, rectMass (muI n i) A B ≥
      R * ((D.card : ℝ) / (n : ℝ) -
        3 * Real.sqrt 2 * Real.sqrt ((D.card : ℝ) / (n : ℝ)) *
          Real.sqrt (Real.log (1 / R) / (n : ℝ))) ∧
    R * ((D.card : ℝ) / (n : ℝ) -
        3 * Real.sqrt 2 * Real.sqrt ((D.card : ℝ) / (n : ℝ)) *
          Real.sqrt (Real.log (1 / R) / (n : ℝ))) ≥
      R * ((D.card : ℝ) / (n : ℝ) -
        3 * Real.sqrt 2 * Real.sqrt (Real.log (1 / R) / (n : ℝ))) := by
  dsimp only
  set R := rectMass (mu0 n) A B
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Second inequality follows immediately from |D| ≤ n
  have hsecond :
      R * ((D.card : ℝ) / (n : ℝ) -
        3 * Real.sqrt 2 * Real.sqrt ((D.card : ℝ) / (n : ℝ)) *
          Real.sqrt (Real.log (1 / R) / (n : ℝ))) ≥
      R * ((D.card : ℝ) / (n : ℝ) -
        3 * Real.sqrt 2 * Real.sqrt (Real.log (1 / R) / (n : ℝ))) := by
    have hDle : (D.card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact Nat.cast_le.mpr (by simpa using D.card_le_univ)
    have hsqrt_le : Real.sqrt ((D.card : ℝ) / (n : ℝ)) ≤ 1 := by
      calc Real.sqrt ((D.card : ℝ) / (n : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hDle
        _ = 1 := Real.sqrt_one
    have hnonneg : 0 ≤ 3 * Real.sqrt 2 * Real.sqrt (Real.log (1 / R) / (n : ℝ)) := by positivity
    have hmul_le : 3 * Real.sqrt 2 * Real.sqrt ((D.card : ℝ) / (n : ℝ)) *
        Real.sqrt (Real.log (1 / R) / (n : ℝ)) ≤
        3 * Real.sqrt 2 * Real.sqrt (Real.log (1 / R) / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hsqrt_le hnonneg
      linarith
    nlinarith
  refine ⟨?_, hsecond⟩
  -- Handle D = ∅
  by_cases hD : D = ∅
  · subst hD; simp
  -- Step 1 & 2: For each i ∈ D, apply `tight_product_shift`
  have hstep2 : ∀ i : Fin n,
      rectMass (muI n i) A B ≥ R - (3 / 4 : ℝ) *
        ((1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
          (|aBitProb A i S' true - aBitProb A i S' false| * bBitProb B i S' false +
           aBitProb A i S' false * |bBitProb B i S' true - bBitProb B i S' false|)) := by
    intro i
    have hR_i : R = (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
        (2 * aBitProb A i S' false * bBitProb B i S' false +
         aBitProb A i S' true * bBitProb B i S' false +
         aBitProb A i S' false * bBitProb B i S' true) / 4 := by
      rw [show R = rectMass (mu0 n) A B from rfl, rectMass_mu0_eq_avg, sum_finset_split_coord i]
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ k => simp [pow_succ, mul_comm]
      rw [hpow, show (1 : ℝ) / (2 * (2 : ℝ) ^ (n - 1)) = (1 / (2 : ℝ) ^ (n - 1)) * (1 / 2) by ring,
        mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S' hS' => ?_
      have hi : i ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' h)).1 rfl
      rw [aProbS_insert A i S' hi, bProbS_insert B i S' hi,
        aProbS_not_mem A i S' hi, bProbS_not_mem B i S' hi]
      ring
    rw [rectMass_muI_eq_avg i A B, hR_i]
    have hsum_ineq :
        ∑ S' ∈ (Finset.univ.erase i).powerset,
          (aBitProb A i S' true * bBitProb B i S' true) ≥
        ∑ S' ∈ (Finset.univ.erase i).powerset,
          ((2 * aBitProb A i S' false * bBitProb B i S' false +
            aBitProb A i S' true * bBitProb B i S' false +
            aBitProb A i S' false * bBitProb B i S' true) / 4 -
          (3 / 4 : ℝ) *
            (|aBitProb A i S' true - aBitProb A i S' false| * bBitProb B i S' false +
             aBitProb A i S' false * |bBitProb B i S' true - bBitProb B i S' false|)) := by
      refine Finset.sum_le_sum fun S' _ => ?_
      have hts := tight_product_shift
        (a₀ := aBitProb A i S' false) (a₁ := aBitProb A i S' true)
        (b₀ := bBitProb B i S' false) (b₁ := bBitProb B i S' true)
        (by unfold aBitProb; positivity) (by unfold aBitProb; positivity)
        (by unfold bBitProb; positivity) (by unfold bBitProb; positivity)
      unfold shiftDeficit shiftVariation at hts
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ineq
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (n - 1) := by positivity
    nlinarith
  -- Step 3: Rewrite the variation sums in terms of `pCoord` and `qCoord` over all `S`
  have hbias_a : ∀ i : Fin n,
      (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
        |aBitProb A i S' true - aBitProb A i S' false| * bBitProb B i S' false =
      4 * ((1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
        if i ∈ S then aProbS A S * bProbS B S * |2 * pCoord A S i - 1| else 0) := by
    intro i
    rw [sum_finset_split_coord i]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      cases n with | zero => omega | succ k => simp [pow_succ, mul_comm]
    rw [hpow, show (4 : ℝ) * (1 / (2 * (2 : ℝ) ^ (n - 1)) *
        ∑ S' ∈ (Finset.univ.erase i).powerset,
          ((if i ∈ insert i S' then aProbS A (insert i S') * bProbS B (insert i S') *
              |2 * pCoord A (insert i S') i - 1| else 0) +
           (if i ∈ S' then aProbS A S' * bProbS B S' * |2 * pCoord A S' i - 1| else 0))) =
        (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
          (2 * ((if i ∈ insert i S' then aProbS A (insert i S') * bProbS B (insert i S') *
              |2 * pCoord A (insert i S') i - 1| else 0) +
           (if i ∈ S' then aProbS A S' * bProbS B S' * |2 * pCoord A S' i - 1| else 0))) by
      rw [← Finset.mul_sum]; ring]
    congr 1
    refine Finset.sum_congr rfl fun S' hS' => ?_
    have hi : i ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' h)).1 rfl
    simp only [Finset.mem_insert_self, ↓reduceIte, hi, add_zero]
    rw [bProbS_insert B i S' hi]
    by_cases ha0 : aProbS A (insert i S') = 0
    · have hsum0 : aBitProb A i S' false + aBitProb A i S' true = 0 := by
        rw [aProbS_insert A i S' hi] at ha0; linarith
      have h0 : aBitProb A i S' false = 0 := by
        have := (show 0 ≤ aBitProb A i S' false by unfold aBitProb; positivity)
        have := (show 0 ≤ aBitProb A i S' true by unfold aBitProb; positivity)
        linarith
      have h1 : aBitProb A i S' true = 0 := by linarith
      simp [ha0, h0, h1]
    · have ha_pos : 0 < aProbS A (insert i S') :=
        lt_of_le_of_ne (by unfold aProbS; positivity) (Ne.symm ha0)
      have h2p : 2 * pCoord A (insert i S') i - 1 =
          (aBitProb A i S' true - aBitProb A i S' false) / (2 * aProbS A (insert i S')) := by
        rw [pCoord, if_neg ha0, aProbS_insert A i S' hi]
        have hfilt : (sliceSet A (insert i S')).filter (fun x => x i = true) =
            sliceBit A i S' true := by
          ext x; simp [sliceSet, sliceBit]; tauto
        rw [hfilt]
        have hcard_ins : ((sliceSet A (insert i S')).card : ℝ) =
            (2 : ℝ) ^ (insert i S').card * aProbS A (insert i S') := by
          unfold aProbS; field_simp
        rw [hcard_ins, Finset.card_insert_of_notMem hi, pow_succ, aProbS_insert A i S' hi]
        have hcard1 : ((sliceBit A i S' true).card : ℝ) =
            (2 : ℝ) ^ S'.card * aBitProb A i S' true := by
          unfold aBitProb; field_simp
        rw [hcard1]
        have hsum_ne : aBitProb A i S' false + aBitProb A i S' true ≠ 0 := by
          intro h; rw [aProbS_insert A i S' hi, h] at ha0; norm_num at ha0
        have hpow_ne : (2 : ℝ) ^ S'.card ≠ 0 := by positivity
        field_simp [hsum_ne, hpow_ne]
        ring
      rw [h2p, abs_div, abs_of_pos (mul_pos (by norm_num) ha_pos)]
      field_simp [ha_pos.ne']
  have hbias_b : ∀ i : Fin n,
      (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
        aBitProb A i S' false * |bBitProb B i S' true - bBitProb B i S' false| =
      4 * ((1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
        if i ∉ S then aProbS A S * bProbS B S * |2 * qCoord B S i - 1| else 0) := by
    intro i
    rw [sum_finset_split_coord i]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      cases n with | zero => omega | succ k => simp [pow_succ, mul_comm]
    rw [hpow, show (4 : ℝ) * (1 / (2 * (2 : ℝ) ^ (n - 1)) *
        ∑ S' ∈ (Finset.univ.erase i).powerset,
          ((if i ∉ insert i S' then aProbS A (insert i S') * bProbS B (insert i S') *
              |2 * qCoord B (insert i S') i - 1| else 0) +
           (if i ∉ S' then aProbS A S' * bProbS B S' * |2 * qCoord B S' i - 1| else 0))) =
        (1 / (2 : ℝ) ^ (n - 1)) * ∑ S' ∈ (Finset.univ.erase i).powerset,
          (2 * ((if i ∉ insert i S' then aProbS A (insert i S') * bProbS B (insert i S') *
              |2 * qCoord B (insert i S') i - 1| else 0) +
           (if i ∉ S' then aProbS A S' * bProbS B S' * |2 * qCoord B S' i - 1| else 0))) by
      rw [← Finset.mul_sum]; ring]
    congr 1
    refine Finset.sum_congr rfl fun S' hS' => ?_
    have hi : i ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' h)).1 rfl
    simp only [Finset.mem_insert_self, not_true_eq_false, ↓reduceIte, hi, zero_add]
    rw [aProbS_not_mem A i S' hi]
    by_cases hb0 : bProbS B S' = 0
    · have hsum0 : bBitProb B i S' false + bBitProb B i S' true = 0 := by
        rw [bProbS_not_mem B i S' hi] at hb0; linarith
      have h0 : bBitProb B i S' false = 0 := by
        have := (show 0 ≤ bBitProb B i S' false by unfold bBitProb; positivity)
        have := (show 0 ≤ bBitProb B i S' true by unfold bBitProb; positivity)
        linarith
      have h1 : bBitProb B i S' true = 0 := by linarith
      simp [hb0, h0, h1]
    · have hb_pos : 0 < bProbS B S' :=
        lt_of_le_of_ne (by unfold bProbS; positivity) (Ne.symm hb0)
      have hcompl : S'ᶜ = insert i ((Finset.univ.erase i) \ S') := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_univ, and_true]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
      have hi_not : i ∉ (Finset.univ.erase i) \ S' := by simp
      have h2q : 2 * qCoord B S' i - 1 =
          (bBitProb B i S' true - bBitProb B i S' false) / (2 * bProbS B S') := by
        rw [qCoord, if_neg hb0, bProbS_not_mem B i S' hi]
        have hfilt : (sliceSet B S'ᶜ).filter (fun y => y i = true) =
            sliceBit B i ((Finset.univ.erase i) \ S') true := by
          ext y; simp [sliceSet, sliceBit, hcompl]; tauto
        rw [hfilt]
        have hcard_c : ((sliceSet B S'ᶜ).card : ℝ) = (2 : ℝ) ^ S'ᶜ.card * bProbS B S' := by
          unfold bProbS; field_simp
        rw [hcard_c, hcompl, Finset.card_insert_of_notMem hi_not, pow_succ, bProbS_not_mem B i S' hi]
        have hcard1 : ((sliceBit B i ((Finset.univ.erase i) \ S') true).card : ℝ) =
            (2 : ℝ) ^ ((Finset.univ.erase i) \ S').card * bBitProb B i S' true := by
          unfold bBitProb; field_simp
        rw [hcard1]
        have hsum_ne : bBitProb B i S' false + bBitProb B i S' true ≠ 0 := by
          intro h; rw [bProbS_not_mem B i S' hi, h] at hb0; norm_num at hb0
        have hpow_ne : (2 : ℝ) ^ ((Finset.univ.erase i) \ S').card ≠ 0 := by positivity
        field_simp [hsum_ne, hpow_ne]
        ring
      rw [h2q, abs_div, abs_of_pos (mul_pos (by norm_num) hb_pos)]
      simp only [not_false_eq_true, ↓reduceIte]
      field_simp [hb_pos.ne']
  -- Step 4: Combine over i ∈ D, apply Cauchy-Schwarz on D, and two-step Jensen
  have hcs_S : ∀ S : Finset (Fin n),
      aProbS A S * bProbS B S *
        (∑ i ∈ D, (if i ∈ S then |2 * pCoord A S i - 1| else |2 * qCoord B S i - 1|)) ≤
      Real.sqrt (2 * (D.card : ℝ)) * rootLogEntropy (aProbS A S * bProbS B S) := by
    intro S
    set a := aProbS A S
    set b := bProbS B S
    have ha_nn : 0 ≤ a := by dsimp [a]; unfold aProbS; positivity
    have hb_nn : 0 ≤ b := by dsimp [b]; unfold bProbS; positivity
    rcases (mul_nonneg ha_nn hb_nn).eq_or_lt with hab0 | hab_pos
    · rw [← hab0]; simp [rootLogEntropy]
    have ha_pos : 0 < a := by
      rcases ha_nn.eq_or_lt with h | h
      · rw [← h, zero_mul] at hab_pos; linarith
      · exact h
    have hb_pos : 0 < b := by
      rcases hb_nn.eq_or_lt with h | h
      · rw [← h, mul_zero] at hab_pos; linarith
      · exact h
    -- Cauchy-Schwarz on D
    let f : Fin n → ℝ := fun i => if i ∈ S then |2 * pCoord A S i - 1| else |2 * qCoord B S i - 1|
    have hcs : (∑ i ∈ D, f i) ^ 2 ≤ (D.card : ℝ) * ∑ i ∈ D, (f i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) f
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hsq_bound : ∑ i ∈ D, (f i) ^ 2 ≤ 2 * Real.log (1 / (a * b)) := by
      have hsplit : ∑ i ∈ D, (f i) ^ 2 =
          ∑ i ∈ D.filter (· ∈ S), (2 * pCoord A S i - 1) ^ 2 +
          ∑ i ∈ D.filter (· ∉ S), (2 * qCoord B S i - 1) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not D (· ∈ S)]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [f, (Finset.mem_filter.mp hi).2, sq_abs]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [f, (Finset.mem_filter.mp hi).2, sq_abs]
      rw [hsplit]
      have h1 : ∑ i ∈ D.filter (· ∈ S), (2 * pCoord A S i - 1) ^ 2 ≤
          ∑ i ∈ S, (2 * pCoord A S i - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ => sq_nonneg _)
      have h2 : ∑ i ∈ D.filter (· ∉ S), (2 * qCoord B S i - 1) ^ 2 ≤
          ∑ i ∈ Sᶜ, (2 * pCoord B Sᶜ i - 1) ^ 2 := by
        have hq_eq : ∀ i ∈ Sᶜ, qCoord B S i = pCoord B Sᶜ i := by
          intro i _; unfold qCoord pCoord bProbS aProbS; rfl
        calc ∑ i ∈ D.filter (· ∉ S), (2 * qCoord B S i - 1) ^ 2
            ≤ ∑ i ∈ Sᶜ, (2 * qCoord B S i - 1) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi => Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ => sq_nonneg _)
          _ = ∑ i ∈ Sᶜ, (2 * pCoord B Sᶜ i - 1) ^ 2 :=
              Finset.sum_congr rfl fun i hi => by rw [hq_eq i hi]
      have hp_a := sum_sq_bias_le_two_log_inv A S ha_pos
      have hp_b : ∑ i ∈ Sᶜ, (2 * pCoord B Sᶜ i - 1) ^ 2 ≤ 2 * Real.log (1 / b) :=
        sum_sq_bias_le_two_log_inv B Sᶜ hb_pos
      have hlog_ab : Real.log (1 / (a * b)) = Real.log (1 / a) + Real.log (1 / b) := by
        rw [one_div, Real.log_inv, Real.log_mul ha_pos.ne' hb_pos.ne',
          one_div, Real.log_inv, one_div, Real.log_inv]
        ring
      linarith
    have hsum_f_le : ∑ i ∈ D, f i ≤ Real.sqrt (2 * (D.card : ℝ)) * Real.sqrt (Real.log (1 / (a * b))) := by
      have hnn : 0 ≤ ∑ i ∈ D, f i := Finset.sum_nonneg fun i _ => by dsimp [f]; split_ifs <;> positivity
      have hsq : (∑ i ∈ D, f i) ^ 2 ≤ (2 * (D.card : ℝ)) * Real.log (1 / (a * b)) := by
        have hDnn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    unfold rootLogEntropy
    nlinarith [mul_le_mul_of_nonneg_left hsum_f_le hab_pos.le]
  -- Apply two-step Jensen to Z(S) = a(S) b(S)
  have hZ_range : ∀ S : Finset (Fin n), aProbS A S * bProbS B S ∈ Set.Icc (0 : ℝ) 1 := by
    intro S
    have ha_le : aProbS A S ≤ 1 := by
      unfold aProbS
      rw [div_le_one (by positivity)]
      -- |sliceSet A S| ≤ 2^|S|
      let restrict : (Fin n → Bool) → (S → Bool) := fun x j => x j.1
      have hinj : Set.InjOn restrict (sliceSet A S : Set (Fin n → Bool)) := by
        intro x hx y hy hxy
        funext j
        by_cases hj : j ∈ S
        · exact congrFun hxy ⟨j, hj⟩
        · rw [(Finset.mem_filter.mp hx).2 j hj, (Finset.mem_filter.mp hy).2 j hj]
      have hle : (sliceSet A S).card ≤ Fintype.card (S → Bool) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using
        (Nat.cast_le (α := ℝ)).mpr hle
    have hb_le : bProbS B S ≤ 1 := by
      unfold bProbS
      rw [div_le_one (by positivity)]
      let restrict : (Fin n → Bool) → (↥(Sᶜ) → Bool) := fun y j => y j.1
      have hinj : Set.InjOn restrict (sliceSet B Sᶜ : Set (Fin n → Bool)) := by
        intro x hx y hy hxy
        funext j
        by_cases hj : j ∈ Sᶜ
        · exact congrFun hxy ⟨j, hj⟩
        · rw [(Finset.mem_filter.mp hx).2 j hj, (Finset.mem_filter.mp hy).2 j hj]
      have hle : (sliceSet B Sᶜ).card ≤ Fintype.card (↥(Sᶜ) → Bool) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
      exact_mod_cast hle
    exact ⟨mul_nonneg (by unfold aProbS; positivity) (by unfold bProbS; positivity),
      by nlinarith [show 0 ≤ aProbS A S by unfold aProbS; positivity,
        show 0 ≤ bProbS B S by unfold bProbS; positivity]⟩
  have hcard_finset : (Fintype.card (Finset (Fin n)) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_finset]
  have hR_avg : (1 / (Fintype.card (Finset (Fin n)) : ℝ)) *
      ∑ S : Finset (Fin n), aProbS A S * bProbS B S = R := by
    rw [hcard_finset, ← rectMass_mu0_eq_avg]
  have hjensen := two_step_jensen_fintype (fun S : Finset (Fin n) => aProbS A S * bProbS B S)
    hZ_range (by rwa [hR_avg])
  rw [hR_avg, hcard_finset] at hjensen
  -- Assemble the sum over i ∈ D
  have hsum_D : ∑ i ∈ D, rectMass (muI n i) A B ≥
      (D.card : ℝ) * R - 3 * Real.sqrt (2 * (D.card : ℝ)) * rootLogEntropy R := by
    have h1 : ∑ i ∈ D, rectMass (muI n i) A B ≥
        ∑ i ∈ D, (R - (3 / 4 : ℝ) *
          (4 * ((1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
            aProbS A S * bProbS B S *
              (if i ∈ S then |2 * pCoord A S i - 1| else |2 * qCoord B S i - 1|)))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := hstep2 i
      rw [Finset.sum_add_distrib, mul_add, hbias_a i, hbias_b i] at h2
      have hcomb :
          4 * ((1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
            if i ∈ S then aProbS A S * bProbS B S * |2 * pCoord A S i - 1| else 0) +
          4 * ((1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
            if i ∉ S then aProbS A S * bProbS B S * |2 * qCoord B S i - 1| else 0) =
          4 * ((1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n),
            aProbS A S * bProbS B S *
              (if i ∈ S then |2 * pCoord A S i - 1| else |2 * qCoord B S i - 1|)) := by
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h1
    have h2 : ∑ S : Finset (Fin n), ∑ i ∈ D,
        aProbS A S * bProbS B S *
          (if i ∈ S then |2 * pCoord A S i - 1| else |2 * qCoord B S i - 1|) ≤
        Real.sqrt (2 * (D.card : ℝ)) * ∑ S : Finset (Fin n), rootLogEntropy (aProbS A S * bProbS B S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← Finset.mul_sum]
      exact hcs_S S
    have h3 : (1 / (2 : ℝ) ^ n) *
        (Real.sqrt (2 * (D.card : ℝ)) * ∑ S : Finset (Fin n), rootLogEntropy (aProbS A S * bProbS B S)) ≤
        Real.sqrt (2 * (D.card : ℝ)) * rootLogEntropy R := by
      have hmul := mul_le_mul_of_nonneg_left hjensen (Real.sqrt_nonneg (2 * (D.card : ℝ)))
      linarith
    have hpow_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
    nlinarith
  -- Divide by n and simplify the square roots
  have hdiv := mul_le_mul_of_nonneg_left hsum_D (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  have hsqrt_id : (1 / (n : ℝ)) * (3 * Real.sqrt (2 * (D.card : ℝ)) * rootLogEntropy R) =
      R * (3 * Real.sqrt 2 * Real.sqrt ((D.card : ℝ) / (n : ℝ)) *
        Real.sqrt (Real.log (1 / R) / (n : ℝ))) := by
    unfold rootLogEntropy
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div (Nat.cast_nonneg D.card),
      Real.sqrt_div (by
        have hRle : R ≤ 1 := by
          rw [← hR_avg]
          calc (1 / (Fintype.card (Finset (Fin n)) : ℝ)) * ∑ S, aProbS A S * bProbS B S
              ≤ (1 / (Fintype.card (Finset (Fin n)) : ℝ)) * ∑ _S : Finset (Fin n), (1 : ℝ) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact Finset.sum_le_sum fun S _ => (hZ_range S).2
            _ = 1 := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                have hne' : (Fintype.card (Finset (Fin n)) : ℝ) ≠ 0 := by positivity
                field_simp
        exact Real.log_nonneg ((le_div_iff₀ hR).mpr (by linarith)))]
    have hsn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_pos.ne', hsn_ne]
    rw [sq, hsn]; ring
  have hmain : (1 / (n : ℝ)) * ((D.card : ℝ) * R - 3 * Real.sqrt (2 * (D.card : ℝ)) * rootLogEntropy R) =
      R * ((D.card : ℝ) / (n : ℝ) -
        3 * Real.sqrt 2 * Real.sqrt ((D.card : ℝ) / (n : ℝ)) *
          Real.sqrt (Real.log (1 / R) / (n : ℝ))) := by
    rw [mul_sub, hsqrt_id]; ring
  linarith

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
