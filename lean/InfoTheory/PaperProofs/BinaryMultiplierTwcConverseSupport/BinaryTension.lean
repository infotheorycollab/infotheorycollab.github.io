/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BinaryTensionOneDim

/-!
# Theorems 1 and 2: Simultaneous Binary Domination and Adaptive Parallel Channel Reduction

This file completes the proofs of:
- **Theorem 1 (`thm:binary_tension`)**: For any binary pair `(A, D) ~ P` and any finite auxiliary
  `Q`, there exists a binary auxiliary `Q' ∈ Bool` simultaneously dominating all three coordinates
  of the tension triple `(I(A; Q | D), I(D; Q | A), I(A; D | Q))`. Moreover, binary auxiliaries
  already generate the entire region of tension `T(A; D)` without taking a closure.
- **Theorem 2 (`thm:adaptive_binary`)**: For every finite-alphabet adaptive parallel channel `F`
  on the BMC, there exists a binary adaptive parallel channel `F'` such that
  `R_DB(F') ⊆ R_DB(F)`. Consequently, intersecting `R_DB(F)` over all finite-alphabet adaptive
  parallel channels equals intersecting over binary adaptive parallel channels.
-/

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge (condMutualInfo_nonneg)

/-! ### Section 0: Reusable `ProbDist`, Continuity, and Carathéodory Helpers -/

lemma probDist_pmf_le_one {α : Type*} [Fintype α] (P : ProbDist α) (a : α) :
    P.pmf a ≤ 1 := by
  calc P.pmf a ≤ ∑ x : α, P.pmf x :=
        Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)
    _ = 1 := P.sum_one

lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K : ProbDist α) (f : α → β) (g : β → γ) :
    (K.map f).map g = K.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  simp only [ProbDist.map]
  trans (∑ b : β, ∑ a : α, if g b = c then if f a = b then K.pmf a else 0 else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp [Function.comp_def]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma shannonEntropyNat_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (K : ProbDist α) :
    shannonEntropyNat (K.map e) = shannonEntropyNat K := by
  classical
  unfold shannonEntropyNat
  refine Fintype.sum_equiv e.symm _ _ fun y => ?_
  congr 1
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; simp [show e x ≠ y from fun h => hx (by rw [← h, e.symm_apply_apply])]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma entropy_eq_entropy_nat_div_log2_top {α : Type*} [Fintype α] (p : ProbDist α) :
    shannonEntropy p = shannonEntropyNat p / Real.log 2 := by
  unfold shannonEntropy shannonEntropyNat negPLogP log2 Real.negMulLog
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := p.nonneg x
  by_cases h0 : p.pmf x = 0
  · simp [h0]
  · have hpos : 0 < p.pmf x := lt_of_le_of_ne hx (Ne.symm h0)
    simp only [not_le.mpr hpos, ↓reduceIte]
    ring

lemma shannonEntropy_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (K : ProbDist α) :
    shannonEntropy (K.map e) = shannonEntropy K := by
  rw [entropy_eq_entropy_nat_div_log2_top, entropy_eq_entropy_nat_div_log2_top,
    shannonEntropyNat_map_equiv e K]

lemma condMutualInfo_map_equiv_thd {α β γ₁ γ₂ : Type*} [Fintype α] [Fintype β]
    [Fintype γ₁] [Fintype γ₂] (D : ProbDist (α × β × γ₁)) (f : γ₁ ≃ γ₂) :
    condMutualInfo (D.map (fun t => (t.1, t.2.1, f t.2.2))) = condMutualInfo D := by
  dsimp only [condMutualInfo]
  simp only [probDist_map_comp]
  have h1 : D.map ((fun t : α × β × γ₂ => (t.1, t.2.2)) ∘ (fun t : α × β × γ₁ => (t.1, t.2.1, f t.2.2))) =
      (D.map (fun t => (t.1, t.2.2))).map (Equiv.prodCongr (Equiv.refl α) f) := by
    rw [probDist_map_comp]; rfl
  have h2 : D.map ((fun t : α × β × γ₂ => (t.2.1, t.2.2)) ∘ (fun t : α × β × γ₁ => (t.1, t.2.1, f t.2.2))) =
      (D.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodCongr (Equiv.refl β) f) := by
    rw [probDist_map_comp]; rfl
  have h3 : D.map ((fun t : α × β × γ₂ => t.2.2) ∘ (fun t : α × β × γ₁ => (t.1, t.2.1, f t.2.2))) =
      (D.map (fun t => t.2.2)).map f := by
    rw [probDist_map_comp]; rfl
  have h4 : D.map (fun t : α × β × γ₁ => (t.1, t.2.1, f t.2.2)) =
      D.map (Equiv.prodCongr (Equiv.refl α) (Equiv.prodCongr (Equiv.refl β) f)) := rfl
  rw [h1, h2, h3, h4, shannonEntropy_map_equiv, shannonEntropy_map_equiv,
    shannonEntropy_map_equiv, shannonEntropy_map_equiv]

lemma condMutualInfo_map_equiv_snd {α β₁ β₂ γ : Type*} [Fintype α] [Fintype β₁]
    [Fintype β₂] [Fintype γ] (D : ProbDist (α × β₁ × γ)) (f : β₁ ≃ β₂) :
    condMutualInfo (D.map (fun t => (t.1, f t.2.1, t.2.2))) = condMutualInfo D := by
  dsimp only [condMutualInfo]
  simp only [probDist_map_comp]
  have h1 : D.map ((fun t : α × β₂ × γ => (t.1, t.2.2)) ∘ (fun t : α × β₁ × γ => (t.1, f t.2.1, t.2.2))) =
      D.map (fun t => (t.1, t.2.2)) := rfl
  have h2 : D.map ((fun t : α × β₂ × γ => (t.2.1, t.2.2)) ∘ (fun t : α × β₁ × γ => (t.1, f t.2.1, t.2.2))) =
      (D.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodCongr f (Equiv.refl γ)) := by
    rw [probDist_map_comp]; rfl
  have h3 : D.map ((fun t : α × β₂ × γ => t.2.2) ∘ (fun t : α × β₁ × γ => (t.1, f t.2.1, t.2.2))) =
      D.map (fun t => t.2.2) := rfl
  have h4 : D.map (fun t : α × β₁ × γ => (t.1, f t.2.1, t.2.2)) =
      D.map (Equiv.prodCongr (Equiv.refl α) (Equiv.prodCongr f (Equiv.refl γ))) := rfl
  rw [h1, h2, h3, h4, shannonEntropy_map_equiv, shannonEntropy_map_equiv]

lemma continuous_finset_sum_real {α E : Type*} [TopologicalSpace E] (s : Finset α)
    (f : α → E → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter ι} (s : Finset α)
    (f : α → ι → ℝ) (a : α → ℝ) (hf : ∀ x ∈ s, Filter.Tendsto (f x) l (nhds (a x))) :
    Filter.Tendsto (fun i => ∑ x ∈ s, f x i) l (nhds (∑ x ∈ s, a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- Carathéodory compactness: the convex hull of a compact set in a finite-dimensional real
normed space is compact. -/
lemma isCompact_convexHull_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let d := Module.finrank ℝ E + 1
  let Δ : Set (Fin d → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin d, w i = 1 }
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin d, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
    have hcl1 : IsClosed { w : Fin d → ℝ | ∀ i, 0 ≤ w i } := by
      rw [show { w : Fin d → ℝ | ∀ i, 0 ≤ w i } = ⋂ i : Fin d, { w | 0 ≤ w i } by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hcl2 : IsClosed { w : Fin d → ℝ | ∑ i : Fin d, w i = 1 } :=
      isClosed_eq (continuous_finset_sum_real Finset.univ (fun i (w : Fin d → ℝ) => w i)
        fun i _ => continuous_apply i) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (hcl1.inter hcl2) hsub
  let P : Set ((Fin d → ℝ) × (Fin d → E)) := Δ ×ˢ (Set.univ.pi fun _ => s)
  have hP_comp : IsCompact P := hΔ_comp.prod (isCompact_univ_pi fun _ => hs)
  let φ : (Fin d → ℝ) × (Fin d → E) → E := fun wz => ∑ i : Fin d, wz.1 i • wz.2 i
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    have : ∀ t : Finset (Fin d), Continuous (fun wz : (Fin d → ℝ) × (Fin d → E) => ∑ i ∈ t, wz.1 i • wz.2 i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i t hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)).add ih
    exact this Finset.univ
  have himg : convexHull ℝ s = φ '' P := by
    ext x; constructor
    · intro hx
      obtain ⟨ι, hfin, z, w, hz, hind, hw_pos, hw_sum, hzx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI := hfin
      have hcard : Fintype.card ι ≤ d :=
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := Fintype.equivFin ι
      let w' : Fin d → ℝ := fun i => if h : i.1 < Fintype.card ι then w (e.symm ⟨i.1, h⟩) else 0
      let z' : Fin d → E := fun i => if h : i.1 < Fintype.card ι then z (e.symm ⟨i.1, h⟩) else x₀
      have hpadR : ∀ f : Fin (Fintype.card ι) → ℝ,
          (∑ j : Fin d, if h : j.1 < Fintype.card ι then f ⟨j.1, h⟩ else 0) =
          ∑ i : Fin (Fintype.card ι), f i := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 < Fintype.card ι)]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬j.1 < Fintype.card ι),
            (if h : j.1 < Fintype.card ι then f ⟨j.1, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [h2, add_zero]
        refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (Fintype.card ι)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      have hpadE : ∀ f : Fin (Fintype.card ι) → E,
          (∑ j : Fin d, if h : j.1 < Fintype.card ι then f ⟨j.1, h⟩ else 0) =
          ∑ i : Fin (Fintype.card ι), f i := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 < Fintype.card ι)]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬j.1 < Fintype.card ι),
            (if h : j.1 < Fintype.card ι then f ⟨j.1, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [h2, add_zero]
        refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (Fintype.card ι)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      have hw'_mem : w' ∈ Δ := by
        refine ⟨fun i => by dsimp only [w']; split_ifs; exact (hw_pos _).le; exact le_rfl, ?_⟩
        exact (hpadR (fun i => w (e.symm i))).trans ((Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans hw_sum)
      refine ⟨(w', z'), ⟨hw'_mem, fun i _ => by
        dsimp only [z']; split_ifs
        · exact hz ⟨_, rfl⟩
        · exact hx₀⟩, ?_⟩
      have hterm : ∀ j : Fin d, w' j • z' j =
          if h : j.1 < Fintype.card ι then w (e.symm ⟨j.1, h⟩) • z (e.symm ⟨j.1, h⟩) else 0 := by
        intro j; dsimp only [w', z']; split_ifs <;> simp
      dsimp only [φ]
      simp_rw [hterm]
      exact (hpadE (fun i => w (e.symm i) • z (e.symm i))).trans
        ((Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans hzx)
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i))
  rw [himg]
  exact hP_comp.image hφ_cont

open Classical in
attribute [local instance] Classical.propDecidable

/-! ### Section 1: Simplex Parameterization and Tension-Atom Representation -/

/-- Map a probability distribution on `Bool × Bool` to its 3-coordinate vector
`(p(false, false), p(false, true), p(true, false)) ∈ Fin 3 → ℝ`. -/
def probToVec3 (p : ProbDist (Bool × Bool)) : Fin 3 → ℝ
  | 0 => p.pmf (false, false)
  | 1 => p.pmf (false, true)
  | 2 => p.pmf (true, false)

/-- The closed 3-simplex in `Fin 3 → ℝ`. -/
def simplex3 : Set (Fin 3 → ℝ) :=
  { x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 }

/-- Reconstruct a `ProbDist (Bool × Bool)` from a point in `simplex3`. -/
noncomputable def vec3ToProb (x : Fin 3 → ℝ) (hx : x ∈ simplex3) : ProbDist (Bool × Bool) where
  pmf := fun ab =>
    match ab with
    | (false, false) => x 0
    | (false, true)  => x 1
    | (true, false)  => x 2
    | (true, true)   => 1 - (x 0 + x 1 + x 2)
  nonneg := fun ab => by
    rcases ab with ⟨a, b⟩
    cases a <;> cases b <;> dsimp only
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
    · linarith [hx.2.2.2]
  sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    ring

lemma probToVec3_mem_simplex3 (p : ProbDist (Bool × Bool)) : probToVec3 p ∈ simplex3 := by
  refine ⟨p.nonneg _, p.nonneg _, p.nonneg _, ?_⟩
  have hs := p.sum_one
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  have h11 := p.nonneg (true, true)
  simp only [probToVec3]
  linarith

lemma vec3ToProb_probToVec3 (p : ProbDist (Bool × Bool)) :
    vec3ToProb (probToVec3 p) (probToVec3_mem_simplex3 p) = p := by
  apply probDist_ext
  intro ⟨a, b⟩
  have hs := p.sum_one
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  cases a <;> cases b <;> simp [vec3ToProb, probToVec3]
  linarith

lemma probToVec3_vec3ToProb {x : Fin 3 → ℝ} (hx : x ∈ simplex3) :
    probToVec3 (vec3ToProb x hx) = x := by
  funext i; fin_cases i <;> rfl

lemma isCompact_simplex3 : IsCompact simplex3 := by
  have hsub : simplex3 ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · fin_cases i
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2.1
  have hclosed : IsClosed simplex3 := by
    have h0 : IsClosed { x : Fin 3 → ℝ | 0 ≤ x 0 } :=
      isClosed_le continuous_const (continuous_apply 0)
    have h1 : IsClosed { x : Fin 3 → ℝ | 0 ≤ x 1 } :=
      isClosed_le continuous_const (continuous_apply 1)
    have h2 : IsClosed { x : Fin 3 → ℝ | 0 ≤ x 2 } :=
      isClosed_le continuous_const (continuous_apply 2)
    have h3 : IsClosed { x : Fin 3 → ℝ | x 0 + x 1 + x 2 ≤ 1 } :=
      isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
        continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  exact (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset hclosed hsub

lemma convex_simplex3 : Convex ℝ simplex3 := by
  intro x hx y hy a b ha hb hab
  simp only [simplex3, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
    by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩

/-- Single-atom shannonEntropy triple in nats on `Fin 3 → ℝ` (clamped at 0 outside `simplex3`):
`(-H_nat(A|D), -H_nat(D|A), I_nat(A; D))` as a function of `x : Fin 3 → ℝ`. -/
noncomputable def atomNegH_AD_nat (x : Fin 3 → ℝ) : ℝ :=
  let p00 := x 0; let p01 := x 1; let p10 := x 2; let p11 := 1 - (x 0 + x 1 + x 2)
  let s0 := p00 + p10; let s1 := p01 + p11
  let H_D := Real.negMulLog s0 + Real.negMulLog s1
  let H_AD := Real.negMulLog p00 + Real.negMulLog p01 + Real.negMulLog p10 + Real.negMulLog p11
  H_D - H_AD

noncomputable def atomNegH_DA_nat (x : Fin 3 → ℝ) : ℝ :=
  let p00 := x 0; let p01 := x 1; let p10 := x 2; let p11 := 1 - (x 0 + x 1 + x 2)
  let r0 := p00 + p01; let r1 := p10 + p11
  let H_A := Real.negMulLog r0 + Real.negMulLog r1
  let H_AD := Real.negMulLog p00 + Real.negMulLog p01 + Real.negMulLog p10 + Real.negMulLog p11
  H_A - H_AD

noncomputable def atomI_AD_nat (x : Fin 3 → ℝ) : ℝ :=
  let p00 := x 0; let p01 := x 1; let p10 := x 2; let p11 := 1 - (x 0 + x 1 + x 2)
  let r0 := p00 + p01; let r1 := p10 + p11
  let s0 := p00 + p10; let s1 := p01 + p11
  let H_A := Real.negMulLog r0 + Real.negMulLog r1
  let H_D := Real.negMulLog s0 + Real.negMulLog s1
  let H_AD := Real.negMulLog p00 + Real.negMulLog p01 + Real.negMulLog p10 + Real.negMulLog p11
  H_A + H_D - H_AD

/-- The 3-coordinate atom map `φ : (Fin 3 → ℝ) → (ℝ × ℝ × ℝ)`. -/
noncomputable def atomVec (x : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  (atomNegH_AD_nat x, atomNegH_DA_nat x, atomI_AD_nat x)

lemma continuous_atomNegH_AD_nat : Continuous atomNegH_AD_nat := by
  unfold atomNegH_AD_nat
  fun_prop

lemma continuous_atomNegH_DA_nat : Continuous atomNegH_DA_nat := by
  unfold atomNegH_DA_nat
  fun_prop

lemma continuous_atomI_AD_nat : Continuous atomI_AD_nat := by
  unfold atomI_AD_nat
  fun_prop

lemma continuous_atomVec : Continuous atomVec :=
  continuous_atomNegH_AD_nat.prodMk (continuous_atomNegH_DA_nat.prodMk continuous_atomI_AD_nat)

/-- Helper: `shannonEntropyNat` of a `ProbDist (Bool × Bool)` in terms of `probToVec3`. -/
lemma entropy_nat_prob_eq (p : ProbDist (Bool × Bool)) :
    shannonEntropyNat p =
      Real.negMulLog (probToVec3 p 0) + Real.negMulLog (probToVec3 p 1) +
      Real.negMulLog (probToVec3 p 2) +
      Real.negMulLog (1 - (probToVec3 p 0 + probToVec3 p 1 + probToVec3 p 2)) := by
  have hs := p.sum_one
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  have h11 : p.pmf (true, true) = 1 - (probToVec3 p 0 + probToVec3 p 1 + probToVec3 p 2) := by
    simp only [probToVec3]; linarith
  unfold shannonEntropyNat
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [h11]
  simp only [probToVec3, Real.negMulLog]
  ring

lemma entropy_nat_fst_eq (p : ProbDist (Bool × Bool)) :
    shannonEntropyNat p.fst =
      Real.negMulLog (probToVec3 p 0 + probToVec3 p 1) +
      Real.negMulLog (probToVec3 p 2 + (1 - (probToVec3 p 0 + probToVec3 p 1 + probToVec3 p 2))) := by
  have hs := p.sum_one
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  have h11 : p.pmf (true, true) = 1 - (probToVec3 p 0 + probToVec3 p 1 + probToVec3 p 2) := by
    simp only [probToVec3]; linarith
  unfold shannonEntropyNat
  simp only [Fintype.sum_bool, ProbDist.fst, ProbDist.map, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add, h11, probToVec3,
    Real.negMulLog]
  ring

lemma entropy_nat_snd_eq (p : ProbDist (Bool × Bool)) :
    shannonEntropyNat p.snd =
      Real.negMulLog (probToVec3 p 0 + probToVec3 p 2) +
      Real.negMulLog (probToVec3 p 1 + (1 - (probToVec3 p 0 + probToVec3 p 1 + probToVec3 p 2))) := by
  have hs := p.sum_one
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  have h11 : p.pmf (true, true) = 1 - (probToVec3 p 0 + probToVec3 p 1 + probToVec3 p 2) := by
    simp only [probToVec3]; linarith
  unfold shannonEntropyNat
  simp only [Fintype.sum_bool, ProbDist.snd, ProbDist.map, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add, h11, probToVec3,
    Real.negMulLog]
  ring

/-- `shannonEntropy` (in bits) equals `shannonEntropyNat / Real.log 2`. -/
lemma entropy_eq_entropy_nat_div_log2 {α : Type*} [Fintype α] (p : ProbDist α) :
    shannonEntropy p = shannonEntropyNat p / Real.log 2 := by
  unfold shannonEntropy shannonEntropyNat negPLogP log2 Real.negMulLog
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := p.nonneg x
  by_cases h0 : p.pmf x = 0
  · simp [h0]
  · have hpos : 0 < p.pmf x := lt_of_le_of_ne hx (Ne.symm h0)
    simp only [not_le.mpr hpos, ↓reduceIte]
    ring

/-- Conditional distribution of `(A, D)` given `Q = q` for `J : ProbDist (Bool × Bool × Q)`. -/
noncomputable def condADGivenQ {Q : Type*} [Fintype Q] (J : ProbDist (Bool × Bool × Q)) (q : Q) :
    ProbDist (Bool × Bool) :=
  let wq := ∑ x : Bool × Bool, J.pmf (x.1, x.2, q)
  if h : 0 < wq then
    { pmf := fun x => J.pmf (x.1, x.2, q) / wq
      nonneg := fun x => div_nonneg (J.nonneg _) h.le
      sum_one := by rw [← Finset.sum_div, div_self h.ne'] }
  else
    ProbDist.uniform

/-- Weight `P_Q(q)` for `J : ProbDist (Bool × Bool × Q)`. -/
noncomputable def qWeight {Q : Type*} [Fintype Q] (J : ProbDist (Bool × Bool × Q)) (q : Q) : ℝ :=
  ∑ x : Bool × Bool, J.pmf (x.1, x.2, q)

lemma qWeight_nonneg {Q : Type*} [Fintype Q] (J : ProbDist (Bool × Bool × Q)) (q : Q) :
    0 ≤ qWeight J q :=
  Finset.sum_nonneg fun _ _ => J.nonneg _

lemma sum_qWeight_clean {Q : Type*} [Fintype Q] (J : ProbDist (Bool × Bool × Q)) :
    ∑ q : Q, qWeight J q = 1 := by
  unfold qWeight
  have h := J.sum_one
  rw [Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact h

lemma qWeight_mul_condADGivenQ {Q : Type*} [Fintype Q]
    (J : ProbDist (Bool × Bool × Q)) (q : Q) (x : Bool × Bool) :
    qWeight J q * (condADGivenQ J q).pmf x = J.pmf (x.1, x.2, q) := by
  unfold condADGivenQ qWeight
  dsimp only
  split_ifs with h
  · exact mul_div_cancel₀ _ h.ne'
  · have hle : ∑ y : Bool × Bool, J.pmf (y.1, y.2, q) ≤ 0 := not_lt.mp h
    have hge : 0 ≤ ∑ y : Bool × Bool, J.pmf (y.1, y.2, q) :=
      Finset.sum_nonneg fun _ _ => J.nonneg _
    have h0 : ∑ y : Bool × Bool, J.pmf (y.1, y.2, q) = 0 := le_antisymm hle hge
    have hx0 : J.pmf (x.1, x.2, q) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => J.nonneg _)).mp h0 x (Finset.mem_univ x)
    rw [h0, zero_mul, hx0]

lemma sum_qWeight_mul_probToVec3 {Q : Type*} [Fintype Q]
    (J : ProbDist (Bool × Bool × Q)) :
    ∑ q : Q, qWeight J q • probToVec3 (condADGivenQ J q) = probToVec3 (tensionMarginal J) := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmarg : ∀ x : Bool × Bool, (tensionMarginal J).pmf x = ∑ q : Q, J.pmf (x.1, x.2, q) := by
    intro ⟨a, b⟩
    unfold tensionMarginal ProbDist.map
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  fin_cases i <;> simp only [probToVec3, qWeight_mul_condADGivenQ, hmarg]

/-- Build a joint distribution `J : ProbDist (Bool × Bool × Fin k)` from weights `w : Fin k → ℝ`
and conditional distributions `p : Fin k → ProbDist (Bool × Bool)`. -/
noncomputable def mkJointFromMixture {k : ℕ} (w : Fin k → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (p : Fin k → ProbDist (Bool × Bool)) :
    ProbDist (Bool × Bool × Fin k) where
  pmf := fun t => w t.2.2 * (p t.2.2).pmf (t.1, t.2.1)
  nonneg := fun t => mul_nonneg (hw0 t.2.2) ((p t.2.2).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ i : Fin k, ∑ a : Bool, ∑ b : Bool, w i * (p i).pmf (a, b))
    · conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · simp_rw [← Finset.mul_sum]
      have h1 : ∀ i : Fin k, ∑ a : Bool, ∑ b : Bool, (p i).pmf (a, b) = 1 := fun i => by
        rw [← Fintype.sum_prod_type]; exact (p i).sum_one
      simp_rw [h1, mul_one, hw1]

/-- Key identity relating `Real.negMulLog (w * p)` to `w * Real.negMulLog p + p * Real.negMulLog w`. -/
lemma negMulLog_mul_of_nonneg {w p : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) :
    Real.negMulLog (w * p) = w * Real.negMulLog p + p * Real.negMulLog w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [Real.negMulLog]
  by_cases hp0 : p = 0
  · subst hp0; simp [Real.negMulLog]
  unfold Real.negMulLog
  rw [Real.log_mul hw0 hp0]
  ring

/-- Conditional shannonEntropy decomposition in nats:
`H_nat(X, Q) - H_nat(Q) = ∑_q w_q H_nat(X | Q = q)`. -/
lemma entropy_nat_joint_sub_snd {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (J : ProbDist (α × Q)) (w : Q → ℝ) (p : Q → ProbDist α)
    (hw0 : ∀ q, 0 ≤ w q) (hJ : ∀ x q, J.pmf (x, q) = w q * (p q).pmf x) :
    shannonEntropyNat J - shannonEntropyNat J.snd = ∑ q : Q, w q * shannonEntropyNat (p q) := by
  have hsnd : ∀ q : Q, J.snd.pmf q = w q := by
    intro q
    simp only [ProbDist.snd, hJ, ← Finset.mul_sum, (p q).sum_one, mul_one]
  unfold shannonEntropyNat
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hJ, hsnd]
  have hterm : ∀ q : Q, ∑ a : α, Real.negMulLog (w q * (p q).pmf a) =
      w q * (∑ a : α, Real.negMulLog ((p q).pmf a)) + Real.negMulLog (w q) := by
    intro q
    simp_rw [negMulLog_mul_of_nonneg (hw0 q) ((p q).nonneg _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (p q).sum_one, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- Exact mixture formula for all three coordinates of `tensionTriple J` in terms of `atomVec`! -/
lemma tensionTriple_eq_mixture {Q : Type*} [Fintype Q] (J : ProbDist (Bool × Bool × Q)) :
    let P := tensionMarginal J
    let H_A_given_D := shannonEntropyNat P - shannonEntropyNat P.snd
    let H_D_given_A := shannonEntropyNat P - shannonEntropyNat P.fst
    (tensionTriple J).1 =
      (H_A_given_D + ∑ q : Q, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q))) /
        Real.log 2 ∧
    (tensionTriple J).2.1 =
      (H_D_given_A + ∑ q : Q, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q))) /
        Real.log 2 ∧
    (tensionTriple J).2.2 =
      (∑ q : Q, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q))) /
        Real.log 2 := by
  classical
  intro P H_A_given_D H_D_given_A
  -- Helper: compute `H_nat(A, D, Q) - H_nat(Q)`, `H_nat(A, Q) - H_nat(Q)`, `H_nat(D, Q) - H_nat(Q)`
  let J_ADQ : ProbDist ((Bool × Bool) × Q) := J.map (fun t => ((t.1, t.2.1), t.2.2))
  let J_AQ : ProbDist (Bool × Q) := J.map (fun t => (t.1, t.2.2))
  let J_DQ : ProbDist (Bool × Q) := J.map (fun t => (t.2.1, t.2.2))
  have hADQ_pmf : ∀ x q, J_ADQ.pmf (x, q) = qWeight J q * (condADGivenQ J q).pmf x := by
    intro ⟨a, b⟩ q
    rw [qWeight_mul_condADGivenQ]
    unfold J_ADQ ProbDist.map
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hq'; simp [hq']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'; exact Finset.sum_eq_zero fun q' _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q' _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAQ_pmf : ∀ a q, J_AQ.pmf (a, q) = qWeight J q * (condADGivenQ J q).fst.pmf a := by
    intro a q
    simp only [ProbDist.fst, Finset.mul_sum, qWeight_mul_condADGivenQ]
    unfold J_AQ ProbDist.map
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q' _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hDQ_pmf : ∀ b q, J_DQ.pmf (b, q) = qWeight J q * (condADGivenQ J q).snd.pmf b := by
    intro b q
    simp only [ProbDist.snd, Finset.mul_sum, qWeight_mul_condADGivenQ]
    unfold J_DQ ProbDist.map
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'; exact Finset.sum_eq_zero fun q' _ => by simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_ADQ := entropy_nat_joint_sub_snd J_ADQ (qWeight J) (condADGivenQ J) (qWeight_nonneg J) hADQ_pmf
  have hH_AQ := entropy_nat_joint_sub_snd J_AQ (qWeight J) (fun q => (condADGivenQ J q).fst)
    (qWeight_nonneg J) hAQ_pmf
  have hH_DQ := entropy_nat_joint_sub_snd J_DQ (qWeight J) (fun q => (condADGivenQ J q).snd)
    (qWeight_nonneg J) hDQ_pmf
  -- All three `snd` marginals are identical (`P_Q`):
  have hsnd_AQ : J_AQ.snd = J_ADQ.snd := by
    apply probDist_ext; intro q
    simp only [ProbDist.snd, hAQ_pmf, hADQ_pmf, ← Finset.mul_sum, (condADGivenQ J q).fst.sum_one,
      (condADGivenQ J q).sum_one]
  have hsnd_DQ : J_DQ.snd = J_ADQ.snd := by
    apply probDist_ext; intro q
    simp only [ProbDist.snd, hDQ_pmf, hADQ_pmf, ← Finset.mul_sum, (condADGivenQ J q).sum_one]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type, (condADGivenQ J q).sum_one]
  -- Express each `condMutualInfo` in `tensionTriple J` via `shannonEntropyNat`:
  have hcm1 : (tensionTriple J).1 =
      (shannonEntropyNat P + shannonEntropyNat J_DQ - shannonEntropyNat P.snd - shannonEntropyNat J_ADQ) / Real.log 2 := by
    dsimp only [tensionTriple, condMutualInfo]
    rw [entropy_eq_entropy_nat_div_log2, entropy_eq_entropy_nat_div_log2,
      entropy_eq_entropy_nat_div_log2, entropy_eq_entropy_nat_div_log2]
    have h1 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2)) = P := by
      rw [probDist_map_comp]; rfl
    have h2 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2)) =
        J_DQ.map (Equiv.prodComm Bool Q) := by
      rw [probDist_map_comp, probDist_map_comp]; rfl
    have h3 : (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2) = P.snd := by
      rw [probDist_map_comp]
      apply probDist_ext; intro b
      simp only [ProbDist.snd, ProbDist.map, P, tensionMarginal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · symm
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : J.map (fun t => (t.1, t.2.2, t.2.1)) =
        J_ADQ.map (fun t => (t.1.1, t.2, t.1.2)) := by
      rw [probDist_map_comp]; rfl
    rw [h1, h2, h3, h4]
    rw [shannonEntropyNat_map_equiv (Equiv.prodComm Bool Q) J_DQ]
    let e1 : (Bool × Bool) × Q ≃ Bool × Q × Bool :=
      { toFun := fun t => (t.1.1, t.2, t.1.2)
        invFun := fun t => ((t.1, t.2.2), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    change (shannonEntropyNat P / Real.log 2 + shannonEntropyNat J_DQ / Real.log 2 -
        shannonEntropyNat (J_ADQ.map e1) / Real.log 2 - shannonEntropyNat P.snd / Real.log 2) = _
    rw [shannonEntropyNat_map_equiv e1 J_ADQ]
    ring
  have hcm2 : (tensionTriple J).2.1 =
      (shannonEntropyNat P + shannonEntropyNat J_AQ - shannonEntropyNat P.fst - shannonEntropyNat J_ADQ) / Real.log 2 := by
    dsimp only [tensionTriple, condMutualInfo]
    rw [entropy_eq_entropy_nat_div_log2, entropy_eq_entropy_nat_div_log2,
      entropy_eq_entropy_nat_div_log2, entropy_eq_entropy_nat_div_log2]
    have h1 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, t.2.2)) =
        P.map (Equiv.prodComm Bool Bool) := by
      rw [probDist_map_comp]; unfold P tensionMarginal; rw [probDist_map_comp]; rfl
    have h2 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.2.1, t.2.2)) =
        J_AQ.map (Equiv.prodComm Bool Q) := by
      rw [probDist_map_comp, probDist_map_comp]; rfl
    have h3 : (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => t.2.2) = P.fst := by
      rw [probDist_map_comp]
      apply probDist_ext; intro a
      simp only [ProbDist.fst, ProbDist.map, P, tensionMarginal, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q _ => by simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : J.map (fun t => (t.2.1, t.2.2, t.1)) =
        J_ADQ.map (fun t => (t.1.2, t.2, t.1.1)) := by
      rw [probDist_map_comp]; rfl
    rw [h1, h2, h3, h4]
    rw [shannonEntropyNat_map_equiv (Equiv.prodComm Bool Bool) P,
      shannonEntropyNat_map_equiv (Equiv.prodComm Bool Q) J_AQ]
    let e2 : (Bool × Bool) × Q ≃ Bool × Q × Bool :=
      { toFun := fun t => (t.1.2, t.2, t.1.1)
        invFun := fun t => ((t.2.2, t.1), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    change (shannonEntropyNat P / Real.log 2 + shannonEntropyNat J_AQ / Real.log 2 -
        shannonEntropyNat (J_ADQ.map e2) / Real.log 2 - shannonEntropyNat P.fst / Real.log 2) = _
    rw [shannonEntropyNat_map_equiv e2 J_ADQ]
    ring
  have hcm3 : (tensionTriple J).2.2 =
      (shannonEntropyNat J_AQ + shannonEntropyNat J_DQ - shannonEntropyNat J_ADQ.snd - shannonEntropyNat J_ADQ) /
        Real.log 2 := by
    dsimp only [tensionTriple, condMutualInfo]
    rw [entropy_eq_entropy_nat_div_log2, entropy_eq_entropy_nat_div_log2,
      entropy_eq_entropy_nat_div_log2, entropy_eq_entropy_nat_div_log2]
    have h1 : J.map (fun t => (t.1, t.2.2)) = J_AQ := rfl
    have h2 : J.map (fun t => (t.2.1, t.2.2)) = J_DQ := rfl
    have h3 : J.map (fun t => t.2.2) = J_ADQ.snd := by
      apply probDist_ext; intro q
      simp only [ProbDist.snd, hADQ_pmf, ← Finset.mul_sum, (condADGivenQ J q).sum_one, mul_one]
      simp only [ProbDist.map, qWeight, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    let e3 : Bool × Bool × Q ≃ (Bool × Bool) × Q :=
      { toFun := fun t => ((t.1, t.2.1), t.2.2)
        invFun := fun t => (t.1.1, t.1.2, t.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have h4 : shannonEntropyNat J = shannonEntropyNat J_ADQ := (shannonEntropyNat_map_equiv e3 J).symm
    rw [h1, h2, h3, h4]
    ring
  -- Now substitute `hH_ADQ`, `hH_AQ`, `hH_DQ` and `entropy_nat_prob_eq`, `entropy_nat_fst_eq`, `entropy_nat_snd_eq`!
  have hatom1 : ∀ q, atomNegH_AD_nat (probToVec3 (condADGivenQ J q)) =
      shannonEntropyNat (condADGivenQ J q).snd - shannonEntropyNat (condADGivenQ J q) := fun q => by
    unfold atomNegH_AD_nat; rw [entropy_nat_prob_eq, entropy_nat_snd_eq]
  have hatom2 : ∀ q, atomNegH_DA_nat (probToVec3 (condADGivenQ J q)) =
      shannonEntropyNat (condADGivenQ J q).fst - shannonEntropyNat (condADGivenQ J q) := fun q => by
    unfold atomNegH_DA_nat; rw [entropy_nat_prob_eq, entropy_nat_fst_eq]
  have hatom3 : ∀ q, atomI_AD_nat (probToVec3 (condADGivenQ J q)) =
      shannonEntropyNat (condADGivenQ J q).fst + shannonEntropyNat (condADGivenQ J q).snd -
        shannonEntropyNat (condADGivenQ J q) := fun q => by
    unfold atomI_AD_nat; rw [entropy_nat_prob_eq, entropy_nat_fst_eq, entropy_nat_snd_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcm1]; congr 1
    simp_rw [hatom1, mul_sub, Finset.sum_sub_distrib, ← hH_DQ, ← hH_ADQ, hsnd_DQ]
    dsimp only [H_A_given_D]; ring
  · rw [hcm2]; congr 1
    simp_rw [hatom2, mul_sub, Finset.sum_sub_distrib, ← hH_AQ, ← hH_ADQ, hsnd_AQ]
    dsimp only [H_D_given_A]; ring
  · rw [hcm3]; congr 1
    simp_rw [hatom3, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← hH_AQ, ← hH_DQ, ← hH_ADQ, hsnd_AQ, hsnd_DQ]
    ring

/-! ### Section 2: Achievable Tension Sets `U(P)` and `U₂(P)`, Compactness, and Convexity -/

/-- The set of achievable tension triples (in bits) for `P` over all finite auxiliaries `Q`. -/
def U_all (P : ProbDist (Bool × Bool)) : Set (ℝ × ℝ × ℝ) :=
  { u | ∃ (k : ℕ) (J : ProbDist (Bool × Bool × Fin k)),
      tensionMarginal J = P ∧ tensionTriple J = u }

/-- The set of achievable tension triples (in bits) for `P` over binary auxiliaries `Q ∈ Bool`. -/
def U_bin (P : ProbDist (Bool × Bool)) : Set (ℝ × ℝ × ℝ) :=
  { u | ∃ J : ProbDist (Bool × Bool × Bool),
      tensionMarginal J = P ∧ tensionTriple J = u }

/-- Equivalently, the convex hull of the graph `{ (x, atomVec x) | x ∈ simplex3 }` in
`(Fin 3 → ℝ) × (ℝ × ℝ × ℝ)`. -/
noncomputable def atomGraph : Set ((Fin 3 → ℝ) × (ℝ × ℝ × ℝ)) :=
  (fun x => (x, atomVec x)) '' simplex3

lemma isCompact_atomGraph : IsCompact atomGraph :=
  isCompact_simplex3.image (continuous_id.prodMk continuous_atomVec)

lemma isCompact_convexHull_atomGraph : IsCompact (convexHull ℝ atomGraph) :=
  isCompact_convexHull_finDim isCompact_atomGraph

/-- Linear shift from `atomVec`-mixtures to `tensionTriple` (in bits) for a fixed marginal `P`. -/
noncomputable def atomToTension (P : ProbDist (Bool × Bool)) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((shannonEntropyNat P - shannonEntropyNat P.snd + v.1) / Real.log 2,
   (shannonEntropyNat P - shannonEntropyNat P.fst + v.2.1) / Real.log 2,
   v.2.2 / Real.log 2)

lemma continuous_atomToTension (P : ProbDist (Bool × Bool)) : Continuous (atomToTension P) := by
  unfold atomToTension
  fun_prop

/-- Characterization: `u ∈ U_all P` iff `∃ v, (probToVec3 P, v) ∈ convexHull ℝ atomGraph ∧
atomToTension P v = u`. -/
lemma mem_U_all_iff_convexHull (P : ProbDist (Bool × Bool)) (u : ℝ × ℝ × ℝ) :
    u ∈ U_all P ↔ ∃ v : ℝ × ℝ × ℝ, (probToVec3 P, v) ∈ convexHull ℝ atomGraph ∧
      atomToTension P v = u := by
  constructor
  · rintro ⟨k, J, hmarg, htrip⟩
    refine ⟨(∑ q : Fin k, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q)),
             ∑ q : Fin k, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q)),
             ∑ q : Fin k, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q))), ?_, ?_⟩
    · have hmem : ∀ q : Fin k, (probToVec3 (condADGivenQ J q),
          atomVec (probToVec3 (condADGivenQ J q))) ∈ atomGraph := fun q =>
        ⟨probToVec3 (condADGivenQ J q), probToVec3_mem_simplex3 _, rfl⟩
      have hconv := (convex_convexHull ℝ atomGraph).sum_mem (t := Finset.univ)
        (w := qWeight J) (z := fun q => (probToVec3 (condADGivenQ J q),
          atomVec (probToVec3 (condADGivenQ J q))))
        (fun q _ => qWeight_nonneg J q) (sum_qWeight_clean J)
        (fun q _ => subset_convexHull ℝ atomGraph (hmem q))
      have heq : ∑ q : Fin k, qWeight J q • (probToVec3 (condADGivenQ J q),
            atomVec (probToVec3 (condADGivenQ J q))) =
          (probToVec3 P,
           (∑ q : Fin k, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q)),
            ∑ q : Fin k, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q)),
            ∑ q : Fin k, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q)))) := by
        apply Prod.ext
        · rw [Prod.fst_sum]
          simp only [Prod.smul_fst]
          rw [sum_qWeight_mul_probToVec3, hmarg]
        · rw [Prod.snd_sum]
          apply Prod.ext
          · rw [Prod.fst_sum]; simp [atomVec]
          · apply Prod.ext
            · rw [Prod.snd_sum, Prod.fst_sum]; simp [atomVec]
            · rw [Prod.snd_sum, Prod.snd_sum]; simp [atomVec]
      rwa [heq] at hconv
    · obtain ⟨h1, h2, h3⟩ := tensionTriple_eq_mixture J
      rw [hmarg] at h1 h2
      rw [← htrip]
      unfold atomToTension
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
  · rintro ⟨v, hv, rfl⟩
    rw [convexHull_eq] at hv
    rcases hv with ⟨ι, s, w, z, hw0, hw1, hz, hsum⟩
    -- Reindex `s` by `Fin s.card`
    let e := s.equivFin
    let k := s.card
    let w' : Fin k → ℝ := fun i => w (e.symm i).1
    have hw0' : ∀ i, 0 ≤ w' i := fun i => hw0 _ (e.symm i).2
    have hw1' : ∑ i : Fin k, w' i = 1 := by
      have h1 : ∑ i : Fin k, w' i = ∑ a : { x // x ∈ s }, w a.1 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [h1, Finset.sum_coe_sort s w, hw1]
    have hx_mem : ∀ i : Fin k, (z (e.symm i).1).1 ∈ simplex3 := fun i => by
      rcases hz _ (e.symm i).2 with ⟨x, hx, hzx⟩
      rw [← hzx]; exact hx
    have hzx_eq : ∀ i : Fin k, (z (e.symm i).1).2 = atomVec (z (e.symm i).1).1 := fun i => by
      rcases hz _ (e.symm i).2 with ⟨x, _, hzx⟩
      rw [← hzx]
    let p' : Fin k → ProbDist (Bool × Bool) := fun i => vec3ToProb (z (e.symm i).1).1 (hx_mem i)
    let J := mkJointFromMixture w' hw0' hw1' p'
    -- Verify `qWeight J i = w' i` and when `w' i > 0`, `condADGivenQ J i = p' i`:
    have hqW : ∀ i : Fin k, qWeight J i = w' i := fun i => by
      unfold qWeight J mkJointFromMixture
      simp only [← Finset.mul_sum, (p' i).sum_one, mul_one]
    have hcond : ∀ i : Fin k, 0 < w' i → condADGivenQ J i = p' i := fun i hi => by
      apply probDist_ext; intro x
      have hmul := qWeight_mul_condADGivenQ J i x
      rw [hqW i] at hmul
      change w' i * (condADGivenQ J i).pmf x = w' i * (p' i).pmf x at hmul
      exact mul_left_cancel₀ hi.ne' hmul
    -- Verify `tensionMarginal J = P`:
    have hsum_fin : ∑ i : Fin k, w' i • z (e.symm i).1 = (probToVec3 P, v) := by
      rw [← hsum, s.centerMass_eq_of_sum_1 _ hw1]
      have h1 : ∑ i : Fin k, w' i • z (e.symm i).1 = ∑ a : { x // x ∈ s }, w a.1 • z a.1 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [h1, Finset.sum_coe_sort s (fun a => w a • z a)]
    have hmarg : tensionMarginal J = P := by
      have hvec : probToVec3 (tensionMarginal J) = probToVec3 P := by
        rw [← sum_qWeight_mul_probToVec3 J]
        have hf := congrArg Prod.fst hsum_fin
        rw [Prod.fst_sum] at hf
        simp only [Prod.smul_fst] at hf
        rw [← hf]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hqW i]
        by_cases hi : w' i = 0
        · simp [hi]
        · have hip : 0 < w' i := lt_of_le_of_ne (hw0' i) (Ne.symm hi)
          rw [hcond i hip, probToVec3_vec3ToProb]
      rw [← vec3ToProb_probToVec3 (tensionMarginal J), ← vec3ToProb_probToVec3 P]
      simp_rw [hvec]
    -- Verify `tensionTriple J = atomToTension P v`:
    refine ⟨k, J, hmarg, ?_⟩
    obtain ⟨h1, h2, h3⟩ := tensionTriple_eq_mixture J
    rw [hmarg] at h1 h2
    have hs := congrArg Prod.snd hsum_fin
    rw [Prod.snd_sum] at hs
    simp only [Prod.smul_snd] at hs
    have hv1 : v.1 = ∑ i : Fin k, qWeight J i * atomNegH_AD_nat (probToVec3 (condADGivenQ J i)) := by
      have hs1 := congrArg Prod.fst hs
      rw [Prod.fst_sum] at hs1; simp only [Prod.smul_fst, smul_eq_mul] at hs1
      rw [← hs1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hqW i]
      by_cases hi : w' i = 0
      · simp [hi]
      · have hip : 0 < w' i := lt_of_le_of_ne (hw0' i) (Ne.symm hi)
        rw [hcond i hip, probToVec3_vec3ToProb, hzx_eq i]; rfl
    have hv2 : v.2.1 = ∑ i : Fin k, qWeight J i * atomNegH_DA_nat (probToVec3 (condADGivenQ J i)) := by
      have hs2 := congrArg (fun t => t.2.1) hs
      rw [Prod.snd_sum, Prod.fst_sum] at hs2; simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at hs2
      rw [← hs2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hqW i]
      by_cases hi : w' i = 0
      · simp [hi]
      · have hip : 0 < w' i := lt_of_le_of_ne (hw0' i) (Ne.symm hi)
        rw [hcond i hip, probToVec3_vec3ToProb, hzx_eq i]; rfl
    have hv3 : v.2.2 = ∑ i : Fin k, qWeight J i * atomI_AD_nat (probToVec3 (condADGivenQ J i)) := by
      have hs3 := congrArg (fun t => t.2.2) hs
      rw [Prod.snd_sum, Prod.snd_sum] at hs3; simp only [Prod.smul_snd, smul_eq_mul] at hs3
      rw [← hs3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hqW i]
      by_cases hi : w' i = 0
      · simp [hi]
      · have hip : 0 < w' i := lt_of_le_of_ne (hw0' i) (Ne.symm hi)
        rw [hcond i hip, probToVec3_vec3ToProb, hzx_eq i]; rfl
    unfold atomToTension
    rw [hv1, hv2, hv3]
    exact Prod.ext h1 (Prod.ext h2 h3)

lemma isCompact_U_all (P : ProbDist (Bool × Bool)) : IsCompact (U_all P) := by
  let S := { v : ℝ × ℝ × ℝ | (probToVec3 P, v) ∈ convexHull ℝ atomGraph }
  have hS_eq : U_all P = atomToTension P '' S := by
    ext u; exact mem_U_all_iff_convexHull P u
  rw [hS_eq]
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed ((Prod.mk (probToVec3 P)) ⁻¹' convexHull ℝ atomGraph) :=
      isCompact_convexHull_atomGraph.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : S ⊆ Prod.snd '' convexHull ℝ atomGraph := fun v hv => ⟨(probToVec3 P, v), hv, rfl⟩
    exact (isCompact_convexHull_atomGraph.image continuous_snd).of_isClosed_subset hclosed hsub
  exact hS_compact.image (continuous_atomToTension P)

lemma convex_U_all (P : ProbDist (Bool × Bool)) : Convex ℝ (U_all P) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_U_all_iff_convexHull] at hu₁ hu₂ ⊢
  rcases hu₁ with ⟨v₁, hv₁, rfl⟩
  rcases hu₂ with ⟨v₂, hv₂, rfl⟩
  refine ⟨a • v₁ + b • v₂, ?_, ?_⟩
  · have h := (convex_convexHull ℝ atomGraph) hv₁ hv₂ ha hb hab
    have hfst : a • probToVec3 P + b • probToVec3 P = probToVec3 P := by
      rw [← add_smul, hab, one_smul]
    simpa [Prod.smul_mk, Prod.mk_add_mk, hfst] using h
  · unfold atomToTension
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have : a * (shannonEntropyNat P - shannonEntropyNat P.snd) + b * (shannonEntropyNat P - shannonEntropyNat P.snd) =
          shannonEntropyNat P - shannonEntropyNat P.snd := by
        rw [← add_mul, hab, one_mul]
      field_simp [hl2]; linarith
    · apply Prod.ext
      · simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        have : a * (shannonEntropyNat P - shannonEntropyNat P.fst) + b * (shannonEntropyNat P - shannonEntropyNat P.fst) =
            shannonEntropyNat P - shannonEntropyNat P.fst := by
          rw [← add_mul, hab, one_mul]
        field_simp [hl2]; linarith
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [hl2]

/-- Parameterization of binary kernels `K(false | a, d) ∈ [0, 1]` by `Fin 4 → ℝ` in `[0, 1]⁴`. -/
def kernelCube : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

lemma isCompact_kernelCube : IsCompact kernelCube :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Joint distribution on `Bool × Bool × Bool` from marginal `P` and binary kernel `κ ∈ [0, 1]⁴`. -/
noncomputable def jointFromBinKernel (P : ProbDist (Bool × Bool)) (κ : Fin 4 → ℝ)
    (hκ : κ ∈ kernelCube) : ProbDist (Bool × Bool × Bool) where
  pmf := fun t =>
    let k0 := match t.1, t.2.1 with
      | false, false => κ 0
      | false, true  => κ 1
      | true, false  => κ 2
      | true, true   => κ 3
    P.pmf (t.1, t.2.1) * (if t.2.2 = false then k0 else 1 - k0)
  nonneg := fun t => by
    have hk : ∀ i : Fin 4, 0 ≤ κ i ∧ κ i ≤ 1 := fun i => hκ i (Set.mem_univ i)
    apply mul_nonneg (P.nonneg _)
    rcases t with ⟨a, b, q⟩
    cases a <;> cases b <;> cases q <;> simp only [↓reduceIte, Bool.true_eq_false] <;>
      linarith [(hk 0).1, (hk 0).2, (hk 1).1, (hk 1).2, (hk 2).1, (hk 2).2, (hk 3).1, (hk 3).2]
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hs := P.sum_one
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
    simp only [↓reduceIte, Bool.true_eq_false]
    linarith

lemma tensionMarginal_jointFromBinKernel (P : ProbDist (Bool × Bool)) (κ : Fin 4 → ℝ)
    (hκ : κ ∈ kernelCube) :
    tensionMarginal (jointFromBinKernel P κ hκ) = P := by
  apply probDist_ext; intro ⟨a, b⟩
  unfold tensionMarginal ProbDist.map jointFromBinKernel
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false]
      ring
    · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any `J : ProbDist (Bool × Bool × Bool)` with `tensionMarginal J = P` is realized by some
`κ ∈ kernelCube`. -/
lemma exists_binKernel_of_joint (P : ProbDist (Bool × Bool)) (J : ProbDist (Bool × Bool × Bool))
    (hmarg : tensionMarginal J = P) :
    ∃ (κ : Fin 4 → ℝ) (hκ : κ ∈ kernelCube), jointFromBinKernel P κ hκ = J := by
  have hsum_q : ∀ a b : Bool, J.pmf (a, b, false) + J.pmf (a, b, true) = P.pmf (a, b) := by
    intro a b
    rw [← hmarg]
    unfold tensionMarginal ProbDist.map
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Fintype.sum_bool, add_comm]
      · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  let kfn : Bool → Bool → ℝ := fun a b =>
    if P.pmf (a, b) = 0 then 0 else J.pmf (a, b, false) / P.pmf (a, b)
  let κ : Fin 4 → ℝ := fun i => match i with
    | 0 => kfn false false
    | 1 => kfn false true
    | 2 => kfn true false
    | 3 => kfn true true
  have hk_bounds : ∀ a b : Bool, 0 ≤ kfn a b ∧ kfn a b ≤ 1 := by
    intro a b
    dsimp only [kfn]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hp : 0 < P.pmf (a, b) := lt_of_le_of_ne (P.nonneg _) (Ne.symm h0)
      refine ⟨div_nonneg (J.nonneg _) hp.le, (div_le_one hp).mpr ?_⟩
      linarith [hsum_q a b, J.nonneg (a, b, true)]
  have hκ : κ ∈ kernelCube := by
    intro i _; fin_cases i
    · exact hk_bounds false false
    · exact hk_bounds false true
    · exact hk_bounds true false
    · exact hk_bounds true true
  refine ⟨κ, hκ, ?_⟩
  apply probDist_ext; intro ⟨a, b, q⟩
  have h01 : ∀ a b : Bool, P.pmf (a, b) * kfn a b = J.pmf (a, b, false) := by
    intro a b; dsimp only [kfn]
    split_ifs with h0
    · rw [h0, zero_mul]
      have := hsum_q a b; rw [h0] at this
      linarith [J.nonneg (a, b, false), J.nonneg (a, b, true)]
    · exact mul_div_cancel₀ _ h0
  have h02 : ∀ a b : Bool, P.pmf (a, b) * (1 - kfn a b) = J.pmf (a, b, true) := by
    intro a b
    linarith [hsum_q a b, h01 a b]
  cases a <;> cases b <;> cases q <;>
    simp only [jointFromBinKernel, κ, ↓reduceIte, Bool.true_eq_false] <;>
    first | exact h01 _ _ | exact h02 _ _

/-- Continuity of `shannonEntropyNat` with respect to pointwise pmf on a fixed finite type. -/
lemma continuous_entropy_nat_of_pmf {α E : Type*} [Fintype α] [TopologicalSpace E]
    (f : E → ProbDist α) (hf : ∀ a, Continuous (fun x => (f x).pmf a)) :
    Continuous (fun x => shannonEntropyNat (f x)) := by
  unfold shannonEntropyNat
  exact continuous_finset_sum_real Finset.univ _ fun a _ => Real.continuous_negMulLog.comp (hf a)

lemma continuous_entropy_of_pmf {α E : Type*} [Fintype α] [TopologicalSpace E]
    (f : E → ProbDist α) (hf : ∀ a, Continuous (fun x => (f x).pmf a)) :
    Continuous (fun x => shannonEntropy (f x)) := by
  have heq : (fun x => shannonEntropy (f x)) = fun x => shannonEntropyNat (f x) / Real.log 2 := by
    funext x; exact entropy_eq_entropy_nat_div_log2 (f x)
  rw [heq]
  exact (continuous_entropy_nat_of_pmf f hf).div_const _

lemma continuous_condMutualInfo_of_pmf {α β γ E : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [TopologicalSpace E] (f : E → ProbDist (α × β × γ))
    (hf : ∀ t, Continuous (fun x => (f x).pmf t)) :
    Continuous (fun x => condMutualInfo (f x)) := by
  dsimp only [condMutualInfo]
  have h1 : ∀ d : α × γ, Continuous (fun x => ((f x).map (fun t => (t.1, t.2.2))).pmf d) := fun d => by
    simp only [ProbDist.map]
    exact continuous_finset_sum_real Finset.univ _ fun t _ => by
      split_ifs <;> [exact hf t; exact continuous_const]
  have h2 : ∀ d : β × γ, Continuous (fun x => ((f x).map (fun t => (t.2.1, t.2.2))).pmf d) := fun d => by
    simp only [ProbDist.map]
    exact continuous_finset_sum_real Finset.univ _ fun t _ => by
      split_ifs <;> [exact hf t; exact continuous_const]
  have h3 : ∀ d : γ, Continuous (fun x => ((f x).map (fun t => t.2.2)).pmf d) := fun d => by
    simp only [ProbDist.map]
    exact continuous_finset_sum_real Finset.univ _ fun t _ => by
      split_ifs <;> [exact hf t; exact continuous_const]
  exact (((continuous_entropy_of_pmf _ h1).add
    (continuous_entropy_of_pmf _ h2)).sub
    (continuous_entropy_of_pmf f hf)).sub
    (continuous_entropy_of_pmf _ h3)

/-- For continuous family of `(P_n, κ_n) → (P, κ)`, `tensionTriple (jointFromBinKernel P_n κ_n)`
is continuous on `simplex3 × kernelCube`! -/
lemma continuousOn_tensionTriple_bin :
    ContinuousOn
      (fun z : (Fin 3 → ℝ) × (Fin 4 → ℝ) =>
        if h : z.1 ∈ simplex3 ∧ z.2 ∈ kernelCube then
          tensionTriple (jointFromBinKernel (vec3ToProb z.1 h.1) z.2 h.2)
        else (0, 0, 0))
      (simplex3 ×ˢ kernelCube) := by
  -- Use subtype `simplex3 ×ˢ kernelCube` to get a clean `Continuous` map:
  let g : (simplex3 ×ˢ kernelCube) → ProbDist (Bool × Bool × Bool) :=
    fun z => jointFromBinKernel (vec3ToProb z.1.1 z.2.1) z.1.2 z.2.2
  have hpmf : ∀ t : Bool × Bool × Bool, Continuous (fun z : (simplex3 ×ˢ kernelCube) => (g z).pmf t) := by
    intro ⟨a, b, q⟩
    have hP : Continuous (fun z : (simplex3 ×ˢ kernelCube) => (vec3ToProb z.1.1 z.2.1).pmf (a, b)) := by
      cases a <;> cases b <;> dsimp only [vec3ToProb] <;> fun_prop
    have hK : Continuous (fun z : (simplex3 ×ˢ kernelCube) =>
        let k0 := match a, b with
          | false, false => z.1.2 0
          | false, true  => z.1.2 1
          | true, false  => z.1.2 2
          | true, true   => z.1.2 3
        if q = false then k0 else 1 - k0) := by
      cases a <;> cases b <;> cases q <;> simp only [↓reduceIte, Bool.true_eq_false] <;> fun_prop
    exact hP.mul hK
  have hmap_cont : ∀ {δ : Type} [Fintype δ] (m : Bool × Bool × Bool → δ),
      ∀ d, Continuous (fun z : (simplex3 ×ˢ kernelCube) => ((g z).map m).pmf d) := by
    intro δ _ m d
    simp only [ProbDist.map]
    exact continuous_finset_sum_real Finset.univ _ fun t _ => by split_ifs <;> [exact hpmf t; exact continuous_const]
  have hc1 : Continuous (fun z : (simplex3 ×ˢ kernelCube) => (tensionTriple (g z)).1) :=
    continuous_condMutualInfo_of_pmf _ (hmap_cont (fun t => (t.1, t.2.2, t.2.1)))
  have hc2 : Continuous (fun z : (simplex3 ×ˢ kernelCube) => (tensionTriple (g z)).2.1) :=
    continuous_condMutualInfo_of_pmf _ (hmap_cont (fun t => (t.2.1, t.2.2, t.1)))
  have hc3 : Continuous (fun z : (simplex3 ×ˢ kernelCube) => (tensionTriple (g z)).2.2) :=
    continuous_condMutualInfo_of_pmf g hpmf
  have hcont_sub : Continuous (fun z : (simplex3 ×ˢ kernelCube) => tensionTriple (g z)) :=
    hc1.prodMk (hc2.prodMk hc3)
  rw [continuousOn_iff_continuous_restrict]
  refine hcont_sub.congr fun z => ?_
  simp only [Set.domRestrict_apply, z.2.1, z.2.2, and_self, ↓reduceDIte, g]

lemma isCompact_U_bin (P : ProbDist (Bool × Bool)) : IsCompact (U_bin P) := by
  let f : (Fin 4 → ℝ) → ℝ × ℝ × ℝ := fun κ =>
    if h : κ ∈ kernelCube then tensionTriple (jointFromBinKernel P κ h) else (0, 0, 0)
  have hcont : ContinuousOn f kernelCube := by
    have h1 := continuousOn_tensionTriple_bin.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun κ hκ => ⟨probToVec3_mem_simplex3 P, hκ⟩)
    refine h1.congr fun κ hκ => ?_
    change f κ = (if h : probToVec3 P ∈ simplex3 ∧ κ ∈ kernelCube then
      tensionTriple (jointFromBinKernel (vec3ToProb (probToVec3 P) h.1) κ h.2) else (0, 0, 0))
    dsimp only [f]
    simp only [hκ, probToVec3_mem_simplex3 P, and_self, ↓reduceDIte, vec3ToProb_probToVec3]
  have himg : U_bin P = f '' kernelCube := by
    ext u; constructor
    · rintro ⟨J, hmarg, rfl⟩
      obtain ⟨κ, hκ, hJ⟩ := exists_binKernel_of_joint P J hmarg
      refine ⟨κ, hκ, ?_⟩
      simp only [f, dif_pos hκ, hJ]
    · rintro ⟨κ, hκ, rfl⟩
      simp only [f, dif_pos hκ]
      exact ⟨jointFromBinKernel P κ hκ, tensionMarginal_jointFromBinKernel P κ hκ, rfl⟩
  rw [himg]
  exact isCompact_kernelCube.image_of_continuousOn hcont

/-! ### Section 3: Step 1 — Supporting Hyperplane at Interior `P` and Reduction to `J_nat` -/

/-- For a full-support `P` and a continuous function `f : (Fin 3 → ℝ) → ℝ`, let
`K := convexHull ℝ ((fun x => (x, f x)) '' simplex3)` and `M := sSup { y | (probToVec3 P, y) ∈ K }`.
Then there exists `c : Fin 3 → ℝ` such that for all `(x, y) ∈ K`,
`y + ∑ i, c i * x i ≤ M + ∑ i, c i * probToVec3 P i`. -/
lemma exists_supporting_hyperplane_simplex3
    (P : ProbDist (Bool × Bool)) (hP : ∀ x, 0 < P.pmf x)
    (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    let G : Set ((Fin 3 → ℝ) × ℝ) := (fun x => (x, f x)) '' simplex3
    let K : Set ((Fin 3 → ℝ) × ℝ) := convexHull ℝ G
    let M : ℝ := sSup { y : ℝ | (probToVec3 P, y) ∈ K }
    (probToVec3 P, M) ∈ K ∧
    ∃ c : Fin 3 → ℝ, ∀ z ∈ K,
      z.2 + ∑ i : Fin 3, c i * z.1 i ≤ M + ∑ i : Fin 3, c i * probToVec3 P i := by
  intro G K M
  have hG_comp : IsCompact G := isCompact_simplex3.image (continuous_id.prodMk hf)
  have hK_comp : IsCompact K := isCompact_convexHull_finDim hG_comp
  have hK_conv : Convex ℝ K := convex_convexHull ℝ G
  let S : Set ℝ := { y : ℝ | (probToVec3 P, y) ∈ K }
  have hS_ne : S.Nonempty := ⟨f (probToVec3 P), subset_convexHull ℝ G ⟨probToVec3 P, probToVec3_mem_simplex3 P, rfl⟩⟩
  have hS_comp : IsCompact S := by
    have hcl : IsClosed S := hK_comp.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : S ⊆ Prod.snd '' K := fun y hy => ⟨(probToVec3 P, y), hy, rfl⟩
    exact (hK_comp.image continuous_snd).of_isClosed_subset hcl hsub
  have hM_mem : (probToVec3 P, M) ∈ K := hS_comp.sSup_mem hS_ne
  refine ⟨hM_mem, ?_⟩
  -- `probToVec3 P` is in the interior of `simplex3`: pick radius `r > 0`
  let r : ℝ := min (min (P.pmf (false, false)) (P.pmf (false, true)))
    (min (P.pmf (true, false)) (P.pmf (true, true))) / 4
  have hr : 0 < r := by
    dsimp only [r]
    have := hP (false, false); have := hP (false, true)
    have := hP (true, false); have := hP (true, true)
    positivity
  have hball : ∀ i : Fin 3, ∀ s : ℝ, |s| ≤ r →
      (probToVec3 P + s • Pi.single i (1 : ℝ)) ∈ simplex3 := by
    intro i s hs
    have h0 := hP (false, false); have h1 := hP (false, true)
    have h2 := hP (true, false); have h3 := hP (true, true)
    have hr0 : r ≤ P.pmf (false, false) / 4 := by
      dsimp only [r]; exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hr1 : r ≤ P.pmf (false, true) / 4 := by
      dsimp only [r]; exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have hr2 : r ≤ P.pmf (true, false) / 4 := by
      dsimp only [r]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hr3 : r ≤ P.pmf (true, true) / 4 := by
      dsimp only [r]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hs_lo : -r ≤ s := neg_le_of_abs_le hs
    have hs_hi : s ≤ r := le_of_abs_le hs
    have hsumP := P.sum_one
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsumP
    fin_cases i <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [probToVec3, Pi.single_apply] <;>
      linarith
  -- Uniform bound `B` on `|f x|` over `simplex3`
  obtain ⟨x_min, _, hmin⟩ := isCompact_simplex3.exists_isMinOn
    ⟨probToVec3 P, probToVec3_mem_simplex3 P⟩ hf.continuousOn
  let B : ℝ := |M| + |f x_min| + 1
  -- For each `n : ℕ`, separate `(probToVec3 P, M + 1/(n+1))` from `K`
  have hsep : ∀ n : ℕ, ∃ c : Fin 3 → ℝ,
      (∀ i : Fin 3, |c i| ≤ (B + 1) / r) ∧
      ∀ z ∈ K, z.2 + ∑ i : Fin 3, c i * z.1 i ≤ M + 1 / ((n : ℝ) + 1) +
        ∑ i : Fin 3, c i * probToVec3 P i := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hnot : (probToVec3 P, M + ε) ∉ K := by
      intro hmem
      have hle : M + ε ≤ M := le_csSup hS_comp.bddAbove hmem
      linarith
    obtain ⟨L, u, hLu, hLpt⟩ := geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hnot
    -- Decompose `L (x, y) = ∑ i, a_i * x i + μ * y`
    let μ : ℝ := L (0, 1)
    let a : Fin 3 → ℝ := fun i => L (Pi.single i 1, 0)
    have hL_eq : ∀ z : (Fin 3 → ℝ) × ℝ, L z = (∑ i : Fin 3, a i * z.1 i) + μ * z.2 := by
      intro ⟨x, y⟩
      have hx : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℝ) := by
        funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
      have hz : (x, y) = (∑ i : Fin 3, x i • (Pi.single i (1 : ℝ), (0 : ℝ))) + y • ((0 : Fin 3 → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · rw [Prod.fst_add, Prod.fst_sum]; simp [← hx]
        · rw [Prod.snd_add, Prod.snd_sum]; simp
      conv_lhs => rw [hz]
      rw [map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, a, μ]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · exact mul_comm _ _
    have hμ_pos : 0 < μ := by
      have h1 := hLu _ hM_mem
      have h2 := hLpt
      rw [hL_eq] at h1 h2
      have hlt : μ * M < μ * (M + ε) := by linarith
      nlinarith
    let c : Fin 3 → ℝ := fun i => a i / μ
    have hbound : ∀ z ∈ K, z.2 + ∑ i : Fin 3, c i * z.1 i ≤ M + ε +
        ∑ i : Fin 3, c i * probToVec3 P i := by
      intro z hz
      have h1 := hLu z hz
      have h2 := hLpt
      rw [hL_eq] at h1 h2
      have hlt : (∑ i : Fin 3, a i * z.1 i) + μ * z.2 <
          (∑ i : Fin 3, a i * probToVec3 P i) + μ * (M + ε) := lt_trans h1 h2
      have hdiv := div_lt_div_of_pos_right hlt hμ_pos
      have hsum_div : ∀ x : Fin 3 → ℝ, (∑ i : Fin 3, a i * x i) / μ = ∑ i : Fin 3, c i * x i := fun x => by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [c]; ring
      rw [add_div, add_div, mul_div_cancel_left₀ _ hμ_pos.ne', mul_div_cancel_left₀ _ hμ_pos.ne',
        hsum_div, hsum_div] at hdiv
      linarith
    refine ⟨c, ?_, hbound⟩
    intro i
    rw [abs_le]
    have hε1 : ε ≤ 1 := by
      dsimp only [ε]; rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
    constructor
    · -- Test with `x = probToVec3 P - r • e_i`
      have hxm := hball i (-r) (by rw [abs_neg, abs_of_pos hr])
      have hzK : (probToVec3 P + (-r) • Pi.single i (1 : ℝ),
          f (probToVec3 P + (-r) • Pi.single i (1 : ℝ))) ∈ K :=
        subset_convexHull ℝ G ⟨_, hxm, rfl⟩
      have hb := hbound _ hzK
      have hsum_diff : ∑ j : Fin 3, c j * ((probToVec3 P + (-r) • Pi.single i (1 : ℝ)) : Fin 3 → ℝ) j -
          ∑ j : Fin 3, c j * probToVec3 P j = -r * c i := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_apply]; ring
        · intro j _ hj; simp [Pi.single_apply, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hf_ge : f x_min ≤ f (probToVec3 P + (-r) • Pi.single i (1 : ℝ)) := isMinOn_iff.mp hmin _ hxm
      have : -r * c i ≤ B + 1 := by
        have hMabs : M ≤ |M| := le_abs_self M
        have hfabs : -f x_min ≤ |f x_min| := neg_le_abs (f x_min)
        dsimp only [B]; linarith
      rw [neg_le, le_div_iff₀ hr]; linarith
    · -- Test with `x = probToVec3 P + r • e_i`
      have hxm := hball i r (by rw [abs_of_pos hr])
      have hzK : (probToVec3 P + r • Pi.single i (1 : ℝ),
          f (probToVec3 P + r • Pi.single i (1 : ℝ))) ∈ K :=
        subset_convexHull ℝ G ⟨_, hxm, rfl⟩
      have hb := hbound _ hzK
      have hsum_diff : ∑ j : Fin 3, c j * ((probToVec3 P + r • Pi.single i (1 : ℝ)) : Fin 3 → ℝ) j -
          ∑ j : Fin 3, c j * probToVec3 P j = r * c i := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_apply]; ring
        · intro j _ hj; simp [Pi.single_apply, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hf_ge : f x_min ≤ f (probToVec3 P + r • Pi.single i (1 : ℝ)) := isMinOn_iff.mp hmin _ hxm
      have : r * c i ≤ B + 1 := by
        have hMabs : M ≤ |M| := le_abs_self M
        have hfabs : -f x_min ≤ |f x_min| := neg_le_abs (f x_min)
        dsimp only [B]; linarith
      rw [le_div_iff₀ hr]; linarith
  -- Extract convergent subsequence in the compact box `closedBall 0 ((B + 1) / r)`
  choose cseq hc_bd hc_ineq using hsep
  have hbox : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) ((B + 1) / r)) :=
    isCompact_closedBall _ _
  have hmem_box : ∀ n, cseq n ∈ Metric.closedBall (0 : Fin 3 → ℝ) ((B + 1) / r) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (B + 1) / r)]
    intro i; exact hc_bd n i
  obtain ⟨c, _, φ, hφ_mono, hφ_lim⟩ := hbox.tendsto_subseq hmem_box
  refine ⟨c, fun z hz => ?_⟩
  have htend_lhs : Filter.Tendsto (fun k => z.2 + ∑ i : Fin 3, cseq (φ k) i * z.1 i)
      Filter.atTop (nhds (z.2 + ∑ i : Fin 3, c i * z.1 i)) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_real Finset.univ _ _ fun i _ => ?_)
    exact ((continuous_apply i).tendsto c |>.comp hφ_lim).mul tendsto_const_nhds
  have htend_eps : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_mono.tendsto_atTop
  have htend_rhs : Filter.Tendsto (fun k => M + 1 / ((φ k : ℝ) + 1) +
        ∑ i : Fin 3, cseq (φ k) i * probToVec3 P i)
      Filter.atTop (nhds (M + ∑ i : Fin 3, c i * probToVec3 P i)) := by
    have hM0 : M + 0 + ∑ i : Fin 3, c i * probToVec3 P i = M + ∑ i : Fin 3, c i * probToVec3 P i := by ring
    rw [← hM0]
    refine (tendsto_const_nhds.add htend_eps).add (tendsto_finset_sum_real Finset.univ _ _ fun i _ => ?_)
    exact ((continuous_apply i).tendsto c |>.comp hφ_lim).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.Eventually.of_forall fun k => hc_ineq (φ k) z hz)

/-- **Core reduction (Steps 1–3 of Theorem 1)**: For full-support `P` and strictly positive
weights `α, β, γ > 0`, EVERY minimizer `u* ∈ U_all P` of `α u.1 + β u.2.1 + γ u.2.2` over
`U_all P` lies in `U_bin P`! -/
lemma linear_minimizer_in_U_bin
    (P : ProbDist (Bool × Bool)) (hP : ∀ x, 0 < P.pmf x)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {uStar : ℝ × ℝ × ℝ} (huStar : uStar ∈ U_all P)
    (hmin : ∀ u ∈ U_all P, α * uStar.1 + β * uStar.2.1 + γ * uStar.2.2 ≤
      α * u.1 + β * u.2.1 + γ * u.2.2) :
    uStar ∈ U_bin P := by
  have hS : 0 < α + β + γ := by linarith
  set θ := (β + γ) / (α + β + γ)
  set φ := (α + γ) / (α + β + γ)
  have hθ0 : 0 < θ := div_pos (by linarith) hS
  have hθ1 : θ < 1 := by rw [div_lt_one hS]; linarith
  have hφ0 : 0 < φ := div_pos (by linarith) hS
  have hφ1 : φ < 1 := by rw [div_lt_one hS]; linarith
  have hθφ : 1 < θ + φ := by
    dsimp only [θ, φ]; rw [← add_div, one_lt_div hS]; linarith
  -- Define `f(x) := -(α atomNegH_AD_nat x + β atomNegH_DA_nat x + γ atomI_AD_nat x) / (α + β + γ)`
  let f : (Fin 3 → ℝ) → ℝ := fun x =>
    -(α * atomNegH_AD_nat x + β * atomNegH_DA_nat x + γ * atomI_AD_nat x) / (α + β + γ)
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (((continuous_const.mul continuous_atomNegH_AD_nat).add
      (continuous_const.mul continuous_atomNegH_DA_nat)).add
      (continuous_const.mul continuous_atomI_AD_nat)).neg.div_const _
  -- Check that for any `p : ProbDist (Bool × Bool)`, `f (probToVec3 p) = H_nat(p) - θ H_nat(p.fst) - φ H_nat(p.snd)`!
  have hf_prob : ∀ p : ProbDist (Bool × Bool),
      f (probToVec3 p) = shannonEntropyNat p - θ * shannonEntropyNat p.fst - φ * shannonEntropyNat p.snd := by
    intro p
    dsimp only [f, θ, φ, atomNegH_AD_nat, atomNegH_DA_nat, atomI_AD_nat]
    rw [entropy_nat_prob_eq, entropy_nat_fst_eq, entropy_nat_snd_eq]
    field_simp [hS.ne']; ring
  -- Apply `exists_supporting_hyperplane_simplex3` to `f`
  obtain ⟨hM_mem, c, hc⟩ := exists_supporting_hyperplane_simplex3 P hP f hf_cont
  let G : Set ((Fin 3 → ℝ) × ℝ) := (fun x => (x, f x)) '' simplex3
  let K : Set ((Fin 3 → ℝ) × ℝ) := convexHull ℝ G
  let M : ℝ := sSup { y : ℝ | (probToVec3 P, y) ∈ K }
  -- Unpack a finite witness `J : ProbDist (Bool × Bool × Fin k)` for `uStar ∈ U_all P`
  rcases huStar with ⟨k, J, hmarg, htrip⟩
  -- Compute `∑ q, w_q * f(p_q)` and show it equals `M`!
  have hsum_f_eq_M : ∑ q : Fin k, qWeight J q * f (probToVec3 (condADGivenQ J q)) = M := by
    -- First, `(probToVec3 P, ∑ w_q f(p_q)) ∈ K`, so `≤ M`:
    have hmemK : (probToVec3 P, ∑ q : Fin k, qWeight J q * f (probToVec3 (condADGivenQ J q))) ∈ K := by
      have hconv := (convex_convexHull ℝ G).sum_mem (t := Finset.univ)
        (w := qWeight J)
        (z := fun q => (probToVec3 (condADGivenQ J q), f (probToVec3 (condADGivenQ J q))))
        (fun q _ => qWeight_nonneg J q) (sum_qWeight_clean J)
        (fun q _ => subset_convexHull ℝ G ⟨_, probToVec3_mem_simplex3 _, rfl⟩)
      have heq : ∑ q : Fin k, qWeight J q •
            (probToVec3 (condADGivenQ J q), f (probToVec3 (condADGivenQ J q))) =
          (probToVec3 P, ∑ q : Fin k, qWeight J q * f (probToVec3 (condADGivenQ J q))) := by
        apply Prod.ext
        · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; rw [sum_qWeight_mul_probToVec3, hmarg]
        · rw [Prod.snd_sum]; simp [smul_eq_mul]
      rwa [heq] at hconv
    have hleM : ∑ q : Fin k, qWeight J q * f (probToVec3 (condADGivenQ J q)) ≤ M := by
      have hS_comp : IsCompact { y : ℝ | (probToVec3 P, y) ∈ K } := by
        have hK_comp : IsCompact K :=
          isCompact_convexHull_finDim (isCompact_simplex3.image (continuous_id.prodMk hf_cont))
        have hcl : IsClosed { y : ℝ | (probToVec3 P, y) ∈ K } :=
          hK_comp.isClosed.preimage (continuous_const.prodMk continuous_id)
        exact (hK_comp.image continuous_snd).of_isClosed_subset hcl
          (fun y hy => ⟨(probToVec3 P, y), hy, rfl⟩)
      exact le_csSup hS_comp.bddAbove hmemK
    -- Second, `(probToVec3 P, M) ∈ K` gives a finite mixture with `u' ∈ U_all P`, so `hmin` gives `M ≤ ∑ w_q f(p_q)`!
    have hgeM : M ≤ ∑ q : Fin k, qWeight J q * f (probToVec3 (condADGivenQ J q)) := by
      -- Unpack `(probToVec3 P, M) ∈ convexHull ℝ G`
      have hM_mem' : (probToVec3 P, M) ∈ convexHull ℝ G := hM_mem
      rw [convexHull_eq] at hM_mem'
      rcases hM_mem' with ⟨ι, s, w, z, hw0, hw1, hz, hsum⟩
      -- Map each `z a = (x_a, f x_a)` to `(x_a, atomVec x_a) ∈ atomGraph`
      have hv_mem : (probToVec3 P, s.centerMass w (fun a => atomVec (z a).1)) ∈ convexHull ℝ atomGraph := by
        have hconv := (convex_convexHull ℝ atomGraph).centerMass_mem (t := s) (w := w)
          (z := fun a => ((z a).1, atomVec (z a).1))
          hw0 (by linarith) (fun a ha => by
            rcases hz a ha with ⟨x, hx, hzx⟩
            rw [← hzx]; exact subset_convexHull ℝ atomGraph ⟨x, hx, rfl⟩)
        have hfst : s.centerMass w (fun a => (z a).1) = probToVec3 P := by
          have := congrArg Prod.fst hsum
          simpa [s.centerMass_eq_of_sum_1 _ hw1, Prod.fst_sum] using this
        have heq : s.centerMass w (fun a => ((z a).1, atomVec (z a).1)) =
            (probToVec3 P, s.centerMass w (fun a => atomVec (z a).1)) := by
          apply Prod.ext
          · rw [← hfst]; simp [s.centerMass_eq_of_sum_1 _ hw1, Prod.fst_sum]
          · simp [s.centerMass_eq_of_sum_1 _ hw1, Prod.snd_sum]
        rwa [heq] at hconv
      let v' := s.centerMass w (fun a => atomVec (z a).1)
      let u' := atomToTension P v'
      have hu'_mem : u' ∈ U_all P := (mem_U_all_iff_convexHull P u').mpr ⟨v', hv_mem, rfl⟩
      have hle_u := hmin u' hu'_mem
      -- Relate `α u.1 + β u.2.1 + γ u.2.2` to `f`!
      have hM_eq : M = -(α * v'.1 + β * v'.2.1 + γ * v'.2.2) / (α + β + γ) := by
        have hsnd := congrArg Prod.snd hsum
        rw [s.centerMass_eq_of_sum_1 _ hw1, Prod.snd_sum] at hsnd
        simp only [Prod.smul_snd, smul_eq_mul] at hsnd
        have hza : ∀ a ∈ s, (z a).2 = f (z a).1 := fun a ha => by
          rcases hz a ha with ⟨x, _, hzx⟩; rw [← hzx]
        rw [← hsnd]
        have hv'1 : v'.1 = ∑ a ∈ s, w a * atomNegH_AD_nat (z a).1 := by
          dsimp only [v']; rw [s.centerMass_eq_of_sum_1 _ hw1, Prod.fst_sum]
          simp [atomVec]
        have hv'2 : v'.2.1 = ∑ a ∈ s, w a * atomNegH_DA_nat (z a).1 := by
          dsimp only [v']; rw [s.centerMass_eq_of_sum_1 _ hw1, Prod.snd_sum, Prod.fst_sum]
          simp [atomVec]
        have hv'3 : v'.2.2 = ∑ a ∈ s, w a * atomI_AD_nat (z a).1 := by
          dsimp only [v']; rw [s.centerMass_eq_of_sum_1 _ hw1, Prod.snd_sum, Prod.snd_sum]
          simp [atomVec]
        rw [hv'1, hv'2, hv'3]
        calc ∑ a ∈ s, w a * (z a).2
            = ∑ a ∈ s, w a * f (z a).1 := Finset.sum_congr rfl fun a ha => by rw [hza a ha]
          _ = -(α * (∑ a ∈ s, w a * atomNegH_AD_nat (z a).1) +
                β * (∑ a ∈ s, w a * atomNegH_DA_nat (z a).1) +
                γ * (∑ a ∈ s, w a * atomI_AD_nat (z a).1)) / (α + β + γ) := by
              dsimp only [f]
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
                Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => by ring
      -- Similarly for `uStar`:
      obtain ⟨h1, h2, h3⟩ := tensionTriple_eq_mixture J
      rw [hmarg] at h1 h2
      rw [htrip] at h1 h2 h3
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [h1, h2, h3] at hle_u
      dsimp only [u', atomToTension] at hle_u
      have hlin_v : α * (∑ q : Fin k, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q))) +
          β * (∑ q : Fin k, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q))) +
          γ * (∑ q : Fin k, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q))) ≤
          α * v'.1 + β * v'.2.1 + γ * v'.2.2 := by
        have hmul := mul_le_mul_of_nonneg_right hle_u hl2.le
        have hL : (α * ((shannonEntropyNat P - shannonEntropyNat P.snd +
              ∑ q : Fin k, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q))) / Real.log 2) +
            β * ((shannonEntropyNat P - shannonEntropyNat P.fst +
              ∑ q : Fin k, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q))) / Real.log 2) +
            γ * ((∑ q : Fin k, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q))) / Real.log 2)) *
            Real.log 2 =
            α * (shannonEntropyNat P - shannonEntropyNat P.snd) + β * (shannonEntropyNat P - shannonEntropyNat P.fst) +
            (α * (∑ q : Fin k, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q))) +
             β * (∑ q : Fin k, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q))) +
             γ * (∑ q : Fin k, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q)))) := by
          field_simp [hl2.ne']; ring
        have hR : (α * ((shannonEntropyNat P - shannonEntropyNat P.snd + v'.1) / Real.log 2) +
            β * ((shannonEntropyNat P - shannonEntropyNat P.fst + v'.2.1) / Real.log 2) +
            γ * (v'.2.2 / Real.log 2)) * Real.log 2 =
            α * (shannonEntropyNat P - shannonEntropyNat P.snd) + β * (shannonEntropyNat P - shannonEntropyNat P.fst) +
            (α * v'.1 + β * v'.2.1 + γ * v'.2.2) := by
          field_simp [hl2.ne']; ring
        linarith
      rw [hM_eq]
      have hsum_f_rew : ∑ q : Fin k, qWeight J q * f (probToVec3 (condADGivenQ J q)) =
          -(α * (∑ q : Fin k, qWeight J q * atomNegH_AD_nat (probToVec3 (condADGivenQ J q))) +
            β * (∑ q : Fin k, qWeight J q * atomNegH_DA_nat (probToVec3 (condADGivenQ J q))) +
            γ * (∑ q : Fin k, qWeight J q * atomI_AD_nat (probToVec3 (condADGivenQ J q)))) / (α + β + γ) := by
        dsimp only [f]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsum_f_rew]
      exact div_le_div_of_nonneg_right (neg_le_neg hlin_v) hS.le
    exact le_antisymm hleM hgeM
  -- Now define `C : Bool × Bool → ℝ` by `C(0,0) = exp(c 0)`, `C(0,1) = exp(c 1)`, `C(1,0) = exp(c 2)`, `C(1,1) = 1`.
  let C : Bool × Bool → ℝ := fun ab => match ab with
    | (false, false) => Real.exp (c 0)
    | (false, true)  => Real.exp (c 1)
    | (true, false)  => Real.exp (c 2)
    | (true, true)   => 1
  have hC_pos : ∀ ab, 0 < C ab := fun ⟨a, b⟩ => by
    cases a <;> cases b <;> dsimp only [C] <;> positivity
  have hJ_eq : ∀ p : ProbDist (Bool × Bool),
      J_nat θ φ C p = f (probToVec3 p) + ∑ i : Fin 3, c i * probToVec3 p i := by
    intro p
    unfold J_nat
    rw [hf_prob p]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, C, probToVec3,
      Real.log_exp, Real.log_one, mul_zero, add_zero]
    ring
  -- Every `p : ProbDist (Bool × Bool)` has `J_nat θ φ C p ≤ M + ∑ c_i P_i`
  let M_lin : ℝ := M + ∑ i : Fin 3, c i * probToVec3 P i
  have hJ_le : ∀ p : ProbDist (Bool × Bool), J_nat θ φ C p ≤ M_lin := by
    intro p
    rw [hJ_eq p]
    exact hc (probToVec3 p, f (probToVec3 p))
      (subset_convexHull ℝ G ⟨probToVec3 p, probToVec3_mem_simplex3 p, rfl⟩)
  -- And `∑ q, w_q * J_nat θ φ C (condADGivenQ J q) = M_lin`!
  have hsum_J : ∑ q : Fin k, qWeight J q * J_nat θ φ C (condADGivenQ J q) = M_lin := by
    simp_rw [hJ_eq, mul_add, Finset.sum_add_distrib, hsum_f_eq_M]
    congr 1
    have hPvec := sum_qWeight_mul_probToVec3 J
    rw [hmarg] at hPvec
    have hcoord : ∀ i : Fin 3, ∑ q : Fin k, qWeight J q * probToVec3 (condADGivenQ J q) i =
        probToVec3 P i := fun i => by
      have := congrFun hPvec i
      rw [Finset.sum_apply] at this
      simpa [Pi.smul_apply, smul_eq_mul] using this
    calc ∑ q : Fin k, qWeight J q * ∑ i : Fin 3, c i * probToVec3 (condADGivenQ J q) i
        = ∑ q : Fin k, ∑ i : Fin 3, c i * (qWeight J q * probToVec3 (condADGivenQ J q) i) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin 3, c i * ∑ q : Fin k, qWeight J q * probToVec3 (condADGivenQ J q) i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ i : Fin 3, c i * probToVec3 P i := by simp_rw [hcoord]
  -- Therefore EVERY `q` with `qWeight J q > 0` globally maximizes `J_nat θ φ C`!
  have hmax_of_pos : ∀ q : Fin k, 0 < qWeight J q →
      ∀ p : ProbDist (Bool × Bool), J_nat θ φ C p ≤ J_nat θ φ C (condADGivenQ J q) := by
    intro q hq p
    have hdiff_sum : ∑ q' : Fin k, qWeight J q' * (M_lin - J_nat θ φ C (condADGivenQ J q')) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_qWeight_clean J, one_mul, hsum_J, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ =>
      mul_nonneg (qWeight_nonneg J q') (sub_nonneg.mpr (hJ_le _)))).mp hdiff_sum q (Finset.mem_univ q)
    rcases mul_eq_zero.mp hterm_zero with h0 | h0
    · exact absurd h0 hq.ne'
    · have heq : J_nat θ φ C (condADGivenQ J q) = M_lin := by linarith
      rw [heq]; exact hJ_le p
  -- By `J_nat_at_most_two_global_maximizers`, the set of positive-weight conditional laws has at most 2 elements!
  have hat_most_two : ∀ q₁ q₂ q₃ : Fin k,
      0 < qWeight J q₁ → 0 < qWeight J q₂ → 0 < qWeight J q₃ →
      condADGivenQ J q₁ = condADGivenQ J q₂ ∨
      condADGivenQ J q₁ = condADGivenQ J q₃ ∨
      condADGivenQ J q₂ = condADGivenQ J q₃ := fun q₁ q₂ q₃ h1 h2 h3 =>
    J_nat_at_most_two_global_maximizers hθ0 hθ1 hφ0 hφ1 hC_pos _ _ _
      (hmax_of_pos q₁ h1) (hmax_of_pos q₂ h2) (hmax_of_pos q₃ h3)
  -- Pick a `q₀` with `qWeight J q₀ > 0` (exists since `∑ qWeight = 1`).
  have hex0 : ∃ q₀ : Fin k, 0 < qWeight J q₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ q : Fin k, qWeight J q = 0 :=
      Finset.sum_eq_zero fun q _ => le_antisymm (hall q) (qWeight_nonneg J q)
    linarith [sum_qWeight_clean J]
  obtain ⟨q₀, hq₀⟩ := hex0
  -- Partition `Fin k` into `A := { q | condADGivenQ J q = condADGivenQ J q₀ }` and `Aᶜ`, and merge!
  let p₀ := condADGivenQ J q₀
  let φ_bin : Fin k → Bool := fun q => decide (condADGivenQ J q ≠ p₀)
  let J_bin : ProbDist (Bool × Bool × Bool) := J.map (fun t => (t.1, t.2.1, φ_bin t.2.2))
  refine ⟨J_bin, ?_, ?_⟩
  · -- Marginal of `J_bin` is `P`
    rw [← hmarg]
    apply probDist_ext; intro ⟨a, b⟩
    unfold tensionMarginal J_bin ProbDist.map
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    trans (∑ q_b : Bool, ∑ q : Fin k, if q_b = φ_bin q then if (a', b') = (a, b) then J.pmf (a', b', q) else 0 else 0)
    · refine Finset.sum_congr rfl fun q_b _ => ?_
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b']
        · simp only [Prod.mk.injEq, and_true, true_and]
          split_ifs with hab
          · refine Finset.sum_congr rfl fun q _ => ?_; simp [eq_comm]
          · simp
        · intro b'' _ hb''; exact Finset.sum_eq_zero fun q _ => by simp [hb'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a'' _ ha''
        exact Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun q _ => by simp [ha'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single (φ_bin q)]
      · simp
      · intro q_b _ hqb; simp [hqb]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- `tensionTriple J_bin = uStar` because every positive-weight `q` with `φ_bin q = false` has
    -- `condADGivenQ J q = p₀`, and all positive-weight `q` with `φ_bin q = true` share a single `p₁`!
    have hbin_wt : ∀ b : Bool, qWeight J_bin b = ∑ q ∈ Finset.univ.filter (fun q => φ_bin q = b), qWeight J q := by
      intro b
      simp only [qWeight, J_bin, ProbDist.map, Fintype.sum_prod_type]
      have hterm : ∀ a d : Bool,
          (∑ a' : Bool, ∑ d' : Bool, ∑ q : Fin k,
            if (a', d', φ_bin q) = (a, d, b) then J.pmf (a', d', q) else 0) =
          ∑ q ∈ Finset.univ.filter (fun q => φ_bin q = b), J.pmf (a, d, q) := by
        intro a d
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single d]
          · simp [Finset.sum_filter]
          · intro d' _ hd'; exact Finset.sum_eq_zero fun q _ => by simp [hd']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      trans (∑ a : Bool, ∑ d : Bool, ∑ q ∈ Finset.univ.filter (fun q => φ_bin q = b), J.pmf (a, d, q))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        convert hterm a d
      · conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    have hbin_cond_false : condADGivenQ J_bin false = p₀ := by
      have hw_pos : 0 < qWeight J_bin false := by
        rw [hbin_wt false]
        have hmem : q₀ ∈ Finset.univ.filter (fun q => φ_bin q = false) := by
          simp [φ_bin, p₀]
        calc 0 < qWeight J q₀ := hq₀
          _ ≤ _ := Finset.single_le_sum (fun q _ => qWeight_nonneg J q) hmem
      apply probDist_ext; intro x
      apply mul_left_cancel₀ hw_pos.ne'
      rw [qWeight_mul_condADGivenQ]
      rw [hbin_wt false, Finset.sum_mul]
      have hJ_bin : J_bin.pmf (x.1, x.2, false) =
          ∑ q ∈ Finset.univ.filter (fun q => φ_bin q = false), J.pmf (x.1, x.2, q) := by
        unfold J_bin ProbDist.map
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x.1]
        · rw [Finset.sum_eq_single x.2]
          · simp [Finset.sum_filter]
          · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hJ_bin]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hφq : condADGivenQ J q = p₀ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ_bin, decide_eq_false_iff_not,
          not_not] at hq
        exact hq
      rw [← hφq, qWeight_mul_condADGivenQ]
    have hbin_cond_true : ∀ q : Fin k, φ_bin q = true → 0 < qWeight J q →
        condADGivenQ J_bin true = condADGivenQ J q := by
      intro q₁ hφ₁ hq₁
      have hw_pos : 0 < qWeight J_bin true := by
        rw [hbin_wt true]
        have hmem : q₁ ∈ Finset.univ.filter (fun q => φ_bin q = true) := by simp [hφ₁]
        calc 0 < qWeight J q₁ := hq₁
          _ ≤ _ := Finset.single_le_sum (fun q _ => qWeight_nonneg J q) hmem
      apply probDist_ext; intro x
      apply mul_left_cancel₀ hw_pos.ne'
      rw [qWeight_mul_condADGivenQ, hbin_wt true, Finset.sum_mul]
      have hJ_bin : J_bin.pmf (x.1, x.2, true) =
          ∑ q ∈ Finset.univ.filter (fun q => φ_bin q = true), J.pmf (x.1, x.2, q) := by
        unfold J_bin ProbDist.map
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x.1]
        · rw [Finset.sum_eq_single x.2]
          · simp [Finset.sum_filter]
          · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hJ_bin]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hqw : qWeight J q = 0
      · rw [hqw, zero_mul]
        have h0 := qWeight_mul_condADGivenQ J q x
        rw [hqw, zero_mul] at h0; exact h0.symm
      · have hqpos : 0 < qWeight J q := lt_of_le_of_ne (qWeight_nonneg J q) (Ne.symm hqw)
        have hne0_1 : condADGivenQ J q₁ ≠ p₀ := by
          simpa [φ_bin] using hφ₁
        have hne0_q : condADGivenQ J q ≠ p₀ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ_bin, decide_eq_true_eq] at hq
          exact hq
        have heq_q : condADGivenQ J q = condADGivenQ J q₁ := by
          rcases hat_most_two q₀ q₁ q hq₀ hq₁ hqpos with h | h | h
          · exact absurd h.symm hne0_1
          · exact absurd h.symm hne0_q
          · exact h.symm
        rw [← heq_q, qWeight_mul_condADGivenQ]
    -- Now compare `tensionTriple J_bin` and `tensionTriple J = uStar` via `tensionTriple_eq_mixture`!
    have hsum_eq : ∀ g : (Fin 3 → ℝ) → ℝ,
        ∑ b : Bool, qWeight J_bin b * g (probToVec3 (condADGivenQ J_bin b)) =
        ∑ q : Fin k, qWeight J q * g (probToVec3 (condADGivenQ J q)) := by
      intro g
      rw [Fintype.sum_bool, hbin_wt false, hbin_wt true, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin k => φ_bin q = true)]
      have hnot_true : Finset.univ.filter (fun q : Fin k => ¬φ_bin q = true) =
          Finset.univ.filter (fun q : Fin k => φ_bin q = false) := by
        ext q; simp [Bool.not_eq_true]
      rw [hnot_true]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun q hq => ?_
        by_cases hqw : qWeight J q = 0
        · simp [hqw]
        · have hqp : 0 < qWeight J q := lt_of_le_of_ne (qWeight_nonneg J q) (Ne.symm hqw)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rw [hbin_cond_true q hq hqp]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ_bin, decide_eq_false_iff_not,
          not_not] at hq
        rw [hbin_cond_false, hq]
    have hmarg_bin : tensionMarginal J_bin = P := by
      rw [← hmarg]
      apply probDist_ext; intro ⟨a, b⟩
      unfold tensionMarginal J_bin ProbDist.map
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      trans (∑ q_b : Bool, ∑ q : Fin k, if q_b = φ_bin q then if (a', b') = (a, b) then J.pmf (a', b', q) else 0 else 0)
      · refine Finset.sum_congr rfl fun q_b _ => ?_
        rw [Finset.sum_eq_single a']
        · rw [Finset.sum_eq_single b']
          · simp only [Prod.mk.injEq, and_true, true_and]
            split_ifs with hab
            · refine Finset.sum_congr rfl fun q _ => ?_; simp [eq_comm]
            · simp
          · intro b'' _ hb''; exact Finset.sum_eq_zero fun q _ => by simp [hb'']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a'' _ ha''
          exact Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun q _ => by simp [ha'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (φ_bin q)]
        · simp
        · intro q_b _ hqb; simp [hqb]
        · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨hb1, hb2, hb3⟩ := tensionTriple_eq_mixture J_bin
    obtain ⟨hj1, hj2, hj3⟩ := tensionTriple_eq_mixture J
    rw [hmarg_bin] at hb1 hb2
    rw [hmarg] at hj1 hj2
    rw [htrip] at hj1 hj2 hj3
    rw [hsum_eq atomNegH_AD_nat] at hb1
    rw [hsum_eq atomNegH_DA_nat] at hb2
    rw [hsum_eq atomI_AD_nat] at hb3
    exact Prod.ext (hb1.trans hj1.symm) (Prod.ext (hb2.trans hj2.symm) (hb3.trans hj3.symm))

/-! ### Section 4: Step 4 — Exponential-Sum Scalarization, Boundary Priors, and Theorem 1 -/

/-- Simultaneous binary domination for a full-support binary pair `P`. -/
lemma full_support_binary_domination
    (P : ProbDist (Bool × Bool)) (hP : ∀ x, 0 < P.pmf x)
    {v : ℝ × ℝ × ℝ} (hv : v ∈ U_all P) :
    ∃ u ∈ U_bin P, u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2 := by
  -- For each `n : ℕ`, minimize `Ψ_n(u) = ∑ exp((n+1) (u_r - v_r))` over compact convex `U_all P`
  have hseq : ∀ n : ℕ, ∃ u ∈ U_bin P,
      u.1 ≤ v.1 + Real.log 3 / ((n : ℝ) + 1) ∧
      u.2.1 ≤ v.2.1 + Real.log 3 / ((n : ℝ) + 1) ∧
      u.2.2 ≤ v.2.2 + Real.log 3 / ((n : ℝ) + 1) := by
    intro n
    set N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by positivity
    let Ψ : ℝ × ℝ × ℝ → ℝ := fun u =>
      Real.exp (N * (u.1 - v.1)) + Real.exp (N * (u.2.1 - v.2.1)) + Real.exp (N * (u.2.2 - v.2.2))
    have hΨ_cont : Continuous Ψ := by unfold Ψ; fun_prop
    obtain ⟨uN, huN_mem, huN_min⟩ := (isCompact_U_all P).exists_isMinOn ⟨v, hv⟩ hΨ_cont.continuousOn
    -- First-order optimality on convex `U_all P`:
    set α := N * Real.exp (N * (uN.1 - v.1))
    set β := N * Real.exp (N * (uN.2.1 - v.2.1))
    set γ := N * Real.exp (N * (uN.2.2 - v.2.2))
    have hα : 0 < α := mul_pos hN (Real.exp_pos _)
    have hβ : 0 < β := mul_pos hN (Real.exp_pos _)
    have hγ : 0 < γ := mul_pos hN (Real.exp_pos _)
    have hlin_min : ∀ u ∈ U_all P,
        α * uN.1 + β * uN.2.1 + γ * uN.2.2 ≤ α * u.1 + β * u.2.1 + γ * u.2.2 := by
      intro u hu
      let φ : ℝ → ℝ := fun t => Ψ ((1 - t) • uN + t • u)
      have hφ_ge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (φ t - φ 0) / t := by
        intro t ht
        have hmem : (1 - t) • uN + t • u ∈ U_all P :=
          convex_U_all P huN_mem hu (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        have hle : Ψ uN ≤ Ψ ((1 - t) • uN + t • u) := isMinOn_iff.mp huN_min _ hmem
        have hφ0 : φ 0 = Ψ uN := by simp [φ]
        rw [hφ0]
        exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
      have hφ_deriv : HasDerivAt φ
          (α * (u.1 - uN.1) + β * (u.2.1 - uN.2.1) + γ * (u.2.2 - uN.2.2)) 0 := by
        have hd1 : HasDerivAt (fun t : ℝ => Real.exp (N * (((1 - t) * uN.1 + t * u.1) - v.1)))
            (α * (u.1 - uN.1)) 0 := by
          have hl : HasDerivAt (fun t : ℝ => N * (((1 - t) * uN.1 + t * u.1) - v.1))
              (N * (u.1 - uN.1)) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => (1 - t) * uN.1 + t * u.1 - v.1) (u.1 - uN.1) 0 := by
              have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const uN.1
              have h2 := (hasDerivAt_id (0 : ℝ)).mul_const u.1
              exact ((h1.add h2).sub_const v.1).congr_deriv (by ring)
            exact (hlin.const_mul N)
          have he := hl.exp
          refine he.congr_deriv ?_
          dsimp only [α]; ring
        have hd2 : HasDerivAt (fun t : ℝ => Real.exp (N * (((1 - t) * uN.2.1 + t * u.2.1) - v.2.1)))
            (β * (u.2.1 - uN.2.1)) 0 := by
          have hl : HasDerivAt (fun t : ℝ => N * (((1 - t) * uN.2.1 + t * u.2.1) - v.2.1))
              (N * (u.2.1 - uN.2.1)) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => (1 - t) * uN.2.1 + t * u.2.1 - v.2.1) (u.2.1 - uN.2.1) 0 := by
              have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const uN.2.1
              have h2 := (hasDerivAt_id (0 : ℝ)).mul_const u.2.1
              exact ((h1.add h2).sub_const v.2.1).congr_deriv (by ring)
            exact (hlin.const_mul N)
          refine hl.exp.congr_deriv ?_
          dsimp only [β]; ring
        have hd3 : HasDerivAt (fun t : ℝ => Real.exp (N * (((1 - t) * uN.2.2 + t * u.2.2) - v.2.2)))
            (γ * (u.2.2 - uN.2.2)) 0 := by
          have hl : HasDerivAt (fun t : ℝ => N * (((1 - t) * uN.2.2 + t * u.2.2) - v.2.2))
              (N * (u.2.2 - uN.2.2)) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => (1 - t) * uN.2.2 + t * u.2.2 - v.2.2) (u.2.2 - uN.2.2) 0 := by
              have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const uN.2.2
              have h2 := (hasDerivAt_id (0 : ℝ)).mul_const u.2.2
              exact ((h1.add h2).sub_const v.2.2).congr_deriv (by ring)
            exact (hlin.const_mul N)
          refine hl.exp.congr_deriv ?_
          dsimp only [γ]; ring
        exact (hd1.add hd2).add hd3
      have hlim := hφ_deriv.tendsto_slope_zero_right
      have hnonneg : 0 ≤ α * (u.1 - uN.1) + β * (u.2.1 - uN.2.1) + γ * (u.2.2 - uN.2.2) := by
        apply ge_of_tendsto hlim
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        simpa [div_eq_inv_mul] using hφ_ge t ht
      linarith
    have huN_bin : uN ∈ U_bin P :=
      linear_minimizer_in_U_bin P hP hα hβ hγ huN_mem hlin_min
    have hΨ_le3 : Ψ uN ≤ 3 := by
      have hle := isMinOn_iff.mp huN_min v hv
      have hΨv : Ψ v = 3 := by simp [Ψ]; norm_num
      linarith
    refine ⟨uN, huN_bin, ?_, ?_, ?_⟩
    · have hexp : Real.exp (N * (uN.1 - v.1)) ≤ 3 := by
        dsimp only [Ψ] at hΨ_le3
        linarith [Real.exp_pos (N * (uN.2.1 - v.2.1)), Real.exp_pos (N * (uN.2.2 - v.2.2))]
      have hlog : N * (uN.1 - v.1) ≤ Real.log 3 := by
        rw [← Real.log_exp (N * (uN.1 - v.1))]
        exact Real.log_le_log (Real.exp_pos _) hexp
      rw [← sub_le_iff_le_add', le_div_iff₀ hN]; linarith
    · have hexp : Real.exp (N * (uN.2.1 - v.2.1)) ≤ 3 := by
        dsimp only [Ψ] at hΨ_le3
        linarith [Real.exp_pos (N * (uN.1 - v.1)), Real.exp_pos (N * (uN.2.2 - v.2.2))]
      have hlog : N * (uN.2.1 - v.2.1) ≤ Real.log 3 := by
        rw [← Real.log_exp (N * (uN.2.1 - v.2.1))]
        exact Real.log_le_log (Real.exp_pos _) hexp
      rw [← sub_le_iff_le_add', le_div_iff₀ hN]; linarith
    · have hexp : Real.exp (N * (uN.2.2 - v.2.2)) ≤ 3 := by
        dsimp only [Ψ] at hΨ_le3
        linarith [Real.exp_pos (N * (uN.1 - v.1)), Real.exp_pos (N * (uN.2.1 - v.2.1))]
      have hlog : N * (uN.2.2 - v.2.2) ≤ Real.log 3 := by
        rw [← Real.log_exp (N * (uN.2.2 - v.2.2))]
        exact Real.log_le_log (Real.exp_pos _) hexp
      rw [← sub_le_iff_le_add', le_div_iff₀ hN]; linarith
  choose useq hu_mem hu_le using hseq
  obtain ⟨u, hu_bin, φ, hφ_mono, hφ_lim⟩ := (isCompact_U_bin P).tendsto_subseq hu_mem
  have hlim_zero : Filter.Tendsto (fun k : ℕ => Real.log 3 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.log 3 * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (Real.log 3 * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [mul_zero, mul_one_div] at h1
    exact h1.comp hφ_mono.tendsto_atTop
  refine ⟨u, hu_bin, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto (continuous_fst.tendsto u |>.comp hφ_lim)
      (by simpa using tendsto_const_nhds.add hlim_zero)
      (Filter.Eventually.of_forall fun k => (hu_le (φ k)).1)
  · exact le_of_tendsto_of_tendsto ((continuous_fst.comp continuous_snd).tendsto u |>.comp hφ_lim)
      (by simpa using tendsto_const_nhds.add hlim_zero)
      (Filter.Eventually.of_forall fun k => (hu_le (φ k)).2.1)
  · exact le_of_tendsto_of_tendsto ((continuous_snd.comp continuous_snd).tendsto u |>.comp hφ_lim)
      (by simpa using tendsto_const_nhds.add hlim_zero)
      (Filter.Eventually.of_forall fun k => (hu_le (φ k)).2.2)

/-- Invariance of `tensionMarginal` and `tensionTriple` under relabeling the auxiliary `Q`
by an equivalence `e : Q₁ ≃ Q₂`. -/
lemma tensionMarginal_map_equiv {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (J : ProbDist (Bool × Bool × Q₁)) (e : Q₁ ≃ Q₂) :
    tensionMarginal (J.map (fun t => (t.1, t.2.1, e t.2.2))) = tensionMarginal J := by
  apply probDist_ext; intro ⟨a, b⟩
  unfold tensionMarginal ProbDist.map
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  trans (∑ q_f : Q₂, ∑ q : Q₁,
      if e q = q_f then if (a', b') = (a, b) then J.pmf (a', b', q) else 0 else 0)
  · refine Finset.sum_congr rfl fun q_f _ => ?_
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single b']
      · simp only [Prod.mk.injEq, and_true, true_and]
        split_ifs with hab
        · rfl
        · simp
      · intro b'' _ hb''; exact Finset.sum_eq_zero fun q _ => by simp [hb'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a'' _ ha''
      exact Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun q _ => by simp [ha'']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (e q)]
    · simp
    · intro q_f _ hqf; simp [Ne.symm hqf]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma tensionTriple_map_equiv {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (J : ProbDist (Bool × Bool × Q₁)) (e : Q₁ ≃ Q₂) :
    tensionTriple (J.map (fun t => (t.1, t.2.1, e t.2.2))) = tensionTriple J := by
  unfold tensionTriple
  apply Prod.ext
  · dsimp only
    rw [probDist_map_comp]
    have h1 : J.map ((fun t : Bool × Bool × Q₂ => (t.1, t.2.2, t.2.1)) ∘
        (fun t : Bool × Bool × Q₁ => (t.1, t.2.1, e t.2.2))) =
        (J.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, e t.2.1, t.2.2)) := by
      rw [probDist_map_comp]; rfl
    rw [h1, condMutualInfo_map_equiv_snd]
  · apply Prod.ext
    · dsimp only
      rw [probDist_map_comp]
      have h2 : J.map ((fun t : Bool × Bool × Q₂ => (t.2.1, t.2.2, t.1)) ∘
          (fun t : Bool × Bool × Q₁ => (t.1, t.2.1, e t.2.2))) =
          (J.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, e t.2.1, t.2.2)) := by
        rw [probDist_map_comp]; rfl
      rw [h2, condMutualInfo_map_equiv_snd]
    · exact condMutualInfo_map_equiv_thd J e

/-- **Theorem 1 (Part 1 — Simultaneous Binary Domination for Arbitrary Binary Pairs)**:
For any binary pair `(A, D) ~ P` and any finite auxiliary `Q` with joint law `J` having
marginal `P`, there exists a binary auxiliary `Q' ∈ Bool` with joint law `J'` having the same
marginal `P` such that `T(J') ≤ T(J)` coordinatewise. -/
theorem binary_tension_domination_point {Q : Type*} [Fintype Q]
    (J : ProbDist (Bool × Bool × Q)) :
    ∃ J' : ProbDist (Bool × Bool × Bool),
      tensionMarginal J' = tensionMarginal J ∧
      (tensionTriple J').1 ≤ (tensionTriple J).1 ∧
      (tensionTriple J').2.1 ≤ (tensionTriple J).2.1 ∧
      (tensionTriple J').2.2 ≤ (tensionTriple J).2.2 := by
  let P := tensionMarginal J
  -- Extract a transition kernel `K : Bool → Bool → ProbDist Q` realizing `J = P · K`
  have hsum_q : ∀ a b : Bool, ∑ q : Q, J.pmf (a, b, q) = P.pmf (a, b) := by
    intro a b
    unfold P tensionMarginal ProbDist.map
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  haveI : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := J.sum_one
    rw [Fintype.sum_eq_zero] at this
    · norm_num at this
    · intro ⟨_, _, q⟩; exact h.elim q
  let K : Bool → Bool → ProbDist Q := fun a b =>
    if h : 0 < P.pmf (a, b) then
      { pmf := fun q => J.pmf (a, b, q) / P.pmf (a, b)
        nonneg := fun q => div_nonneg (J.nonneg _) h.le
        sum_one := by rw [← Finset.sum_div, hsum_q, div_self h.ne'] }
    else
      ProbDist.uniform
  have hJK : ∀ a b q, P.pmf (a, b) * (K a b).pmf q = J.pmf (a, b, q) := by
    intro a b q; dsimp only [K]
    split_ifs with h
    · exact mul_div_cancel₀ _ h.ne'
    · have h0 : P.pmf (a, b) = 0 := le_antisymm (not_lt.mp h) (P.nonneg _)
      rw [h0, zero_mul]
      have hs := hsum_q a b; rw [h0] at hs
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => J.nonneg (a, b, q'))).mp hs q
        (Finset.mem_univ q)).symm
  -- Form full-support sequence `P_m = (1 - 1/(m+2)) P + (1/(m+2)) U`
  let Pm : ℕ → ProbDist (Bool × Bool) := fun m =>
    let ε : ℝ := 1 / ((m : ℝ) + 2)
    { pmf := fun x => (1 - ε) * P.pmf x + ε / 4
      nonneg := fun x => by
        have hε0 : 0 ≤ ε := by positivity
        have hε1 : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (P.nonneg x)) (by positivity)
      sum_one := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        have hs := P.sum_one; simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
        have hlin : (1 - ε) * (P.pmf (true, true) + P.pmf (true, false) +
            (P.pmf (false, true) + P.pmf (false, false))) + ε = 1 := by
          rw [hs]; ring
        linarith }
  have hPm_pos : ∀ m x, 0 < (Pm m).pmf x := fun m x => by
    dsimp only [Pm]
    have hε1 : 1 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h1 : 0 ≤ (1 - 1 / ((m : ℝ) + 2)) * P.pmf x := mul_nonneg (sub_nonneg.mpr hε1) (P.nonneg x)
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 2) / 4 := by positivity
    linarith
  let Jm : ℕ → ProbDist (Bool × Bool × Q) := fun m =>
    { pmf := fun t => (Pm m).pmf (t.1, t.2.1) * (K t.1 t.2.1).pmf t.2.2
      nonneg := fun t => mul_nonneg ((Pm m).nonneg _) ((K _ _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (K _ _).sum_one, mul_one]
        rw [← Fintype.sum_prod_type]; exact (Pm m).sum_one }
  have hJm_marg : ∀ m, tensionMarginal (Jm m) = Pm m := fun m => by
    apply probDist_ext; intro ⟨a, b⟩
    unfold tensionMarginal ProbDist.map Jm
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [← Finset.mul_sum, (K a b).sum_one]
      · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun q _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- For each `m`, apply `full_support_binary_domination` to `Jm m` (reindexed to `Fin (Fintype.card Q)`):
  let eQ := Fintype.equivFin Q
  have hdom_m : ∀ m : ℕ, ∃ (κ : Fin 4 → ℝ) (hκ : κ ∈ kernelCube),
      let u' := tensionTriple (jointFromBinKernel (Pm m) κ hκ)
      let u := tensionTriple (Jm m)
      u'.1 ≤ u.1 ∧ u'.2.1 ≤ u.2.1 ∧ u'.2.2 ≤ u.2.2 := by
    intro m
    let Jm_fin : ProbDist (Bool × Bool × Fin (Fintype.card Q)) :=
      (Jm m).map (fun t => (t.1, t.2.1, eQ t.2.2))
    have hmarg_fin : tensionMarginal Jm_fin = Pm m :=
      (tensionMarginal_map_equiv (Jm m) eQ).trans (hJm_marg m)
    have htrip_fin : tensionTriple Jm_fin = tensionTriple (Jm m) :=
      tensionTriple_map_equiv (Jm m) eQ
    have hv_mem : tensionTriple (Jm m) ∈ U_all (Pm m) :=
      ⟨Fintype.card Q, Jm_fin, hmarg_fin, htrip_fin⟩
    obtain ⟨u', ⟨J', hJ'_marg, rfl⟩, h1, h2, h3⟩ :=
      full_support_binary_domination (Pm m) (hPm_pos m) hv_mem
    obtain ⟨κ, hκ, hJ'_eq⟩ := exists_binKernel_of_joint (Pm m) J' hJ'_marg
    rw [← hJ'_eq] at h1 h2 h3
    exact ⟨κ, hκ, h1, h2, h3⟩
  choose κseq hκ_mem hκ_le using hdom_m
  -- Extract convergent subsequence `κseq (φ k) → κ* ∈ kernelCube`
  obtain ⟨κStar, hκStar, φ, hφ_mono, hφ_lim⟩ := isCompact_kernelCube.tendsto_subseq hκ_mem
  refine ⟨jointFromBinKernel P κStar hκStar, tensionMarginal_jointFromBinKernel P κStar hκStar, ?_⟩
  have hε_lim : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    refine h1.congr fun m => ?_
    simp [Nat.cast_add]; ring
  have hPm_lim : Filter.Tendsto (fun k => probToVec3 (Pm (φ k))) Filter.atTop (nhds (probToVec3 P)) := by
    rw [tendsto_pi_nhds]; intro i
    have hpt : ∀ x : Bool × Bool, Filter.Tendsto (fun m => (Pm m).pmf x) Filter.atTop (nhds (P.pmf x)) := fun x => by
      dsimp only [Pm]
      have hlim : Filter.Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) * P.pmf x + 1 / ((m : ℝ) + 2) / 4)
          Filter.atTop (nhds ((1 - 0) * P.pmf x + 0 / 4)) :=
        ((tendsto_const_nhds.sub hε_lim).mul tendsto_const_nhds).add (hε_lim.div_const 4)
      simpa [sub_zero, one_mul, zero_div, add_zero] using hlim
    fin_cases i <;> exact (hpt _).comp hφ_mono.tendsto_atTop
  have hLHS_lim : Filter.Tendsto
      (fun k => tensionTriple (jointFromBinKernel (Pm (φ k)) (κseq (φ k)) (hκ_mem (φ k))))
      Filter.atTop (nhds (tensionTriple (jointFromBinKernel P κStar hκStar))) := by
    have hpair_lim : Filter.Tendsto (fun k => (probToVec3 (Pm (φ k)), κseq (φ k)))
        Filter.atTop (nhdsWithin (probToVec3 P, κStar) (simplex3 ×ˢ kernelCube)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hPm_lim.prodMk_nhds hφ_lim)
        (Filter.Eventually.of_forall fun k => ⟨probToVec3_mem_simplex3 _, hκ_mem _⟩)
    have hcont_at := continuousOn_tensionTriple_bin (probToVec3 P, κStar)
      ⟨probToVec3_mem_simplex3 P, hκStar⟩
    have hlim := hcont_at.tendsto.comp hpair_lim
    refine hlim.congr' (Filter.Eventually.of_forall fun k => ?_) |> fun h => by
      simpa only [probToVec3_mem_simplex3 P, hκStar, and_self, ↓reduceDIte, vec3ToProb_probToVec3] using h
    simp only [Function.comp_def, probToVec3_mem_simplex3 (Pm (φ k)), hκ_mem (φ k), and_self,
      ↓reduceDIte, vec3ToProb_probToVec3]
  -- Continuity of `tensionTriple (Jm m)` as `m → ∞` via clamped family `G_q : ℝ → ProbDist (Bool × Bool × Q)`:
  have hRHS_lim : Filter.Tendsto (fun k => tensionTriple (Jm (φ k)))
      Filter.atTop (nhds (tensionTriple J)) := by
    let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
    have hclamp0 : ∀ t, 0 ≤ clamp t := fun t => le_max_left 0 _
    have hclamp1 : ∀ t, clamp t ≤ 1 := fun t => max_le zero_le_one (min_le_left 1 t)
    let G_q : ℝ → ProbDist (Bool × Bool × Q) := fun t =>
      { pmf := fun x => ((1 - clamp t) * P.pmf (x.1, x.2.1) + clamp t / 4) * (K x.1 x.2.1).pmf x.2.2
        nonneg := fun x => mul_nonneg
          (add_nonneg (mul_nonneg (sub_nonneg.mpr (hclamp1 t)) (P.nonneg _)) (div_nonneg (hclamp0 t) (by norm_num)))
          ((K _ _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (K _ _).sum_one, mul_one]
          simp only [Fintype.sum_bool]
          have hs := P.sum_one; simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
          have hlin : (1 - clamp t) * (P.pmf (true, true) + P.pmf (true, false) +
              (P.pmf (false, true) + P.pmf (false, false))) + clamp t = 1 := by
            rw [hs]; ring
          linarith }
    have hG_cont_pmf : ∀ x, Continuous (fun t => (G_q t).pmf x) := fun x => by
      dsimp only [G_q, clamp]; fun_prop
    have hG_map1 : ∀ d : Bool × Q × Bool,
        Continuous (fun t => ((G_q t).map (fun x => (x.1, x.2.2, x.2.1))).pmf d) := fun d => by
      simp only [ProbDist.map]
      exact continuous_finset_sum_real Finset.univ _ fun x _ => by split_ifs <;> [exact hG_cont_pmf x; exact continuous_const]
    have hG_map2 : ∀ d : Bool × Q × Bool,
        Continuous (fun t => ((G_q t).map (fun x => (x.2.1, x.2.2, x.1))).pmf d) := fun d => by
      simp only [ProbDist.map]
      exact continuous_finset_sum_real Finset.univ _ fun x _ => by split_ifs <;> [exact hG_cont_pmf x; exact continuous_const]
    have hG_trip_cont : Continuous (fun t => tensionTriple (G_q t)) :=
      (continuous_condMutualInfo_of_pmf _ hG_map1).prodMk
        ((continuous_condMutualInfo_of_pmf _ hG_map2).prodMk
          (continuous_condMutualInfo_of_pmf G_q hG_cont_pmf))
    have hG_zero : G_q 0 = J := by
      apply probDist_ext; intro ⟨a, b, q⟩
      simp only [G_q, clamp, min_eq_right zero_le_one, max_self, sub_zero, one_mul, zero_div, add_zero]
      exact hJK a b q
    have hG_eq : ∀ m : ℕ, G_q (1 / ((m : ℝ) + 2)) = Jm m := fun m => by
      have h0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
      have h1 : 1 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      apply probDist_ext; intro ⟨a, b, q⟩
      simp only [G_q, Jm, Pm, clamp, min_eq_right h1, max_eq_right h0]
    have hlim := (hG_trip_cont.tendsto 0).comp (hε_lim.comp hφ_mono.tendsto_atTop)
    rw [hG_zero] at hlim
    exact hlim.congr fun k => by simp only [Function.comp_def, hG_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto (continuous_fst.tendsto _ |>.comp hLHS_lim)
      (continuous_fst.tendsto _ |>.comp hRHS_lim)
      (Filter.Eventually.of_forall fun k => (hκ_le (φ k)).1)
  · exact le_of_tendsto_of_tendsto ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hLHS_lim)
      ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hRHS_lim)
      (Filter.Eventually.of_forall fun k => (hκ_le (φ k)).2.1)
  · exact le_of_tendsto_of_tendsto ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hLHS_lim)
      ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hRHS_lim)
      (Filter.Eventually.of_forall fun k => (hκ_le (φ k)).2.2)

/-! ### Theorem 1 (Full Statement including Exact Region of Tension Equality) -/

/-- **Theorem 1 (`thm:binary_tension`)**: Simultaneous binary domination for any binary pair
`(A, D) ~ P` and exact equality `regionOfTension P = U_bin P + ℝ_{\ge 0}³` (no closure needed). -/
theorem binary_tension_domination (P : ProbDist (Bool × Bool)) :
    (∀ (k : ℕ) (J : ProbDist (Bool × Bool × Fin k)), tensionMarginal J = P →
      ∃ J' : ProbDist (Bool × Bool × Bool), tensionMarginal J' = P ∧
        (tensionTriple J').1 ≤ (tensionTriple J).1 ∧
        (tensionTriple J').2.1 ≤ (tensionTriple J).2.1 ∧
        (tensionTriple J').2.2 ≤ (tensionTriple J).2.2) ∧
    regionOfTension P =
      { r : ℝ × ℝ × ℝ | ∃ J' : ProbDist (Bool × Bool × Bool),
        tensionMarginal J' = P ∧
        (tensionTriple J').1 ≤ r.1 ∧
        (tensionTriple J').2.1 ≤ r.2.1 ∧
        (tensionTriple J').2.2 ≤ r.2.2 } := by
  have hpart1 : ∀ (k : ℕ) (J : ProbDist (Bool × Bool × Fin k)), tensionMarginal J = P →
      ∃ J' : ProbDist (Bool × Bool × Bool), tensionMarginal J' = P ∧
        (tensionTriple J').1 ≤ (tensionTriple J).1 ∧
        (tensionTriple J').2.1 ≤ (tensionTriple J).2.1 ∧
        (tensionTriple J').2.2 ≤ (tensionTriple J).2.2 := by
    intro k J hmarg
    obtain ⟨J', hmarg', h1, h2, h3⟩ := binary_tension_domination_point J
    exact ⟨J', hmarg'.trans hmarg, h1, h2, h3⟩
  refine ⟨hpart1, ?_⟩
  let S_bin : Set (ℝ × ℝ × ℝ) :=
    { r | ∃ J' : ProbDist (Bool × Bool × Bool), tensionMarginal J' = P ∧
        (tensionTriple J').1 ≤ r.1 ∧ (tensionTriple J').2.1 ≤ r.2.1 ∧ (tensionTriple J').2.2 ≤ r.2.2 }
  -- `S_bin` is closed because `U_bin P` is compact and `{d | 0 ≤ d}` is closed!
  have hS_bin_closed : IsClosed S_bin := by
    rw [← isSeqClosed_iff_isClosed]
    intro rseq r hrseq hlim
    choose Jseq hJmarg h1 h2 h3 using hrseq
    have hu_mem : ∀ n, tensionTriple (Jseq n) ∈ U_bin P := fun n => ⟨Jseq n, hJmarg n, rfl⟩
    obtain ⟨u, ⟨J', hJ'marg, rfl⟩, φ, hφ_mono, hφ_lim⟩ := (isCompact_U_bin P).tendsto_subseq hu_mem
    refine ⟨J', hJ'marg, ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto (continuous_fst.tendsto _ |>.comp hφ_lim)
        (continuous_fst.tendsto _ |>.comp (hlim.comp hφ_mono.tendsto_atTop))
        (Filter.Eventually.of_forall fun k => h1 (φ k))
    · exact le_of_tendsto_of_tendsto ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hφ_lim)
        ((continuous_fst.comp continuous_snd).tendsto _ |>.comp (hlim.comp hφ_mono.tendsto_atTop))
        (Filter.Eventually.of_forall fun k => h2 (φ k))
    · exact le_of_tendsto_of_tendsto ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hφ_lim)
        ((continuous_snd.comp continuous_snd).tendsto _ |>.comp (hlim.comp hφ_mono.tendsto_atTop))
        (Filter.Eventually.of_forall fun k => h3 (φ k))
  apply Set.Subset.antisymm
  · -- `regionOfTension P ⊆ S_bin`
    unfold regionOfTension
    refine closure_minimal ?_ hS_bin_closed
    rintro r ⟨_, _, _, k, J, hmarg, h1, h2, h3⟩
    obtain ⟨J', hmarg', hd1, hd2, hd3⟩ := hpart1 k J hmarg
    exact ⟨J', hmarg', hd1.trans h1, hd2.trans h2, hd3.trans h3⟩
  · -- `S_bin ⊆ regionOfTension P`
    rintro r ⟨J', hmarg', h1, h2, h3⟩
    apply subset_closure
    have hnn1 : 0 ≤ (tensionTriple J').1 := condMutualInfo_nonneg _
    have hnn2 : 0 ≤ (tensionTriple J').2.1 := condMutualInfo_nonneg _
    have hnn3 : 0 ≤ (tensionTriple J').2.2 := condMutualInfo_nonneg _
    let eB : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i = 1
        left_inv := fun b => by cases b <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    -- Wait: let's avoid re-proving `tensionTriple` invariance by just using `Fintype.equivFin Bool`!
    let J2 : ProbDist (Bool × Bool × Fin 2) := J'.map (fun t => (t.1, t.2.1, eB t.2.2))
    have h2m : tensionMarginal J2 = P := (tensionMarginal_map_equiv J' eB).trans hmarg'
    have h2t : tensionTriple J2 = tensionTriple J' := tensionTriple_map_equiv J' eB
    refine ⟨hnn1.trans h1, hnn2.trans h2, hnn3.trans h3, 2, J2, h2m, ?_, ?_, ?_⟩
    · rw [h2t]; exact h1
    · rw [h2t]; exact h2
    · rw [h2t]; exact h3

/-! ### Section 5: Theorem 2 — Binary Reduction of Adaptive Parallel Channels on the BMC -/

/-- Conditional distribution of `(X₁, X₂)` given `Y = false` when `q.pmf (true, true) < 1`. -/
noncomputable def condGivenYFalse (q : ProbDist (Bool × Bool)) (hq : q.pmf (true, true) < 1) :
    ProbDist (Bool × Bool) where
  pmf := fun x => if x = (true, true) then 0 else q.pmf x / (1 - q.pmf (true, true))
  nonneg := fun x => by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (q.nonneg x) (sub_nonneg.mpr hq.le)
  sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Prod.mk.injEq,
      Bool.false_eq_true, and_self, and_false, false_and, add_zero]
    have hs := q.sum_one
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
    have hpos : 0 < 1 - q.pmf (true, true) := sub_pos.mpr hq
    field_simp [hpos.ne']
    linarith

/-- Joint distribution of `(X₁, X₂, B)` given `Y = false` under `q` and adaptive channel `F`. -/
noncomputable def condJointGivenYFalse (F : AdaptiveParallelChannel) (q : ProbDist (Bool × Bool))
    (hq : q.pmf (true, true) < 1) : ProbDist (Bool × Bool × F.outType q) where
  pmf := fun t => (condGivenYFalse q hq).pmf (t.1, t.2.1) * (F.kernel q t.1 t.2.1 false).pmf t.2.2
  nonneg := fun t => mul_nonneg ((condGivenYFalse q hq).nonneg _) ((F.kernel q _ _ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (F.kernel q _ _ _).sum_one, mul_one]
    rw [← Fintype.sum_prod_type]
    exact (condGivenYFalse q hq).sum_one

lemma tensionMarginal_condJointGivenYFalse (F : AdaptiveParallelChannel) (q : ProbDist (Bool × Bool))
    (hq : q.pmf (true, true) < 1) :
    tensionMarginal (condJointGivenYFalse F q hq) = condGivenYFalse q hq := by
  apply probDist_ext; intro ⟨a, b⟩
  unfold tensionMarginal ProbDist.map condJointGivenYFalse
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [← Finset.mul_sum, (F.kernel q a b false).sum_one]
    · intro b' _ hb'; exact Finset.sum_eq_zero fun z _ => by simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun z _ => by simp [ha']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Scaling identity relating `inducedCondJoint F q` on `(X₁, X₂, Y, B)` to
`tensionTriple (condJointGivenYFalse F q hq)` when `m_q = 1 - q(1,1) > 0`. -/
lemma inducedCondJoint_scaling (F : AdaptiveParallelChannel) (q : ProbDist (Bool × Bool))
    (hq : q.pmf (true, true) < 1) :
    let m := 1 - q.pmf (true, true)
    let J0 := condJointGivenYFalse F q hq
    condMutualInfo ((inducedCondJoint F q).map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) =
      m * (tensionTriple J0).2.2 ∧
    condMutualInfo ((inducedCondJoint F q).map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) =
      bmcRate1Ungenied q + m * (tensionTriple J0).1 ∧
    condMutualInfo ((inducedCondJoint F q).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) =
      bmcRate2Ungenied q + m * (tensionTriple J0).2.1 := by
  intro m J0
  have hm : 0 < m := sub_pos.mpr hq
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  set q11 := q.pmf (true, true)
  have hq11 : 0 ≤ q11 := q.nonneg (true, true)
  -- Helper: split any `shannonEntropyNat` of a distribution on `α × (Bool × F.outType q)` or similar
  -- where the `Y = true` slice has total mass `q11` and lives on `(true, true, true, b)`!
  let J := inducedCondJoint F q
  -- Compute the 6 `shannonEntropyNat` values of marginals of `J` in terms of `J0` and `q11`!
  -- First, for any `b : F.outType q`, `P_J(Y = true, B = b) = q11 * (F.kernel q true true true).pmf b`.
  -- Let `H_B1 := shannonEntropyNat (F.kernel q true true true)`.
  let H_B1 := shannonEntropyNat (F.kernel q true true true)
  -- 1) `shannonEntropyNat (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2))))`
  --    Notice that `(x₁, x₂, y, b)` has `y = bmcOutput x₁ x₂`:
  --    for `y = false`, pmf = `m * J0.pmf (x₁, x₂, b)`;
  --    for `y = true`, pmf = `if (x₁, x₂) = (true, true) then q11 * K₁₁(b) else 0`.
  have hEnt_XYB : shannonEntropyNat (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) =
      m * shannonEntropyNat J0 + Real.negMulLog m + q11 * H_B1 + Real.negMulLog q11 := by
    have hpmf : ∀ x₁ x₂ y b,
        (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))).pmf (x₁, x₂, (y, b)) =
          if y = false then m * J0.pmf (x₁, x₂, b)
          else if x₁ = true ∧ x₂ = true then q11 * (F.kernel q true true true).pmf b else 0 := by
      intro x₁ x₂ y b
      unfold ProbDist.map J inducedCondJoint
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte]
              cases y
              · simp only [↓reduceIte]
                cases x₁ <;> cases x₂ <;> simp [bmcOutput, J0, condJointGivenYFalse, condGivenYFalse, m]
                · field_simp [hm.ne']
                · field_simp [hm.ne']
                · field_simp [hm.ne']
              · simp only [Bool.true_eq_false, ↓reduceIte]
                cases x₁ <;> cases x₂ <;> simp [bmcOutput, q11]
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y' _ hy'; exact Finset.sum_eq_zero fun b' _ => by simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂' _ hx₂'
          exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun b' _ => by simp [hx₂']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₁' _ hx₁'
        exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ =>
          Finset.sum_eq_zero fun b' _ => by simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => unfold shannonEntropyNat
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpmf]
    -- Split sum over `y : Bool` ONLY:
    have hsplit : ∀ x₁ x₂ : Bool,
        ∑ y : Bool, ∑ b : F.outType q,
          Real.negMulLog (if y = false then m * J0.pmf (x₁, x₂, b)
            else if x₁ = true ∧ x₂ = true then q11 * (F.kernel q true true true).pmf b else 0) =
        (∑ b : F.outType q, Real.negMulLog (if x₁ = true ∧ x₂ = true then q11 * (F.kernel q true true true).pmf b else 0)) +
        (∑ b : F.outType q, Real.negMulLog (m * J0.pmf (x₁, x₂, b))) := fun x₁ x₂ => by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.true_eq_false]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have htrue : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ b : F.outType q,
        Real.negMulLog (if x₁ = true ∧ x₂ = true then q11 * (F.kernel q true true true).pmf b else 0) =
        q11 * H_B1 + Real.negMulLog q11 := by
      simp only [Fintype.sum_bool, Bool.false_eq_true, false_and, and_false, and_self, ↓reduceIte,
        Real.negMulLog_zero, Finset.sum_const_zero, add_zero, zero_add]
      simp_rw [negMulLog_mul_of_nonneg hq11 ((F.kernel q true true true).nonneg _)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (F.kernel q true true true).sum_one, one_mul]
      rfl
    have hfalse : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ b : F.outType q,
        Real.negMulLog (m * J0.pmf (x₁, x₂, b)) = m * shannonEntropyNat J0 + Real.negMulLog m := by
      simp_rw [negMulLog_mul_of_nonneg hm.le (J0.nonneg _), Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ b : F.outType q, J0.pmf (x₁, x₂, b) = 1 := by
        have := J0.sum_one; rw [Fintype.sum_prod_type] at this; simp_rw [Fintype.sum_prod_type] at this; exact this
      have h2 : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ b : F.outType q, Real.negMulLog (J0.pmf (x₁, x₂, b)) =
          shannonEntropyNat J0 := by
        unfold shannonEntropyNat; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [h1, h2, one_mul]
    rw [htrue, hfalse]; ring
  -- 2) `shannonEntropyNat (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2))))` (X₁, Y, B)
  have hEnt_X1YB : shannonEntropyNat (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
      m * shannonEntropyNat (J0.map (fun t => (t.1, t.2.2))) + Real.negMulLog m +
      q11 * H_B1 + Real.negMulLog q11 := by
    have hpmf : ∀ x₁ y b,
        (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).pmf (x₁, (y, b)) =
          if y = false then m * (J0.map (fun t => (t.1, t.2.2))).pmf (x₁, b)
          else if x₁ = true then q11 * (F.kernel q true true true).pmf b else 0 := by
      intro x₁ y b
      unfold ProbDist.map J inducedCondJoint
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · simp_rw [Prod.mk.injEq, true_and]
        have hinner : ∀ x₂ : Bool,
            (∑ y' : Bool, ∑ b' : F.outType q,
              if y' = y ∧ b' = b then
                if y' = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (F.kernel q x₁ x₂ y').pmf b' else 0
              else 0) =
            if y = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (F.kernel q x₁ x₂ y).pmf b else 0 := fun x₂ => by
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y' _ hy'; exact Finset.sum_eq_zero fun b' _ => by simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        cases y
        · simp only [↓reduceIte]
          have hJ0 : (∑ x₁' : Bool, ∑ x₂' : Bool, ∑ b' : F.outType q,
              if x₁' = x₁ ∧ b' = b then J0.pmf (x₁', x₂', b') else 0) =
              ∑ x₂' : Bool, J0.pmf (x₁, x₂', b) := by
            rw [Finset.sum_eq_single x₁]
            · refine Finset.sum_congr rfl fun x₂' _ => ?_
              rw [Finset.sum_eq_single b]
              · simp
              · intro b' _ hb'; simp [hb']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₁' _ hx₁'
              exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun b' _ => by simp [hx₁']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hJ0, Fintype.sum_bool, Fintype.sum_bool]
          cases x₁ <;> simp [bmcOutput, J0, condJointGivenYFalse, condGivenYFalse, m]
          · field_simp [hm.ne']
          · field_simp [hm.ne']
        · simp only [Bool.true_eq_false, ↓reduceIte, Fintype.sum_bool]
          cases x₁ <;> simp [bmcOutput, q11]
      · intro x₁' _ hx₁'
        exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y' _ =>
          Finset.sum_eq_zero fun b' _ => by simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => unfold shannonEntropyNat
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpmf]
    have hsplit : ∀ x₁ : Bool,
        ∑ y : Bool, ∑ b : F.outType q,
          Real.negMulLog (if y = false then m * (J0.map (fun t => (t.1, t.2.2))).pmf (x₁, b)
            else if x₁ = true then q11 * (F.kernel q true true true).pmf b else 0) =
        (∑ b : F.outType q, Real.negMulLog (if x₁ = true then q11 * (F.kernel q true true true).pmf b else 0)) +
        (∑ b : F.outType q, Real.negMulLog (m * (J0.map (fun t => (t.1, t.2.2))).pmf (x₁, b))) := fun x₁ => by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.true_eq_false]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have htrue : ∑ x₁ : Bool, ∑ b : F.outType q,
        Real.negMulLog (if x₁ = true then q11 * (F.kernel q true true true).pmf b else 0) =
        q11 * H_B1 + Real.negMulLog q11 := by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Real.negMulLog_zero,
        Finset.sum_const_zero, add_zero]
      simp_rw [negMulLog_mul_of_nonneg hq11 ((F.kernel q true true true).nonneg _)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (F.kernel q true true true).sum_one, one_mul]
      rfl
    have hfalse : ∑ x₁ : Bool, ∑ b : F.outType q,
        Real.negMulLog (m * (J0.map (fun t => (t.1, t.2.2))).pmf (x₁, b)) =
        m * shannonEntropyNat (J0.map (fun t => (t.1, t.2.2))) + Real.negMulLog m := by
      simp_rw [negMulLog_mul_of_nonneg hm.le ((J0.map _).nonneg _), Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : ∑ x₁ : Bool, ∑ b : F.outType q, (J0.map (fun t => (t.1, t.2.2))).pmf (x₁, b) = 1 := by
        rw [← Fintype.sum_prod_type]; exact (J0.map _).sum_one
      have h2 : ∑ x₁ : Bool, ∑ b : F.outType q,
          Real.negMulLog ((J0.map (fun t => (t.1, t.2.2))).pmf (x₁, b)) =
          shannonEntropyNat (J0.map (fun t => (t.1, t.2.2))) := by
        unfold shannonEntropyNat; rw [Fintype.sum_prod_type]
      rw [h1, h2, one_mul]
    rw [htrue, hfalse]; ring
  -- 3) `shannonEntropyNat (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))))` (X₂, Y, B)
  have hEnt_X2YB : shannonEntropyNat (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) =
      m * shannonEntropyNat (J0.map (fun t => (t.2.1, t.2.2))) + Real.negMulLog m +
      q11 * H_B1 + Real.negMulLog q11 := by
    have hpmf : ∀ x₂ y b,
        (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).pmf (x₂, (y, b)) =
          if y = false then m * (J0.map (fun t => (t.2.1, t.2.2))).pmf (x₂, b)
          else if x₂ = true then q11 * (F.kernel q true true true).pmf b else 0 := by
      intro x₂ y b
      unfold ProbDist.map J inducedCondJoint
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ x₁ : Bool,
          (∑ x₂' : Bool, ∑ y' : Bool, ∑ b' : F.outType q,
            if (x₂', y', b') = (x₂, y, b) then
              if y' = bmcOutput x₁ x₂' then q.pmf (x₁, x₂') * (F.kernel q x₁ x₂' y').pmf b' else 0
            else 0) =
          if y = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (F.kernel q x₁ x₂ y).pmf b else 0 := fun x₁ => by
        rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y' _ hy'; exact Finset.sum_eq_zero fun b' _ => by simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂' _ hx₂'
          exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun b' _ => by simp [hx₂']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      cases y
      · simp only [↓reduceIte]
        have hJ0 : ∀ x₁ : Bool,
            (∑ x₂' : Bool, ∑ b' : F.outType q,
              if (x₂', b') = (x₂, b) then J0.pmf (x₁, x₂', b') else 0) = J0.pmf (x₁, x₂, b) := fun x₁ => by
          rw [Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun b' _ => by simp [hx₂']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [hJ0, Fintype.sum_bool]
        cases x₂ <;> simp [bmcOutput, J0, condJointGivenYFalse, condGivenYFalse, m]
        · field_simp [hm.ne']
        · field_simp [hm.ne']
      · simp only [Bool.true_eq_false, ↓reduceIte, Fintype.sum_bool]
        cases x₂ <;> simp [bmcOutput, q11]
    conv_lhs => unfold shannonEntropyNat
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpmf]
    have hsplit : ∀ x₂ : Bool,
        ∑ y : Bool, ∑ b : F.outType q,
          Real.negMulLog (if y = false then m * (J0.map (fun t => (t.2.1, t.2.2))).pmf (x₂, b)
            else if x₂ = true then q11 * (F.kernel q true true true).pmf b else 0) =
        (∑ b : F.outType q, Real.negMulLog (if x₂ = true then q11 * (F.kernel q true true true).pmf b else 0)) +
        (∑ b : F.outType q, Real.negMulLog (m * (J0.map (fun t => (t.2.1, t.2.2))).pmf (x₂, b))) := fun x₂ => by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.true_eq_false]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have htrue : ∑ x₂ : Bool, ∑ b : F.outType q,
        Real.negMulLog (if x₂ = true then q11 * (F.kernel q true true true).pmf b else 0) =
        q11 * H_B1 + Real.negMulLog q11 := by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Real.negMulLog_zero,
        Finset.sum_const_zero, add_zero]
      simp_rw [negMulLog_mul_of_nonneg hq11 ((F.kernel q true true true).nonneg _)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (F.kernel q true true true).sum_one, one_mul]
      rfl
    have hfalse : ∑ x₂ : Bool, ∑ b : F.outType q,
        Real.negMulLog (m * (J0.map (fun t => (t.2.1, t.2.2))).pmf (x₂, b)) =
        m * shannonEntropyNat (J0.map (fun t => (t.2.1, t.2.2))) + Real.negMulLog m := by
      simp_rw [negMulLog_mul_of_nonneg hm.le ((J0.map _).nonneg _), Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : ∑ x₂ : Bool, ∑ b : F.outType q, (J0.map (fun t => (t.2.1, t.2.2))).pmf (x₂, b) = 1 := by
        rw [← Fintype.sum_prod_type]; exact (J0.map _).sum_one
      have h2 : ∑ x₂ : Bool, ∑ b : F.outType q,
          Real.negMulLog ((J0.map (fun t => (t.2.1, t.2.2))).pmf (x₂, b)) =
          shannonEntropyNat (J0.map (fun t => (t.2.1, t.2.2))) := by
        unfold shannonEntropyNat; rw [Fintype.sum_prod_type]
      rw [h1, h2, one_mul]
    rw [htrue, hfalse]; ring
  -- 4) `shannonEntropyNat (J.map (fun t => (t.2.2.1, t.2.2.2)))` (Y, B)
  have hEnt_YB : shannonEntropyNat (J.map (fun t => (t.2.2.1, t.2.2.2))) =
      m * shannonEntropyNat (J0.map (fun t => t.2.2)) + Real.negMulLog m +
      q11 * H_B1 + Real.negMulLog q11 := by
    have hpmf : ∀ y b,
        (J.map (fun t => (t.2.2.1, t.2.2.2))).pmf (y, b) =
          if y = false then m * (J0.map (fun t => t.2.2)).pmf b
          else q11 * (F.kernel q true true true).pmf b := by
      intro y b
      unfold ProbDist.map J inducedCondJoint
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ x₁ x₂ : Bool,
          (∑ y' : Bool, ∑ b' : F.outType q,
            if (y', b') = (y, b) then
              if y' = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (F.kernel q x₁ x₂ y').pmf b' else 0
            else 0) =
          if y = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (F.kernel q x₁ x₂ y).pmf b else 0 := fun x₁ x₂ => by
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hy'; exact Finset.sum_eq_zero fun b' _ => by simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      cases y
      · simp only [↓reduceIte]
        have hJ0 : ∀ x₁ x₂ : Bool,
            (∑ b' : F.outType q, if b' = b then J0.pmf (x₁, x₂, b') else 0) = J0.pmf (x₁, x₂, b) := fun x₁ x₂ => by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [hJ0, Fintype.sum_bool]
        simp [bmcOutput, J0, condJointGivenYFalse, condGivenYFalse, m]
        field_simp [hm.ne']
      · simp only [Bool.true_eq_false, ↓reduceIte, Fintype.sum_bool]
        simp [bmcOutput, q11]
    conv_lhs => unfold shannonEntropyNat
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hpmf, ↓reduceIte, Bool.true_eq_false]
    have htrue : ∑ b : F.outType q, Real.negMulLog (q11 * (F.kernel q true true true).pmf b) =
        q11 * H_B1 + Real.negMulLog q11 := by
      simp_rw [negMulLog_mul_of_nonneg hq11 ((F.kernel q true true true).nonneg _)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (F.kernel q true true true).sum_one, one_mul]
      rfl
    have hfalse : ∑ b : F.outType q, Real.negMulLog (m * (J0.map (fun t => t.2.2)).pmf b) =
        m * shannonEntropyNat (J0.map (fun t => t.2.2)) + Real.negMulLog m := by
      simp_rw [negMulLog_mul_of_nonneg hm.le ((J0.map _).nonneg _), Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, (J0.map _).sum_one, one_mul]
      rfl
    rw [htrue, hfalse]; ring
  -- First identity: `I(X₁; X₂ | Y, B) = m * I_{J0}(X₁; X₂ | B)`!
  have hid1 : condMutualInfo (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) =
      m * (tensionTriple J0).2.2 := by
    dsimp only [tensionTriple, condMutualInfo]
    simp_rw [entropy_eq_entropy_nat_div_log2, probDist_map_comp]
    have h1 : J.map ((fun t : Bool × Bool × (Bool × F.outType q) => (t.1, t.2.2)) ∘
        (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) = J.map (fun t => (t.1, (t.2.2.1, t.2.2.2))) := rfl
    have h2 : J.map ((fun t : Bool × Bool × (Bool × F.outType q) => (t.2.1, t.2.2)) ∘
        (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) = J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))) := rfl
    have h3 : J.map ((fun t : Bool × Bool × (Bool × F.outType q) => t.2.2) ∘
        (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) = J.map (fun t => (t.2.2.1, t.2.2.2)) := rfl
    rw [h1, h2, h3, hEnt_X1YB, hEnt_X2YB, hEnt_YB, hEnt_XYB]
    ring
  -- Also compute `shannonEntropyNat` of `(X₁, X₂, Y)` vs `q`, `(X₁, Y)` vs `J0.fst`, `(X₂, Y)` vs `J0.snd`:
  have hEnt_X12 : shannonEntropyNat (J.map (fun t => (t.1, t.2.1))) =
      m * shannonEntropyNat (condGivenYFalse q hq) + Real.negMulLog m + Real.negMulLog q11 := by
    have hpmf : J.map (fun t => (t.1, t.2.1)) = q := by
      apply probDist_ext; intro ⟨x₁, x₂⟩
      unfold ProbDist.map J inducedCondJoint
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
          · simp [← Finset.mul_sum, (F.kernel q x₁ x₂ (bmcOutput x₁ x₂)).sum_one]
          · intro y _ hy; exact Finset.sum_eq_zero fun b _ => by simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₂' _ hx₂'
          exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => by simp [hx₂']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₁' _ hx₁'
        exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun b _ => by simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpmf]
    unfold shannonEntropyNat
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, condGivenYFalse, ↓reduceIte,
      Prod.mk.injEq, Bool.false_eq_true, and_self, and_false, false_and, Real.negMulLog_zero,
      add_zero]
    have h00 : q.pmf (false, false) = m * (q.pmf (false, false) / m) := (mul_div_cancel₀ _ hm.ne').symm
    have h01 : q.pmf (false, true) = m * (q.pmf (false, true) / m) := (mul_div_cancel₀ _ hm.ne').symm
    have h10 : q.pmf (true, false) = m * (q.pmf (true, false) / m) := (mul_div_cancel₀ _ hm.ne').symm
    conv_lhs => rw [h00, h01, h10]
    rw [negMulLog_mul_of_nonneg hm.le (div_nonneg (q.nonneg _) hm.le),
      negMulLog_mul_of_nonneg hm.le (div_nonneg (q.nonneg _) hm.le),
      negMulLog_mul_of_nonneg hm.le (div_nonneg (q.nonneg _) hm.le)]
    have hsum_div : q.pmf (false, false) / m + q.pmf (false, true) / m + q.pmf (true, false) / m = 1 := by
      have hs := q.sum_one; simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
      field_simp [hm.ne']; dsimp only [m]; linarith
    have hm_sum : q.pmf (false, false) / m * Real.negMulLog m +
        q.pmf (false, true) / m * Real.negMulLog m +
        q.pmf (true, false) / m * Real.negMulLog m = Real.negMulLog m := by
      calc _ = (q.pmf (false, false) / m + q.pmf (false, true) / m + q.pmf (true, false) / m) *
              Real.negMulLog m := by ring
        _ = Real.negMulLog m := by rw [hsum_div, one_mul]
    dsimp only [q11, m] at hm_sum ⊢
    linarith
  have hEnt_X2Y : shannonEntropyNat (q.map (fun x => (bmcOutput x.1 x.2, x.2))) =
      m * shannonEntropyNat (condGivenYFalse q hq).snd + Real.negMulLog m + Real.negMulLog q11 := by
    have hpmf : ∀ y x₂, (q.map (fun x => (bmcOutput x.1 x.2, x.2))).pmf (y, x₂) =
        if y = false then m * (condGivenYFalse q hq).snd.pmf x₂
        else if x₂ = true then q11 else 0 := by
      intro y x₂
      unfold ProbDist.snd ProbDist.map condGivenYFalse
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      cases y <;> cases x₂ <;> simp [bmcOutput, q11, m]
      · field_simp [hm.ne']
      · field_simp [hm.ne']
    conv_lhs => unfold shannonEntropyNat
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hpmf, ↓reduceIte, Bool.true_eq_false]
    have htrue : ∑ x₂ : Bool, Real.negMulLog (if x₂ = true then q11 else 0) = Real.negMulLog q11 := by
      simp
    have hfalse : ∑ x₂ : Bool, Real.negMulLog (m * (condGivenYFalse q hq).snd.pmf x₂) =
        m * shannonEntropyNat (condGivenYFalse q hq).snd + Real.negMulLog m := by
      simp_rw [negMulLog_mul_of_nonneg hm.le ((condGivenYFalse q hq).snd.nonneg _),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (condGivenYFalse q hq).snd.sum_one, one_mul]
      rfl
    rw [htrue, hfalse]; ring
  have hEnt_X1Y : shannonEntropyNat (q.map (fun x => (bmcOutput x.1 x.2, x.1))) =
      m * shannonEntropyNat (condGivenYFalse q hq).fst + Real.negMulLog m + Real.negMulLog q11 := by
    have hpmf : ∀ y x₁, (q.map (fun x => (bmcOutput x.1 x.2, x.1))).pmf (y, x₁) =
        if y = false then m * (condGivenYFalse q hq).fst.pmf x₁
        else if x₁ = true then q11 else 0 := by
      intro y x₁
      unfold ProbDist.fst ProbDist.map condGivenYFalse
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      cases y <;> cases x₁ <;> simp [bmcOutput, q11, m]
      · field_simp [hm.ne']
      · field_simp [hm.ne']
    conv_lhs => unfold shannonEntropyNat
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hpmf, ↓reduceIte, Bool.true_eq_false]
    have htrue : ∑ x₁ : Bool, Real.negMulLog (if x₁ = true then q11 else 0) = Real.negMulLog q11 := by
      simp
    have hfalse : ∑ x₁ : Bool, Real.negMulLog (m * (condGivenYFalse q hq).fst.pmf x₁) =
        m * shannonEntropyNat (condGivenYFalse q hq).fst + Real.negMulLog m := by
      simp_rw [negMulLog_mul_of_nonneg hm.le ((condGivenYFalse q hq).fst.nonneg _),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (condGivenYFalse q hq).fst.sum_one, one_mul]
      rfl
    rw [htrue, hfalse]; ring
  -- Second identity: `I(X₁; Y, B | X₂) = I(X₁; Y | X₂) + m * I_{J0}(X₁; B | X₂)`
  have hid2 : condMutualInfo (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) =
      bmcRate1Ungenied q + m * (tensionTriple J0).1 := by
    dsimp only [bmcRate1Ungenied, tensionTriple, condMutualInfo]
    simp_rw [entropy_eq_entropy_nat_div_log2, probDist_map_comp]
    -- Match each marginal shannonEntropy:
    have hJ1 : J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.1, t.2.2)) ∘
        (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) = J.map (fun t => (t.1, t.2.1)) := rfl
    have hJ2 : shannonEntropyNat (J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.2.1, t.2.2)) ∘
        (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1)))) =
        shannonEntropyNat (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) := by
      have : J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.2.1, t.2.2)) ∘
          (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) =
          (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map (Equiv.prodComm _ _) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    have hJ3 : J.map ((fun t : Bool × (Bool × F.outType q) × Bool => t.2.2) ∘
        (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) = q.snd := by
      apply probDist_ext; intro x₂
      simp only [ProbDist.snd, ProbDist.map, Function.comp_def, J, inducedCondJoint, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
        · simp [← Finset.mul_sum, (F.kernel q x₁ x₂ (bmcOutput x₁ x₂)).sum_one]
        · intro y _ hy; exact Finset.sum_eq_zero fun b _ => by simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₂' _ hx₂'
        exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => by simp [hx₂']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJ4 : shannonEntropyNat (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) =
        shannonEntropyNat (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) := by
      let e : Bool × Bool × (Bool × F.outType q) ≃ Bool × (Bool × F.outType q) × Bool :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have : J.map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1)) =
          (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))).map e := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    -- Match `q` marginals:
    have hq1 : q.map ((fun t : Bool × Bool × Bool => (t.1, t.2.2)) ∘
        (fun x => (x.1, bmcOutput x.1 x.2, x.2))) = q := by
      apply probDist_ext; intro ⟨a, b⟩
      unfold ProbDist.map; simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq3 : q.map ((fun t : Bool × Bool × Bool => t.2.2) ∘
        (fun x => (x.1, bmcOutput x.1 x.2, x.2))) = q.snd := by
      apply probDist_ext; intro x₂
      simp only [ProbDist.snd, ProbDist.map, Function.comp_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · simp
      · intro x₂' _ hx₂'; simp [hx₂']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq4 : shannonEntropyNat (q.map (fun x => (x.1, bmcOutput x.1 x.2, x.2))) = shannonEntropyNat q := by
      -- Since `bmcOutput x.1 x.2` is deterministic in `(x.1, x.2)`:
      unfold shannonEntropyNat ProbDist.map
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ x₁ x₂ : Bool,
          (∑ y : Bool, Real.negMulLog (∑ x : Bool × Bool,
            if (x.1, bmcOutput x.1 x.2, x.2) = (x₁, y, x₂) then q.pmf x else 0)) =
          Real.negMulLog (q.pmf (x₁, x₂)) := by
        intro x₁ x₂
        rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
        · congr 1
          rw [Finset.sum_eq_single (x₁, x₂)]
          · simp
          · intro ⟨a, b⟩ _ hab; simp only [Prod.mk.injEq, ite_eq_right_iff]
            intro ⟨h1, _, h2⟩; exact absurd (Prod.ext h1 h2) hab
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          have h0 : ∑ x : Bool × Bool,
              (if (x.1, bmcOutput x.1 x.2, x.2) = (x₁, y, x₂) then q.pmf x else 0) = 0 :=
            Finset.sum_eq_zero fun ⟨a, b⟩ _ => by
              simp only [Prod.mk.injEq, ite_eq_right_iff]
              rintro ⟨rfl, hy', rfl⟩; exact absurd hy'.symm hy
          rw [h0, Real.negMulLog_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      convert hterm x₁ x₂ using 2 with y
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> rfl
    -- Match `J0` marginals:
    have hJ0_1 : J0.map ((fun t : Bool × F.outType q × Bool => (t.1, t.2.2)) ∘
        (fun t => (t.1, t.2.2, t.2.1))) = condGivenYFalse q hq :=
      tensionMarginal_condJointGivenYFalse F q hq
    have hJ0_2 : shannonEntropyNat (J0.map ((fun t : Bool × F.outType q × Bool => (t.2.1, t.2.2)) ∘
        (fun t => (t.1, t.2.2, t.2.1)))) =
        shannonEntropyNat (J0.map (fun t => (t.2.1, t.2.2))) := by
      have : J0.map ((fun t : Bool × F.outType q × Bool => (t.2.1, t.2.2)) ∘
          (fun t => (t.1, t.2.2, t.2.1))) =
          (J0.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodComm _ _) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    have hJ0_3 : J0.map ((fun t : Bool × F.outType q × Bool => t.2.2) ∘
        (fun t => (t.1, t.2.2, t.2.1))) = (condGivenYFalse q hq).snd := by
      apply probDist_ext; intro x₂
      simp only [ProbDist.snd, ProbDist.map, Function.comp_def, J0, condJointGivenYFalse, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · simp [← Finset.mul_sum, (F.kernel q x₁ x₂ false).sum_one]
      · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun b _ => by simp [hx₂']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq2 : q.map ((fun t : Bool × Bool × Bool => (t.2.1, t.2.2)) ∘
        (fun x => (x.1, bmcOutput x.1 x.2, x.2))) = q.map (fun x => (bmcOutput x.1 x.2, x.2)) := rfl
    have hJ0_4 : shannonEntropyNat (J0.map (fun t => (t.1, t.2.2, t.2.1))) = shannonEntropyNat J0 := by
      let e : Bool × Bool × F.outType q ≃ Bool × F.outType q × Bool :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact shannonEntropyNat_map_equiv e J0
    rw [hJ1, hJ2, hJ3, hJ4, hq1, hq2, hq3, hq4, hJ0_1, hJ0_2, hJ0_3, hJ0_4]
    rw [hEnt_X12, hEnt_X2YB, hEnt_XYB, hEnt_X2Y]
    ring
  -- Third identity: symmetric `I(X₂; Y, B | X₁) = I(X₂; Y | X₁) + m * I_{J0}(X₂; B | X₁)`
  have hid3 : condMutualInfo (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) =
      bmcRate2Ungenied q + m * (tensionTriple J0).2.1 := by
    dsimp only [bmcRate2Ungenied, tensionTriple, condMutualInfo]
    simp_rw [entropy_eq_entropy_nat_div_log2, probDist_map_comp]
    have hJ1 : shannonEntropyNat (J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.1, t.2.2)) ∘
        (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1)))) =
        shannonEntropyNat (J.map (fun t => (t.1, t.2.1))) := by
      have : J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.1, t.2.2)) ∘
          (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) =
          (J.map (fun t => (t.1, t.2.1))).map (Equiv.prodComm _ _) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    have hJ2 : shannonEntropyNat (J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.2.1, t.2.2)) ∘
        (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1)))) =
        shannonEntropyNat (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
      have : J.map ((fun t : Bool × (Bool × F.outType q) × Bool => (t.2.1, t.2.2)) ∘
          (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) =
          (J.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).map (Equiv.prodComm _ _) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    have hJ3 : J.map ((fun t : Bool × (Bool × F.outType q) × Bool => t.2.2) ∘
        (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) = q.fst := by
      apply probDist_ext; intro x₁
      simp only [ProbDist.fst, ProbDist.map, Function.comp_def, J, inducedCondJoint, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
        · simp [← Finset.mul_sum, (F.kernel q x₁ x₂ (bmcOutput x₁ x₂)).sum_one]
        · intro y _ hy; exact Finset.sum_eq_zero fun b _ => by simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₁' _ hx₁'
        exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun b _ => by simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJ4 : shannonEntropyNat (J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) =
        shannonEntropyNat (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) := by
      let e : Bool × Bool × (Bool × F.outType q) ≃ Bool × (Bool × F.outType q) × Bool :=
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have : J.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1)) =
          (J.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))).map e := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    have hq1 : shannonEntropyNat (q.map ((fun t : Bool × Bool × Bool => (t.1, t.2.2)) ∘
        (fun x => (x.2, bmcOutput x.1 x.2, x.1)))) = shannonEntropyNat q := by
      exact shannonEntropyNat_map_equiv (Equiv.prodComm Bool Bool) q
    have hq3 : q.map ((fun t : Bool × Bool × Bool => t.2.2) ∘
        (fun x => (x.2, bmcOutput x.1 x.2, x.1))) = q.fst := by
      apply probDist_ext; intro x₁
      simp only [ProbDist.fst, ProbDist.map, Function.comp_def, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · simp
      · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun x₂ _ => by simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq4 : shannonEntropyNat (q.map (fun x => (x.2, bmcOutput x.1 x.2, x.1))) = shannonEntropyNat q := by
      unfold shannonEntropyNat ProbDist.map
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ x₂ x₁ : Bool,
          (∑ y : Bool, Real.negMulLog (∑ x : Bool × Bool,
            if (x.2, bmcOutput x.1 x.2, x.1) = (x₂, y, x₁) then q.pmf x else 0)) =
          Real.negMulLog (q.pmf (x₁, x₂)) := by
        intro x₂ x₁
        rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
        · congr 1
          rw [Finset.sum_eq_single (x₁, x₂)]
          · simp
          · intro ⟨a, b⟩ _ hab; simp only [Prod.mk.injEq, ite_eq_right_iff]
            intro ⟨h2, _, h1⟩; exact absurd (Prod.ext h1 h2) hab
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          have h0 : ∑ x : Bool × Bool,
              (if (x.2, bmcOutput x.1 x.2, x.1) = (x₂, y, x₁) then q.pmf x else 0) = 0 :=
            Finset.sum_eq_zero fun ⟨a, b⟩ _ => by
              simp only [Prod.mk.injEq, ite_eq_right_iff]
              rintro ⟨rfl, hy', rfl⟩; exact absurd hy'.symm hy
          rw [h0, Real.negMulLog_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      convert hterm x₂ x₁ using 2 with y
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> rfl
    have hJ0_1 : shannonEntropyNat (J0.map ((fun t : Bool × F.outType q × Bool => (t.1, t.2.2)) ∘
        (fun t => (t.2.1, t.2.2, t.1)))) = shannonEntropyNat (condGivenYFalse q hq) := by
      have : J0.map ((fun t : Bool × F.outType q × Bool => (t.1, t.2.2)) ∘
          (fun t => (t.2.1, t.2.2, t.1))) = (tensionMarginal J0).map (Equiv.prodComm Bool Bool) := by
        unfold tensionMarginal; rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv, tensionMarginal_condJointGivenYFalse]
    have hJ0_2 : shannonEntropyNat (J0.map ((fun t : Bool × F.outType q × Bool => (t.2.1, t.2.2)) ∘
        (fun t => (t.2.1, t.2.2, t.1)))) =
        shannonEntropyNat (J0.map (fun t => (t.1, t.2.2))) := by
      have : J0.map ((fun t : Bool × F.outType q × Bool => (t.2.1, t.2.2)) ∘
          (fun t => (t.2.1, t.2.2, t.1))) =
          (J0.map (fun t => (t.1, t.2.2))).map (Equiv.prodComm _ _) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropyNat_map_equiv]
    have hJ0_3 : J0.map ((fun t : Bool × F.outType q × Bool => t.2.2) ∘
        (fun t => (t.2.1, t.2.2, t.1))) = (condGivenYFalse q hq).fst := by
      apply probDist_ext; intro x₁
      simp only [ProbDist.fst, ProbDist.map, Function.comp_def, J0, condJointGivenYFalse, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · refine Finset.sum_congr rfl fun x₂ _ => ?_
        simp [← Finset.mul_sum, (F.kernel q x₁ x₂ false).sum_one]
      · intro x₁' _ hx₁'
        exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun b _ => by simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq2 : q.map ((fun t : Bool × Bool × Bool => (t.2.1, t.2.2)) ∘
        (fun x => (x.2, bmcOutput x.1 x.2, x.1))) = q.map (fun x => (bmcOutput x.1 x.2, x.1)) := rfl
    have hJ0_4 : shannonEntropyNat (J0.map (fun t => (t.2.1, t.2.2, t.1))) = shannonEntropyNat J0 := by
      let e : Bool × Bool × F.outType q ≃ Bool × F.outType q × Bool :=
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact shannonEntropyNat_map_equiv e J0
    rw [hJ1, hJ2, hJ3, hJ4, hq1, hq2, hq3, hq4, hJ0_1, hJ0_2, hJ0_3, hJ0_4]
    rw [hEnt_X12, hEnt_X1YB, hEnt_XYB, hEnt_X1Y]
    ring
  exact ⟨hid1, hid2, hid3⟩

/-- **Theorem 2 (`thm:adaptive_binary`)**: Binary reduction of finite-alphabet adaptive parallel
channels on the BMC. For every finite-alphabet adaptive parallel channel `F`, there exists a
binary adaptive parallel channel `F'` such that `R_DB(F') ⊆ R_DB(F)`. -/
theorem adaptive_parallel_binary_reduction (F : AdaptiveParallelChannel) :
    ∃ F' : AdaptiveParallelChannel, F'.IsBinary ∧ R_DB F' ⊆ R_DB F := by
  -- For each `q`, construct the dominating binary kernel `K' q : Bool → Bool → Bool → ProbDist Bool`
  have hex_kern : ∀ q : ProbDist (Bool × Bool),
      ∃ K : Bool → Bool → Bool → ProbDist Bool,
        let Fq := mkBinaryAdaptiveParallelChannel (fun _ => K)
        condMutualInfo ((inducedCondJoint Fq q).map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) ≤
          condMutualInfo ((inducedCondJoint F q).map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) ∧
        condMutualInfo ((inducedCondJoint Fq q).map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) ≤
          condMutualInfo ((inducedCondJoint F q).map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) ∧
        condMutualInfo ((inducedCondJoint Fq q).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) ≤
          condMutualInfo ((inducedCondJoint F q).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) := by
    intro q
    by_cases hq1 : q.pmf (true, true) < 1
    · -- Non-degenerate case: apply Theorem 1 (`binary_tension_domination_point`) to `condJointGivenYFalse F q hq1`
      let J0 := condJointGivenYFalse F q hq1
      obtain ⟨J', hmarg', hd1, hd2, hd3⟩ := binary_tension_domination_point J0
      rw [tensionMarginal_condJointGivenYFalse] at hmarg'
      obtain ⟨κ, hκ, hJ'⟩ := exists_binKernel_of_joint (condGivenYFalse q hq1) J' hmarg'
      let K : Bool → Bool → Bool → ProbDist Bool := fun x₁ x₂ y =>
        if y = false then
          let p0 : ℝ := match x₁, x₂ with
            | false, false => κ 0
            | false, true  => κ 1
            | true, false  => κ 2
            | true, true   => κ 3
          have hp0 : 0 ≤ p0 ∧ p0 ≤ 1 := by
            cases x₁ <;> cases x₂ <;> exact hκ _ (Set.mem_univ _)
          ProbDist.bernoulli (1 - p0) (sub_nonneg.mpr hp0.2) (by linarith [hp0.1])
        else
          ProbDist.bernoulli 0 le_rfl zero_le_one
      refine ⟨K, ?_⟩
      dsimp only
      let Fq := mkBinaryAdaptiveParallelChannel (fun _ => K)
      obtain ⟨hF1, hF2, hF3⟩ := inducedCondJoint_scaling F q hq1
      obtain ⟨hFq1, hFq2, hFq3⟩ := inducedCondJoint_scaling Fq q hq1
      have hJ0_eq : condJointGivenYFalse Fq q hq1 = J' := by
        rw [← hJ']
        apply probDist_ext; intro ⟨a, b, z⟩
        unfold condJointGivenYFalse jointFromBinKernel Fq mkBinaryAdaptiveParallelChannel K
        simp only [↓reduceIte, ProbDist.bernoulli]
        cases a <;> cases b <;> cases z <;> simp
      have hm_nn : 0 ≤ 1 - q.pmf (true, true) := sub_nonneg.mpr hq1.le
      rw [hFq1, hFq2, hFq3, hF1, hF2, hF3, hJ0_eq]
      exact ⟨mul_le_mul_of_nonneg_left hd3 hm_nn,
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hd1 hm_nn),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hd2 hm_nn)⟩
    · -- Degenerate case `q(1,1) = 1`: deterministic `B' = false` gives all three CMI = 0!
      have hq_eq : q.pmf (true, true) = 1 := le_antisymm (probDist_pmf_le_one q _) (not_lt.mp hq1)
      let K : Bool → Bool → Bool → ProbDist Bool := fun _ _ _ => ProbDist.bernoulli 0 le_rfl zero_le_one
      refine ⟨K, ?_⟩
      dsimp only
      let Fq := mkBinaryAdaptiveParallelChannel (fun _ => K)
      let Jq : ProbDist (Bool × Bool × Bool × Bool) := inducedCondJoint Fq q
      -- Point-mass distributions have shannonEntropy 0, so all three `condMutualInfo` for `Fq` equal 0!
      have hent_point : ∀ {α : Type} [Fintype α] (D : ProbDist α) (a₀ : α),
          D.pmf a₀ = 1 → shannonEntropy D = 0 := by
        intro α _ D a₀ ha₀
        rw [entropy_eq_entropy_nat_div_log2_top]
        have h0 : shannonEntropyNat D = 0 := by
          unfold shannonEntropyNat
          rw [Finset.sum_eq_single a₀]
          · simp [ha₀]
          · intro a _ ha
            have hza : D.pmf a = 0 := by
              have hle : D.pmf a₀ + D.pmf a ≤ 1 := by
                have hpair : ∑ x ∈ ({a₀, a} : Finset α), D.pmf x ≤ ∑ x : α, D.pmf x :=
                  Finset.sum_le_univ_sum_of_nonneg D.nonneg
                rw [Finset.sum_pair ha.symm, D.sum_one] at hpair; exact hpair
              linarith [D.nonneg a]
            simp [hza]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, zero_div]
      have hJ_pmf : Jq.pmf (true, true, true, false) = 1 := by
        simp [Jq, inducedCondJoint, Fq, mkBinaryAdaptiveParallelChannel, K, bmcOutput, hq_eq,
          ProbDist.bernoulli]
      have hmap_pt : ∀ {α : Type} [Fintype α] (f : Bool × Bool × Bool × Fq.outType q → α),
          ((inducedCondJoint Fq q).map f).pmf (f (true, true, true, false)) = 1 := by
        intro α _ f
        have hge : (1 : ℝ) ≤ ((inducedCondJoint Fq q).map f).pmf (f (true, true, true, false)) := by
          have hJ_pmf' : (inducedCondJoint Fq q).pmf (true, true, true, false) = 1 := hJ_pmf
          rw [← hJ_pmf']
          simp only [ProbDist.map]
          have h0 : ∀ x : Bool × Bool × Bool × Fq.outType q, x ∈ Finset.univ →
              0 ≤ (if f x = f (true, true, true, false) then (inducedCondJoint Fq q).pmf x else 0) :=
            fun x _ => by split_ifs <;> [exact (inducedCondJoint Fq q).nonneg x; exact le_rfl]
          have h1 := Finset.single_le_sum h0 (Finset.mem_univ (true, true, true, false))
          have h2 : (inducedCondJoint Fq q).pmf (true, true, true, false) =
              if f (true, true, true, false) = f (true, true, true, false) then
                (inducedCondJoint Fq q).pmf (true, true, true, false) else 0 := by
            simp
          exact h2.le.trans h1
        exact le_antisymm (probDist_pmf_le_one _ _) hge
      have hcmi_zero : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
          (f : Bool × Bool × Bool × Fq.outType q → α × β × γ),
          condMutualInfo ((inducedCondJoint Fq q).map f) = 0 := by
        intro α β γ _ _ _ f
        dsimp only [condMutualInfo]
        simp only [probDist_map_comp]
        rw [hent_point _ _ (hmap_pt ((fun t : α × β × γ => (t.1, t.2.2)) ∘ f)),
          hent_point _ _ (hmap_pt ((fun t : α × β × γ => (t.2.1, t.2.2)) ∘ f)),
          hent_point _ _ (hmap_pt ((fun t : α × β × γ => t.2.2) ∘ f)),
          hent_point _ _ (hmap_pt f)]
        ring
      rw [hcmi_zero, hcmi_zero, hcmi_zero]
      exact ⟨condMutualInfo_nonneg _, condMutualInfo_nonneg _, condMutualInfo_nonneg _⟩
  choose K' hK' using hex_kern
  let F' := mkBinaryAdaptiveParallelChannel K'
  refine ⟨F', mkBinaryAdaptiveParallelChannel_isBinary K', ?_⟩
  rintro R ⟨hR1, hR2, k, P, hdb, hrate1, hrate2⟩
  refine ⟨hR1, hR2, k, P, ?_, ?_, ?_⟩
  · -- `dbInputDep P ≤ dbResidualDep F' P ≤ dbResidualDep F P`
    refine hdb.trans ?_
    unfold dbResidualDep
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (auxWeight_nonneg P u)
    exact (hK' (conditionalInputDist P u)).1
  · -- `R.1 ≤ min (dbRate1Cond F' P) _ ≤ min (dbRate1Cond F P) _`
    refine hrate1.trans (min_le_min_right _ ?_)
    unfold dbRate1Cond
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (auxWeight_nonneg P u)
    exact (hK' (conditionalInputDist P u)).2.1
  · -- `R.2 ≤ min (dbRate2Cond F' P) _ ≤ min (dbRate2Cond F P) _`
    refine hrate2.trans (min_le_min_right _ ?_)
    unfold dbRate2Cond
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (auxWeight_nonneg P u)
    exact (hK' (conditionalInputDist P u)).2.2

/-- Immediate corollary of Theorem 2: intersecting `R_DB(F)` over all finite-alphabet adaptive
parallel channels yields the exact same outer region as intersecting over binary adaptive
parallel channels. -/
theorem iInter_R_DB_eq_binary :
    (⋂ F : AdaptiveParallelChannel, R_DB F) =
    (⋂ F : { F : AdaptiveParallelChannel // F.IsBinary }, R_DB F.1) := by
  ext R
  simp only [Set.mem_iInter, Subtype.forall]
  constructor
  · intro h F _; exact h F
  · intro h F
    obtain ⟨F', hF'bin, hsub⟩ := adaptive_parallel_binary_reduction F
    exact hsub (h F' hF'bin)

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
