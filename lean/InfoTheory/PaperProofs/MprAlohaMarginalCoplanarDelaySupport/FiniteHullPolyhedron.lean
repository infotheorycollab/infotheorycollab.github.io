import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Finite convex hulls admit finite linear inequality descriptions by elimination of the
nonnegative barycentric weights. -/

noncomputable section

open Set Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Eliminate a single scalar from finitely many linear inequalities. -/
private theorem exists_scalar_le_iff {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ i, a i * t ≤ b i) ↔
      (∀ i, a i = 0 → 0 ≤ b i) ∧
      ∀ i j, a i < 0 → 0 < a j → b i / a i ≤ b j / a j := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi => by simpa [hi] using ht i, fun i j hi hj => ?_⟩
    exact ((div_le_iff_of_neg hi).2 (by simpa [mul_comm] using ht i)).trans
      ((le_div_iff₀ hj).2 (by simpa [mul_comm] using ht j))
  · rintro ⟨hz, hbounds⟩
    let low := univ.filter fun i => a i < 0
    let high := univ.filter fun i => 0 < a i
    by_cases hl : low.Nonempty
    · obtain ⟨i, hi, hmax⟩ := low.exists_max_image (fun j => b j / a j) hl
      have hi' : a i < 0 := (mem_filter.mp hi).2
      refine ⟨b i / a i, fun j => ?_⟩
      rcases lt_trichotomy (a j) 0 with hj | hj | hj
      · have h := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
        simpa [mul_comm] using (div_le_iff_of_neg hj).1 h
      · simpa [hj] using hz j hj
      · simpa [mul_comm] using (le_div_iff₀ hj).1 (hbounds i j hi' hj)
    · by_cases hh : high.Nonempty
      · obtain ⟨i, _, hmin⟩ := high.exists_min_image (fun j => b j / a j) hh
        refine ⟨b i / a i, fun j => ?_⟩
        rcases lt_trichotomy (a j) 0 with hj | hj | hj
        · exact (hl ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim
        · simpa [hj] using hz j hj
        · have h := hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)
          simpa [mul_comm] using (le_div_iff₀ hj).1 h
      · refine ⟨0, fun j => ?_⟩
        rcases lt_trichotomy (a j) 0 with hj | hj | hj
        · exact (hl ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim
        · simpa using hz j hj
        · exact (hh ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim

private theorem exists_scalar_le_sum_iff {ι : Type*} [Fintype ι]
    (a b l : ι → ℝ) :
    (∃ t : ℝ, ∀ i, l i + a i * t ≤ b i) ↔
      (∀ i, a i = 0 → l i ≤ b i) ∧
      ∀ i j, a i < 0 → 0 < a j →
        l j / a j - l i / a i ≤ b j / a j - b i / a i := by
  have heq : (∃ t : ℝ, ∀ i, l i + a i * t ≤ b i) ↔
      (∃ t : ℝ, ∀ i, a i * t ≤ b i - l i) := by
    exact exists_congr fun t => forall_congr' fun i => by
      constructor <;> intro hi <;> linarith only [hi]
  rw [heq, exists_scalar_le_iff]
  simp only [sub_nonneg, sub_div]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => by
    constructor <;> intro h hi hj <;> have := h hi hj <;> linarith

/-- Projection of a finite linear system along finitely many real coordinates. -/
theorem isPolyhedron_exists_fin {N n m : ℕ} (c : Fin m → Fin N → ℝ)
    (d : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    IsPolyhedron {x : Fin N → ℝ | ∃ y : Fin n → ℝ, ∀ i : Fin m,
      (∑ k, c i k * x k) + (∑ k, d i k * y k) ≤ b i} := by
  induction n generalizing m with
  | zero =>
    refine ⟨m, c, b, ?_⟩
    ext x
    change (∃ y : Fin 0 → ℝ, ∀ i : Fin m, _) ↔ _
    constructor
    · rintro ⟨y, hy⟩
      simpa using hy
    · intro hx
      exact ⟨Fin.elim0, by simpa using hx⟩
  | succ n ih =>
    classical
    let a (i : Fin m) := d i 0
    let J := Fin m ⊕ (Fin m × Fin m)
    let scale (f : Fin m → ℝ) (j : J) : ℝ :=
      Sum.elim (fun i => if a i = 0 then f i else 0)
        (fun ij => if a ij.1 < 0 ∧ 0 < a ij.2
          then f ij.2 / a ij.2 - f ij.1 / a ij.1 else 0) j
    let e := Fintype.equivFin J
    let c' (j : Fin (Fintype.card J)) (k : Fin N) := scale (fun i => c i k) (e.symm j)
    let d' (j : Fin (Fintype.card J)) (k : Fin n) := scale (fun i => d i k.succ) (e.symm j)
    let b' (j : Fin (Fintype.card J)) := scale b (e.symm j)
    convert ih c' d' b' using 1
    ext x
    change (∃ y : Fin (n+1) → ℝ, ∀ i : Fin m, _) ↔
      (∃ y : Fin n → ℝ, ∀ j : Fin (Fintype.card J), _)
    let l (y : Fin n → ℝ) (i : Fin m) :=
      (∑ k, c i k * x k) + (∑ k, d i k.succ * y k)
    have hsplit : (∃ y : Fin (n+1) → ℝ, ∀ i : Fin m,
        (∑ k, c i k * x k) + (∑ k, d i k * y k) ≤ b i) ↔
        (∃ y : Fin n → ℝ, ∃ t : ℝ, ∀ i, l y i + a i * t ≤ b i) := by
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨fun k => y k.succ, y 0, fun i => ?_⟩
        specialize hy i
        rw [Fin.sum_univ_succ] at hy
        dsimp [l, a]
        linarith only [hy]
      · rintro ⟨y, t, hy⟩
        refine ⟨Fin.cons t y, fun i => ?_⟩
        specialize hy i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        dsimp [l, a] at hy
        linarith only [hy]
    rw [hsplit]
    apply exists_congr
    intro y
    rw [exists_scalar_le_sum_iff]
    have hlinear {ι : Type} [Fintype ι] (f g z : ι → ℝ) (b₁ b₂ : ℝ) :
        (∑ k, (f k / b₁ - g k / b₂) * z k) =
          (∑ k, f k * z k) / b₁ - (∑ k, g k * z k) / b₂ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
    have heval (j : J) :
        (∑ k, scale (fun i => c i k) j * x k) +
            (∑ k, scale (fun i => d i k.succ) j * y k) = scale (l y) j := by
      cases j with
      | inl i =>
        by_cases h : a i = 0 <;> simp [scale, h, l]
      | inr ij =>
        by_cases h : a ij.1 < 0 ∧ 0 < a ij.2
        · simp only [scale, Sum.elim_inr, if_pos h, l, add_div, hlinear]
          ring
        · simp [scale, h, l]
    have hrewrite :
        (∀ j : Fin (Fintype.card J), (∑ k, c' j k * x k) + (∑ k, d' j k * y k) ≤ b' j) ↔
        ∀ j : J, scale (l y) j ≤ scale b j := by
      simp only [c', d', b', heval]
      exact (e.symm.surjective.forall (p := fun j : J => scale (l y) j ≤ scale b j)).symm
    rw [hrewrite]
    constructor
    · rintro ⟨hzero, hpair⟩ j
      cases j with
      | inl i =>
        by_cases h : a i = 0
        · simpa [scale, h] using hzero i h
        · simp [scale, h]
      | inr ij =>
        by_cases h : a ij.1 < 0 ∧ 0 < a ij.2
        · simpa [scale, h] using hpair ij.1 ij.2 h.1 h.2
        · simp [scale, h]
    · intro h
      refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
      · simpa [scale, hi] using h (Sum.inl i)
      · simpa [scale, hi, hj] using h (Sum.inr (i, j))

/-- The convex hull of a finite set of points in `ℝ^N` is a polyhedron. -/
theorem isPolyhedron_convexHull_finite {N : ℕ} {s : Set (Fin N → ℝ)} (hs : s.Finite) :
    IsPolyhedron (convexHull ℝ s) := by
  classical
  letI : Fintype s := hs.fintype
  let e := Fintype.equivFin s
  let v (k : Fin (Fintype.card s)) : Fin N → ℝ := (e.symm k).1
  let n := Fintype.card s
  have hsum {M : Type} [AddCommMonoid M] (f : (Fin N → ℝ) → M) :
      (∑ k : Fin n, f (v k)) = ∑ y ∈ hs.toFinset, f y := by
    apply Finset.sum_bij (fun k _ => v k)
    · exact fun k _ => hs.mem_toFinset.mpr (e.symm k).2
    · intro i _ j _ hij
      exact e.symm.injective (Subtype.ext hij)
    · intro y hy
      exact ⟨e ⟨y, hs.mem_toFinset.mp hy⟩, mem_univ _, by simp [v]⟩
    · intro k _
      rfl
  have hweights (x : Fin N → ℝ) :
      x ∈ convexHull ℝ s ↔ ∃ w : Fin n → ℝ,
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧ (∑ k, w k • v k) = x := by
    rw [← hs.coe_toFinset, Finset.mem_convexHull']
    constructor
    · rintro ⟨w, hn, h1, hval⟩
      exact ⟨fun k => w (v k), fun k => hn _ (hs.mem_toFinset.mpr (e.symm k).2),
        (hsum w).trans h1, (hsum (M := Fin N → ℝ) (fun y => w y • y)).trans hval⟩
    · rintro ⟨w, hn, h1, hval⟩
      exact Finset.mem_convexHull'.mp
        (mem_convexHull_of_exists_fintype w v hn h1
          (fun k => hs.mem_toFinset.mpr (e.symm k).2) hval)
  let J := (Fin n ⊕ Bool) ⊕ (Fin N × Bool)
  let r := Fintype.equivFin J
  let xc (j : J) (k : Fin N) : ℝ := match j with
    | .inl _ => 0
    | .inr (i, sign) => if k = i then if sign then 1 else -1 else 0
  let yc (j : J) (k : Fin n) : ℝ := match j with
    | .inl (.inl i) => if k = i then -1 else 0
    | .inl (.inr sign) => if sign then 1 else -1
    | .inr (i, sign) => if sign then -v k i else v k i
  let b (j : J) : ℝ := match j with
    | .inl (.inr sign) => if sign then 1 else -1
    | _ => 0
  have hp := isPolyhedron_exists_fin (xc ∘ r.symm) (yc ∘ r.symm) (b ∘ r.symm)
  convert hp using 1
  ext x
  rw [hweights]
  change (∃ w : Fin n → ℝ, _) ↔ (∃ w : Fin n → ℝ, ∀ j, _)
  apply exists_congr
  intro w
  have hrows :
      (∀ j : Fin (Fintype.card J),
          (∑ k, xc (r.symm j) k * x k) + (∑ k, yc (r.symm j) k * w k) ≤ b (r.symm j)) ↔
      ∀ j : J, (∑ k, xc j k * x k) + (∑ k, yc j k * w k) ≤ b j :=
    (r.symm.surjective.forall
      (p := fun j : J => (∑ k, xc j k * x k) + (∑ k, yc j k * w k) ≤ b j)).symm
  simp only [Function.comp_apply, hrows]
  constructor
  · rintro ⟨hn, hone, heq⟩ j
    rcases j with (i | sign) | ⟨i, sign⟩
    · simp [xc, yc, b, Finset.sum_ite_eq', hn i]
    · cases sign <;> simp [xc, yc, b, Finset.sum_neg_distrib, hone]
    · have hei := congrFun heq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hei
      cases sign <;> simp [xc, yc, b, Finset.sum_ite_eq', Finset.sum_neg_distrib] <;>
        simp_rw [mul_comm (v _ _) (w _)] <;> linarith
  · intro h
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simpa [xc, yc, b, Finset.sum_ite_eq'] using h (.inl (.inl i))
    · have h₁ := h (.inl (.inr true))
      have h₂ := h (.inl (.inr false))
      simp [xc, yc, b, Finset.sum_neg_distrib] at h₁ h₂
      linarith
    · ext i
      have h₁ := h (.inr (i, true))
      have h₂ := h (.inr (i, false))
      simp [xc, yc, b, Finset.sum_ite_eq', Finset.sum_neg_distrib] at h₁ h₂
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_comm (w _) (v _ _)]
      linarith

open Lean Elab Command in
run_cmd do
  for declaration in #[``isPolyhedron_exists_fin, ``isPolyhedron_convexHull_finite] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
