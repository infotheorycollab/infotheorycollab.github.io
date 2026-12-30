import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 3: Contra-Polymatroid Minkowski Sum and Forward Axis Restriction

Formalizes Lemma 3 (`lem:edmonds`) of *Rate Regions of Concurrent Collective Communication
on Torus Networks*:
1. For any monotone, supermodular set function `g : Finset (Fin d) → ℝ` with `g ∅ = 0`, its
   contra-polymatroid `Q(g) = { u ≥ 0 | ∀ J, ∑_{r ∈ J} u_r ≥ g(J) }` equals
   `conv { u*(g, σ) : σ ∈ S_d } + ℝ_+^d`, where `u*(g, σ)` is the greedy vertex.
2. For nonnegative scalars `α_1, ..., α_K` not all zero,
   `∑_k α_k Q(g_k) = Q(∑_k α_k g_k)`.
3. For any nonempty axis subset `S ⊆ [d]` and axis lengths `m_r ≥ 1`,
   `g_S(J) = (M_{J ∩ S} - 1) / M_S` is monotone, supermodular, with `g_S(∅) = 0`, and its greedy
   vertex `u*(g_S, σ)` is zero outside `S` and equals `(m_{π_s} - 1) / ∏_{t=1}^s m_{π_t}`
   along the order-preserving (forward) restriction `π` of `σ` to `S`.
-/

open scoped BigOperators Pointwise

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-- A set function `g : Finset (Fin d) → ℝ` is a contra-polymatroid rank function if
    `g ∅ = 0`, `g` is monotone, and `g` is supermodular. -/
structure IsSupermodularRank {d : ℕ} (g : Finset (Fin d) → ℝ) : Prop where
  empty : g ∅ = 0
  mono : Monotone g
  supermod : ∀ A B : Finset (Fin d), g A + g B ≤ g (A ∪ B) + g (A ∩ B)

/-- The contra-polymatroid `Q(g) = { u ∈ ℝ_+^d : ∑_{r ∈ J} u_r ≥ g(J) ∀ J }`. -/
def contraPolymatroid {d : ℕ} (g : Finset (Fin d) → ℝ) : Set (Fin d → ℝ) :=
  { u | (∀ r, 0 ≤ u r) ∧ ∀ J : Finset (Fin d), g J ≤ ∑ r ∈ J, u r }

/-- Suffix set `T_j(σ) = { σ(i) : i ≥ j }` (0-indexed: `j = 0` is `univ`, `j = d` is `∅`). -/
def permSuffix {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun r => j ≤ (σ.symm r).val)

/-- Greedy vertex `u*(g, σ)` defined by `u*_{σ(j)} = g(T_j(σ)) - g(T_{j+1}(σ))`. -/
def greedyVertex {d : ℕ} (g : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d)) : Fin d → ℝ :=
  fun r => g (permSuffix σ (σ.symm r).val) - g (permSuffix σ ((σ.symm r).val + 1))

lemma permSuffix_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permSuffix σ 0 = Finset.univ := by
  ext r; simp [permSuffix]

lemma permSuffix_self {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permSuffix σ d = ∅ := by
  ext r; simp only [permSuffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_le]
  exact (σ.symm r).isLt

lemma permSuffix_succ_subset {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : ℕ) :
    permSuffix σ (j + 1) ⊆ permSuffix σ j := by
  intro r hr
  simp only [permSuffix, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  omega

lemma permSuffix_eq_insert {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    permSuffix σ j.val = insert (σ j) (permSuffix σ (j.val + 1)) := by
  ext r
  simp only [permSuffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · left
      have : σ.symm r = j := Fin.ext heq.symm
      exact (σ.symm_apply_eq.mp this)
    · right; omega
  · rintro (rfl | h)
    · simp
    · omega

lemma permSuffix_notMem_succ {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    σ j ∉ permSuffix σ (j.val + 1) := by
  simp [permSuffix]

lemma greedyVertex_apply_perm {d : ℕ} (g : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d))
    (j : Fin d) :
    greedyVertex g σ (σ j) = g (permSuffix σ j.val) - g (permSuffix σ (j.val + 1)) := by
  simp [greedyVertex]

lemma sum_greedyVertex_permSuffix {d : ℕ} (g : Finset (Fin d) → ℝ) (hg0 : g ∅ = 0)
    (σ : Equiv.Perm (Fin d)) (k : ℕ) (hk : k ≤ d) :
    ∑ r ∈ permSuffix σ k, greedyVertex g σ r = g (permSuffix σ k) := by
  -- Induction on `d - k`
  induction h : d - k generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    simp [permSuffix_self, hg0]
  | succ m ih =>
    have hklt : k < d := by omega
    let j : Fin d := ⟨k, hklt⟩
    have hins : permSuffix σ k = insert (σ j) (permSuffix σ (k + 1)) :=
      permSuffix_eq_insert σ j
    have hnot : σ j ∉ permSuffix σ (k + 1) := permSuffix_notMem_succ σ j
    rw [hins, Finset.sum_insert hnot, ih (k + 1) (by omega) (by omega)]
    have hgv : greedyVertex g σ (σ j) = g (permSuffix σ k) - g (permSuffix σ (k + 1)) :=
      greedyVertex_apply_perm g σ j
    rw [hgv, ← hins]
    ring

/-- Every greedy vertex `u*(g, σ)` belongs to the contra-polymatroid `Q(g)`. -/
theorem greedyVertex_mem_contraPolymatroid {d : ℕ} {g : Finset (Fin d) → ℝ}
    (hg : IsSupermodularRank g) (σ : Equiv.Perm (Fin d)) :
    greedyVertex g σ ∈ contraPolymatroid g := by
  refine ⟨fun r => ?_, fun J => ?_⟩
  · unfold greedyVertex
    exact sub_nonneg.mpr (hg.mono (permSuffix_succ_subset σ _))
  · -- Prove by induction on `d - k` that `g (J ∩ permSuffix σ k) ≤ ∑ r ∈ J ∩ permSuffix σ k, u*(r)`.
    have haux : ∀ k ≤ d,
        g (J ∩ permSuffix σ k) ≤ ∑ r ∈ J ∩ permSuffix σ k, greedyVertex g σ r := by
      intro k hk
      induction h : d - k generalizing k with
      | zero =>
        have hkd : k = d := by omega
        subst hkd
        simp [permSuffix_self, hg.empty]
      | succ m ih =>
        have hklt : k < d := by omega
        let j : Fin d := ⟨k, hklt⟩
        have ih' := ih (k + 1) (by omega) (by omega)
        have hins : permSuffix σ k = insert (σ j) (permSuffix σ (k + 1)) :=
          permSuffix_eq_insert σ j
        have hnot : σ j ∉ permSuffix σ (k + 1) := permSuffix_notMem_succ σ j
        by_cases hmem : σ j ∈ J
        · have hJins : J ∩ permSuffix σ k = insert (σ j) (J ∩ permSuffix σ (k + 1)) := by
            ext x
            simp only [Finset.mem_inter, hins, Finset.mem_insert]
            constructor
            · rintro ⟨hxJ, rfl | hx⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxJ, hx⟩
            · rintro (rfl | ⟨hxJ, hx⟩)
              · exact ⟨hmem, Or.inl rfl⟩
              · exact ⟨hxJ, Or.inr hx⟩
          have hJnot : σ j ∉ J ∩ permSuffix σ (k + 1) := fun h => hnot (Finset.mem_inter.mp h).2
          have hunion : (J ∩ permSuffix σ k) ∪ permSuffix σ (k + 1) = permSuffix σ k := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, hins, Finset.mem_insert]
            constructor
            · rintro (⟨_, h⟩ | h)
              · exact h
              · exact Or.inr h
            · rintro (rfl | h)
              · exact Or.inl ⟨hmem, Or.inl rfl⟩
              · exact Or.inr h
          have hinter : (J ∩ permSuffix σ k) ∩ permSuffix σ (k + 1) = J ∩ permSuffix σ (k + 1) := by
            ext x
            simp only [Finset.mem_inter, hins, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hxJ, _⟩, hx⟩; exact ⟨hxJ, hx⟩
            · rintro ⟨hxJ, hx⟩; exact ⟨⟨hxJ, Or.inr hx⟩, hx⟩
          have hsup := hg.supermod (J ∩ permSuffix σ k) (permSuffix σ (k + 1))
          rw [hunion, hinter] at hsup
          have hgv : greedyVertex g σ (σ j) = g (permSuffix σ k) - g (permSuffix σ (k + 1)) :=
            greedyVertex_apply_perm g σ j
          calc g (J ∩ permSuffix σ k)
              ≤ (g (permSuffix σ k) - g (permSuffix σ (k + 1))) + g (J ∩ permSuffix σ (k + 1)) := by
                linarith
            _ ≤ (g (permSuffix σ k) - g (permSuffix σ (k + 1))) +
                  ∑ r ∈ J ∩ permSuffix σ (k + 1), greedyVertex g σ r :=
                add_le_add le_rfl ih'
            _ = ∑ r ∈ J ∩ permSuffix σ k, greedyVertex g σ r := by
                rw [hJins, Finset.sum_insert hJnot, hgv]
        · have hJeq : J ∩ permSuffix σ k = J ∩ permSuffix σ (k + 1) := by
            ext x
            simp only [Finset.mem_inter, hins, Finset.mem_insert]
            constructor
            · rintro ⟨hxJ, rfl | hx⟩
              · exact absurd hxJ hmem
              · exact ⟨hxJ, hx⟩
            · rintro ⟨hxJ, hx⟩; exact ⟨hxJ, Or.inr hx⟩
          rw [hJeq]
          exact ih'
    have h0 := haux 0 (Nat.zero_le d)
    simpa [permSuffix_zero] using h0

/-- Abel summation identity along a permutation `σ`. -/
private lemma abel_sum_perm {d : ℕ} (w u : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ∑ r : Fin d, w r * u r =
      ∑ j : Fin d,
        (w (σ j) - (if h : j.val = 0 then 0 else w (σ ⟨j.val - 1, by omega⟩))) *
          (∑ r ∈ permSuffix σ j.val, u r) := by
  -- Expand RHS: each `u (σ i)` appears in `permSuffix σ j` for `j ≤ i`, telescoping to `w (σ i)`.
  have h1 : ∀ j : Fin d, ∑ r ∈ permSuffix σ j.val, u r =
      ∑ i : Fin d, if j.val ≤ i.val then u (σ i) else 0 := by
    intro j
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => σ.symm r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [permSuffix, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h; exact σ.symm.injective h
    · intro i hi
      refine ⟨σ i, ?_, σ.symm_apply_apply i⟩
      simp only [permSuffix, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro r _; simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∑ j : Fin d,
      (w (σ j) - if h : j.val = 0 then 0 else w (σ ⟨j.val - 1, by omega⟩)) *
        (if j.val ≤ i.val then u (σ i) else 0) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val ≤ i.val),
        (w (σ j) - if h : j.val = 0 then 0 else w (σ ⟨j.val - 1, by omega⟩))) * u (σ i) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hterm]
  congr 1
  -- Telescope ∑_{j ≤ i} (w(σ j) - w(σ(j-1))) = w(σ i)
  have htelesc : ∀ (k : ℕ) (hk : k < d),
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val ≤ k),
        (w (σ j) - if h : j.val = 0 then 0 else w (σ ⟨j.val - 1, by omega⟩)) =
      w (σ ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin d => j.val ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp
    | succ k ih =>
      intro hk
      have hk' : k < d := by omega
      have hfilt : Finset.univ.filter (fun j : Fin d => j.val ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin d => j.val ≤ k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.val ≤ k) := by
        simp
      rw [hfilt, Finset.sum_insert hnot, ih hk']
      simp
  exact (htelesc i.val i.isLt).symm

/-- Greedy minimization over `Q(g)`: for `w ≥ 0` sorted in non-decreasing order by `σ`,
    `u*(g, σ)` minimizes `∑ w_r u_r` over `u ∈ Q(g)`. -/
theorem greedyVertex_minimizes {d : ℕ} {g : Finset (Fin d) → ℝ} (hg : IsSupermodularRank g)
    {w : Fin d → ℝ} (hw : ∀ r, 0 ≤ w r) (σ : Equiv.Perm (Fin d))
    (hsort : Monotone (w ∘ σ)) {u : Fin d → ℝ} (hu : u ∈ contraPolymatroid g) :
    ∑ r : Fin d, w r * greedyVertex g σ r ≤ ∑ r : Fin d, w r * u r := by
  rw [abel_sum_perm w (greedyVertex g σ) σ, abel_sum_perm w u σ]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sum_greedyVertex_permSuffix g hg.empty σ j.val (le_of_lt j.isLt)]
  have hcoeff : 0 ≤ w (σ j) - if h : j.val = 0 then 0 else w (σ ⟨j.val - 1, by omega⟩) := by
    split_ifs with h0
    · simpa using hw (σ j)
    · have hle : (⟨j.val - 1, by omega⟩ : Fin d) ≤ j :=
        Fin.le_def.mpr (Nat.sub_le _ _)
      exact sub_nonneg.mpr (hsort hle)
  exact mul_le_mul_of_nonneg_left (hu.2 (permSuffix σ j.val)) hcoeff

/-- The nonnegative orthant `ℝ_+^d`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := { v | ∀ r, 0 ≤ v r }

/-- Every point of `Q(g)` lies in `conv { u*(g, σ) : σ ∈ S_d } + ℝ_+^d`, and conversely. -/
theorem contraPolymatroid_eq_convexHull_add_nonneg {d : ℕ} {g : Finset (Fin d) → ℝ}
    (hg : IsSupermodularRank g) :
    contraPolymatroid g =
      convexHull ℝ (Set.range (greedyVertex g)) + nonnegOrthant d := by
  let Kset : Set (Fin d → ℝ) := convexHull ℝ (Set.range (greedyVertex g))
  let C : Set (Fin d → ℝ) := Kset + nonnegOrthant d
  have hC_sub : C ⊆ contraPolymatroid g := by
    rintro _ ⟨x, hx, v, hv, rfl⟩
    have hQ_conv : Convex ℝ (contraPolymatroid g) := by
      intro a ha b hb s t hs ht hst
      refine ⟨fun r => ?_, fun J => ?_⟩
      · exact add_nonneg (mul_nonneg hs (ha.1 r)) (mul_nonneg ht (hb.1 r))
      · calc g J = s * g J + t * g J := by rw [← add_mul, hst, one_mul]
          _ ≤ s * (∑ r ∈ J, a r) + t * (∑ r ∈ J, b r) :=
              add_le_add (mul_le_mul_of_nonneg_left (ha.2 J) hs)
                (mul_le_mul_of_nonneg_left (hb.2 J) ht)
          _ = ∑ r ∈ J, (s • a + t • b) r := by
              simp [Finset.mul_sum, Finset.sum_add_distrib]
    have hxQ : x ∈ contraPolymatroid g := by
      have hrange : Set.range (greedyVertex g) ⊆ contraPolymatroid g := by
        rintro _ ⟨σ, rfl⟩; exact greedyVertex_mem_contraPolymatroid hg σ
      exact convexHull_min hrange hQ_conv hx
    refine ⟨fun r => add_nonneg (hxQ.1 r) (hv r), fun J => ?_⟩
    calc g J ≤ ∑ r ∈ J, x r := hxQ.2 J
      _ ≤ ∑ r ∈ J, (x r + v r) := Finset.sum_le_sum fun r _ => le_add_of_nonneg_right (hv r)
  apply Set.Subset.antisymm _ hC_sub
  -- Converse via Hahn–Banach separation
  intro u hu
  by_contra huC
  have hK_compact : IsCompact Kset :=
    (Set.finite_range (greedyVertex g)).isCompact_convexHull (𝕜 := ℝ)
  have hO_closed : IsClosed (nonnegOrthant d) := by
    have : nonnegOrthant d = ⋂ r : Fin d, { v : Fin d → ℝ | 0 ≤ v r } := by
      ext v; simp [nonnegOrthant]
    rw [this]
    exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hseq hy
    choose a ha b hb hab using hseq
    obtain ⟨x, hxK, φ, hφ_mono, hx_tendsto⟩ := hK_compact.tendsto_subseq ha
    have hb_tendsto : Filter.Tendsto (b ∘ φ) Filter.atTop (nhds (y - x)) := by
      have h1 : (b ∘ φ) = fun n => seq (φ n) - a (φ n) := by
        funext n; simp [← hab (φ n)]
      rw [h1]
      exact (hy.comp hφ_mono.tendsto_atTop).sub hx_tendsto
    have hyx_O : y - x ∈ nonnegOrthant d :=
      hO_closed.isSeqClosed (fun n => hb (φ n)) hb_tendsto
    exact ⟨x, hxK, y - x, hyx_O, add_sub_cancel x y⟩
  have hO_conv : Convex ℝ (nonnegOrthant d) := by
    intro a ha b hb s t hs ht _ r
    exact add_nonneg (mul_nonneg hs (ha r)) (mul_nonneg ht (hb r))
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ _).add hO_conv
  obtain ⟨f, c, hfu, hfC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed huC
  -- Represent `f x = ∑ r, w r * x r`
  let w : Fin d → ℝ := fun r => f (Pi.single r 1)
  have hf_eq : ∀ x : Fin d → ℝ, f x = ∑ r : Fin d, w r * x r := by
    intro x
    have hx : x = ∑ r : Fin d, x r • Pi.single r (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  -- Since `C` has recession cone `nonnegOrthant d`, `w r ≥ 0` for all `r`
  have hw_nonneg : ∀ r : Fin d, 0 ≤ w r := by
    intro r
    by_contra hneg
    push_neg at hneg
    let x0 := greedyVertex g 1
    have hx0K : x0 ∈ Kset := subset_convexHull ℝ _ ⟨1, rfl⟩
    let t : ℝ := (f x0 - c) / (-w r) + 1
    have ht_nonneg : 0 ≤ t := by
      have hx0C : x0 ∈ C := ⟨x0, hx0K, 0, fun _ => le_rfl, add_zero _⟩
      have hfx0 : c < f x0 := hfC x0 hx0C
      have hpos : 0 < -w r := by linarith
      have : 0 < (f x0 - c) / (-w r) := div_pos (by linarith) hpos
      dsimp only [t]; linarith
    let v : Fin d → ℝ := t • Pi.single r 1
    have hvO : v ∈ nonnegOrthant d := by
      intro i
      simp only [v, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs
      · linarith
      · simp
    have hmem : x0 + v ∈ C := ⟨x0, hx0K, v, hvO, rfl⟩
    have hgt : c < f (x0 + v) := hfC (x0 + v) hmem
    have hfv : f (x0 + v) = f x0 + t * w r := by
      rw [map_add, map_smul, smul_eq_mul]
    rw [hfv] at hgt
    have hcalc : t * w r = -(f x0 - c) + w r := by
      have hne : w r ≠ 0 := ne_of_lt hneg
      have hne' : -w r ≠ 0 := neg_ne_zero.mpr hne
      dsimp only [t]
      field_simp
    linarith
  -- Sort `w` by `σ = Tuple.sort w`
  let σ : Equiv.Perm (Fin d) := Tuple.sort w
  have hsort : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have hmin := greedyVertex_minimizes hg hw_nonneg σ hsort hu
  rw [← hf_eq (greedyVertex g σ), ← hf_eq u] at hmin
  have hgvC : greedyVertex g σ ∈ C :=
    ⟨greedyVertex g σ, subset_convexHull ℝ _ ⟨σ, rfl⟩, 0, fun _ => le_rfl, add_zero _⟩
  linarith [hfC (greedyVertex g σ) hgvC]

/-- **Edmonds' Contra-Polymatroid Minkowski Sum Identity** (Lemma 3, Part 1):
    For nonnegative scalars `α_1, ..., α_K` not all zero,
    `∑_k α_k Q(g_k) = Q(∑_k α_k g_k)`. -/
theorem contraPolymatroid_minkowski_sum {d K : ℕ}
    (g : Fin K → Finset (Fin d) → ℝ) (hg : ∀ k, IsSupermodularRank (g k))
    (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k) (hα_ne : ∃ k, 0 < α k) :
    { u : Fin d → ℝ | ∃ us : Fin K → Fin d → ℝ,
        (∀ k, us k ∈ contraPolymatroid (g k)) ∧ u = ∑ k, α k • us k } =
      contraPolymatroid (fun J => ∑ k, α k * g k J) := by
  let gSum : Finset (Fin d) → ℝ := fun J => ∑ k, α k * g k J
  have hgSum : IsSupermodularRank gSum :=
    { empty := by simp [gSum, fun k => (hg k).empty]
      mono := fun A B hAB => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ((hg k).mono hAB) (hα k)
      supermod := fun A B => by
        simp only [gSum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have := (hg k).supermod A B
        nlinarith [hα k] }
  ext u
  constructor
  · rintro ⟨us, hus, rfl⟩
    refine ⟨fun r => ?_, fun J => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hα k) ((hus k).1 r)
    · simp only [gSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hus k).2 J) (hα k)
  · intro hu
    rw [contraPolymatroid_eq_convexHull_add_nonneg hgSum] at hu
    rcases hu with ⟨x, hx, v, hv, rfl⟩
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
    -- Each `z i` is `greedyVertex gSum (σ i)` for some `σ i`
    choose σ hσ using fun i (hi : i ∈ t) => hz i hi
    -- Notice `greedyVertex gSum s = ∑ k, α k • greedyVertex (g k) s`
    have hgv_lin : ∀ s : Equiv.Perm (Fin d),
        greedyVertex gSum s = ∑ k, α k • greedyVertex (g k) s := by
      intro s; ext r
      simp only [greedyVertex, gSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← mul_sub]
    obtain ⟨k0, hk0⟩ := hα_ne
    -- Define `us k = ∑ i ∈ t, w i • greedyVertex (g k) (σ i)` plus `(α k0)⁻¹ • v` at `k = k0`
    let base : Fin K → Fin d → ℝ := fun k =>
      ∑ i ∈ t.attach, w i.1 • greedyVertex (g k) (σ i.1 i.2)
    let us : Fin K → Fin d → ℝ := fun k =>
      if k = k0 then base k + (α k0)⁻¹ • v else base k
    have hbase_mem : ∀ k, base k ∈ contraPolymatroid (g k) := by
      intro k
      have hQ_conv : Convex ℝ (contraPolymatroid (g k)) := by
        intro a ha b hb s1 s2 hs1 hs2 hs12
        refine ⟨fun r => add_nonneg (mul_nonneg hs1 (ha.1 r)) (mul_nonneg hs2 (hb.1 r)),
          fun J => ?_⟩
        calc g k J = s1 * g k J + s2 * g k J := by rw [← add_mul, hs12, one_mul]
          _ ≤ s1 * (∑ r ∈ J, a r) + s2 * (∑ r ∈ J, b r) :=
              add_le_add (mul_le_mul_of_nonneg_left (ha.2 J) hs1)
                (mul_le_mul_of_nonneg_left (hb.2 J) hs2)
          _ = ∑ r ∈ J, (s1 • a + s2 • b) r := by
              simp [Finset.mul_sum, Finset.sum_add_distrib]
      exact hQ_conv.sum_mem (fun i _ => hw0 i.1 i.2)
        (by rw [Finset.sum_attach t w]; exact hw1)
        (fun i _ => greedyVertex_mem_contraPolymatroid (hg k) (σ i.1 i.2))
    refine ⟨us, fun k => ?_, ?_⟩
    · simp only [us]
      split_ifs
      · refine ⟨fun r => add_nonneg ((hbase_mem k).1 r)
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hk0)) (hv r)), fun J => ?_⟩
        calc g k J ≤ ∑ r ∈ J, base k r := (hbase_mem k).2 J
          _ ≤ ∑ r ∈ J, (base k + (α k0)⁻¹ • v) r :=
              Finset.sum_le_sum fun r _ =>
                le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (le_of_lt hk0)) (hv r))
      · exact hbase_mem k
    · ext r
      have hrhs : (∑ k : Fin K, α k • us k) r = (∑ k : Fin K, α k * base k r) + v r := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, us]
        have h1 : ∀ k : Fin K,
            α k * (if k = k0 then base k + (α k0)⁻¹ • v else base k) r =
            α k * base k r + if k = k0 then v r else 0 := by
          intro k
          split_ifs with hk
          · subst hk
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hk0), one_mul]
          · ring
        simp_rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hrhs]
      simp only [Pi.add_apply]
      congr 1
      rw [t.centerMass_eq_of_sum_1 z hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_eq : ∑ i ∈ t, w i * z i r =
          ∑ i ∈ t.attach, w i.1 * greedyVertex gSum (σ i.1 i.2) r := by
        rw [← Finset.sum_attach t (fun i => w i * z i r)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hσ i.1 i.2]
      rw [hsum_eq]
      simp_rw [hgv_lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [base, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Part 2: Sub-torus Rank Function `g_{S_k}` and Forward Axis Restriction -/

/-- Product of axis lengths `M_J = ∏_{r ∈ J} m_r` (as a real number). -/
def axisProd {d : ℕ} (m : Fin d → ℕ) (J : Finset (Fin d)) : ℝ :=
  ∏ r ∈ J, (m r : ℝ)

/-- Sub-torus All-Reduce rank function `g_S(J) = (M_{J ∩ S} - 1) / M_S`. -/
noncomputable def gSubtorus {d : ℕ} (m : Fin d → ℕ) (S : Finset (Fin d))
    (J : Finset (Fin d)) : ℝ :=
  (axisProd m (J ∩ S) - 1) / axisProd m S

lemma axisProd_ge_one {d : ℕ} {m : Fin d → ℕ} (hm : ∀ r, 1 ≤ m r) (J : Finset (Fin d)) :
    1 ≤ axisProd m J := by
  unfold axisProd
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : (1 : ℝ) ≤ (m a : ℝ) := by exact_mod_cast hm a
    nlinarith

lemma axisProd_pos {d : ℕ} {m : Fin d → ℕ} (hm : ∀ r, 1 ≤ m r) (J : Finset (Fin d)) :
    0 < axisProd m J :=
  lt_of_lt_of_le zero_lt_one (axisProd_ge_one hm J)

/-- `g_S` is monotone, supermodular, and satisfies `g_S(∅) = 0`. -/
theorem gSubtorus_isSupermodularRank {d : ℕ} {m : Fin d → ℕ} (hm : ∀ r, 1 ≤ m r)
    (S : Finset (Fin d)) :
    IsSupermodularRank (gSubtorus m S) where
  empty := by simp [gSubtorus, axisProd]
  mono := by
    intro A B hAB
    unfold gSubtorus
    apply div_le_div_of_nonneg_right _ (le_of_lt (axisProd_pos hm S))
    apply sub_le_sub_right
    have hsub : A ∩ S ⊆ B ∩ S := Finset.inter_subset_inter_right hAB
    unfold axisProd
    rw [← Finset.prod_sdiff hsub]
    have h1 : 1 ≤ ∏ r ∈ (B ∩ S) \ (A ∩ S), (m r : ℝ) :=
      axisProd_ge_one hm _
    have h2 : 0 ≤ ∏ r ∈ A ∩ S, (m r : ℝ) := le_of_lt (axisProd_pos hm _)
    nlinarith
  supermod := by
    intro A B
    unfold gSubtorus
    have hMS : 0 < axisProd m S := axisProd_pos hm S
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hMS.le
    -- Set x = M_{A ∩ B ∩ S}, y = M_{(A \ B) ∩ S}, z = M_{(B \ A) ∩ S}
    set x := axisProd m (A ∩ B ∩ S)
    set y := axisProd m ((A \ B) ∩ S)
    set z := axisProd m ((B \ A) ∩ S)
    have hx : 1 ≤ x := axisProd_ge_one hm _
    have hy : 1 ≤ y := axisProd_ge_one hm _
    have hz : 1 ≤ z := axisProd_ge_one hm _
    have hA : axisProd m (A ∩ S) = x * y := by
      unfold x y axisProd
      rw [← Finset.prod_union]
      · congr 1; ext r; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2; exact hr2.1.2 hr1.1.2
    have hB : axisProd m (B ∩ S) = x * z := by
      unfold x z axisProd
      rw [← Finset.prod_union]
      · congr 1; ext r; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2; exact hr2.1.2 hr1.1.1
    have hAB : axisProd m ((A ∪ B) ∩ S) = x * y * z := by
      have h1 : (A ∪ B) ∩ S = (A ∩ S) ∪ ((B \ A) ∩ S) := by
        ext r; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (A ∩ S) ((B \ A) ∩ S) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2; exact hr2.1.2 hr1.1
      rw [h1]
      unfold axisProd
      rw [Finset.prod_union hdisj]
      change axisProd m (A ∩ S) * z = x * y * z
      rw [hA]
    rw [hA, hB, hAB]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]

/-- Prefix set of `S` up to and including `r` in permutation order `σ`:
    `{ t ∈ S : σ⁻¹(t) ≤ σ⁻¹(r) }`. -/
def permPrefixIn {d : ℕ} (S : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    Finset (Fin d) :=
  S.filter (fun t => (σ.symm t).val ≤ (σ.symm r).val)

/-- Forward axis-restriction formula for the greedy vertex `u*(g_S, σ)` (Lemma 3, eq. (8)):
    - `u*_r(g_S, σ) = 0` for `r ∉ S`;
    - `u*_r(g_S, σ) = (m_r - 1) / ∏_{t ∈ S, σ⁻¹(t) ≤ σ⁻¹(r)} m_t` for `r ∈ S`. -/
theorem greedyVertex_gSubtorus {d : ℕ} {m : Fin d → ℕ} (hm : ∀ r, 1 ≤ m r)
    (S : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    greedyVertex (gSubtorus m S) σ r =
      if r ∈ S then ((m r : ℝ) - 1) / axisProd m (permPrefixIn S σ r) else 0 := by
  unfold greedyVertex gSubtorus
  set j := σ.symm r
  have hrj : σ j = r := σ.apply_symm_apply r
  have hins : permSuffix σ j.val = insert r (permSuffix σ (j.val + 1)) := by
    rw [← hrj]; exact permSuffix_eq_insert σ j
  have hnot : r ∉ permSuffix σ (j.val + 1) := by
    rw [← hrj]; exact permSuffix_notMem_succ σ j
  split_ifs with hrS
  · -- `r ∈ S`
    have h1 : permSuffix σ j.val ∩ S = insert r (permSuffix σ (j.val + 1) ∩ S) := by
      ext x
      simp only [Finset.mem_inter, hins, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxS⟩
      · rintro (rfl | ⟨hx, hxS⟩)
        · exact ⟨Or.inl rfl, hrS⟩
        · exact ⟨Or.inr hx, hxS⟩
    have hnot' : r ∉ permSuffix σ (j.val + 1) ∩ S := fun h => hnot (Finset.mem_inter.mp h).1
    have hprod_ins : axisProd m (permSuffix σ j.val ∩ S) =
        (m r : ℝ) * axisProd m (permSuffix σ (j.val + 1) ∩ S) := by
      unfold axisProd; rw [h1, Finset.prod_insert hnot']
    have hpart : S = permPrefixIn S σ r ∪ (permSuffix σ (j.val + 1) ∩ S) := by
      ext x
      simp only [permPrefixIn, permSuffix, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and]
      constructor
      · intro hxS
        by_cases hle : (σ.symm x).val ≤ j.val
        · exact Or.inl ⟨hxS, hle⟩
        · exact Or.inr ⟨by omega, hxS⟩
      · rintro (⟨hxS, _⟩ | ⟨_, hxS⟩) <;> exact hxS
    have hdisj : Disjoint (permPrefixIn S σ r) (permSuffix σ (j.val + 1) ∩ S) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [permPrefixIn, permSuffix, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and] at hx1 hx2
      omega
    have hMS_split : axisProd m S =
        axisProd m (permPrefixIn S σ r) * axisProd m (permSuffix σ (j.val + 1) ∩ S) := by
      unfold axisProd; conv_lhs => rw [hpart]
      exact Finset.prod_union hdisj
    have hpos1 : axisProd m (permPrefixIn S σ r) ≠ 0 := ne_of_gt (axisProd_pos hm _)
    have hpos2 : axisProd m (permSuffix σ (j.val + 1) ∩ S) ≠ 0 := ne_of_gt (axisProd_pos hm _)
    rw [hprod_ins, hMS_split]
    field_simp
    ring
  · -- `r ∉ S`
    have heq : permSuffix σ j.val ∩ S = permSuffix σ (j.val + 1) ∩ S := by
      ext x
      simp only [Finset.mem_inter, hins, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxS⟩
        · exact absurd hxS hrS
        · exact ⟨hx, hxS⟩
      · rintro ⟨hx, hxS⟩; exact ⟨Or.inr hx, hxS⟩
    rw [heq, sub_self]

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
