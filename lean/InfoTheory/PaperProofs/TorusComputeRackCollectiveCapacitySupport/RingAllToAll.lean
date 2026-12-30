import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Proposition 1 (Necessity) and Lemma 4: 1D Directed-Ring All-to-All Capacity & Minimum Hop Volume

Formalizes:
1. **Proposition 1 (Directed Quasimetric Duality — Necessity):** for any finite directed graph,
   any feasible multicommodity flow within link capacities `b`, and any directed quasimetric `d`,
   `∑_{s, t} λ_{s, t} d(s, t) ≤ ∑_{l ∈ L} d(l) b_l`.
2. **Lemma 4 (`lem:1d-ring`):** on the directed ring `ZMod m` (`m ≥ 3`) with uniform directional
   capacities `b⁺, b⁻ ≥ 0` and uniform all-to-all injection rate `D ≥ 0`:
   - `D` is feasibly routable iff `D ≤ Dmax m b⁺ b⁻`;
   - For every feasible `D`, the minimum total per-node link volume `f⁺ + f⁻` equals
     `ringPhi m D b⁺ b⁻`, attained by an explicit translation-invariant routing with clockwise
     probabilities `θ*_δ ∈ [0, 1]`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-! ### 1. Directed Quasimetrics and Multicommodity Flow Necessity (Proposition 1) -/

/-- A directed quasimetric on a vertex type `V`. -/
structure DirectedQuasimetric (V : Type*) where
  dist : V → V → ℝ
  dist_self : ∀ v, dist v v = 0
  dist_nonneg : ∀ u v, 0 ≤ dist u v
  dist_triangle : ∀ u v w, dist u w ≤ dist u v + dist v w

/-- A node-arc multicommodity flow on a finite directed graph `(V, L)` routing demand matrix `lam`
    within link capacities `cap`. -/
structure MultiCommodityFlow {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (V × V)) (cap : V × V → ℝ) (lam : V → V → ℝ) where
  flow : V → V → V × V → ℝ
  flow_nonneg : ∀ s t l, 0 ≤ flow s t l
  flow_support : ∀ s t l, l ∉ L → flow s t l = 0
  conservation : ∀ s t v,
    (∑ u : V, flow s t (v, u)) - (∑ u : V, flow s t (u, v)) =
      (if v = s then lam s t else 0) - (if v = t then lam s t else 0)
  cap_bound : ∀ l ∈ L, ∑ s : V, ∑ t : V, flow s t l ≤ cap l

/-- Total flow load on link `l` in a multicommodity flow. -/
def MultiCommodityFlow.linkLoad {V : Type*} [Fintype V] [DecidableEq V]
    {L : Finset (V × V)} {cap : V × V → ℝ} {lam : V → V → ℝ}
    (F : MultiCommodityFlow L cap lam) (l : V × V) : ℝ :=
  ∑ s : V, ∑ t : V, F.flow s t l

/-- **Proposition 1 (Necessity, exact link-load form):** for any directed quasimetric `d`,
    `∑_{s, t} λ(s, t) d(s, t) ≤ ∑_{l ∈ L} d(l.1, l.2) * linkLoad(l)`. -/
theorem quasimetric_flow_lb {V : Type*} [Fintype V] [DecidableEq V]
    {L : Finset (V × V)} {cap : V × V → ℝ} {lam : V → V → ℝ}
    (F : MultiCommodityFlow L cap lam) (d : DirectedQuasimetric V) :
    ∑ s : V, ∑ t : V, lam s t * d.dist s t ≤
      ∑ l ∈ L, d.dist l.1 l.2 * F.linkLoad l := by
  -- For each commodity `(s, t)`, `lam s t * d(s, t) ≤ ∑_{l ∈ L} d(l) * flow(s, t, l)`.
  have hcomm : ∀ s t : V,
      lam s t * d.dist s t ≤ ∑ l ∈ L, d.dist l.1 l.2 * F.flow s t l := by
    intro s t
    -- Telescope using potential `v ↦ d.dist s v`
    have hpot : ∑ l ∈ L, (d.dist s l.2 - d.dist s l.1) * F.flow s t l =
        lam s t * d.dist s t := by
      have hfull : ∑ l ∈ L, (d.dist s l.2 - d.dist s l.1) * F.flow s t l =
          ∑ u : V, ∑ v : V, (d.dist s v - d.dist s u) * F.flow s t (u, v) := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_subset (Finset.subset_univ L) fun l _ hl => ?_
        rw [F.flow_support s t l hl, mul_zero]
      rw [hfull]
      have hsplit : ∑ u : V, ∑ v : V, (d.dist s v - d.dist s u) * F.flow s t (u, v) =
          (∑ v : V, d.dist s v * ∑ u : V, F.flow s t (u, v)) -
          (∑ u : V, d.dist s u * ∑ v : V, F.flow s t (u, v)) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
      rw [hsplit]
      have hre : (∑ v : V, d.dist s v * ∑ u : V, F.flow s t (u, v)) -
          (∑ u : V, d.dist s u * ∑ v : V, F.flow s t (u, v)) =
          ∑ v : V, d.dist s v * ((∑ u : V, F.flow s t (u, v)) - (∑ u : V, F.flow s t (v, u))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hre]
      have hcons : ∀ v : V,
          (∑ u : V, F.flow s t (u, v)) - (∑ u : V, F.flow s t (v, u)) =
            (if v = t then lam s t else 0) - (if v = s then lam s t else 0) := by
        intro v
        have h := F.conservation s t v
        linarith
      simp_rw [hcons, mul_sub, Finset.sum_sub_distrib]
      have ht_sum : ∑ v : V, d.dist s v * (if v = t then lam s t else 0) =
          d.dist s t * lam s t := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ t) h
      have hs_sum : ∑ v : V, d.dist s v * (if v = s then lam s t else 0) = 0 := by
        rw [Finset.sum_eq_single s]
        · simp [d.dist_self]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [ht_sum, hs_sum, sub_zero, mul_comm]
    rw [← hpot]
    refine Finset.sum_le_sum fun l _ => ?_
    have htri : d.dist s l.2 - d.dist s l.1 ≤ d.dist l.1 l.2 := by
      linarith [d.dist_triangle s l.1 l.2]
    exact mul_le_mul_of_nonneg_right htri (F.flow_nonneg s t l)
  calc ∑ s : V, ∑ t : V, lam s t * d.dist s t
      ≤ ∑ s : V, ∑ t : V, ∑ l ∈ L, d.dist l.1 l.2 * F.flow s t l :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hcomm s t
    _ = ∑ l ∈ L, d.dist l.1 l.2 * F.linkLoad l := by
        simp_rw [MultiCommodityFlow.linkLoad, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext s
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]

/-- **Proposition 1 (Necessity, capacity form):** `∑_{s, t} λ(s, t) d(s, t) ≤ ∑_{l ∈ L} d(l) b_l`. -/
theorem quasimetric_necessity {V : Type*} [Fintype V] [DecidableEq V]
    {L : Finset (V × V)} {cap : V × V → ℝ} {lam : V → V → ℝ}
    (F : MultiCommodityFlow L cap lam) (d : DirectedQuasimetric V) :
    ∑ s : V, ∑ t : V, lam s t * d.dist s t ≤
      ∑ l ∈ L, d.dist l.1 l.2 * cap l := by
  calc ∑ s : V, ∑ t : V, lam s t * d.dist s t
      ≤ ∑ l ∈ L, d.dist l.1 l.2 * F.linkLoad l := quasimetric_flow_lb F d
    _ ≤ ∑ l ∈ L, d.dist l.1 l.2 * cap l :=
        Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (F.cap_bound l hl) (d.dist_nonneg l.1 l.2)

/-! ### 2. 1D Directed Ring `ZMod m` and Lemma 4 -/

/-- Average shortest-path hop count `ℓ̄_m` on `ZMod m` (including offset `0`). -/
noncomputable def ringEllBar (m : ℕ) : ℝ :=
  if Even m then (m : ℝ) / 4 else ((m : ℝ) ^ 2 - 1) / (4 * (m : ℝ))

/-- Directed ring link set `L = { (v, v + 1) } ∪ { (v, v - 1) }` on `ZMod m`. -/
def ringLinks (m : ℕ) [NeZero m] : Finset (ZMod m × ZMod m) :=
  (Finset.univ.image fun v : ZMod m => (v, v + 1)) ∪
  (Finset.univ.image fun v : ZMod m => (v, v - 1))

/-- Uniform directional ring capacity function: `b⁺` on `+1` links and `b⁻` on `-1` links. -/
def ringCap (m : ℕ) [NeZero m] (bp bm : ℝ) (l : ZMod m × ZMod m) : ℝ :=
  if l.2 = l.1 + 1 then bp else if l.2 = l.1 - 1 then bm else 0

/-- Uniform all-to-all demand matrix on `ZMod m` with per-node injection rate `D`. -/
noncomputable def ringUniformDemand (m : ℕ) [NeZero m] (D : ℝ) (s t : ZMod m) : ℝ :=
  if s = t then 0 else D / ((m : ℝ) - 1)

/-- Maximum feasible uniform all-to-all injection rate `Dmax(b⁺, b⁻)` on `ZMod m` (eq. (14)). -/
noncomputable def ringDmax (m : ℕ) (bp bm : ℝ) : ℝ :=
  if h : 3 ≤ m then
    (Finset.Icc 1 (m - 1)).inf' (Finset.nonempty_Icc.mpr (by omega))
      (fun k => 2 * ((m : ℝ) - 1) / (m : ℝ) * (bp / (k : ℝ) + bm / ((m : ℝ) - (k : ℝ))))
  else 0

/-- Minimum total per-node link volume `Φ(D; b⁺, b⁻)` on `ZMod m` (eq. (15)). -/
noncomputable def ringPhi (m : ℕ) (D bp bm : ℝ) : ℝ :=
  if h : 3 ≤ m then
    max ((m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D)
      ((Finset.Icc 1 ((m - 1) / 2)).sup' (Finset.nonempty_Icc.mpr (by omega))
        (fun k => (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
          ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * min bp bm))
  else 0

private lemma sum_Icc_one_real (n : ℕ) :
    ∑ δ ∈ Finset.Icc 1 n, (δ : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hnat : 2 * ∑ δ ∈ Finset.Icc 1 n, δ = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have : 2 * (r + 1 + ∑ δ ∈ Finset.Icc 1 r, δ) = 2 * (r + 1) + 2 * ∑ δ ∈ Finset.Icc 1 r, δ := by ring
      rw [this, ih]; ring
  have hR : (2 : ℝ) * ∑ δ ∈ Finset.Icc 1 n, (δ : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  linarith

private lemma zmod_val_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (2 : ZMod m).val = 2 := by
  have h : ((2 : ℕ) : ZMod m).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simpa using h

private lemma zmod_val_neg_of_ne_zero {m : ℕ} [NeZero m] {d : ZMod m} (hne : d ≠ 0) :
    (-d).val = m - d.val := by
  have h1 : ((-d).val + d.val) % m = 0 := by
    rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hne (by
    rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero]))
  have hd_lt : d.val < m := d.val_lt
  have hnd_lt : (-d).val < m := (-d).val_lt
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
  have hc1 : c = 1 := by
    by_cases hc0 : c = 0
    · rw [hc0, mul_zero] at hc; omega
    · by_cases hc2 : 2 ≤ c
      · nlinarith
      · omega
  rw [hc1, mul_one] at hc
  omega

/-- Weighted directed quasimetric `d_{w⁺, w⁻}(s, t) = min(w⁺((t-s) mod m), w⁻((s-t) mod m))`
    on `ZMod m`. -/
noncomputable def ringQuasimetric (m : ℕ) [NeZero m] {wp wm : ℝ}
    (hwp : 0 ≤ wp) (hwm : 0 ≤ wm) : DirectedQuasimetric (ZMod m) where
  dist s t := min (wp * ((t - s).val : ℝ)) (wm * ((s - t).val : ℝ))
  dist_self v := by simp
  dist_nonneg u v := le_min (mul_nonneg hwp (Nat.cast_nonneg _)) (mul_nonneg hwm (Nat.cast_nonneg _))
  dist_triangle u v w := by
    -- We check the 4 cases from the two `min`s on the RHS.
    have hadd_nat : ∀ a b : ZMod m, (a + b).val ≤ a.val + b.val := by
      intro a b
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    have hsub_le : ∀ a b : ZMod m, b.val ≤ a.val → (a - b).val = a.val - b.val := by
      intro a b hba
      have h1 : ((a - b).val + b.val) % m = a.val := by
        rw [← ZMod.val_add, sub_add_cancel]
      have hlt : a.val - b.val < m := lt_of_le_of_lt (Nat.sub_le _ _) a.val_lt
      have h2 : a.val - b.val = (a - b).val := by
        have ha : (a - b).val < m := (a - b).val_lt
        by_cases hsum : (a - b).val + b.val < m
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · push_neg at hsum
          have hlt2 : (a - b).val + b.val < 2 * m := by
            have := b.val_lt; omega
          have hmod : ((a - b).val + b.val) % m = (a - b).val + b.val - m := by
            rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h1
          omega
      exact h2.symm
    -- Case split on which branch attains each min on RHS
    rcases le_total (wp * ((v - u).val : ℝ)) (wm * ((u - v).val : ℝ)) with h1 | h1 <;>
    rcases le_total (wp * ((w - v).val : ℝ)) (wm * ((v - w).val : ℝ)) with h2 | h2
    · -- both clockwise
      rw [min_eq_left h1, min_eq_left h2]
      refine le_trans (min_le_left _ _) ?_
      have htri : ((w - u).val : ℝ) ≤ ((v - u).val : ℝ) + ((w - v).val : ℝ) := by
        have h : w - u = (v - u) + (w - v) := by ring
        rw [h]; exact_mod_cast hadd_nat (v - u) (w - v)
      nlinarith
    · -- clockwise then counter-clockwise
      rw [min_eq_left h1, min_eq_right h2]
      rcases le_total (v - w).val (v - u).val with hle | hle
      · refine le_trans (min_le_left _ _) ?_
        have h : w - u = (v - u) - (v - w) := by ring
        rw [h, hsub_le (v - u) (v - w) hle]
        have hcast : ((v - u).val - (v - w).val : ℕ) ≤ (v - u).val := Nat.sub_le _ _
        have hcastR : (((v - u).val - (v - w).val : ℕ) : ℝ) ≤ ((v - u).val : ℝ) := by
          exact_mod_cast hcast
        nlinarith [mul_nonneg hwm (Nat.cast_nonneg (α := ℝ) (v - w).val)]
      · refine le_trans (min_le_right _ _) ?_
        have h : u - w = (v - w) - (v - u) := by ring
        rw [h, hsub_le (v - w) (v - u) hle]
        have hcast : ((v - w).val - (v - u).val : ℕ) ≤ (v - w).val := Nat.sub_le _ _
        have hcastR : (((v - w).val - (v - u).val : ℕ) : ℝ) ≤ ((v - w).val : ℝ) := by
          exact_mod_cast hcast
        nlinarith [mul_nonneg hwp (Nat.cast_nonneg (α := ℝ) (v - u).val)]
    · -- counter-clockwise then clockwise
      rw [min_eq_right h1, min_eq_left h2]
      rcases le_total (u - v).val (w - v).val with hle | hle
      · refine le_trans (min_le_left _ _) ?_
        have h : w - u = (w - v) - (u - v) := by ring
        rw [h, hsub_le (w - v) (u - v) hle]
        have hcastR : (((w - v).val - (u - v).val : ℕ) : ℝ) ≤ ((w - v).val : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        nlinarith [mul_nonneg hwm (Nat.cast_nonneg (α := ℝ) (u - v).val)]
      · refine le_trans (min_le_right _ _) ?_
        have h : u - w = (u - v) - (w - v) := by ring
        rw [h, hsub_le (u - v) (w - v) hle]
        have hcastR : (((u - v).val - (w - v).val : ℕ) : ℝ) ≤ ((u - v).val : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        nlinarith [mul_nonneg hwp (Nat.cast_nonneg (α := ℝ) (w - v).val)]
    · -- both counter-clockwise
      rw [min_eq_right h1, min_eq_right h2]
      refine le_trans (min_le_right _ _) ?_
      have htri : ((u - w).val : ℝ) ≤ ((u - v).val : ℝ) + ((v - w).val : ℝ) := by
        have h : u - w = (u - v) + (v - w) := by ring
        rw [h]; exact_mod_cast hadd_nat (u - v) (v - w)
      nlinarith

/-- Closed-form sum of `min((m - k) δ, k (m - δ))` over `δ ∈ {1, ..., m - 1}`. -/
lemma sum_ring_breakpoint {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    ∑ δ ∈ Finset.Icc 1 (m - 1),
      min (((m : ℝ) - (k : ℝ)) * (δ : ℝ)) ((k : ℝ) * ((m : ℝ) - (δ : ℝ))) =
    (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / 2 := by
  have hsplit : Finset.Icc 1 (m - 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (m - 1) := by
    ext δ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (m - 1)) := by
    rw [Finset.disjoint_left]; intro δ h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ δ ∈ Finset.Icc 1 k,
      min (((m : ℝ) - (k : ℝ)) * (δ : ℝ)) ((k : ℝ) * ((m : ℝ) - (δ : ℝ))) =
      ((m : ℝ) - (k : ℝ)) * ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
    have heq : ∀ δ ∈ Finset.Icc 1 k,
        min (((m : ℝ) - (k : ℝ)) * (δ : ℝ)) ((k : ℝ) * ((m : ℝ) - (δ : ℝ))) =
        ((m : ℝ) - (k : ℝ)) * (δ : ℝ) := by
      intro δ hδ
      have hδk : (δ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hδ).2
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact min_eq_left (by nlinarith)
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, sum_Icc_one_real]
  have hright : ∑ δ ∈ Finset.Icc (k + 1) (m - 1),
      min (((m : ℝ) - (k : ℝ)) * (δ : ℝ)) ((k : ℝ) * ((m : ℝ) - (δ : ℝ))) =
      (k : ℝ) * (((m : ℝ) - (k : ℝ) - 1) * ((m : ℝ) - (k : ℝ)) / 2) := by
    have heq : ∀ δ ∈ Finset.Icc (k + 1) (m - 1),
        min (((m : ℝ) - (k : ℝ)) * (δ : ℝ)) ((k : ℝ) * ((m : ℝ) - (δ : ℝ))) =
        (k : ℝ) * ((m : ℝ) - (δ : ℝ)) := by
      intro δ hδ
      have hδk : (k : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hδ).1; omega : k ≤ δ)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact min_eq_right (by nlinarith)
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    congr 1
    -- Reindex `t = m - δ`, running over `1 .. m - k - 1`
    have hbij : ∑ δ ∈ Finset.Icc (k + 1) (m - 1), ((m : ℝ) - (δ : ℝ)) =
        ∑ t ∈ Finset.Icc 1 (m - k - 1), (t : ℝ) := by
      refine Finset.sum_bij (fun δ _ => m - δ) ?_ ?_ ?_ ?_
      · intro δ hδ; simp only [Finset.mem_Icc] at hδ ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro t ht; refine ⟨m - t, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at ht ⊢; omega
        · simp only [Finset.mem_Icc] at ht; omega
      · intro δ hδ
        have hδm : δ ≤ m := by have := (Finset.mem_Icc.mp hδ).2; omega
        rw [Nat.cast_sub hδm]
    rw [hbij, sum_Icc_one_real]
    have hn_cast : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
      have : (m - k - 1) + k + 1 = m := by omega
      have hR' : ((m - k - 1 : ℕ) : ℝ) + (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
      linarith
    rw [hn_cast]
    ring
  rw [hleft, hright]
  ring

/-- Closed-form sum of `min(δ, m - δ)` over `δ ∈ {1, ..., m - 1}` equals `m * ringEllBar m`. -/
lemma sum_ring_shortest {m : ℕ} (hm : 3 ≤ m) :
    ∑ δ ∈ Finset.Icc 1 (m - 1), min (δ : ℝ) ((m : ℝ) - (δ : ℝ)) =
      (m : ℝ) * ringEllBar m := by
  unfold ringEllBar
  by_cases heven : Even m
  · rw [if_pos heven]
    obtain ⟨q, rfl⟩ := heven
    have hq : 2 ≤ q := by omega
    have h1 := sum_ring_breakpoint (m := q + q) (k := q) (by omega) (by omega) (by omega)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    -- Factor out `q` from `h1`
    have hfactor : ∀ δ ∈ Finset.Icc 1 (q + q - 1),
        min ((((q + q : ℕ) : ℝ) - (q : ℝ)) * (δ : ℝ))
            ((q : ℝ) * (((q + q : ℕ) : ℝ) - (δ : ℝ))) =
        (q : ℝ) * min (δ : ℝ) (((q + q : ℕ) : ℝ) - (δ : ℝ)) := by
      intro δ _
      have hqq : (((q + q : ℕ) : ℝ) - (q : ℝ)) = (q : ℝ) := by push_cast; ring
      rw [hqq, ← mul_min_of_nonneg _ _ hqpos.le]
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum] at h1
    have hne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hqq : (((q + q : ℕ) : ℝ) - (q : ℝ)) = (q : ℝ) := by push_cast; ring
    rw [hqq] at h1
    have hsum : ∑ δ ∈ Finset.Icc 1 (q + q - 1), min (δ : ℝ) (((q + q : ℕ) : ℝ) - (δ : ℝ)) =
        (((q + q : ℕ) : ℝ)) * (q : ℝ) / 2 := by
      field_simp at h1 ⊢
      nlinarith
    rw [hsum]; push_cast; ring
  · rw [if_neg heven]
    have hodd : Odd m := Nat.not_even_iff_odd.mp heven
    obtain ⟨h, rfl⟩ := hodd
    have hh : 1 ≤ h := by omega
    have hsplit : Finset.Icc 1 (2 * h + 1 - 1) =
        Finset.Icc 1 h ∪ Finset.Icc (h + 1) (2 * h) := by
      ext δ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (2 * h)) := by
      rw [Finset.disjoint_left]; intro δ h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hL : ∑ δ ∈ Finset.Icc 1 h, min (δ : ℝ) (((2 * h + 1 : ℕ) : ℝ) - (δ : ℝ)) =
        ∑ δ ∈ Finset.Icc 1 h, (δ : ℝ) := by
      refine Finset.sum_congr rfl fun δ hδ => min_eq_left ?_
      have hδh : (δ : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hδ).2
      push_cast; linarith
    have hR : ∑ δ ∈ Finset.Icc (h + 1) (2 * h), min (δ : ℝ) (((2 * h + 1 : ℕ) : ℝ) - (δ : ℝ)) =
        ∑ t ∈ Finset.Icc 1 h, (t : ℝ) := by
      have heq : ∀ δ ∈ Finset.Icc (h + 1) (2 * h),
          min (δ : ℝ) (((2 * h + 1 : ℕ) : ℝ) - (δ : ℝ)) = ((2 * h + 1 : ℕ) : ℝ) - (δ : ℝ) := by
        intro δ hδ
        have hδh : (h : ℝ) + 1 ≤ (δ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hδ).1
        exact min_eq_right (by push_cast; linarith)
      rw [Finset.sum_congr rfl heq]
      refine Finset.sum_bij (fun δ _ => 2 * h + 1 - δ) ?_ ?_ ?_ ?_
      · intro δ hδ; simp only [Finset.mem_Icc] at hδ ⊢; omega
      · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
      · intro t ht; refine ⟨2 * h + 1 - t, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at ht ⊢; omega
        · simp only [Finset.mem_Icc] at ht; omega
      · intro δ hδ
        have hle : δ ≤ 2 * h + 1 := by have := (Finset.mem_Icc.mp hδ).2; omega
        rw [Nat.cast_sub hle]
    rw [hL, hR, sum_Icc_one_real]
    have hmpos : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Average clockwise and counter-clockwise link loads of a flow on `ZMod m`. -/
noncomputable def ringAvgPlus {m : ℕ} [NeZero m] {cap : ZMod m × ZMod m → ℝ}
    {lam : ZMod m → ZMod m → ℝ} (F : MultiCommodityFlow (ringLinks m) cap lam) : ℝ :=
  (∑ v : ZMod m, F.linkLoad (v, v + 1)) / (m : ℝ)

noncomputable def ringAvgMinus {m : ℕ} [NeZero m] {cap : ZMod m × ZMod m → ℝ}
    {lam : ZMod m → ZMod m → ℝ} (F : MultiCommodityFlow (ringLinks m) cap lam) : ℝ :=
  (∑ v : ZMod m, F.linkLoad (v, v - 1)) / (m : ℝ)

/-- Core quasimetric inequality on `ZMod m` (eq. (16)):
    `w⁺ f⁺ + w⁻ f⁻ ≥ (D / (m - 1)) ∑_{δ=1}^{m-1} min(w⁺ δ, w⁻ (m - δ))`. -/
theorem ring_quasimetric_lb {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {bp bm D : ℝ} (hD : 0 ≤ D)
    (F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D))
    {wp wm : ℝ} (hwp : 0 ≤ wp) (hwm : 0 ≤ wm) :
    (D / ((m : ℝ) - 1)) *
      ∑ δ ∈ Finset.Icc 1 (m - 1), min (wp * (δ : ℝ)) (wm * ((m : ℝ) - (δ : ℝ))) ≤
      wp * ringAvgPlus F + wm * ringAvgMinus F := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one_eq_one_mod m ▸ Nat.mod_eq_of_lt (by omega)
  have hdisj : Disjoint (Finset.univ.image fun v : ZMod m => (v, v + 1))
      (Finset.univ.image fun v : ZMod m => (v, v - 1)) := by
    rw [Finset.disjoint_left]
    intro l h1' h2'
    rcases Finset.mem_image.mp h1' with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp h2' with ⟨v2, _, heq⟩
    have hv : v2 = v1 := (Prod.mk.inj heq).1
    subst hv
    have h2eq : v2 - 1 = v2 + 1 := (Prod.mk.inj heq).2
    have htwo : (2 : ZMod m) = 0 := by
      have : (v2 + 1) - (v2 - 1) = 0 := by rw [h2eq, sub_self]
      ring_nf at this; exact this
    have hval2 : (2 : ZMod m).val = 2 := zmod_val_two hm
    rw [htwo, ZMod.val_zero] at hval2
    omega
  have hqm := quasimetric_flow_lb F (ringQuasimetric m hwp hwm)
  -- Upper-bound RHS of `hqm` by `m * (wp * f⁺ + wm * f⁻)`
  have hrhs : ∑ l ∈ ringLinks m, (ringQuasimetric m hwp hwm).dist l.1 l.2 * F.linkLoad l ≤
      (m : ℝ) * (wp * ringAvgPlus F + wm * ringAvgMinus F) := by
    unfold ringLinks ringAvgPlus ringAvgMinus
    rw [Finset.sum_union hdisj]
    have hload_nonneg : ∀ l, 0 ≤ F.linkLoad l := fun l =>
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => F.flow_nonneg s t l
    have hP : ∑ l ∈ Finset.univ.image (fun v : ZMod m => (v, v + 1)),
        (ringQuasimetric m hwp hwm).dist l.1 l.2 * F.linkLoad l ≤
        wp * ∑ v : ZMod m, F.linkLoad (v, v + 1) := by
      rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1), Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hload_nonneg _)
      simp only [ringQuasimetric, add_sub_cancel_left, h1, Nat.cast_one, mul_one]
      exact min_le_left _ _
    have hM : ∑ l ∈ Finset.univ.image (fun v : ZMod m => (v, v - 1)),
        (ringQuasimetric m hwp hwm).dist l.1 l.2 * F.linkLoad l ≤
        wm * ∑ v : ZMod m, F.linkLoad (v, v - 1) := by
      rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1), Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hload_nonneg _)
      simp only [ringQuasimetric, sub_sub_cancel, h1, Nat.cast_one, mul_one]
      exact min_le_right _ _
    have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hcomb : (m : ℝ) * (wp * ((∑ v : ZMod m, F.linkLoad (v, v + 1)) / (m : ℝ)) +
        wm * ((∑ v : ZMod m, F.linkLoad (v, v - 1)) / (m : ℝ))) =
        wp * (∑ v : ZMod m, F.linkLoad (v, v + 1)) + wm * (∑ v : ZMod m, F.linkLoad (v, v - 1)) := by
      field_simp
    rw [hcomb]
    exact add_le_add hP hM
  -- Compute LHS of `hqm` = `m * (D / (m - 1)) * ∑_{δ=1}^{m-1} min(w⁺ δ, w⁻ (m - δ))`
  have hlhs : ∑ s : ZMod m, ∑ t : ZMod m,
      ringUniformDemand m D s t * (ringQuasimetric m hwp hwm).dist s t =
      (m : ℝ) * ((D / ((m : ℝ) - 1)) *
        ∑ δ ∈ Finset.Icc 1 (m - 1), min (wp * (δ : ℝ)) (wm * ((m : ℝ) - (δ : ℝ)))) := by
    have hinner : ∀ s : ZMod m, ∑ t : ZMod m,
        ringUniformDemand m D s t * (ringQuasimetric m hwp hwm).dist s t =
        (D / ((m : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m - 1), min (wp * (δ : ℝ)) (wm * ((m : ℝ) - (δ : ℝ))) := by
      intro s
      -- Reindex `t = s + d`
      have hshift : ∑ t : ZMod m,
          ringUniformDemand m D s t * (ringQuasimetric m hwp hwm).dist s t =
          ∑ d : ZMod m, (if d = 0 then 0 else D / ((m : ℝ) - 1)) *
            min (wp * (d.val : ℝ)) (wm * ((-d).val : ℝ)) := by
        symm
        refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun d => ?_
        simp only [Equiv.coe_addLeft, ringUniformDemand, ringQuasimetric, add_sub_cancel_left,
          sub_add_cancel_left]
        by_cases hd : d = 0
        · simp [hd]
        · have hne : s ≠ s + d := fun h => hd (by
            have := congrArg (· - s) h; simp at this; exact this.symm)
          simp [hd, hne]
      rw [hshift]
      -- Sum over nonzero `d : ZMod m` equals sum over `δ ∈ Icc 1 (m - 1)`
      have h0 : (0 : ZMod m) ∈ (Finset.univ : Finset (ZMod m)) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte, zero_mul, zero_add]
      have hbij : ∑ d ∈ Finset.univ.erase (0 : ZMod m),
          (if d = 0 then 0 else D / ((m : ℝ) - 1)) *
            min (wp * (d.val : ℝ)) (wm * ((-d).val : ℝ)) =
          ∑ δ ∈ Finset.Icc 1 (m - 1),
            (D / ((m : ℝ) - 1)) * min (wp * (δ : ℝ)) (wm * ((m : ℝ) - (δ : ℝ))) := by
        refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
        · intro d hd
          have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
          have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hne (by
            rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero]))
          have hlt : d.val < m := d.val_lt
          exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
        · intro a _ b _ h
          rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
        · intro δ hδ
          have hδ1 := (Finset.mem_Icc.mp hδ).1
          have hδm := (Finset.mem_Icc.mp hδ).2
          refine ⟨(δ : ZMod m), ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hv : ((δ : ZMod m)).val = δ := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            rw [heq, ZMod.val_zero] at hv
            omega
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        · intro d hd
          have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
          simp only [hne, ↓reduceIte]
          have hneg_val : (-d).val = m - d.val := zmod_val_neg_of_ne_zero hne
          rw [hneg_val, Nat.cast_sub (le_of_lt d.val_lt)]
      rw [hbij, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hcomb2 : (m : ℝ) * ((D / ((m : ℝ) - 1)) *
      ∑ δ ∈ Finset.Icc 1 (m - 1), min (wp * (δ : ℝ)) (wm * ((m : ℝ) - (δ : ℝ)))) ≤
      (m : ℝ) * (wp * ringAvgPlus F + wm * ringAvgMinus F) := by
    linarith
  exact le_of_mul_le_mul_left hcomb2 hm_pos

/-- Breakpoint inequality (eq. (17)):
    `(m - k) f⁺ + k f⁻ ≥ m k (m - k) / (2 (m - 1)) * D`. -/
lemma ring_breakpoint_lb {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {bp bm D : ℝ} (hD : 0 ≤ D)
    (F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D))
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D ≤
      ((m : ℝ) - (k : ℝ)) * ringAvgPlus F + (k : ℝ) * ringAvgMinus F := by
  have hwp : 0 ≤ (m : ℝ) - (k : ℝ) := by
    have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
    linarith
  have hwm : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have h := ring_quasimetric_lb hm hD F hwp hwm
  rw [sum_ring_breakpoint hm hk1 hkm] at h
  have heq : D / ((m : ℝ) - 1) * ((m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / 2) =
      (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D := by
    have hne : (m : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    field_simp
  linarith

lemma ringAvgPlus_le_cap {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {bp bm D : ℝ}
    (F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D)) :
    ringAvgPlus F ≤ bp := by
  unfold ringAvgPlus
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_iff₀ hm_pos]
  calc ∑ v : ZMod m, F.linkLoad (v, v + 1)
      ≤ ∑ v : ZMod m, bp := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hmem : (v, v + 1) ∈ ringLinks m := by
          unfold ringLinks; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        have hcb := F.cap_bound (v, v + 1) hmem
        unfold ringCap at hcb
        simpa [MultiCommodityFlow.linkLoad] using hcb
    _ = bp * (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

lemma ringAvgMinus_le_cap {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {bp bm D : ℝ}
    (F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D)) :
    ringAvgMinus F ≤ bm := by
  unfold ringAvgMinus
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hne : ∀ v : ZMod m, v - 1 ≠ v + 1 := by
    intro v heq
    have htwo : (2 : ZMod m) = 0 := by
      have : (v + 1) - (v - 1) = 0 := by rw [heq, sub_self]
      ring_nf at this; exact this
    have hval2 : (2 : ZMod m).val = 2 := zmod_val_two hm
    rw [htwo, ZMod.val_zero] at hval2
    omega
  rw [div_le_iff₀ hm_pos]
  calc ∑ v : ZMod m, F.linkLoad (v, v - 1)
      ≤ ∑ v : ZMod m, bm := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hmem : (v, v - 1) ∈ ringLinks m := by
          unfold ringLinks; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        have hcb := F.cap_bound (v, v - 1) hmem
        unfold ringCap at hcb
        simpa [MultiCommodityFlow.linkLoad, hne v] using hcb
    _ = bm * (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

/-- **Lemma 4 (Converse, Part 1 & Part 2):** any feasible flow for uniform all-to-all demand `D`
    on `ZMod m` satisfies `D ≤ ringDmax m b⁺ b⁻` and `ringPhi m D b⁺ b⁻ ≤ f⁺ + f⁻`. -/
theorem ring_allToAll_converse {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {bp bm D : ℝ} (hD : 0 ≤ D)
    (F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D)) :
    D ≤ ringDmax m bp bm ∧ ringPhi m D bp bm ≤ ringAvgPlus F + ringAvgMinus F := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hfp : ringAvgPlus F ≤ bp := ringAvgPlus_le_cap hm F
  have hfm : ringAvgMinus F ≤ bm := ringAvgMinus_le_cap hm F
  constructor
  · -- Part 1: `D ≤ ringDmax m bp bm`
    unfold ringDmax
    rw [dif_pos hm, Finset.le_inf'_iff]
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkm := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
      have hkm' : k < m := by omega
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm'
      linarith
    have hbk := ring_breakpoint_lb hm hD F hk1 hkm
    have hcap : ((m : ℝ) - (k : ℝ)) * ringAvgPlus F + (k : ℝ) * ringAvgMinus F ≤
        ((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm := by
      nlinarith
    have hcomb : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D ≤
        ((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm := le_trans hbk hcap
    have hpos_prod : 0 < (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by positivity
    have hdiv : 2 * ((m : ℝ) - 1) / (m : ℝ) * (bp / (k : ℝ) + bm / ((m : ℝ) - (k : ℝ))) =
        2 * ((m : ℝ) - 1) * (((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm) /
          ((m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) := by
      field_simp
    rw [hdiv, le_div_iff₀ hpos_prod]
    have hmul : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) * D ≤
        2 * ((m : ℝ) - 1) * (((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * ((m : ℝ) - 1))] at hcomb
      linarith
    linarith
  · -- Part 2: `ringPhi m D bp bm ≤ f⁺ + f⁻`
    unfold ringPhi
    rw [dif_pos hm, max_le_iff]
    constructor
    · -- Shortest-path lower bound: `wp = wm = 1`
      have h1 := ring_quasimetric_lb hm hD F zero_le_one zero_le_one
      simp only [one_mul] at h1
      rw [sum_ring_shortest hm] at h1
      have heq : D / ((m : ℝ) - 1) * ((m : ℝ) * ringEllBar m) =
          (m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D := by
        have hne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
        field_simp
      linarith
    · rw [Finset.sup'_le_iff]
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkh := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hm2k : 0 ≤ (m : ℝ) - 2 * (k : ℝ) := by
        have : 2 * k ≤ m := by omega
        have hR : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      rcases le_total bp bm with hle | hle
      · rw [min_eq_left hle]
        have hbk := ring_breakpoint_lb hm hD F hk1 (by omega)
        have hdiv : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D ≤
            ((m : ℝ) - (k : ℝ)) / (k : ℝ) * ringAvgPlus F + ringAvgMinus F := by
          have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have h1 : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D / (k : ℝ) ≤
              (((m : ℝ) - (k : ℝ)) * ringAvgPlus F + (k : ℝ) * ringAvgMinus F) / (k : ℝ) :=
            div_le_div_of_nonneg_right hbk hk_pos.le
          have hL : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D / (k : ℝ) =
              (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D := by field_simp
          have hR : (((m : ℝ) - (k : ℝ)) * ringAvgPlus F + (k : ℝ) * ringAvgMinus F) / (k : ℝ) =
              ((m : ℝ) - (k : ℝ)) / (k : ℝ) * ringAvgPlus F + ringAvgMinus F := by field_simp
          linarith
        have hcoeff : 0 ≤ ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) := div_nonneg hm2k hk_pos.le
        have hid : ringAvgPlus F + ringAvgMinus F =
            ((m : ℝ) - (k : ℝ)) / (k : ℝ) * ringAvgPlus F + ringAvgMinus F -
              ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * ringAvgPlus F := by
          field_simp; ring
        nlinarith
      · rw [min_eq_right hle]
        -- Use `k' = m - k`
        have hbk := ring_breakpoint_lb hm hD F (k := m - k) (by omega) (by omega)
        have hmk_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hmk_cast] at hbk
        have hbk' : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D ≤
            (k : ℝ) * ringAvgPlus F + ((m : ℝ) - (k : ℝ)) * ringAvgMinus F := by
          have hsub : (m : ℝ) - ((m : ℝ) - (k : ℝ)) = (k : ℝ) := by ring
          rw [hsub] at hbk
          have hmul : (m : ℝ) * ((m : ℝ) - (k : ℝ)) * (k : ℝ) =
              (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by ring
          rw [hmul] at hbk; linarith
        have hdiv : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D ≤
            ringAvgPlus F + ((m : ℝ) - (k : ℝ)) / (k : ℝ) * ringAvgMinus F := by
          have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have h1 : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D / (k : ℝ) ≤
              ((k : ℝ) * ringAvgPlus F + ((m : ℝ) - (k : ℝ)) * ringAvgMinus F) / (k : ℝ) :=
            div_le_div_of_nonneg_right hbk' hk_pos.le
          have hL : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D / (k : ℝ) =
              (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D := by field_simp
          have hR : ((k : ℝ) * ringAvgPlus F + ((m : ℝ) - (k : ℝ)) * ringAvgMinus F) / (k : ℝ) =
              ringAvgPlus F + ((m : ℝ) - (k : ℝ)) / (k : ℝ) * ringAvgMinus F := by field_simp
          linarith
        have hcoeff : 0 ≤ ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) := div_nonneg hm2k hk_pos.le
        have hid : ringAvgPlus F + ringAvgMinus F =
            ringAvgPlus F + ((m : ℝ) - (k : ℝ)) / (k : ℝ) * ringAvgMinus F -
              ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * ringAvgMinus F := by
          field_simp; ring
        nlinarith

/-! ### 3. Translation-Invariant Routing Construction & Lemma 4 Achievability -/

/-- Translation-invariant routing flow on `ZMod m` with clockwise split probabilities `θ δ ∈ [0, 1]`. -/
noncomputable def ringThetaFlowFn (m : ℕ) [NeZero m] (D : ℝ) (θ : ℕ → ℝ)
    (s t : ZMod m) (l : ZMod m × ZMod m) : ℝ :=
  if s = t then 0
  else
    let ρ := D / ((m : ℝ) - 1)
    let δ := (t - s).val
    if l.2 = l.1 + 1 then
      if (l.1 - s).val < δ then θ δ * ρ else 0
    else if l.2 = l.1 - 1 then
      if (s - l.1).val < (s - t).val then (1 - θ δ) * ρ else 0
    else 0

private lemma zmod_neg_one_ne_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (v : ZMod m) :
    v - 1 ≠ v + 1 := by
  intro heq
  have htwo : (2 : ZMod m) = 0 := by
    have : (v + 1) - (v - 1) = 0 := by rw [heq, sub_self]
    ring_nf at this; exact this
  have hval2 : (2 : ZMod m).val = 2 := zmod_val_two hm
  rw [htwo, ZMod.val_zero] at hval2
  omega

private lemma zmod_val_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : ZMod m) (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha (by
    rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]))
  have hlt : a.val - 1 < m := lt_of_le_of_lt (Nat.sub_le _ _) a.val_lt
  have hcast : ((a.val - 1 : ℕ) : ZMod m) = a - 1 := by
    have : ((a.val - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = a := by
      rw [← Nat.cast_add, Nat.sub_add_cancel ha_pos, ZMod.natCast_zmod_val]
    rw [Nat.cast_one] at this
    exact eq_sub_of_add_eq this
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma zmod_val_neg_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ((-1 : ZMod m)).val = m - 1 := by
  have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    have : ((m - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ m), ZMod.natCast_self]
    rw [Nat.cast_one] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Flow conservation for `ringThetaFlowFn`. -/
lemma ringThetaFlowFn_conservation {m : ℕ} [NeZero m] (hm : 3 ≤ m) (D : ℝ) (θ : ℕ → ℝ)
    (s t v : ZMod m) :
    (∑ u : ZMod m, ringThetaFlowFn m D θ s t (v, u)) -
    (∑ u : ZMod m, ringThetaFlowFn m D θ s t (u, v)) =
      (if v = s then ringUniformDemand m D s t else 0) -
      (if v = t then ringUniformDemand m D s t else 0) := by
  by_cases hst : s = t
  · subst hst; simp [ringThetaFlowFn, ringUniformDemand]
  · have hne_v : v + 1 ≠ v - 1 := (zmod_neg_one_ne_one hm v).symm
    have hout : ∑ u : ZMod m, ringThetaFlowFn m D θ s t (v, u) =
        ringThetaFlowFn m D θ s t (v, v + 1) + ringThetaFlowFn m D θ s t (v, v - 1) := by
      rw [← Finset.sum_subset (s₁ := {v + 1, v - 1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_v]
      · intro u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        unfold ringThetaFlowFn
        simp [hst, hu.1, hu.2]
    have hin : ∑ u : ZMod m, ringThetaFlowFn m D θ s t (u, v) =
        ringThetaFlowFn m D θ s t (v - 1, v) + ringThetaFlowFn m D θ s t (v + 1, v) := by
      have hne' : v - 1 ≠ v + 1 := zmod_neg_one_ne_one hm v
      rw [← Finset.sum_subset (s₁ := {v - 1, v + 1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne']
      · intro u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        unfold ringThetaFlowFn
        have h1 : v ≠ u + 1 := fun h => hu.1 (eq_sub_of_add_eq h.symm)
        have h2 : v ≠ u - 1 := fun h => hu.2 (eq_add_of_sub_eq h.symm)
        simp [hst, h1, h2]
    rw [hout, hin]
    -- Simplify each of the 4 terms
    set ρ := D / ((m : ℝ) - 1)
    set δ := (t - s).val
    have hδ_pos : 0 < δ := Nat.pos_of_ne_zero (fun h => hst (by
      have : t - s = 0 := by rw [← ZMod.natCast_zmod_val (t - s)]; change (δ : ZMod m) = 0; rw [h, Nat.cast_zero]
      exact (sub_eq_zero.mp this).symm))
    have hδ_lt : δ < m := (t - s).val_lt
    have hδ'_pos : 0 < (s - t).val := Nat.pos_of_ne_zero (fun h => hst (by
      have : s - t = 0 := by rw [← ZMod.natCast_zmod_val (s - t), h, Nat.cast_zero]
      exact sub_eq_zero.mp this))
    have hδ'_lt : (s - t).val < m := (s - t).val_lt
    have ht1 : ringThetaFlowFn m D θ s t (v, v + 1) =
        if (v - s).val < δ then θ δ * ρ else 0 := by
      unfold ringThetaFlowFn; simp [hst, ρ, δ]
    have ht2 : ringThetaFlowFn m D θ s t (v, v - 1) =
        if (s - v).val < (s - t).val then (1 - θ δ) * ρ else 0 := by
      unfold ringThetaFlowFn; simp [hst, zmod_neg_one_ne_one hm v, ρ, δ]
    have ht3 : ringThetaFlowFn m D θ s t (v - 1, v) =
        if (v - 1 - s).val < δ then θ δ * ρ else 0 := by
      unfold ringThetaFlowFn; simp [hst, ρ, δ]
    have ht4 : ringThetaFlowFn m D θ s t (v + 1, v) =
        if (s - (v + 1)).val < (s - t).val then (1 - θ δ) * ρ else 0 := by
      unfold ringThetaFlowFn
      have hne1 : v ≠ v + 1 + 1 := by
        intro h; exact zmod_neg_one_ne_one hm (v + 1) (by linear_combination h)
      simp [hst, hne1, ρ, δ]
    rw [ht1, ht2, ht3, ht4]
    -- Compare clockwise out - in, and counter-clockwise out - in
    have hcw : (if (v - s).val < δ then θ δ * ρ else 0) -
        (if (v - 1 - s).val < δ then θ δ * ρ else 0) =
        (if v = s then θ δ * ρ else 0) - (if v = t then θ δ * ρ else 0) := by
      by_cases hvs : v = s
      · subst hvs
        have h1 : (v - 1 - v : ZMod m) = -1 := by ring
        rw [sub_self, ZMod.val_zero, h1, zmod_val_neg_one hm]
        have hnot : ¬ (m - 1 < δ) := by omega
        simp [hδ_pos, hnot, hst]
      · by_cases hvt : v = t
        · subst hvt
          have h1 : v - 1 - s = (v - s) - 1 := by ring
          rw [h1, zmod_val_sub_one hm (v - s) (sub_ne_zero.mpr hvs)]
          have hlt : δ - 1 < δ := by omega
          simp [δ, hlt, hvs]
        · have h1 : v - 1 - s = (v - s) - 1 := by ring
          rw [h1, zmod_val_sub_one hm (v - s) (sub_ne_zero.mpr hvs)]
          have hne_val : (v - s).val ≠ δ := fun heq => hvt (by
            have : v - s = t - s := by
              rw [← ZMod.natCast_zmod_val (v - s), ← ZMod.natCast_zmod_val (t - s), heq]
            exact sub_left_inj.mp this)
          have hpos_vs : 0 < (v - s).val := Nat.pos_of_ne_zero (fun h => hvs (by
            have : v - s = 0 := by rw [← ZMod.natCast_zmod_val (v - s), h, Nat.cast_zero]
            exact sub_eq_zero.mp this))
          have hiff : ((v - s).val - 1 < δ) ↔ ((v - s).val < δ) := by omega
          simp [hvs, hvt, hiff]
    have hccw : (if (s - v).val < (s - t).val then (1 - θ δ) * ρ else 0) -
        (if (s - (v + 1)).val < (s - t).val then (1 - θ δ) * ρ else 0) =
        (if v = s then (1 - θ δ) * ρ else 0) - (if v = t then (1 - θ δ) * ρ else 0) := by
      by_cases hvs : v = s
      · subst hvs
        have h1 : (v - (v + 1) : ZMod m) = -1 := by ring
        rw [sub_self, ZMod.val_zero, h1, zmod_val_neg_one hm]
        have hnot : ¬ (m - 1 < (v - t).val) := by omega
        simp [hδ'_pos, hnot, hst]
      · by_cases hvt : v = t
        · subst hvt
          have h1 : s - (v + 1) = (s - v) - 1 := by ring
          rw [h1, zmod_val_sub_one hm (s - v) (sub_ne_zero.mpr (Ne.symm hvs))]
          have hlt : (s - v).val - 1 < (s - v).val := by omega
          simp [hlt, hvs]
        · have h1 : s - (v + 1) = (s - v) - 1 := by ring
          rw [h1, zmod_val_sub_one hm (s - v) (sub_ne_zero.mpr (Ne.symm hvs))]
          have hne_val : (s - v).val ≠ (s - t).val := fun heq => hvt (by
            have : s - v = s - t := by
              rw [← ZMod.natCast_zmod_val (s - v), ← ZMod.natCast_zmod_val (s - t), heq]
            exact sub_right_inj.mp this)
          have hpos_sv : 0 < (s - v).val := Nat.pos_of_ne_zero (fun h => hvs (by
            have : s - v = 0 := by rw [← ZMod.natCast_zmod_val (s - v), h, Nat.cast_zero]
            exact (sub_eq_zero.mp this).symm))
          have hiff : ((s - v).val - 1 < (s - t).val) ↔ ((s - v).val < (s - t).val) := by omega
          simp [hvs, hvt, hiff]
    unfold ringUniformDemand
    simp only [hst, ↓reduceIte]
    have hcomb : (if v = s then θ δ * ρ else 0) + (if v = s then (1 - θ δ) * ρ else 0) =
        (if v = s then ρ else 0) := by split_ifs <;> ring
    have hcomb2 : (if v = t then θ δ * ρ else 0) + (if v = t then (1 - θ δ) * ρ else 0) =
        (if v = t then ρ else 0) := by split_ifs <;> ring
    linarith

/-- Uniform clockwise link load of `ringThetaFlowFn` at every vertex `v`. -/
lemma ringThetaFlowFn_load_plus {m : ℕ} [NeZero m] (hm : 3 ≤ m) (D : ℝ) (θ : ℕ → ℝ)
    (v : ZMod m) :
    ∑ s : ZMod m, ∑ t : ZMod m, ringThetaFlowFn m D θ s t (v, v + 1) =
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ := by
  set ρ := D / ((m : ℝ) - 1)
  -- Reindex `t = s + d`
  have h1 : ∀ s : ZMod m,
      ∑ t : ZMod m, ringThetaFlowFn m D θ s t (v, v + 1) =
      ∑ d : ZMod m, if d = 0 then 0 else if (v - s).val < d.val then θ d.val * ρ else 0 := by
    intro s
    symm
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun d => ?_
    simp only [Equiv.coe_addLeft, ringThetaFlowFn, add_sub_cancel_left, ↓reduceIte]
    by_cases hd : d = 0
    · simp [hd]
    · have hne : s ≠ s + d := fun h => hd (by
        have := congrArg (· - s) h; simp at this; exact this.symm)
      simp [hd, hne, ρ]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h0 : (0 : ZMod m) ∈ (Finset.univ : Finset (ZMod m)) := Finset.mem_univ 0
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
  -- For each nonzero `d`, the inner sum over `s` counts `{ s : (v - s).val < d.val }`, which has size `d.val`.
  have hinner : ∀ d ∈ Finset.univ.erase (0 : ZMod m),
      (∑ s : ZMod m, if d = 0 then 0 else if (v - s).val < d.val then θ d.val * ρ else 0) =
      (d.val : ℝ) * (θ d.val * ρ) := by
    intro d hd
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
    simp only [hne, ↓reduceIte]
    -- Reindex `u = v - s` via `Equiv.subLeft v`
    have hre : ∑ s : ZMod m, (if (v - s).val < d.val then θ d.val * ρ else 0) =
        ∑ u : ZMod m, (if u.val < d.val then θ d.val * ρ else 0) :=
      Fintype.sum_equiv (Equiv.subLeft v) _ _ fun s => rfl
    rw [hre, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun u : ZMod m => u.val < d.val)).card = d.val := by
      have hbij : (Finset.univ.filter (fun u : ZMod m => u.val < d.val)).card =
          (Finset.range d.val).card := by
        refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro a _ b _ h; rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
        · intro k hk
          have hkm : k < m := lt_trans (Finset.mem_range.mp hk) d.val_lt
          refine ⟨(k : ZMod m), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm]
            exact Finset.mem_range.mp hk
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm]
      rw [hbij, Finset.card_range]
    exact_mod_cast hcard
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
  · intro d hd
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hne (by
      rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero]))
    exact Finset.mem_Icc.mpr ⟨hpos, by have := d.val_lt; omega⟩
  · intro a _ b _ h; rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
  · intro δ hδ
    have hδ1 := (Finset.mem_Icc.mp hδ).1
    have hδm := (Finset.mem_Icc.mp hδ).2
    refine ⟨(δ : ZMod m), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro heq
      have hv : ((δ : ZMod m)).val = δ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [heq, ZMod.val_zero] at hv; omega
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · intro d _; ring

/-- Uniform counter-clockwise link load of `ringThetaFlowFn` at every vertex `v`. -/
lemma ringThetaFlowFn_load_minus {m : ℕ} [NeZero m] (hm : 3 ≤ m) (D : ℝ) (θ : ℕ → ℝ)
    (v : ZMod m) :
    ∑ s : ZMod m, ∑ t : ZMod m, ringThetaFlowFn m D θ s t (v, v - 1) =
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) := by
  set ρ := D / ((m : ℝ) - 1)
  have h1 : ∀ s : ZMod m,
      ∑ t : ZMod m, ringThetaFlowFn m D θ s t (v, v - 1) =
      ∑ d : ZMod m, if d = 0 then 0 else
        if (s - v).val < (-d).val then (1 - θ d.val) * ρ else 0 := by
    intro s
    symm
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun d => ?_
    simp only [Equiv.coe_addLeft, ringThetaFlowFn, add_sub_cancel_left, sub_add_cancel_left,
      zmod_neg_one_ne_one hm v, ↓reduceIte]
    by_cases hd : d = 0
    · simp [hd]
    · have hne : s ≠ s + d := fun h => hd (by
        have := congrArg (· - s) h; simp at this; exact this.symm)
      simp [hd, hne, ρ]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h0 : (0 : ZMod m) ∈ (Finset.univ : Finset (ZMod m)) := Finset.mem_univ 0
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
  have hinner : ∀ d ∈ Finset.univ.erase (0 : ZMod m),
      (∑ s : ZMod m, if d = 0 then 0 else
        if (s - v).val < (-d).val then (1 - θ d.val) * ρ else 0) =
      (((-d).val : ℝ)) * ((1 - θ d.val) * ρ) := by
    intro d hd
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
    simp only [hne, ↓reduceIte]
    have hre : ∑ s : ZMod m, (if (s - v).val < (-d).val then (1 - θ d.val) * ρ else 0) =
        ∑ u : ZMod m, (if u.val < (-d).val then (1 - θ d.val) * ρ else 0) :=
      Fintype.sum_equiv (Equiv.subRight v) _ _ fun s => rfl
    rw [hre, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun u : ZMod m => u.val < (-d).val)).card = (-d).val := by
      have hbij : (Finset.univ.filter (fun u : ZMod m => u.val < (-d).val)).card =
          (Finset.range (-d).val).card := by
        refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro a _ b _ h; rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
        · intro k hk
          have hkm : k < m := lt_trans (Finset.mem_range.mp hk) (-d).val_lt
          refine ⟨(k : ZMod m), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm]
            exact Finset.mem_range.mp hk
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm]
      rw [hbij, Finset.card_range]
    exact_mod_cast hcard
  rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
  · intro d hd
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hne (by
      rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero]))
    exact Finset.mem_Icc.mpr ⟨hpos, by have := d.val_lt; omega⟩
  · intro a _ b _ h; rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
  · intro δ hδ
    have hδ1 := (Finset.mem_Icc.mp hδ).1
    have hδm := (Finset.mem_Icc.mp hδ).2
    refine ⟨(δ : ZMod m), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro heq
      have hv : ((δ : ZMod m)).val = δ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [heq, ZMod.val_zero] at hv; omega
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · intro d hd
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hneg_val : (-d).val = m - d.val := zmod_val_neg_of_ne_zero hne
    rw [hneg_val, Nat.cast_sub (le_of_lt d.val_lt)]
    ring

/-- Helper: sum of `1 .. n` in `ℝ`. -/
private lemma sum_Icc_one_nat (n : ℕ) :
    ∑ δ ∈ Finset.Icc 1 n, (δ : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
  sum_Icc_one_real n

/-- Helper: sum of `m - δ` for `δ ∈ Icc (k + 1) (m - 1)` in `ℝ`. -/
private lemma sum_Icc_tail_sub {m k : ℕ} (hkm : k ≤ m - 1) :
    ∑ δ ∈ Finset.Icc (k + 1) (m - 1), ((m : ℝ) - (δ : ℝ)) =
      ((m : ℝ) - (k : ℝ) - 1) * ((m : ℝ) - (k : ℝ)) / 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := by omega
    subst hk0; simp
  have hbij : ∑ δ ∈ Finset.Icc (k + 1) (m - 1), ((m : ℝ) - (δ : ℝ)) =
      ∑ t ∈ Finset.Icc 1 (m - k - 1), (t : ℝ) := by
    refine Finset.sum_bij (fun δ _ => m - δ) ?_ ?_ ?_ ?_
    · intro δ hδ; simp only [Finset.mem_Icc] at hδ ⊢; omega
    · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
    · intro t ht; refine ⟨m - t, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at ht ⊢; omega
      · simp only [Finset.mem_Icc] at ht; omega
    · intro δ hδ
      have hle : δ ≤ m := by have := (Finset.mem_Icc.mp hδ).2; omega
      rw [Nat.cast_sub hle]
  rw [hbij, sum_Icc_one_nat]
  have hcast : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
    have h2 : (m - k - 1) + k + 1 = m := by omega
    have hR : ((m - k - 1 : ℕ) : ℝ) + (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h2
    linarith
  rw [hcast]; ring

/-- **Lemma 4 (Achievability, `b⁺ ≤ b⁻` case):** explicit optimal clockwise probabilities
    `θ* : ℕ → ℝ` attaining `f⁺ ≤ b⁺`, `f⁻ ≤ b⁻`, and `f⁺ + f⁻ ≤ ringPhi m D b⁺ b⁻`. -/
private lemma ring_optimal_theta_le {m : ℕ} (hm : 3 ≤ m)
    {bp bm D : ℝ} (hbp : 0 ≤ bp) (hbm : bp ≤ bm) (hD0 : 0 ≤ D) (hDmax : D ≤ ringDmax m bp bm) :
    ∃ θ : ℕ → ℝ, (∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1) ∧
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ ≤ bp ∧
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤ bm ∧
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ +
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤
        ringPhi m D bp bm := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  by_cases hDz : D = 0
  · subst hDz
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩
    · simp [hbp]
    · simp [le_trans hbp hbm]
    · simp only [zero_div, zero_mul, add_zero]
      unfold ringPhi; rw [dif_pos hm]
      exact le_max_of_le_left (by simp)
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    set ρ := D / ((m : ℝ) - 1)
    have hρpos : 0 < ρ := div_pos hDpos hm1_pos
    set h := (m - 1) / 2
    have hh1 : 1 ≤ h := by omega
    have hDmax_k : ∀ k ∈ Finset.Icc 1 (m - 1),
        D ≤ 2 * ((m : ℝ) - 1) / (m : ℝ) * (bp / (k : ℝ) + bm / ((m : ℝ) - (k : ℝ))) := by
      intro k hk
      have h' := hDmax
      unfold ringDmax at h'
      rw [dif_pos hm, Finset.le_inf'_iff] at h'
      exact h' k hk
    by_cases hcase1 : (h : ℝ) * ((h : ℝ) + 1) / 2 * ρ ≤ bp
    · -- Case 1: shortest-path regime
      by_cases heven : Even m
      · obtain ⟨q, rfl⟩ := heven
        have hq : 2 ≤ q := by omega
        have hh_eq : h = q - 1 := by omega
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        set θq := min (1 : ℝ) ((bp - (q : ℝ) * ((q : ℝ) - 1) / 2 * ρ) / ((q : ℝ) * ρ))
        have hθq0 : 0 ≤ θq := by
          apply le_min zero_le_one
          apply div_nonneg _ (mul_nonneg hqpos.le hρpos.le)
          have hhcast : (h : ℝ) = (q : ℝ) - 1 := by
            rw [hh_eq, Nat.cast_sub (by omega : 1 ≤ q)]; simp
          rw [hhcast] at hcase1
          nlinarith
        have hθq1 : θq ≤ 1 := min_le_left _ _
        let θ : ℕ → ℝ := fun δ => if δ ≤ q - 1 then 1 else if δ = q then θq else 0
        have hθ_bnd : ∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1 := by
          intro δ; simp only [θ]
          split_ifs <;> exact ⟨by linarith, by linarith⟩
        -- Split `Icc 1 (2q - 1)` into `Icc 1 (q - 1)`, `{q}`, `Icc (q + 1) (2q - 1)`
        have hpart : Finset.Icc 1 (q + q - 1) =
            Finset.Icc 1 (q - 1) ∪ ({q} ∪ Finset.Icc (q + 1) (q + q - 1)) := by
          ext δ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        have hd1 : Disjoint (Finset.Icc 1 (q - 1)) ({q} ∪ Finset.Icc (q + 1) (q + q - 1)) := by
          rw [Finset.disjoint_left]; intro δ h1 h2
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at h1 h2; omega
        have hd2 : Disjoint ({q} : Finset ℕ) (Finset.Icc (q + 1) (q + q - 1)) := by
          rw [Finset.disjoint_left]; intro δ h1 h2
          simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
        have hfp_eq : ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1), (δ : ℝ) * θ δ =
            (q : ℝ) * ((q : ℝ) - 1) / 2 * ρ + (q : ℝ) * θq * ρ := by
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
          have s1 : ∑ δ ∈ Finset.Icc 1 (q - 1), (δ : ℝ) * θ δ =
              ((q : ℝ) - 1) * (q : ℝ) / 2 := by
            have heq : ∀ δ ∈ Finset.Icc 1 (q - 1), (δ : ℝ) * θ δ = (δ : ℝ) := by
              intro δ hδ; simp [θ, (Finset.mem_Icc.mp hδ).2]
            rw [Finset.sum_congr rfl heq, sum_Icc_one_nat, Nat.cast_sub (by omega : 1 ≤ q)]
            ring
          have s2 : (q : ℝ) * θ q = (q : ℝ) * θq := by
            have hnot : ¬ (q ≤ q - 1) := by omega
            simp [θ, hnot]
          have s3 : ∑ δ ∈ Finset.Icc (q + 1) (q + q - 1), (δ : ℝ) * θ δ = 0 := by
            refine Finset.sum_eq_zero fun δ hδ => ?_
            have h1 := (Finset.mem_Icc.mp hδ).1
            have hnot1 : ¬ (δ ≤ q - 1) := by omega
            have hnot2 : δ ≠ q := by omega
            simp [θ, hnot1, hnot2]
          rw [s1, s2, s3]; ring
        have hfm_eq : ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1), (((q + q : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) =
            (q : ℝ) * (1 - θq) * ρ + (q : ℝ) * ((q : ℝ) - 1) / 2 * ρ := by
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
          have s1 : ∑ δ ∈ Finset.Icc 1 (q - 1), (((q + q : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) = 0 := by
            refine Finset.sum_eq_zero fun δ hδ => ?_
            simp [θ, (Finset.mem_Icc.mp hδ).2]
          have s2 : (((q + q : ℕ) : ℝ) - (q : ℝ)) * (1 - θ q) = (q : ℝ) * (1 - θq) := by
            have hnot : ¬ (q ≤ q - 1) := by omega
            simp only [θ, hnot, ↓reduceIte]; push_cast; ring
          have s3 : ∑ δ ∈ Finset.Icc (q + 1) (q + q - 1),
              (((q + q : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
            have heq : ∀ δ ∈ Finset.Icc (q + 1) (q + q - 1),
                (((q + q : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) = ((q + q : ℕ) : ℝ) - (δ : ℝ) := by
              intro δ hδ
              have h1 := (Finset.mem_Icc.mp hδ).1
              have hnot1 : ¬ (δ ≤ q - 1) := by omega
              have hnot2 : δ ≠ q := by omega
              simp [θ, hnot1, hnot2]
            rw [Finset.sum_congr rfl heq, sum_Icc_tail_sub (m := q + q) (k := q) (by omega)]
            push_cast; ring
          rw [s1, s2, s3]; ring
        have hfp_le : ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1), (δ : ℝ) * θ δ ≤ bp := by
          rw [hfp_eq]
          have hle2 : θq ≤ (bp - (q : ℝ) * ((q : ℝ) - 1) / 2 * ρ) / ((q : ℝ) * ρ) := min_le_right _ _
          have hqρ : 0 < (q : ℝ) * ρ := mul_pos hqpos hρpos
          have := (le_div_iff₀ hqρ).mp hle2
          linarith
        have hsum_eq : ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1), (δ : ℝ) * θ δ +
            ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1), (((q + q : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) =
            (q : ℝ) ^ 2 * ρ := by
          rw [hfp_eq, hfm_eq]; ring
        have hfm_le : ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1),
            (((q + q : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤ bm := by
          rcases le_total 1 ((bp - (q : ℝ) * ((q : ℝ) - 1) / 2 * ρ) / ((q : ℝ) * ρ)) with h1 | h1
          · have hθ1 : θq = 1 := min_eq_left h1
            rw [hfm_eq, hθ1]
            have hqρ : 0 < (q : ℝ) * ρ := mul_pos hqpos hρpos
            have hbp_ge : (q : ℝ) * ((q : ℝ) + 1) / 2 * ρ ≤ bp := by
              have := (le_div_iff₀ hqρ).mp h1; linarith
            nlinarith
          · have hθ2 : θq = (bp - (q : ℝ) * ((q : ℝ) - 1) / 2 * ρ) / ((q : ℝ) * ρ) := min_eq_right h1
            have hfp_bp : ρ * ∑ δ ∈ Finset.Icc 1 (q + q - 1), (δ : ℝ) * θ δ = bp := by
              rw [hfp_eq, hθ2]
              have hqρ : (q : ℝ) * ρ ≠ 0 := ne_of_gt (mul_pos hqpos hρpos)
              field_simp; ring
            have hDq := hDmax_k q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hq2ρ : (q : ℝ) ^ 2 * ρ ≤ bp + bm := by
              have hqq : (((q + q : ℕ) : ℝ) - (q : ℝ)) = (q : ℝ) := by push_cast; ring
              rw [hqq] at hDq
              have hm_cast : ((q + q : ℕ) : ℝ) = 2 * (q : ℝ) := by push_cast; ring
              rw [hm_cast] at hDq
              have hne1 : 2 * (q : ℝ) - 1 ≠ 0 := by
                have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
                linarith
              have hne2 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
              simp only [ρ]
              rw [hm_cast]
              have h1 : 2 * (2 * (q : ℝ) - 1) / (2 * (q : ℝ)) * (bp / (q : ℝ) + bm / (q : ℝ)) =
                  (2 * (q : ℝ) - 1) * (bp + bm) / ((q : ℝ) ^ 2) := by field_simp
              rw [h1, le_div_iff₀ (sq_pos_of_pos hqpos)] at hDq
              rw [mul_div_assoc', div_le_iff₀ (by
                have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
                linarith)]
              nlinarith
            linarith
        have hphi_eq : ((q + q : ℕ) : ℝ) * ringEllBar (q + q) / (((q + q : ℕ) : ℝ) - 1) * D =
            (q : ℝ) ^ 2 * ρ := by
          unfold ringEllBar
          rw [if_pos ⟨q, rfl⟩]
          simp only [ρ]; push_cast; ring
        refine ⟨θ, hθ_bnd, hfp_le, hfm_le, ?_⟩
        rw [hsum_eq, ← hphi_eq]
        unfold ringPhi; rw [dif_pos hm]; exact le_max_left _ _
      · -- Odd `m = 2h + 1`
        have hodd : Odd m := Nat.not_even_iff_odd.mp heven
        obtain ⟨h', rfl⟩ := hodd
        have hh_eq : h = h' := by omega
        let θ : ℕ → ℝ := fun δ => if δ ≤ h' then 1 else 0
        have hθ_bnd : ∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1 := by
          intro δ; simp only [θ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        have hpart : Finset.Icc 1 (2 * h' + 1 - 1) =
            Finset.Icc 1 h' ∪ Finset.Icc (h' + 1) (2 * h') := by
          ext δ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 h') (Finset.Icc (h' + 1) (2 * h')) := by
          rw [Finset.disjoint_left]; intro δ h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        have hfp_eq : ρ * ∑ δ ∈ Finset.Icc 1 (2 * h' + 1 - 1), (δ : ℝ) * θ δ =
            (h' : ℝ) * ((h' : ℝ) + 1) / 2 * ρ := by
          rw [hpart, Finset.sum_union hdisj]
          have s1 : ∑ δ ∈ Finset.Icc 1 h', (δ : ℝ) * θ δ = (h' : ℝ) * ((h' : ℝ) + 1) / 2 := by
            have heq : ∀ δ ∈ Finset.Icc 1 h', (δ : ℝ) * θ δ = (δ : ℝ) := by
              intro δ hδ; simp [θ, (Finset.mem_Icc.mp hδ).2]
            rw [Finset.sum_congr rfl heq, sum_Icc_one_nat]
          have s2 : ∑ δ ∈ Finset.Icc (h' + 1) (2 * h'), (δ : ℝ) * θ δ = 0 := by
            refine Finset.sum_eq_zero fun δ hδ => ?_
            have hnot : ¬ (δ ≤ h') := by have := (Finset.mem_Icc.mp hδ).1; omega
            simp [θ, hnot]
          rw [s1, s2]; ring
        have hfm_eq : ρ * ∑ δ ∈ Finset.Icc 1 (2 * h' + 1 - 1),
            (((2 * h' + 1 : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) =
            (h' : ℝ) * ((h' : ℝ) + 1) / 2 * ρ := by
          rw [hpart, Finset.sum_union hdisj]
          have s1 : ∑ δ ∈ Finset.Icc 1 h',
              (((2 * h' + 1 : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) = 0 := by
            refine Finset.sum_eq_zero fun δ hδ => ?_
            simp [θ, (Finset.mem_Icc.mp hδ).2]
          have s2 : ∑ δ ∈ Finset.Icc (h' + 1) (2 * h'),
              (((2 * h' + 1 : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) =
              (h' : ℝ) * ((h' : ℝ) + 1) / 2 := by
            have heq : ∀ δ ∈ Finset.Icc (h' + 1) (2 * h'),
                (((2 * h' + 1 : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) =
                ((2 * h' + 1 : ℕ) : ℝ) - (δ : ℝ) := by
              intro δ hδ
              have hnot : ¬ (δ ≤ h') := by have := (Finset.mem_Icc.mp hδ).1; omega
              simp [θ, hnot]
            rw [Finset.sum_congr rfl heq]
            have htail := sum_Icc_tail_sub (m := 2 * h' + 1) (k := h') (by omega)
            simp only [Nat.add_sub_cancel] at htail
            rw [htail]; push_cast; ring
          rw [s1, s2]; ring
        have hfp_le : ρ * ∑ δ ∈ Finset.Icc 1 (2 * h' + 1 - 1), (δ : ℝ) * θ δ ≤ bp := by
          rw [hfp_eq, ← hh_eq]; exact hcase1
        have hfm_le : ρ * ∑ δ ∈ Finset.Icc 1 (2 * h' + 1 - 1),
            (((2 * h' + 1 : ℕ) : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤ bm := by
          rw [hfm_eq, ← hh_eq]; exact le_trans hcase1 hbm
        have hphi_eq : ((2 * h' + 1 : ℕ) : ℝ) * ringEllBar (2 * h' + 1) /
            (((2 * h' + 1 : ℕ) : ℝ) - 1) * D = (h' : ℝ) * ((h' : ℝ) + 1) * ρ := by
          unfold ringEllBar
          rw [if_neg heven]
          have hne : ((2 * h' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          simp only [ρ]; field_simp; push_cast; ring
        refine ⟨θ, hθ_bnd, hfp_le, hfm_le, ?_⟩
        rw [hfp_eq, hfm_eq]
        have hsum : (h' : ℝ) * ((h' : ℝ) + 1) / 2 * ρ + (h' : ℝ) * ((h' : ℝ) + 1) / 2 * ρ =
            (h' : ℝ) * ((h' : ℝ) + 1) * ρ := by ring
        rw [hsum, ← hphi_eq]
        unfold ringPhi; rw [dif_pos hm]; exact le_max_left _ _
    · -- Case 2: `bp < h(h+1)/2 * ρ` — detour regime!
      push_neg at hcase1
      -- Pick the least `k ∈ {1, ..., h}` such that `bp < k(k+1)/2 * ρ`.
      have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ h ∧ bp < (k : ℝ) * ((k : ℝ) + 1) / 2 * ρ :=
        ⟨h, hh1, le_rfl, hcase1⟩
      let S : Finset ℕ := (Finset.Icc 1 h).filter (fun k : ℕ => bp < (k : ℝ) * ((k : ℝ) + 1) / 2 * ρ)
      have hSne : S.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, le_rfl⟩, hcase1⟩⟩
      let k := S.min' hSne
      have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
      have hkh : k ≤ h := (Finset.mem_Icc.mp hk_mem.1).2
      have hk_gt : bp < (k : ℝ) * ((k : ℝ) + 1) / 2 * ρ := hk_mem.2
      have hk_le : ((k : ℝ) - 1) * (k : ℝ) / 2 * ρ ≤ bp := by
        by_cases hk_eq1 : k = 1
        · rw [hk_eq1]; simp [hbp]
        · have hk1_mem : k - 1 ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          by_contra hlt
          push_neg at hlt
          have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk1
          have hmemS : k - 1 ∈ S := Finset.mem_filter.mpr ⟨hk1_mem, by rw [hk1_cast]; linarith⟩
          have hle_min := Finset.min'_le S (k - 1) hmemS
          omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkρ_pos : 0 < (k : ℝ) * ρ := mul_pos hk_pos hρpos
      set θk := (bp - ((k : ℝ) - 1) * (k : ℝ) / 2 * ρ) / ((k : ℝ) * ρ)
      have hθk0 : 0 ≤ θk := div_nonneg (by linarith) hkρ_pos.le
      have hθk1 : θk ≤ 1 := by
        rw [div_le_iff₀ hkρ_pos]
        linarith
      let θ : ℕ → ℝ := fun δ => if δ ≤ k - 1 then 1 else if δ = k then θk else 0
      have hθ_bnd : ∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1 := by
        intro δ; simp only [θ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hkm : k ≤ m - 1 := by omega
      have hpart : Finset.Icc 1 (m - 1) =
          Finset.Icc 1 (k - 1) ∪ ({k} ∪ Finset.Icc (k + 1) (m - 1)) := by
        ext δ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hd1 : Disjoint (Finset.Icc 1 (k - 1)) ({k} ∪ Finset.Icc (k + 1) (m - 1)) := by
        rw [Finset.disjoint_left]; intro δ h1 h2
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at h1 h2; omega
      have hd2 : Disjoint ({k} : Finset ℕ) (Finset.Icc (k + 1) (m - 1)) := by
        rw [Finset.disjoint_left]; intro δ h1 h2
        simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
      have hfp_eq : ρ * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ = bp := by
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
        have s1 : ∑ δ ∈ Finset.Icc 1 (k - 1), (δ : ℝ) * θ δ =
            ((k : ℝ) - 1) * (k : ℝ) / 2 := by
          have heq : ∀ δ ∈ Finset.Icc 1 (k - 1), (δ : ℝ) * θ δ = (δ : ℝ) := by
            intro δ hδ; simp [θ, (Finset.mem_Icc.mp hδ).2]
          rw [Finset.sum_congr rfl heq, sum_Icc_one_nat, Nat.cast_sub hk1]; ring
        have s2 : (k : ℝ) * θ k = (k : ℝ) * θk := by
          have hnot : ¬ (k ≤ k - 1) := by omega
          simp [θ, hnot]
        have s3 : ∑ δ ∈ Finset.Icc (k + 1) (m - 1), (δ : ℝ) * θ δ = 0 := by
          refine Finset.sum_eq_zero fun δ hδ => ?_
          have h1 := (Finset.mem_Icc.mp hδ).1
          have hnot1 : ¬ (δ ≤ k - 1) := by omega
          have hnot2 : δ ≠ k := by omega
          simp [θ, hnot1, hnot2]
        rw [s1, s2, s3]
        simp only [θk]
        have hne : (k : ℝ) * ρ ≠ 0 := ne_of_gt hkρ_pos
        field_simp; ring
      have hfm_eq : ρ * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) =
          (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
            ((m : ℝ) - (k : ℝ)) / (k : ℝ) * bp := by
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
        have s1 : ∑ δ ∈ Finset.Icc 1 (k - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) = 0 := by
          refine Finset.sum_eq_zero fun δ hδ => ?_
          simp [θ, (Finset.mem_Icc.mp hδ).2]
        have s2 : ((m : ℝ) - (k : ℝ)) * (1 - θ k) = ((m : ℝ) - (k : ℝ)) * (1 - θk) := by
          have hnot : ¬ (k ≤ k - 1) := by omega
          simp [θ, hnot]
        have s3 : ∑ δ ∈ Finset.Icc (k + 1) (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) =
            ((m : ℝ) - (k : ℝ) - 1) * ((m : ℝ) - (k : ℝ)) / 2 := by
          have heq : ∀ δ ∈ Finset.Icc (k + 1) (m - 1),
              ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) = (m : ℝ) - (δ : ℝ) := by
            intro δ hδ
            have h1 := (Finset.mem_Icc.mp hδ).1
            have hnot1 : ¬ (δ ≤ k - 1) := by omega
            have hnot2 : δ ≠ k := by omega
            simp [θ, hnot1, hnot2]
          rw [Finset.sum_congr rfl heq, sum_Icc_tail_sub hkm]
        rw [s1, s2, s3]
        simp only [θk, ρ]
        have hne1 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
        have hne2 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hne3 : D ≠ 0 := ne_of_gt hDpos
        field_simp; ring
      have hfm_le : ρ * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤ bm := by
        rw [hfm_eq]
        have hDk := hDmax_k k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)
        have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
          have hlt : k < m := by omega
          have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hlt
          linarith
        have hne1 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
        have hne2 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hne3 : (m : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hmk_pos
        have hne4 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have h1 : (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) * D ≤
            2 * ((m : ℝ) - 1) * (((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm) := by
          have hpos : 0 < (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by positivity
          have h2 : 2 * ((m : ℝ) - 1) / (m : ℝ) * (bp / (k : ℝ) + bm / ((m : ℝ) - (k : ℝ))) =
              2 * ((m : ℝ) - 1) * (((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm) /
                ((m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) := by field_simp
          rw [h2, le_div_iff₀ hpos] at hDk
          linarith
        have hpos_den : 0 < 2 * ((m : ℝ) - 1) * (k : ℝ) := by positivity
        rw [sub_le_iff_le_add]
        have hgoal : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D ≤
            bm + ((m : ℝ) - (k : ℝ)) / (k : ℝ) * bp := by
          have : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D * (2 * ((m : ℝ) - 1) * (k : ℝ)) ≤
              (bm + ((m : ℝ) - (k : ℝ)) / (k : ℝ) * bp) * (2 * ((m : ℝ) - 1) * (k : ℝ)) := by
            have hL : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D * (2 * ((m : ℝ) - 1) * (k : ℝ)) =
                (m : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) * D := by field_simp
            have hR : (bm + ((m : ℝ) - (k : ℝ)) / (k : ℝ) * bp) * (2 * ((m : ℝ) - 1) * (k : ℝ)) =
                2 * ((m : ℝ) - 1) * (((m : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm) := by field_simp; ring
            linarith
          exact le_of_mul_le_mul_right this hpos_den
        exact hgoal
      refine ⟨θ, hθ_bnd, hfp_eq.le, hfm_le, ?_⟩
      rw [hfp_eq, hfm_eq]
      have hsum_eq : bp + ((m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
          ((m : ℝ) - (k : ℝ)) / (k : ℝ) * bp) =
          (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
            ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * min bp bm := by
        rw [min_eq_left hbm]
        have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        field_simp; ring
      rw [hsum_eq]
      unfold ringPhi
      rw [dif_pos hm]
      exact le_max_of_le_right (Finset.le_sup' (s := Finset.Icc 1 ((m - 1) / 2))
        (f := fun j : ℕ =>
          (m : ℝ) * ((m : ℝ) - (j : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
            ((m : ℝ) - 2 * (j : ℝ)) / (j : ℝ) * min bp bm)
        (Finset.mem_Icc.mpr ⟨hk1, hkh⟩))

/-- **Lemma 4 (Achievability, general `(b⁺, b⁻)`):** for any `b⁺, b⁻ ≥ 0` and
    `0 ≤ D ≤ ringDmax m b⁺ b⁻`, there exist clockwise probabilities `θ* : ℕ → ℝ` in `[0, 1]`
    and a feasible translation-invariant multicommodity flow `F` on `ZMod m` whose link loads
    are uniform `f⁺ ≤ b⁺`, `f⁻ ≤ b⁻` with exact minimum volume `f⁺ + f⁻ = ringPhi m D b⁺ b⁻`. -/
theorem ring_allToAll_achievable {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {bp bm D : ℝ} (hbp : 0 ≤ bp) (hbm : 0 ≤ bm) (hD0 : 0 ≤ D) (hDmax : D ≤ ringDmax m bp bm) :
    ∃ θ : ℕ → ℝ, (∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1) ∧
      ∃ F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D),
        (∀ v : ZMod m, F.linkLoad (v, v + 1) =
          (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ) ∧
        (∀ v : ZMod m, F.linkLoad (v, v - 1) =
          (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ)) ∧
        ringAvgPlus F + ringAvgMinus F = ringPhi m D bp bm := by
  have htheta : ∃ θ : ℕ → ℝ, (∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1) ∧
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ ≤ bp ∧
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤ bm ∧
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ +
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) ≤
        ringPhi m D bp bm := by
    rcases le_total bp bm with hle | hle
    · exact ring_optimal_theta_le hm hbp hle hD0 hDmax
    · -- Symmetry swap: `ringDmax m bm bp = ringDmax m bp bm`, `ringPhi m D bm bp = ringPhi m D bp bm`
      have hDmax_sym : ringDmax m bm bp = ringDmax m bp bm := by
        unfold ringDmax
        rw [dif_pos hm, dif_pos hm]
        apply le_antisymm
        · rw [Finset.le_inf'_iff]; intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          have hle' := Finset.inf'_le
            (s := Finset.Icc 1 (m - 1))
            (f := fun j : ℕ =>
              2 * ((m : ℝ) - 1) / (m : ℝ) * (bm / (j : ℝ) + bp / ((m : ℝ) - (j : ℝ))))
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m - k ∈ Finset.Icc 1 (m - 1))
          have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hcast] at hle'
          have : (m : ℝ) - ((m : ℝ) - (k : ℝ)) = (k : ℝ) := by ring
          rw [this, add_comm] at hle'; exact hle'
        · rw [Finset.le_inf'_iff]; intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          have hle' := Finset.inf'_le
            (s := Finset.Icc 1 (m - 1))
            (f := fun j : ℕ =>
              2 * ((m : ℝ) - 1) / (m : ℝ) * (bp / (j : ℝ) + bm / ((m : ℝ) - (j : ℝ))))
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : m - k ∈ Finset.Icc 1 (m - 1))
          have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hcast] at hle'
          have : (m : ℝ) - ((m : ℝ) - (k : ℝ)) = (k : ℝ) := by ring
          rw [this, add_comm] at hle'; exact hle'
      have hPhi_sym : ringPhi m D bm bp = ringPhi m D bp bm := by
        unfold ringPhi; rw [dif_pos hm, dif_pos hm, min_comm]
      obtain ⟨θ0, hθ0, hfp0, hfm0, hsum0⟩ :=
        ring_optimal_theta_le hm hbm hle hD0 (hDmax_sym.symm ▸ hDmax)
      let θ : ℕ → ℝ := fun δ => 1 - θ0 (m - δ)
      have hθ_bnd : ∀ δ, 0 ≤ θ δ ∧ θ δ ≤ 1 := by
        intro δ; have := hθ0 (m - δ); exact ⟨by linarith, by linarith⟩
      have hswap1 : ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ =
          ∑ t ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (t : ℝ)) * (1 - θ0 t) := by
        refine Finset.sum_bij (fun δ _ => m - δ) ?_ ?_ ?_ ?_
        · intro δ hδ; simp only [Finset.mem_Icc] at hδ ⊢; omega
        · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
        · intro t ht; refine ⟨m - t, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at ht ⊢; omega
          · simp only [Finset.mem_Icc] at ht; omega
        · intro δ hδ
          have hle' : δ ≤ m := by have := (Finset.mem_Icc.mp hδ).2; omega
          rw [Nat.cast_sub hle']; simp only [θ]; ring
      have hswap2 : ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) =
          ∑ t ∈ Finset.Icc 1 (m - 1), (t : ℝ) * θ0 t := by
        refine Finset.sum_bij (fun δ _ => m - δ) ?_ ?_ ?_ ?_
        · intro δ hδ; simp only [Finset.mem_Icc] at hδ ⊢; omega
        · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
        · intro t ht; refine ⟨m - t, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at ht ⊢; omega
          · simp only [Finset.mem_Icc] at ht; omega
        · intro δ hδ
          have hle' : δ ≤ m := by have := (Finset.mem_Icc.mp hδ).2; omega
          rw [Nat.cast_sub hle']; simp only [θ]; ring
      rw [hPhi_sym] at hsum0
      refine ⟨θ, hθ_bnd, ?_, ?_, ?_⟩
      · rw [hswap1]; exact hfm0
      · rw [hswap2]; exact hfp0
      · rw [hswap1, hswap2]; linarith
  obtain ⟨θ, hθ_bnd, hfp_le, hfm_le, hsum_le⟩ := htheta
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let F : MultiCommodityFlow (ringLinks m) (ringCap m bp bm) (ringUniformDemand m D) :=
    { flow := ringThetaFlowFn m D θ
      flow_nonneg := fun s t l => by
        unfold ringThetaFlowFn
        dsimp only
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hθ_bnd _).1 (div_nonneg hD0 hm1_pos.le)
        · exact le_rfl
        · exact mul_nonneg (sub_nonneg.mpr (hθ_bnd (t - s).val).2) (div_nonneg hD0 hm1_pos.le)
        · exact le_rfl
        · exact le_rfl
      flow_support := fun s t l hl => by
        unfold ringThetaFlowFn
        have h1 : l.2 ≠ l.1 + 1 := fun h => hl (by
          unfold ringLinks; apply Finset.mem_union_left
          exact Finset.mem_image.mpr ⟨l.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩)
        have h2 : l.2 ≠ l.1 - 1 := fun h => hl (by
          unfold ringLinks; apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨l.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩)
        simp [h1, h2]
      conservation := ringThetaFlowFn_conservation hm D θ
      cap_bound := fun l hl => by
        unfold ringLinks at hl
        rcases Finset.mem_union.mp hl with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
          rw [ringThetaFlowFn_load_plus hm D θ v]
          unfold ringCap; simpa using hfp_le
        · rcases Finset.mem_image.mp h2 with ⟨v, _, rfl⟩
          rw [ringThetaFlowFn_load_minus hm D θ v]
          unfold ringCap; simpa [zmod_neg_one_ne_one hm v] using hfm_le }
  have hloadP : ∀ v : ZMod m, F.linkLoad (v, v + 1) =
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ :=
    fun v => ringThetaFlowFn_load_plus hm D θ v
  have hloadM : ∀ v : ZMod m, F.linkLoad (v, v - 1) =
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) :=
    fun v => ringThetaFlowFn_load_minus hm D θ v
  have havgP : ringAvgPlus F =
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), (δ : ℝ) * θ δ := by
    unfold ringAvgPlus
    simp_rw [hloadP, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have havgM : ringAvgMinus F =
      (D / ((m : ℝ) - 1)) * ∑ δ ∈ Finset.Icc 1 (m - 1), ((m : ℝ) - (δ : ℝ)) * (1 - θ δ) := by
    unfold ringAvgMinus
    simp_rw [hloadM, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have hconv := (ring_allToAll_converse hm hD0 F).2
  refine ⟨θ, hθ_bnd, F, hloadP, hloadM, ?_⟩
  linarith

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
