import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.RingAllToAll
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.ContraPolymatroid

/-!
# Torus Network Geometry, Axis-Projected Quasimetrics, and Dimension-Order All-to-All Flows

Defines the `d`-dimensional full-duplex torus `V = ∏_r ZMod (m r)` (`m r ≥ 3`) and establishes:
1. Disjointness of directional link sets `L_r^+`, `L_r^-` across all axes `r ∈ Fin d`.
2. Axis-`r`-projected directed quasimetric `d^{(r)}_{w⁺, w⁻}` and the exact multi-axis
   All-to-All converse reducing aggregate All-to-All loads `(f_r^+, f_r^-)` to Lemma 4's 1D
   ring inequalities with effective demand `D_r`.
3. Dimension-order All-to-All multicommodity flow construction realizing any per-axis
   clockwise split probabilities `θ_{r, δ} ∈ [0, 1]` with uniform directional loads `(f_r^+, f_r^-)`.
4. Collapse identity (Remark 3): when `b_r^+ = b_r^-`, `D_r ≤ D_r^{max}` iff `c_r^± ≥ 0` and
   `Φ_r(D_r; b_r, b_r) = ∑_{a : r ∈ E_a} Lbar_r^{(E_a)} R_A2A^{(a)}`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-! ### 1. Torus Vertex Space and Link Sets -/

/-- Vertex type of the `d`-dimensional torus `∏_{r : Fin d} ZMod (m r)`. -/
abbrev TorusVertex {d : ℕ} (m : Fin d → ℕ) := (r : Fin d) → ZMod (m r)

/-- Step one hop along axis `r` in direction `dir` (`true` = `+e_r`, `false` = `-e_r`). -/
def torusStep {d : ℕ} {m : Fin d → ℕ} (r : Fin d) (dir : Bool) (v : TorusVertex m) :
    TorusVertex m :=
  Function.update v r (if dir then v r + 1 else v r - 1)

/-- Directed links along axis `r` in direction `+1` (`L_r^+`). -/
def torusLinksPlus {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] (r : Fin d) :
    Finset (TorusVertex m × TorusVertex m) :=
  Finset.univ.image fun v : TorusVertex m => (v, torusStep r true v)

/-- Directed links along axis `r` in direction `-1` (`L_r^-`). -/
def torusLinksMinus {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] (r : Fin d) :
    Finset (TorusVertex m × TorusVertex m) :=
  Finset.univ.image fun v : TorusVertex m => (v, torusStep r false v)

/-- Directed links along all axes in `J ⊆ Fin d` (`L_J`). -/
def torusLinksSub {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] (J : Finset (Fin d)) :
    Finset (TorusVertex m × TorusVertex m) :=
  J.biUnion fun r => torusLinksPlus m r ∪ torusLinksMinus m r

/-- All directed nearest-neighbor links of the torus (`L = L_{[d]}`). -/
def torusLinks {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] :
    Finset (TorusVertex m × TorusVertex m) :=
  torusLinksSub m Finset.univ

/-- Total number of torus vertices `N = ∏_r m_r`. -/
def torusCard {d : ℕ} (m : Fin d → ℕ) : ℕ := ∏ r : Fin d, m r

lemma torusCard_eq_card {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)] :
    Fintype.card (TorusVertex m) = torusCard m := by
  unfold TorusVertex torusCard
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ => ZMod.card (m r)

lemma torusCard_cast_eq_axisProd {d : ℕ} (m : Fin d → ℕ) :
    (torusCard m : ℝ) = axisProd m Finset.univ := by
  unfold torusCard axisProd
  exact Nat.cast_prod _ _

private lemma zmod_one_ne_zero_of_three {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h, ZMod.val_zero] at h1
  omega

private lemma zmod_neg_one_ne_zero_of_three {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (-1 : ZMod n) ≠ 0 := by
  intro h
  exact zmod_one_ne_zero_of_three hn (neg_eq_zero.mp h)

private lemma zmod_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : ZMod n) :
    x + 1 ≠ x - 1 := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    have : (x + 1) - (x - 1) = 0 := by rw [h, sub_self]
    ring_nf at this; exact this
  have hv : ((2 : ℕ) : ZMod n).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.cast_ofNat] at hv
  rw [h2, ZMod.val_zero] at hv
  omega

/-- On a torus with `m_r ≥ 3`, `L_r^+` and `L_r^-` are disjoint for each `r`. -/
lemma torusLinksPlus_disjoint_minus {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (r : Fin d) :
    Disjoint (torusLinksPlus m r) (torusLinksMinus m r) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  rcases Finset.mem_image.mp h1 with ⟨v1, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨v2, _, heq⟩
  have hv : v2 = v1 := (Prod.mk.inj heq).1
  subst hv
  have hstep := congrFun (Prod.mk.inj heq).2 r
  simp only [torusStep, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hstep
  exact zmod_add_one_ne_sub_one (hm r) (v2 r) hstep.symm

/-- On a torus with `m_r ≥ 3`, links along distinct axes `r₁ ≠ r₂` are disjoint. -/
lemma torusLinksAxis_disjoint {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) {r1 r2 : Fin d} (hne : r1 ≠ r2) :
    Disjoint (torusLinksPlus m r1 ∪ torusLinksMinus m r1)
      (torusLinksPlus m r2 ∪ torusLinksMinus m r2) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  have hdiff1 : l.2 r1 ≠ l.1 r1 := by
    rcases Finset.mem_union.mp h1 with hp | hm'
    · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      simp only [torusStep, Function.update_self, ↓reduceIte]
      intro h; exact zmod_one_ne_zero_of_three (hm r1) (by linear_combination h)
    · rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
      simp only [torusStep, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      intro h; exact zmod_neg_one_ne_zero_of_three (hm r1) (by linear_combination h)
  have hsame1 : l.2 r1 = l.1 r1 := by
    rcases Finset.mem_union.mp h2 with hp | hm'
    · rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      simp [torusStep, hne]
    · rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
      simp [torusStep, hne]
  exact hdiff1 hsame1

lemma sum_torusLinksSub {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (J : Finset (Fin d)) (f : TorusVertex m × TorusVertex m → ℝ) :
    ∑ l ∈ torusLinksSub m J, f l =
      ∑ r ∈ J, ((∑ v : TorusVertex m, f (v, torusStep r true v)) +
        (∑ v : TorusVertex m, f (v, torusStep r false v))) := by
  unfold torusLinksSub
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_union (torusLinksPlus_disjoint_minus hm r)]
    congr 1
    · exact Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)
    · exact Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)
  · intro r1 _ r2 _ hne
    exact torusLinksAxis_disjoint hm hne

/-! ### 2. All-to-All Demands, Effective 1D Demands `D_r`, and Axis-Projected Quasimetrics -/

/-- Average shortest-path hop count `Lbar_r^{(E)}` along axis `r ∈ E` (eq. (2)). -/
noncomputable def torusLbar {d : ℕ} (m : Fin d → ℕ) (E : Finset (Fin d)) (r : Fin d) : ℝ :=
  axisProd m E / (axisProd m E - 1) * ringEllBar (m r)

/-- Effective 1D uniform All-to-All injection demand `D_r` along axis `r` (eq. (18)). -/
noncomputable def effectiveDemand {d A : ℕ} (m : Fin d → ℕ)
    (E : Fin A → Finset (Fin d)) (RA2A : Fin A → ℝ) (r : Fin d) : ℝ :=
  ∑ a : Fin A, if r ∈ E a then
    (((m r : ℝ) - 1) / (m r : ℝ)) * (axisProd m (E a) / (axisProd m (E a) - 1)) * RA2A a
  else 0

/-- Balanced residual directional capacity `c_r^±` (eq. (9)). -/
noncomputable def balancedResidual {d A : ℕ} (m : Fin d → ℕ) (B : ℝ)
    (E : Fin A → Finset (Fin d)) (RA2A : Fin A → ℝ) (RPP : Fin d → ℝ) (r : Fin d) : ℝ :=
  B - (1 / 2 : ℝ) * (∑ a : Fin A, if r ∈ E a then torusLbar m (E a) r * RA2A a else 0) - RPP r

/-- All-to-All demand matrix on the torus for session `a` on axis subset `E_a` at rate `R_a`. -/
noncomputable def torusA2ADemand {d : ℕ} (m : Fin d → ℕ) (E : Finset (Fin d)) (R : ℝ)
    (s t : TorusVertex m) : ℝ :=
  if s ≠ t ∧ (∀ r, r ∉ E → s r = t r) then R / (axisProd m E - 1) else 0

/-- Axis-`r`-projected directed quasimetric `d^{(r)}_{w⁺, w⁻}(s, t)` on the torus. -/
noncomputable def torusAxisQuasimetric {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (r : Fin d) {wp wm : ℝ} (hwp : 0 ≤ wp) (hwm : 0 ≤ wm) :
    DirectedQuasimetric (TorusVertex m) where
  dist s t := (ringQuasimetric (m r) hwp hwm).dist (s r) (t r)
  dist_self v := (ringQuasimetric (m r) hwp hwm).dist_self (v r)
  dist_nonneg u v := (ringQuasimetric (m r) hwp hwm).dist_nonneg (u r) (v r)
  dist_triangle u v w := (ringQuasimetric (m r) hwp hwm).dist_triangle (u r) (v r) (w r)

/-- Counting lemma: for `r ∈ E`, fixed `s : TorusVertex m`, and fixed `d : ZMod (m r)`,
    the number of `t : TorusVertex m` with `t r = s r + d` and `∀ r' ∉ E, t r' = s r'` is
    `M_E / m_r = ∏_{r' ∈ E.erase r} m_{r'}`. -/
private lemma card_fiber_with_coord {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    {E : Finset (Fin d)} {r : Fin d} (hrE : r ∈ E) (s : TorusVertex m) (δ : ZMod (m r)) :
    (Finset.univ.filter (fun t : TorusVertex m =>
      t r = s r + δ ∧ ∀ r', r' ∉ E → t r' = s r')).card =
      ∏ r' ∈ E.erase r, m r' := by
  -- Bijection with `(r' : { r' : Fin d // r' ∈ E.erase r }) → ZMod (m r'.1)`
  have hbij : (Finset.univ.filter (fun t : TorusVertex m =>
      t r = s r + δ ∧ ∀ r', r' ∉ E → t r' = s r')).card =
      Fintype.card ((r' : { r' : Fin d // r' ∈ E.erase r }) → ZMod (m r'.1)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun t _ r' => t r'.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t1 ht1 t2 ht2 hEq
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      funext r'
      by_cases hrr : r' = r
      · subst hrr; rw [h1.1, h2.1]
      · by_cases hr'E : r' ∈ E
        · exact congrFun hEq ⟨r', Finset.mem_erase.mpr ⟨hrr, hr'E⟩⟩
        · rw [h1.2 r' hr'E, h2.2 r' hr'E]
    · intro f _
      let t : TorusVertex m := fun r' =>
        if h1 : r' = r then h1 ▸ (s r + δ)
        else if h2 : r' ∈ E then f ⟨r', Finset.mem_erase.mpr ⟨h1, h2⟩⟩
        else s r'
      refine ⟨t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [t], fun r' hr' => ?_⟩
        have hne : r' ≠ r := fun h => hr' (h ▸ hrE)
        simp [t, hne, hr']
      · funext ⟨r', hr'⟩
        have h1 : r' ≠ r := (Finset.mem_erase.mp hr').1
        have h2 : r' ∈ E := (Finset.mem_erase.mp hr').2
        simp [t, h1, h2]
  rw [hbij, Fintype.card_pi]
  refine Finset.prod_bij (fun r' _ => r'.1) ?_ ?_ ?_ ?_
  · intro r' _; exact r'.2
  · intro a _ b _ h; exact Subtype.ext h
  · intro r' hr'; exact ⟨⟨r', hr'⟩, Finset.mem_univ _, rfl⟩
  · intro r' _; exact ZMod.card (m r'.1)

/-- **Axis-`r` Projected Multicommodity Flow Converse on the Torus:**
    For any collection of feasible All-to-All multicommodity flows `F_a` (`a : Fin A`) on the
    torus with aggregate per-axis average loads `f_r^+`, `f_r^-` and directional capacities
    `f_r^+ ≤ b_r^+`, `f_r^- ≤ b_r^-`, we have:
    `D_r ≤ ringDmax (m r) b_r^+ b_r^-` and `ringPhi (m r) D_r b_r^+ b_r^- ≤ f_r^+ + f_r^-`. -/
theorem torus_allToAll_axis_converse {d A : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r)
    (E : Fin A → Finset (Fin d)) (RA2A : Fin A → ℝ) (hRA2A : ∀ a, 0 ≤ RA2A a)
    (cap : Fin A → TorusVertex m × TorusVertex m → ℝ)
    (F : ∀ a : Fin A, MultiCommodityFlow (torusLinks m) (cap a) (torusA2ADemand m (E a) (RA2A a)))
    (r : Fin d) {bp bm : ℝ}
    (hbp : (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)) /
      (torusCard m : ℝ) ≤ bp)
    (hbm : (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)) /
      (torusCard m : ℝ) ≤ bm) :
    let fp := (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)) /
      (torusCard m : ℝ)
    let fm := (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)) /
      (torusCard m : ℝ)
    effectiveDemand m E RA2A r ≤ ringDmax (m r) bp bm ∧
      ringPhi (m r) (effectiveDemand m E RA2A r) bp bm ≤ fp + fm := by
  intro fp fm
  have hm_ge1 : ∀ r', 1 ≤ m r' := fun r' => by have := hm r'; omega
  have hN_pos : (0 : ℝ) < (torusCard m : ℝ) := by
    rw [torusCard_cast_eq_axisProd]; exact axisProd_pos hm_ge1 _
  have hmr_pos : (0 : ℝ) < (m r : ℝ) := by exact_mod_cast (by have := hm r; omega : 0 < m r)
  have hmr1_pos : (0 : ℝ) < (m r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
    linarith
  -- First establish the weighted quasimetric inequality `wp * fp + wm * fm ≥ (D_r / (m_r - 1)) * ∑ min(...)`
  have hqm_axis : ∀ {wp wm : ℝ}, 0 ≤ wp → 0 ≤ wm →
      (effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
        ∑ δ ∈ Finset.Icc 1 (m r - 1), min (wp * (δ : ℝ)) (wm * ((m r : ℝ) - (δ : ℝ))) ≤
      wp * fp + wm * fm := by
    intro wp wm hwp hwm
    let dq := torusAxisQuasimetric m r hwp hwm
    -- Sum `quasimetric_flow_lb (F a) dq` over `a : Fin A`
    have hsum_a : ∑ a : Fin A, ∑ s : TorusVertex m, ∑ t : TorusVertex m,
          torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t ≤
        ∑ a : Fin A, ∑ l ∈ torusLinks m, dq.dist l.1 l.2 * (F a).linkLoad l :=
      Finset.sum_le_sum fun a _ => quasimetric_flow_lb (F a) dq
    -- Bound RHS by `N * (wp * fp + wm * fm)`
    have h1_val : (1 : ZMod (m r)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r; omega)]
    have hrhs : ∑ a : Fin A, ∑ l ∈ torusLinks m, dq.dist l.1 l.2 * (F a).linkLoad l ≤
        (torusCard m : ℝ) * (wp * fp + wm * fm) := by
      rw [Finset.sum_comm]
      have hlink : ∀ l ∈ torusLinks m,
          ∑ a : Fin A, dq.dist l.1 l.2 * (F a).linkLoad l =
            dq.dist l.1 l.2 * ∑ a : Fin A, (F a).linkLoad l := fun l _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hlink]
      unfold torusLinks
      rw [sum_torusLinksSub hm Finset.univ]
      -- Terms for `r' ≠ r` have `dq.dist = 0`!
      rw [Finset.sum_eq_single r]
      · have hload_nn : ∀ l, 0 ≤ ∑ a : Fin A, (F a).linkLoad l := fun l =>
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun s _ =>
            Finset.sum_nonneg fun t _ => (F a).flow_nonneg s t l
        have hP : ∑ v : TorusVertex m, dq.dist v (torusStep r true v) *
              ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v) ≤
            wp * ∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right ?_ (hload_nn _)
          simp only [dq, torusAxisQuasimetric, ringQuasimetric, torusStep, Function.update_self,
            ↓reduceIte, add_sub_cancel_left, h1_val, Nat.cast_one, mul_one]
          exact min_le_left _ _
        have hM : ∑ v : TorusVertex m, dq.dist v (torusStep r false v) *
              ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v) ≤
            wm * ∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right ?_ (hload_nn _)
          simp only [dq, torusAxisQuasimetric, ringQuasimetric, torusStep, Function.update_self,
            Bool.false_eq_true, ↓reduceIte, sub_sub_cancel, h1_val, Nat.cast_one, mul_one]
          exact min_le_right _ _
        have hN_ne : (torusCard m : ℝ) ≠ 0 := ne_of_gt hN_pos
        have hid : (torusCard m : ℝ) * (wp * fp + wm * fm) =
            wp * (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r true v)) +
            wm * (∑ v : TorusVertex m, ∑ a : Fin A, (F a).linkLoad (v, torusStep r false v)) := by
          simp only [fp, fm]; field_simp
        dsimp only
        rw [hid]
        exact add_le_add hP hM
      · intro r' _ hr'
        have h0p : ∀ v : TorusVertex m, dq.dist v (torusStep r' true v) = 0 := fun v => by
          simp [dq, torusAxisQuasimetric, torusStep, hr'.symm, (ringQuasimetric (m r) hwp hwm).dist_self]
        have h0m : ∀ v : TorusVertex m, dq.dist v (torusStep r' false v) = 0 := fun v => by
          simp [dq, torusAxisQuasimetric, torusStep, hr'.symm, (ringQuasimetric (m r) hwp hwm).dist_self]
        simp [h0p, h0m]
      · intro h; exact absurd (Finset.mem_univ r) h
    -- Compute LHS = `N * (D_r / (m_r - 1)) * ∑_{δ=1}^{m_r-1} min(wp * δ, wm * (m_r - δ))`
    have hlhs : ∑ a : Fin A, ∑ s : TorusVertex m, ∑ t : TorusVertex m,
          torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t =
        (torusCard m : ℝ) * ((effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), min (wp * (δ : ℝ)) (wm * ((m r : ℝ) - (δ : ℝ)))) := by
      have ha_eq : ∀ a : Fin A,
          ∑ s : TorusVertex m, ∑ t : TorusVertex m,
            torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t =
          (torusCard m : ℝ) * ((if r ∈ E a then
              (axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1))) * RA2A a else 0) *
            ∑ δ ∈ Finset.Icc 1 (m r - 1), min (wp * (δ : ℝ)) (wm * ((m r : ℝ) - (δ : ℝ)))) := by
        intro a
        by_cases hrE : r ∈ E a
        · simp only [hrE, ↓reduceIte]
          have hinner : ∀ s : TorusVertex m,
              ∑ t : TorusVertex m, torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t =
              ((axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1))) * RA2A a) *
                ∑ δ ∈ Finset.Icc 1 (m r - 1), min (wp * (δ : ℝ)) (wm * ((m r : ℝ) - (δ : ℝ))) := by
            intro s
            -- Partition `t` by offset `δ = t r - s r : ZMod (m r)`; `δ = 0` contributes `0` since `dq.dist = 0`!
            have hfiber : ∑ t : TorusVertex m, torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t =
                ∑ d : ZMod (m r), ∑ t ∈ Finset.univ.filter (fun t : TorusVertex m => t r = s r + d),
                  torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : TorusVertex m => t r - s r)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun d _ => ?_
              congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact sub_eq_iff_eq_add'
            rw [hfiber]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (m r)))]
            have hzero : ∑ t ∈ Finset.univ.filter (fun t : TorusVertex m => t r = s r + 0),
                torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              have htr : t r = s r := by simpa using (Finset.mem_filter.mp ht).2
              simp [dq, torusAxisQuasimetric, htr, (ringQuasimetric (m r) hwp hwm).dist_self]
            rw [hzero, zero_add]
            have hnz : ∀ d ∈ Finset.univ.erase (0 : ZMod (m r)),
                ∑ t ∈ Finset.univ.filter (fun t : TorusVertex m => t r = s r + d),
                  torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t =
                ((∏ r' ∈ (E a).erase r, m r' : ℕ) : ℝ) * (RA2A a / (axisProd m (E a) - 1)) *
                  min (wp * (d.val : ℝ)) (wm * ((-d).val : ℝ)) := by
              intro d hd
              have hd_ne : d ≠ 0 := (Finset.mem_erase.mp hd).1
              have hterm : ∀ t ∈ Finset.univ.filter (fun t : TorusVertex m => t r = s r + d),
                  torusA2ADemand m (E a) (RA2A a) s t * dq.dist s t =
                  if (∀ r', r' ∉ E a → t r' = s r') then
                    (RA2A a / (axisProd m (E a) - 1)) * min (wp * (d.val : ℝ)) (wm * ((-d).val : ℝ))
                  else 0 := by
                intro t ht
                have htr : t r = s r + d := (Finset.mem_filter.mp ht).2
                have hst_ne : s ≠ t := fun h => hd_ne (by
                  have := congrFun h r; rw [htr] at this; linear_combination -this)
                have hdist : dq.dist s t = min (wp * (d.val : ℝ)) (wm * ((-d).val : ℝ)) := by
                  simp only [dq, torusAxisQuasimetric, ringQuasimetric, htr, add_sub_cancel_left,
                    sub_add_cancel_left]
                unfold torusA2ADemand
                by_cases hfib : ∀ r', r' ∉ E a → t r' = s r'
                · have hfib' : ∀ r', r' ∉ E a → s r' = t r' := fun r' hr' => (hfib r' hr').symm
                  rw [if_pos ⟨hst_ne, hfib'⟩, if_pos hfib, hdist]
                · have hfib' : ¬ ∀ r', r' ∉ E a → s r' = t r' := fun h => hfib fun r' hr' => (h r' hr').symm
                  rw [if_neg (fun h => hfib' h.2), if_neg hfib, zero_mul]
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter,
                Finset.sum_const, nsmul_eq_mul, card_fiber_with_coord hrE s d, mul_assoc]
            rw [Finset.sum_congr rfl hnz]
            have hprod_eq : ((∏ r' ∈ (E a).erase r, m r' : ℕ) : ℝ) *
                (RA2A a / (axisProd m (E a) - 1)) =
                (axisProd m (E a) / ((m r : ℝ) * (axisProd m (E a) - 1))) * RA2A a := by
              have hsplit : axisProd m (E a) = (m r : ℝ) * ((∏ r' ∈ (E a).erase r, m r' : ℕ) : ℝ) := by
                unfold axisProd
                rw [Nat.cast_prod, ← Finset.mul_prod_erase (E a) _ hrE]
              rw [hsplit]
              have hne1 : (m r : ℝ) ≠ 0 := ne_of_gt hmr_pos
              field_simp
            simp_rw [hprod_eq, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
            · intro d hd
              have hne := (Finset.mem_erase.mp hd).1
              have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hne (by
                rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero]))
              exact Finset.mem_Icc.mpr ⟨hpos, by have := d.val_lt; omega⟩
            · intro x _ y _ h; rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]
            · intro δ hδ
              have hδ1 := (Finset.mem_Icc.mp hδ).1
              have hδm := (Finset.mem_Icc.mp hδ).2
              refine ⟨(δ : ZMod (m r)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
              · intro heq
                have hv : ((δ : ZMod (m r))).val = δ := by
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
                rw [heq, ZMod.val_zero] at hv; omega
              · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
            · intro d hd
              have hne := (Finset.mem_erase.mp hd).1
              have hneg : (-d).val = m r - d.val := by
                have h1 : ((-d).val + d.val) % m r = 0 := by
                  rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
                have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hne (by
                  rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero]))
                have hd_lt : d.val < m r := d.val_lt
                have hnd_lt : (-d).val < m r := (-d).val_lt
                obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
                have hc1 : c = 1 := by
                  by_cases hc0 : c = 0
                  · rw [hc0, mul_zero] at hc; omega
                  · by_cases hc2 : 2 ≤ c
                    · nlinarith
                    · omega
                rw [hc1, mul_one] at hc; omega
              rw [hneg, Nat.cast_sub (le_of_lt d.val_lt)]
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, torusCard_eq_card, nsmul_eq_mul]
        · -- `r ∉ E a`: every pair `(s, t)` with `torusA2ADemand ≠ 0` has `s r = t r`, so `dq.dist = 0`!
          simp only [hrE, ↓reduceIte, zero_mul, mul_zero]
          refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
          unfold torusA2ADemand
          split_ifs with h
          · have hsr : s r = t r := h.2 r hrE
            simp [dq, torusAxisQuasimetric, hsr, (ringQuasimetric (m r) hwp hwm).dist_self]
          · simp
      simp_rw [ha_eq, ← Finset.mul_sum, ← Finset.sum_mul]
      congr 2
      unfold effectiveDemand
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · have hne : (m r : ℝ) - 1 ≠ 0 := ne_of_gt hmr1_pos
        field_simp
      · simp
    have hcomb : (torusCard m : ℝ) * ((effectiveDemand m E RA2A r / ((m r : ℝ) - 1)) *
        ∑ δ ∈ Finset.Icc 1 (m r - 1), min (wp * (δ : ℝ)) (wm * ((m r : ℝ) - (δ : ℝ)))) ≤
        (torusCard m : ℝ) * (wp * fp + wm * fm) := by linarith
    exact le_of_mul_le_mul_left hcomb hN_pos
  -- Now deduce `D_r ≤ ringDmax` and `ringPhi ≤ fp + fm` identically to Lemma 4!
  have hDr_nn : 0 ≤ effectiveDemand m E RA2A r := by
    unfold effectiveDemand
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs with hrE
    · have hME_ge : (3 : ℝ) ≤ axisProd m (E a) := by
        have h1 : (m r : ℝ) ≤ axisProd m (E a) := by
          unfold axisProd
          rw [← Finset.mul_prod_erase (E a) _ hrE]
          have hge1 : 1 ≤ ∏ r' ∈ (E a).erase r, (m r' : ℝ) := axisProd_ge_one hm_ge1 _
          nlinarith
        have h2 : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
        linarith
      have hME_pos : 0 < axisProd m (E a) := by linarith
      have hME1_pos : 0 < axisProd m (E a) - 1 := by linarith
      exact mul_nonneg (mul_nonneg (div_nonneg hmr1_pos.le hmr_pos.le)
        (div_nonneg hME_pos.le hME1_pos.le)) (hRA2A a)
    · exact le_rfl
  have hbk : ∀ k : ℕ, 1 ≤ k → k ≤ m r - 1 →
      (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
        effectiveDemand m E RA2A r ≤
      ((m r : ℝ) - (k : ℝ)) * fp + (k : ℝ) * fm := by
    intro k hk1 hkm
    have hwp : 0 ≤ (m r : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (m r : ℝ) := by exact_mod_cast (by omega : k ≤ m r)
      linarith
    have h := hqm_axis hwp (Nat.cast_nonneg k)
    rw [sum_ring_breakpoint (hm r) hk1 hkm] at h
    have heq : effectiveDemand m E RA2A r / ((m r : ℝ) - 1) *
        ((m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) / 2) =
        (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
          effectiveDemand m E RA2A r := by
      have hne : (m r : ℝ) - 1 ≠ 0 := ne_of_gt hmr1_pos
      field_simp
    linarith
  constructor
  · unfold ringDmax
    rw [dif_pos (hm r), Finset.le_inf'_iff]
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkm := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hmk_pos : (0 : ℝ) < (m r : ℝ) - (k : ℝ) := by
      have hlt : k < m r := by omega
      have : (k : ℝ) < (m r : ℝ) := by exact_mod_cast hlt
      linarith
    have h1 := hbk k hk1 hkm
    have hcap : ((m r : ℝ) - (k : ℝ)) * fp + (k : ℝ) * fm ≤
        ((m r : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm := by nlinarith
    have hcomb := le_trans h1 hcap
    have hpos_prod : 0 < (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) := by positivity
    have hdiv : 2 * ((m r : ℝ) - 1) / (m r : ℝ) * (bp / (k : ℝ) + bm / ((m r : ℝ) - (k : ℝ))) =
        2 * ((m r : ℝ) - 1) * (((m r : ℝ) - (k : ℝ)) * bp + (k : ℝ) * bm) /
          ((m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ))) := by field_simp
    rw [hdiv, le_div_iff₀ hpos_prod]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * ((m r : ℝ) - 1))] at hcomb
    linarith
  · unfold ringPhi
    rw [dif_pos (hm r), max_le_iff]
    constructor
    · have h1 := hqm_axis zero_le_one zero_le_one
      simp only [one_mul] at h1
      rw [sum_ring_shortest (hm r)] at h1
      have heq : effectiveDemand m E RA2A r / ((m r : ℝ) - 1) * ((m r : ℝ) * ringEllBar (m r)) =
          (m r : ℝ) * ringEllBar (m r) / ((m r : ℝ) - 1) * effectiveDemand m E RA2A r := by ring
      linarith
    · rw [Finset.sup'_le_iff]
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkh := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hm2k : 0 ≤ (m r : ℝ) - 2 * (k : ℝ) := by
        have : 2 * k ≤ m r := by omega
        have hR : (2 : ℝ) * (k : ℝ) ≤ (m r : ℝ) := by exact_mod_cast this
        linarith
      rcases le_total bp bm with hle | hle
      · rw [min_eq_left hle]
        have h1 := hbk k hk1 (by omega)
        have hdiv : (m r : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r ≤
            ((m r : ℝ) - (k : ℝ)) / (k : ℝ) * fp + fm := by
          have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have h2 := div_le_div_of_nonneg_right h1 hk_pos.le
          have hL : (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r / (k : ℝ) =
              (m r : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r := by field_simp
          have hR : (((m r : ℝ) - (k : ℝ)) * fp + (k : ℝ) * fm) / (k : ℝ) =
              ((m r : ℝ) - (k : ℝ)) / (k : ℝ) * fp + fm := by field_simp
          linarith
        have hcoeff : 0 ≤ ((m r : ℝ) - 2 * (k : ℝ)) / (k : ℝ) := div_nonneg hm2k hk_pos.le
        have hid : fp + fm = ((m r : ℝ) - (k : ℝ)) / (k : ℝ) * fp + fm -
            ((m r : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * fp := by field_simp; ring
        nlinarith
      · rw [min_eq_right hle]
        have h1 := hbk (m r - k) (by omega) (by omega)
        have hmk_cast : ((m r - k : ℕ) : ℝ) = (m r : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hmk_cast] at h1
        have h1' : (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r ≤
            (k : ℝ) * fp + ((m r : ℝ) - (k : ℝ)) * fm := by
          have hsub : (m r : ℝ) - ((m r : ℝ) - (k : ℝ)) = (k : ℝ) := by ring
          rw [hsub] at h1
          have hmul : (m r : ℝ) * ((m r : ℝ) - (k : ℝ)) * (k : ℝ) =
              (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) := by ring
          rw [hmul] at h1; linarith
        have hdiv : (m r : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r ≤
            fp + ((m r : ℝ) - (k : ℝ)) / (k : ℝ) * fm := by
          have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have h2 := div_le_div_of_nonneg_right h1' hk_pos.le
          have hL : (m r : ℝ) * (k : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r / (k : ℝ) =
              (m r : ℝ) * ((m r : ℝ) - (k : ℝ)) / (2 * ((m r : ℝ) - 1)) *
              effectiveDemand m E RA2A r := by field_simp
          have hR : ((k : ℝ) * fp + ((m r : ℝ) - (k : ℝ)) * fm) / (k : ℝ) =
              fp + ((m r : ℝ) - (k : ℝ)) / (k : ℝ) * fm := by field_simp
          linarith
        have hcoeff : 0 ≤ ((m r : ℝ) - 2 * (k : ℝ)) / (k : ℝ) := div_nonneg hm2k hk_pos.le
        have hid : fp + fm = fp + ((m r : ℝ) - (k : ℝ)) / (k : ℝ) * fm -
            ((m r : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * fm := by field_simp; ring
        nlinarith

/-! ### 3. Remark 3: Symmetric Collapse Identity (`b⁺ = b⁻`) -/

lemma max_prod_le_ellBar {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (k : ℝ) * ((m : ℝ) - (k : ℝ)) ≤ (m : ℝ) * ringEllBar m := by
  unfold ringEllBar
  by_cases heven : Even m
  · rw [if_pos heven]
    have hsq : 0 ≤ ((m : ℝ) - 2 * (k : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  · rw [if_neg heven]
    have hodd : Odd m := Nat.not_even_iff_odd.mp heven
    obtain ⟨h, rfl⟩ := hodd
    have hsq_int : (1 : ℤ) ≤ ((2 * h + 1 : ℤ) - 2 * (k : ℤ)) ^ 2 := by
      rcases le_or_gt (k : ℤ) (h : ℤ) with hle | hgt
      · nlinarith
      · have : (h : ℤ) + 1 ≤ (k : ℤ) := by omega
        nlinarith
    have hsq : (1 : ℝ) ≤ (((2 * h + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) ^ 2 := by
      have : ((1 : ℤ) : ℝ) ≤ ((((2 * h + 1 : ℤ) - 2 * (k : ℤ)) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast hsq_int
      push_cast at this ⊢; exact this
    have hm_ne : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrhs : ((2 * h + 1 : ℕ) : ℝ) * ((((2 * h + 1 : ℕ) : ℝ) ^ 2 - 1) /
        (4 * ((2 * h + 1 : ℕ) : ℝ))) = (((2 * h + 1 : ℕ) : ℝ) ^ 2 - 1) / 4 := by
      field_simp
    rw [hrhs]
    nlinarith

/-- **Remark 3 (Symmetric Collapse):** When `b⁺ = b⁻ = b ≥ 0`:
    1. `D ≤ ringDmax m b b` iff `((m * ringEllBar m) / (m - 1)) * D ≤ 2 * b`;
    2. For all such `D`, `ringPhi m D b b = ((m * ringEllBar m) / (m - 1)) * D`. -/
theorem ring_symmetric_collapse {m : ℕ} (hm : 3 ≤ m) {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) :
    (D ≤ ringDmax m b b ↔ (m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D ≤ 2 * b) ∧
    ((m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D ≤ 2 * b →
      ringPhi m D b b = (m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hell_pos : 0 < ringEllBar m := by
    unfold ringEllBar
    split_ifs
    · positivity
    · have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact div_pos (by nlinarith) (by positivity)
  have hk0_attains : ∃ k0 ∈ Finset.Icc 1 (m - 1),
      (k0 : ℝ) * ((m : ℝ) - (k0 : ℝ)) = (m : ℝ) * ringEllBar m := by
    by_cases heven : Even m
    · obtain ⟨q, rfl⟩ := heven
      refine ⟨q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      unfold ringEllBar; rw [if_pos ⟨q, rfl⟩]; push_cast; ring
    · obtain ⟨h, rfl⟩ := Nat.not_even_iff_odd.mp heven
      refine ⟨h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      unfold ringEllBar; rw [if_neg heven]
      have hne : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
  have hDmax_eq : ringDmax m b b = 2 * ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) * b := by
    unfold ringDmax
    rw [dif_pos hm]
    apply le_antisymm
    · obtain ⟨k0, hk0, hprod0⟩ := hk0_attains
      have hle := Finset.inf'_le (s := Finset.Icc 1 (m - 1)) (f := fun k : ℕ =>
        2 * ((m : ℝ) - 1) / (m : ℝ) * (b / (k : ℝ) + b / ((m : ℝ) - (k : ℝ)))) hk0
      have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by
        have := (Finset.mem_Icc.mp hk0).1; exact_mod_cast (by omega : 0 < k0)
      have hmk0_pos : (0 : ℝ) < (m : ℝ) - (k0 : ℝ) := by
        have hlt : k0 < m := by have := (Finset.mem_Icc.mp hk0).2; omega
        have hR : (k0 : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        linarith
      have hsimp : 2 * ((m : ℝ) - 1) / (m : ℝ) * (b / (k0 : ℝ) + b / ((m : ℝ) - (k0 : ℝ))) =
          2 * ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) * b := by
        rw [← hprod0]
        have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hne2 : (k0 : ℝ) ≠ 0 := ne_of_gt hk0_pos
        have hne3 : (m : ℝ) - (k0 : ℝ) ≠ 0 := ne_of_gt hmk0_pos
        field_simp; ring
      linarith
    · rw [Finset.le_inf'_iff]
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkm := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
        have hlt : k < m := by omega
        have hR : (k : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        linarith
      have hsimp : 2 * ((m : ℝ) - 1) / (m : ℝ) * (b / (k : ℝ) + b / ((m : ℝ) - (k : ℝ))) =
          2 * ((m : ℝ) - 1) / ((k : ℝ) * ((m : ℝ) - (k : ℝ))) * b := by
        have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hne2 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hne3 : (m : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hmk_pos
        field_simp; ring
      rw [hsimp]
      have hprod_le := max_prod_le_ellBar hm hk1 hkm
      have hdiv : 2 * ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) ≤
          2 * ((m : ℝ) - 1) / ((k : ℝ) * ((m : ℝ) - (k : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hk_pos hmk_pos) hprod_le
      exact mul_le_mul_of_nonneg_right hdiv hb
  constructor
  · rw [hDmax_eq]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h (div_nonneg (mul_nonneg hm_pos.le hell_pos.le) hm1_pos.le)
      have hsimp : (m : ℝ) * ringEllBar m / ((m : ℝ) - 1) *
          (2 * ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) * b) = 2 * b := by
        have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hne2 : ringEllBar m ≠ 0 := ne_of_gt hell_pos
        have hne3 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
        field_simp
      linarith
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h
        (div_nonneg hm1_pos.le (mul_nonneg hm_pos.le hell_pos.le))
      have hsimp1 : ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) *
          ((m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D) = D := by
        have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hne2 : ringEllBar m ≠ 0 := ne_of_gt hell_pos
        have hne3 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
        field_simp
      have hsimp2 : ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) * (2 * b) =
          2 * ((m : ℝ) - 1) / ((m : ℝ) * ringEllBar m) * b := by ring
      linarith
  · intro hfeas
    unfold ringPhi
    rw [dif_pos hm, max_eq_left_iff, Finset.sup'_le_iff]
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkh := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hm2k : 0 ≤ (m : ℝ) - 2 * (k : ℝ) := by
      have : 2 * k ≤ m := by omega
      have hR : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    rw [min_self]
    -- Show `m(m-k)/(2(m-1)) D - (m-2k)/k * b ≤ m * ellBar / (m-1) * D`
    -- Using `b ≥ m * ellBar / (2(m-1)) * D`, LHS ≤ `(m(m-k)/(2(m-1)) - (m-2k)/(2k) * m*ellBar/(m-1)) D`
    -- = `m/(2k(m-1)) * (k(m-k) - (m-2k)*m*ellBar) D`? No, check:
    -- `m(m-k) * k - (m-2k) * m * ellBar = m * (k(m-k) - m*ellBar) + 2k * m * ellBar ≤ 2k * m * ellBar`!
    have hprod_le := max_prod_le_ellBar hm hk1 (by omega)
    have hcoeff : 0 ≤ ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) := div_nonneg hm2k hk_pos.le
    have hb_ge : (m : ℝ) * ringEllBar m / (2 * ((m : ℝ) - 1)) * D ≤ b := by
      have hne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
      have hdiv_eq : (m : ℝ) * ringEllBar m / (2 * ((m : ℝ) - 1)) * D =
          ((m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D) / 2 := by field_simp
      linarith
    have h1 : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
        ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * b ≤
        (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
        ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * ((m : ℝ) * ringEllBar m / (2 * ((m : ℝ) - 1)) * D) := by
      nlinarith
    have h2 : (m : ℝ) * ((m : ℝ) - (k : ℝ)) / (2 * ((m : ℝ) - 1)) * D -
        ((m : ℝ) - 2 * (k : ℝ)) / (k : ℝ) * ((m : ℝ) * ringEllBar m / (2 * ((m : ℝ) - 1)) * D) -
        (m : ℝ) * ringEllBar m / ((m : ℝ) - 1) * D =
        (m : ℝ) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) - (m : ℝ) * ringEllBar m) * D /
          (2 * (k : ℝ) * ((m : ℝ) - 1)) := by
      have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hne2 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
      field_simp; ring
    have hneg : (m : ℝ) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) - (m : ℝ) * ringEllBar m) * D /
        (2 * (k : ℝ) * ((m : ℝ) - 1)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith)) hD
    linarith

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
