import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusNetwork

/-!
# Dimension-Order All-to-All Multicommodity Flow on the `d`-Dimensional Torus

Constructs the coordinate-wise dimension-order multicommodity flow on the `d`-dimensional torus
`V = ∏_r ZMod (m r)` for any sub-torus All-to-All session on `E ⊆ [d]` at rate `R ≥ 0` using
arbitrary per-axis clockwise split probabilities `θ_r(δ) ∈ [0, 1]`:
1. Exact flow conservation for every commodity `(s, t)`.
2. Exact translation-invariant uniform link loads on `L_r^+` and `L_r^-`.
3. Specializes both to Lemma 4's optimal asymmetric detours `θ*_r` (for Theorem 3) and to
   50/50 direction-symmetric shortest-path routing (for Theorem 2).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-- Intermediate vertex `dimMid s t k` agreeing with `t` on axes `r < k` and with `s` on `r ≥ k`. -/
def dimMid {d : ℕ} {m : Fin d → ℕ} (s t : TorusVertex m) (k : ℕ) : TorusVertex m :=
  fun r => if r.val < k then t r else s r

/-- Dimension-order flow for a single commodity `(s, t)` on axis `r` along link `l`:
    nonzero only if `l` lies on the 1D axis-`r` fiber through `dimMid s t r.val` and `s r ≠ t r`. -/
noncomputable def torusDimOrderAxisFlow {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (E : Finset (Fin d)) (R : ℝ) (θ : (r : Fin d) → ℕ → ℝ)
    (r : Fin d) (s t : TorusVertex m) (l : TorusVertex m × TorusVertex m) : ℝ :=
  if s ≠ t ∧ (∀ r', r' ∉ E → s r' = t r') ∧ (∀ r', r' ≠ r → l.1 r' = dimMid s t r.val r') then
    let lam := R / (axisProd m E - 1)
    let δ := (t r - s r).val
    if s r = t r then 0
    else if l.2 = torusStep r true l.1 then
      if (l.1 r - s r).val < δ then θ r δ * lam else 0
    else if l.2 = torusStep r false l.1 then
      if (s r - l.1 r).val < (s r - t r).val then (1 - θ r δ) * lam else 0
    else 0
  else 0

/-- Total dimension-order flow for commodity `(s, t)` on link `l` (summed over all axes `r`). -/
noncomputable def torusDimOrderFlowFn {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (E : Finset (Fin d)) (R : ℝ) (θ : (r : Fin d) → ℕ → ℝ)
    (s t : TorusVertex m) (l : TorusVertex m × TorusVertex m) : ℝ :=
  ∑ r : Fin d, torusDimOrderAxisFlow m E R θ r s t l

private lemma torusStep_ne_dir {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (r : Fin d) (v : TorusVertex m) :
    torusStep r false v ≠ torusStep r true v := by
  intro h
  have hr := congrFun h r
  simp only [torusStep, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hr
  have h2 : (2 : ZMod (m r)) = 0 := by
    have : (v r + 1) - (v r - 1) = 0 := by rw [hr, sub_self]
    ring_nf at this; exact this
  have hv : ((2 : ℕ) : ZMod (m r)).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
  simp only [Nat.cast_ofNat] at hv
  rw [h2, ZMod.val_zero] at hv
  have := hm r; omega

private lemma torusStep_cancel_true {d : ℕ} {m : Fin d → ℕ} (r : Fin d) (v : TorusVertex m) :
    torusStep r true (torusStep r false v) = v := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [torusStep]
  · simp [torusStep, h]

private lemma torusStep_cancel_false {d : ℕ} {m : Fin d → ℕ} (r : Fin d) (v : TorusVertex m) :
    torusStep r false (torusStep r true v) = v := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [torusStep]
  · simp [torusStep, h]

/-- Stage-`r` flow conservation: divergence of `torusDimOrderAxisFlow ... r s t` at `v` equals
    `(if v = dimMid s t r then lam else 0) - (if v = dimMid s t (r + 1) then lam else 0)`. -/
lemma torusDimOrderAxisFlow_conservation {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (E : Finset (Fin d)) (R : ℝ) (θ : (r : Fin d) → ℕ → ℝ)
    (r : Fin d) (s t v : TorusVertex m) :
    (∑ u : TorusVertex m, torusDimOrderAxisFlow m E R θ r s t (v, u)) -
    (∑ u : TorusVertex m, torusDimOrderAxisFlow m E R θ r s t (u, v)) =
      (if v = dimMid s t r.val then torusA2ADemand m E R s t else 0) -
      (if v = dimMid s t (r.val + 1) then torusA2ADemand m E R s t else 0) := by
  by_cases hvalid : s ≠ t ∧ (∀ r', r' ∉ E → s r' = t r')
  · by_cases hsame : s r = t r
    · -- `s r = t r`: axis `r` carries zero flow, and `dimMid s t r = dimMid s t (r + 1)`
      have hmid_eq : dimMid s t r.val = dimMid s t (r.val + 1) := by
        funext r'
        simp only [dimMid]
        by_cases hlt : r'.val < r.val
        · have hlt' : r'.val < r.val + 1 := by omega
          simp [hlt, hlt']
        · by_cases heq : r' = r
          · subst heq; simp [hsame]
          · have hne : r'.val ≠ r.val := fun h => heq (Fin.ext h)
            have hnot' : ¬ (r'.val < r.val + 1) := by omega
            simp [hlt, hnot']
      have h0 : ∀ l, torusDimOrderAxisFlow m E R θ r s t l = 0 := fun l => by
        unfold torusDimOrderAxisFlow; simp [hsame]
      simp [h0, hmid_eq]
    · -- `s r ≠ t r`: check if `v` lies on the axis-`r` fiber `∀ r' ≠ r, v r' = dimMid s t r r'`
      by_cases hfib : ∀ r', r' ≠ r → v r' = dimMid s t r.val r'
      · -- Reduce to 1D `ringThetaFlowFn_conservation` on `ZMod (m r)`!
        set lam := R / (axisProd m E - 1)
        set D1 := lam * ((m r : ℝ) - 1)
        have hm1_ne : (m r : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
          linarith
        have hlam_eq : D1 / ((m r : ℝ) - 1) = lam := by simp only [D1]; field_simp
        have hstep_fib : ∀ (dir : Bool) (r' : Fin d), r' ≠ r →
            torusStep r dir v r' = dimMid s t r.val r' := by
          intro dir r' hr'
          simp [torusStep, hr', hfib r' hr']
        -- Only `u = torusStep r true v` and `u = torusStep r false v` contribute to out-flow
        have hout : ∑ u : TorusVertex m, torusDimOrderAxisFlow m E R θ r s t (v, u) =
            ∑ w : ZMod (m r), ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (v r, w) := by
          have hpair_torus : ∑ u : TorusVertex m, torusDimOrderAxisFlow m E R θ r s t (v, u) =
              torusDimOrderAxisFlow m E R θ r s t (v, torusStep r true v) +
              torusDimOrderAxisFlow m E R θ r s t (v, torusStep r false v) := by
            rw [← Finset.sum_subset (s₁ := {torusStep r true v, torusStep r false v}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (torusStep_ne_dir hm r v).symm]
            · intro u _ hu
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              unfold torusDimOrderAxisFlow
              simp [hu.1, hu.2]
          have hpair_ring : ∑ w : ZMod (m r), ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (v r, w) =
              ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (v r, v r + 1) +
              ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (v r, v r - 1) := by
            have hne_w : v r + 1 ≠ v r - 1 := by
              intro h; exact torusStep_ne_dir hm r v (by funext r'; by_cases hr : r' = r <;> simp [torusStep, hr, h])
            rw [← Finset.sum_subset (s₁ := {v r + 1, v r - 1}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne_w]
            · intro w _ hw
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
              unfold ringThetaFlowFn; simp [hsame, hw.1, hw.2]
          rw [hpair_torus, hpair_ring]
          congr 1
          · dsimp only [torusDimOrderAxisFlow, ringThetaFlowFn]
            rw [if_pos ⟨hvalid.1, hvalid.2, hfib⟩]
            simp only [hsame, ↓reduceIte, hlam_eq, lam]
          · dsimp only [torusDimOrderAxisFlow, ringThetaFlowFn]
            have hne_w : v r - 1 ≠ v r + 1 := by
              intro h; exact torusStep_ne_dir hm r v (by funext r'; by_cases hr : r' = r <;> simp [torusStep, hr, h])
            rw [if_pos ⟨hvalid.1, hvalid.2, hfib⟩]
            simp only [hsame, torusStep_ne_dir hm r v, hne_w, ↓reduceIte, hlam_eq, lam]
        -- Only `u = torusStep r false v` and `u = torusStep r true v` contribute to in-flow
        have hin : ∑ u : TorusVertex m, torusDimOrderAxisFlow m E R θ r s t (u, v) =
            ∑ w : ZMod (m r), ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (w, v r) := by
          have hpair_torus : ∑ u : TorusVertex m, torusDimOrderAxisFlow m E R θ r s t (u, v) =
              torusDimOrderAxisFlow m E R θ r s t (torusStep r false v, v) +
              torusDimOrderAxisFlow m E R θ r s t (torusStep r true v, v) := by
            rw [← Finset.sum_subset (s₁ := {torusStep r false v, torusStep r true v}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (torusStep_ne_dir hm r v)]
            · intro u _ hu
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              unfold torusDimOrderAxisFlow
              have h1 : v ≠ torusStep r true u := fun h => hu.1 (by rw [h, torusStep_cancel_false])
              have h2 : v ≠ torusStep r false u := fun h => hu.2 (by rw [h, torusStep_cancel_true])
              simp [h1, h2]
          have hpair_ring : ∑ w : ZMod (m r), ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (w, v r) =
              ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (v r - 1, v r) +
              ringThetaFlowFn (m r) D1 (θ r) (s r) (t r) (v r + 1, v r) := by
            have hne_w : v r - 1 ≠ v r + 1 := by
              intro h; exact torusStep_ne_dir hm r v (by funext r'; by_cases hr : r' = r <;> simp [torusStep, hr, h])
            rw [← Finset.sum_subset (s₁ := {v r - 1, v r + 1}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne_w]
            · intro w _ hw
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
              unfold ringThetaFlowFn
              have h1 : v r ≠ w + 1 := fun h => hw.1 (eq_sub_of_add_eq h.symm)
              have h2 : v r ≠ w - 1 := fun h => hw.2 (eq_add_of_sub_eq h.symm)
              simp [hsame, h1, h2]
          rw [hpair_torus, hpair_ring]
          congr 1
          · dsimp only [torusDimOrderAxisFlow, ringThetaFlowFn]
            have h1 : torusStep r false v r = v r - 1 := by simp [torusStep]
            rw [if_pos ⟨hvalid.1, hvalid.2, hstep_fib false⟩]
            simp only [hsame, torusStep_cancel_true, h1, ↓reduceIte, hlam_eq, lam]
            simp
          · dsimp only [torusDimOrderAxisFlow, ringThetaFlowFn]
            have hne1 : v ≠ torusStep r true (torusStep r true v) := fun h =>
              torusStep_ne_dir hm r (torusStep r true v) (by
                rw [torusStep_cancel_false, h.symm])
            have hne2 : v r ≠ v r + 1 + 1 := fun h => by
              have h2 : (2 : ZMod (m r)) = 0 := by linear_combination -h
              have hv : ((2 : ℕ) : ZMod (m r)).val = 2 := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hm r; omega)]
              simp only [Nat.cast_ofNat] at hv
              rw [h2, ZMod.val_zero] at hv; have := hm r; omega
            have h1 : torusStep r true v r = v r + 1 := by simp [torusStep]
            rw [if_pos ⟨hvalid.1, hvalid.2, hstep_fib true⟩]
            simp only [hsame, torusStep_cancel_false, hne1, hne2, h1, ↓reduceIte, hlam_eq, lam]
            simp
        rw [hout, hin, ringThetaFlowFn_conservation (hm r) D1 (θ r) (s r) (t r) (v r)]
        unfold ringUniformDemand torusA2ADemand
        simp only [hsame, hvalid.1, hvalid.2, and_self, ↓reduceIte, hlam_eq]
        have hvs : (v = dimMid s t r.val) ↔ (v r = s r) := by
          constructor
          · intro h; rw [h]; simp [dimMid]
          · intro h; funext r'; by_cases hr : r' = r
            · subst hr; simpa [dimMid] using h
            · exact hfib r' hr
        have hvt : (v = dimMid s t (r.val + 1)) ↔ (v r = t r) := by
          constructor
          · intro h; rw [h]; simp [dimMid]
          · intro h; funext r'; by_cases hr : r' = r
            · subst hr; simpa [dimMid] using h
            · rw [hfib r' hr]; unfold dimMid
              have hne : r'.val ≠ r.val := fun heq => hr (Fin.ext heq)
              have hiff : r'.val < r.val ↔ r'.val < r.val + 1 := by omega
              simp [hiff]
        simp only [hvs, hvt, lam]
        rw [if_pos hvalid]
      · -- `v` is NOT on the axis-`r` fiber: all out-flow and in-flow are `0`, and `v ≠ dimMid`
        have hout0 : ∀ u, torusDimOrderAxisFlow m E R θ r s t (v, u) = 0 := fun u => by
          unfold torusDimOrderAxisFlow; simp [hfib]
        have hin0 : ∀ u, torusDimOrderAxisFlow m E R θ r s t (u, v) = 0 := fun u => by
          dsimp only [torusDimOrderAxisFlow]
          by_cases h1 : s ≠ t ∧ (∀ r', r' ∉ E → s r' = t r') ∧ (∀ r', r' ≠ r → u r' = dimMid s t r.val r')
          · rw [if_pos h1]
            by_cases h2 : s r = t r
            · rw [if_pos h2]
            · rw [if_neg h2]
              have hne1 : v ≠ torusStep r true u := fun h => hfib fun r' hr' => by
                have := congrFun h r'; simp [torusStep, hr'] at this; rw [this, h1.2.2 r' hr']
              have hne2 : v ≠ torusStep r false u := fun h => hfib fun r' hr' => by
                have := congrFun h r'; simp [torusStep, hr'] at this; rw [this, h1.2.2 r' hr']
              simp [hne1, hne2]
          · rw [if_neg h1]
        have hne1 : v ≠ dimMid s t r.val := fun h => hfib fun r' _ => congrFun h r'
        have hne2 : v ≠ dimMid s t (r.val + 1) := fun h => hfib fun r' hr' => by
          rw [h]; unfold dimMid
          have hne : r'.val ≠ r.val := fun heq => hr' (Fin.ext heq)
          have hiff : r'.val < r.val + 1 ↔ r'.val < r.val := by omega
          simp [hiff]
        simp [hout0, hin0, hne1, hne2]
  · have h0 : ∀ l, torusDimOrderAxisFlow m E R θ r s t l = 0 := fun l => by
      unfold torusDimOrderAxisFlow
      exact if_neg (fun h => hvalid ⟨h.1, h.2.1⟩)
    have hd0 : torusA2ADemand m E R s t = 0 := by
      unfold torusA2ADemand; simp [hvalid]
    simp [h0, hd0]

/-- Flow conservation for the full dimension-order flow `torusDimOrderFlowFn`. -/
lemma torusDimOrderFlowFn_conservation {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (E : Finset (Fin d)) (R : ℝ) (θ : (r : Fin d) → ℕ → ℝ)
    (s t v : TorusVertex m) :
    (∑ u : TorusVertex m, torusDimOrderFlowFn m E R θ s t (v, u)) -
    (∑ u : TorusVertex m, torusDimOrderFlowFn m E R θ s t (u, v)) =
      (if v = s then torusA2ADemand m E R s t else 0) -
      (if v = t then torusA2ADemand m E R s t else 0) := by
  unfold torusDimOrderFlowFn
  rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  simp_rw [torusDimOrderAxisFlow_conservation hm E R θ]
  -- Telescope over `r : Fin d`: `dimMid s t 0 = s` and `dimMid s t d = t`
  have htele : ∑ r : Fin d,
      ((if v = dimMid s t r.val then torusA2ADemand m E R s t else 0) -
       (if v = dimMid s t (r.val + 1) then torusA2ADemand m E R s t else 0)) =
      (if v = dimMid s t 0 then torusA2ADemand m E R s t else 0) -
      (if v = dimMid s t d then torusA2ADemand m E R s t else 0) := by
    let f : ℕ → ℝ := fun k => if v = dimMid s t k then torusA2ADemand m E R s t else 0
    have hgen : ∀ n : ℕ, ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k + 1)) d]
    exact hgen d
  rw [htele]
  have h0 : dimMid s t 0 = s := by funext r; simp [dimMid]
  have hd : dimMid s t d = t := by funext r; simp [dimMid, r.isLt]
  rw [h0, hd]

/-- Counting lemma for dimension-order pairs `(s, t)` routed through `v` along axis `r`:
    given `r ∈ E` and fixed `sr, tr : ZMod (m r)` with `sr ≠ tr`, the number of pairs `(s, t)`
    in the same `E`-fiber with `s r = sr`, `t r = tr`, and `∀ r' ≠ r, v r' = dimMid s t r r'`
    is `∏_{r' ∈ E.erase r} m_{r'} = M_E / m_r`. -/
private lemma card_dimOrder_pairs {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    {E : Finset (Fin d)} {r : Fin d} (hrE : r ∈ E) (v : TorusVertex m)
    (sr tr : ZMod (m r)) :
    (Finset.univ.filter (fun st : TorusVertex m × TorusVertex m =>
      st.1 r = sr ∧ st.2 r = tr ∧
      (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
      (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r'))).card =
      ∏ r' ∈ E.erase r, m r' := by
  -- For `r' < r`: `t r' = v r'` is fixed; if `r' ∈ E`, `s r'` is free (`m_{r'}` choices), else `s r' = v r'`.
  -- For `r' > r`: `s r' = v r'` is fixed; if `r' ∈ E`, `t r'` is free (`m_{r'}` choices), else `t r' = v r'`.
  -- Bijection with `(r' : { r' : Fin d // r' ∈ E.erase r }) → ZMod (m r'.1)`.
  have hbij : (Finset.univ.filter (fun st : TorusVertex m × TorusVertex m =>
      st.1 r = sr ∧ st.2 r = tr ∧
      (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
      (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r'))).card =
      Fintype.card ((r' : { r' : Fin d // r' ∈ E.erase r }) → ZMod (m r'.1)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun st _ r' => if r'.1.val < r.val then st.1 r'.1 else st.2 r'.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 hEq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      apply Prod.ext <;> funext r'
      · by_cases hrr : r' = r
        · subst hrr; rw [h1.1, h2.1]
        · by_cases hlt : r'.val < r.val
          · by_cases hr'E : r' ∈ E
            · have hf := congrFun hEq ⟨r', Finset.mem_erase.mpr ⟨hrr, hr'E⟩⟩
              simpa [hlt] using hf
            · have ha := h1.2.2.2 r' hrr
              have hb := h2.2.2.2 r' hrr
              simp only [dimMid, hlt, ↓reduceIte] at ha hb
              rw [h1.2.2.1 r' hr'E, h2.2.2.1 r' hr'E, ← ha, ← hb]
          · have ha := h1.2.2.2 r' hrr
            have hb := h2.2.2.2 r' hrr
            simp only [dimMid, hlt, ↓reduceIte] at ha hb
            rw [← ha, ← hb]
      · by_cases hrr : r' = r
        · subst hrr; rw [h1.2.1, h2.2.1]
        · by_cases hlt : r'.val < r.val
          · have ha := h1.2.2.2 r' hrr
            have hb := h2.2.2.2 r' hrr
            simp only [dimMid, hlt, ↓reduceIte] at ha hb
            rw [← ha, ← hb]
          · by_cases hr'E : r' ∈ E
            · have hf := congrFun hEq ⟨r', Finset.mem_erase.mpr ⟨hrr, hr'E⟩⟩
              simpa [hlt] using hf
            · have ha := h1.2.2.2 r' hrr
              have hb := h2.2.2.2 r' hrr
              simp only [dimMid, hlt, ↓reduceIte] at ha hb
              rw [← h1.2.2.1 r' hr'E, ← h2.2.2.1 r' hr'E, ← ha, ← hb]
    · intro f _
      let s : TorusVertex m := fun r' =>
        if h1 : r' = r then h1 ▸ sr
        else if h2 : r'.val < r.val then
          if h3 : r' ∈ E then f ⟨r', Finset.mem_erase.mpr ⟨h1, h3⟩⟩ else v r'
        else v r'
      let t : TorusVertex m := fun r' =>
        if h1 : r' = r then h1 ▸ tr
        else if h2 : r'.val < r.val then v r'
        else if h3 : r' ∈ E then f ⟨r', Finset.mem_erase.mpr ⟨h1, h3⟩⟩ else v r'
      refine ⟨(s, t), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [s], by simp [t], fun r' hr' => ?_, fun r' hne => ?_⟩
        · have hne : r' ≠ r := fun h => hr' (h ▸ hrE)
          simp only [s, t, hne, hr', ↓reduceDIte]
        · unfold dimMid
          simp only [s, t, hne, ↓reduceDIte]
          split_ifs <;> rfl
      · funext ⟨r', hr'⟩
        have h1 : r' ≠ r := (Finset.mem_erase.mp hr').1
        have h2 : r' ∈ E := (Finset.mem_erase.mp hr').2
        dsimp only
        split_ifs with hlt
        · simp only [s, h1, hlt, h2, ↓reduceDIte, ↓reduceIte]
        · simp only [t, h1, hlt, h2, ↓reduceDIte, ↓reduceIte]
  rw [hbij, Fintype.card_pi]
  refine Finset.prod_bij (fun r' _ => r'.1) ?_ ?_ ?_ ?_
  · intro r' _; exact r'.2
  · intro a _ b _ h; exact Subtype.ext h
  · intro r' hr'; exact ⟨⟨r', hr'⟩, Finset.mem_univ _, rfl⟩
  · intro r' _; exact ZMod.card (m r'.1)

/-- Exact uniform link load of `torusDimOrderFlowFn` on `L_r^+` and `L_r^-`. -/
lemma torusDimOrderFlowFn_load {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r) (E : Finset (Fin d)) (R : ℝ) (θ : (r : Fin d) → ℕ → ℝ)
    (r : Fin d) (v : TorusVertex m) :
    (∑ s : TorusVertex m, ∑ t : TorusVertex m, torusDimOrderFlowFn m E R θ s t (v, torusStep r true v) =
      if r ∈ E then
        (axisProd m E / ((m r : ℝ) * (axisProd m E - 1)) * R) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), (δ : ℝ) * θ r δ
      else 0) ∧
    (∑ s : TorusVertex m, ∑ t : TorusVertex m, torusDimOrderFlowFn m E R θ s t (v, torusStep r false v) =
      if r ∈ E then
        (axisProd m E / ((m r : ℝ) * (axisProd m E - 1)) * R) *
          ∑ δ ∈ Finset.Icc 1 (m r - 1), ((m r : ℝ) - (δ : ℝ)) * (1 - θ r δ)
      else 0) := by
  -- Only axis `r` contributes to links `(v, torusStep r dir v)`!
  have haxis_only : ∀ (dir : Bool) (s t : TorusVertex m),
      torusDimOrderFlowFn m E R θ s t (v, torusStep r dir v) =
        torusDimOrderAxisFlow m E R θ r s t (v, torusStep r dir v) := by
    intro dir s t
    unfold torusDimOrderFlowFn
    rw [Finset.sum_eq_single r]
    · intro r' _ hr'
      unfold torusDimOrderAxisFlow
      have hne1 : torusStep r dir v ≠ torusStep r' true v := fun h => by
        have hv := congrFun h r'
        simp only [torusStep, Function.update_self, Function.update_of_ne hr', ↓reduceIte] at hv
        have h1 : (1 : ZMod (m r')) = 0 := by linear_combination -hv
        have h1v : (1 : ZMod (m r')).val = 1 := by
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r'; omega)]
        rw [h1, ZMod.val_zero] at h1v; omega
      have hne2 : torusStep r dir v ≠ torusStep r' false v := fun h => by
        have hv := congrFun h r'
        simp only [torusStep, Function.update_self, Function.update_of_ne hr',
          Bool.false_eq_true, ↓reduceIte] at hv
        have h1 : (1 : ZMod (m r')) = 0 := by linear_combination hv
        have h1v : (1 : ZMod (m r')).val = 1 := by
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hm r'; omega)]
        rw [h1, ZMod.val_zero] at h1v; omega
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hmr_pos : (0 : ℝ) < (m r : ℝ) := by exact_mod_cast (by have := hm r; omega : 0 < m r)
  have hmr1_pos : (0 : ℝ) < (m r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hm r
    linarith
  have hprod_eq : r ∈ E → ((∏ r' ∈ E.erase r, m r' : ℕ) : ℝ) * (R / (axisProd m E - 1)) =
      axisProd m E / ((m r : ℝ) * (axisProd m E - 1)) * R := by
    intro hrE
    have hsplit : axisProd m E = (m r : ℝ) * ((∏ r' ∈ E.erase r, m r' : ℕ) : ℝ) := by
      unfold axisProd; rw [Nat.cast_prod, ← Finset.mul_prod_erase E _ hrE]
    rw [hsplit]
    have hne : (m r : ℝ) ≠ 0 := ne_of_gt hmr_pos
    field_simp
  constructor
  · simp_rw [haxis_only true]
    by_cases hrE : r ∈ E
    · simp only [hrE, ↓reduceIte]
      rw [← Fintype.sum_prod_type']
      -- Partition pairs `(s, t)` by `(s r, t r) : ZMod (m r) × ZMod (m r)`
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r))
        (fun _ _ => Finset.mem_univ _)]
      rw [Fintype.sum_prod_type]
      set lam := R / (axisProd m E - 1)
      set D1 := lam * ((m r : ℝ) - 1)
      have hlam_eq : D1 / ((m r : ℝ) - 1) = lam := by
        simp only [D1]; have hne : (m r : ℝ) - 1 ≠ 0 := ne_of_gt hmr1_pos; field_simp
      have hcell : ∀ sr tr : ZMod (m r),
          ∑ st ∈ Finset.univ.filter (fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r) = (sr, tr)),
            torusDimOrderAxisFlow m E R θ r st.1 st.2 (v, torusStep r true v) =
          ((∏ r' ∈ E.erase r, m r' : ℕ) : ℝ) *
            ringThetaFlowFn (m r) D1 (θ r) sr tr (v r, v r + 1) := by
        intro sr tr
        by_cases hsr : sr = tr
        · subst hsr
          have h0 : ∀ st ∈ Finset.univ.filter (fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r) = (sr, sr)),
              torusDimOrderAxisFlow m E R θ r st.1 st.2 (v, torusStep r true v) = 0 := by
            intro st hst
            have h := Prod.mk.inj (Finset.mem_filter.mp hst).2
            unfold torusDimOrderAxisFlow
            simp [h.1, h.2]
          rw [Finset.sum_eq_zero h0]
          simp [ringThetaFlowFn]
        · have hterm : ∀ st ∈ Finset.univ.filter (fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r) = (sr, tr)),
              torusDimOrderAxisFlow m E R θ r st.1 st.2 (v, torusStep r true v) =
              if (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
                  (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r') then
                ringThetaFlowFn (m r) D1 (θ r) sr tr (v r, v r + 1)
              else 0 := by
            intro st hst
            have h := Prod.mk.inj (Finset.mem_filter.mp hst).2
            have hst_ne : st.1 ≠ st.2 := fun heq => hsr (by rw [← h.1, ← h.2, heq])
            dsimp only [torusDimOrderAxisFlow, ringThetaFlowFn]
            by_cases hc : (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
                (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r')
            · rw [if_pos ⟨hst_ne, hc.1, hc.2⟩, if_pos hc]
              simp only [h.1, h.2, hsr, ↓reduceIte, hlam_eq, lam]
            · rw [if_neg (fun h' => hc ⟨h'.2.1, h'.2.2⟩), if_neg hc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter,
            Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hfilt : Finset.univ.filter (fun st : TorusVertex m × TorusVertex m =>
              (st.1 r, st.2 r) = (sr, tr) ∧
              (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
              (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r')) =
              Finset.univ.filter (fun st : TorusVertex m × TorusVertex m =>
                st.1 r = sr ∧ st.2 r = tr ∧
                (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
                (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r')) := by
            ext st; simp [Prod.mk.injEq, and_assoc]
          rw [hfilt, card_dimOrder_pairs hrE v sr tr]
      simp_rw [hcell, ← Finset.mul_sum, ringThetaFlowFn_load_plus (hm r) D1 (θ r) (v r), hlam_eq]
      rw [← mul_assoc, hprod_eq hrE]
    · simp only [hrE, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      dsimp only [torusDimOrderAxisFlow]
      by_cases h1 : s ≠ t ∧ (∀ r', r' ∉ E → s r' = t r') ∧ (∀ r', r' ≠ r → v r' = dimMid s t r.val r')
      · rw [if_pos h1, if_pos (h1.2.1 r hrE)]
      · rw [if_neg h1]
  · simp_rw [haxis_only false]
    by_cases hrE : r ∈ E
    · simp only [hrE, ↓reduceIte]
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r))
        (fun _ _ => Finset.mem_univ _)]
      rw [Fintype.sum_prod_type]
      set lam := R / (axisProd m E - 1)
      set D1 := lam * ((m r : ℝ) - 1)
      have hlam_eq : D1 / ((m r : ℝ) - 1) = lam := by
        simp only [D1]; have hne : (m r : ℝ) - 1 ≠ 0 := ne_of_gt hmr1_pos; field_simp
      have hne_w : v r - 1 ≠ v r + 1 := by
        intro h; exact torusStep_ne_dir hm r v (by funext r'; by_cases hr : r' = r <;> simp [torusStep, hr, h])
      have hcell : ∀ sr tr : ZMod (m r),
          ∑ st ∈ Finset.univ.filter (fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r) = (sr, tr)),
            torusDimOrderAxisFlow m E R θ r st.1 st.2 (v, torusStep r false v) =
          ((∏ r' ∈ E.erase r, m r' : ℕ) : ℝ) *
            ringThetaFlowFn (m r) D1 (θ r) sr tr (v r, v r - 1) := by
        intro sr tr
        by_cases hsr : sr = tr
        · subst hsr
          have h0 : ∀ st ∈ Finset.univ.filter (fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r) = (sr, sr)),
              torusDimOrderAxisFlow m E R θ r st.1 st.2 (v, torusStep r false v) = 0 := by
            intro st hst
            have h := Prod.mk.inj (Finset.mem_filter.mp hst).2
            unfold torusDimOrderAxisFlow; simp [h.1, h.2]
          rw [Finset.sum_eq_zero h0]; simp [ringThetaFlowFn]
        · have hterm : ∀ st ∈ Finset.univ.filter (fun st : TorusVertex m × TorusVertex m => (st.1 r, st.2 r) = (sr, tr)),
              torusDimOrderAxisFlow m E R θ r st.1 st.2 (v, torusStep r false v) =
              if (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
                  (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r') then
                ringThetaFlowFn (m r) D1 (θ r) sr tr (v r, v r - 1)
              else 0 := by
            intro st hst
            have h := Prod.mk.inj (Finset.mem_filter.mp hst).2
            have hst_ne : st.1 ≠ st.2 := fun heq => hsr (by rw [← h.1, ← h.2, heq])
            dsimp only [torusDimOrderAxisFlow, ringThetaFlowFn]
            by_cases hc : (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
                (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r')
            · rw [if_pos ⟨hst_ne, hc.1, hc.2⟩, if_pos hc]
              simp only [h.1, h.2, hsr, torusStep_ne_dir hm r v, hne_w, ↓reduceIte, hlam_eq, lam]
            · rw [if_neg (fun h' => hc ⟨h'.2.1, h'.2.2⟩), if_neg hc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter,
            Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hfilt : Finset.univ.filter (fun st : TorusVertex m × TorusVertex m =>
              (st.1 r, st.2 r) = (sr, tr) ∧
              (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
              (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r')) =
              Finset.univ.filter (fun st : TorusVertex m × TorusVertex m =>
                st.1 r = sr ∧ st.2 r = tr ∧
                (∀ r', r' ∉ E → st.1 r' = st.2 r') ∧
                (∀ r', r' ≠ r → v r' = dimMid st.1 st.2 r.val r')) := by
            ext st; simp [Prod.mk.injEq, and_assoc]
          rw [hfilt, card_dimOrder_pairs hrE v sr tr]
      simp_rw [hcell, ← Finset.mul_sum, ringThetaFlowFn_load_minus (hm r) D1 (θ r) (v r), hlam_eq]
      rw [← mul_assoc, hprod_eq hrE]
    · simp only [hrE, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      dsimp only [torusDimOrderAxisFlow]
      by_cases h1 : s ≠ t ∧ (∀ r', r' ∉ E → s r' = t r') ∧ (∀ r', r' ≠ r → v r' = dimMid s t r.val r')
      · rw [if_pos h1, if_pos (h1.2.1 r hrE)]
      · rw [if_neg h1]

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
