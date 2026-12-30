import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Moments
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Closed

/-!
# Simplex parametrization of the Johnson LP (Section II)

For a feasible `a` put `p_h = e_{k,k-h} B_{k-h} / C(w,k)`. Conversely every `p` gives moments
`Mp p` and an intersection vector `aP p` by binomial inversion.
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

/-- Low-degree moment extension `m̃_r = C(w,k) Σ_h p_h e_{r,k-h}/e_{k,k-h}`. -/
noncomputable def Mt (n w k : ℕ) (p : ℕ → ℝ) (r : ℕ) : ℝ :=
  ch w k * ∑ h ∈ range (k + 1), p h * (ee n w r (k - h) / ee n w k (k - h))

/-- Moments attached to a vector `p`. -/
noncomputable def Mp (n w k : ℕ) (p : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r ≤ k then Mt n w k p r else ch w r

/-- The intersection vector attached to `p`. -/
noncomputable def aP (n w k : ℕ) (p : ℕ → ℝ) : ℕ → ℝ := invB w (Mp n w k p)

/-- Normalized transforms `p_h = e_{k,k-h} B_{k-h} / C(w,k)`. -/
noncomputable def pv (n w k : ℕ) (a : ℕ → ℝ) (h : ℕ) : ℝ :=
  ee n w k (k - h) * Bt n w a (k - h) / ch w k

section
variable {n w k : ℕ}

lemma mom_feasible_high {a : ℕ → ℝ} (ha : Feasible n w k a) {r : ℕ} (hkr : k ≤ r)
    (hrw : r ≤ w) : mom w a r = ch w r := by
  unfold mom
  rw [Finset.sum_eq_single w]
  · rw [ha.diag]; ring
  · intro s hs hsw
    simp only [mem_range] at hs
    by_cases hsk : s < k
    · rw [ch_eq_zero (by omega)]; ring
    · rw [ha.forbidden s (by omega) (by omega)]; ring
  · intro h; simp at h

/-- Reindex `Σ_{h ≤ k} f (k - h) = Σ_{i ≤ k} f i`. -/
lemma sum_reflect (f : ℕ → ℝ) (k : ℕ) :
    ∑ h ∈ range (k + 1), f (k - h) = ∑ i ∈ range (k + 1), f i := by
  have := Finset.sum_range_reflect f (k + 1)
  simpa using this

lemma Mt_eq_sum_beta (hn : 2 * w ≤ n) (hkw : k ≤ w) (p : ℕ → ℝ) (r : ℕ) :
    Mt n w k p r = ∑ i ∈ range (k + 1), ee n w r i * (ch w k * p (k - i) / ee n w k i) := by
  unfold Mt
  rw [Finset.mul_sum, ← sum_reflect _ k]
  apply Finset.sum_congr rfl
  intro h hh
  simp only [mem_range] at hh
  rw [show k - (k - h) = h by omega]
  ring

lemma mom_eq_Mp (hI : InclusionExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w) {a : ℕ → ℝ}
    (ha : Feasible n w k a) {r : ℕ} (hr : r ≤ w) : mom w a r = Mp n w k (pv n w k a) r := by
  unfold Mp
  split_ifs with hrk
  · rw [mom_eq_sum_ee hI hn a hr, Mt_eq_sum_beta hn hkw]
    rw [sum_range_extend _ (show r + 1 ≤ k + 1 by omega)
      (fun i hi _ => by rw [ee_of_lt (show r < i by omega)]; ring)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    have hpos := ee_pos (n := n) (w := w) (r := k) (i := i) hn (by omega) hkw
    have hC := ch_pos (a := w) (b := k) hkw
    unfold pv
    rw [show k - (k - i) = i by omega]
    field_simp
  · exact mom_feasible_high ha (by omega) hr

lemma feasible_eq_aP (hI : InclusionExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w) {a : ℕ → ℝ}
    (ha : Feasible n w k a) {s : ℕ} (hs : s ≤ w) : a s = aP n w k (pv n w k a) s := by
  unfold aP invB
  rw [← inv_mom a hs]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [mem_range] at hr
  rw [mom_eq_Mp hI hn hkw ha (by omega)]

lemma mom_aP (p : ℕ → ℝ) {r : ℕ} (hr : r ≤ w) : mom w (aP n w k p) r = Mp n w k p r :=
  mom_invB _ hr

lemma sum_cc_Mt (hI : InclusionExpansion) (hH : HahnExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w)
    (p : ℕ → ℝ) {j : ℕ} (hj : j ≤ w) :
    ∑ r ∈ range (j + 1), cc n w j r * Mt n w k p r =
      if j ≤ k then ch w k * p (k - j) / ee n w k j else 0 := by
  have : ∀ r ∈ range (j + 1), cc n w j r * Mt n w k p r =
      ∑ i ∈ range (k + 1), (ch w k * p (k - i) / ee n w k i) * (cc n w j r * ee n w r i) := by
    intro r _
    rw [Mt_eq_sum_beta hn hkw, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  have : ∀ i ∈ range (k + 1), ∑ r ∈ range (j + 1),
      (ch w k * p (k - i) / ee n w k i) * (cc n w j r * ee n w r i) =
      (ch w k * p (k - i) / ee n w k i) * (if j = i then 1 else 0) := by
    intro i hi
    simp only [mem_range] at hi
    rw [← Finset.mul_sum, sum_range_extend _ (show j + 1 ≤ w + 1 by omega)
      (fun r hr _ => by rw [cc_of_lt (show j < r by omega)]; ring),
      cc_ee_inv hI hH hn hj (by omega)]
  rw [Finset.sum_congr rfl this]
  split_ifs with hjk
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
    · intro h; simp at h; omega
  · apply Finset.sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    rw [if_neg (by omega)]; ring

lemma Bt_aP_low (hI : InclusionExpansion) (hH : HahnExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w)
    (p : ℕ → ℝ) {j : ℕ} (hjk : j ≤ k) :
    Bt n w (aP n w k p) j = ch w k * p (k - j) / ee n w k j := by
  rw [Bt_eq_sum_cc hH hn _ (by omega)]
  have : ∀ r ∈ range (j + 1), cc n w j r * mom w (aP n w k p) r = cc n w j r * Mt n w k p r := by
    intro r hr
    simp only [mem_range] at hr
    rw [mom_aP p (by omega)]
    unfold Mp; rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl this, sum_cc_Mt hI hH hn hkw p (by omega), if_pos hjk]

/-- Generic high transform: `B_j = Σ_{k<r≤j} c_{jr}(C(w,r) - m̃_r)`. -/
lemma Bt_aP_high (hI : InclusionExpansion) (hH : HahnExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w)
    (p : ℕ → ℝ) {j : ℕ} (hkj : k < j) (hjw : j ≤ w) :
    Bt n w (aP n w k p) j =
      ∑ r ∈ range (j + 1), cc n w j r * (if r ≤ k then 0 else ch w r - Mt n w k p r) := by
  rw [Bt_eq_sum_cc hH hn _ hjw]
  have h0 := sum_cc_Mt hI hH hn hkw p hjw
  rw [if_neg (by omega)] at h0
  have : ∑ r ∈ range (j + 1), cc n w j r * mom w (aP n w k p) r =
      ∑ r ∈ range (j + 1), cc n w j r * (if r ≤ k then 0 else ch w r - Mt n w k p r) +
      ∑ r ∈ range (j + 1), cc n w j r * Mt n w k p r := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [mem_range] at hr
    rw [mom_aP p (by omega)]
    unfold Mp
    split_ifs <;> ring
  rw [this, h0, add_zero]

lemma pv_aP (hI : InclusionExpansion) (hH : HahnExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w)
    (p : ℕ → ℝ) {h : ℕ} (hh : h ≤ k) : pv n w k (aP n w k p) h = p h := by
  unfold pv
  rw [Bt_aP_low hI hH hn hkw p (by omega), show k - (k - h) = h by omega]
  have hpos := ee_pos (n := n) (w := w) (r := k) (i := k - h) hn (by omega) hkw
  have hC := ch_pos (a := w) (b := k) hkw
  field_simp

lemma Bt_zero_eq (hn : 2 * w ≤ n) (hkw : k ≤ w) (a : ℕ → ℝ) :
    Bt n w a 0 = Jb n w k * pv n w k a k := by
  unfold pv Jb
  rw [Nat.sub_self, ee_k0 hkw (by omega)]
  have hC := ch_pos (a := w) (b := k) hkw
  have hN := ch_pos (a := n) (b := k) (by omega)
  field_simp

lemma sum_pv (hI : InclusionExpansion) (hn : 2 * w ≤ n) (hkw : k ≤ w) {a : ℕ → ℝ}
    (ha : Feasible n w k a) : ∑ h ∈ range (k + 1), pv n w k a h = 1 := by
  have h1 := mom_eq_sum_ee hI hn a hkw
  rw [mom_feasible_high ha le_rfl hkw] at h1
  unfold pv
  rw [sum_reflect (fun i => ee n w k i * Bt n w a i / ch w k) k, ← Finset.sum_div, ← h1]
  exact div_self (ch_pos hkw).ne'

lemma Bt_zero_nonneg {a : ℕ → ℝ} (ha : Feasible n w k a) : 0 ≤ Bt n w a 0 := by
  unfold Bt
  apply Finset.sum_nonneg
  intro s hs
  simp only [mem_range] at hs
  rw [qD_zero, mul_one]
  by_cases hsk : s < k
  · exact ha.nonneg s hsk
  · by_cases hsw : s < w
    · rw [ha.forbidden s (by omega) hsw]
    · rw [show s = w by omega, ha.diag]; norm_num

lemma pv_nonneg (hn : 2 * w ≤ n) (hkw : k ≤ w) {a : ℕ → ℝ} (ha : Feasible n w k a) {h : ℕ}
    (hh : h ≤ k) : 0 ≤ pv n w k a h := by
  unfold pv
  have hpos := ee_pos (n := n) (w := w) (r := k) (i := k - h) hn (by omega) hkw
  have hC := ch_pos (a := w) (b := k) hkw
  have hB : 0 ≤ Bt n w a (k - h) := by
    by_cases h0 : k - h = 0
    · rw [h0]; exact Bt_zero_nonneg ha
    · exact ha.transform _ (by omega) (by omega)
  positivity

lemma Mp_high (hn : 2 * w ≤ n) (hkw : k ≤ w) {p : ℕ → ℝ}
    (hp : ∑ h ∈ range (k + 1), p h = 1) {r : ℕ} (hr : k ≤ r) : Mp n w k p r = ch w r := by
  unfold Mp
  split_ifs with hrk
  · have : r = k := by omega
    subst this
    unfold Mt
    have : ∀ h ∈ range (r + 1), p h * (ee n w r (r - h) / ee n w r (r - h)) = p h := by
      intro h hh
      simp only [mem_range] at hh
      rw [div_self (ee_pos hn (by omega) hkw).ne', mul_one]
    rw [Finset.sum_congr rfl this, hp, mul_one]
  · rfl

/-- `aP p` vanishes at forbidden intersections and is 1 on the diagonal. -/
lemma aP_high (hn : 2 * w ≤ n) (hkw : k < w) {p : ℕ → ℝ}
    (hp : ∑ h ∈ range (k + 1), p h = 1) {s : ℕ} (hks : k ≤ s) (hsw : s ≤ w) :
    aP n w k p s = if s = w then 1 else 0 := by
  unfold aP invB
  have : ∀ r ∈ range (w + 1), (-1 : ℝ) ^ (r - s) * ch r s * Mp n w k p r =
      (-1 : ℝ) ^ (r - s) * ch r s * ch w r := by
    intro r hr
    by_cases hrs : r < s
    · rw [ch_eq_zero hrs]; ring
    · rw [Mp_high hn hkw.le hp (by omega)]
  rw [Finset.sum_congr rfl this, inv_kernel le_rfl]
  by_cases h : s = w
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- Low intersection entries of `aP p`: `a_s = Σ_{s≤r<k} (-1)^{r-s} C(r,s) (m_r - C(w,r))`. -/
lemma aP_low (hn : 2 * w ≤ n) (hkw : k ≤ w) {p : ℕ → ℝ}
    (hp : ∑ h ∈ range (k + 1), p h = 1) {s : ℕ} (hsk : s < k) :
    aP n w k p s = ∑ r ∈ range k, (-1 : ℝ) ^ (r - s) * ch r s * (Mt n w k p r - ch w r) := by
  unfold aP invB
  have hsplit : ∀ r ∈ range (w + 1), (-1 : ℝ) ^ (r - s) * ch r s * Mp n w k p r =
      (-1 : ℝ) ^ (r - s) * ch r s * ch w r +
      (if r < k then (-1 : ℝ) ^ (r - s) * ch r s * (Mt n w k p r - ch w r) else 0) := by
    intro r hr
    split_ifs with hrk
    · unfold Mp; rw [if_pos (by omega)]; ring
    · rw [Mp_high hn hkw hp (by omega)]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, inv_kernel le_rfl, if_neg (by omega),
    zero_add]
  rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ w + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico k (w + 1)) (fun r hr => by
    simp only [Finset.mem_Ico] at hr; rw [if_neg (by omega)]), add_zero]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [mem_range] at hr
  rw [if_pos hr]

end

end InfoTheory.PaperProofs.JohnsonLpTransition
