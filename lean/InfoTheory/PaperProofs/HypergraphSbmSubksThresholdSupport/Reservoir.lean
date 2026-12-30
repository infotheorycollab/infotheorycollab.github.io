import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.FiniteEntropy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Logic.Equiv.Basic

/-! Recoloring a block at the expense of an exchangeable reservoir. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Number of coordinates of `z` equal to `r`. -/
def colorCount (z : ι → κ) (r : κ) : ℕ := (univ.filter fun i => z i = r).card

/-- Configurations of type `ν` that agree with `y` on `U`. -/
def completions (ν : κ → ℕ) (U : Finset ι) (y : ι → κ) : Finset (ι → κ) :=
  univ.filter fun z => (∀ i ∈ U, z i = y i) ∧ ∀ r, colorCount z r = ν r

/-- Color count of `y` inside `U`. -/
def innerCount (U : Finset ι) (y : ι → κ) (r : κ) : ℕ := (U.filter fun i => y i = r).card

/-- Color count of `y` outside `U`. -/
def outerCount (U : Finset ι) (y : ι → κ) (r : κ) : ℕ :=
  (univ.filter fun i => i ∉ U ∧ y i = r).card

theorem inner_add_outer (U : Finset ι) (y : ι → κ) (r : κ) :
    innerCount U y r + outerCount U y r = colorCount y r := by
  unfold innerCount outerCount colorCount
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter fun i => y i = r)
    (fun i => i ∈ U), Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext i; simp [and_comm]
  · ext i; simp [and_comm]

theorem colorCount_comp (z : ι → κ) (π : Equiv.Perm ι) (r : κ) :
    colorCount (z ∘ π) r = colorCount z r := by
  unfold colorCount
  refine Finset.card_equiv π fun i => ?_
  simp

theorem innerCount_congr {U : Finset ι} {y z : ι → κ} (h : ∀ i ∈ U, z i = y i) (r : κ) :
    innerCount U z r = innerCount U y r := by
  unfold innerCount
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i hi]

private theorem outer_of_mem {ν W : κ → ℕ} {U : Finset ι} {y z : ι → κ}
    (hW : ∀ s, innerCount U y s + W s = ν s) (hz : z ∈ completions ν U y) (r : κ) :
    outerCount U z r = W r := by
  simp only [completions, Finset.mem_filter, mem_univ, true_and] at hz
  have h1 := inner_add_outer U z r
  rw [innerCount_congr hz.1, hz.2 r] at h1
  have := hW r
  omega

private theorem sigma_card {ν W : κ → ℕ} {U : Finset ι} {y : ι → κ}
    (hW : ∀ s, innerCount U y s + W s = ν s) (r : κ) :
    ((completions ν U y).sigma fun z => univ.filter fun i => i ∉ U ∧ z i = r).card =
      (completions ν U y).card * W r := by
  have h : ∀ z ∈ completions ν U y, (univ.filter fun i => i ∉ U ∧ z i = r).card = W r :=
    fun z hz => outer_of_mem hW hz r
  rw [Finset.card_sigma, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

theorem innerCount_update {U : Finset ι} {y : ι → κ} {v : ι} (hv : v ∈ U) {r : κ}
    (hr : r ≠ y v) (s : κ) :
    innerCount U (Function.update y v r) s + (if s = y v then 1 else 0) =
      innerCount U y s + (if s = r then 1 else 0) := by
  have h (z : ι → κ) : innerCount U z s =
      innerCount (U.erase v) z s + (if s = z v then 1 else 0) := by
    unfold innerCount
    conv_lhs => rw [← Finset.insert_erase hv, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.card_insert_of_notMem (by simp)]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [h (Function.update y v r), h y, innerCount_congr (y := y) (z := Function.update y v r)
    fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _, Function.update_self]
  omega

/-- Swapping `v` with a reservoir coordinate of color `r` recolors `v`. -/
theorem completions_update_card {ν W : κ → ℕ} {U : Finset ι} {y : ι → κ}
    (hW : ∀ s, innerCount U y s + W s = ν s) {v : ι} (hv : v ∈ U) {r : κ} (hr : r ≠ y v) :
    (completions ν U y).card * W r =
      (completions ν U (Function.update y v r)).card * (W (y v) + 1) := by
  by_cases h0 : W r = 0
  · have hempty : completions ν U (Function.update y v r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [completions, Finset.mem_filter, mem_univ, true_and] at hz
      have h1 := inner_add_outer U z r
      rw [innerCount_congr hz.1, hz.2 r] at h1
      have h2 := innerCount_update hv hr r
      have h3 := hW r
      rw [if_neg hr, if_pos rfl] at h2
      omega
    rw [hempty, h0]; simp
  let W' : κ → ℕ := fun s => if s = r then W r - 1 else if s = y v then W s + 1 else W s
  have hW' : ∀ s, innerCount U (Function.update y v r) s + W' s = ν s := by
    intro s
    have h1 := innerCount_update hv hr s
    have h2 := hW s
    dsimp [W']
    by_cases hsr : s = r
    · subst hsr
      rw [if_neg hr, if_pos rfl] at h1
      rw [if_pos rfl]; omega
    · by_cases hst : s = y v
      · rw [if_pos hst, if_neg hsr] at h1
        rw [if_neg hsr, if_pos hst]; omega
      · rw [if_neg hst, if_neg hsr] at h1
        rw [if_neg hsr, if_neg hst]; omega
  have hWt : W' (y v) = W (y v) + 1 := by simp [W', hr.symm]
  rw [← sigma_card hW r, ← hWt, ← sigma_card hW' (y v)]
  refine Finset.card_bij' (fun p _ => ⟨p.1 ∘ Equiv.swap v p.2, p.2⟩)
    (fun p _ => ⟨p.1 ∘ Equiv.swap v p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨z, w⟩ h
    simp only [completions, Finset.mem_sigma, Finset.mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨⟨h1, h2⟩, hw, hzw⟩ := h
    refine ⟨⟨fun i hi => ?_, fun s => by rw [colorCount_comp]; exact h2 s⟩, hw, ?_⟩
    · by_cases hiv : i = v
      · subst hiv; simp [hzw]
      · have hiw : i ≠ w := fun h => hw (h ▸ hi)
        simp [Function.update_of_ne hiv, Equiv.swap_apply_of_ne_of_ne hiv hiw, h1 i hi]
    · simp [h1 v hv]
  · rintro ⟨z, w⟩ h
    simp only [completions, Finset.mem_sigma, Finset.mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨⟨h1, h2⟩, hw, hzw⟩ := h
    refine ⟨⟨fun i hi => ?_, fun s => by rw [colorCount_comp]; exact h2 s⟩, hw, ?_⟩
    · by_cases hiv : i = v
      · subst hiv; simp [hzw]
      · have hiw : i ≠ w := fun h => hw (h ▸ hi)
        have := h1 i hi
        rw [Function.update_of_ne hiv] at this
        simp [Equiv.swap_apply_of_ne_of_ne hiv hiw, this]
    · have := h1 v hv
      rw [Function.update_self] at this
      simp [this]
  · rintro ⟨z, w⟩ _
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    funext i; simp
  · rintro ⟨z, w⟩ _
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    funext i; simp

/-- `y` with every coordinate of `b` recolored to `r`. -/
def recolor (y : ι → κ) (b : Finset ι) (r : κ) : ι → κ := fun i => if i ∈ b then r else y i

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem recolor_of_const {y : ι → κ} {b : Finset ι} {t : κ} (h : ∀ i ∈ b, y i = t) :
    recolor y b t = y := by
  funext i
  unfold recolor
  split_ifs with hi
  · exact (h i hi).symm
  · rfl

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem recolor_insert (y : ι → κ) (b : Finset ι) (v : ι) (r : κ) :
    recolor y (insert v b) r = Function.update (recolor y b r) v r := by
  funext i
  by_cases hiv : i = v
  · subst hiv; simp [recolor]
  · simp [recolor, Function.update_of_ne hiv, hiv]

/-- Recoloring a monochromatic block costs a bounded factor when the reservoir is large. -/
theorem completions_recolor_card {ν W : κ → ℕ} {U : Finset ι} {y : ι → κ}
    (hW : ∀ s, innerCount U y s + W s = ν s) {b : Finset ι} (hb : b ⊆ U) {t r : κ}
    (ht : ∀ i ∈ b, y i = t) (hr : r ≠ t) (hj : b.card ≤ W r) :
    ((completions ν U y).card : ℝ) * ((W r : ℝ) - b.card) ^ b.card ≤
      (completions ν U (recolor y b r)).card * ((W t : ℝ) + b.card) ^ b.card := by
  have main : ∀ c : Finset ι, c ⊆ b →
      (∃ W' : κ → ℕ, (∀ s, innerCount U (recolor y c r) s + W' s = ν s) ∧
        W' r + c.card = W r ∧ W' t = W t + c.card) ∧
      ((completions ν U y).card : ℝ) * ((W r : ℝ) - b.card) ^ c.card ≤
        (completions ν U (recolor y c r)).card * ((W t : ℝ) + b.card) ^ c.card := by
    intro c
    induction c using Finset.induction_on with
    | empty =>
      intro _
      have : recolor y (∅ : Finset ι) r = y := by funext i; simp [recolor]
      rw [this]
      exact ⟨⟨W, hW, by simp, by simp⟩, by simp⟩
    | insert v c hvc ih =>
      intro hc
      obtain ⟨⟨W', hW', hWr, hWt⟩, hle⟩ := ih ((Finset.subset_insert v c).trans hc)
      have hvb : v ∈ b := hc (mem_insert_self v c)
      have hyv : recolor y c r v = t := by simp [recolor, hvc, ht v hvb]
      have hcard : (insert v c).card = c.card + 1 := Finset.card_insert_of_notMem hvc
      have hcb : c.card + 1 ≤ b.card := hcard ▸ Finset.card_le_card hc
      have hr' : r ≠ recolor y c r v := by rw [hyv]; exact hr
      have hstep := completions_update_card hW' (hb hvb) hr'
      rw [hyv] at hstep
      rw [recolor_insert, hcard]
      refine ⟨⟨fun s => if s = r then W' r - 1 else if s = t then W' s + 1 else W' s, ?_, ?_, ?_⟩,
        ?_⟩
      · intro s
        have h1 := innerCount_update (hb hvb) hr' s
        have h2 := hW' s
        rw [hyv] at h1
        dsimp only
        by_cases hsr : s = r
        · subst hsr
          rw [if_neg hr, if_pos rfl] at h1
          rw [if_pos rfl]; omega
        · by_cases hst : s = t
          · rw [if_pos hst, if_neg hsr] at h1
            rw [if_neg hsr, if_pos hst]; omega
          · rw [if_neg hst, if_neg hsr] at h1
            rw [if_neg hsr, if_neg hst]; omega
      · simp only [if_true]; omega
      · simp only [hr.symm, if_false, if_true]; omega
      · have hs : ((completions ν U (recolor y c r)).card : ℝ) * W' r =
            (completions ν U (Function.update (recolor y c r) v r)).card * (W' t + 1) := by
          exact_mod_cast hstep
        have e1 : (W' r : ℝ) + c.card = W r := by exact_mod_cast hWr
        have e2 : (W' t : ℝ) = W t + c.card := by exact_mod_cast hWt
        have e3 : (c.card : ℝ) + 1 ≤ b.card := by exact_mod_cast hcb
        have e4 : (b.card : ℝ) ≤ W r := by exact_mod_cast hj
        have a0 : (0 : ℝ) ≤ (W r : ℝ) - b.card := by linarith
        have a1 : (W r : ℝ) - b.card ≤ W' r := by linarith
        have a2 : (W' t : ℝ) + 1 ≤ W t + b.card := by linarith
        have b0 : (0 : ℝ) ≤ (completions ν U (recolor y c r)).card := Nat.cast_nonneg _
        have b1 : (0 : ℝ) ≤ (completions ν U (Function.update (recolor y c r) v r)).card :=
          Nat.cast_nonneg _
        have b2 : (0 : ℝ) ≤ ((W t : ℝ) + b.card) ^ c.card := by positivity
        calc
          _ = ((completions ν U y).card : ℝ) * ((W r : ℝ) - b.card) ^ c.card *
              ((W r : ℝ) - b.card) := by ring
          _ ≤ (completions ν U (recolor y c r)).card * ((W t : ℝ) + b.card) ^ c.card *
              ((W r : ℝ) - b.card) := mul_le_mul_of_nonneg_right hle a0
          _ ≤ (completions ν U (recolor y c r)).card * ((W t : ℝ) + b.card) ^ c.card *
              W' r := mul_le_mul_of_nonneg_left a1 (mul_nonneg b0 b2)
          _ = (completions ν U (Function.update (recolor y c r) v r)).card *
              ((W t : ℝ) + b.card) ^ c.card * (W' t + 1) := by
            rw [mul_right_comm, hs]; ring
          _ ≤ (completions ν U (Function.update (recolor y c r) v r)).card *
              ((W t : ℝ) + b.card) ^ c.card * (W t + b.card) :=
            mul_le_mul_of_nonneg_left a2 (mul_nonneg b1 b2)
          _ = _ := by ring
  exact (main b subset_rfl).2

/-- Summing out a block includes every monochromatic recoloring of it. -/
theorem sum_agreeMass_recolor_le {x : (ι → κ) → ℝ} (hx : ∀ z, 0 ≤ x z) {U b : Finset ι}
    (hb : b ⊆ U) (hne : b.Nonempty) (y : ι → κ) :
    ∑ r, agreeMass x U (recolor y b r) ≤ agreeMass x (U \ b) y := by
  unfold agreeMass
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hx z
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_univ, true_and, Finset.mem_sdiff] at hz ⊢
    obtain ⟨r, hr⟩ := hz
    intro i hi
    rw [hr i hi.1, recolor, if_neg hi.2]
  · intro r _ s _ hrs
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_filter, mem_univ, true_and] at hz hz'
    obtain ⟨i, hi⟩ := hne
    apply hrs
    have h1 := hz i (hb hi)
    have h2 := hz' i (hb hi)
    rw [recolor, if_pos hi] at h1 h2
    exact h1.symm.trans h2

/-- The surprise of a monochromatic block given everything outside the block and the
reservoir. `ω r` is the weight of the completions after recoloring to `r`. -/
theorem block_ratio_ge {x : (ι → κ) → ℝ} (hx : ∀ z, 0 ≤ x z) {ν W : κ → ℕ} {U b : Finset ι}
    (hb : b ⊆ U) (hne : b.Nonempty) {y : ι → κ} {t : κ} (ht : ∀ i ∈ b, y i = t)
    (hW : ∀ s, innerCount U y s + W s = ν s)
    (hxν : ∀ z, x z ≠ 0 → ∀ r, colorCount z r = ν r) {ω : κ → ℝ} (hω : ∀ r, 0 ≤ ω r)
    (hωx : ∀ r, ∀ z ∈ completions ν U (recolor y b r), x z = ω r)
    (hy : 0 < x y) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hWpos : ∀ r, b.card ≤ W r)
    (hc : ∀ r, c * ((W t : ℝ) + b.card) ≤ (W r : ℝ) - b.card) :
    c ^ b.card * ((∑ r, ω r) / ω t) ≤ agreeMass x (U \ b) y / agreeMass x U y := by
  have hmass (r : κ) : agreeMass x U (recolor y b r) =
      (completions ν U (recolor y b r)).card * ω r := by
    unfold agreeMass
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl (hωx r)]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro z hz
      simp only [completions, Finset.mem_filter, mem_univ, true_and] at hz ⊢
      exact hz.1
    · intro z hz hz'
      simp only [completions, Finset.mem_filter, mem_univ, true_and, not_and] at hz hz'
      by_contra h
      exact hz' hz (hxν z h)
  have hyc : y ∈ completions ν U (recolor y b t) := by
    rw [recolor_of_const ht]
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl, hxν y hy.ne'⟩
  have hωt : 0 < ω t := by rw [← hωx t y hyc]; exact hy
  have hcard : (0 : ℝ) < (completions ν U y).card := by
    rw [recolor_of_const ht] at hyc
    exact_mod_cast Finset.card_pos.mpr ⟨y, hyc⟩
  have hU : agreeMass x U y = (completions ν U y).card * ω t := by
    have := hmass t
    rwa [recolor_of_const ht] at this
  have hrec (r : κ) : c ^ b.card * (completions ν U y).card ≤
      (completions ν U (recolor y b r)).card := by
    by_cases hr : r = t
    · rw [hr, recolor_of_const ht]
      calc _ ≤ 1 * ((completions ν U y).card : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1) hcard.le
        _ = _ := one_mul _
    have h := completions_recolor_card hW hb ht hr (hWpos r)
    have hpos : (0 : ℝ) < (W t : ℝ) + b.card := by
      have : (0 : ℝ) < b.card := by exact_mod_cast hne.card_pos
      positivity
    have hp := pow_le_pow_left₀ (mul_nonneg hc0 hpos.le) (hc r) b.card
    rw [mul_pow] at hp
    have h2 : c ^ b.card * (completions ν U y).card * ((W t : ℝ) + b.card) ^ b.card ≤
        (completions ν U (recolor y b r)).card * ((W t : ℝ) + b.card) ^ b.card := by
      refine le_trans ?_ h
      calc _ = ((completions ν U y).card : ℝ) *
            (c ^ b.card * ((W t : ℝ) + b.card) ^ b.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hcard.le
    exact le_of_mul_le_mul_right h2 (pow_pos hpos _)
  rw [le_div_iff₀ (by rw [hU]; positivity)]
  refine le_trans ?_ (sum_agreeMass_recolor_le hx hb hne y)
  rw [hU]
  calc
    _ = ∑ r, c ^ b.card * (completions ν U y).card * ω r := by
      rw [← Finset.mul_sum]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun r _ => by
      rw [hmass r]
      exact mul_le_mul_of_nonneg_right (hrec r) (hω r)

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
