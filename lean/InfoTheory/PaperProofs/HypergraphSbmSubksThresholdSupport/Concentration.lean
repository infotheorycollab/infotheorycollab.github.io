import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Isolates
import Mathlib.Data.Int.CardIntervalMod

/-! The isolated reservoir among the first `m` vertices is large and nearly balanced
with probability tending to one. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

theorem exists_perm_pair {w w' a b : Fin n} (h : w ≠ w') (h' : a ≠ b) :
    ∃ π : Equiv.Perm (Fin n), π w = a ∧ π w' = b := by
  have hc : Equiv.swap w a w' ≠ a := by
    intro hc
    exact h ((Equiv.swap w a).injective (hc.trans (Equiv.swap_apply_left w a).symm)).symm
  refine ⟨Equiv.swap (Equiv.swap w a w') b * Equiv.swap w a, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc.symm h']
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem classSize_comp (σ : Fin n → Fin q) (π : Equiv.Perm (Fin n)) (r : Fin q) :
    classSize (σ ∘ π) r = classSize σ r := by
  unfold classSize
  refine Finset.card_equiv π fun i => ?_
  simp

theorem sum_balanced_comp (π : Equiv.Perm (Fin n)) (F : (Fin n → Fin q) → ℝ) :
    ∑ σ ∈ balancedLabelings n q, F (σ ∘ π) = ∑ σ ∈ balancedLabelings n q, F σ := by
  refine Finset.sum_equiv (π.arrowCongr (Equiv.refl _)).symm (fun σ => ?_) fun σ _ => ?_
  · simp only [balancedLabelings, Finset.mem_filter, mem_univ, true_and]
    have : (π.arrowCongr (Equiv.refl (Fin q))).symm σ = σ ∘ π := by
      funext i; simp [Equiv.arrowCongr]
    rw [this]
    unfold Balanced
    simp only [classSize_comp]
  · congr 1

/-- Uniform balanced labels: a class contrast has linear second moment on any vertex set. -/
theorem contrast_second_moment (hn : 2 ≤ n) (f : Fin q → ℝ) (hf : ∀ r, |f r| ≤ 1)
    (hb : ∀ σ ∈ balancedLabelings n q, |∑ w, f (σ w)| ≤ 1) (R : Finset (Fin n)) :
    ∑ σ ∈ balancedLabelings n q, (∑ w ∈ R, f (σ w)) ^ 2 ≤
      (n + 2) * (balancedLabelings n q).card := by
  set Ω := balancedLabelings n q
  let g (w w' : Fin n) : ℝ := ∑ σ ∈ Ω, f (σ w) * f (σ w')
  have hsq (S : Finset (Fin n)) : ∑ σ ∈ Ω, (∑ w ∈ S, f (σ w)) ^ 2 =
      ∑ w ∈ S, ∑ w' ∈ S, g w w' := by
    simp only [g, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
  have hinv (π : Equiv.Perm (Fin n)) (w w') : g (π w) (π w') = g w w' :=
    sum_balanced_comp π fun σ => f (σ w) * f (σ w')
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set γ := g i0 i1
  have hγ (w w') (h : w ≠ w') : g w w' = γ := by
    obtain ⟨π, h1, h2⟩ := exists_perm_pair h01 h
    rw [← h1, ← h2]; exact hinv π _ _
  have hdiag0 (w) : 0 ≤ g w w := Finset.sum_nonneg fun σ _ => mul_self_nonneg _
  have hdiag1 (w) : g w w ≤ Ω.card := by
    calc g w w ≤ ∑ _σ ∈ Ω, (1 : ℝ) := Finset.sum_le_sum fun σ _ => by
          have := hf (σ w)
          rw [← abs_mul_abs_self]
          nlinarith [abs_nonneg (f (σ w))]
      _ = _ := by simp
  have hsplit (S : Finset (Fin n)) : ∑ w ∈ S, ∑ w' ∈ S, g w w' =
      ∑ w ∈ S, g w w + (S.card : ℝ) * (S.card - 1) * γ := by
    have : ∀ w ∈ S, ∑ w' ∈ S, g w w' = g w w + ((S.card : ℝ) - 1) * γ := by
      intro w hw
      rw [← Finset.add_sum_erase _ _ hw, Finset.sum_congr rfl fun w' hw' =>
        hγ w w' (Finset.ne_of_mem_erase hw').symm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hw, Nat.cast_sub (Finset.card_pos.mpr ⟨w, hw⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have htot : (n : ℝ) * (n - 1) * γ ≤ Ω.card := by
    have h1 := hsq univ
    rw [hsplit, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ σ ∈ Ω, (∑ w, f (σ w)) ^ 2 ≤ ∑ _σ ∈ Ω, (1 : ℝ) := by
      refine Finset.sum_le_sum fun σ hσ => ?_
      have := hb σ hσ
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ w, f (σ w))]
    have h3 : 0 ≤ ∑ w, g w w := Finset.sum_nonneg fun w _ => hdiag0 w
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hRn : (R.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ R).trans_eq (by simp)
  have hR0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hΩ : (0 : ℝ) ≤ Ω.card := Nat.cast_nonneg _
  rw [hsq, hsplit]
  have hd : ∑ w ∈ R, g w w ≤ n * Ω.card := by
    calc _ ≤ ∑ _w ∈ R, (Ω.card : ℝ) := Finset.sum_le_sum fun w _ => hdiag1 w
      _ = R.card * Ω.card := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hRn hΩ
  have hoff : (R.card : ℝ) * (R.card - 1) * γ ≤ 2 * Ω.card := by
    by_cases hR1 : R.card = 0
    · simp only [hR1, CharP.cast_eq_zero, zero_mul]; positivity
    have hR1' : (1 : ℝ) ≤ R.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR1
    rcases le_total γ 0 with h0 | h0
    · have : (R.card : ℝ) * (R.card - 1) * γ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hR0 (by linarith)) h0
      nlinarith
    · have h1 : (R.card : ℝ) * (R.card - 1) ≤ n * (n - 1) := by nlinarith
      have := mul_le_mul_of_nonneg_right h1 h0
      linarith
  linarith

/-- Second moment of the isolated count on a vertex set, given the labels. -/
theorem isolated_second_moment (hq : 2 ≤ q) (hd : 2 ≤ d) {x y : ℕ → ℝ} {α β : ℝ}
    (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hy : Tendsto (fun n => slotDegree n d * y n) atTop (𝓝 β))
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < 1) (hy0 : ∀ᶠ n in atTop, 0 ≤ y n ∧ y n < 1)
    {θ : ℝ} (hθ : θ = Real.exp (-(α * (1 / (q : ℝ)) ^ (d - 1) + β * (1 - (1 / (q : ℝ)) ^ (d - 1)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ σ : Fin n → Fin q, Balanced σ → ∀ S : Finset (Fin n),
      edgeExp (slots n d) (edgeProb (x n) (y n) σ) (fun G => (∑ w ∈ S, (isoInd w G - θ)) ^ 2) ≤
        ε * n ^ 2 := by
  have hN := slotDegree_tendsto hd
  have hz : Tendsto (fun n => ((n - 2).choose (d - 2) : ℝ) * (x n + y n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((d - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (natSub_tendsto 1)
    have h2 := h1.mul (hx.add hy)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h3 : (n - 1) * (n - 2).choose (d - 2) = (n - 1).choose (d - 1) * (d - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 2) (d - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show d - 2 + 1 = d - 1 by omega] at this
    have h4 : ((n - 1 : ℕ) : ℝ) * (n - 2).choose (d - 2) =
        (n - 1).choose (d - 1) * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this.ne'
    unfold slotDegree
    rw [← mul_add, div_mul_eq_mul_div, div_eq_iff h5]
    linear_combination (-(x n + y n)) * h4
  have hη : 0 < min (ε / 4) 1 := by positivity
  set η := min (ε / 4) 1
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  have hun := uniform_of_nearBalanced (q := q) (by omega) (f := fun n m => isoProb d (x n) (y n) n m)
    (fun ν hν => isoProb_tendsto hq hd hx hy hν) hη
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < ε / 8 :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  have hθ0 : 0 ≤ θ := hθ ▸ (Real.exp_pos _).le
  filter_upwards [hun, hz.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity), hsmall, hx0,
    hy0, eventually_gt_atTop 0] with n h1 h2 h3 hxn hyn hn0 σ hσ S
  rw [← hθ] at h1
  have hp1 (w : Fin n) : |isoProb d (x n) (y n) n (classSize σ (σ w)) - θ| < η :=
    h1 _ (balanced_classSize hσ _)
  set E := edgeExp (slots n d) (edgeProb (x n) (y n) σ)
  have hexp : E (fun G => (∑ w ∈ S, (isoInd w G - θ)) ^ 2) =
      ∑ w ∈ S, ∑ w' ∈ S, E (fun G => (isoInd w G - θ) * (isoInd w' G - θ)) := by
    simp only [E, sq, Finset.sum_mul_sum, edgeExp_sum]
  have hp := fun e (_ : e ∈ slots n d) => edgeProb_mem hxn.1 hxn.2.le hyn.1 hyn.2.le σ e
  have hθ1 : θ ≤ 2 := by
    by_contra hc
    have h4 := (abs_lt.mp (hp1 ⟨0, hn0⟩)).1
    have : isoProb d (x n) (y n) n (classSize σ (σ ⟨0, hn0⟩)) ≤ 1 := by
      rw [← edgeExp_isoInd hd, ← edgeExp_const (slots n d) (edgeProb (x n) (y n) σ) 1]
      exact edgeExp_mono (fun e he => (hp e he).1) (fun e he => (hp e he).2)
        fun G _ => (isoInd_mem _ G).2
    linarith
  have hpair (w w' : Fin n) : E (fun G => (isoInd w G - θ) * (isoInd w' G - θ)) ≤
      (if w = w' then 4 else 0) + ε / 2 := by
    by_cases hw : w = w'
    · rw [if_pos hw, ← hw]
      have : E (fun G => (isoInd w G - θ) * (isoInd w G - θ)) ≤ 4 := by
        rw [← edgeExp_const (slots n d) (edgeProb (x n) (y n) σ) 4]
        refine edgeExp_mono (fun e he => (hp e he).1) (fun e he => (hp e he).2) fun G _ => ?_
        have := isoInd_mem w G
        nlinarith
      linarith
    · rw [if_neg hw, zero_add]
      have h5 : E (fun G => (isoInd w G - θ) * (isoInd w' G - θ)) =
          E (fun G => isoInd w G * isoInd w' G) - θ * E (isoInd w) - θ * E (isoInd w') +
            θ ^ 2 := by
        have : (fun G : Hypergraph n => (isoInd w G - θ) * (isoInd w' G - θ)) =
            fun G => (isoInd w G * isoInd w' G - θ * isoInd w G - θ * isoInd w' G) + θ ^ 2 := by
          funext G; ring
        rw [this]
        simp only [E, edgeExp_add, edgeExp_sub, edgeExp_const_mul, edgeExp_const]
      have h6 := edgeExp_isoInd_pair hd hxn.1 hxn.2 hyn.1 hyn.2
        (le_add_of_nonneg_right hyn.1 : x n ≤ x n + y n)
        (le_add_of_nonneg_left hxn.1 : y n ≤ x n + y n) σ hw
      rw [h5]
      simp only [E]
      rw [edgeExp_isoInd hd, edgeExp_isoInd hd]
      have h7 := hp1 w
      have h8 := hp1 w'
      set A := isoProb d (x n) (y n) n (classSize σ (σ w))
      set B := isoProb d (x n) (y n) n (classSize σ (σ w'))
      have h9 : |(A - θ) * (B - θ)| ≤ η * 1 := by
        rw [abs_mul]
        exact mul_le_mul h7.le (h8.le.trans hη1) (abs_nonneg _) hη.le
      have h10 := (abs_le.mp h6).2
      have h11 := (abs_le.mp h9).2
      nlinarith
  rw [hexp]
  have hSn : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  calc
    _ ≤ ∑ w ∈ S, ∑ w' ∈ S, ((if w = w' then (4 : ℝ) else 0) + ε / 2) :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => hpair w w'
    _ = 4 * S.card + S.card ^ 2 * (ε / 2) := by
      rw [Finset.sum_congr rfl fun w hw => by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hw, Finset.sum_const, nsmul_eq_mul]]
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * n + n ^ 2 * (ε / 2) := by gcongr
    _ ≤ ε * n ^ 2 := by
      rw [div_lt_iff₀ hn'] at h3
      have := mul_le_mul_of_nonneg_right h3.le hn'.le
      nlinarith

theorem modelExp_add (x y : ℝ) (F F' : (Fin n → Fin q) → Hypergraph n → ℝ) :
    modelExp q d x y (fun σ G => F σ G + F' σ G) = modelExp q d x y F + modelExp q d x y F' := by
  unfold modelExp
  rw [← add_div, ← Finset.sum_add_distrib]
  simp only [edgeExp_add]

theorem modelExp_const_mul (x y c : ℝ) (F : (Fin n → Fin q) → Hypergraph n → ℝ) :
    modelExp q d x y (fun σ G => c * F σ G) = c * modelExp q d x y F := by
  unfold modelExp
  simp only [edgeExp_const_mul]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem modelExp_sum {ι : Type*} (T : Finset ι) (x y : ℝ)
    (F : ι → (Fin n → Fin q) → Hypergraph n → ℝ) :
    modelExp q d x y (fun σ G => ∑ i ∈ T, F i σ G) = ∑ i ∈ T, modelExp q d x y (F i) := by
  unfold modelExp
  simp only [edgeExp_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem modelExp_le_of_forall {x y B : ℝ} (hB : 0 ≤ B)
    {F : (Fin n → Fin q) → Hypergraph n → ℝ}
    (h : ∀ σ, Balanced σ → edgeExp (slots n d) (edgeProb x y σ) (F σ) ≤ B) :
    modelExp q d x y F ≤ B := by
  unfold modelExp
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB ?_
  calc _ ≤ ∑ _σ ∈ balancedLabelings n q, B :=
        Finset.sum_le_sum fun σ hσ => h σ (by simpa [balancedLabelings] using hσ)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem balancedLabelings_nonempty (hq : 0 < q) (n : ℕ) : (balancedLabelings n q).Nonempty := by
  refine ⟨fun v => ⟨v.val % q, Nat.mod_lt _ hq⟩, ?_⟩
  have h (r : Fin q) : classSize (fun v : Fin n => (⟨v.val % q, Nat.mod_lt _ hq⟩ : Fin q)) r =
      n / q + if r.val < n % q then 1 else 0 := by
    have h1 := Nat.count_modEq_card n hq r.val
    rw [Nat.mod_eq_of_lt r.isLt] at h1
    rw [← h1, Nat.count_eq_card_filter_range]
    unfold classSize
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_univ, true_and, Fin.ext_iff] at hv
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨v.isLt, by rw [Nat.ModEq, hv, Nat.mod_eq_of_lt r.isLt]⟩
    · intro v _ w _ hvw; exact Fin.ext hvw
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_univ, true_and, Fin.ext_iff]
      have := hv.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] at this
  simp only [balancedLabelings, Finset.mem_filter, mem_univ, true_and]
  intro r r'
  rw [h, h]
  split_ifs <;> omega

/-- If the isolated reservoir is not good, one of the fluctuations is linear in `n`. -/
theorem fluctuation_of_not_good (hq : 0 < q) {θ δ c : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hc0 : 0 ≤ c) (hc : c < 1) (j : ℕ) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ (σ : Fin n → Fin q) (G : Hypergraph n),
      ¬ ReservoirGood (firstVertices n ⌊δ * n⌋₊) c j σ G →
      η * n ^ 2 ≤ (∑ r, (∑ w ∈ (firstVertices n ⌊δ * n⌋₊).filter (fun w => σ w = r),
          (isoInd w G - θ)) ^ 2) +
        ∑ r, ∑ t, (∑ w ∈ firstVertices n ⌊δ * n⌋₊,
          ((if σ w = r then (1 : ℝ) else 0) - if σ w = t then 1 else 0)) ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set κ := θ * δ / (2 * q) with hκ
  have hκ0 : 0 < κ := by positivity
  have hc' : 0 < 1 - c := by linarith
  set ξ := (1 - c) * κ / 8 with hξ
  have hξ0 : 0 < ξ := by positivity
  have hξκ : ξ ≤ κ / 8 := by rw [hξ]; nlinarith
  refine ⟨ξ ^ 2, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * θ / (q * κ)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (j : ℝ) / ((1 - c) * κ)),
    eventually_gt_atTop 0] with n hn1 hn2 hn0 σ G hbad
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  by_contra hlt
  push Not at hlt
  apply hbad
  set R := firstVertices n ⌊δ * n⌋₊
  set A := ∑ r, (∑ w ∈ R.filter (fun w => σ w = r), (isoInd w G - θ)) ^ 2
  set B := ∑ r, ∑ t, (∑ w ∈ R,
    ((if σ w = r then (1 : ℝ) else 0) - if σ w = t then 1 else 0)) ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => sq_nonneg _
  let X (r : Fin q) : ℝ := (((isolated R G).filter fun w => σ w = r).card : ℝ)
  let Y (r : Fin q) : ℝ := ((R.filter fun w => σ w = r).card : ℝ)
  have hYs (r : Fin q) : Y r = ∑ w ∈ R, if σ w = r then (1 : ℝ) else 0 := by
    simp only [Y, Finset.card_filter]; push_cast; rfl
  have hX (r : Fin q) : |X r - θ * Y r| ≤ ξ * n := by
    have h1 : X r - θ * Y r = ∑ w ∈ R.filter (fun w => σ w = r), (isoInd w G - θ) := by
      simp only [X, Y]
      rw [isolated_class_card, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 : (X r - θ * Y r) ^ 2 ≤ A := by
      rw [h1]
      exact Finset.single_le_sum (f := fun r => (∑ w ∈ R.filter (fun w => σ w = r),
        (isoInd w G - θ)) ^ 2) (fun r _ => sq_nonneg _) (mem_univ r)
    exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have hD (r t : Fin q) : |Y r - Y t| ≤ ξ * n := by
    have h2 : (Y r - Y t) ^ 2 ≤ B := by
      rw [hYs, hYs, ← Finset.sum_sub_distrib]
      refine le_trans ?_ (Finset.single_le_sum (f := fun r => ∑ t, (∑ w ∈ R,
        ((if σ w = r then (1 : ℝ) else 0) - if σ w = t then 1 else 0)) ^ 2)
        (fun r _ => Finset.sum_nonneg fun t _ => sq_nonneg _) (mem_univ r))
      exact Finset.single_le_sum (f := fun t => (∑ w ∈ R,
        ((if σ w = r then (1 : ℝ) else 0) - if σ w = t then 1 else 0)) ^ 2)
        (fun t _ => sq_nonneg _) (mem_univ t)
    exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have hYsum : ∑ t, Y t = ⌊δ * n⌋₊ := by
    have h1 : R.card = ⌊δ * n⌋₊ := firstVertices_card (by
      have : ⌊δ * (n : ℝ)⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono (by nlinarith)
      simpa using this)
    simp only [Y]
    rw [← h1]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := σ) (s := R) (t := univ)
      (fun _ _ => by simp)).symm
  have hfl : δ * n - 1 ≤ (⌊δ * n⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hY (r : Fin q) : (δ * n - 1) / q - ξ * n ≤ Y r := by
    have h1 : ∑ t, Y t ≤ ∑ _t : Fin q, (Y r + ξ * n) :=
      Finset.sum_le_sum fun t _ => by linarith [(abs_le.mp (hD t r)).2]
    rw [hYsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [sub_le_iff_le_add, div_le_iff₀ hq']
    linarith
  rw [div_le_iff₀ (by positivity)] at hn1 hn2
  have hXlow (r : Fin q) : κ * n ≤ X r := by
    have h1 := (abs_le.mp (hX r)).1
    have h2 := mul_le_mul_of_nonneg_left (hY r) hθ.le
    have h3 : θ * ((δ * n - 1) / q) = 2 * κ * n - θ / q := by rw [hκ]; field_simp
    have h4 : θ / q ≤ κ * n / 4 := by
      rw [div_le_iff₀ hq']; linarith
    have h5 : θ * (ξ * n) ≤ ξ * n := mul_le_of_le_one_left (by positivity) hθ1
    have h6 : ξ * n ≤ κ / 8 * n := mul_le_mul_of_nonneg_right hξκ hn'.le
    have h7 : 0 ≤ κ * n := by positivity
    linarith
  intro r t
  have h1 := hXlow r
  have hj : 2 * (j : ℝ) ≤ (1 - c) * (κ * n) / 2 := by linarith
  have hκn : 0 ≤ κ * n := by positivity
  have h7 : (1 - c) * (κ * n) ≤ κ * n := mul_le_of_le_one_left hκn (by linarith)
  refine ⟨?_, ?_⟩
  · have : (j : ℝ) ≤ X r := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact Nat.cast_le.mp this
  · change c * (X t + j) ≤ X r - j
    have h2 := (abs_le.mp (hX r)).1
    have h3 := (abs_le.mp (hX t)).2
    have h4 := (abs_le.mp (hD t r)).2
    have h5 : θ * (Y t - Y r) ≤ ξ * n :=
      (mul_le_mul_of_nonneg_left h4 hθ.le).trans (mul_le_of_le_one_left (by positivity) hθ1)
    have h6 : X t ≤ X r + 3 * (ξ * n) := by nlinarith
    have h8 : c * (X t + j) ≤ c * X r + 3 * (ξ * n) + j := by
      have h9 := mul_le_mul_of_nonneg_left (add_le_add_left h6 (j : ℝ)) hc0
      have h10 : c * (3 * (ξ * n) + j) ≤ 1 * (3 * (ξ * n) + j) :=
        mul_le_mul_of_nonneg_right hc.le (by positivity)
      nlinarith
    have h9 := mul_le_mul_of_nonneg_left h1 hc'.le
    have h10 : 3 * (ξ * n) = 3 / 8 * ((1 - c) * (κ * n)) := by rw [hξ]; ring
    linarith

/-- The isolated reservoir is good with probability tending to one. -/
theorem reservoir_bad_tendsto (hq : 2 ≤ q) (hd : 2 ≤ d) {x y : ℕ → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hy : Tendsto (fun n => slotDegree n d * y n) atTop (𝓝 β))
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < 1) (hy0 : ∀ᶠ n in atTop, 0 ≤ y n ∧ y n < 1)
    {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc0 : 0 ≤ c) (hc : c < 1) (j : ℕ) :
    Tendsto (fun n => modelExp q d (x n) (y n) (fun σ G => open Classical in
      if ReservoirGood (firstVertices n ⌊δ * n⌋₊) c j σ G then 0 else 1)) atTop (𝓝 0) := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set θ := Real.exp (-(α * (1 / (q : ℝ)) ^ (d - 1) + β * (1 - (1 / (q : ℝ)) ^ (d - 1)))) with hθ
  have hp1 : (1 / (q : ℝ)) ^ (d - 1) ≤ 1 := pow_le_one₀ (by positivity) (by
    rw [div_le_one hq']; exact_mod_cast (by omega : 1 ≤ q))
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ ≤ 1 := by
    rw [hθ, Real.exp_le_one_iff, neg_nonpos]
    have := mul_nonneg hβ (sub_nonneg.mpr hp1)
    positivity
  obtain ⟨η, hη, hfl⟩ := fluctuation_of_not_good (q := q) (by omega) hθ0 hθ1 hδ hδ1 hc0 hc j
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ n : ℕ in atTop, 3 * (q : ℝ) ^ 2 / η * (1 / n) < ε / 4 := by
    have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (3 * (q : ℝ) ^ 2 / η)
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hfl, isolated_second_moment hq hd hx hy hx0 hy0 hθ
    (show 0 < ε * η / (4 * q) by positivity), hx0, hy0, hsmall, eventually_ge_atTop 2]
    with n h1 h2 hxn hyn h3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set R := firstVertices n ⌊δ * n⌋₊
  let F1 (σ : Fin n → Fin q) (G : Hypergraph n) : ℝ :=
    ∑ r, (∑ w ∈ R.filter (fun w => σ w = r), (isoInd w G - θ)) ^ 2
  let F2 (σ : Fin n → Fin q) (_ : Hypergraph n) : ℝ := ∑ r, ∑ t, (∑ w ∈ R,
    ((if σ w = r then (1 : ℝ) else 0) - if σ w = t then 1 else 0)) ^ 2
  have hnn : 0 ≤ modelExp q d (x n) (y n) (fun σ G =>
      if ReservoirGood R c j σ G then 0 else 1) := by
    have : modelExp q d (x n) (y n) (fun (σ : Fin n → Fin q) G => 0) ≤ _ :=
      modelExp_mono (F' := fun σ G => if ReservoirGood R c j σ G then 0 else 1)
        hxn.1 hxn.2.le hyn.1 hyn.2.le (fun σ G _ _ _ => by split_ifs <;> norm_num)
    refine le_trans (le_of_eq ?_) this
    simp [modelExp, edgeExp_const]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle : modelExp q d (x n) (y n) (fun σ G => if ReservoirGood R c j σ G then 0 else 1) ≤
      1 / (η * n ^ 2) * (modelExp q d (x n) (y n) F1 + modelExp q d (x n) (y n) F2) := by
    rw [← modelExp_add, ← modelExp_const_mul]
    refine modelExp_mono hxn.1 hxn.2.le hyn.1 hyn.2.le fun σ G _ _ _ => ?_
    have h0 : 0 ≤ F1 σ G + F2 σ G :=
      add_nonneg (Finset.sum_nonneg fun r _ => sq_nonneg _)
        (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => sq_nonneg _)
    by_cases hg : ReservoirGood R c j σ G
    · simp only [hg, if_true]
      exact mul_nonneg (by positivity) h0
    · simp only [hg, if_false]
      rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact h1 σ G hg
  have hF1 : modelExp q d (x n) (y n) F1 ≤ q * (ε * η / (4 * q) * n ^ 2) := by
    refine modelExp_le_of_forall (by positivity) fun σ hσ => ?_
    simp only [F1, edgeExp_sum]
    calc _ ≤ ∑ _r : Fin q, ε * η / (4 * q) * (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun r _ => h2 σ hσ _
      _ = _ := by simp
  have hF2 : modelExp q d (x n) (y n) F2 ≤ q ^ 2 * (3 * n) := by
    have hrt (r t : Fin q) : modelExp q d (x n) (y n) (fun σ _ => (∑ w ∈ R,
        ((if σ w = r then (1 : ℝ) else 0) - if σ w = t then 1 else 0)) ^ 2) ≤ 3 * n := by
      unfold modelExp
      simp only [edgeExp_const]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
      refine (contrast_second_moment hn
        (fun s => (if s = r then (1 : ℝ) else 0) - if s = t then 1 else 0)
        (fun s => by split_ifs <;> norm_num) (fun σ hσ => ?_) R).trans ?_
      · have hb : Balanced σ := by simpa [balancedLabelings] using hσ
        have hcl (s : Fin q) : ∑ w, (if σ w = s then (1 : ℝ) else 0) = classSize σ s := by
          simp [classSize]
        rw [Finset.sum_sub_distrib, hcl, hcl, abs_le]
        have h4 : (classSize σ r : ℝ) ≤ classSize σ t + 1 := by exact_mod_cast hb r t
        have h5 : (classSize σ t : ℝ) ≤ classSize σ r + 1 := by exact_mod_cast hb t r
        constructor <;> linarith
      · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
    simp only [F2, modelExp_sum]
    calc _ ≤ ∑ _r : Fin q, ∑ _t : Fin q, 3 * (n : ℝ) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => hrt r t
      _ = _ := by simp; ring
  calc _ ≤ _ := hle
    _ ≤ 1 / (η * n ^ 2) * (q * (ε * η / (4 * q) * n ^ 2) + q ^ 2 * (3 * n)) :=
      mul_le_mul_of_nonneg_left (add_le_add hF1 hF2) (by positivity)
    _ = ε / 4 + 3 * (q : ℝ) ^ 2 / η * (1 / n) := by field_simp
    _ < ε := by linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
