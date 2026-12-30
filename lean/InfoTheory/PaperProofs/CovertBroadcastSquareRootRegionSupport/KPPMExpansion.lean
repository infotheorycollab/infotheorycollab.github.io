import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ConicDuality

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section KPPMExpansion

variable {Y Y1 Y2 Z : Type*} [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- The `K`-letter pulse-position modulation (`K`-PPM) distribution on `{false, true}^K`,
    uniform over the `K` weight-1 vectors `e_r := (fun i => i = r)`. -/
noncomputable def kppmDist (K : ℕ) (hK : 0 < K) : ProbDist (Fin K → Bool) where
  pmf w := if ∃ r : Fin K, w = fun i => decide (i = r) then 1 / (K : ℝ) else 0
  nonneg w := by split_ifs <;> positivity
  sum_one := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    let S : Finset (Fin K → Bool) := Finset.univ.image (fun r : Fin K => fun i : Fin K => decide (i = r))
    have hcard : S.card = K := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r1 r2 h
        have h1 := congrFun h r1
        simpa using h1.symm
    have hsum : (∑ w : Fin K → Bool, if ∃ r : Fin K, w = fun i => decide (i = r) then (1 : ℝ) / (K : ℝ) else 0) =
        ∑ _w ∈ S, (1 : ℝ) / (K : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [S, eq_comm]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hKpos.ne']

/-- The Bernoulli(`t`) distribution on `Bool` (`false ↦ 1 - t`, `true ↦ t`). -/
def bernDist (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbDist Bool where
  pmf b := if b then t else 1 - t
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-- Likelihood-ratio deviation `ρ(y) = (W_1(y) - W_0(y)) / W_0(y)` on `supp(W_0)`. -/
noncomputable def lrDev (W : DMC Bool Y) (y : Y) : ℝ :=
  if W.trans false y = 0 then 0 else (W.trans true y - W.trans false y) / W.trans false y

/-- `φ(x) = (1 + x) log(1 + x) - x` for `1 + x > 0`, and `-x` for `1 + x ≤ 0` (continuous at `x = -1`). -/
noncomputable def phiLog (x : ℝ) : ℝ :=
  if 1 + x ≤ 0 then -x else (1 + x) * Real.log (1 + x) - x

/-- Elementary 6th-order Taylor bound: for `|x| ≤ 1/2`,
    `0 ≤ phiLog x - (x^2/2 - x^3/6 + x^4/12 - x^5/20) ≤ x^6 / 15`. -/
lemma phiLog_taylor_bound {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 ≤ phiLog x - (x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20) ∧
    phiLog x - (x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20) ≤ x ^ 6 / 15 := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1x : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (0 : ℝ) < 1 + t := fun t ht => by linarith [ht.1]
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - (t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 12 - t ^ 5 / 20)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  let g'' : ℝ → ℝ := fun t => t ^ 4 / (1 + t)
  have hphi_eq : phiLog x - (x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20) = g x := by
    unfold phiLog; rw [if_neg (by linarith)]
  rw [hphi_eq]
  have hdg : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g (g' t) t := fun t ht => by
    have hpos : 1 + t ≠ 0 := (h1x t ht).ne'
    have h1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ha.log hpos
      exact ha.mul hb
    have h2 : HasDerivAt (fun s : ℝ => s + (s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 12 - s ^ 5 / 20))
        (1 + (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)) t := by
      have hp := (((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 12)).sub ((hasDerivAt_pow 5 t).div_const 20))
      exact ((hasDerivAt_id t).add hp).congr_deriv (by simp; ring)
    have hsub := h1.sub h2
    convert hsub using 1
    · funext s; dsimp [g]; ring
    · dsimp [g']; field_simp [hpos]; ring
  have hdg' : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g' (g'' t) t := fun t ht => by
    have hpos : 1 + t ≠ 0 := (h1x t ht).ne'
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log hpos
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4) (1 - t + t ^ 2 - t ^ 3) t := by
      have hp := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4))
      exact hp.congr_deriv (by simp)
    convert h1.sub h2 using 1
    dsimp [g'']; field_simp [hpos]; ring
  have hg''_nn : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ g'' t := fun t ht =>
    div_nonneg (by positivity) (h1x t ht).le
  have hg''_le : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g'' t ≤ 2 * t ^ 4 := fun t ht => by
    dsimp [g'']
    rw [div_le_iff₀ (h1x t ht)]
    have h12 : (1 / 2 : ℝ) ≤ 1 + t := by linarith [ht.1]
    nlinarith [pow_nonneg (sq_nonneg t) 2, show (t ^ 2) ^ 2 = t ^ 4 by ring]
  have hg'_mono : MonotoneOn g' (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hdg' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdg' t (interior_subset ht)).deriv]; exact hg''_nn t (interior_subset ht))
  have hupper'_mono : MonotoneOn (fun t => 2 * t ^ 5 / 5 - g' t) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (by fun_prop : Continuous (fun s : ℝ => 2 * s ^ 5 / 5)).continuousAt.continuousWithinAt.sub
        (hdg' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (((hasDerivAt_pow 5 t).const_mul 2).div_const 5).differentiableAt.differentiableWithinAt.sub
        (hdg' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hd : HasDerivAt (fun s : ℝ => 2 * s ^ 5 / 5 - g' s) (2 * t ^ 4 - g'' t) t := by
          have h1 : HasDerivAt (fun s : ℝ => 2 * s ^ 5 / 5) (2 * t ^ 4) t := by
            convert (((hasDerivAt_pow 5 t).const_mul 2).div_const 5) using 1; norm_num; ring
          exact h1.sub (hdg' t (interior_subset ht))
        rw [hd.deriv]; linarith [hg''_le t (interior_subset ht)])
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  by_cases hx0 : 0 ≤ x
  · -- `0 ≤ x ≤ 1/2`: `0 ≤ g'(t) ≤ 2 t^5 / 5` on `[0, 1/2]`
    have hlow_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hdg t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hdg t ⟨by linarith [ht'.1], ht'.2⟩).deriv]
          have := hg'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht'.1], ht'.2⟩ ht'.1
          linarith [hg'0])
    have hhi_mono : MonotoneOn (fun t => t ^ 6 / 15 - g t) (Set.Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (by fun_prop : Continuous (fun s : ℝ => s ^ 6 / 15)).continuousAt.continuousWithinAt.sub
          (hdg t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => ((hasDerivAt_pow 6 t).div_const 15).differentiableAt.differentiableWithinAt.sub
          (hdg t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          have hd : HasDerivAt (fun s : ℝ => s ^ 6 / 15 - g s) (2 * t ^ 5 / 5 - g' t) t := by
            have h1 : HasDerivAt (fun s : ℝ => s ^ 6 / 15) (2 * t ^ 5 / 5) t := by
              convert (hasDerivAt_pow 6 t).div_const 15 using 1; norm_num; ring
            exact h1.sub (hdg t ⟨by linarith [ht'.1], ht'.2⟩)
          rw [hd.deriv]
          have := hupper'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht'.1], ht'.2⟩ ht'.1
          simp only [zero_pow (by norm_num : 5 ≠ 0), mul_zero, zero_div, hg'0, sub_zero] at this
          exact this)
    have h1 := hlow_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_hi⟩ hx0
    have h2 := hhi_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_hi⟩ hx0
    simp only [hg0, zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero] at h1 h2
    exact ⟨h1, by linarith⟩
  · -- `-1/2 ≤ x < 0`: `2 t^5 / 5 ≤ g'(t) ≤ 0` on `[-1/2, 0]`
    push Not at hx0
    have hlow_anti : AntitoneOn g (Set.Icc (-(1 / 2 : ℝ)) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (hdg t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hdg t ⟨ht'.1, by linarith [ht'.2]⟩).deriv]
          have := hg'_mono ⟨ht'.1, by linarith [ht'.2]⟩ ⟨by norm_num, by norm_num⟩ ht'.2
          linarith [hg'0])
    have hhi_anti : AntitoneOn (fun t => t ^ 6 / 15 - g t) (Set.Icc (-(1 / 2 : ℝ)) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (by fun_prop : Continuous (fun s : ℝ => s ^ 6 / 15)).continuousAt.continuousWithinAt.sub
          (hdg t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht => ((hasDerivAt_pow 6 t).div_const 15).differentiableAt.differentiableWithinAt.sub
          (hdg t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          have hd : HasDerivAt (fun s : ℝ => s ^ 6 / 15 - g s) (2 * t ^ 5 / 5 - g' t) t := by
            have h1 : HasDerivAt (fun s : ℝ => s ^ 6 / 15) (2 * t ^ 5 / 5) t := by
              convert (hasDerivAt_pow 6 t).div_const 15 using 1; norm_num; ring
            exact h1.sub (hdg t ⟨ht'.1, by linarith [ht'.2]⟩)
          rw [hd.deriv]
          have := hupper'_mono ⟨ht'.1, by linarith [ht'.2]⟩ ⟨by norm_num, by norm_num⟩ ht'.2
          simp only [zero_pow (by norm_num : 5 ≠ 0), mul_zero, zero_div, hg'0, sub_zero] at this
          exact this)
    have h1 := hlow_anti ⟨hx_lo, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le
    have h2 := hhi_anti ⟨hx_lo, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le
    simp only [hg0, zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero] at h1 h2
    exact ⟨h1, by linarith⟩

set_option maxHeartbeats 400000 in
/-- Single-channel `K`-PPM expansion: for any binary-input DMC `W : DMC Bool Y` with `W_1 ≪ W_0`,
    `D^{(K)}(p^{(K)}) - D^{(1)}(Bern(1/K)) / (1/K) = (χ²(W_1 ‖ W_0))² / (4 K²) + O(K⁻³)`. -/
lemma single_channel_kppm_expansion (W : DMC Bool Y) (hac : AbsCont (dmcRow W true) (dmcRow W false)) :
    ∃ C > 0, ∀ (K : ℕ) (hK : 0 < K),
      |klNats (outDist (W.power K) (kppmDist K hK)) (Bridge.iidDist (dmcRow W false) K) -
       (K : ℝ) * klNats (outDist W (bernDist (1 / (K : ℝ)) (by positivity) (by
          rw [div_le_one (Nat.cast_pos.mpr hK)]; exact_mod_cast hK))) (dmcRow W false) -
       (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / (4 * (K : ℝ) ^ 2)| ≤ C / (K : ℝ) ^ 3 := by
  let Q0 := dmcRow W false
  let ρ := lrDev W
  have hmean0 : (∑ y : Y, Q0.pmf y * ρ y) = 0 := by
    have h1 : ∀ y : Y, Q0.pmf y * ρ y = W.trans true y - W.trans false y := fun y => by
      dsimp only [Q0, dmcRow, ρ, lrDev]
      split_ifs with h0
      · rw [h0, zero_mul, show W.trans true y = 0 from hac y h0, sub_self]
      · field_simp [h0]
    simp_rw [h1, Finset.sum_sub_distrib, W.sum_one, sub_self]
  have hchi2 : (∑ y : Y, Q0.pmf y * ρ y ^ 2) = chi2 (dmcRow W true) (dmcRow W false) := by
    simp only [chi2, Q0, dmcRow, ρ, lrDev]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : W.trans false y = 0
    · simp [h0]
    · have hpos : 0 < W.trans false y := lt_of_le_of_ne (W.nonneg false y) (Ne.symm h0)
      simp only [h0, ↓reduceIte, not_le.mpr hpos]
      field_simp [h0]
  set κ3 := ∑ y : Y, Q0.pmf y * ρ y ^ 3
  set M := (∑ y : Y, |ρ y|) + 1
  have hM_pos : 0 < M := by positivity
  have hρ_bd : ∀ y : Y, |ρ y| ≤ M := fun y =>
    (Finset.single_le_sum (fun y' _ => abs_nonneg (ρ y')) (Finset.mem_univ y)).trans (by linarith)
  have hpoint_phi : ∀ (p q s : ℝ), 0 ≤ q → p = q * (1 + s) →
      (if p ≤ 0 then 0 else p * Real.log (p / q)) - q * s = q * phiLog s := by
    intro p q s hq hp
    subst hp
    unfold phiLog
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      split_ifs with h1 h2 h3
      · ring
      · exfalso; exact h1.not_gt (mul_pos hqpos (not_le.mp h2))
      · exfalso; exact h1 (mul_nonpos_of_nonneg_of_nonpos hq h3)
      · rw [mul_div_cancel_left₀ _ hqpos.ne']; ring
  -- Express `D^{(K)}(p^{(K)}) = E[phiLog(S_K)]` and `D^{(1)}(Bern(1/K)) = E[phiLog(ρ / K)]`
  have hDK_eq : ∀ (K : ℕ) (hK : 0 < K),
      klNats (outDist (W.power K) (kppmDist K hK)) (Bridge.iidDist Q0 K) =
      ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hout_eq : ∀ y : Fin K → Y,
        (outDist (W.power K) (kppmDist K hK)).pmf y =
        (Bridge.iidDist Q0 K).pmf y * (1 + (1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) := by
      intro y
      simp only [outDist_pmf, kppmDist, Bridge.iidDist, DMC.power, Q0, dmcRow]
      let S : Finset (Fin K → Bool) := Finset.univ.image (fun r : Fin K => fun i : Fin K => decide (i = r))
      have hinj : Function.Injective (fun r : Fin K => fun i : Fin K => decide (i = r)) := fun r1 r2 h => by
        have h1 := congrFun h r1; simpa using h1.symm
      have hsum_S : (∑ w : Fin K → Bool, (if ∃ r : Fin K, w = fun i => decide (i = r) then (1 : ℝ) / (K : ℝ) else 0) *
            ∏ i : Fin K, W.trans (w i) (y i)) =
          (1 / (K : ℝ)) * ∑ r : Fin K, ∏ i : Fin K, W.trans (decide (i = r)) (y i) := by
        have h1 : (∑ w : Fin K → Bool, (if ∃ r : Fin K, w = fun i => decide (i = r) then (1 : ℝ) / (K : ℝ) else 0) *
              ∏ i : Fin K, W.trans (w i) (y i)) =
            ∑ w ∈ S, (1 / (K : ℝ)) * ∏ i : Fin K, W.trans (w i) (y i) := by
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun w : Fin K → Bool => ∃ r : Fin K, w = fun i => decide (i = r)) = S := by
            ext w; simp [S, eq_comm]
          rw [hfilt]
        rw [h1, Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum]
      rw [hsum_S]
      have hterm : ∀ r : Fin K,
          (∏ i : Fin K, W.trans (decide (i = r)) (y i)) =
          (∏ i : Fin K, W.trans false (y i)) * (1 + ρ (y r)) := fun r => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        have hrest : (∏ i ∈ Finset.univ.erase r, W.trans (decide (i = r)) (y i)) =
            ∏ i ∈ Finset.univ.erase r, W.trans false (y i) :=
          Finset.prod_congr rfl fun i hi => by rw [decide_eq_false (Finset.ne_of_mem_erase hi)]
        rw [decide_eq_true rfl, hrest]
        dsimp only [ρ, lrDev]
        split_ifs with h0
        · rw [h0, show W.trans true (y r) = 0 from hac (y r) h0]; ring
        · field_simp [h0]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hKpos.ne']
    rw [klNats_eq_sum]
    have hmean_SK : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) = 0 := by
      have h1 : ∀ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) =
          (1 / (K : ℝ)) * ∑ r : Fin K, (Bridge.iidDist Q0 K).pmf y * ρ (y r) := fun y => by
        rw [← mul_assoc, mul_comm _ (1 / (K : ℝ)), mul_assoc, Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum, mul_eq_zero]; right
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      -- Marginal of `iidDist Q0 K` at coordinate `r` is `Q0`!
      let e := coordSplitEquiv Y r
      rw [Fintype.sum_equiv e _ (fun p => (Bridge.iidDist Q0 K).pmf (e.symm p) * ρ p.1)
        (fun y => by rw [Equiv.symm_apply_apply]; rfl)]
      rw [Fintype.sum_prod_type]
      have hfac : ∀ (yr : Y) (rest : { j : Fin K // j ≠ r } → Y),
          (Bridge.iidDist Q0 K).pmf (e.symm (yr, rest)) = Q0.pmf yr * ∏ j : { j : Fin K // j ≠ r }, Q0.pmf (rest j) := by
        intro yr rest; simp only [Bridge.iidDist]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        congr 1
        · simp [e, coordSplitEquiv]
        · refine Finset.prod_bij (fun (i : Fin K) (hi : i ∈ Finset.univ.erase r) => ⟨i, Finset.ne_of_mem_erase hi⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun i hi => by simp [e, coordSplitEquiv, Finset.ne_of_mem_erase hi])
      simp_rw [hfac, mul_assoc, ← Finset.mul_sum]
      have hsum_rest : (∑ rest : { j : Fin K // j ≠ r } → Y, ∏ j : { j : Fin K // j ≠ r }, Q0.pmf (rest j)) = 1 := by
        rw [← Fintype.prod_sum]; simp [Q0.sum_one]
      have hpull : ∀ yr : Y, (∑ rest : { j : Fin K // j ≠ r } → Y, (∏ j, Q0.pmf (rest j)) * ρ yr) = ρ yr := fun yr => by
        rw [← Finset.sum_mul, hsum_rest, one_mul]
      simp_rw [hpull]; exact hmean0
    have hsub : (∑ y : Fin K → Y,
        if (outDist (W.power K) (kppmDist K hK)).pmf y ≤ 0 then 0
        else (outDist (W.power K) (kppmDist K hK)).pmf y *
          Real.log ((outDist (W.power K) (kppmDist K hK)).pmf y / (Bridge.iidDist Q0 K).pmf y)) =
        (∑ y : Fin K → Y,
          if (outDist (W.power K) (kppmDist K hK)).pmf y ≤ 0 then 0
          else (outDist (W.power K) (kppmDist K hK)).pmf y *
            Real.log ((outDist (W.power K) (kppmDist K hK)).pmf y / (Bridge.iidDist Q0 K).pmf y)) -
        (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) := by
      rw [hmean_SK, sub_zero]
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ =>
      hpoint_phi _ _ _ ((Bridge.iidDist Q0 K).nonneg y) (hout_eq y)
  -- Single-letter Bernoulli(`1/K`) divergence: `D^{(1)}(Bern(1/K)) = E[phiLog(ρ / K)]`
  have hD1_eq : ∀ (K : ℕ) (hK : 0 < K),
      klNats (outDist W (bernDist (1 / (K : ℝ)) (by positivity) (by
        rw [div_le_one (Nat.cast_pos.mpr hK)]; exact_mod_cast hK))) Q0 =
      ∑ y : Y, Q0.pmf y * phiLog (ρ y / (K : ℝ)) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    set bK := bernDist (1 / (K : ℝ)) (by positivity) (by rw [div_le_one (Nat.cast_pos.mpr hK)]; exact_mod_cast hK)
    have hout1 : ∀ y : Y, (outDist W bK).pmf y = Q0.pmf y * (1 + ρ y / (K : ℝ)) := fun y => by
      simp only [outDist_pmf, bK, bernDist, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Q0, dmcRow, ρ, lrDev]
      split_ifs with h0
      · rw [h0, show W.trans true y = 0 from hac y h0]; ring
      · field_simp [h0]; ring
    have hmean1 : (∑ y : Y, Q0.pmf y * (ρ y / (K : ℝ))) = 0 := by
      have : (∑ y : Y, Q0.pmf y * (ρ y / (K : ℝ))) = (∑ y : Y, Q0.pmf y * ρ y) / (K : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [this, hmean0, zero_div]
    rw [klNats_eq_sum]
    have hsub : (∑ y : Y,
        if (outDist W bK).pmf y ≤ 0 then 0
        else (outDist W bK).pmf y * Real.log ((outDist W bK).pmf y / Q0.pmf y)) =
        (∑ y : Y,
          if (outDist W bK).pmf y ≤ 0 then 0
          else (outDist W bK).pmf y * Real.log ((outDist W bK).pmf y / Q0.pmf y)) -
        (∑ y : Y, Q0.pmf y * (ρ y / (K : ℝ))) := by
      rw [hmean1, sub_zero]
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ =>
      hpoint_phi _ _ _ (Q0.nonneg y) (hout1 y)
  -- Moment helper for i.i.d. `Q0^K`: `E[∏_{j=1}^m ρ(Y_{i_j})]` vanishes whenever some index appears with multiplicity 1!
  have hiid_prod_zero : ∀ {K : ℕ} (f : Fin K → Y → ℝ) (i0 : Fin K),
      (∑ y : Y, Q0.pmf y * f i0 y) = 0 →
      (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ i : Fin K, f i (y i)) = 0 := by
    intro K f i0 hf0
    have h1 : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ i : Fin K, f i (y i)) =
        ∏ i : Fin K, ∑ y : Y, Q0.pmf y * f i y := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Bridge.iidDist, Finset.prod_mul_distrib]
    rw [h1]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) hf0
  have hiid_prod_eq : ∀ {K : ℕ} (f : Fin K → Y → ℝ),
      (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ i : Fin K, f i (y i)) =
      ∏ i : Fin K, ∑ y : Y, Q0.pmf y * f i y := fun f => by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => by simp only [Bridge.iidDist, Finset.prod_mul_distrib]
  -- Helper: expectation of `∏_{t : Fin m} ρ(Y_{idx t})` under `Q0^K`
  have hpow_exp : ∀ {K m : ℕ} (idx : Fin m → Fin K),
      (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ t : Fin m, ρ (y (idx t))) =
      ∏ i : Fin K, ∑ y : Y, Q0.pmf y * (ρ y) ^ ((Finset.univ.filter fun t : Fin m => idx t = i).card) := by
    intro K m idx
    rw [← hiid_prod_eq (fun i y => (ρ y) ^ ((Finset.univ.filter fun t : Fin m => idx t = i).card))]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    -- Group `∏ t : Fin m, ρ (y (idx t))` by `i = idx t`!
    rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => idx t = i), ρ (y (idx t))) =
        ∏ _t ∈ Finset.univ.filter (fun t : Fin m => idx t = i), ρ (y i) :=
      Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [h1, Finset.prod_const]
  -- Exact moments of `S_K = (1/K) ∑_r ρ(Y_r)`!
  have hES2 : ∀ (K : ℕ) (hK : 0 < K),
      (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 2) =
      chi2 (dmcRow W true) (dmcRow W false) / (K : ℝ) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hexp : ∀ y : Fin K → Y, ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 2 =
        (1 / (K : ℝ) ^ 2) * ∑ r1 : Fin K, ∑ r2 : Fin K, ρ (y r1) * ρ (y r2) := fun y => by
      rw [mul_pow, div_pow, one_pow]; congr 1
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hswap : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 2) =
        (1 / (K : ℝ) ^ 2) * ∑ r1 : Fin K, ∑ y : Fin K → Y, ∑ r2 : Fin K, (Bridge.iidDist Q0 K).pmf y * (ρ (y r1) * ρ (y r2)) := by
      simp_rw [hexp, ← mul_assoc, mul_comm _ (1 / (K : ℝ) ^ 2), mul_assoc]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ r1 : Fin K, (∑ y : Fin K → Y, ∑ r2 : Fin K, (Bridge.iidDist Q0 K).pmf y * (ρ (y r1) * ρ (y r2))) =
        chi2 (dmcRow W true) (dmcRow W false) := fun r1 => by
      rw [Finset.sum_comm, Finset.sum_eq_single r1]
      · have h := hpow_exp (K := K) (m := 2) (fun _ => r1)
        have h1 : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * (ρ (y r1) * ρ (y r1))) =
            ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ _t : Fin 2, ρ (y r1) := by
          refine Finset.sum_congr rfl fun y _ => by simp [sq]
        rw [h1, h, Finset.prod_eq_single r1]
        · simp [hchi2]
        · intro i _ hi; simp [Ne.symm hi, Q0.sum_one]
        · intro h; exact absurd (Finset.mem_univ r1) h
      · intro r2 _ hr2
        have h := hpow_exp (K := K) (m := 2) (fun t : Fin 2 => if t = 0 then r1 else r2)
        have h1 : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * (ρ (y r1) * ρ (y r2))) =
            ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ t : Fin 2, ρ (y (if t = 0 then r1 else r2)) := by
          refine Finset.sum_congr rfl fun y _ => by simp [Fin.prod_univ_two]
        rw [h1, h]
        refine Finset.prod_eq_zero (Finset.mem_univ r1) ?_
        have hcard : (Finset.univ.filter fun t : Fin 2 => (if t = 0 then r1 else r2) = r1).card = 1 := by
          have : (Finset.univ.filter fun t : Fin 2 => (if t = 0 then r1 else r2) = r1) = {0} := by
            ext t; fin_cases t <;> simp [hr2, hr2.symm]
          rw [this]; rfl
        have h0 : ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 2 => (if t = 0 then r1 else r2) = r1).card =
            ∑ y : Y, Q0.pmf y * ρ y := by
          refine Finset.sum_congr rfl fun y _ => by rw [hcard, pow_one]
        rw [h0]; exact hmean0
      · intro h; exact absurd (Finset.mem_univ r1) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKpos.ne']
  have hES3 : ∀ (K : ℕ) (hK : 0 < K),
      (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 3) =
      κ3 / (K : ℝ) ^ 2 := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hexp : ∀ y : Fin K → Y, ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 3 =
        (1 / (K : ℝ) ^ 3) * ∑ idx : Fin 3 → Fin K, ∏ t : Fin 3, ρ (y (idx t)) := fun y => by
      rw [mul_pow, div_pow, one_pow]
      have hpow : (∑ r : Fin K, ρ (y r)) ^ 3 = ∏ _t : Fin 3, ∑ r : Fin K, ρ (y r) := by
        simp [Finset.prod_const]
      rw [hpow, Fintype.prod_sum]
    have hswap : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 3) =
        (1 / (K : ℝ) ^ 3) * ∑ idx : Fin 3 → Fin K, ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ t : Fin 3, ρ (y (idx t)) := by
      simp_rw [hexp, ← mul_assoc, mul_comm _ (1 / (K : ℝ) ^ 3), mul_assoc]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    simp_rw [hpow_exp]
    -- Only constant `idx` (where all 3 coordinates equal some `r`) survive; every other `idx` has some fiber of size 1!
    have hzero : ∀ idx : Fin 3 → Fin K, (¬ ∃ r : Fin K, idx = fun _ => r) →
        (∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 3 => idx t = i).card) = 0 := by
      intro idx hnc
      -- Sum of fiber sizes is 3, and no fiber has size 3, so some fiber has size 1!
      have h1 : ∃ i : Fin K, (Finset.univ.filter fun t : Fin 3 => idx t = i).card = 1 := by
        by_contra hall; push Not at hall
        have hsum : ∑ i : Fin K, (Finset.univ.filter fun t : Fin 3 => idx t = i).card = 3 := by
          have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 3)))
            (t := (Finset.univ : Finset (Fin K))) (g := idx)
          simp at this; exact this
        -- Every fiber has card 0 or 2 (can't be ≥ 3 since `hnc`, can't be 1 by `hall`), so sum is even ≠ 3!
        have heven : ∀ i : Fin K, 2 ∣ (Finset.univ.filter fun t : Fin 3 => idx t = i).card := fun i => by
          have hle3 : (Finset.univ.filter fun t : Fin 3 => idx t = i).card ≤ 3 :=
            (Finset.card_filter_le _ _).trans (by simp)
          have hne3 : (Finset.univ.filter fun t : Fin 3 => idx t = i).card ≠ 3 := by
            intro h3; apply hnc; refine ⟨i, funext fun t => ?_⟩
            have heq : (Finset.univ.filter fun t : Fin 3 => idx t = i) = Finset.univ :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [h3])
            have ht : t ∈ Finset.univ.filter (fun t : Fin 3 => idx t = i) := by rw [heq]; exact Finset.mem_univ t
            exact (Finset.mem_filter.mp ht).2
          have hne1 := hall i
          omega
        have hdiv2 : 2 ∣ ∑ i : Fin K, (Finset.univ.filter fun t : Fin 3 => idx t = i).card :=
          Finset.dvd_sum fun i _ => heven i
        rw [hsum] at hdiv2; omega
      obtain ⟨i0, hi0⟩ := h1
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have h0 : (∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t => idx t = i0).card) =
          ∑ y : Y, Q0.pmf y * ρ y := Finset.sum_congr rfl fun y _ => by rw [hi0, pow_one]
      rw [h0]; exact hmean0
    let S : Finset (Fin 3 → Fin K) := Finset.univ.image (fun r : Fin K => fun _ : Fin 3 => r)
    have hsum_S : (∑ idx : Fin 3 → Fin K, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 3 => idx t = i).card) =
        ∑ idx ∈ S, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 3 => idx t = i).card := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot => ?_
      refine hzero idx fun ⟨r, hr⟩ => hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)
    rw [hsum_S, Finset.sum_image (fun r1 _ r2 _ h => congrFun h 0)]
    have hterm : ∀ r : Fin K,
        (∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun _t : Fin 3 => r = i).card) = κ3 := fun r => by
      rw [Finset.prod_eq_single r]
      · simp [κ3]
      · intro i _ hi; simp [Ne.symm hi, Q0.sum_one]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKpos.ne']
  -- 4th moment: `E[S_K^4] = 3 * (K - 1) / K^3 * (χ²)² + κ_4 / K^3`!
  set κ4 := ∑ y : Y, Q0.pmf y * ρ y ^ 4
  have hES4 : ∀ (K : ℕ) (hK : 0 < K),
      (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 4) =
      (3 * ((K : ℝ) - 1) * (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 + κ4) / (K : ℝ) ^ 3 := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hexp : ∀ y : Fin K → Y, ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 4 =
        (1 / (K : ℝ) ^ 4) * ∑ idx : Fin 4 → Fin K, ∏ t : Fin 4, ρ (y (idx t)) := fun y => by
      rw [mul_pow, div_pow, one_pow]
      have hpow : (∑ r : Fin K, ρ (y r)) ^ 4 = ∏ _t : Fin 4, ∑ r : Fin K, ρ (y r) := by
        simp [Finset.prod_const]
      rw [hpow, Fintype.prod_sum]
    have hswap : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 4) =
        (1 / (K : ℝ) ^ 4) * ∑ idx : Fin 4 → Fin K, ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ t : Fin 4, ρ (y (idx t)) := by
      simp_rw [hexp, ← mul_assoc, mul_comm _ (1 / (K : ℝ) ^ 4), mul_assoc]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    simp_rw [hpow_exp]
    -- Partition surviving `idx : Fin 4 → Fin K` (no fiber of size 1) into:
    -- `S4` (all 4 equal, `K` maps, each gives `κ4`) and `S22` (two pairs of distinct values, `3 * K * (K - 1)` maps, each gives `(χ²)²`)!
    let S4 : Finset (Fin 4 → Fin K) := Finset.univ.image (fun r : Fin K => fun _ : Fin 4 => r)
    let S22 : Finset (Fin 4 → Fin K) := Finset.univ.filter fun idx =>
      ∃ r1 r2 : Fin K, r1 ≠ r2 ∧
        (Finset.univ.filter fun t : Fin 4 => idx t = r1).card = 2 ∧
        (Finset.univ.filter fun t : Fin 4 => idx t = r2).card = 2
    have hdisj : Disjoint S4 S22 := by
      rw [Finset.disjoint_left]
      intro idx h4 h22
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h4
      obtain ⟨r1, r2, hne, h1, h2⟩ := (Finset.mem_filter.mp h22).2
      by_cases hr : r = r1
      · subst hr; simp at h1
      · simp [hr] at h1
    have hsurv : ∀ idx : Fin 4 → Fin K, idx ∉ S4 ∪ S22 →
        (∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) = 0 := by
      intro idx hnot
      have h1 : ∃ i : Fin K, (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 1 := by
        by_contra hall; push Not at hall
        have hsum : ∑ i : Fin K, (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 4 := by
          have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 4)))
            (t := (Finset.univ : Finset (Fin K))) (g := idx)
          simp at this; exact this
        -- No fiber has card 1, so each fiber has card 0, 2, 3, or 4. Can't have card 3 (remaining 1 would force card 1).
        -- If some fiber has card 4, `idx ∈ S4`. Otherwise two fibers have card 2, so `idx ∈ S22`!
        by_cases h4 : ∃ i : Fin K, (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 4
        · obtain ⟨i, hi⟩ := h4
          apply hnot; apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, funext fun t => ?_⟩
          have heq : (Finset.univ.filter fun t : Fin 4 => idx t = i) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hi])
          exact ((Finset.mem_filter.mp (heq ▸ Finset.mem_univ t)).2).symm
        · push Not at h4
          -- Some fiber has card ≥ 2 (else all 0, sum = 0 ≠ 4)
          have hex2 : ∃ r1 : Fin K, (Finset.univ.filter fun t : Fin 4 => idx t = r1).card = 2 := by
            by_contra hno2; push Not at hno2
            have hle : ∀ i : Fin K, (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 0 ∨
                (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 3 := fun i => by
              have hle4 : (Finset.univ.filter fun t : Fin 4 => idx t = i).card ≤ 4 :=
                (Finset.card_filter_le _ _).trans (by simp)
              have h1 := hall i; have h2 := hno2 i; have h4i := h4 i; omega
            have h3 : 3 ∣ ∑ i : Fin K, (Finset.univ.filter fun t : Fin 4 => idx t = i).card :=
              Finset.dvd_sum fun i _ => by rcases hle i with h | h <;> simp [h]
            rw [hsum] at h3; omega
          obtain ⟨r1, hr1⟩ := hex2
          -- Remaining sum over `i ≠ r1` is 2, with no fiber of size 1, so some `r2 ≠ r1` has size 2!
          have hrem : ∑ i ∈ Finset.univ.erase r1, (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 2 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r1)] at hsum; omega
          have hex2' : ∃ r2 ∈ Finset.univ.erase r1, (Finset.univ.filter fun t : Fin 4 => idx t = r2).card = 2 := by
            by_contra hno2; push Not at hno2
            have hall0 : ∀ i ∈ Finset.univ.erase r1, (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 0 := fun i hi => by
              have hle : (Finset.univ.filter fun t : Fin 4 => idx t = i).card ≤ 2 :=
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hrem.le
              have h1 := hall i; have h2 := hno2 i hi; omega
            rw [Finset.sum_eq_zero hall0] at hrem; omega
          obtain ⟨r2, hr2_mem, hr2⟩ := hex2'
          apply hnot; apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1, r2, (Finset.ne_of_mem_erase hr2_mem).symm, hr1, hr2⟩
      obtain ⟨i0, hi0⟩ := h1
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have h0 : (∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t => idx t = i0).card) =
          ∑ y : Y, Q0.pmf y * ρ y := Finset.sum_congr rfl fun y _ => by rw [hi0, pow_one]
      rw [h0]; exact hmean0
    have hsplit : (∑ idx : Fin 4 → Fin K, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) =
        (∑ idx ∈ S4, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) +
        (∑ idx ∈ S22, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) := by
      rw [← Finset.sum_union hdisj]
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => hsurv idx hnot
    rw [hsplit]
    have hsum4 : (∑ idx ∈ S4, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) =
        (K : ℝ) * κ4 := by
      rw [Finset.sum_image (fun r1 _ r2 _ h => congrFun h 0)]
      have hterm : ∀ r : Fin K, (∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun _t : Fin 4 => r = i).card) = κ4 := fun r => by
        rw [Finset.prod_eq_single r]
        · simp [κ4]
        · intro i _ hi; simp [Ne.symm hi, Q0.sum_one]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum22 : (∑ idx ∈ S22, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) =
        (S22.card : ℝ) * (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 := by
      have hterm : ∀ idx ∈ S22,
          (∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) =
          (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 := by
        intro idx hidx
        obtain ⟨r1, r2, hne, hr1, hr2⟩ := (Finset.mem_filter.mp hidx).2
        have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 4)))
          (t := (Finset.univ : Finset (Fin K))) (g := idx)
        simp at hsum
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r1),
          ← Finset.mul_prod_erase (Finset.univ.erase r1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r2⟩)]
        have hrest : (∏ i ∈ (Finset.univ.erase r1).erase r2,
            ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin 4 => idx t = i).card) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have h0 : (Finset.univ.filter fun t : Fin 4 => idx t = i).card = 0 := by
            have h1 := Finset.add_sum_erase Finset.univ (fun j => (Finset.univ.filter fun t : Fin 4 => idx t = j).card) (Finset.mem_univ r1)
            have h2 := Finset.add_sum_erase (Finset.univ.erase r1) (fun j => (Finset.univ.filter fun t : Fin 4 => idx t = j).card) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r2⟩)
            have hrem0 : ∑ j ∈ (Finset.univ.erase r1).erase r2, (Finset.univ.filter fun t : Fin 4 => idx t = j).card = 0 := by omega
            have hle := Finset.single_le_sum (f := fun j => (Finset.univ.filter fun t : Fin 4 => idx t = j).card) (fun _ _ => Nat.zero_le _) hi
            omega
          simp [h0, Q0.sum_one]
        rw [hr1, hr2, hchi2, hrest, mul_one, sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    -- Count `S22.card = 3 * K * (K - 1)`: map `(p : {p : Fin K × Fin K // p.1 ≠ p.2}, j : Fin 3)` (choosing partner of `0`!)
    have hcard22 : (S22.card : ℝ) = 3 * (K : ℝ) * ((K : ℝ) - 1) := by
      -- Bijection between `S22` and `{ p : Fin K × Fin K // p.1 ≠ p.2 } × Fin 3`:
      -- `r1 = idx 0`, `j ∈ {0, 1, 2}` chooses which of `{1, 2, 3}` also maps to `r1`, and `r2` is the value on the other two!
      let e22 : ({ p : Fin K × Fin K // p.1 ≠ p.2 } × Fin 3) → (Fin 4 → Fin K) := fun ⟨⟨(r1, r2), _⟩, j⟩ t =>
        if t = 0 ∨ t.1 = j.1 + 1 then r1 else r2
      have hinj : Function.Injective e22 := by
        rintro ⟨⟨⟨r1, r2⟩, hne⟩, j⟩ ⟨⟨⟨r1', r2'⟩, hne'⟩, j'⟩ heq
        have h0 : r1 = r1' := by have := congrFun heq 0; simpa [e22] using this
        subst h0
        have hj : j = j' := by
          by_contra hne_j
          have h1 := congrFun heq ⟨j.1 + 1, by omega⟩
          have hne_val : j.1 + 1 ≠ j'.1 + 1 := fun h => hne_j (Fin.ext (by omega))
          have hne_0 : (⟨j.1 + 1, by omega⟩ : Fin 4) ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
          simp only [e22, hne_0, false_or, true_or, ↓reduceIte, hne_val] at h1
          exact hne' h1
        subst hj
        -- Pick an index `t0 ∈ {1, 2, 3}` with `t0 ≠ j + 1`
        have hex_t : ∃ t0 : Fin 4, t0 ≠ 0 ∧ t0.1 ≠ j.1 + 1 := by
          fin_cases j
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        obtain ⟨t0, ht0_0, ht0_j⟩ := hex_t
        have hr2 : r2 = r2' := by
          have := congrFun heq t0
          simp [e22, ht0_0, ht0_j] at this; exact this
        subst hr2; rfl
      have himg : Finset.univ.image e22 = S22 := by
        ext idx; simp only [Finset.mem_image, Finset.mem_univ, true_and, S22, Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨⟨r1, r2⟩, hne⟩, j⟩, rfl⟩
          refine ⟨r1, r2, hne, ?_, ?_⟩
          · fin_cases j
            · have h : (Finset.univ.filter fun t : Fin 4 => e22 ⟨⟨(r1, r2), hne⟩, 0⟩ t = r1) = {0, 1} := by
                ext t; fin_cases t <;> simp [e22, hne.symm]
              simpa using congrArg Finset.card h
            · have h : (Finset.univ.filter fun t : Fin 4 => e22 ⟨⟨(r1, r2), hne⟩, 1⟩ t = r1) = {0, 2} := by
                ext t; fin_cases t <;> simp [e22, hne.symm]
              simpa using congrArg Finset.card h
            · have h : (Finset.univ.filter fun t : Fin 4 => e22 ⟨⟨(r1, r2), hne⟩, 2⟩ t = r1) = {0, 3} := by
                ext t; fin_cases t <;> simp [e22, hne.symm]
              simpa using congrArg Finset.card h
          · fin_cases j
            · have h : (Finset.univ.filter fun t : Fin 4 => e22 ⟨⟨(r1, r2), hne⟩, 0⟩ t = r2) = {2, 3} := by
                ext t; fin_cases t <;> simp [e22, hne]
              simpa using congrArg Finset.card h
            · have h : (Finset.univ.filter fun t : Fin 4 => e22 ⟨⟨(r1, r2), hne⟩, 1⟩ t = r2) = {1, 3} := by
                ext t; fin_cases t <;> simp [e22, hne]
              simpa using congrArg Finset.card h
            · have h : (Finset.univ.filter fun t : Fin 4 => e22 ⟨⟨(r1, r2), hne⟩, 2⟩ t = r2) = {1, 2} := by
                ext t; fin_cases t <;> simp [e22, hne]
              simpa using congrArg Finset.card h
        · rintro ⟨r1, r2, hne, hr1, hr2⟩
          -- `idx 0` must be `r1` or `r2` (since total fiber size is 4 = 2 + 2)
          have h0_mem : idx 0 = r1 ∨ idx 0 = r2 := by
            by_contra hneither; push Not at hneither
            have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 4)))
              (t := (Finset.univ : Finset (Fin K))) (g := idx)
            simp at hsum
            have h1 := Finset.add_sum_erase Finset.univ (fun j => (Finset.univ.filter fun t : Fin 4 => idx t = j).card) (Finset.mem_univ r1)
            have h2 := Finset.add_sum_erase (Finset.univ.erase r1) (fun j => (Finset.univ.filter fun t : Fin 4 => idx t = j).card) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r2⟩)
            have h0pos : 0 < (Finset.univ.filter fun t : Fin 4 => idx t = idx 0).card :=
              Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
            have hmem_rem : idx 0 ∈ (Finset.univ.erase r1).erase r2 :=
              Finset.mem_erase.mpr ⟨hneither.2, Finset.mem_erase.mpr ⟨hneither.1, Finset.mem_univ _⟩⟩
            have hle := Finset.single_le_sum (f := fun j => (Finset.univ.filter fun t : Fin 4 => idx t = j).card) (fun _ _ => Nat.zero_le _) hmem_rem
            omega
          -- WLOG swap `(r1, r2)` so `idx 0 = a` and other value is `b`
          have hex_ab : ∃ a b : Fin K, a ≠ b ∧ idx 0 = a ∧
              (Finset.univ.filter fun t : Fin 4 => idx t = a).card = 2 ∧
              (Finset.univ.filter fun t : Fin 4 => idx t = b).card = 2 := by
            rcases h0_mem with h | h
            · exact ⟨r1, r2, hne, h, hr1, hr2⟩
            · exact ⟨r2, r1, hne.symm, h, hr2, hr1⟩
          obtain ⟨a, b, hab, h0a, ha2, hb2⟩ := hex_ab
          -- There is a unique `t1 ∈ {1, 2, 3}` with `idx t1 = a`
          have hex_t1 : ∃ t1 : Fin 4, t1 ≠ 0 ∧ idx t1 = a := by
            have hcard_gt1 : 1 < (Finset.univ.filter fun t : Fin 4 => idx t = a).card := by omega
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_gt1
            by_cases hx0 : x = 0
            · exact ⟨y, fun hy0 => hxy (hx0.trans hy0.symm), (Finset.mem_filter.mp hy).2⟩
            · exact ⟨x, hx0, (Finset.mem_filter.mp hx).2⟩
          obtain ⟨t1, ht1_0, ht1_a⟩ := hex_t1
          have ht1_pos : 1 ≤ t1.1 := Nat.pos_of_ne_zero (fun h => ht1_0 (Fin.ext h))
          let j : Fin 3 := ⟨t1.1 - 1, by omega⟩
          refine ⟨⟨⟨(a, b), hab⟩, j⟩, funext fun t => ?_⟩
          -- Every `t` has `idx t = a` iff `t = 0 ∨ t = t1`, else `idx t = b`!
          have hfilt_a : (Finset.univ.filter fun t : Fin 4 => idx t = a) = {0, t1} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0a⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_a⟩
            · rw [ha2, Finset.card_pair ht1_0.symm]
          have hall_ab : ∀ t : Fin 4, idx t = a ∨ idx t = b := by
            intro t; by_contra hno; push Not at hno
            have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 4)))
              (t := (Finset.univ : Finset (Fin K))) (g := idx)
            simp at hsum
            have h1 := Finset.add_sum_erase Finset.univ (fun u => (Finset.univ.filter fun s : Fin 4 => idx s = u).card) (Finset.mem_univ a)
            have h2 := Finset.add_sum_erase (Finset.univ.erase a) (fun u => (Finset.univ.filter fun s : Fin 4 => idx s = u).card) (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
            have hpos : 0 < (Finset.univ.filter fun s : Fin 4 => idx s = idx t).card :=
              Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
            have hmem_rem : idx t ∈ (Finset.univ.erase a).erase b :=
              Finset.mem_erase.mpr ⟨hno.2, Finset.mem_erase.mpr ⟨hno.1, Finset.mem_univ _⟩⟩
            have hle := Finset.single_le_sum (f := fun u => (Finset.univ.filter fun s : Fin 4 => idx s = u).card) (fun _ _ => Nat.zero_le _) hmem_rem
            omega
          dsimp only [e22]
          by_cases ht : t = 0 ∨ t.1 = j.1 + 1
          · rw [if_pos ht]
            rcases ht with rfl | htj
            · exact h0a.symm
            · have : t = t1 := Fin.ext (by dsimp [j] at htj; omega)
              rw [this, ht1_a]
          · rw [if_neg ht]
            have hnot_a : idx t ≠ a := by
              intro hta
              have hmem : t ∈ ({0, t1} : Finset (Fin 4)) := hfilt_a ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, hta⟩
              rcases Finset.mem_insert.mp hmem with rfl | hmem'
              · exact ht (Or.inl rfl)
              · rw [Finset.mem_singleton.mp hmem'] at ht; exact ht (Or.inr (by dsimp [j]; omega))
            exact ((hall_ab t).resolve_left hnot_a).symm
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hcard_pair : Fintype.card { p : Fin K × Fin K // p.1 ≠ p.2 } = K * (K - 1) := by
        have h1 := Fintype.card_subtype_compl (fun p : Fin K × Fin K => p.1 = p.2)
        have hdiag : Fintype.card { p : Fin K × Fin K // p.1 = p.2 } = K := by
          let e : Fin K ≃ { p : Fin K × Fin K // p.1 = p.2 } :=
            { toFun := fun r => ⟨(r, r), rfl⟩, invFun := fun p => p.1.1,
              left_inv := fun _ => rfl, right_inv := fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
          rw [← Fintype.card_congr e, Fintype.card_fin]
        rw [Fintype.card_prod, Fintype.card_fin, hdiag] at h1
        have hsub : K * K - K = K * (K - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        exact h1.trans hsub
      rw [hcard_pair, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one]
      ring
    rw [hsum4, hsum22, hcard22]
    field_simp [hKpos.ne']; ring
  -- 5th and 6th moment `O(K^{-3})` bounds!
  -- Every surviving `idx : Fin m → Fin K` (no fiber of size 1) has image of size `≤ ⌊m / 2⌋`!
  -- For `m = 5`: image has size `≤ 2`, so at most `K^2 * 2^5 = 32 K^2` surviving `idx`, hence `|E[S_K^5]| ≤ 32 M^5 / K^3`!
  -- For `m = 6`: image has size `≤ 3`, so at most `K^3 * 3^6 = 729 K^3` surviving `idx`, hence `E[S_K^6] ≤ 729 M^6 / K^3`!
  have hsurv_bound : ∀ {K m : ℕ} (hK : 0 < K) (d : ℕ) (hd : m / 2 ≤ d),
      |∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ m| ≤
      ((d ^ m : ℕ) : ℝ) * M ^ m * (K : ℝ) ^ d / (K : ℝ) ^ m := by
    intro K m hK d hd
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hexp : ∀ y : Fin K → Y, ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ m =
        (1 / (K : ℝ) ^ m) * ∑ idx : Fin m → Fin K, ∏ t : Fin m, ρ (y (idx t)) := fun y => by
      rw [mul_pow, div_pow, one_pow]
      have hpow : (∑ r : Fin K, ρ (y r)) ^ m = ∏ _t : Fin m, ∑ r : Fin K, ρ (y r) := by
        simp [Finset.prod_const]
      rw [hpow, Fintype.prod_sum]
    have hswap : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ m) =
        (1 / (K : ℝ) ^ m) * ∑ idx : Fin m → Fin K, ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ∏ t : Fin m, ρ (y (idx t)) := by
      simp_rw [hexp, ← mul_assoc, mul_comm _ (1 / (K : ℝ) ^ m), mul_assoc]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    simp_rw [hpow_exp]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ) ^ m), one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    -- Bound each surviving `idx` by `M^m`, and count surviving `idx` (whose image has card `≤ m / 2 ≤ d`)!
    let Surv : Finset (Fin m → Fin K) := Finset.univ.filter fun idx => (Finset.univ.image idx).card ≤ d
    have hzero : ∀ idx : Fin m → Fin K, idx ∉ Surv →
        (∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card) = 0 := by
      intro idx hnot
      have hgt : d < (Finset.univ.image idx).card := by
        simp only [Surv, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      have h1 : ∃ i : Fin K, (Finset.univ.filter fun t : Fin m => idx t = i).card = 1 := by
        by_contra hall; push Not at hall
        have hsum : ∑ i ∈ Finset.univ.image idx, (Finset.univ.filter fun t : Fin m => idx t = i).card = m := by
          have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m)))
            (t := Finset.univ.image idx) (g := idx)
          have hfilt : (Finset.univ.filter fun t : Fin m => idx t ∈ Finset.univ.image idx) = Finset.univ := by
            ext t; simp
          rw [hfilt, Finset.card_univ, Fintype.card_fin] at this; exact this
        have hge2 : ∀ i ∈ Finset.univ.image idx, 2 ≤ (Finset.univ.filter fun t : Fin m => idx t = i).card := fun i hi => by
          obtain ⟨t0, _, ht0⟩ := Finset.mem_image.mp hi
          have hpos : 0 < (Finset.univ.filter fun t : Fin m => idx t = i).card :=
            Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0⟩⟩
          have hne1 := hall i; omega
        have hsum_ge : 2 * (Finset.univ.image idx).card ≤ m := by
          calc 2 * (Finset.univ.image idx).card
              = ∑ _i ∈ Finset.univ.image idx, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ Finset.univ.image idx, (Finset.univ.filter fun t : Fin m => idx t = i).card := Finset.sum_le_sum hge2
            _ = m := hsum
        omega
      obtain ⟨i0, hi0⟩ := h1
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have h0 : (∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t => idx t = i0).card) =
          ∑ y : Y, Q0.pmf y * ρ y := Finset.sum_congr rfl fun y _ => by rw [hi0, pow_one]
      rw [h0]; exact hmean0
    have hsum_Surv : (∑ idx : Fin m → Fin K, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card) =
        ∑ idx ∈ Surv, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card := by
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => hzero idx hnot
    rw [hsum_Surv]
    have hterm_bd : ∀ idx : Fin m → Fin K,
        |∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card| ≤ M ^ m := by
      intro idx
      rw [Finset.abs_prod]
      have hfib : ∀ i : Fin K, |∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card| ≤
          M ^ (Finset.univ.filter fun t : Fin m => idx t = i).card := fun i => by
        calc |∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card|
            ≤ ∑ y : Y, |Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : Y, Q0.pmf y * M ^ (Finset.univ.filter fun t : Fin m => idx t = i).card := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul, abs_of_nonneg (Q0.nonneg y), abs_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hρ_bd y) _) (Q0.nonneg y)
          _ = M ^ (Finset.univ.filter fun t : Fin m => idx t = i).card := by rw [← Finset.sum_mul, Q0.sum_one, one_mul]
      have hsum_card : ∑ i : Fin K, (Finset.univ.filter fun t : Fin m => idx t = i).card = m := by
        have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin K))) (g := idx)
        simp at this; exact this
      calc ∏ i : Fin K, |∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card|
          ≤ ∏ i : Fin K, M ^ (Finset.univ.filter fun t : Fin m => idx t = i).card := by
            have hprod_le : ∀ s : Finset (Fin K),
                ∏ i ∈ s, |∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card| ≤
                ∏ i ∈ s, M ^ (Finset.univ.filter fun t : Fin m => idx t = i).card := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | @insert i s hi ih =>
                rw [Finset.prod_insert hi, Finset.prod_insert hi]
                exact mul_le_mul (hfib i) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
            exact hprod_le Finset.univ
        _ = M ^ (∑ i : Fin K, (Finset.univ.filter fun t : Fin m => idx t = i).card) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = M ^ m := by rw [hsum_card]
    -- Count `Surv.card ≤ d^m * K^d` via surjection from `(Fin d → Fin K) × (Fin m → Fin d)`!
    have hcard_Surv : Surv.card ≤ d ^ m * K ^ d := by
      let f : ((Fin d → Fin K) × (Fin m → Fin d)) → (Fin m → Fin K) := fun p t => p.1 (p.2 t)
      have hsub : Surv ⊆ Finset.univ.image f := by
        intro idx hidx
        have hle : (Finset.univ.image idx).card ≤ d := (Finset.mem_filter.mp hidx).2
        by_cases hm0 : m = 0
        · subst hm0
          have hne_K : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
          exact Finset.mem_image.mpr ⟨(fun _ => ⟨0, hK⟩, fun t => Fin.elim0 t), Finset.mem_univ _, funext fun t => Fin.elim0 t⟩
        · have hd_pos : 0 < d := by
            have hpos : 0 < (Finset.univ.image idx).card :=
              Finset.card_pos.mpr ⟨idx ⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_image.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _, rfl⟩⟩
            omega
          let S_img := Finset.univ.image idx
          let eImg : Fin S_img.card ≃ S_img := (Fintype.equivFinOfCardEq (Fintype.card_coe S_img)).symm
          let g1 : Fin d → Fin K := fun j => if hj : j.1 < S_img.card then (eImg ⟨j.1, hj⟩).1 else ⟨0, hK⟩
          let g2 : Fin m → Fin d := fun t =>
            let u : Fin S_img.card := eImg.symm ⟨idx t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
            ⟨u.1, Nat.lt_of_lt_of_le u.2 hle⟩
          refine Finset.mem_image.mpr ⟨(g1, g2), Finset.mem_univ _, funext fun t => ?_⟩
          dsimp only [f, g1, g2]
          set u : Fin S_img.card := eImg.symm ⟨idx t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
          rw [dif_pos u.2]
          have : (eImg u).1 = idx t := congrArg Subtype.val (eImg.apply_symm_apply _)
          exact this
      calc Surv.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset ((Fin d → Fin K) × (Fin m → Fin d))).card := Finset.card_image_le
        _ = d ^ m * K ^ d := by simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
    calc |∑ idx ∈ Surv, ∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card|
        ≤ ∑ idx ∈ Surv, |∏ i : Fin K, ∑ y : Y, Q0.pmf y * ρ y ^ (Finset.univ.filter fun t : Fin m => idx t = i).card| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _idx ∈ Surv, M ^ m := Finset.sum_le_sum fun idx _ => hterm_bd idx
      _ = (Surv.card : ℝ) * M ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d ^ m * K ^ d : ℕ) : ℝ) * M ^ m := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Surv) (by positivity)
      _ = ((d ^ m : ℕ) : ℝ) * M ^ m * (K : ℝ) ^ d := by push_cast; ring
  -- Now bound `|phiLog x - P_5(x)| ≤ C_rem * x^6` for ALL `x` with `|x| ≤ M`!
  -- On `|x| ≤ 1/2`: `|phiLog x - P_5(x)| ≤ x^6 / 15` by `phiLog_taylor_bound`.
  -- On `1/2 < |x| ≤ M`: `|phiLog x - P_5(x)| ≤ C_big`, while `x^6 ≥ (1/2)^6 = 1/64`, so `≤ 64 * C_big * x^6`!
  set C_big : ℝ := (1 + M) * |Real.log (1 + M)| + M + (M ^ 2 / 2 + M ^ 3 / 6 + M ^ 4 / 12 + M ^ 5 / 20) + 2
  set C_rem : ℝ := max (1 / 15) (64 * C_big)
  have hC_big_pos : 0 < C_big := by positivity
  have hC_rem_pos : 0 < C_rem := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hphi_rem_bd : ∀ x : ℝ, |x| ≤ M →
      |phiLog x - (x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20)| ≤ C_rem * x ^ 6 := by
    intro x hxM
    by_cases hx12 : |x| ≤ 1 / 2
    · obtain ⟨hlo, hhi⟩ := phiLog_taylor_bound hx12
      rw [abs_of_nonneg hlo]
      have h1 : (1 / 15 : ℝ) ≤ C_rem := le_max_left _ _
      have hx6 : 0 ≤ x ^ 6 := by positivity
      nlinarith
    · push Not at hx12
      have hphi_bd : |phiLog x| ≤ (1 + M) * |Real.log (1 + M)| + M + 1 := by
        unfold phiLog; split_ifs with h1x
        · rw [abs_neg]; linarith [hxM, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + M) (abs_nonneg (Real.log (1 + M)))]
        · push Not at h1x
          have h1x_le : 1 + x ≤ 1 + M := by linarith [(abs_le.mp hxM).2]
          have hlog_bd : |(1 + x) * Real.log (1 + x)| ≤ (1 + M) * |Real.log (1 + M)| + 1 := by
            by_cases h1x_ge1 : 1 ≤ 1 + x
            · rw [abs_mul, abs_of_pos h1x, abs_of_nonneg (Real.log_nonneg h1x_ge1)]
              have hle_log : Real.log (1 + x) ≤ |Real.log (1 + M)| :=
                (Real.log_le_log h1x h1x_le).trans (le_abs_self _)
              nlinarith [mul_le_mul h1x_le hle_log (Real.log_nonneg h1x_ge1) (by linarith : (0 : ℝ) ≤ 1 + M)]
            · push Not at h1x_ge1
              -- For `0 < u < 1`, `|u log u| = -u log u ≤ 1 / e < 1` (using `log(1/u) ≤ 1/u - 1`, so `u * log(1/u) ≤ 1 - u ≤ 1`)!
              have hlog_neg : Real.log (1 + x) ≤ 0 := Real.log_nonpos h1x.le h1x_ge1.le
              rw [abs_mul, abs_of_pos h1x, abs_of_nonpos hlog_neg]
              have hinv : -Real.log (1 + x) = Real.log ((1 + x)⁻¹) := by rw [Real.log_inv]
              have hle1 : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
              have hmul : (1 + x) * (-Real.log (1 + x)) ≤ 1 := by
                rw [hinv]
                calc (1 + x) * Real.log ((1 + x)⁻¹) ≤ (1 + x) * ((1 + x)⁻¹ - 1) := mul_le_mul_of_nonneg_left hle1 h1x.le
                  _ = 1 - (1 + x) := by field_simp [h1x.ne']
                  _ ≤ 1 := by linarith
              nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + M) (abs_nonneg (Real.log (1 + M)))]
          calc |(1 + x) * Real.log (1 + x) - x| ≤ |(1 + x) * Real.log (1 + x)| + |x| := abs_sub _ _
            _ ≤ (1 + M) * |Real.log (1 + M)| + 1 + M := by linarith
            _ = (1 + M) * |Real.log (1 + M)| + M + 1 := by ring
      have hpoly_bd : |x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20| ≤
          M ^ 2 / 2 + M ^ 3 / 6 + M ^ 4 / 12 + M ^ 5 / 20 := by
        have h2 : |x ^ 2 / 2| ≤ M ^ 2 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxM 2) (by norm_num)
        have h3 : |x ^ 3 / 6| ≤ M ^ 3 / 6 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxM 3) (by norm_num)
        have h4 : |x ^ 4 / 12| ≤ M ^ 4 / 12 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxM 4) (by norm_num)
        have h5 : |x ^ 5 / 20| ≤ M ^ 5 / 20 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxM 5) (by norm_num)
        calc |x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20|
            ≤ |x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12| + |x ^ 5 / 20| := abs_sub _ _
          _ ≤ |x ^ 2 / 2 - x ^ 3 / 6| + |x ^ 4 / 12| + |x ^ 5 / 20| := by linarith [abs_add_le (x ^ 2 / 2 - x ^ 3 / 6) (x ^ 4 / 12)]
          _ ≤ |x ^ 2 / 2| + |x ^ 3 / 6| + |x ^ 4 / 12| + |x ^ 5 / 20| := by linarith [abs_sub (x ^ 2 / 2) (x ^ 3 / 6)]
          _ ≤ M ^ 2 / 2 + M ^ 3 / 6 + M ^ 4 / 12 + M ^ 5 / 20 := by linarith
      have htot : |phiLog x - (x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20)| ≤ C_big := by
        calc |phiLog x - (x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20)|
            ≤ |phiLog x| + |x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20| := abs_sub _ _
          _ ≤ C_big := by dsimp only [C_big]; linarith
      have hx6_ge : (1 : ℝ) / 64 ≤ x ^ 6 := by
        have h1 : ((1 / 2 : ℝ)) ^ 6 ≤ |x| ^ 6 := pow_le_pow_left₀ (by norm_num) hx12.le 6
        have h2 : |x| ^ 6 = x ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [h2] at h1; norm_num at h1; exact h1
      have hC_ge : 64 * C_big ≤ C_rem := le_max_right _ _
      nlinarith
  -- Combine `D^{(K)}(p^{(K)})` and `K * D^{(1)}(Bern(1/K))`!
  set C_tot : ℝ := |κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4 +
    ((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / 20 + C_rem * ((3 ^ 6 : ℕ) : ℝ) * M ^ 6 +
    M ^ 4 / 12 + M ^ 5 / 20 + C_rem * M ^ 6 + 1
  refine ⟨C_tot, by positivity, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  rw [hDK_eq K hK, hD1_eq K hK]
  -- Bound `|E[phiLog(S_K)] - (χ²/(2K) - κ3/(6K²) + (χ²)²/(4K²))|`
  have hSK_bd : ∀ y : Fin K → Y, |(1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)| ≤ M := fun y => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ))]
    calc (1 / (K : ℝ)) * |∑ r : Fin K, ρ (y r)|
        ≤ (1 / (K : ℝ)) * ∑ r : Fin K, |ρ (y r)| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (K : ℝ)) * ∑ _r : Fin K, M := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hρ_bd (y r)) (by positivity)
      _ = M := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hKpos.ne']
  have h1_DK : |∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) -
      (chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2) +
       (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / (4 * (K : ℝ) ^ 2))| ≤
      (|κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4 +
       ((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / 20 + C_rem * ((3 ^ 6 : ℕ) : ℝ) * M ^ 6) / (K : ℝ) ^ 3 := by
    let P5 : ℝ → ℝ := fun x => x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20
    have hEP5 : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) =
        chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2) +
        (3 * ((K : ℝ) - 1) * (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 + κ4) / (12 * (K : ℝ) ^ 3) -
        (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5) / 20 := by
      have hlin : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) =
          (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 2) / 2 -
          (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 3) / 6 +
          (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 4) / 12 -
          (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5) / 20 := by
        simp only [P5, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hlin, hES2 K hK, hES3 K hK, hES4 K hK]; ring
    have hrem : |∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
        (phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)))| ≤
        C_rem * (((3 ^ 6 : ℕ) : ℝ) * M ^ 6 / (K : ℝ) ^ 3) := by
      have h6 := hsurv_bound (K := K) (m := 6) hK 3 (by decide)
      have h6_nn : 0 ≤ ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 6 :=
        Finset.sum_nonneg fun y _ => mul_nonneg ((Bridge.iidDist Q0 K).nonneg y) (by positivity)
      rw [abs_of_nonneg h6_nn] at h6
      have h6' : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 6) ≤
          ((3 ^ 6 : ℕ) : ℝ) * M ^ 6 / (K : ℝ) ^ 3 := by
        refine h6.trans (le_of_eq ?_); field_simp [hKpos.ne']
      calc |∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
              (phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)))|
          ≤ ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
              |phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [abs_mul, abs_of_nonneg ((Bridge.iidDist Q0 K).nonneg y)]
        _ ≤ ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * (C_rem * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 6) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hphi_rem_bd _ (hSK_bd y)) ((Bridge.iidDist Q0 K).nonneg y)
        _ = C_rem * ∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 6 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ C_rem * (((3 ^ 6 : ℕ) : ℝ) * M ^ 6 / (K : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h6' hC_rem_pos.le
    have h5 := hsurv_bound (K := K) (m := 5) hK 2 (by decide)
    have h5' : |∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5| ≤
        ((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / (K : ℝ) ^ 3 := by
      refine h5.trans (le_of_eq ?_); field_simp [hKpos.ne']
    have hrew : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) -
        (chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2) +
         (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / (4 * (K : ℝ) ^ 2)) =
        (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
          (phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)))) +
        (κ4 / 12 - (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4) / (K : ℝ) ^ 3 -
        (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5) / 20 := by
      have hdiff : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
            (phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)))) =
          (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) -
          (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, hEP5]; field_simp [hKpos.ne']; ring
    rw [hrew]
    calc |(_ + _) - _|
        ≤ |_ + _| + |(∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5) / 20| := abs_sub _ _
      _ ≤ |∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
            (phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)))| +
          |(κ4 / 12 - (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4) / (K : ℝ) ^ 3| +
          |(∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5) / 20| := by
            linarith [abs_add_le (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y *
              (phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) - P5 ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))))
              ((κ4 / 12 - (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4) / (K : ℝ) ^ 3)]
      _ ≤ C_rem * (((3 ^ 6 : ℕ) : ℝ) * M ^ 6 / (K : ℝ) ^ 3) +
          (|κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4) / (K : ℝ) ^ 3 +
          (((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / (K : ℝ) ^ 3) / 20 := by
            have hmid : |(κ4 / 12 - (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4) / (K : ℝ) ^ 3| ≤
                (|κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4) / (K : ℝ) ^ 3 := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) ^ 3)]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              calc |κ4 / 12 - (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4|
                  ≤ |κ4 / 12| + |(chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4| := abs_sub _ _
                _ = |κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4 := by
                    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                      abs_of_nonneg (sq_nonneg (chi2 (dmcRow W true) (dmcRow W false)))]
            have h5d : |(∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r)) ^ 5) / 20| ≤
                (((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / (K : ℝ) ^ 3) / 20 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]; exact div_le_div_of_nonneg_right h5' (by norm_num)
            linarith
      _ = (|κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4 +
          ((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / 20 + C_rem * ((3 ^ 6 : ℕ) : ℝ) * M ^ 6) / (K : ℝ) ^ 3 := by ring
  -- Bound `|K * E[phiLog(ρ / K)] - (χ²/(2K) - κ3/(6K²))|`
  have h2_D1 : |(K : ℝ) * (∑ y : Y, Q0.pmf y * phiLog (ρ y / (K : ℝ))) -
      (chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2))| ≤
      (M ^ 4 / 12 + M ^ 5 / 20 + C_rem * M ^ 6) / (K : ℝ) ^ 3 := by
    have hrew : (K : ℝ) * (∑ y : Y, Q0.pmf y * phiLog (ρ y / (K : ℝ))) -
        (chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2)) =
        (K : ℝ) * ∑ y : Y, Q0.pmf y * (phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, div_pow]
      have h2s : (∑ y : Y, Q0.pmf y * (ρ y ^ 2 / (K : ℝ) ^ 2 / 2)) =
          chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ) ^ 2) := by
        rw [← hchi2, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by ring
      have h3s : (∑ y : Y, Q0.pmf y * (ρ y ^ 3 / (K : ℝ) ^ 3 / 6)) = κ3 / (6 * (K : ℝ) ^ 3) := by
        dsimp only [κ3]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [h2s, h3s]; field_simp [hKpos.ne']
    rw [hrew, abs_mul, abs_of_pos hKpos]
    have hpt : ∀ y : Y, |phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6)| ≤
        (M ^ 4 / 12 + M ^ 5 / 20 + C_rem * M ^ 6) / (K : ℝ) ^ 4 := fun y => by
      have hbd_y : |ρ y / (K : ℝ)| ≤ M := by
        rw [abs_div, abs_of_pos hKpos]; exact (div_le_self (abs_nonneg _) hKge1).trans (hρ_bd y)
      have hrem_y := hphi_rem_bd (ρ y / (K : ℝ)) hbd_y
      have h4 : |(ρ y / (K : ℝ)) ^ 4 / 12| ≤ (M ^ 4 / 12) / (K : ℝ) ^ 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow, abs_div, abs_of_pos hKpos, div_pow]
        calc |ρ y| ^ 4 / (K : ℝ) ^ 4 / 12 ≤ M ^ 4 / (K : ℝ) ^ 4 / 12 :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hρ_bd y) 4) (by positivity)) (by norm_num)
          _ = (M ^ 4 / 12) / (K : ℝ) ^ 4 := by ring
      have h5 : |(ρ y / (K : ℝ)) ^ 5 / 20| ≤ (M ^ 5 / 20) / (K : ℝ) ^ 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_pow, abs_div, abs_of_pos hKpos, div_pow]
        have hK5 : (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 5 := by
          have : (K : ℝ) ^ 5 = (K : ℝ) ^ 4 * (K : ℝ) := by ring
          rw [this]; nlinarith [pow_nonneg hKpos.le 4]
        calc |ρ y| ^ 5 / (K : ℝ) ^ 5 / 20 ≤ M ^ 5 / (K : ℝ) ^ 4 / 20 :=
              div_le_div_of_nonneg_right (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hρ_bd y) 5) (by positivity) hK5) (by norm_num)
          _ = (M ^ 5 / 20) / (K : ℝ) ^ 4 := by ring
      have h6 : C_rem * (ρ y / (K : ℝ)) ^ 6 ≤ (C_rem * M ^ 6) / (K : ℝ) ^ 4 := by
        have hK6 : (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 6 := by
          have hK2 : 1 ≤ (K : ℝ) ^ 2 := by nlinarith
          have : (K : ℝ) ^ 6 = (K : ℝ) ^ 4 * (K : ℝ) ^ 2 := by ring
          rw [this]; nlinarith [pow_nonneg hKpos.le 4, hK2]
        have hpow6 : (ρ y / (K : ℝ)) ^ 6 ≤ M ^ 6 / (K : ℝ) ^ 4 := by
          rw [div_pow, show (ρ y) ^ 6 = |ρ y| ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
          exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hρ_bd y) 6) (by positivity) hK6
        calc C_rem * (ρ y / (K : ℝ)) ^ 6 ≤ C_rem * (M ^ 6 / (K : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hpow6 hC_rem_pos.le
          _ = (C_rem * M ^ 6) / (K : ℝ) ^ 4 := by ring
      have htri : |phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6)| ≤
          |phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6 + (ρ y / (K : ℝ)) ^ 4 / 12 - (ρ y / (K : ℝ)) ^ 5 / 20)| +
          |(ρ y / (K : ℝ)) ^ 4 / 12| + |(ρ y / (K : ℝ)) ^ 5 / 20| := by
        have heq : phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6) =
            (phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6 + (ρ y / (K : ℝ)) ^ 4 / 12 - (ρ y / (K : ℝ)) ^ 5 / 20)) +
            ((ρ y / (K : ℝ)) ^ 4 / 12 - (ρ y / (K : ℝ)) ^ 5 / 20) := by ring
        rw [heq]
        calc |_ + _| ≤ |_| + |(ρ y / (K : ℝ)) ^ 4 / 12 - (ρ y / (K : ℝ)) ^ 5 / 20| := abs_add_le _ _
          _ ≤ |_| + (|(ρ y / (K : ℝ)) ^ 4 / 12| + |(ρ y / (K : ℝ)) ^ 5 / 20|) :=
              add_le_add le_rfl (abs_sub ((ρ y / (K : ℝ)) ^ 4 / 12) ((ρ y / (K : ℝ)) ^ 5 / 20))
          _ = _ := by ring
      rw [add_div, add_div]
      linarith [htri, hrem_y, h4, h5, h6]
    calc (K : ℝ) * |∑ y : Y, Q0.pmf y * (phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6))|
        ≤ (K : ℝ) * ∑ y : Y, Q0.pmf y * |phiLog (ρ y / (K : ℝ)) - ((ρ y / (K : ℝ)) ^ 2 / 2 - (ρ y / (K : ℝ)) ^ 3 / 6)| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)) hKpos.le
          rw [abs_mul, abs_of_nonneg (Q0.nonneg y)]
      _ ≤ (K : ℝ) * ∑ y : Y, Q0.pmf y * ((M ^ 4 / 12 + M ^ 5 / 20 + C_rem * M ^ 6) / (K : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (Q0.nonneg y)) hKpos.le
      _ = (M ^ 4 / 12 + M ^ 5 / 20 + C_rem * M ^ 6) / (K : ℝ) ^ 3 := by
          rw [← Finset.sum_mul, Q0.sum_one, one_mul]; field_simp [hKpos.ne']
  -- Combine `h1_DK` and `h2_D1`!
  have hcomb : (∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) -
      (K : ℝ) * (∑ y : Y, Q0.pmf y * phiLog (ρ y / (K : ℝ))) - (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / (4 * (K : ℝ) ^ 2) =
      ((∑ y : Fin K → Y, (Bridge.iidDist Q0 K).pmf y * phiLog ((1 / (K : ℝ)) * ∑ r : Fin K, ρ (y r))) -
        (chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2) +
         (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / (4 * (K : ℝ) ^ 2))) -
      ((K : ℝ) * (∑ y : Y, Q0.pmf y * phiLog (ρ y / (K : ℝ))) -
        (chi2 (dmcRow W true) (dmcRow W false) / (2 * (K : ℝ)) - κ3 / (6 * (K : ℝ) ^ 2))) := by ring
  rw [hcomb]
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ (|κ4| / 12 + (chi2 (dmcRow W true) (dmcRow W false)) ^ 2 / 4 +
         ((2 ^ 5 : ℕ) : ℝ) * M ^ 5 / 20 + C_rem * ((3 ^ 6 : ℕ) : ℝ) * M ^ 6) / (K : ℝ) ^ 3 +
        (M ^ 4 / 12 + M ^ 5 / 20 + C_rem * M ^ 6) / (K : ℝ) ^ 3 := add_le_add h1_DK h2_D1
    _ ≤ C_tot / (K : ℝ) ^ 3 := by
        rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
        dsimp only [C_tot]; linarith

/-- **Proposition 2, Part 1 (`K`-PPM `O(K^{-2})` Asymptotic Expansion, eq. (36)):**
    For any binary-input triple `(W1, W2, WZ)` with `W_{j,1} ≪ W_{j,0}` and any weights `a, b, c : ℝ`,
    `Φ_{a,b,c}^{(K)}(p^{(K)}) - Φ_{a,b,c}^{(1)}(Bern(1/K)) / (1/K) = (a (χ²_1)² + b (χ²_Z)² - c (χ²_2)²) / (4 K²) + O(K⁻³)`. -/
theorem prop2_kppm_expansion
    (W1 : DMC Bool Y1) (W2 : DMC Bool Y2) (WZ : DMC Bool Z)
    (hac1 : AbsCont (dmcRow W1 true) (dmcRow W1 false))
    (hac2 : AbsCont (dmcRow W2 true) (dmcRow W2 false))
    (hacZ : AbsCont (dmcRow WZ true) (dmcRow WZ false))
    (a b c : ℝ) :
    ∃ C > 0, ∀ (K : ℕ) (hK : 0 < K),
      let bK := bernDist (1 / (K : ℝ)) (by positivity) (by rw [div_le_one (Nat.cast_pos.mpr hK)]; exact_mod_cast hK)
      let Phi1 := a * divFunc W1 false bK + b * divFunc WZ false bK - c * divFunc W2 false bK
      |Phi_n W1 W2 WZ false a b c (kppmDist K hK) - Phi1 / (1 / (K : ℝ)) -
        (a * (chi2 (dmcRow W1 true) (dmcRow W1 false)) ^ 2 +
         b * (chi2 (dmcRow WZ true) (dmcRow WZ false)) ^ 2 -
         c * (chi2 (dmcRow W2 true) (dmcRow W2 false)) ^ 2) / (4 * (K : ℝ) ^ 2)| ≤
        C / (K : ℝ) ^ 3 := by
  obtain ⟨C1, hC1, h1⟩ := single_channel_kppm_expansion W1 hac1
  obtain ⟨C2, hC2, h2⟩ := single_channel_kppm_expansion W2 hac2
  obtain ⟨CZ, hCZ, hZ⟩ := single_channel_kppm_expansion WZ hacZ
  refine ⟨|a| * C1 + |b| * CZ + |c| * C2 + 1, by positivity, fun K hK => ?_⟩
  dsimp only []
  set bK := bernDist (1 / (K : ℝ)) (by positivity) (by rw [div_le_one (Nat.cast_pos.mpr hK)]; exact_mod_cast hK)
  set Phi1 := a * divFunc W1 false bK + b * divFunc WZ false bK - c * divFunc W2 false bK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdivK : Phi1 / (1 / (K : ℝ)) = (K : ℝ) * Phi1 := by field_simp [hKpos.ne']
  rw [hdivK]
  set E1 := klNats (outDist (W1.power K) (kppmDist K hK)) (Bridge.iidDist (dmcRow W1 false) K) -
      (K : ℝ) * divFunc W1 false bK - (chi2 (dmcRow W1 true) (dmcRow W1 false)) ^ 2 / (4 * (K : ℝ) ^ 2)
  set EZ := klNats (outDist (WZ.power K) (kppmDist K hK)) (Bridge.iidDist (dmcRow WZ false) K) -
      (K : ℝ) * divFunc WZ false bK - (chi2 (dmcRow WZ true) (dmcRow WZ false)) ^ 2 / (4 * (K : ℝ) ^ 2)
  set E2 := klNats (outDist (W2.power K) (kppmDist K hK)) (Bridge.iidDist (dmcRow W2 false) K) -
      (K : ℝ) * divFunc W2 false bK - (chi2 (dmcRow W2 true) (dmcRow W2 false)) ^ 2 / (4 * (K : ℝ) ^ 2)
  have hrew : Phi_n W1 W2 WZ false a b c (kppmDist K hK) - (K : ℝ) * Phi1 -
      (a * (chi2 (dmcRow W1 true) (dmcRow W1 false)) ^ 2 +
       b * (chi2 (dmcRow WZ true) (dmcRow WZ false)) ^ 2 -
       c * (chi2 (dmcRow W2 true) (dmcRow W2 false)) ^ 2) / (4 * (K : ℝ) ^ 2) =
      a * E1 + b * EZ - c * E2 := by
    unfold Phi_n; dsimp only [Phi1, E1, EZ, E2]; ring
  rw [hrew]
  have hb1 : |E1| ≤ C1 / (K : ℝ) ^ 3 := h1 K hK
  have hb2 : |E2| ≤ C2 / (K : ℝ) ^ 3 := h2 K hK
  have hbZ : |EZ| ≤ CZ / (K : ℝ) ^ 3 := hZ K hK
  calc |a * E1 + b * EZ - c * E2|
      ≤ |a * E1 + b * EZ| + |c * E2| := abs_sub _ _
    _ ≤ |a * E1| + |b * EZ| + |c * E2| := add_le_add (abs_add_le _ _) le_rfl
    _ = |a| * |E1| + |b| * |EZ| + |c| * |E2| := by simp only [abs_mul]
    _ ≤ |a| * (C1 / (K : ℝ) ^ 3) + |b| * (CZ / (K : ℝ) ^ 3) + |c| * (C2 / (K : ℝ) ^ 3) := by
        have m1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg a)
        have mZ := mul_le_mul_of_nonneg_left hbZ (abs_nonneg b)
        have m2 := mul_le_mul_of_nonneg_left hb2 (abs_nonneg c)
        linarith
    _ ≤ (|a| * C1 + |b| * CZ + |c| * C2 + 1) / (K : ℝ) ^ 3 := by
        have : |a| * (C1 / (K : ℝ) ^ 3) + |b| * (CZ / (K : ℝ) ^ 3) + |c| * (C2 / (K : ℝ) ^ 3) =
            (|a| * C1 + |b| * CZ + |c| * C2) / (K : ℝ) ^ 3 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end KPPMExpansion


end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
