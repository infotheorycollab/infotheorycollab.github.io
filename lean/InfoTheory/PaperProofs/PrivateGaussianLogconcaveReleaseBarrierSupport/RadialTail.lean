import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TailCancel
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.TraceControl
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 3: Elementary Universal Radial Tail and Quantile Bound

Formalizes Lemma~\ref{lem:radial-tail}:
1. Radial mode bound `r_* < 6 √d` and exponential radial tail
   `Pr[‖Ξ‖₂ > u] ≤ 4 exp(-(√d / 24) (u - 12 √d))` for all `d ≥ 2` and `u ≥ 12 √d`;
2. Ball's spherical cap inequality for any non-increasing radial density on `ℝᵈ`
   (`Pr[e₁ᵀ Ξ > s ‖Ξ‖₂] ≤ exp(-d s² / 2)` for `s ∈ [0, 1/√2]`);
3. Universal quantile bound `t_L ≤ 18 max(√L, L / √d)` and `L / t_L ≥ (1/18) min(√L, √d)`
   for all `d ≥ 1` and `L ≥ 64`.
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder Pointwise
open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-- Ball's spherical cap inequality (Ball 1997, Lemma 2.2) for any ball `B(0, R)` in `ℝᵈ`:
for `s ∈ [0, 1/√2]` and `R > 0`,
`vol({x : ‖x‖₂ ≤ R ∧ s * ‖x‖₂ < e₁ᵀ x}) ≤ exp(-d s² / 2) * vol({x : ‖x‖₂ ≤ R})`. -/
lemma ball_spherical_cap_volume {d : ℕ} [NeZero d] {s R : ℝ}
    (hs0 : 0 ≤ s) (hs_le : s ^ 2 ≤ 1 / 2) (hR : 0 < R) :
    (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R ∧ s * euclidNorm x < coord0 x} ≤
    ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
      (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} := by
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  set center : Vec d := (s * R) • stdBasis i0
  set rad : ℝ := Real.sqrt (1 - s ^ 2) * R
  have h1ms : 0 < 1 - s ^ 2 := by linarith
  have hrad_pos : 0 < rad := mul_pos (Real.sqrt_pos.mpr h1ms) hR
  -- Inclusion: {‖x‖₂ ≤ R ∧ s ‖x‖₂ < x₀} ⊆ {‖x - center‖₂ ≤ rad}
  have hsub : {x : Vec d | euclidNorm x ≤ R ∧ s * euclidNorm x < coord0 x} ⊆
      {x : Vec d | euclidNorm (x - center) ≤ rad} := by
    intro x ⟨hxR, hxs⟩
    simp only [mem_setOf_eq]
    have hnorm_c : euclidNormSq center = (s * R) ^ 2 := by
      dsimp only [center]
      rw [← euclidNorm_sq, euclidNorm_smul, abs_of_nonneg (mul_nonneg hs0 hR.le)]
      have hstd : euclidNorm (stdBasis i0) = 1 := by
        unfold euclidNorm euclidNormSq stdBasis
        simp
      rw [hstd, mul_one]
    have hdot_c : dot x center = s * R * coord0 x := by
      dsimp only [center]
      rw [dot_smul_right]
      have : dot x (stdBasis i0) = coord0 x := by
        unfold dot stdBasis coord0
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, i0]
      rw [this]
    have hsq_diff : euclidNormSq (x - center) = euclidNormSq x - 2 * dot x center + euclidNormSq center := by
      rw [← dot_self, dot_sub_left, dot_sub_right, dot_sub_right, dot_self, dot_self, dot_comm center x]
      ring
    have hsq_le : euclidNormSq (x - center) ≤ rad ^ 2 := by
      rw [hsq_diff, hnorm_c, hdot_c, ← euclidNorm_sq x]
      set r := euclidNorm x
      have hr0 : 0 ≤ r := euclidNorm_nonneg x
      have h1 : (r - R) * (r - (2 * s ^ 2 - 1) * R) ≤ 0 := by
        have ha : r - R ≤ 0 := by linarith
        have hb : 0 ≤ r - (2 * s ^ 2 - 1) * R := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg ha hb
      have hrad2 : rad ^ 2 = (1 - s ^ 2) * R ^ 2 := by
        dsimp only [rad]; rw [mul_pow, Real.sq_sqrt h1ms.le]
      rw [hrad2]
      have hsr : s ^ 2 * R * r ≤ s * R * coord0 x := by
        have h2 : s * r < coord0 x := hxs
        nlinarith [mul_nonneg hs0 hR.le]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hrad_pos.le] at hsqrt
  -- Translation and scaling invariance of Lebesgue measure on Vec d:
  -- vol({‖x - center‖₂ ≤ rad}) = (√(1 - s²))^d * vol({‖x‖₂ ≤ R})
  have hvol_eq : (volume : Measure (Vec d)) {x : Vec d | euclidNorm (x - center) ≤ rad} =
      ENNReal.ofReal ((Real.sqrt (1 - s ^ 2)) ^ d) *
        (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} := by
    -- Translate by center
    have htrans : (volume : Measure (Vec d)) {x : Vec d | euclidNorm (x - center) ≤ rad} =
        (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ rad} := by
      have h1 := MeasureTheory.measure_preimage_add_right (volume : Measure (Vec d)) (-center)
        {x : Vec d | euclidNorm x ≤ rad}
      have hpre : (fun x : Vec d => x + (-center)) ⁻¹' {x : Vec d | euclidNorm x ≤ rad} =
          {x : Vec d | euclidNorm (x - center) ≤ rad} := by
        ext x; simp [sub_eq_add_neg]
      rw [hpre] at h1; exact h1
    rw [htrans]
    -- Scale by c = √(1 - s²) > 0: {‖x‖₂ ≤ c * R} = c • {‖x‖₂ ≤ R}
    set c : ℝ := Real.sqrt (1 - s ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr h1ms
    have hsmul_set : {x : Vec d | euclidNorm x ≤ rad} = c • {x : Vec d | euclidNorm x ≤ R} := by
      ext x; simp only [mem_setOf_eq, mem_smul_set]; constructor
      · intro hx
        refine ⟨c⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩
        rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hc_pos)]
        have : c⁻¹ * euclidNorm x ≤ c⁻¹ * (c * R) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
      · rintro ⟨y, hy, rfl⟩
        rw [euclidNorm_smul, abs_of_pos hc_pos]
        exact mul_le_mul_of_nonneg_left hy hc_pos.le
    rw [hsmul_set, Measure.addHaar_smul_of_nonneg volume hc_pos.le, Module.finrank_fin_fun]
  -- (√(1 - s²))^d = (1 - s²)^(d/2) ≤ exp(-d s² / 2)
  have hpow_le : (Real.sqrt (1 - s ^ 2)) ^ d ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2) := by
    have h1 : 1 - s ^ 2 ≤ Real.exp (-s ^ 2) := by linarith [Real.add_one_le_exp (-s ^ 2)]
    have h2 : Real.sqrt (1 - s ^ 2) ≤ Real.exp (-s ^ 2 / 2) := by
      have hsq : Real.sqrt (1 - s ^ 2) ≤ Real.sqrt (Real.exp (-s ^ 2)) := Real.sqrt_le_sqrt h1
      have hrew : Real.sqrt (Real.exp (-s ^ 2)) = Real.exp (-s ^ 2 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rwa [hrew] at hsq
    calc (Real.sqrt (1 - s ^ 2)) ^ d
        ≤ (Real.exp (-s ^ 2 / 2)) ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 d
      _ = Real.exp (-(d : ℝ) * s ^ 2 / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R ∧ s * euclidNorm x < coord0 x}
      ≤ (volume : Measure (Vec d)) {x : Vec d | euclidNorm (x - center) ≤ rad} := measure_mono hsub
    _ = ENNReal.ofReal ((Real.sqrt (1 - s ^ 2)) ^ d) *
          (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} := hvol_eq
    _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
          (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_le) zero_le

set_option maxHeartbeats 600000 in
/-- Ball's spherical cap bound transferred via layer-cake / Tonelli to ANY probability measure
on `ℝᵈ` with a non-increasing radial Lebesgue density `p(x) = f(‖x‖₂)`:
for `s ∈ [0, 1/√2]`, `L_law.real {x | s * ‖x‖₂ < e₁ᵀ x} ≤ exp(-d s² / 2)`. -/
theorem radial_density_spherical_cap_bound {d : ℕ} [NeZero d]
    {f : ℝ → ℝ} (hf_nn : ∀ r, 0 ≤ f r) (hf_anti : AntitoneOn f (Ici 0))
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hL_dens : L_law = volume.withDensity fun x => ENNReal.ofReal (f (euclidNorm x)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs_le : s ^ 2 ≤ 1 / 2) :
    L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2) := by
  -- Layer-cake: f(‖x‖₂) = ∫⁻ t in Ioi 0, 1_{t < f(‖x‖₂)} dt
  have hmeas_norm : Measurable (fun x : Vec d => euclidNorm x) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
  have hf_meas : Measurable (fun x : Vec d => f (euclidNorm x)) := by
    -- AntitoneOn f (Ici 0) implies f ∘ euclidNorm is measurable
    have hm : Measurable (fun r : ℝ => if 0 ≤ r then f r else f 0) := by
      have hanti : Antitone (fun r : ℝ => if 0 ≤ r then f r else f 0) := by
        intro a b hab
        dsimp only
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp only [ha, hb, ite_true, ite_false]
        · exact hf_anti (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hab
        · linarith
        · exact hf_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb) hb
        · exact le_rfl
      exact hanti.measurable
    have heq : (fun x : Vec d => f (euclidNorm x)) =
        (fun r : ℝ => if 0 ≤ r then f r else f 0) ∘ euclidNorm := by
      ext x; simp [euclidNorm_nonneg x]
    rw [heq]; exact hm.comp hmeas_norm
  have hE_meas : MeasurableSet {x : Vec d | s * euclidNorm x < coord0 x} :=
    measurableSet_lt (measurable_const.mul hmeas_norm) (measurable_pi_apply _)
  -- Superlevel set {x | t < f(‖x‖₂)} for t > 0 is either empty, or a ball {‖x‖₂ ≤ R} or {‖x‖₂ < R}
  have hlevel_cap : ∀ t : ℝ, 0 < t →
      (volume : Measure (Vec d)) ({x : Vec d | t < f (euclidNorm x)} ∩ {x : Vec d | s * euclidNorm x < coord0 x}) ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
        (volume : Measure (Vec d)) {x : Vec d | t < f (euclidNorm x)} := by
    intro t ht
    set S_t : Set (Vec d) := {x : Vec d | t < f (euclidNorm x)}
    by_cases hne : S_t.Nonempty
    · -- S_t is bounded? If unbounded then vol S_t = ⊤ and RHS = ⊤ trivially!
      by_cases hbdd : BddAbove (euclidNorm '' S_t)
      · set R : ℝ := sSup (euclidNorm '' S_t)
        have hR_nn : 0 ≤ R := le_csSup_of_le hbdd (Set.mem_image_of_mem _ hne.some_mem) (euclidNorm_nonneg _)
        rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
        · -- R = 0 means S_t ⊆ {0}, which has volume 0
          have hsub0 : S_t ⊆ {0} := by
            intro x hx
            have hle : euclidNorm x ≤ 0 := by
              rw [hR0]; exact le_csSup hbdd (Set.mem_image_of_mem _ hx)
            exact (euclidNorm_eq_zero_iff x).mp (le_antisymm hle (euclidNorm_nonneg x))
          have hvol0 : (volume : Measure (Vec d)) (S_t ∩ {x : Vec d | s * euclidNorm x < coord0 x}) = 0 := by
            refine measure_mono_null (Set.inter_subset_left.trans hsub0) ?_
            exact measure_singleton 0
          rw [hvol0]; exact zero_le
        · -- For every ε ∈ (0, R), {‖x‖₂ ≤ R - ε} ⊆ S_t ⊆ {‖x‖₂ ≤ R}
          -- Actually {‖x‖₂ < R} ⊆ S_t ⊆ {‖x‖₂ ≤ R}, and vol({‖x‖₂ = R}) = 0 (or directly take limit R - 1/(n+1) ↑ R!)
          have hsub_hi : S_t ⊆ {x : Vec d | euclidNorm x ≤ R} := fun x hx =>
            le_csSup hbdd (Set.mem_image_of_mem _ hx)
          have hsub_lo : {x : Vec d | euclidNorm x < R} ⊆ S_t := by
            intro x hx
            obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := exists_lt_of_lt_csSup (hne.image euclidNorm) hx
            exact lt_of_lt_of_le hy (hf_anti (euclidNorm_nonneg x) (euclidNorm_nonneg y) hxy.le)
          -- Volume of closed ball equals volume of open ball (scaling by (1 - 1/(n+1)) → 1)
          have hball_eq : (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} =
              (volume : Measure (Vec d)) {x : Vec d | euclidNorm x < R} := by
            -- {‖x‖₂ < R} = ⋃ n, {‖x‖₂ ≤ R * (1 - 1/(n+2))}
            have hun : {x : Vec d | euclidNorm x < R} =
                ⋃ n : ℕ, {x : Vec d | euclidNorm x ≤ (1 - 1 / ((n : ℝ) + 2)) * R} := by
              ext x; simp only [mem_setOf_eq, mem_iUnion]; constructor
              · intro hx
                obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx) hR_pos)
                refine ⟨n, ?_⟩
                have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
                  one_div_le_one_div_of_le (by positivity) (by linarith)
                have h2 : (R - euclidNorm x) / R > 1 / ((n : ℝ) + 2) := lt_of_le_of_lt h1 hn
                have h3 := (lt_div_iff₀ hR_pos).mp (show 1 / ((n : ℝ) + 2) < (R - euclidNorm x) / R from h2)
                nlinarith
              · rintro ⟨n, hn⟩
                have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
                nlinarith
            have hmono : Monotone (fun n : ℕ => {x : Vec d | euclidNorm x ≤ (1 - 1 / ((n : ℝ) + 2)) * R}) := by
              intro m n hmn x hx
              simp only [mem_setOf_eq] at hx ⊢
              have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
              nlinarith
            have hscale_n : ∀ n : ℕ,
                (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ (1 - 1 / ((n : ℝ) + 2)) * R} =
                ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ d) *
                  (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} := by
              intro n
              set c : ℝ := 1 - 1 / ((n : ℝ) + 2)
              have hc_pos : 0 < c := by
                dsimp only [c]; have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
                linarith
              have hsm : {x : Vec d | euclidNorm x ≤ c * R} = c • {x : Vec d | euclidNorm x ≤ R} := by
                ext x; simp only [mem_setOf_eq, mem_smul_set]; constructor
                · intro hx
                  refine ⟨c⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩
                  rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hc_pos)]
                  have := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc_pos.le)
                  rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
                · rintro ⟨y, hy, rfl⟩
                  rw [euclidNorm_smul, abs_of_pos hc_pos]; exact mul_le_mul_of_nonneg_left hy hc_pos.le
              rw [hsm, Measure.addHaar_smul_of_nonneg volume hc_pos.le, Module.finrank_fin_fun]
            have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (volume : Measure (Vec d))) hmono
            rw [← hun] at htend
            have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ d) *
                (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R})
                Filter.atTop (nhds ((volume : Measure (Vec d)) {x : Vec d | euclidNorm x < R})) :=
              htend.congr fun n => hscale_n n
            have htend_c : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ d) *
                (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R})
                Filter.atTop (nhds (1 * (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R})) := by
              have h1 : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ d) Filter.atTop (nhds ((1 - 0) ^ d)) := by
                refine Filter.Tendsto.pow ?_ d
                refine tendsto_const_nhds.sub ?_
                have hdiv : Filter.Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
                exact hdiv.congr fun n => by push_cast; ring_nf
              simp only [sub_zero, one_pow] at h1
              have h2 : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ d))
                  Filter.atTop (nhds 1) := by
                simpa only [Function.comp_def, ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp h1
              -- Note: vol({‖x‖₂ ≤ R}) < ⊤ because {‖x‖₂ ≤ R} ⊆ [-R, R]^d
              have hfin_ball : (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} ≠ ⊤ := by
                have hbox : {x : Vec d | euclidNorm x ≤ R} ⊆ Set.univ.pi (fun _ : Fin d => Icc (-R) R) := by
                  intro x hx i _
                  have hx' : euclidNorm x ≤ R := hx
                  have hxi : (x i) ^ 2 ≤ R ^ 2 := by
                    have h1 : (x i) ^ 2 ≤ euclidNormSq x :=
                      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                    rw [← euclidNorm_sq x] at h1; nlinarith [euclidNorm_nonneg x, hx']
                  exact abs_le.mp (by nlinarith [abs_nonneg (x i), sq_abs (x i), hR_pos.le])
                refine ne_top_of_le_ne_top ?_ (measure_mono hbox)
                rw [volume_pi, Measure.pi_pi]
                exact ENNReal.prod_ne_top fun _ _ => by simp
              exact ENNReal.Tendsto.mul_const h2 (Or.inr hfin_ball)
            rw [one_mul] at htend_c
            exact (tendsto_nhds_unique htend htend_c).symm
          calc (volume : Measure (Vec d)) (S_t ∩ {x : Vec d | s * euclidNorm x < coord0 x})
              ≤ (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R ∧ s * euclidNorm x < coord0 x} :=
                measure_mono fun x ⟨hx1, hx2⟩ => ⟨hsub_hi hx1, hx2⟩
            _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
                  (volume : Measure (Vec d)) {x : Vec d | euclidNorm x ≤ R} :=
                ball_spherical_cap_volume hs0 hs_le hR_pos
            _ = ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
                  (volume : Measure (Vec d)) {x : Vec d | euclidNorm x < R} := by rw [hball_eq]
            _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
                  (volume : Measure (Vec d)) S_t :=
                mul_le_mul_of_nonneg_left (measure_mono hsub_lo) zero_le
      · -- Unbounded: S_t contains arbitrarily large balls, hence vol S_t = ⊤
        have hvol_top : (volume : Measure (Vec d)) S_t = ⊤ := by
          by_contra hfin
          -- Actually, if S_t is unbounded, S_t contains every ball {‖x‖₂ ≤ R}, hence S_t = univ!
          have huniv : S_t = Set.univ := by
            ext x; simp only [mem_univ, iff_true]
            rw [not_bddAbove_iff] at hbdd
            obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hbdd (euclidNorm x)
            exact lt_of_lt_of_le hy (hf_anti (euclidNorm_nonneg x) (euclidNorm_nonneg y) hxy.le)
          rw [huniv] at hfin
          -- vol(univ : Set (Vec d)) = ⊤ for d ≥ 1
          have htop : (volume : Measure (Vec d)) Set.univ = ⊤ := by
            have h1 : (Set.univ : Set (Vec d)) = Set.univ.pi (fun _ : Fin d => (Set.univ : Set ℝ)) := by
              ext x; simp
            rw [h1, volume_pi, Measure.pi_pi]
            have i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
            have hprod := Finset.mul_prod_erase Finset.univ (fun _ : Fin d => (volume : Measure ℝ) Set.univ) (Finset.mem_univ i0)
            rw [← hprod, Real.volume_univ]
            refine ENNReal.top_mul ?_
            rw [Finset.prod_ne_zero_iff]
            intro i _; exact ENNReal.top_ne_zero
          exact hfin htop
        rw [hvol_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
        exact le_top
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, empty_inter, measure_empty]; exact zero_le
  -- Apply Tonelli to layer-cake representation of f(‖x‖₂)
  have hlayer : ∀ (E : Set (Vec d)), MeasurableSet E →
      L_law E = ∫⁻ t in Ioi (0 : ℝ), (volume : Measure (Vec d)) ({x : Vec d | t < f (euclidNorm x)} ∩ E) ∂volume := by
    intro E hE
    rw [hL_dens, withDensity_apply _ hE]
    have hpt : ∀ x : Vec d, ENNReal.ofReal (f (euclidNorm x)) =
        ∫⁻ t in Ioi (0 : ℝ), (if t < f (euclidNorm x) then (1 : ENNReal) else 0) ∂volume := by
      intro x
      have hsub : (∫⁻ t in Ioi (0 : ℝ), (if t < f (euclidNorm x) then (1 : ENNReal) else 0) ∂volume) =
          (volume : Measure ℝ) (Ioo 0 (f (euclidNorm x))) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        have heq : Set.indicator (Ioi (0 : ℝ)) (fun t => if t < f (euclidNorm x) then (1 : ENNReal) else 0) =
            Set.indicator (Ioo 0 (f (euclidNorm x))) (fun _ => 1) := by
          ext t; by_cases h0 : 0 < t <;> by_cases h1 : t < f (euclidNorm x) <;> simp [Set.indicator, h0, h1]
        rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_one]
      rw [hsub, Real.volume_Ioo, sub_zero]
    simp_rw [hpt]
    have hmeas_pair : Measurable (fun p : Vec d × ℝ => if p.2 < f (euclidNorm p.1) then (1 : ENNReal) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd (hf_meas.comp measurable_fst)) measurable_const measurable_const
    rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hmt : MeasurableSet {x : Vec d | t < f (euclidNorm x)} :=
      measurableSet_lt measurable_const hf_meas
    rw [← lintegral_indicator hE]
    have heq : Set.indicator E (fun x => if t < f (euclidNorm x) then (1 : ENNReal) else 0) =
        Set.indicator ({x : Vec d | t < f (euclidNorm x)} ∩ E) (fun _ => 1) := by
      ext x; by_cases hx1 : t < f (euclidNorm x) <;> by_cases hx2 : x ∈ E <;> simp [Set.indicator, hx1, hx2]
    rw [heq, lintegral_indicator (hmt.inter hE), setLIntegral_one]
  have henn : L_law {x : Vec d | s * euclidNorm x < coord0 x} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) := by
    rw [hlayer _ hE_meas]
    calc ∫⁻ t in Ioi (0 : ℝ), (volume : Measure (Vec d)) ({x : Vec d | t < f (euclidNorm x)} ∩
            {x : Vec d | s * euclidNorm x < coord0 x}) ∂volume
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
            (volume : Measure (Vec d)) {x : Vec d | t < f (euclidNorm x)} ∂volume :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => hlevel_cap t (mem_Ioi.mp ht)
      _ = ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) *
            ∫⁻ t in Ioi (0 : ℝ), (volume : Measure (Vec d)) ({x : Vec d | t < f (euclidNorm x)} ∩ Set.univ) ∂volume := by
          simp_rw [inter_univ]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) * L_law Set.univ := by
          rw [← hlayer Set.univ MeasurableSet.univ]
      _ = ENNReal.ofReal (Real.exp (-(d : ℝ) * s ^ 2 / 2)) := by rw [measure_univ, mul_one]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto

/-- **Lemma 3, Part 1 (`lem:radial-tail`, eq. (8))**:
For every `d ≥ 2` and any radial log-concave density `g(r) = c_d r^(d-1) exp(-φ(r))`
on `(0, B)` (`B ∈ (0, ∞]` represented as `B : WithTop ℝ`, `φ : ℝ → ℝ` convex and
nondecreasing on `{r ≥ 0 | (r : WithTop ℝ) < B}`, `∫_{Ioi 0} g = 1`, `∫_{Ioi 0} r² g = d`),
we have `∫_{Ioi u} g ≤ 4 * exp(-(√d / 24) * (u - 12 √d))` for all `u ≥ 12 √d`. -/
theorem radial_tail_bound {d : ℕ} (hd : 2 ≤ d)
    {c_d : ℝ} (hc_pos : 0 < c_d)
    {B : WithTop ℝ} (hB_pos : (0 : WithTop ℝ) < B)
    {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < B} φ)
    (hφ_mono : MonotoneOn φ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < B})
    (g : ℝ → ℝ)
    (hg_def : ∀ r : ℝ, 0 < r →
      g r = if (r : WithTop ℝ) < B then c_d * r ^ (d - 1) * Real.exp (-φ r) else 0)
    (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_one : ∫ r in Ioi (0 : ℝ), g r = 1)
    (hg_sq_int : IntegrableOn (fun r : ℝ => r ^ 2 * g r) (Ioi 0) volume)
    (hg_sq : ∫ r in Ioi (0 : ℝ), r ^ 2 * g r = (d : ℝ)) :
    ∀ u : ℝ, 12 * Real.sqrt (d : ℝ) ≤ u →
      ∫ r in Ioi u, g r ≤ 4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- Nonnegativity of g on (0, ∞)
  have hg_nn : ∀ r : ℝ, 0 < r → 0 ≤ g r := by
    intro r hr; rw [hg_def r hr]; split_ifs; positivity; exact le_rfl
  -- Step 1: For EVERY r₀ ∈ (0, B), g(r₀) * r₀ ≤ d
  have hgr_le_d : ∀ r₀ : ℝ, 0 < r₀ → (r₀ : WithTop ℝ) < B → g r₀ * r₀ ≤ (d : ℝ) := by
    intro r₀ hr₀ hB₀
    have hlow : ∀ r ∈ Ioo (0 : ℝ) r₀, g r₀ * (r / r₀) ^ (d - 1) ≤ g r := by
      intro r ⟨hr0, hrr₀⟩
      have hBr : (r : WithTop ℝ) < B := lt_trans (WithTop.coe_lt_coe.mpr hrr₀) hB₀
      rw [hg_def r hr0, if_pos hBr, hg_def r₀ hr₀, if_pos hB₀]
      have hφ_le : φ r ≤ φ r₀ := hφ_mono ⟨hr0.le, hBr⟩ ⟨hr₀.le, hB₀⟩ hrr₀.le
      have hexp : Real.exp (-φ r₀) ≤ Real.exp (-φ r) := Real.exp_le_exp.mpr (by linarith)
      have hpow : r₀ ^ (d - 1) * (r / r₀) ^ (d - 1) = r ^ (d - 1) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
      calc c_d * r₀ ^ (d - 1) * Real.exp (-φ r₀) * (r / r₀) ^ (d - 1)
          = c_d * (r₀ ^ (d - 1) * (r / r₀) ^ (d - 1)) * Real.exp (-φ r₀) := by ring
        _ = c_d * r ^ (d - 1) * Real.exp (-φ r₀) := by rw [hpow]
        _ ≤ c_d * r ^ (d - 1) * Real.exp (-φ r) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hint_pow : IntegrableOn (fun r : ℝ => g r₀ * (r / r₀) ^ (d - 1)) (Ioo 0 r₀) volume :=
      ((continuous_id.div_const r₀).pow (d - 1)).const_mul (g r₀) |>.continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hval_pow : ∫ r in Ioo (0 : ℝ) r₀, g r₀ * (r / r₀) ^ (d - 1) = g r₀ * r₀ / (d : ℝ) := by
      rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hr₀.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := r₀)
        (f := fun r : ℝ => r₀ * (r / r₀) ^ d / (d : ℝ))
        (f' := fun r : ℝ => (r / r₀) ^ (d - 1))
        (fun r _ => by
          have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel (by omega)
          have h1 : HasDerivAt (fun x : ℝ => (x / r₀) ^ d) ((d : ℝ) * (r / r₀) ^ (d - 1) * (1 / r₀)) r := by
            have ha : HasDerivAt (fun x : ℝ => x / r₀) (1 / r₀) r := by
              simpa [one_div] using (hasDerivAt_id r).div_const r₀
            convert ha.pow d using 1
          have h2 := (h1.const_mul r₀).div_const (d : ℝ)
          convert h2 using 1
          field_simp [hr₀.ne', hd_pos.ne'])
        (((continuous_id.div_const r₀).pow (d - 1)).intervalIntegrable 0 r₀)
      rw [hftc, div_self hr₀.ne', one_pow, zero_div, zero_pow (by omega : d ≠ 0)]
      ring
    have hmono1 : g r₀ * r₀ / (d : ℝ) ≤ ∫ r in Ioo (0 : ℝ) r₀, g r := by
      rw [← hval_pow]
      exact setIntegral_mono_on hint_pow (hg_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hlow
    have hmono2 : ∫ r in Ioo (0 : ℝ) r₀, g r ≤ ∫ r in Ioi (0 : ℝ), g r :=
      setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => hg_nn r (mem_Ioi.mp hr))
        (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
    rw [hg_one] at hmono2
    exact (div_le_one hd_pos).mp (le_trans hmono1 hmono2)
  -- Define h(r) = φ(r) - (d - 1) log r - log c_d on (0, B)
  let h : ℝ → ℝ := fun r => φ r - ((d : ℝ) - 1) * Real.log r - Real.log c_d
  -- Step 2: For any r₀ ∈ (0, B) with r₀ ≥ 6 √d, there cannot exist s ∈ (r₀, B) with h(s) ≤ h(r₀)
  -- (equivalently, h is strictly increasing on [6 √d, B), i.e. the mode r_* < 6 √d!)
  have hmode_lt : ∀ r₀ s : ℝ, 6 * Real.sqrt (d : ℝ) ≤ r₀ → r₀ < s → (s : WithTop ℝ) < B →
      h r₀ < h s := by
    intro r₀ s hr₀_ge hlt hBs
    by_contra hle; push_neg at hle
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr₀_ge
    have hBr₀ : (r₀ : WithTop ℝ) < B := lt_trans (WithTop.coe_lt_coe.mpr hlt) hBs
    -- From h(s) ≤ h(r₀): (φ(s) - φ(r₀)) / (s - r₀) ≤ (d - 1) * (log s - log r₀) / (s - r₀) ≤ (d - 1) / r₀
    have hslope_s : (φ s - φ r₀) / (s - r₀) ≤ ((d : ℝ) - 1) / r₀ := by
      have hlog : Real.log s - Real.log r₀ ≤ (s - r₀) / r₀ := by
        rw [← Real.log_div (by linarith) hr₀_pos.ne']
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < s) hr₀_pos)
        have hrew : s / r₀ - 1 = (s - r₀) / r₀ := by field_simp [hr₀_pos.ne']
        linarith
      have hφ_diff : φ s - φ r₀ ≤ ((d : ℝ) - 1) * (Real.log s - Real.log r₀) := by
        dsimp only [h] at hle; linarith
      rw [div_le_iff₀ (by linarith : 0 < s - r₀)]
      have hmul := mul_le_mul_of_nonneg_left hlog hd1_pos.le
      have hrew : ((d : ℝ) - 1) / r₀ * (s - r₀) = ((d : ℝ) - 1) * ((s - r₀) / r₀) := by ring
      linarith
    -- By convexity of φ, for all r ∈ (0, r₀), φ(r₀) - φ(r) ≤ (d - 1)
    have hg_upper : ∀ r ∈ Ioo (0 : ℝ) r₀, g r ≤ g r₀ * Real.exp ((d : ℝ) - 1) * (r / r₀) ^ (d - 1) := by
      intro r ⟨hr0, hrr₀⟩
      have hBr : (r : WithTop ℝ) < B := lt_trans (WithTop.coe_lt_coe.mpr hrr₀) hBr₀
      have hsec' : (φ r₀ - φ r) / (r₀ - r) ≤ (φ s - φ r₀) / (s - r₀) := by
        have := hφ_conv.secant_mono ⟨hr₀_pos.le, hBr₀⟩ ⟨hr0.le, hBr⟩ ⟨(by linarith : 0 ≤ s), hBs⟩
          (ne_of_lt hrr₀) (ne_of_gt hlt) (by linarith : r ≤ s)
        -- (φ r - φ r₀)/(r - r₀) = (φ r₀ - φ r)/(r₀ - r)
        have h1 : (φ r - φ r₀) / (r - r₀) = (φ r₀ - φ r) / (r₀ - r) := by
          rw [← neg_div_neg_eq]; ring_nf
        rwa [h1] at this
      have hφ_diff : φ r₀ - φ r ≤ (d : ℝ) - 1 := by
        have h1 := (div_le_iff₀ (by linarith : 0 < r₀ - r)).mp (le_trans hsec' hslope_s)
        have h2 : ((d : ℝ) - 1) / r₀ * (r₀ - r) ≤ (d : ℝ) - 1 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hr₀_pos]; nlinarith
        linarith
      rw [hg_def r hr0, if_pos hBr, hg_def r₀ hr₀_pos, if_pos hBr₀]
      have hexp : Real.exp (-φ r) ≤ Real.exp (-φ r₀) * Real.exp ((d : ℝ) - 1) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hpow : r₀ ^ (d - 1) * (r / r₀) ^ (d - 1) = r ^ (d - 1) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hr₀_pos.ne')]
      calc c_d * r ^ (d - 1) * Real.exp (-φ r)
          ≤ c_d * r ^ (d - 1) * (Real.exp (-φ r₀) * Real.exp ((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = c_d * (r₀ ^ (d - 1) * (r / r₀) ^ (d - 1)) * (Real.exp (-φ r₀) * Real.exp ((d : ℝ) - 1)) := by
            rw [hpow]
        _ = c_d * r₀ ^ (d - 1) * Real.exp (-φ r₀) * Real.exp ((d : ℝ) - 1) * (r / r₀) ^ (d - 1) := by ring
    -- Integrate over (0, λ r₀) with λ = (2 e)⁻¹: mass ≤ (1/e) * 2^(-d) ≤ 1/(4e) < 1/10
    set lam : ℝ := (2 * Real.exp 1)⁻¹
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt1 : lam < 1 := by
      dsimp only [lam]; rw [inv_lt_one_iff₀]; right; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsmall : ∫ r in Ioo (0 : ℝ) (lam * r₀), g r ≤ 1 / 10 := by
      have hint_u : IntegrableOn (fun r : ℝ => g r₀ * Real.exp ((d : ℝ) - 1) * (r / r₀) ^ (d - 1))
          (Ioo 0 (lam * r₀)) volume :=
        (((continuous_id.div_const r₀).pow (d - 1)).const_mul _).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have h1 : ∫ r in Ioo (0 : ℝ) (lam * r₀), g r ≤
          ∫ r in Ioo (0 : ℝ) (lam * r₀), g r₀ * Real.exp ((d : ℝ) - 1) * (r / r₀) ^ (d - 1) := by
        refine setIntegral_mono_on (hg_int.mono_set Ioo_subset_Ioi_self) hint_u measurableSet_Ioo ?_
        intro r hr; exact hg_upper r ⟨hr.1, lt_trans hr.2 (by nlinarith)⟩
      have hval : ∫ r in Ioo (0 : ℝ) (lam * r₀), g r₀ * Real.exp ((d : ℝ) - 1) * (r / r₀) ^ (d - 1) =
          (g r₀ * r₀ / (d : ℝ)) * Real.exp ((d : ℝ) - 1) * lam ^ d := by
        rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ lam * r₀)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := lam * r₀)
          (f := fun r : ℝ => r₀ * (r / r₀) ^ d / (d : ℝ))
          (f' := fun r : ℝ => (r / r₀) ^ (d - 1))
          (fun r _ => by
            have h1 : HasDerivAt (fun x : ℝ => (x / r₀) ^ d) ((d : ℝ) * (r / r₀) ^ (d - 1) * (1 / r₀)) r := by
              have ha : HasDerivAt (fun x : ℝ => x / r₀) (1 / r₀) r := by
                simpa [one_div] using (hasDerivAt_id r).div_const r₀
              convert ha.pow d using 1
            convert (h1.const_mul r₀).div_const (d : ℝ) using 1
            field_simp [hr₀_pos.ne', hd_pos.ne'])
          (((continuous_id.div_const r₀).pow (d - 1)).intervalIntegrable 0 (lam * r₀))
        rw [hftc, mul_div_cancel_right₀ _ hr₀_pos.ne', zero_div, zero_pow (by omega : d ≠ 0)]
        ring
      rw [hval] at h1
      have hgr1 : g r₀ * r₀ / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (hgr_le_d r₀ hr₀_pos hBr₀)
      have hprod : Real.exp ((d : ℝ) - 1) * lam ^ d = (Real.exp 1)⁻¹ * (2 : ℝ)⁻¹ ^ d := by
        dsimp only [lam]
        rw [mul_inv, mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
        calc Real.exp ((d : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ d * Real.exp ((d : ℝ) * -1))
            = (Real.exp ((d : ℝ) - 1) * Real.exp ((d : ℝ) * -1)) * (2 : ℝ)⁻¹ ^ d := by ring
          _ = Real.exp (-1) * (2 : ℝ)⁻¹ ^ d := by
              rw [← Real.exp_add, show ((d : ℝ) - 1) + (d : ℝ) * -1 = -1 by ring]
      have hbound : (Real.exp 1)⁻¹ * (2 : ℝ)⁻¹ ^ d ≤ 1 / 10 := by
        have h2d : (2 : ℝ)⁻¹ ^ d ≤ 1 / 4 := by
          have : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
          linarith [show ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 by norm_num]
        have heinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
          have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg zero_le_one 3
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) d]
      have hnn : 0 ≤ Real.exp ((d : ℝ) - 1) * lam ^ d := by positivity
      calc ∫ r in Ioo (0 : ℝ) (lam * r₀), g r
          ≤ (g r₀ * r₀ / (d : ℝ)) * (Real.exp ((d : ℝ) - 1) * lam ^ d) := by linarith
        _ ≤ 1 * (Real.exp ((d : ℝ) - 1) * lam ^ d) := mul_le_mul_of_nonneg_right hgr1 hnn
        _ = (Real.exp 1)⁻¹ * (2 : ℝ)⁻¹ ^ d := by rw [one_mul, hprod]
        _ ≤ 1 / 10 := hbound
    -- Therefore ∫_{Ici (lam * r₀)} g ≥ 9/10, and Markov on E[ρ²] = d gives d ≥ (9/10) * (lam * r₀)²
    -- Contradicting r₀ ≥ 6 √d (since 9/10 * (6 / (2e))² = 81 / (10 e²) > 1.09 > 1)!
    have htail_ge : 9 / 10 ≤ ∫ r in Ici (lam * r₀), g r := by
      have hsplit : Ioi (0 : ℝ) = Ioo 0 (lam * r₀) ∪ Ici (lam * r₀) := by
        ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
        · intro hr; by_cases h' : r < lam * r₀; exact Or.inl ⟨hr, h'⟩; exact Or.inr (not_lt.mp h')
        · rintro (⟨hr, _⟩ | hr); exact hr; linarith [mul_pos hlam_pos hr₀_pos]
      have hdisj : Disjoint (Ioo (0 : ℝ) (lam * r₀)) (Ici (lam * r₀)) :=
        Set.disjoint_left.mpr fun r h1 h2 => not_le.mpr h1.2 (mem_Ici.mp h2)
      have hsum : (∫ r in Ioo (0 : ℝ) (lam * r₀), g r) + (∫ r in Ici (lam * r₀), g r) = 1 := by
        rw [← setIntegral_union hdisj measurableSet_Ici (hg_int.mono_set Ioo_subset_Ioi_self)
              (hg_int.mono_set fun r hr => lt_of_lt_of_le (mul_pos hlam_pos hr₀_pos) hr),
            ← hsplit, hg_one]
      linarith
    have hmarkov : (lam * r₀) ^ 2 * (9 / 10) ≤ (d : ℝ) := by
      calc (lam * r₀) ^ 2 * (9 / 10)
          ≤ (lam * r₀) ^ 2 * ∫ r in Ici (lam * r₀), g r :=
            mul_le_mul_of_nonneg_left htail_ge (sq_nonneg _)
        _ = ∫ r in Ici (lam * r₀), (lam * r₀) ^ 2 * g r := (integral_const_mul _ _).symm
        _ ≤ ∫ r in Ici (lam * r₀), r ^ 2 * g r := by
            refine setIntegral_mono_on ((hg_int.mono_set fun r hr => lt_of_lt_of_le (mul_pos hlam_pos hr₀_pos) hr).const_mul _)
              (hg_sq_int.mono_set fun r hr => lt_of_lt_of_le (mul_pos hlam_pos hr₀_pos) hr)
              measurableSet_Ici fun r hr => ?_
            have hr_ge : lam * r₀ ≤ r := mem_Ici.mp hr
            exact mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hlam_pos hr₀_pos])
              (hg_nn r (lt_of_lt_of_le (mul_pos hlam_pos hr₀_pos) hr_ge))
        _ ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 * g r :=
            setIntegral_mono_set hg_sq_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => mul_nonneg (sq_nonneg r) (hg_nn r (mem_Ioi.mp hr)))
              (Filter.Eventually.of_forall fun r hr => lt_of_lt_of_le (mul_pos hlam_pos hr₀_pos) hr)
        _ = (d : ℝ) := hg_sq
    -- Contradiction: (lam * r₀)² * (9/10) ≥ (3 / e)² * d * (9/10) = 81/(10 e²) * d > d (since e < 2.72 → 10 e² < 74 < 81)
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hlam_r0 : 3 * Real.sqrt (d : ℝ) / Real.exp 1 ≤ lam * r₀ := by
      dsimp only [lam]
      have h1 : 3 * Real.sqrt (d : ℝ) / Real.exp 1 = (2 * Real.exp 1)⁻¹ * (6 * Real.sqrt (d : ℝ)) := by
        field_simp [(Real.exp_pos 1).ne']; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hr₀_ge (by positivity)
    have hsq_ge : (3 * Real.sqrt (d : ℝ) / Real.exp 1) ^ 2 ≤ (lam * r₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlam_r0 2
    have hsq_val : (3 * Real.sqrt (d : ℝ) / Real.exp 1) ^ 2 * (9 / 10) =
        81 / (10 * (Real.exp 1) ^ 2) * (d : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have h81 : 1 < 81 / (10 * (Real.exp 1) ^ 2) := by
      rw [one_lt_div (by positivity)]
      nlinarith [Real.exp_pos 1]
    nlinarith
  -- Step 3: Exponential tail for u ≥ 12 √d
  intro u hu
  set r₀ : ℝ := 6 * Real.sqrt (d : ℝ)
  have hr₀_pos : 0 < r₀ := by positivity
  by_cases hB2 : ((2 * r₀ : ℝ) : WithTop ℝ) < B
  · -- 12 √d = 2 r₀ < B: for all r ∈ [2 r₀, B), h(r) - h(2 r₀) ≥ ((d-1)/(2 r₀)) * (r - 2 r₀)
    have hBr₀ : (r₀ : WithTop ℝ) < B := lt_trans (WithTop.coe_lt_coe.mpr (by linarith)) hB2
    -- From hmode_lt: for all s ∈ (r₀, 2 r₀), h(r₀) < h(s)
    -- Therefore (φ(s) - φ(r₀)) / (s - r₀) > (d - 1) * (log s - log r₀) / (s - r₀) ≥ (d - 1) / s
    -- By convexity of φ, for any r ∈ (2 r₀, B), (φ(r) - φ(2 r₀)) / (r - 2 r₀) ≥ (d - 1) / r₀
    have hg_decay : ∀ r : ℝ, 2 * r₀ ≤ r →
        g r ≤ g (2 * r₀) * Real.exp (-((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀)) := by
      intro r hr
      by_cases hBr : (r : WithTop ℝ) < B
      · rcases eq_or_lt_of_le hr with rfl | hr_gt
        · simp
        · -- Show (φ r - φ (2 r₀)) / (r - 2 r₀) ≥ (d - 1) / r₀ by letting s ↓ r₀
          have hslope_ge : ((d : ℝ) - 1) / r₀ ≤ (φ r - φ (2 * r₀)) / (r - 2 * r₀) := by
            by_contra hlt; push_neg at hlt
            -- Pick s ∈ (r₀, 2 r₀) close enough to r₀ so (d - 1) / s > (φ r - φ (2 r₀)) / (r - 2 r₀)
            set slope := (φ r - φ (2 * r₀)) / (r - 2 * r₀)
            have hgap : 0 < ((d : ℝ) - 1) / r₀ - slope := by linarith
            -- Choose ε > 0 with ε < r₀ and (d - 1) / (r₀ + ε) > slope
            have hex_s : ∃ s : ℝ, r₀ < s ∧ s < 2 * r₀ ∧ slope < ((d : ℝ) - 1) / s := by
              have hcont : ContinuousAt (fun x : ℝ => ((d : ℝ) - 1) / x) r₀ :=
                continuousAt_const.div continuousAt_id hr₀_pos.ne'
              rw [Metric.continuousAt_iff] at hcont
              obtain ⟨δ, hδ_pos, hδ⟩ := hcont (((d : ℝ) - 1) / r₀ - slope) hgap
              set s := r₀ + min (δ / 2) (r₀ / 2)
              have hs1 : r₀ < s := by dsimp only [s]; linarith [lt_min (half_pos hδ_pos) (half_pos hr₀_pos)]
              have hs2 : s < 2 * r₀ := by dsimp only [s]; linarith [min_le_right (δ / 2) (r₀ / 2)]
              have hdist : dist s r₀ < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith)]
                dsimp only [s]; linarith [min_le_left (δ / 2) (r₀ / 2)]
              have hclose := hδ hdist
              rw [Real.dist_eq, abs_lt] at hclose
              exact ⟨s, hs1, hs2, by linarith⟩
            obtain ⟨s, hs1, hs2, hs_gt⟩ := hex_s
            have hBs : (s : WithTop ℝ) < B := lt_trans (WithTop.coe_lt_coe.mpr hs2) hB2
            have hh_lt : h r₀ < h s := hmode_lt r₀ s le_rfl hs1 hBs
            -- log s - log r₀ ≥ (s - r₀) / s (from log(r₀/s) ≤ r₀/s - 1 = -(s - r₀)/s)
            have hlog_ge : (s - r₀) / s ≤ Real.log s - Real.log r₀ := by
              have h1 := Real.log_le_sub_one_of_pos (div_pos hr₀_pos (by linarith : 0 < s))
              rw [Real.log_div hr₀_pos.ne' (by linarith : 0 < s).ne'] at h1
              have hrew : 1 - r₀ / s = (s - r₀) / s := by field_simp [(by linarith : 0 < s).ne']
              linarith
            have hφ_s : ((d : ℝ) - 1) / s < (φ s - φ r₀) / (s - r₀) := by
              rw [lt_div_iff₀ (by linarith : 0 < s - r₀)]
              have hφ_gt : ((d : ℝ) - 1) * (Real.log s - Real.log r₀) < φ s - φ r₀ := by
                dsimp only [h] at hh_lt; linarith
              have hmul := mul_le_mul_of_nonneg_left hlog_ge hd1_pos.le
              have hrew : ((d : ℝ) - 1) / s * (s - r₀) = ((d : ℝ) - 1) * ((s - r₀) / s) := by ring
              linarith
            -- By convexity of φ on [r₀, s, 2r₀, r]:
            -- (φ s - φ r₀)/(s - r₀) ≤ (φ (2r₀) - φ s)/(2r₀ - s) ≤ (φ r - φ (2r₀))/(r - 2r₀) = slope
            have hconv1 : (φ s - φ r₀) / (s - r₀) ≤ (φ (2 * r₀) - φ s) / (2 * r₀ - s) := by
              have := hφ_conv.secant_mono ⟨(by linarith : 0 ≤ s), hBs⟩ ⟨hr₀_pos.le, hBr₀⟩
                ⟨(by linarith : 0 ≤ 2 * r₀), hB2⟩ (ne_of_lt hs1) (ne_of_gt hs2) (by linarith)
              have h1 : (φ r₀ - φ s) / (r₀ - s) = (φ s - φ r₀) / (s - r₀) := by
                rw [← neg_div_neg_eq]; ring_nf
              rwa [h1] at this
            have hconv2 : (φ (2 * r₀) - φ s) / (2 * r₀ - s) ≤ slope := by
              have := hφ_conv.secant_mono ⟨(by linarith : 0 ≤ 2 * r₀), hB2⟩ ⟨(by linarith : 0 ≤ s), hBs⟩
                ⟨(by linarith : 0 ≤ r), hBr⟩ (ne_of_lt hs2) (ne_of_gt hr_gt) (by linarith)
              have h1 : (φ s - φ (2 * r₀)) / (s - 2 * r₀) = (φ (2 * r₀) - φ s) / (2 * r₀ - s) := by
                rw [← neg_div_neg_eq]; ring_nf
              rwa [h1] at this
            linarith
          -- Combine φ(r) - φ(2 r₀) ≥ ((d-1)/r₀)(r - 2r₀) with (d-1) log(r/(2r₀)) ≤ ((d-1)/(2r₀))(r - 2r₀)
          have hφ_ge : ((d : ℝ) - 1) / r₀ * (r - 2 * r₀) ≤ φ r - φ (2 * r₀) :=
            (le_div_iff₀ (by linarith : 0 < r - 2 * r₀)).mp hslope_ge
          have hlog_le : Real.log (r / (2 * r₀)) ≤ (r - 2 * r₀) / (2 * r₀) := by
            have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < r) (by positivity : 0 < 2 * r₀))
            have hrew : r / (2 * r₀) - 1 = (r - 2 * r₀) / (2 * r₀) := by field_simp [hr₀_pos.ne']
            linarith
          have hh_diff : ((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀) ≤ h r - h (2 * r₀) := by
            dsimp only [h]
            have hlog_sub : Real.log r - Real.log (2 * r₀) = Real.log (r / (2 * r₀)) :=
              (Real.log_div (by linarith : 0 < r).ne' (by positivity : 0 < 2 * r₀).ne').symm
            have hmul := mul_le_mul_of_nonneg_left hlog_le hd1_pos.le
            have hrew1 : ((d : ℝ) - 1) * ((r - 2 * r₀) / (2 * r₀)) = ((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀) := by ring
            have hrew2 : ((d : ℝ) - 1) / r₀ * (r - 2 * r₀) - ((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀) =
                ((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀) := by ring
            have hmul' : ((d : ℝ) - 1) * (Real.log r - Real.log (2 * r₀)) ≤ ((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀) := by
              rw [hlog_sub]; linarith
            linarith
          -- Exponentiate -h(r) ≤ -h(2 r₀) - ((d-1)/(2 r₀))(r - 2 r₀)
          have hg_eq_exp : ∀ x : ℝ, 0 < x → (x : WithTop ℝ) < B → g x = Real.exp (-h x) := by
            intro x hx hBx
            rw [hg_def x hx, if_pos hBx]
            dsimp only [h]
            have h1 : -(φ x - ((d : ℝ) - 1) * Real.log x - Real.log c_d) =
                Real.log c_d + Real.log x * ((d : ℝ) - 1) + (-φ x) := by ring
            rw [h1, Real.exp_add, Real.exp_add, Real.exp_log hc_pos,
                ← Real.rpow_def_of_pos hx,
                show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp,
                Real.rpow_natCast]
          rw [hg_eq_exp r (by linarith) hBr, hg_eq_exp (2 * r₀) (by positivity) hB2, ← Real.exp_add]
          have hneg : -((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀) = -(((d : ℝ) - 1) / (2 * r₀) * (r - 2 * r₀)) := by ring
          exact Real.exp_le_exp.mpr (by linarith)
      · rw [hg_def r (by linarith), if_neg hBr]
        exact mul_nonneg (hg_nn _ (by positivity)) (Real.exp_pos _).le
    -- Integrate hg_decay over Ioi u (with u ≥ 2 r₀ = 12 √d)
    set α_rate : ℝ := ((d : ℝ) - 1) / (2 * r₀)
    have hα_pos : 0 < α_rate := by positivity
    have hα_ge : Real.sqrt (d : ℝ) / 24 ≤ α_rate := by
      dsimp only [α_rate, r₀]
      -- (d - 1) / (12 √d) ≥ √d / 24 ↔ 2(d - 1) ≥ d ↔ d ≥ 2!
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      nlinarith
    have hint_exp : IntegrableOn (fun r : ℝ => g (2 * r₀) * Real.exp (-α_rate * (r - 2 * r₀))) (Ioi u) volume := by
      have heq : (fun r : ℝ => g (2 * r₀) * Real.exp (-α_rate * (r - 2 * r₀))) =
          fun r => (g (2 * r₀) * Real.exp (α_rate * (2 * r₀))) * Real.exp (-α_rate * r) := by
        ext r; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [heq]
      exact (integrableOn_exp_mul_Ioi (show -α_rate < 0 by linarith) u).const_mul _
    have hval_exp : ∫ r in Ioi u, g (2 * r₀) * Real.exp (-α_rate * (r - 2 * r₀)) =
        (g (2 * r₀) / α_rate) * Real.exp (-α_rate * (u - 2 * r₀)) := by
      have heq : ∀ r : ℝ, g (2 * r₀) * Real.exp (-α_rate * (r - 2 * r₀)) =
          (g (2 * r₀) * Real.exp (α_rate * (2 * r₀))) * Real.exp (-α_rate * r) := by
        intro r; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp_rw [heq]
      rw [integral_const_mul, integral_exp_mul_Ioi (show -α_rate < 0 by linarith) u]
      have hrew : g (2 * r₀) * Real.exp (α_rate * (2 * r₀)) * (-Real.exp (-α_rate * u) / -α_rate) =
          (g (2 * r₀) / α_rate) * (Real.exp (α_rate * (2 * r₀)) * Real.exp (-α_rate * u)) := by
        field_simp [hα_pos.ne']
      rw [hrew, ← Real.exp_add]; congr 2; ring
    have hcoeff_le : g (2 * r₀) / α_rate ≤ 4 := by
      -- g(2 r₀) * (2 r₀) ≤ d (by hgr_le_d) and 1 / α_rate = 2 r₀ / (d - 1), so g(2 r₀) / α_rate ≤ d / (d - 1) ≤ 2 ≤ 4!
      have hgr2 := hgr_le_d (2 * r₀) (by positivity) hB2
      dsimp only [α_rate]
      rw [div_div_eq_mul_div, div_le_iff₀ hd1_pos]
      linarith
    have htail1 : ∫ r in Ioi u, g r ≤ (g (2 * r₀) / α_rate) * Real.exp (-α_rate * (u - 2 * r₀)) := by
      rw [← hval_exp]
      refine setIntegral_mono_on (hg_int.mono_set fun r hr => lt_trans (lt_of_lt_of_le (by positivity) hu) hr)
        hint_exp measurableSet_Ioi fun r hr => ?_
      have h1 := hg_decay r (le_trans (by linarith : 2 * r₀ ≤ u) (mem_Ioi.mp hr).le)
      convert h1 using 2; dsimp only [α_rate]; ring
    have hexp_le : Real.exp (-α_rate * (u - 2 * r₀)) ≤
        Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hu2 : 0 ≤ u - 12 * Real.sqrt (d : ℝ) := by linarith
      have hr2 : 2 * r₀ = 12 * Real.sqrt (d : ℝ) := by dsimp only [r₀]; ring
      rw [hr2]; nlinarith
    calc ∫ r in Ioi u, g r
        ≤ (g (2 * r₀) / α_rate) * Real.exp (-α_rate * (u - 2 * r₀)) := htail1
      _ ≤ 4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))) :=
          mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le (by norm_num)
  · -- Compact-support boundary: B ≤ 2 r₀ = 12 √d ≤ u, so g = 0 on Ioi u!
    have hzero : ∫ r in Ioi u, g r = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hru : u < r := mem_Ioi.mp hr
      have hnotB : ¬ ((r : WithTop ℝ) < B) := by
        intro hlt
        have h1 : ((2 * r₀ : ℝ) : WithTop ℝ) < (r : WithTop ℝ) := WithTop.coe_lt_coe.mpr (by dsimp only [r₀]; linarith)
        exact hB2 (lt_trans h1 hlt)
      rw [hg_def r (by linarith), if_neg hnotB]
    rw [hzero]; positivity

/-- **Lemma 3, Part 2 (`lem:radial-tail`, eq. (9), Universal Quantile Bound)**:
For all `d ≥ 1` and `L ≥ 64`, if `L_law` is a non-degenerate, isotropic, spherically symmetric
log-concave probability law on `ℝᵈ` (and for `d ≥ 2`, satisfies the radial tail bound (8) and
Ball's spherical cap bound), then the unique quantile `t_L` solving `Q(t_L) = exp(-L/8)` satisfies
`t_L ≤ 18 max(√L, L / √d)` and `L / t_L ≥ (1/18) min(√L, √d)`. -/
theorem universal_quantile_bound {d : ℕ} [NeZero d] {L tL : ℝ}
    (hL : 64 ≤ L)
    {L_law : Measure (Vec d)}
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    (hrad : 2 ≤ d → ∀ u : ℝ, 12 * Real.sqrt (d : ℝ) ≤ u →
      L_law.real {x : Vec d | u < euclidNorm x} ≤
        4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))))
    (hcap : 2 ≤ d → ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2)) :
    tL ≤ 18 * max (Real.sqrt L) (L / Real.sqrt (d : ℝ)) ∧
    (1 / 18 : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) ≤ L / tL := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hL_pos : 0 < L := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  -- Helper: if Q(t) < exp(-L/8), then tL ≤ t (since Q is antitone and Q(tL) = exp(-L/8))
  have htL_le_of_Q_lt : ∀ t : ℝ, tailQ L_law t < Real.exp (-L / 8) → tL ≤ t := by
    intro t ht
    by_contra hgt; push_neg at hgt
    have hanti : tailQ L_law tL ≤ tailQ L_law t :=
      measureReal_mono fun x hx => lt_trans hgt hx
    linarith
  have hbound1 : tL ≤ 18 * max (Real.sqrt L) (L / Real.sqrt (d : ℝ)) := by
    by_cases hd2 : 2 ≤ d
    · -- Case d ≥ 2
      set u₀ : ℝ := 12 * Real.sqrt (d : ℝ) + 6 * L / Real.sqrt (d : ℝ)
      have hu₀_pos : 0 < u₀ := by positivity
      have hrad_u0 : L_law.real {x : Vec d | u₀ < euclidNorm x} ≤ 4 * Real.exp (-L / 4) := by
        have h1 := hrad hd2 u₀ (by dsimp only [u₀]; linarith [show 0 ≤ 6 * L / Real.sqrt (d : ℝ) by positivity])
        have hrew : -(Real.sqrt (d : ℝ) / 24) * (u₀ - 12 * Real.sqrt (d : ℝ)) = -L / 4 := by
          dsimp only [u₀]
          have hne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          field_simp [hne]; ring
        rwa [hrew] at h1
      by_cases hLd : L ≤ (d : ℝ)
      · -- Subcase L ≤ d: s = √(L / (2 d)) ≤ 1/√2, t = s * u₀ < 13 √L ≤ 18 √L
        set s : ℝ := Real.sqrt (L / (2 * (d : ℝ)))
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hs2 : s ^ 2 = L / (2 * (d : ℝ)) := Real.sq_sqrt (by positivity)
        have hs2_le : s ^ 2 ≤ 1 / 2 := by rw [hs2, div_le_iff₀ (by positivity)]; linarith
        set t : ℝ := s * u₀
        have hcap_s : L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-L / 4) := by
          have h1 := hcap hd2 s hs0 hs2_le
          have hrew : -(d : ℝ) * s ^ 2 / 2 = -L / 4 := by
            rw [hs2]; field_simp [hd_pos.ne']; ring
          rwa [hrew] at h1
        have hcov : {x : Vec d | t < coord0 x} ⊆
            {x : Vec d | u₀ < euclidNorm x} ∪ {x : Vec d | s * euclidNorm x < coord0 x} := by
          intro x hx
          simp only [mem_setOf_eq, mem_union] at hx ⊢
          by_cases hu : u₀ < euclidNorm x
          · exact Or.inl hu
          · right; push_neg at hu
            have : s * euclidNorm x ≤ s * u₀ := mul_le_mul_of_nonneg_left hu hs0
            linarith
        have hQt : tailQ L_law t ≤ 5 * Real.exp (-L / 4) := by
          calc tailQ L_law t
              ≤ L_law.real ({x : Vec d | u₀ < euclidNorm x} ∪ {x : Vec d | s * euclidNorm x < coord0 x}) :=
                measureReal_mono hcov
            _ ≤ L_law.real {x : Vec d | u₀ < euclidNorm x} +
                L_law.real {x : Vec d | s * euclidNorm x < coord0 x} := measureReal_union_le _ _
            _ ≤ 4 * Real.exp (-L / 4) + Real.exp (-L / 4) := add_le_add hrad_u0 hcap_s
            _ = 5 * Real.exp (-L / 4) := by ring
        have h5_lt : 5 * Real.exp (-L / 4) < Real.exp (-L / 8) := by
          have h1 : (5 : ℝ) < Real.exp (L / 8) := by linarith [Real.add_one_le_exp (L / 8)]
          have h2 : Real.exp (-L / 4) * Real.exp (L / 8) = Real.exp (-L / 8) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-L / 4))
          linarith
        have htL_le : tL ≤ t := htL_le_of_Q_lt t (lt_of_le_of_lt hQt h5_lt)
        have ht_le : t ≤ 18 * Real.sqrt L := by
          -- t = √(L/(2d)) * (12 √d + 6 L / √d) = (12 √L + 6 L^(3/2) / d) / √2 ≤ 18 √L / √2 ≤ 18 √L
          have h1 : s * Real.sqrt (d : ℝ) = Real.sqrt L / Real.sqrt 2 := by
            dsimp only [s]
            rw [Real.sqrt_div hL_pos.le, Real.sqrt_mul zero_le_two, div_mul_eq_mul_div]
            have hne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
            field_simp [hne]
          have h2 : s * (L / Real.sqrt (d : ℝ)) ≤ Real.sqrt L / Real.sqrt 2 := by
            have hdiv : L / Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos), Real.mul_self_sqrt hd_pos.le]; exact hLd
            have := mul_le_mul_of_nonneg_left hdiv hs0
            linarith
          have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
          have hdiv1 : Real.sqrt L / Real.sqrt 2 ≤ Real.sqrt L :=
            div_le_self (Real.sqrt_nonneg L) hsqrt2
          dsimp only [t, u₀]
          have hexp : s * (12 * Real.sqrt (d : ℝ) + 6 * L / Real.sqrt (d : ℝ)) =
              12 * (s * Real.sqrt (d : ℝ)) + 6 * (s * (L / Real.sqrt (d : ℝ))) := by ring
          linarith
        exact le_trans htL_le (le_trans ht_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      · -- Subcase L > d: |e₁ᵀ Ξ| ≤ ‖Ξ‖₂ gives Q(u₀) ≤ Pr[‖Ξ‖₂ > u₀] ≤ 4 exp(-L/4) < exp(-L/8)
        push_neg at hLd
        have hcov : {x : Vec d | u₀ < coord0 x} ⊆ {x : Vec d | u₀ < euclidNorm x} := by
          intro x hx
          simp only [mem_setOf_eq] at hx ⊢
          have hle : coord0 x ≤ euclidNorm x := by
            have hsq : (coord0 x) ^ 2 ≤ euclidNormSq x :=
              Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d))
            rw [← euclidNorm_sq x] at hsq
            nlinarith [euclidNorm_nonneg x]
          linarith
        have hQu0 : tailQ L_law u₀ ≤ 4 * Real.exp (-L / 4) := (measureReal_mono hcov).trans hrad_u0
        have h4_lt : 4 * Real.exp (-L / 4) < Real.exp (-L / 8) := by
          have h1 : (4 : ℝ) < Real.exp (L / 8) := by linarith [Real.add_one_le_exp (L / 8)]
          have h2 : Real.exp (-L / 4) * Real.exp (L / 8) = Real.exp (-L / 8) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-L / 4))
          linarith
        have htL_le : tL ≤ u₀ := htL_le_of_Q_lt u₀ (lt_of_le_of_lt hQu0 h4_lt)
        have hu0_le : u₀ ≤ 18 * (L / Real.sqrt (d : ℝ)) := by
          have h1 : Real.sqrt (d : ℝ) ≤ L / Real.sqrt (d : ℝ) := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hd_pos), Real.mul_self_sqrt hd_pos.le]; exact hLd.le
          have h18 : u₀ = 12 * Real.sqrt (d : ℝ) + 6 * (L / Real.sqrt (d : ℝ)) := by dsimp only [u₀]; ring
          linarith
        exact le_trans htL_le (le_trans hu0_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    · -- Case d = 1: Chebyshev + Borell's lemma
      have hd1 : d = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
      subst hd1
      -- Chebyshev: L_law.real {x | ‖I₁ *ᵥ x‖₂ ≤ 2} ≥ 3/4
      let i0 : Fin 1 := ⟨0, by norm_num⟩
      have hnorm1 : ∀ x : Vec 1, euclidNorm ((1 : Mat 1).mulVec x) = |coord0 x| := by
        intro x
        simp only [Matrix.one_mulVec, euclidNorm, euclidNormSq, Fin.sum_univ_one, coord0,
                   Real.sqrt_sq_eq_abs]
        rfl
      have h0eq : i0 = (0 : Fin 1) := rfl
      have hint2 : Integrable (fun x : Vec 1 => (coord0 x) ^ 2) L_law := by
        simpa [coord0, sq, h0eq] using (hL_iso.2.2 i0 i0).1
      have hval2 : ∫ x, (coord0 x) ^ 2 ∂L_law = 1 := by
        simpa [coord0, sq, h0eq] using (hL_iso.2.2 i0 i0).2
      have hcheb2 : L_law.real {x : Vec 1 | 2 < |coord0 x|} ≤ 1 / 4 := by
        have h1 : 4 * L_law.real {x : Vec 1 | 2 < |coord0 x|} ≤ ∫ x, (coord0 x) ^ 2 ∂L_law := by
          have hc : 4 * L_law.real {x : Vec 1 | 2 < |coord0 x|} =
              ∫ _ in {x : Vec 1 | 2 < |coord0 x|}, (4 : ℝ) ∂L_law := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [hc]
          have hm : MeasurableSet {x : Vec 1 | 2 < |coord0 x|} :=
            measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))
          calc ∫ _ in {x : Vec 1 | 2 < |coord0 x|}, (4 : ℝ) ∂L_law
              ≤ ∫ x in {x : Vec 1 | 2 < |coord0 x|}, (coord0 x) ^ 2 ∂L_law := by
                refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                  hint2.integrableOn hm fun x hx => ?_
                have : (2 : ℝ) < |coord0 x| := hx
                rw [← sq_abs (coord0 x)]; nlinarith
            _ ≤ ∫ x, (coord0 x) ^ 2 ∂L_law :=
                setIntegral_le_integral hint2 (ae_of_all _ fun x => sq_nonneg _)
        rw [hval2] at h1; linarith
      have hK_ge : (3 / 4 : ℝ) ≤ L_law.real {x : Vec 1 | euclidNorm ((1 : Mat 1).mulVec x) ≤ 2} := by
        simp_rw [hnorm1]
        have hm : MeasurableSet {x : Vec 1 | |coord0 x| ≤ 2} :=
          measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const
        have hcompl : {x : Vec 1 | |coord0 x| ≤ 2}ᶜ = {x : Vec 1 | 2 < |coord0 x|} := by
          ext x; simp
        have h1 : L_law.real {x : Vec 1 | |coord0 x| ≤ 2} = 1 - L_law.real {x : Vec 1 | 2 < |coord0 x|} := by
          rw [← hcompl, Measure.real_def, Measure.real_def, prob_compl_eq_one_sub hm,
              ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
          ring
        linarith
      -- Apply borell_lemma at t = L / (4 * log 3) ≥ 1
      set t : ℝ := L / (4 * Real.log 3)
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog3_lt : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have : (1 + 2 + 2 ^ 2 / 2 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        linarith
      have ht_ge1 : 1 ≤ t := by
        dsimp only [t]; rw [one_le_div (by positivity)]; linarith
      have hbor := borell_lemma hL_lc (1 : Mat 1) (by norm_num : (0 : ℝ) < 2) (by linarith) t ht_ge1
      have hratio : (1 - L_law.real {x : Vec 1 | euclidNorm ((1 : Mat 1).mulVec x) ≤ 2}) /
          L_law.real {x : Vec 1 | euclidNorm ((1 : Mat 1).mulVec x) ≤ 2} ≤ 1 / 3 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have htail_2t : L_law.real {x : Vec 1 | t * 2 < |coord0 x|} ≤ (1 / 3 : ℝ) ^ ((t + 1) / 2) := by
        simp_rw [hnorm1] at hbor hratio hK_ge
        exact le_trans hbor (Real.rpow_le_rpow (by
          have hle1 : L_law.real {x : Vec 1 | |coord0 x| ≤ 2} ≤ 1 := by
            rw [Measure.real_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
          exact div_nonneg (by linarith) (by linarith)) hratio (by linarith))
      have hQ_2t : tailQ L_law (2 * t) < Real.exp (-L / 8) := by
        have hsub : {x : Vec 1 | 2 * t < coord0 x} ⊆ {x : Vec 1 | t * 2 < |coord0 x|} := by
          intro x hx; simp only [mem_setOf_eq] at hx ⊢; linarith [le_abs_self (coord0 x)]
        have h1 : tailQ L_law (2 * t) ≤ (1 / 3 : ℝ) ^ ((t + 1) / 2) :=
          (measureReal_mono hsub).trans htail_2t
        have h2 : (1 / 3 : ℝ) ^ ((t + 1) / 2) < Real.exp (-L / 8) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          refine Real.exp_lt_exp.mpr ?_
          have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by simp
          rw [hlog13]
          dsimp only [t]
          have hrew : -Real.log 3 * ((L / (4 * Real.log 3) + 1) / 2) = -L / 8 - Real.log 3 / 2 := by
            field_simp [hlog3_pos.ne']; ring
          linarith
        linarith
      have htL_le : tL ≤ 2 * t := htL_le_of_Q_lt (2 * t) hQ_2t
      have hlog3_gt : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
      have h2t_le : 2 * t ≤ 18 * L := by
        dsimp only [t]
        have h1 : 2 * (L / (4 * Real.log 3)) = L / (2 * Real.log 3) := by ring
        rw [h1, div_le_iff₀ (by positivity)]
        nlinarith
      have hmax : L / Real.sqrt (1 : ℝ) = L := by simp
      calc tL ≤ 2 * t := htL_le
        _ ≤ 18 * L := h2t_le
        _ = 18 * (L / Real.sqrt ((1 : ℕ) : ℝ)) := by simp
        _ ≤ 18 * max (Real.sqrt L) (L / Real.sqrt ((1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  refine ⟨hbound1, ?_⟩
  -- Deduce L / tL ≥ (1/18) * min(√L, √d)
  rw [le_div_iff₀ htL_pos]
  have hprod : min (Real.sqrt L) (Real.sqrt (d : ℝ)) * max (Real.sqrt L) (L / Real.sqrt (d : ℝ)) = L := by
    by_cases hLd : L ≤ (d : ℝ)
    · have hsq : Real.sqrt L ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hLd
      have hdiv : L / Real.sqrt (d : ℝ) ≤ Real.sqrt L := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
        have : Real.sqrt L * Real.sqrt L ≤ Real.sqrt L * Real.sqrt (d : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg L)
        rwa [Real.mul_self_sqrt hL_pos.le] at this
      rw [min_eq_left hsq, max_eq_left hdiv, Real.mul_self_sqrt hL_pos.le]
    · push_neg at hLd
      have hsq : Real.sqrt (d : ℝ) ≤ Real.sqrt L := Real.sqrt_le_sqrt hLd.le
      have hdiv : Real.sqrt L ≤ L / Real.sqrt (d : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hd_pos)]
        have : Real.sqrt L * Real.sqrt (d : ℝ) ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg L)
        rwa [Real.mul_self_sqrt hL_pos.le] at this
      rw [min_eq_right hsq, max_eq_right hdiv, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd_pos).ne']
  have hmin_nn : 0 ≤ min (Real.sqrt L) (Real.sqrt (d : ℝ)) :=
    le_min (Real.sqrt_nonneg L) (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hbound1 hmin_nn
  linarith [show (1 / 18 : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) *
      (18 * max (Real.sqrt L) (L / Real.sqrt (d : ℝ))) = L by
    rw [show (1 / 18 : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) *
        (18 * max (Real.sqrt L) (L / Real.sqrt (d : ℝ))) =
        min (Real.sqrt L) (Real.sqrt (d : ℝ)) * max (Real.sqrt L) (L / Real.sqrt (d : ℝ)) by ring,
        hprod]]

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
