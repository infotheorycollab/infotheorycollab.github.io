import Mathlib.Topology.Algebra.Order.LiminfLimsup
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Thresholds

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

variable {D P B : ℕ → ℝ} {s : ℝ}

/-- Transfer both extremal limits through the same finite comparison. -/
theorem pass_limits (hs : 0 ≤ s)
    (hd : ∀ᶠ n in atTop, 1/2 ≤ D n ∧ D n ≤ 1)
    (hp : Tendsto P atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, D n ≤ B n ∧ B n ≤ P n * F (D n) s) :
    (liminf D atTop ≤ liminf B atTop ∧ liminf B atTop ≤ F (liminf D atTop) s) ∧
    (limsup D atTop ≤ limsup B atTop ∧ limsup B atTop ≤ F (limsup D atTop) s) := by
  let G := fun x : ℝ => F (max (1/2) x) s
  have gm : Monotone G := fun _ _ hxy => F_mono (le_max_left _ _) (max_le_max_left _ hxy) hs
  have gc : Continuous G := by
    have hz : ∀ x : ℝ, (2 * max (1/2) x)^2 ≠ 0 := by
      intro x
      have : (0 : ℝ) < max (1/2) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      positivity
    unfold G F radius cutoff
    fun_prop (disch := exact hz _)
  have dl := isBoundedUnder_of_eventually_ge (hd.mono fun _ hx => hx.1)
  have du := isBoundedUnder_of_eventually_le (hd.mono fun _ hx => hx.2)
  have di : 1/2 ≤ liminf D atTop :=
    le_liminf_of_le du.isCoboundedUnder_ge (hd.mono fun _ hx => hx.1)
  have ds := di.trans (liminf_le_limsup du dl)
  have pp : ∀ᶠ n in atTop, 0 ≤ P n := hp.eventually (le_mem_nhds (by norm_num))
  have gp : ∀ᶠ n in atTop, 0 ≤ (G ∘ D) n :=
    Eventually.of_forall fun _ => (F_pos (le_max_left _ _) hs).le
  have gu := isBoundedUnder_of_eventually_le (u := G ∘ D)
    (hd.mono fun _ hx => gm hx.2)
  have hu : ∀ᶠ n in atTop, B n ≤ (P * (G ∘ D)) n := by
    filter_upwards [hd, h] with n hn he
    simpa only [Pi.mul_apply, Function.comp_apply, G, max_eq_right hn.1] using he.2
  have hl := h.mono fun _ hx => hx.1
  have bl := isBoundedUnder_of_eventually_ge ((hd.and h).mono fun _ hx => hx.1.1.trans hx.2.1)
  have bu := isBoundedUnder_of_eventually_le
    (((hd.and hu).and (hp.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)))).mono
      fun n hx => hx.1.2.trans (mul_le_mul hx.2 (gm hx.1.1.2)
        ((F_pos (le_max_left _ _) hs).le) (by norm_num : (0:ℝ) ≤ 2)))
  refine ⟨⟨liminf_le_liminf hl dl bu.isCoboundedUnder_ge, ?_⟩,
    ⟨limsup_le_limsup hl dl.isCoboundedUnder_le bu, ?_⟩⟩
  · have ht := liminf_mul_le (u := P) (v := G ∘ D) pp hp.isBoundedUnder_le gp
      gu.isCoboundedUnder_ge
    rw [hp.limsup_eq, one_mul, ← gm.map_liminf_of_continuousAt D gc.continuousAt
      du.isCoboundedUnder_ge dl] at ht
    apply (liminf_le_liminf hu bl (isCoboundedUnder_ge_mul_of_nonneg pp
      hp.isBoundedUnder_le gp gu.isCoboundedUnder_ge)).trans
    simpa only [G, max_eq_right di] using ht
  · have ht := limsup_mul_le (u := P) (v := G ∘ D) pp.frequently hp.isBoundedUnder_le gp gu
    rw [hp.limsup_eq, one_mul, ← gm.map_limsup_of_continuousAt D gc.continuousAt
      du dl.isCoboundedUnder_le] at ht
    apply (limsup_le_limsup hu bl.isCoboundedUnder_le
      (isBoundedUnder_le_mul_of_nonneg pp.frequently hp.isBoundedUnder_le gp gu)).trans
    simpa only [G, max_eq_right ds] using ht

theorem cutoff_le (d : ℝ) : cutoff d ≤ 1 := by
  have hh := div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg (2*d))
  exact (sqrt_le_sqrt (sub_le_self 1 hh)).trans (by simp)

theorem F_bound {d : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) : F d s ≤ d * (1 + 2*s) := by
  unfold F radius
  apply mul_le_mul_of_nonneg_left _ hd
  apply (sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith [cutoff_le d]⟩

theorem uniform_ratio {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, 0 < D n ∧ 0 ≤ u n)
    (hp : Tendsto P atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, D n ≤ B n ∧ B n ≤ P n * F (D n) (u n)) :
    Tendsto (fun n => B n / D n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => P n * (1 + 2*u n)) atTop (𝓝 1) := by
    simpa using hp.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add (hu.const_mul 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hd, h] with n hn hh using (one_le_div hn.1).2 hh.1
  · filter_upwards [hd, h, hp.eventually (le_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with n hn hh hpp
    apply (div_le_iff₀ hn.1).2
    apply hh.2.trans
    exact (mul_le_mul_of_nonneg_left (F_bound hn.1.le hn.2) hpp).trans_eq (by ring)

theorem same_limit {d : ℝ} (hd : ∀ᶠ n in atTop, 0 < D n)
    (h : Tendsto (fun n => B n / D n) atTop (𝓝 1)) :
    Tendsto B atTop (𝓝 d) ↔ Tendsto D atTop (𝓝 d) := by
  constructor
  · intro hb
    have ht := hb.div h one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [hd, h.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hp
    have hb' : 0 < B n := (div_pos_iff_of_pos_right hn).mp hp
    change B n / (B n / D n) = D n
    field_simp
  · intro ht
    have hb := h.mul ht
    rw [one_mul] at hb
    apply hb.congr'
    filter_upwards [hd] with n hn using div_mul_cancel₀ _ hn.ne'

open Lean in
run_cmd do
  for result in [``pass_limits, ``cutoff_le, ``F_bound, ``uniform_ratio, ``same_limit] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
