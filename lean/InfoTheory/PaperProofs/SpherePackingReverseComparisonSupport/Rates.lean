import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Asymptotic

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

variable {s t : ℝ} {v w : ℕ → ℝ}

theorem rate_limits (hs : 0 < s) (hv : ∀ᶠ n in atTop, 1/2 ≤ v n ∧ v n ≤ 6)
    (he : ∀ᶠ n in atTop, w n = rate (v n) s) :
    liminf w atTop = rate (liminf v atTop) s ∧
    limsup w atTop = rate (limsup v atTop) s := by
  let g := fun x : ℝ => rate (max (1/2) x) s
  have hp : ∀ x : ℝ, 0 < max (1/2) x := fun _ => lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have gm : Monotone g := fun _ _ hh => rate_mono hs (hp _) (max_le_max_left _ hh)
  have gc : Continuous g := by
    unfold g rate logb
    exact (((continuous_const.max continuous_id).div_const s).log (fun x => (div_pos (hp x) hs).ne')).div_const _
  have dl := isBoundedUnder_of_eventually_ge (hv.mono fun _ h => h.1)
  have du := isBoundedUnder_of_eventually_le (hv.mono fun _ h => h.2)
  have di := le_liminf_of_le du.isCoboundedUnder_ge (hv.mono fun _ h => h.1)
  have ds := di.trans (liminf_le_limsup du dl)
  have hh : w =ᶠ[atTop] g ∘ v := by
    filter_upwards [hv,he] with n hn h
    simp only [Function.comp_apply,g,max_eq_right hn.1,h]
  rw [liminf_congr hh, limsup_congr hh, ← gm.map_liminf_of_continuousAt v gc.continuousAt
    du.isCoboundedUnder_ge dl, ← gm.map_limsup_of_continuousAt v gc.continuousAt
    du dl.isCoboundedUnder_le]
  simp only [g,max_eq_right di,max_eq_right ds,and_self]

def exponent (n : ℕ) := 1/(n:ℝ)*logb 2 (Delta n)

theorem exponent_limits :
    liminf exponent atTop = logb 2 Dlo ∧ limsup exponent atTop = logb 2 Dhi := by
  have hh : ∀ᶠ n in atTop, exponent n = rate (D n) 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    haveI : NeZero n := ⟨hn.ne'⟩
    rw [exponent,rate,D,div_one,logb_rpow_eq_mul_logb_of_pos Delta_pos,one_div]
  simpa only [rate,div_one,Dlo,Dhi] using rate_limits one_pos
    (D_event.mono fun n h => ⟨h.1,h.2.trans (by norm_num)⟩) hh

theorem existence :
    liminf exponent atTop = limsup exponent atTop ↔
      ∃ u, Shrinking u ∧ ∃ d, Tendsto (fun n => B n (u n)) atTop (𝓝 d) := by
  have hl := D_limits.1
  have hh := hl.trans D_limits.2
  have he (u : ℕ → ℝ) (hu : Shrinking u) (d : ℝ) :
      Tendsto (fun n => B n (u n)) atTop (𝓝 d) ↔ Tendsto D atTop (𝓝 d) :=
    same_limit (D_event.mono fun _ h => by linarith [h.1]) (small_ratio hu)
  rw [exponent_limits.1, exponent_limits.2]
  constructor
  · intro h
    have hd : Dhi ≤ Dlo :=
      (logb_le_logb (by norm_num : (1:ℝ) < 2) (by linarith) (by linarith)).mp h.ge
    have hu : Shrinking (fun n => 1 / (n:ℝ)) := by
      refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr hn'⟩
    exact ⟨_,hu,Dlo,(he _ hu _).mpr (tendsto_of_le_liminf_of_limsup_le le_rfl hd
      (isBoundedUnder_of_eventually_le (D_event.mono fun _ h => h.2))
      (isBoundedUnder_of_eventually_ge (D_event.mono fun _ h => h.1)))⟩
  · rintro ⟨u,hu,d,ht⟩
    have ht' := (he u hu d).mp ht
    rw [Dlo,Dhi,ht'.liminf_eq,ht'.limsup_eq]

theorem B_bounds (hs : 0 < s) (hu : s < 1) :
    ∀ᶠ n in atTop, 1/2 ≤ B n s ∧ B n s ≤ 6 := by
  filter_upwards [D_event,eventually_ge_atTop 2,
    premium_limit.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hd hn hp
  have hh := uniform_finite hn hs hu
  refine ⟨hd.1.trans hh.1, hh.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_right hp (F_pos hd.1 hs.le).le).trans
  have he := F_bound (by linarith [hd.1] : 0 ≤ D n) hs.le
  nlinarith [hd.2]

theorem scaled_extrema (hv : ∀ᶠ n in atTop, 0 ≤ v n) (hb : IsBoundedUnder (· ≤ ·) atTop v)
    (hw : Tendsto w atTop (𝓝 1)) :
    liminf (w*v) atTop = liminf v atTop ∧ limsup (w*v) atTop = limsup v atTop := by
  have hp : ∀ᶠ n in atTop, 0 ≤ w n := hw.eventually (le_mem_nhds (by norm_num))
  have h₁ := le_liminf_mul hp hw.isBoundedUnder_le hv hb.isCoboundedUnder_ge
  have h₂ := liminf_mul_le hp hw.isBoundedUnder_le hv hb.isCoboundedUnder_ge
  have h₃ := le_limsup_mul hv.frequently hb hp hw.isBoundedUnder_le
  have h₄ := limsup_mul_le hp.frequently hw.isBoundedUnder_le hv hb
  rw [hw.liminf_eq,one_mul] at h₁
  rw [hw.limsup_eq,one_mul] at h₂ h₄
  rw [hw.liminf_eq,mul_one,mul_comm v w] at h₃
  exact ⟨le_antisymm h₂ h₁,le_antisymm h₄ h₃⟩

def sphericalRate (s : ℝ) (n : ℕ) := 1 / ((n:ℝ)+1) * logb 2 (M n s)

theorem spherical_limits (hs : 0 < s) (hu : s < 1) :
    liminf (sphericalRate s) atTop = rate (Blo s) s ∧
    limsup (sphericalRate s) atTop = rate (Bhi s) s := by
  let v := fun n : ℕ => 1/(n:ℝ)*logb 2 (M n s)
  let w := fun n : ℕ => (n:ℝ)/(n+1)
  have he : ∀ᶠ n in atTop, v n = rate (B n s) s := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    haveI : NeZero n := ⟨hn.ne'⟩
    rw [rate,B,mul_div_cancel_left₀ _ hs.ne',logb_rpow_eq_mul_logb_of_pos (M_pos hs)]
    simp only [v,one_div]
  have hv : ∀ᶠ n in atTop, 0 ≤ v n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    haveI : NeZero n := ⟨hn.ne'⟩
    have hm : 1 ≤ (M n s : ℝ) := by
      have hp : 0 < M n s := by exact_mod_cast M_pos (n:=n) hs
      exact_mod_cast hp
    exact mul_nonneg (by positivity) (logb_nonneg (by norm_num) hm)
  have hb : IsBoundedUnder (· ≤ ·) atTop v := by
    apply isBoundedUnder_of_eventually_le (a:=rate 6 s)
    filter_upwards [B_bounds hs hu,he] with n hn h
    rw [h]
    exact rate_mono hs (by linarith [hn.1]) hn.2
  have h := scaled_extrema hv hb (show Tendsto w atTop (𝓝 1) from
    tendsto_natCast_div_add_atTop (1:ℝ))
  have hh : sphericalRate s =ᶠ[atTop] w*v := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [sphericalRate,Pi.mul_apply,w,v]
    field_simp
  rw [liminf_congr hh,limsup_congr hh,h.1,h.2]
  exact rate_limits hs (B_bounds hs hu) he

open Lean in
run_cmd do
  for result in [``rate_limits, ``exponent_limits, ``existence, ``B_bounds, ``scaled_extrema, ``spherical_limits] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
