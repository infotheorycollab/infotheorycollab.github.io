import Mathlib

/-!
# `liminf` / `limsup` transfer lemmas in `EReal`

If `b_n ≥ θ_n a_{m(n)} - (θ_n - 1) D - ε_n` with `θ_n → θ₀ ≥ 0`, `ε_n → 0` and `m(n) → ∞`, then
`liminf b ≥ θ₀ c - (θ₀ - 1) D` for every real `c < liminf a` (and the analogue for `limsup`, indexed
by the source sequence).  These are the bookkeeping steps of Lemma 2 and Theorem 1(b).
-/

open Filter Topology

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

lemma liminf_transfer (a : ℕ → ℝ) (b : ℕ → EReal) (θ : ℕ → ℝ) (θ0 D : ℝ) (mm : ℕ → ℕ)
    (ε : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 θ0)) (hθ0 : ∀ᶠ n in atTop, 0 ≤ θ n)
    (hmm : Tendsto mm atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ((θ n * a (mm n) - (θ n - 1) * D - ε n : ℝ) : EReal) ≤ b n)
    {c : ℝ} (hc : (c : EReal) < liminf (fun n => (a n : EReal)) atTop) :
    ((θ0 * c - (θ0 - 1) * D : ℝ) : EReal) ≤ liminf b atTop := by
  have h1 : ∀ᶠ m in atTop, (c : EReal) < a m := eventually_lt_of_lt_liminf hc
  have h1' : ∀ᶠ n in atTop, c < a (mm n) :=
    (hmm.eventually h1).mono fun n h => EReal.coe_lt_coe_iff.mp h
  set g : ℕ → ℝ := fun n => θ n * c - (θ n - 1) * D - ε n
  have hg : Tendsto g atTop (𝓝 (θ0 * c - (θ0 - 1) * D)) := by
    have := ((hθ.mul_const c).sub ((hθ.sub_const 1).mul_const D)).sub hε
    simpa [g] using this
  have hgb : ∀ᶠ n in atTop, ((g n : ℝ) : EReal) ≤ b n := by
    filter_upwards [hb, h1', hθ0] with n hbn hcn hθn
    refine le_trans ?_ hbn
    exact EReal.coe_le_coe_iff.mpr (by simp only [g]; nlinarith)
  have hlim : liminf (fun n => ((g n : ℝ) : EReal)) atTop =
      ((θ0 * c - (θ0 - 1) * D : ℝ) : EReal) :=
    (EReal.tendsto_coe.mpr hg).liminf_eq
  rw [← hlim]
  exact liminf_le_liminf hgb

lemma frequently_of_tendsto_atTop {p : ℕ → Prop} (nn : ℕ → ℕ) (hnn : Tendsto nn atTop atTop)
    (h : ∃ᶠ m in atTop, p (nn m)) : ∃ᶠ n in atTop, p n := by
  rw [Filter.frequently_atTop] at h ⊢
  intro N
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (hnn.eventually (eventually_ge_atTop N))
  obtain ⟨m, hm, hbm⟩ := h M0
  exact ⟨nn m, hM0 m hm, hbm⟩

lemma limsup_transfer (a : ℕ → ℝ) (b : ℕ → EReal) (θ : ℕ → ℝ) (θ0 D : ℝ) (nn : ℕ → ℕ)
    (ε : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 θ0)) (hθ0 : ∀ᶠ m in atTop, 0 ≤ θ m)
    (hnn : Tendsto nn atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ m in atTop, ((θ m * a m - (θ m - 1) * D - ε m : ℝ) : EReal) ≤ b (nn m))
    {c : ℝ} (hc : (c : EReal) < limsup (fun n => (a n : EReal)) atTop) :
    ((θ0 * c - (θ0 - 1) * D : ℝ) : EReal) ≤ limsup b atTop := by
  have h1 : ∃ᶠ m in atTop, (c : EReal) < a m := frequently_lt_of_lt_limsup (by isBoundedDefault) hc
  set g : ℕ → ℝ := fun n => θ n * c - (θ n - 1) * D - ε n
  have hg : Tendsto g atTop (𝓝 (θ0 * c - (θ0 - 1) * D)) := by
    have := ((hθ.mul_const c).sub ((hθ.sub_const 1).mul_const D)).sub hε
    simpa [g] using this
  have hev : ∀ᶠ m in atTop, (c : EReal) < a m → ((g m : ℝ) : EReal) ≤ b (nn m) := by
    filter_upwards [hb, hθ0] with m hbm hθm hcm
    refine le_trans ?_ hbm
    have := EReal.coe_lt_coe_iff.mp hcm
    exact EReal.coe_le_coe_iff.mpr (by simp only [g]; nlinarith)
  have h2 : ∃ᶠ m in atTop, ((g m : ℝ) : EReal) ≤ b (nn m) :=
    (h1.and_eventually hev).mono fun m h => h.2 h.1
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro z hz
  have hzL : z < θ0 * c - (θ0 - 1) * D := EReal.coe_lt_coe_iff.mp hz
  have hev2 : ∀ᶠ m in atTop, z < g m := hg.eventually (lt_mem_nhds hzL)
  have h3 : ∃ᶠ m in atTop, (z : EReal) ≤ b (nn m) :=
    (h2.and_eventually hev2).mono fun m h => le_trans (EReal.coe_le_coe_iff.mpr h.2.le) h.1
  exact le_limsup_of_frequently_le (frequently_of_tendsto_atTop nn hnn h3)

/-- Closing step: if `θ c - (θ - 1) D ≤ Y` for every real `c < f`, then also at `c = f`. -/
lemma affine_le_of_forall_lt {Y : EReal} {θ D f : ℝ} (hθ : 0 < θ)
    (h : ∀ c : ℝ, c < f → ((θ * c - (θ - 1) * D : ℝ) : EReal) ≤ Y) :
    ((θ * f - (θ - 1) * D : ℝ) : EReal) ≤ Y := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro z hz
  have hz' := EReal.coe_lt_coe_iff.mp hz
  set c := (z + (θ - 1) * D) / θ
  have hc : c < f := by
    rw [div_lt_iff₀ hθ]; linarith
  have hcz : θ * c - (θ - 1) * D = z := by
    simp only [c]; field_simp; ring
  have := h c hc
  rwa [hcz] at this

/-- `(n + k)/n → 1`. -/
lemma tendsto_add_div (k : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + k) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat k).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- `⌈α n⌉ / n → α`. -/
lemma tendsto_ceil_div {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => (⌈α * n⌉₊ : ℝ) / n) atTop (𝓝 α) :=
  (tendsto_nat_ceil_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop

/-- `m / ⌊β m⌋ → 1/β`. -/
lemma tendsto_div_floor {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun m : ℕ => (m : ℝ) / ⌊β * m⌋₊) atTop (𝓝 β⁻¹) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hβ.le).comp tendsto_natCast_atTop_atTop).inv₀
    hβ.ne'
  refine h.congr fun m => ?_
  simp [Function.comp, inv_div]

lemma tendsto_ceil_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => ⌈α * n⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα)

lemma tendsto_floor_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun m : ℕ => ⌊β * m⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hβ)

end InfoTheory.PaperProofs.CqChannelLowRateReliability
