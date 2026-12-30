import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.IdealIntegral
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
variable {H h ρ : ℕ → ℝ} {K R L : ℕ → ℕ}
noncomputable section

theorem band_eventually {x d : ℝ} (i : ℕ) (hx : x ≠ (i:ℝ)*d) (hx' : x ≠ ((i:ℝ)+1)*d)
    (h : Tendsto H atTop (𝓝 d)) :
    ∀ᶠ j in atTop, x ∈ bandCell (H j) i ↔ x ∈ bandCell d i := by
  have he {a : ℝ} (ha : x ≠ a*d) :
      ∀ᶠ j in atTop, x < a*(H j) ↔ x < a*d := by
    rcases lt_or_gt_of_ne ha with h₁|h₁
    · filter_upwards [(h.const_mul a).eventually (lt_mem_nhds h₁)] with j hj
      exact iff_of_true hj h₁
    filter_upwards [(h.const_mul a).eventually (gt_mem_nhds h₁)] with j hj
    exact iff_of_false (not_lt.mpr (le_of_lt hj)) (not_lt.mpr h₁.le)
  filter_upwards [he hx,he hx'] with j h₁ h₂
  simpa only [bandCell,Set.mem_Ico,not_lt] using and_congr (not_congr h₁) h₂

theorem ideal_ae (hd : 0 < δ) (hs : 0 < s) (u : Bins b m)
    (hr : Tendsto (fun n => (R n:ℝ)/H n) atTop (𝓝 δ))
    (hl : Tendsto (fun n => (L n:ℝ)/h n) atTop (𝓝 s)) :
    ∀ᵐ z ∂volume, Tendsto (fun n => idealGrid (H n) (h n) δ s (R n) (L n) u z)
      atTop (𝓝 (boxTest δ s u z)) := by
  have a (x : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ x :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume x)
  have c (x : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ x :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume x)
  filter_upwards [a ((u.1.val:ℝ)*δ),a ((u.1.val+1)*δ),
    c ((u.2.val:ℝ)*s),c ((u.2.val+1)*s)] with z h₁ h₂ h₃ h₄
  have he : ∀ᶠ n in atTop, z ∈ boxSet (R n/H n) (L n/h n) u ↔ z ∈ boxSet δ s u := by
    filter_upwards [band_eventually u.1.val h₁ h₂ hr,band_eventually u.2.val h₃ h₄ hl]
      with n hn hn'
    exact and_congr hn hn'
  by_cases hz : z ∈ boxSet δ s u
  · have ht := (tendsto_const_nhds (x := √(δ*s))).div (hr.mul hl) (by positivity)
    rw [show √(δ*s)/(δ*s) = (√(δ*s))⁻¹ by
      have h₀ : 0 < √(δ*s) := by positivity
      field_simp
      exact sq_sqrt (by positivity)] at ht
    rw [boxTest,Set.indicator_of_mem hz]
    apply ht.congr'
    filter_upwards [he] with n hn
    rw [idealGrid,Set.indicator_of_mem (hn.mpr hz)]
    rfl
  rw [boxTest,Set.indicator_of_notMem hz]
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  rw [idealGrid,Set.indicator_of_notMem (mt hn.mp hz)]

theorem scaled_ae (hd : 0 < δ) (hs : 0 < s) (u : Bins b m)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (hh : Tendsto H atTop atTop) (hm : Tendsto h atTop atTop)
    (hr : Tendsto (fun n => h n/H n) atTop (𝓝 0))
    (hk : Tendsto (fun n => (K n:ℝ)/H n) atTop (𝓝 T))
    (hf : Tendsto (fun n => ρ n ^ 4 * H n * h n) atTop (𝓝 1)) :
    ∀ᵐ z ∂volume, Tendsto (fun n => scaledGrid (K n) (H n) (h n) (ρ n) δ s u z)
      atTop (𝓝 (boxTest δ s u z)) := by
  filter_upwards [grid_limit hh hm hr hk (box_regular hd hs ht hB u)] with z hz
  simpa only [scaledGrid,one_mul,box_squared hd hs] using (hf.mul_const (√(δ*s))).mul hz

end

run_cmd do
  for result in #[``band_eventually, ``ideal_ae, ``scaled_ae] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
