import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tiles

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory Filter Topology
variable {H m : ℝ} {k : ℕ}

noncomputable def corner (H x : ℝ) := ((⌊x*H⌋₊:ℝ)+1)/H

theorem corner_lt {x : ℝ} (h : 0 < H) : x < corner H x :=
  (lt_div_iff₀ h).mpr (Nat.lt_floor_add_one _)

theorem corner_limit {x : ℝ} (hx : 0 ≤ x) {h : ℕ → ℝ} (ht : Tendsto h atTop atTop) :
    Tendsto (fun n => corner (h n) x) atTop (𝓝 x) := by
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).const_add x
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact (corner_lt hn).le
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    rw [corner,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
    exact add_le_add_left (Nat.floor_le (mul_nonneg hx hn.le)) _

noncomputable def grid (k : ℕ) (H m : ℝ) (b : Test) :=
  step k H m (fun i d => if i.val+d.val+1 < k then
    b (((i.val:ℝ)+1)/H,((d.val:ℝ)+1)/m)^2 else 0)

theorem grid_value (h : 0 < H) (hm : 0 < m) (k : ℕ) (b : Test) (z : ℝ × ℝ) :
    grid k H m b z =
      if 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ⌊z.1*H⌋₊ + ⌊z.2*m⌋₊ + 1 < k then
        b (corner H z.1,corner m z.2)^2 else 0 := by
  unfold grid
  by_cases hz : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ⌊z.1*H⌋₊ < k ∧ ⌊z.2*m⌋₊ < k
  · rw [step_value h hm _ _ ⟨hz.1,hz.2.1⟩ hz.2.2.1 hz.2.2.2]
    simp only [hz.1,hz.2.1,true_and,corner]
  · rw [step_zero h hm _ _ hz,if_neg (fun ⟨ha,hb,hc⟩ => hz ⟨ha,hb,by omega,by omega⟩)]

theorem grid_off (h : 0 < H) (hm : 0 < m) (k : ℕ) {b : Test} {T B : ℝ}
    (hb : Regular b T B) (z : ℝ × ℝ) (hz : z ∉ Set.Ico 0 T ×ˢ Set.Ico 0 B) :
    grid k H m b z = 0 := by
  rw [grid_value h hm]
  split
  next hx =>
    rw [hb.support,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact fun hy => hz ⟨⟨hx.1,(corner_lt h).trans hy.1.2⟩,⟨hx.2.1,(corner_lt hm).trans hy.2.2⟩⟩
  next => rfl

variable {h m' : ℕ → ℝ} {K : ℕ → ℕ} {T B : ℝ}

theorem inclusion (hh : Tendsto h atTop atTop) (hm : Tendsto m' atTop atTop)
    (hr : Tendsto (fun n => m' n/h n) atTop (𝓝 0))
    (hk : Tendsto (fun n => (K n:ℝ)/h n) atTop (𝓝 T))
    (z : ℝ × ℝ) (hz : z ∈ Set.Ico 0 T ×ˢ Set.Ico 0 B) :
    ∀ᶠ n in atTop, ⌊z.1*h n⌋₊ + ⌊z.2*m' n⌋₊ + 1 < K n := by
  have hl : Tendsto (fun n => z.1 + z.2*(m' n/h n)+1/h n) atTop (𝓝 z.1) := by
    simpa using ((hr.const_mul z.2).const_add z.1).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hh)
  obtain ⟨u,hu,huT⟩ := exists_between hz.1.2
  filter_upwards [hh.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0),
    hl.eventually (gt_mem_nhds hu),hk.eventually (lt_mem_nhds huT)] with n hn hmn h1 h2
  have he := h1.trans h2
  rw [lt_div_iff₀ hn,add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne',div_mul_cancel₀ _ hn.ne'] at he
  have h1 := Nat.floor_le (mul_nonneg hz.1.1 hn.le)
  have h2 := Nat.floor_le (mul_nonneg hz.2.1 hmn.le)
  exact_mod_cast lt_of_le_of_lt (add_le_add_left (add_le_add h1 h2) 1) he

theorem grid_limit (hh : Tendsto h atTop atTop) (hm : Tendsto m' atTop atTop)
    (hr : Tendsto (fun n => m' n/h n) atTop (𝓝 0))
    (hk : Tendsto (fun n => (K n:ℝ)/h n) atTop (𝓝 T))
    {b : Test} (hb : Regular b T B) :
    ∀ᵐ z ∂volume, Tendsto (fun n => grid (K n) (h n) (m' n) b z) atTop (𝓝 (b z^2)) := by
  filter_upwards [hb.continuous] with z hc
  by_cases hz : z ∈ Set.Ico 0 T ×ˢ Set.Ico 0 B
  · have hp : Tendsto (fun n => (corner (h n) z.1,corner (m' n) z.2)) atTop (𝓝 z) :=
      (corner_limit hz.1.1 hh).prodMk_nhds (corner_limit hz.2.1 hm)
    apply ((hc.tendsto.comp hp).pow 2).congr'
    filter_upwards [hh.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0),
      inclusion hh hm hr hk z hz] with n hn hmn he
    rw [grid_value hn hmn,if_pos ⟨hz.1.1,hz.2.1,he⟩]
    rfl
  · rw [hb.support z hz,zero_pow (by decide : (2:ℕ) ≠ 0)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hh.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with n hn hmn
    exact (grid_off hn hmn _ hb z hz).symm

run_cmd do
  for result in #[``corner_lt, ``corner_limit, ``grid_value, ``grid_off, ``inclusion, ``grid_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
