import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureInverse
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageDV

open Real Filter Set
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

/-- The cap only affects finitely many initial blocklengths. -/
def averageRoundedWeight (a χ : ℝ) (n : ℕ) := min n ⌊a * √((n:ℝ)/χ)⌋₊

theorem averageRoundedWeight_spec {a χ : ℝ} (ha : 0 < a) (hχ : 0 < χ) :
    ∀ᶠ n : ℕ in atTop, let w := averageRoundedWeight a χ n;
      w = ⌊a * √((n:ℝ)/χ)⌋₊ ∧
      (w:ℝ) ≤ (a/√χ)*√n ∧ (a/√χ)*√n < (w:ℝ)+1 ∧
      a - √(χ/n) ≤ (w:ℝ)*√(χ/n) ∧ (w:ℝ)*√(χ/n) ≤ a := by
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (a/√χ))] with n hn hs
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hsn := Real.sqrt_pos.mpr hn'
  have hsc := Real.sqrt_pos.mpr hχ
  have he : a * √((n:ℝ)/χ) = (a/√χ)*√n := by
    rw [Real.sqrt_div hn'.le]; ring
  have hu := Nat.floor_le (show 0 ≤ a * √((n:ℝ)/χ) by positivity)
  have hl := Nat.lt_floor_add_one (a * √((n:ℝ)/χ))
  have hw : ⌊a * √((n:ℝ)/χ)⌋₊ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine hu.trans (he.le.trans ?_)
    exact (mul_le_mul_of_nonneg_right hs hsn.le).trans_eq (Real.mul_self_sqrt hn'.le)
  have hi : (a/√χ)*√n * √(χ/n) = a := by
    rw [Real.sqrt_div hχ.le]
    field_simp
  have hl'' := (he.symm.trans_lt hl).le
  have hu'' := hu.trans_eq he
  have hlb := mul_le_mul_of_nonneg_right hl'' (Real.sqrt_nonneg (χ/n))
  have hub := mul_le_mul_of_nonneg_right hu'' (Real.sqrt_nonneg (χ/n))
  rw [hi, add_mul, one_mul] at hlb
  rw [hi] at hub
  dsimp only [averageRoundedWeight]
  rw [min_eq_right hw]
  exact ⟨rfl, hu'', he.symm.trans_lt hl, by linarith only [hlb], hub⟩

theorem averageRoundedWeight_shift {a χ : ℝ} (ha : 0 < a) (hχ : 0 < χ) :
    Tendsto (fun n => (averageRoundedWeight a χ n : ℝ) * √(χ/n)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => √(χ/n)) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun n : ℕ => χ / (n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sqrt
  have hs := averageRoundedWeight_spec ha hχ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => a - √(χ/n)) atTop (𝓝 a) by simpa using ht.const_sub a)
    tendsto_const_nhds (hs.mono fun _ h => h.2.2.2.1) (hs.mono fun _ h => h.2.2.2.2)

theorem averageRoundedWeight_scale {a χ : ℝ} (ha : 0 < a) (hχ : 0 < χ) :
    Tendsto (fun n => (averageRoundedWeight a χ n : ℝ) / √n) atTop (𝓝 (a/√χ)) := by
  refine ((averageRoundedWeight_shift ha hχ).div_const (√χ)).congr fun n => ?_
  rw [Real.sqrt_div hχ.le]
  simp only [div_eq_mul_inv]
  have hs := (Real.sqrt_pos.mpr hχ).ne'
  rw [← mul_assoc, mul_right_comm _ (√(n:ℝ))⁻¹, mul_assoc _ (√χ), mul_inv_cancel₀ hs, mul_one]

theorem averageRoundedWeight_atTop {a χ : ℝ} (ha : 0 < a) (hχ : 0 < χ) :
    Tendsto (averageRoundedWeight a χ) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hg := ht.const_mul_atTop (div_pos ha (Real.sqrt_pos.mpr hχ))
  apply tendsto_atTop.2
  intro b
  filter_upwards [hg.eventually (eventually_ge_atTop ((b:ℝ)+1)),
    averageRoundedWeight_spec ha hχ] with n hn hw
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [hn.trans_lt hw.2.2.1]

private theorem pruning_gap {ε δ : ℝ} {f : ℝ → ℝ}
    (he : 1-ε ∈ Set.Ioo (0:ℝ) 1) (hc : ContinuousOn f (Ioo 0 1)) (hv : δ < f (1-ε)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1-ε/(1-t)-t ∈ Set.Ioo (0:ℝ) 1 ∧ δ < f (1-ε/(1-t)-t) := by
  let r (t : ℝ) := 1 - ε/(1-t) - t
  have hr : Tendsto r (𝓝[>] 0) (𝓝 (1-ε)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := ε)).div (ht.const_sub 1)
      (by norm_num : (1:ℝ)-0 ≠ 0)
    simpa only [r, sub_zero, div_one, Pi.div_apply] using (h.const_sub 1).sub ht
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), r t ∈ Set.Ioo 0 1 :=
    hr.eventually (Ioo_mem_nhds he.1 he.2)
  have hp : Tendsto r (𝓝[>] 0) (𝓝[Set.Ioo 0 1] (1-ε)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, hm⟩
  have hphi := (hc (1-ε) he).tendsto.comp hp
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht', h⟩ := (ht.and (hm.and (hphi.eventually (lt_mem_nhds hv)))).exists
  exact ⟨t, ht'.1, ht'.2, h⟩

set_option maxHeartbeats 1000000 in
/-- A strict gap persists when pruning with η = κ = t sufficiently small. -/
theorem averageConverse_gap {D χ L ε δ : ℝ} (hD : 0 < D) (hχ : 0 < χ)
    (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hδ : 0 < δ)
    (hL : D / √χ * phiRoot (1-ε) δ < L) :
    ∃ a t : ℝ, 0 < a ∧ a < √χ * L / D ∧ 0 < t ∧ t < 1 ∧
      1 - ε/(1-t) - t ∈ Set.Ioo (0:ℝ) 1 ∧ δ < phiMu (1 - ε/(1-t) - t) a := by
  have hs := Real.sqrt_pos.mpr hχ
  have hg : phiRoot (1-ε) δ < √χ * L / D := by
    rw [lt_div_iff₀ hD]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs] at hL
    linarith
  have he : 1-ε ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self _ hε.1⟩
  have he' : 1-ε ∈ Set.Ioc (0:ℝ) 1 := ⟨he.1, he.2.le⟩
  obtain ⟨a, hlow, hhigh⟩ := exists_between hg
  obtain ⟨hroot, hval⟩ := phiRoot_spec he' hδ
  have ha := hroot.trans hlow
  have hv : δ < phiMu (1-ε) a :=
    by rw [← hval]; exact phi_strictMono he' hroot.le ha.le hlow
  have hc : ContinuousOn (fun m => phiMu m a) (Ioo (0:ℝ) 1) :=
    phi_continuous.comp (s := Ioo (0:ℝ) 1) (f := fun m => (m,a))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨⟨h.1,h.2.le⟩,ha.le⟩)
  obtain ⟨t,ht⟩ := pruning_gap he hc hv
  exact ⟨a,t,ha,hhigh,ht⟩

end
open Lean in
run_cmd do
  for decl in #[``averageRoundedWeight_spec, ``averageRoundedWeight_shift, ``averageRoundedWeight_scale,
      ``averageRoundedWeight_atTop, ``averageConverse_gap] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
