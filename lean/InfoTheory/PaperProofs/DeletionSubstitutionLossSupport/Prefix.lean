import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Physical
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Moments

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def initial (n l : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < l)

theorem initial_card {n l : ℕ} (hl : l ≤ n) : (initial n l).card = l := by
  have he : initial n l = Finset.univ.map (Fin.castLEEmb hl) := by
    ext i
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem initial_mono (n : ℕ) : Monotone (initial n) := by
  intro l k h i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h⟩

noncomputable def prefixSet (n : ℕ) (v : ℝ) := initial n ⌊v*n⌋₊

theorem prefix_fraction {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => fraction (prefixSet n v)) atTop (𝓝 v) := by
  have h : Tendsto (fun n : ℕ => v - 1/(n:ℝ)) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh (n : ℕ) (hn : 0 < n) :
      v - 1/(n:ℝ) ≤ fraction (prefixSet n v) ∧ fraction (prefixSet n v) ≤ v := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hl : ⌊v*n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hp.le hv.2)
    unfold fraction prefixSet
    rw [initial_card hl]
    constructor
    · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
      linarith [Nat.lt_floor_add_one (v*n)]
    · exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hv.1 hp.le))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun n hn => (hh n hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (hh n hn).2)

noncomputable def slot (n k : ℕ) := mark (initial n k)

noncomputable def experiment (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    {k : ℕ → ℕ} (hk : ∀ j, k j ≤ sites p T j) : ArrayData ι where
  n := sites p T
  k := fun j => k j
  w := w p
  x j := slot (sites p T j) (k j)
  s j i := prefixSet (sites p T j) (u i/T)
  nTop := sites_top p hT
  wTop := (physical_scales p).1
  binary j i := by unfold slot mark; split <;> norm_num
  weight j := by unfold slot; rw [mark_sum,initial_card (hk j)]
  bounds j := ⟨by positivity, by exact_mod_cast hk j⟩
  nested j i l := by
    unfold prefixSet
    exact (le_total ⌊u i/T * sites p T j⌋₊ ⌊u l/T * sites p T j⌋₊).imp
      (fun h => initial_mono _ h) (fun h => initial_mono _ h)

theorem rounded_bridge (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T)
    {k : ℕ → ℕ} (hk : ∀ j, k j ≤ sites p T j)
    (h1 : Tendsto (fun j => (k j:ℝ) / ((sites p T j:ℝ)*p.q j)) atTop (𝓝 1))
    (h2 : Tendsto (fun j => ((sites p T j:ℝ)-k j) /
      ((sites p T j:ℝ)*(1-p.q j))) atTop (𝓝 1)) :
    let A := experiment p hT u hk
    Tendsto (countLaw A) atTop
      (𝓝 (⟨multivariateGaussian 0 (covMatrix T u), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) ∧
    ∀ f : EuclideanSpace ℝ ι → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ ‖x‖) →
      Tendsto (fun j => mean (fun σ => f (countVector A j σ))) atTop
        (𝓝 (∫ x, f x ∂multivariateGaussian 0 (covMatrix T u))) := by
  let A := experiment p hT u hk
  have hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T) :=
    conditional_scale p hT (fun j => k j) h1 h2
  have hv (i : ι) : Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T)) :=
    (prefix_fraction (v := u i/T) ⟨div_nonneg (hu i).1 hT.le,(div_le_one hT).mpr (hu i).2⟩).comp
      (sites_top p hT)
  exact ⟨weak_bridge A hT hw hv, fun _ => bridge_first_moments A hT hw hv⟩

run_cmd do
  for result in #[``initial_card, ``initial_mono, ``prefix_fraction, ``rounded_bridge] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
