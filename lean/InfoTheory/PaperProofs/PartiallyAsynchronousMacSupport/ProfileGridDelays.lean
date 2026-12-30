import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileComputability

/-! Exact delay discretization for equal-cell profiles. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- The index of the second profile after an integer shift on a circle with `m` cells. -/
def profileGridShift {m : ℕ} (hm : 0 < m) (j : Fin m) (s : ℤ) : Fin m :=
  ⟨Int.toNat (((j.val : ℤ) + s) % (m : ℤ)), by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + s) hm'
    have hnonneg := Int.emod_nonneg ((j.val : ℤ) + s) hm'.ne'
    omega⟩

/-- The exact overlap average at an integer delay in cell units. -/
noncomputable def profileGridDelay {m : ℕ} (hm : 0 < m)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) (p : Fin m → ProbDist X₁)
    (q : Fin m → ProbDist X₂) (s : ℤ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j, macF_S W S (p j) (q (profileGridShift hm j s))

theorem profileIntegral_eq_gridDelay {m : ℕ} (hm : 0 < m)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂) (s : ℤ) :
    profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) ((s : ℝ) / m) =
      profileGridDelay hm W S p q s := by
  simpa [profileGridDelay, profileGridShift] using
    (stepPhaseProfile_integral_affine W S hm p q s (θ := 0) (by norm_num) (by norm_num))

lemma profileIntegral_periodic (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) :
    Function.Periodic (profileIntegral W S p q) 1 := by
  intro δ
  unfold profileIntegral
  simp only [← add_assoc, q.periodic]

theorem profileScore_clip_delays (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) (α c : ℝ) :
    { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = c * profileIntegral W S p q δ } =
    { v : ℝ | ∃ δ : ℝ, |δ| ≤ min α (1 / 2) ∧ v = c * profileIntegral W S p q δ } := by
  ext v
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    by_cases hα : α ≤ 1 / 2
    · exact ⟨δ, by rwa [min_eq_left hα], rfl⟩
    · let z := ⌊δ + 1 / 2⌋
      have hlo := Int.floor_le (δ + 1 / 2)
      have hhi := Int.lt_floor_add_one (δ + 1 / 2)
      refine ⟨δ - (z : ℝ), ?_, ?_⟩
      · rw [min_eq_right (le_of_not_ge hα), abs_le]
        exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      · have he : profileIntegral W S p q (δ - (z : ℝ)) = profileIntegral W S p q δ := by
          simpa only [mul_one] using (profileIntegral_periodic W S p q).sub_int_mul_eq (x := δ) z
        exact congrArg (fun x : ℝ => c * x) he.symm
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ, hδ.trans (min_le_left _ _), rfl⟩

/-- All integer grid delays within the nonnegative radius `d`. -/
def profileGridDelays (d : ℕ) : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)

lemma profileGridDelays_nonempty (d : ℕ) : (profileGridDelays d).Nonempty := by
  exact ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem profileIntegral_inf_eq_grid {m : ℕ} (hm : 0 < m) (d : ℕ)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) (c : ℝ)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂) :
    sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ (d : ℝ) / m ∧
      v = c * profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) δ } =
    (profileGridDelays d).inf' (profileGridDelays_nonempty d) (fun s => c * profileGridDelay hm W S p q s) := by
  let g := fun s => c * profileGridDelay hm W S p q s
  let l := (profileGridDelays d).inf' (profileGridDelays_nonempty d) g
  let V := { v : ℝ | ∃ δ : ℝ, |δ| ≤ (d : ℝ) / m ∧
    v = c * profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) δ }
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 ≤ (d : ℝ) / m := by positivity
  have hnonempty : V.Nonempty := ⟨_, 0, by simpa, rfl⟩
  have hmem : ∀ s ∈ profileGridDelays d, g s ∈ V := by
    intro s hs
    obtain ⟨hs₁, hs₂⟩ := Finset.mem_Icc.mp hs
    refine ⟨(s : ℝ) / m, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm', abs_le]
      exact ⟨by exact_mod_cast hs₁, by exact_mod_cast hs₂⟩
    · rw [profileIntegral_eq_gridDelay]
  have hlower : ∀ v ∈ V, l ≤ v := by
    rintro v ⟨δ, hδ, rfl⟩
    rw [abs_le, ← neg_div, div_le_iff₀ hm', le_div_iff₀ hm'] at hδ
    by_cases hend : δ * (m : ℝ) = (d : ℝ)
    · have heq : δ = ((d : ℤ) : ℝ) / m := by
        apply (eq_div_iff hm'.ne').2
        simpa using hend
      rw [heq, profileIntegral_eq_gridDelay]
      exact Finset.inf'_le g (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    · let s := ⌊δ * (m : ℝ)⌋
      let θ := δ * (m : ℝ) - (s : ℝ)
      have hfloor : (s : ℝ) ≤ δ * (m : ℝ) := Int.floor_le _
      have hceil : δ * (m : ℝ) < (s : ℝ) + 1 := Int.lt_floor_add_one _
      have hs₁ : -(d : ℤ) ≤ s := Int.le_floor.mpr (by push_cast; exact hδ.1)
      have hs₂ : s < (d : ℤ) := Int.floor_lt.mpr (by push_cast; exact lt_of_le_of_ne hδ.2 hend)
      have hs : s ∈ profileGridDelays d := Finset.mem_Icc.mpr ⟨hs₁, hs₂.le⟩
      have hsn : s + 1 ∈ profileGridDelays d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hθ₀ : 0 ≤ θ := sub_nonneg.mpr hfloor
      have hθ₁ : θ ≤ 1 := by dsimp [θ]; linarith
      have hδe : δ = ((s : ℝ) + θ) / m := by
        apply (eq_div_iff hm'.ne').2
        dsimp [θ]
        ring
      have haff : c * profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) δ =
          (1 - θ) * g s + θ * g (s + 1) := by
        rw [hδe, stepPhaseProfile_integral_affine W S hm p q s hθ₀ hθ₁]
        simp only [g, profileGridDelay, profileGridShift, add_assoc, mul_add]
        ring
      rw [haff]
      calc
        l = (1 - θ) * l + θ * l := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (Finset.inf'_le g hs) (sub_nonneg.mpr hθ₁))
          (mul_le_mul_of_nonneg_left (Finset.inf'_le g hsn) hθ₀)
  refine le_antisymm ?_ (le_csInf hnonempty hlower)
  exact Finset.le_inf' _ _ fun s hs => csInf_le ⟨l, hlower⟩ (hmem s hs)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileIntegral_eq_gridDelay,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileScore_clip_delays,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileIntegral_inf_eq_grid] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
