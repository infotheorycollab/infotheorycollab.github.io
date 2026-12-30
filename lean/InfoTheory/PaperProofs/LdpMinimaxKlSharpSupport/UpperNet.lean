import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperCore

/-!
# Pilot localization: a finite net of centers and elementary loss bounds
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ} {a : α → ℝ} {Q : DMC (Fin k) α}

/-- Uniform version of `core_box`: the action is indexed by any pilot vector `x` that is within `ρ`
of the true `p`. -/
theorem core_net (hk : 0 < k) (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    {ε η B : ℝ} (hε : 0 < ε) (hη : 0 < η) (hηB : η ≤ B) :
    ∃ V : (Fin k → ℝ) → Finset (Fin k) → (n : ℕ) → (Fin n → α) → Fin k → ℝ,
      (∀ x Z n y i, η ≤ V x Z n y i ∧ V x Z n y i ≤ B) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p : ProbDist (Fin k), ∀ x : Fin k → ℝ,
        (∀ i, |x i - p.pmf i| < ρ) → ∀ Z : Finset (Fin k),
        (∀ i ∈ Z, Real.sqrt n * p.pmf i ≤ B) →
        EE (outputMarginal Q p.pmf) n (fun y => ∑ i ∈ Z, phi (Real.sqrt n * p.pmf i) (V x Z n y i)) ≤
          (Cgauss Q).toReal + ε + k * η := by
  classical
  have hcore := fun p₀ : ProbDist (Fin k) => core_box hk hℓ hQ hid p₀ hε hη hηB
  choose W hWb r hr n₁ hW using hcore
  let K : Set (Fin k → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have hK : IsCompact K := by
    have := isCompact_stdSimplex ℝ (Fin k)
    exact this
  let mk : ∀ x ∈ K, ProbDist (Fin k) := fun x hx => ⟨x, hx.1, hx.2⟩
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover'
    (fun x hx => {z | ∀ i, |z i - x i| < r (mk x hx) / 2}) fun x hx => by
      have : {z : Fin k → ℝ | ∀ i, |z i - x i| < r (mk x hx) / 2} =
          ⋂ i, {z | |z i - x i| < r (mk x hx) / 2} := by ext z; simp
      rw [this]
      refine (isOpen_iInter_of_finite fun i => ?_).mem_nhds (by simp [hr])
      exact isOpen_lt (by fun_prop) continuous_const
  have hne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with h | h
    · subst h
      have := ht (vertex ⟨0, hk⟩ |> fun p => (⟨p.nonneg, p.sum_one⟩ : p.pmf ∈ K))
      simp at this
    · exact h
  let c : K → ProbDist (Fin k) := fun x => mk x.1 x.2
  obtain ⟨xm, hxm, hmin⟩ := t.exists_min_image (fun x => r (c x)) hne
  let ρ := r (c xm) / 4
  have hρ : 0 < ρ := by have := hr (c xm); positivity
  let good : (Fin k → ℝ) → K → Prop := fun x z => z ∈ t ∧ ∀ i, |x i - z.1 i| < 3 * r (c z) / 4
  let sel : (Fin k → ℝ) → ProbDist (Fin k) := fun x =>
    if h : ∃ z, good x z then c h.choose else vertex ⟨0, hk⟩
  refine ⟨fun x => W (sel x), fun x => hWb (sel x), ρ, hρ, t.sup' hne fun z => n₁ (c z), ?_⟩
  intro n hn p x hx Z hZ
  have hpK : p.pmf ∈ K := ⟨p.nonneg, p.sum_one⟩
  obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.mp (ht hpK)
  have hpz : ∀ i, |p.pmf i - z.1 i| < r (c z) / 2 := hpz
  have hex : ∃ z, good x z := by
    refine ⟨z, hz, fun i => ?_⟩
    have h1 : ρ ≤ r (c z) / 4 := by simp only [ρ]; linarith [hmin z hz]
    calc |x i - z.1 i| ≤ |x i - p.pmf i| + |p.pmf i - z.1 i| := abs_sub_le _ _ _
      _ < ρ + r (c z) / 2 := add_lt_add (hx i) (hpz i)
      _ ≤ _ := by linarith
  have hsel : sel x = c hex.choose := by simp only [sel, dif_pos hex]
  have hgood := hex.choose_spec
  set z' := hex.choose
  have hn' : n₁ (c z') ≤ n := (Finset.le_sup' (fun z => n₁ (c z)) hgood.1).trans hn
  simp only [hsel]
  refine hW (c z') n hn' p (fun i => ?_) Z hZ
  have h1 : ρ ≤ r (c z') / 4 := by simp only [ρ]; linarith [hmin z' hgood.1]
  calc |p.pmf i - z'.1 i| ≤ |p.pmf i - x i| + |x i - z'.1 i| := abs_sub_le _ _ _
    _ < ρ + 3 * r (c z') / 4 := add_lt_add (by rw [abs_sub_comm]; exact hx i) (hgood.2 i)
    _ ≤ _ := by linarith

/-! ### Elementary loss bounds -/

/-- Crude loss bound for clipped actions. -/
noncomputable def crude (η B h : ℝ) : ℝ := h * (2 * Real.sqrt (h / η)) + B

lemma phi_le_crude {η B h v : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hv : η ≤ v) (hvB : v ≤ B) :
    phi h v ≤ crude η B h := by
  have hv0 : 0 < v := hη.trans_le hv
  unfold crude
  rcases hh.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; exact hvB
  · rw [phi_of_pos hpos]
    have h1 : Real.log (h / v) ≤ Real.log (h / η) :=
      Real.log_le_log (div_pos hpos hv0) (div_le_div_of_nonneg_left hpos.le hη hv)
    have hq : 0 < h / η := div_pos hpos hη
    have h2 : Real.log (h / η) ≤ 2 * Real.sqrt (h / η) := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq)
      have h4 : Real.log (Real.sqrt (h / η)) = Real.log (h / η) / 2 := Real.log_sqrt hq.le
      linarith
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hh
    linarith

lemma crude_mono {η B h h' : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hhh : h ≤ h') :
    crude η B h ≤ crude η B h' := by
  have := hh.trans hhh
  unfold crude; gcongr

lemma crude_nonneg {η B h : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h) : 0 ≤ crude η B h := by
  unfold crude; positivity

/-- Loss of the floored linear estimate at a coordinate with `h ≥ T/2`. -/
lemma phi_floor_large {T h x : ℝ} (hT : 0 < T) (hh : T / 2 ≤ h) :
    phi h (max (T / 2) x) ≤ 2 / T * (x - h) ^ 2 := by
  have hv : T / 2 ≤ max (T / 2) x := le_max_left _ _
  have hv0 : 0 < max (T / 2) x := by linarith
  refine (phi_le_quad (by linarith) hv0).trans ?_
  have h1 : (h - max (T / 2) x) ^ 2 ≤ (x - h) ^ 2 := by
    rcases le_total x (T / 2) with hc | hc
    · rw [max_eq_left hc]; nlinarith
    · rw [max_eq_right hc]; nlinarith
  rw [div_le_iff₀ hv0]
  have h2 : 2 / T * (x - h) ^ 2 * (T / 2) = (x - h) ^ 2 := by field_simp
  calc _ ≤ (x - h) ^ 2 := h1
    _ = 2 / T * (x - h) ^ 2 * (T / 2) := h2.symm
    _ ≤ _ := by gcongr

/-- Loss of the floored linear estimate at a coordinate with `0 ≤ h ≤ T/2`. -/
lemma phi_floor_small {T h x : ℝ} (hT : 0 < T) (h0 : 0 ≤ h) (hh : h ≤ T / 2) :
    phi h (max (T / 2) x) ≤ 2 / T * (x - h) ^ 2 + T / 2 := by
  have hv : T / 2 ≤ max (T / 2) x := le_max_left _ _
  have hv0 : 0 < max (T / 2) x := by linarith
  refine (phi_le_quad h0 hv0).trans ?_
  have h1 : (h - max (T / 2) x) ^ 2 ≤ (x - h) ^ 2 + (T / 2) ^ 2 := by
    rcases le_total x (T / 2) with hc | hc
    · rw [max_eq_left hc]; nlinarith [sq_nonneg (x - h)]
    · rw [max_eq_right hc]; nlinarith [sq_nonneg (T / 2)]
  rw [div_le_iff₀ hv0]
  have h2 : (2 / T * (x - h) ^ 2 + T / 2) * (T / 2) = (x - h) ^ 2 + (T / 2) ^ 2 := by field_simp
  calc _ ≤ _ := h1
    _ = (2 / T * (x - h) ^ 2 + T / 2) * (T / 2) := h2.symm
    _ ≤ _ := by gcongr

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
