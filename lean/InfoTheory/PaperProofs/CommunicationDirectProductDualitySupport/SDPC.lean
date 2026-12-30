import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Floor
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.DualityCor

/-! Theorem 3 (scalar criteria for the Strong Direct Product Conjecture), the directions that
follow from the finite-`k` converse and the duality alone:
`(4) ⇔ (5)`, `(4) ⇒ SDPC` and `(5) ⇒ SDPC`, for each of `Bob-only` and `Both-local`.

* `SDPC c`: there are `c₁, c' > 0` such that for every total Boolean `f` on finite nonempty
  alphabets, every `k ≥ 1` and every `C < c' k R_{1/3}(f)`, `p_k(C) < 2^{-c₁ k}`; this is
  `R_{1 - 2^{-c₁ k}}(f^k) ≥ c' k R_{1/3}(f)` (`eq:sdpc-intro`).
* `Constrained c` (`eq:sdpc-constrained`): `sup_μ inf_{V : L ≤ δ} U ≥ α R`, written in the
  equivalent form `∀ ε > 0, ∃ μ, ∀ V, L(μ,V) ≤ δ → U(μ,V) ≥ α R - ε` (the constraint set is
  nonempty, it contains a `V` with `L = 0`).
* `Scalar c` (`eq:sdpc-scalar`): `Φ_f(min(1, γ/R)) ≥ η`.

The converse directions `SDPC ⇒ (4), (5)` need the achievability half of Theorem 1. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

/-- `R_{1/3}(f) = min{C : p_1(C) ≥ 2/3}`. -/
def Rthird {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) : ℕ :=
  sInf {C : ℕ | (2 / 3 : ℝ) ≤ pk f c 1 C}

/-- The Strong Direct Product Conjecture (`eq:sdpc-intro`) under convention `c`. -/
def SDPC (c : OutConv) : Prop :=
  ∃ c₁ c' : ℝ, 0 < c₁ ∧ 0 < c' ∧ ∀ (𝒳 𝒴 : Type) [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒳]
    [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool) (k C : ℕ), 1 ≤ k →
      (C : ℝ) < c' * k * (Rthird f c : ℝ) → pk f c k C < (2 : ℝ) ^ (-(c₁ * k))

/-- The constrained single-copy criterion (`eq:sdpc-constrained`). -/
def Constrained (c : OutConv) : Prop :=
  ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧ ∀ (𝒳 𝒴 : Type) [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒳]
    [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool), 1 ≤ Rthird f c → ∀ ε : ℝ, 0 < ε →
      ∃ μ : ProbDist (𝒳 × 𝒴), ∀ A : AuxSeq μ, A.L f c ≤ δ → α * Rthird f c - ε ≤ A.U f c

/-- The unconstrained scalar criterion (`eq:sdpc-scalar`). -/
def Scalar (c : OutConv) : Prop :=
  ∃ γ η : ℝ, 0 < γ ∧ 0 < η ∧ ∀ (𝒳 𝒴 : Type) [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒳]
    [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool), 1 ≤ Rthird f c →
      η ≤ Phi f c (min 1 (γ / Rthird f c))

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒳] [Nonempty 𝒴]

/-- From a uniform exponent at rate `c' R` to the SDPC bound, via the finite-`k` converse. -/
lemma pk_lt_of_Ef (f : 𝒳 → 𝒴 → Bool) (c : OutConv) {c0 c' R : ℝ} (hc0 : 0 < c0)
    (hR : 0 ≤ c' * R) (hE : c0 ≤ Ef f c (c' * R)) (k C : ℕ) (hk : 1 ≤ k)
    (hC : (C : ℝ) < c' * k * R) : pk f c k C < (2 : ℝ) ^ (-(c0 / 2 * k)) := by
  haveI : NeZero k := ⟨by omega⟩
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := pk_le_rate (k := k) (C := C) f c (c' * R) (by nlinarith)
  refine lt_of_le_of_lt h1 (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_)
  nlinarith

/-- `(4)` gives a uniform exponent at rate `α R / 2`. -/
lemma Ef_of_constrained (f : 𝒳 → 𝒴 → Bool) (c : OutConv) {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hR : 1 ≤ Rthird f c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ μ : ProbDist (𝒳 × 𝒴), ∀ A : AuxSeq μ, A.L f c ≤ δ →
      α * Rthird f c - ε ≤ A.U f c) :
    min δ (α / 4) ≤ Ef f c (α / 2 * Rthird f c) := by
  have hR1 : (1 : ℝ) ≤ (Rthird f c : ℝ) := by exact_mod_cast hR
  set R : ℝ := (Rthird f c : ℝ)
  obtain ⟨μ, hμ⟩ := h (α * R / 4) (by positivity)
  refine le_trans ?_ (EfMu_le_Ef f c μ (by positivity))
  refine le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ ?_
  rintro _ ⟨A, rfl⟩
  by_cases hL : A.L f c ≤ δ
  · have := hμ A hL
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (min_le_right _ _) ?_
    nlinarith
  · push Not at hL
    exact le_trans (min_le_left _ _) (le_trans hL.le (le_max_left _ _))

/-- `(5)` gives a uniform exponent at rate `η R / (2γ)`. -/
lemma Ef_of_scalar (f : 𝒳 → 𝒴 → Bool) (c : OutConv) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hR : 1 ≤ Rthird f c) (h : η ≤ Phi f c (min 1 (γ / Rthird f c))) :
    η / 2 ≤ Ef f c (η / (2 * γ) * Rthird f c) := by
  have hR1 : (1 : ℝ) ≤ (Rthird f c : ℝ) := by exact_mod_cast hR
  set R : ℝ := (Rthird f c : ℝ)
  have hR0 : 0 < R := by linarith
  have hr : 0 ≤ η / (2 * γ) * R := by positivity
  rcases le_or_gt γ R with hγR | hγR
  · have hmin : min 1 (γ / R) = γ / R := min_eq_right (by rw [div_le_one hR0]; exact hγR)
    rw [hmin] at h
    have := Phi_sub_le_Ef f c (lam := γ / R) (by positivity) (by rw [div_le_one hR0]; exact hγR) hr
    have e : γ / R * (η / (2 * γ) * R) = η / 2 := by field_simp
    rw [e] at this
    linarith
  · have hmin : min 1 (γ / R) = 1 := min_eq_left (by rw [le_div_iff₀ hR0]; linarith)
    rw [hmin] at h
    have := Phi_sub_le_Ef f c (lam := 1) zero_le_one le_rfl hr
    have e : η / (2 * γ) * R ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- **Theorem 3, `(4) ⇒ SDPC`.** -/
theorem sdpc_of_constrained (c : OutConv) (h : Constrained c) : SDPC c := by
  obtain ⟨δ, α, hδ, hα, hall⟩ := h
  refine ⟨min δ (α / 4) / 2, α / 2, by positivity, by positivity, ?_⟩
  intro 𝒳 𝒴 _ _ _ _ f k C hk hC
  by_cases hR : 1 ≤ Rthird f c
  · have hE := Ef_of_constrained f c hδ hα hR (hall 𝒳 𝒴 f hR)
    exact pk_lt_of_Ef f c (lt_min hδ (by positivity)) (by positivity) hE k C hk
      (by linarith)
  · have : Rthird f c = 0 := by omega
    rw [this] at hC
    simp at hC
    exact absurd hC (not_lt.mpr (Nat.cast_nonneg C))

/-- **Theorem 3, `(5) ⇒ SDPC`.** -/
theorem sdpc_of_scalar (c : OutConv) (h : Scalar c) : SDPC c := by
  obtain ⟨γ, η, hγ, hη, hall⟩ := h
  refine ⟨η / 2 / 2, η / (2 * γ), by positivity, by positivity, ?_⟩
  intro 𝒳 𝒴 _ _ _ _ f k C hk hC
  by_cases hR : 1 ≤ Rthird f c
  · have hE := Ef_of_scalar f c hγ hη hR (hall 𝒳 𝒴 f hR)
    exact pk_lt_of_Ef f c (by positivity) (by positivity) hE k C hk (by linarith)
  · have : Rthird f c = 0 := by omega
    rw [this] at hC
    simp at hC
    exact absurd hC (not_lt.mpr (Nat.cast_nonneg C))

/-- **Theorem 3, `(4) ⇒ (5)`.** -/
theorem scalar_of_constrained (c : OutConv) (h : Constrained c) : Scalar c := by
  obtain ⟨δ, α, hδ, hα, hall⟩ := h
  refine ⟨2 / α, min δ (α / 4) / 2, by positivity, by positivity, ?_⟩
  intro 𝒳 𝒴 _ _ _ _ f hR
  have hR1 : (1 : ℝ) ≤ (Rthird f c : ℝ) := by exact_mod_cast hR
  set R : ℝ := (Rthird f c : ℝ)
  have hR0 : 0 < R := by linarith
  have hc0 : 0 < min δ (α / 4) := lt_min hδ (by positivity)
  have hE := Ef_of_constrained f c hδ hα hR (hall 𝒳 𝒴 f hR)
  obtain ⟨lam, h0, h1, hlt⟩ := fenchel_dual_exists f c (r := α / 2 * R) (by positivity)
    (e := min δ (α / 4) / 2) (by linarith)
  have hP1 := Phi_le_one f c h0 h1
  have hlam : lam ≤ min 1 (2 / α / R) := by
    refine le_min h1 ?_
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hmono := Phi_mono f c h0 hlam (min_le_left _ _)
  nlinarith [mul_nonneg h0 (show 0 ≤ α / 2 * R by positivity)]

/-- **Theorem 3, `(5) ⇒ (4)`.** -/
theorem constrained_of_scalar (c : OutConv) (h : Scalar c) : Constrained c := by
  obtain ⟨γ, η, hγ, hη, hall⟩ := h
  refine ⟨η / 4, η / (2 * γ), by positivity, by positivity, ?_⟩
  intro 𝒳 𝒴 _ _ _ _ f hR ε hε
  have hR1 : (1 : ℝ) ≤ (Rthird f c : ℝ) := by exact_mod_cast hR
  set R : ℝ := (Rthird f c : ℝ)
  have hE := Ef_of_scalar f c hγ hη hR (hall 𝒳 𝒴 f hR)
  have hlt : η / 4 < Ef f c (η / (2 * γ) * R) := by linarith
  rw [Ef_eq_sSup_EfMu] at hlt
  obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := exists_lt_of_lt_csSup (range_mu_nonempty _) hlt
  refine ⟨μ, fun A hL => ?_⟩
  have h1 : EfMu f c μ (η / (2 * γ) * R) ≤ max (A.L f c) (A.U f c - η / (2 * γ) * R) :=
    csInf_le (EfMu_bdd f c μ _) ⟨A, rfl⟩
  have h2 : η / 4 < max (A.L f c) (A.U f c - η / (2 * γ) * R) := lt_of_lt_of_le hμ h1
  rcases lt_max_iff.mp h2 with h3 | h3
  · linarith
  · linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
