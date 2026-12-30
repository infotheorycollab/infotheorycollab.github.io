import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Cuts

/-! The functions and free parameters of the master inequality. -/

open Real

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- `σ²_ϑ(η) = (η - ½ ln(1-2ϑ))/ϑ`. -/
noncomputable def sig2 (θ η : ℝ) : ℝ := (η - 1 / 2 * Real.log (1 - 2 * θ)) / θ

/-- `R_ϑ(η) = √(2η) + η + √(2 η σ²_ϑ(η)) + 2η`. -/
noncomputable def Rth (θ η : ℝ) : ℝ := √(2 * η) + η + √(2 * η * sig2 θ η) + 2 * η

/-- The constant `K = 1 + (1-2βγ)/(γ(1+β)²)`. -/
noncomputable def Kc (γ β : ℝ) : ℝ :=
  1 + (1 - 2 * β * γ) / (γ * (1 + β) ^ 2)

/-! ### The functions of the converse -/

/-- `G(x) = 2(C(S) - x) - C(2S + 2κ(x))`. -/
noncomputable def Gf (s x : ℝ) : ℝ := 2 * (Cap s - x) - Cap (2 * s + 2 * kap s x)

/-- Free parameters of the converse. -/
structure Design where
  γ : ℝ
  β : ℝ
  t : ℝ
  μ : ℝ
  θ : ℝ

namespace Design

variable (D : Design)

/-- `λ = t √γ`. -/
noncomputable def lam : ℝ := D.t * √D.γ
/-- `ω = t γ`. -/
noncomputable def om : ℝ := D.t * D.γ
/-- `v = 1 + λ²`. -/
noncomputable def v : ℝ := 1 + D.lam ^ 2
/-- `α = μ √γ`. -/
noncomputable def al : ℝ := D.μ * √D.γ
/-- `a = (1 + ω(1-β)/2)/√v`. -/
noncomputable def a : ℝ := (1 + D.om * (1 - D.β) / 2) / √D.v
/-- `c_A = √γ - α(1+ω)`. -/
noncomputable def cA : ℝ := √D.γ - D.al * (1 + D.om)
/-- `c_B = -β√γ - α(1-βω)`. -/
noncomputable def cB : ℝ := -D.β * √D.γ - D.al * (1 - D.β * D.om)
/-- `L_f = ((1-βω)² S + v)/(1+S)`. -/
noncomputable def Lf (s : ℝ) : ℝ := ((1 - D.β * D.om) ^ 2 * s + D.v) / (1 + s)
/-- `u(x)`. -/
noncomputable def u (s x : ℝ) : ℝ :=
  (1 - D.al * D.lam) ^ 2 + D.al ^ 2 + (D.cA ^ 2 + D.cB ^ 2) * s + 2 * |D.cA * D.cB| * kap s x
/-- `K = 1 + (1-2βγ)/(γ(1+β)²)`. -/
noncomputable def K : ℝ := Kc D.γ D.β
/-- `r(x)`. -/
noncomputable def r (s x : ℝ) : ℝ :=
  x + 1 / 2 * Real.log (D.u s x * D.Lf s) +
    D.om ^ 2 * (1 + D.β) ^ 2 * (s + kap s x) / (4 * D.v) + Rth D.θ (2 * x)

/-- Admissible parameters. -/
structure Adm : Prop where
  hγ : 0 < D.γ
  hβ : 0 ≤ D.β
  hβγ : 2 * D.β * D.γ ≤ 1
  hθ0 : 0 < D.θ
  hθ : D.θ < 1 / 2
  ha0 : 0 < D.a
  ha1 : D.a ≤ 1

lemma v_pos : 0 < D.v := by unfold v; positivity

lemma u_pos {s x : ℝ} (hs : 0 < s) : 0 < D.u s x := by
  have hk : 0 ≤ kap s x := Real.sqrt_nonneg _
  have h1 : 0 < (1 - D.al * D.lam) ^ 2 + D.al ^ 2 := by
    rcases eq_or_ne D.al 0 with h | h
    · rw [h]; norm_num
    · have := sq_nonneg (1 - D.al * D.lam); have := sq_pos_of_ne_zero h; linarith
  unfold u
  positivity

lemma Lf_pos {s : ℝ} (hs : 0 < s) : 0 < D.Lf s := by
  have := D.v_pos
  unfold Lf; positivity

lemma K_pos (h : D.Adm) : 0 < D.K := by
  have := h.hγ; have := h.hβ
  have h1 : 0 ≤ 1 - 2 * D.β * D.γ := by linarith [h.hβγ]
  unfold K Kc
  positivity

end Design

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
