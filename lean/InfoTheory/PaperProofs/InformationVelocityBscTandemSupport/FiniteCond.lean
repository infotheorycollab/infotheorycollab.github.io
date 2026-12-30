import Mathlib

/-!
# Finite conditional expectations and `Var(E[U | K])`

On a finite sample space `Ω` with nonnegative weights `w`, `cexp w U K ω` is `E_w[U | K](ω)`
(a ratio of finite sums, `0` on null fibres) and `cvar w U K = Var_w(E_w[U | K])`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [DecidableEq κ]

/-- Numerator of `E_w[U | K = k]`. -/
noncomputable def fnum (w U : Ω → ℝ) (K : Ω → κ) (k : κ) : ℝ :=
  ∑ ω', if K ω' = k then w ω' * U ω' else 0

/-- Mass of the fibre `{K = k}`. -/
noncomputable def fden (w : Ω → ℝ) (K : Ω → κ) (k : κ) : ℝ :=
  ∑ ω', if K ω' = k then w ω' else 0

/-- `E_w[U | K](ω)`. -/
noncomputable def cexp (w U : Ω → ℝ) (K : Ω → κ) (ω : Ω) : ℝ :=
  fnum w U K (K ω) / fden w K (K ω)

/-- `Var_w(E_w[U | K])`. -/
noncomputable def cvar (w U : Ω → ℝ) (K : Ω → κ) : ℝ :=
  (∑ ω, w ω * cexp w U K ω ^ 2) - (∑ ω, w ω * U ω) ^ 2

theorem le_fden {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (K : Ω → κ) (ω : Ω) :
    w ω ≤ fden w K (K ω) := by
  unfold fden
  have := Finset.single_le_sum (f := fun x => if K x = K ω then w x else 0)
    (fun x _ => by split_ifs <;> simp [hw x]) (Finset.mem_univ ω)
  simpa using this

theorem fden_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (K : Ω → κ) (k : κ) : 0 ≤ fden w K k :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

/-- Defining property of conditional expectation: for `φ = ψ ∘ K`,
`Σ w φ E[U|K] = Σ w φ U`. -/
theorem sum_mul_cexp {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (U : Ω → ℝ) (K : Ω → κ) (ψ : κ → ℝ) :
    ∑ ω, w ω * ψ (K ω) * cexp w U K ω = ∑ ω, w ω * ψ (K ω) * U ω := by
  unfold cexp fnum
  -- swap the double sum
  have h1 : ∀ ω, w ω * ψ (K ω) * ((∑ ω', if K ω' = K ω then w ω' * U ω' else 0) /
      fden w K (K ω)) = ∑ ω', (if K ω' = K ω then
        w ω' * U ω' * (w ω * ψ (K ω') / fden w K (K ω')) else 0) := by
    intro ω
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs with h
    · rw [h]; ring
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have h2 : (∑ ω, if K ω' = K ω then w ω' * U ω' * (w ω * ψ (K ω') / fden w K (K ω')) else 0)
      = fden w K (K ω') * (w ω' * U ω' * ψ (K ω') / fden w K (K ω')) := by
    unfold fden
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : K ω' = K ω
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  rw [h2]
  by_cases hd : fden w K (K ω') = 0
  · have : w ω' = 0 := le_antisymm (hd ▸ le_fden hw K ω') (hw ω')
    simp [this, hd]
  · field_simp

theorem sum_cexp {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (U : Ω → ℝ) (K : Ω → κ) :
    ∑ ω, w ω * cexp w U K ω = ∑ ω, w ω * U ω := by
  have := sum_mul_cexp hw U K (fun _ => 1)
  simpa using this

/-- `E[U|K]` is a function of `K`. -/
theorem cexp_eq_of_key {w U : Ω → ℝ} {K : Ω → κ} {ω ω' : Ω} (h : K ω = K ω') :
    cexp w U K ω = cexp w U K ω' := by
  unfold cexp; rw [h]

/-- Refinement identity: if `K = θ ∘ K'` then
`Σ w E[U|K']² - Σ w E[U|K]² = Σ w (E[U|K'] - E[U|K])²`. -/
theorem refine_identity {κ' : Type*} [DecidableEq κ'] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (U : Ω → ℝ) (K : Ω → κ) (K' : Ω → κ') (θ : κ' → κ) (hK : ∀ ω, K ω = θ (K' ω)) :
    (∑ ω, w ω * cexp w U K' ω ^ 2) - (∑ ω, w ω * cexp w U K ω ^ 2)
      = ∑ ω, w ω * (cexp w U K' ω - cexp w U K ω) ^ 2 := by
  -- Σ w E[U|K] E[U|K'] = Σ w E[U|K] U = Σ w E[U|K]^2
  have a1 : ∑ ω, w ω * cexp w U K ω * cexp w U K' ω = ∑ ω, w ω * cexp w U K ω * U ω := by
    have e : ∀ ω, cexp w U K ω = fnum w U K (θ (K' ω)) / fden w K (θ (K' ω)) := fun ω => by
      simp [cexp, hK ω]
    simp_rw [e]
    exact sum_mul_cexp hw U K' (fun k' => fnum w U K (θ k') / fden w K (θ k'))
  have a2 : ∑ ω, w ω * cexp w U K ω * cexp w U K ω = ∑ ω, w ω * cexp w U K ω * U ω :=
    sum_mul_cexp hw U K (fun k => fnum w U K k / fden w K k)
  have e : ∀ ω, w ω * (cexp w U K' ω - cexp w U K ω) ^ 2 = w ω * cexp w U K' ω ^ 2
      - 2 * (w ω * cexp w U K ω * cexp w U K' ω) + w ω * cexp w U K ω * cexp w U K ω := by
    intro ω; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [a1, a2]
  have : ∑ ω, w ω * cexp w U K ω ^ 2 = ∑ ω, w ω * cexp w U K ω * U ω := by
    rw [← a2]; congr 1; ext ω; ring
  rw [this]; ring

/-- Monotonicity of `Var(E[U|K])` under refinement. -/
theorem cvar_mono {κ' : Type*} [DecidableEq κ'] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (U : Ω → ℝ) (K : Ω → κ) (K' : Ω → κ') (θ : κ' → κ) (hK : ∀ ω, K ω = θ (K' ω)) :
    cvar w U K ≤ cvar w U K' := by
  have := refine_identity hw U K K' θ hK
  have h0 : 0 ≤ ∑ ω, w ω * (cexp w U K' ω - cexp w U K ω) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)
  unfold cvar; linarith

theorem cvar_congr {κ' : Type*} [DecidableEq κ'] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (U : Ω → ℝ) (K : Ω → κ) (K' : Ω → κ') (θ : κ' → κ) (θ' : κ → κ')
    (hK : ∀ ω, K ω = θ (K' ω)) (hK' : ∀ ω, K' ω = θ' (K ω)) :
    cvar w U K = cvar w U K' :=
  le_antisymm (cvar_mono hw U K K' θ hK) (cvar_mono hw U K' K θ' hK')

/-- `Var(E[U|K]) ≥ 0`. -/
theorem cvar_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (U : Ω → ℝ) (K : Ω → κ) : 0 ≤ cvar w U K := by
  -- coarsest key
  have := cvar_mono hw U (fun _ => ()) K (fun _ => ()) (fun _ => rfl)
  have hc : ∀ ω, cexp w U (fun _ => ()) ω = ∑ ω, w ω * U ω := by
    intro ω; simp [cexp, fnum, fden, hw1]
  have : cvar w U (fun _ => ()) = 0 := by
    unfold cvar; simp_rw [hc]; rw [← Finset.sum_mul, hw1]; ring
  linarith

/-- If `U` is a function of `K` then `E[U|K] = U` on the support, so `cvar w U K = Var(U)`. -/
theorem cvar_of_measurable {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (U : Ω → ℝ) (K : Ω → κ)
    (ψ : κ → ℝ) (hU : ∀ ω, U ω = ψ (K ω)) :
    cvar w U K = (∑ ω, w ω * U ω ^ 2) - (∑ ω, w ω * U ω) ^ 2 := by
  unfold cvar
  congr 1
  have a : ∑ ω, w ω * cexp w U K ω * cexp w U K ω = ∑ ω, w ω * cexp w U K ω * U ω :=
    sum_mul_cexp hw U K (fun k => fnum w U K k / fden w K k)
  have b := sum_mul_cexp hw U K ψ
  have e1 : ∑ ω, w ω * cexp w U K ω ^ 2 = ∑ ω, w ω * cexp w U K ω * U ω := by
    rw [← a]; congr 1; ext ω; ring
  have e2 : ∑ ω, w ω * U ω ^ 2 = ∑ ω, w ω * U ω * cexp w U K ω := by
    rw [← (show ∑ ω, w ω * ψ (K ω) * cexp w U K ω = ∑ ω, w ω * U ω * cexp w U K ω by
      congr 1; ext ω; rw [hU ω]), b]
    congr 1; ext ω; rw [hU ω]; ring
  rw [e1, e2]; congr 1; ext ω; ring

/-! ### Pushforward invariance -/

/-- `φ` pushes `w'` forward to `w`. -/
def PushesTo {Ω' : Type*} [Fintype Ω'] (w' : Ω' → ℝ) (φ : Ω' → Ω) (w : Ω → ℝ) : Prop :=
  ∀ F : Ω → ℝ, ∑ ω', w' ω' * F (φ ω') = ∑ ω, w ω * F ω

theorem cexp_push {Ω' : Type*} [Fintype Ω'] {w' : Ω' → ℝ} {φ : Ω' → Ω} {w : Ω → ℝ}
    (h : PushesTo w' φ w) (U : Ω → ℝ) (K : Ω → κ) (ω' : Ω') :
    cexp w' (U ∘ φ) (K ∘ φ) ω' = cexp w U K (φ ω') := by
  unfold cexp fnum fden
  have h1 := h (fun ω => if K ω = K (φ ω') then U ω else 0)
  have h2 := h (fun ω => if K ω = K (φ ω') then 1 else 0)
  simp only [Function.comp, mul_ite, mul_one, mul_zero] at h1 h2 ⊢
  rw [h1, h2]

theorem cvar_push {Ω' : Type*} [Fintype Ω'] {w' : Ω' → ℝ} {φ : Ω' → Ω} {w : Ω → ℝ}
    (h : PushesTo w' φ w) (U : Ω → ℝ) (K : Ω → κ) :
    cvar w' (U ∘ φ) (K ∘ φ) = cvar w U K := by
  unfold cvar
  simp_rw [cexp_push h]
  rw [h (fun ω => cexp w U K ω ^ 2), show ∑ ω', w' ω' * (U ∘ φ) ω' = ∑ ω, w ω * U ω from h U]

end

end InfoTheory.PaperProofs.InformationVelocityBscTandem
