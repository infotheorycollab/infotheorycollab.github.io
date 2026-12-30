import InfoTheory.Core
import InfoTheory.Solutions.EntropyRegionSupport.Bridge
import InfoTheory.Solutions.EntropyRegionSupport.LTSDisproof

/-!
# Double-Markov Stability of the Ingleton Inequality: Core Definitions, Fixtures, and Lemma 1

This module defines the four-variable functionals `H`, `J`, `U`, `W`, `Icd`, `cDef`, `dDef`,
`V`, `P`, the stability functions `F` and `F_J`, the five-parameter profile `profile`,
the normalized slice `hSlice` (`h_x(y)`), and its boundary height `B(x)`, on `Finset (Fin 4) → ℝ`
with respect to `InfoTheory.InAlmostEntropicCone 4`.

We also establish:
1. Closure properties of `InAlmostEntropicCone 4` (closed convex cone, polymatroid inclusion).
2. The six binary fixtures (`h(1,0,0,0,0)`, `h(0,1,0,0,0)`, `h(0,0,1,0,0)`, `h_def`, `h_norm`,
   and `r_AB = h(0,0,1,1,-3)`).
3. **Lemma 1 (`lemma_dfz_symmetrized`)**: the symmetrized DFZ Theorem 10 inequalities (3)-(5)
   and `P(h) = 0 → V(h) ≤ 0` for all `h ∈ cl(Γ*_4)` and all `k : ℕ`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory
open InfoTheory.Solutions.EntropyRegionSupport

/-! ### Four-variable functionals on `Finset (Fin 4) → ℝ` -/

/-- Joint entropy `H(h) = h_{ABCD}`. -/
def H4 (h : Finset (Fin 4) → ℝ) : ℝ := h {0, 1, 2, 3}

/-- Mutual information `J(h) = I_h(A; B)`. -/
def J4 (h : Finset (Fin 4) → ℝ) : ℝ := h {0} + h {1} - h {0, 1}

/-- Conditional mutual information `U(h) = I_h(A; B | C)`. -/
def U4 (h : Finset (Fin 4) → ℝ) : ℝ := h {0, 2} + h {1, 2} - h {2} - h {0, 1, 2}

/-- Conditional mutual information `W(h) = I_h(A; B | D)`. -/
def W4 (h : Finset (Fin 4) → ℝ) : ℝ := h {0, 3} + h {1, 3} - h {3} - h {0, 1, 3}

/-- Mutual information `I_{CD}(h) = I_h(C; D)`. -/
def Icd4 (h : Finset (Fin 4) → ℝ) : ℝ := h {2} + h {3} - h {2, 3}

/-- Double-Markov defect for `C`: `c(h) = I_h(A; C | B) + I_h(B; C | A)`. -/
def cDef4 (h : Finset (Fin 4) → ℝ) : ℝ :=
  (h {0, 1} + h {1, 2} - h {1} - h {0, 1, 2}) +
  (h {0, 1} + h {0, 2} - h {0} - h {0, 1, 2})

/-- Double-Markov defect for `D`: `d(h) = I_h(A; D | B) + I_h(B; D | A)`. -/
def dDef4 (h : Finset (Fin 4) → ℝ) : ℝ :=
  (h {0, 1} + h {1, 3} - h {1} - h {0, 1, 3}) +
  (h {0, 1} + h {0, 3} - h {0} - h {0, 1, 3})

/-- Ingleton violation functional `V(h) = J(h) - U(h) - W(h) - I_{CD}(h)`. -/
def V4 (h : Finset (Fin 4) → ℝ) : ℝ := J4 h - U4 h - W4 h - Icd4 h

/-- Total double-Markov defect `P(h) = c(h) + d(h)`. -/
def P4 (h : Finset (Fin 4) → ℝ) : ℝ := cDef4 h + dDef4 h

/-- Double-Markov Ingleton stability function at unit joint entropy:
`F(ε) = sup { V(h) : h ∈ cl(Γ*_4), H(h) = 1, P(h) = ε }`. -/
noncomputable def F_stab (ε : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
    InAlmostEntropicCone 4 h ∧ H4 h = 1 ∧ P4 h = ε ∧ V4 h = v }

/-- Double-Markov Ingleton stability function at unit mutual information `I(A;B) = 1`:
`F_J(ε) = sup { V(h) : h ∈ cl(Γ*_4), J(h) = 1, P(h) = ε }`. -/
noncomputable def FJ_stab (ε : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
    InAlmostEntropicCone 4 h ∧ J4 h = 1 ∧ P4 h = ε ∧ V4 h = v }

/-! ### Five-parameter profile and normalized two-dimensional slice -/

/-- The linear five-parameter profile `h(f, l, m, δ, v) : Finset (Fin 4) → ℝ` (Table 2). -/
def profile4 (f l m δ v : ℝ) (S : Finset (Fin 4)) : ℝ :=
  let w : EntropySlice.Weights ℝ := ![f, l, m, δ, v]
  EntropySlice.profile w (EntropyFixtures.code S)

/-- Normalized two-dimensional conditional Ingleton slice `h_x(y) = h(1/2, 1, 1, xy/4, y)`. -/
noncomputable def hSlice (x y : ℝ) : Finset (Fin 4) → ℝ :=
  profile4 (1 / 2) 1 1 (x * y / 4) y

/-- Boundary height on the normalized slice: `B(x) = sup { y ≥ 0 : h_x(y) ∈ cl(Γ*_4) }`. -/
noncomputable def sliceB (x : ℝ) : ℝ :=
  sSup { y : ℝ | 0 ≤ y ∧ InAlmostEntropicCone 4 (hSlice x y) }

/-! ### Bridge between `Finset (Fin 4) → ℝ` and `Fin 16 → ℝ` / `NonemptySubset 4 → ℝ` -/

abbrev NE4 := OMA.S_itp_entropy_region.NonemptySubset 4

/-- Restrict a 16-coordinate vector to the 15 nonempty subsets. -/
def restrictNE (h : Finset (Fin 4) → ℝ) : NE4 → ℝ := fun S => h S.1

/-- Convert a 16-coordinate vector on `Finset (Fin 4)` to `Fin 16 → ℝ` via `decode`. -/
def toFin16 (h : Finset (Fin 4) → ℝ) (i : Fin 16) : ℝ := h (EntropyFixtures.decode i)

lemma toFin16_code (h : Finset (Fin 4) → ℝ) (S : Finset (Fin 4)) :
    toFin16 h (EntropyFixtures.code S) = h S := by
  simp [toFin16, EntropyFixtures.decode_code]

lemma toFin16_profile4 (f l m δ v : ℝ) :
    toFin16 (profile4 f l m δ v) = EntropySlice.profile ![f, l, m, δ, v] := by
  funext i
  simp [toFin16, profile4, EntropyFixtures.code_decode]

lemma restrictNE_profile4 (f l m δ v : ℝ) :
    restrictNE (profile4 f l m δ v) =
      EntropyConeBridge.coords EntropyStability.maskOf ![f, l, m, δ, v] := by
  funext S
  rfl

lemma ext_restrictNE_eq {h : Finset (Fin 4) → ℝ} (h0 : h ∅ = 0) :
    LTSBridge.ext (restrictNE h) = h := by
  funext S
  by_cases hS : S.Nonempty
  · simp [LTSBridge.ext, restrictNE, hS]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [LTSBridge.ext, h0]

lemma inAlmostEntropicCone_empty {h : Finset (Fin 4) → ℝ} (hh : InAlmostEntropicCone 4 h) :
    h ∅ = 0 := by
  by_contra hne
  have hpos : 0 < |h ∅| := abs_pos.mpr hne
  obtain ⟨h', ⟨k, P, hP⟩, hclose⟩ := hh |h ∅| hpos
  have h1 := hclose ∅
  rw [hP ∅, LTSBridge.subsetEntropyVec_empty, sub_zero] at h1
  exact lt_irrefl _ h1

lemma inAlmostEntropicCone_iff_mem_closure (h : Finset (Fin 4) → ℝ) :
    InAlmostEntropicCone 4 h ↔
      h ∅ = 0 ∧ restrictNE h ∈ closure (OMA.S_itp_entropy_region.entropicVectors 4) := by
  constructor
  · intro hh
    have h0 := inAlmostEntropicCone_empty hh
    refine ⟨h0, (LTSBridge.mem_closure_iff (restrictNE h)).mpr ?_⟩
    rwa [ext_restrictNE_eq h0]
  · rintro ⟨h0, hmem⟩
    have := (LTSBridge.mem_closure_iff (restrictNE h)).mp hmem
    rwa [ext_restrictNE_eq h0] at this

lemma isEntropicVector_iff_mem_entropicVectors (h : Finset (Fin 4) → ℝ) :
    IsEntropicVector 4 h ↔
      h ∅ = 0 ∧ restrictNE h ∈ OMA.S_itp_entropy_region.entropicVectors 4 := by
  constructor
  · rintro ⟨k, P, hP⟩
    refine ⟨by rw [hP, LTSBridge.subsetEntropyVec_empty],
      ⟨k, P.pmf, P.nonneg, P.sum_one, fun S => ?_⟩⟩
    rw [restrictNE, hP, LTSBridge.subsetEntropyVec_eq]
  · rintro ⟨h0, k, p, hp0, hp1, hp⟩
    let P : ProbDist (Fin 4 → Fin k) := ⟨p, hp0, hp1⟩
    refine ⟨k, P, fun S => ?_⟩
    by_cases hS : S.Nonempty
    · have := hp ⟨S, hS⟩
      rw [← LTSBridge.subsetEntropyVec_eq P S] at this
      exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      rw [h0, LTSBridge.subsetEntropyVec_empty]

lemma isEntropicVector_imp_inAlmostEntropicCone {h : Finset (Fin 4) → ℝ}
    (hh : IsEntropicVector 4 h) : InAlmostEntropicCone 4 h := by
  rw [inAlmostEntropicCone_iff_mem_closure]
  rw [isEntropicVector_iff_mem_entropicVectors] at hh
  exact ⟨hh.1, subset_closure hh.2⟩

/-- `InAlmostEntropicCone 4` is closed under addition. -/
lemma inAlmostEntropicCone_add {h₁ h₂ : Finset (Fin 4) → ℝ}
    (h1 : InAlmostEntropicCone 4 h₁) (h2 : InAlmostEntropicCone 4 h₂) :
    InAlmostEntropicCone 4 (h₁ + h₂) := by
  rw [inAlmostEntropicCone_iff_mem_closure] at h1 h2 ⊢
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  have : restrictNE (h₁ + h₂) = restrictNE h₁ + restrictNE h₂ := rfl
  rw [this]
  exact EntropyClosedCone.add_closed h1.2 h2.2

/-- `InAlmostEntropicCone 4` is closed under nonnegative scalar multiplication. -/
lemma inAlmostEntropicCone_smul {h : Finset (Fin 4) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hh : InAlmostEntropicCone 4 h) :
    InAlmostEntropicCone 4 (c • h) := by
  rw [inAlmostEntropicCone_iff_mem_closure] at hh ⊢
  refine ⟨by simp [hh.1], ?_⟩
  have : restrictNE (c • h) = c • restrictNE h := rfl
  rw [this]
  exact EntropyClosedCone.scale_closed hh.2 hc

/-- `InAlmostEntropicCone 4` is a closed set in the product topology. -/
lemma isClosed_inAlmostEntropicCone : IsClosed {h : Finset (Fin 4) → ℝ | InAlmostEntropicCone 4 h} := by
  have heq : {h : Finset (Fin 4) → ℝ | InAlmostEntropicCone 4 h} =
      {h | h ∅ = 0} ∩ (restrictNE ⁻¹' closure (OMA.S_itp_entropy_region.entropicVectors 4)) := by
    ext h; exact inAlmostEntropicCone_iff_mem_closure h
  rw [heq]
  refine IsClosed.inter (isClosed_eq (continuous_apply ∅) continuous_const) ?_
  exact isClosed_closure.preimage (continuous_pi fun S => continuous_apply S.1)

/-- Convexity of `InAlmostEntropicCone 4`. -/
lemma inAlmostEntropicCone_convex {h₁ h₂ : Finset (Fin 4) → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : InAlmostEntropicCone 4 h₁) (h2 : InAlmostEntropicCone 4 h₂) :
    InAlmostEntropicCone 4 (θ • h₁ + (1 - θ) • h₂) :=
  inAlmostEntropicCone_add (inAlmostEntropicCone_smul hθ0 h1)
    (inAlmostEntropicCone_smul (sub_nonneg.mpr hθ1) h2)

/-! ### Functional identities between `Finset (Fin 4) → ℝ` and `Fin 16 → ℝ` -/

lemma decode_val_eq :
    EntropyFixtures.decode 0 = ∅ ∧
    EntropyFixtures.decode 1 = {0} ∧
    EntropyFixtures.decode 2 = {1} ∧
    EntropyFixtures.decode 3 = {0, 1} ∧
    EntropyFixtures.decode 4 = {2} ∧
    EntropyFixtures.decode 5 = {0, 2} ∧
    EntropyFixtures.decode 6 = {1, 2} ∧
    EntropyFixtures.decode 7 = {0, 1, 2} ∧
    EntropyFixtures.decode 8 = {3} ∧
    EntropyFixtures.decode 9 = {0, 3} ∧
    EntropyFixtures.decode 10 = {1, 3} ∧
    EntropyFixtures.decode 11 = {0, 1, 3} ∧
    EntropyFixtures.decode 12 = {2, 3} ∧
    EntropyFixtures.decode 13 = {0, 2, 3} ∧
    EntropyFixtures.decode 14 = {1, 2, 3} ∧
    EntropyFixtures.decode 15 = {0, 1, 2, 3} := by
  decide

lemma J4_eq (h : Finset (Fin 4) → ℝ) : J4 h = EntropySlice.J (toFin16 h) := by
  simp only [J4, EntropySlice.J, toFin16, decode_val_eq]

lemma U4_eq (h : Finset (Fin 4) → ℝ) : U4 h = EntropyStability.U (toFin16 h) := by
  simp only [U4, EntropyStability.U, toFin16, decode_val_eq]

lemma W4_eq (h : Finset (Fin 4) → ℝ) : W4 h = EntropyStability.W (toFin16 h) := by
  simp only [W4, EntropyStability.W, toFin16, decode_val_eq]

lemma Icd4_eq (h : Finset (Fin 4) → ℝ) : Icd4 h = EntropyStability.Icd (toFin16 h) := by
  simp only [Icd4, EntropyStability.Icd, toFin16, decode_val_eq]

lemma cDef4_eq (h : Finset (Fin 4) → ℝ) : cDef4 h = EntropyStability.CErr (toFin16 h) := by
  simp only [cDef4, EntropyStability.CErr, toFin16, decode_val_eq]

lemma dDef4_eq (h : Finset (Fin 4) → ℝ) : dDef4 h = EntropyStability.DErr (toFin16 h) := by
  simp only [dDef4, EntropyStability.DErr, toFin16, decode_val_eq]

lemma V4_eq (h : Finset (Fin 4) → ℝ) : V4 h = EntropySlice.V (toFin16 h) := by
  simp only [V4, EntropySlice.V, J4_eq, U4_eq, W4_eq, Icd4_eq,
    EntropyStability.U, EntropyStability.W, EntropyStability.Icd]

lemma P4_eq (h : Finset (Fin 4) → ℝ) : P4 h = EntropySlice.P (toFin16 h) := by
  simp only [P4, EntropySlice.P, cDef4_eq, dDef4_eq,
    EntropyStability.CErr, EntropyStability.DErr]
  ring

lemma toFin16_eq_inflate {h : Finset (Fin 4) → ℝ} (h0 : h ∅ = 0) :
    toFin16 h = EntropyStability.inflate (restrictNE h) := by
  funext i
  by_cases hi : (EntropyFixtures.decode i).Nonempty
  · simp [toFin16, EntropyStability.inflate, restrictNE, hi]
  · have hE : EntropyFixtures.decode i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
    simp [toFin16, EntropyStability.inflate, hi, hE, h0]

/-! ### Linearity of functionals and profile identities -/

lemma H4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : H4 (h₁ + h₂) = H4 h₁ + H4 h₂ := rfl
lemma H4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : H4 (c • h) = c * H4 h := rfl

lemma J4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : J4 (h₁ + h₂) = J4 h₁ + J4 h₂ := by
  simp [J4]; ring
lemma J4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : J4 (c • h) = c * J4 h := by
  simp [J4]; ring

lemma U4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : U4 (h₁ + h₂) = U4 h₁ + U4 h₂ := by
  simp [U4]; ring
lemma U4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : U4 (c • h) = c * U4 h := by
  simp [U4]; ring

lemma W4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : W4 (h₁ + h₂) = W4 h₁ + W4 h₂ := by
  simp [W4]; ring
lemma W4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : W4 (c • h) = c * W4 h := by
  simp [W4]; ring

lemma Icd4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : Icd4 (h₁ + h₂) = Icd4 h₁ + Icd4 h₂ := by
  simp [Icd4]; ring
lemma Icd4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : Icd4 (c • h) = c * Icd4 h := by
  simp [Icd4]; ring

lemma P4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : P4 (h₁ + h₂) = P4 h₁ + P4 h₂ := by
  simp [P4, cDef4, dDef4]; ring
lemma P4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : P4 (c • h) = c * P4 h := by
  simp [P4, cDef4, dDef4]; ring

lemma V4_add (h₁ h₂ : Finset (Fin 4) → ℝ) : V4 (h₁ + h₂) = V4 h₁ + V4 h₂ := by
  simp [V4, J4_add, U4_add, W4_add, Icd4_add]; ring
lemma V4_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : V4 (c • h) = c * V4 h := by
  simp [V4, J4_smul, U4_smul, W4_smul, Icd4_smul]; ring

lemma profile4_add (f₁ l₁ m₁ δ₁ v₁ f₂ l₂ m₂ δ₂ v₂ : ℝ) :
    profile4 f₁ l₁ m₁ δ₁ v₁ + profile4 f₂ l₂ m₂ δ₂ v₂ =
      profile4 (f₁ + f₂) (l₁ + l₂) (m₁ + m₂) (δ₁ + δ₂) (v₁ + v₂) := by
  funext S
  simp only [Pi.add_apply, profile4]
  generalize EntropyFixtures.code S = i
  fin_cases i <;> simp [EntropySlice.profile] <;> ring

lemma profile4_smul (c f l m δ v : ℝ) :
    c • profile4 f l m δ v = profile4 (c * f) (c * l) (c * m) (c * δ) (c * v) := by
  funext S
  simp only [Pi.smul_apply, smul_eq_mul, profile4]
  generalize EntropyFixtures.code S = i
  fin_cases i <;> simp [EntropySlice.profile] <;> ring

/-- Profile identities (eq. (3) of `main.tex`). -/
lemma profile4_identities (f l m δ v : ℝ) :
    J4 (profile4 f l m δ v) = 2 * f - 3 * δ - v ∧
    U4 (profile4 f l m δ v) = f - 2 * δ - v ∧
    W4 (profile4 f l m δ v) = f - 2 * δ - v ∧
    Icd4 (profile4 f l m δ v) = δ ∧
    P4 (profile4 f l m δ v) = 4 * δ ∧
    V4 (profile4 f l m δ v) = v := by
  rw [J4_eq, U4_eq, W4_eq, Icd4_eq, P4_eq, V4_eq, toFin16_profile4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [EntropySlice.J, EntropyStability.U, EntropyStability.W,
      EntropyStability.Icd, EntropySlice.P, EntropySlice.V, EntropySlice.profile] <;> ring

lemma hSlice_identities (x y : ℝ) :
    J4 (hSlice x y) = 1 - (3 / 4) * (x * y) - y ∧
    U4 (hSlice x y) = 1 / 2 - (1 / 2) * (x * y) - y ∧
    W4 (hSlice x y) = 1 / 2 - (1 / 2) * (x * y) - y ∧
    Icd4 (hSlice x y) = x * y / 4 ∧
    P4 (hSlice x y) = x * y ∧
    V4 (hSlice x y) = y := by
  have h := profile4_identities (1 / 2) 1 1 (x * y / 4) y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hSlice] using (by linarith [h.1] : J4 (profile4 (1/2) 1 1 (x*y/4) y) = 1 - 3/4*(x*y) - y)
  · simpa [hSlice] using (by linarith [h.2.1] : U4 (profile4 (1/2) 1 1 (x*y/4) y) = 1/2 - 1/2*(x*y) - y)
  · simpa [hSlice] using (by linarith [h.2.2.1] : W4 (profile4 (1/2) 1 1 (x*y/4) y) = 1/2 - 1/2*(x*y) - y)
  · exact h.2.2.2.1
  · simpa [hSlice] using (by linarith [h.2.2.2.2.1] : P4 (profile4 (1/2) 1 1 (x*y/4) y) = x * y)
  · exact h.2.2.2.2.2

/-! ### Shannon polymatroid properties of `InAlmostEntropicCone 4` -/

lemma isPolymatroid_of_isEntropicVector {h : Finset (Fin 4) → ℝ}
    (hh : IsEntropicVector 4 h) : IsPolymatroid 4 h := by
  obtain ⟨k, P, hP⟩ := hh
  have hmem : restrictNE h ∈ OMA.S_itp_entropy_region.entropicVectors 4 :=
    (isEntropicVector_iff_mem_entropicVectors h).mp ⟨k, P, hP⟩ |>.2
  obtain ⟨Ω, X, fΩ, fX, p, r, hp0, hp1, hH⟩ := EntropyMaskModels.actual hmem
  have hval (S : Finset (Fin 4)) : h S = EntropyMaskLaws.H p r (EntropyFixtures.code S).val := by
    have h0 : h ∅ = 0 := by rw [hP, LTSBridge.subsetEntropyVec_empty]
    have h1 := hH (EntropyFixtures.code S).val (EntropyFixtures.code S).isLt
    have h2 : EntropyCopyInduction.arrayOf (restrictNE h) (EntropyFixtures.code S).val = h S := by
      simp only [EntropyCopyInduction.arrayOf, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
      rw [← toFin16_eq_inflate h0, toFin16_code]
    exact h2.symm.trans h1
  refine ⟨by rw [hP, LTSBridge.subsetEntropyVec_empty], ?_, ?_⟩
  · -- Monotonicity: `S ⊆ T → h S ≤ h T`
    intro S T hST
    rw [hval S, hval T]
    have hmi := EntropyMaskLaws.mi_nonneg p hp0 r
      (EntropyFixtures.code T).val (EntropyFixtures.code T).val (EntropyFixtures.code S).val
    have hbit (U : Finset (Fin 4)) (i : Fin 4) :
        (EntropyFixtures.code U).val.testBit i.val = true ↔ i ∈ U := by
      have hi : i ∈ EntropyFixtures.decode (EntropyFixtures.code U) ↔ i ∈ U := by
        rw [EntropyFixtures.decode_code]
      simpa [EntropyFixtures.decode] using hi
    have hor : (EntropyFixtures.code T).val ||| (EntropyFixtures.code S).val =
        (EntropyFixtures.code T).val := by
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_or]
      by_cases hn : n < 4
      · let i : Fin 4 := ⟨n, hn⟩
        change ((EntropyFixtures.code T).val.testBit i.val || (EntropyFixtures.code S).val.testBit i.val) =
          (EntropyFixtures.code T).val.testBit i.val
        by_cases hT : i ∈ T
        · simp [(hbit T i).mpr hT]
        · have hSn : i ∉ S := fun hs => hT (hST hs)
          have ht1 : (EntropyFixtures.code T).val.testBit i.val = false :=
            Bool.eq_false_iff.mpr fun hc => hT ((hbit T i).mp hc)
          have ht2 : (EntropyFixtures.code S).val.testBit i.val = false :=
            Bool.eq_false_iff.mpr fun hc => hSn ((hbit S i).mp hc)
          simp [ht1, ht2]
      · have h4n : 4 ≤ n := by omega
        have h16 : 16 ≤ 2 ^ n := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4n)
        have hltT : (EntropyFixtures.code T).val < 2 ^ n := lt_of_lt_of_le (EntropyFixtures.code T).isLt h16
        have hltS : (EntropyFixtures.code S).val < 2 ^ n := lt_of_lt_of_le (EntropyFixtures.code S).isLt h16
        simp [Nat.testBit_lt_two_pow hltT, Nat.testBit_lt_two_pow hltS]
    unfold EntropyCopyInduction.mi at hmi
    rw [Nat.or_self, hor] at hmi
    linarith
  · -- Submodularity: `h (S ∪ T) + h (S ∩ T) ≤ h S + h T`
    intro S T
    rw [hval (S ∪ T), hval (S ∩ T), hval S, hval T]
    have hmi := EntropyMaskLaws.mi_nonneg p hp0 r
      (EntropyFixtures.code S).val (EntropyFixtures.code T).val (EntropyFixtures.code (S ∩ T)).val
    have hbit (U : Finset (Fin 4)) (i : Fin 4) :
        (EntropyFixtures.code U).val.testBit i.val = true ↔ i ∈ U := by
      have hi : i ∈ EntropyFixtures.decode (EntropyFixtures.code U) ↔ i ∈ U := by
        rw [EntropyFixtures.decode_code]
      simpa [EntropyFixtures.decode] using hi
    have hcode_or (A B : Finset (Fin 4)) :
        (EntropyFixtures.code A).val ||| (EntropyFixtures.code B).val =
          (EntropyFixtures.code (A ∪ B)).val := by
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_or]
      by_cases hn : n < 4
      · let i : Fin 4 := ⟨n, hn⟩
        change ((EntropyFixtures.code A).val.testBit i.val || (EntropyFixtures.code B).val.testBit i.val) =
          (EntropyFixtures.code (A ∪ B)).val.testBit i.val
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, hbit A i, hbit B i, hbit (A ∪ B) i, Finset.mem_union]
      · have h4n : 4 ≤ n := by omega
        have h16 : 16 ≤ 2 ^ n := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4n)
        have hlt (U : Finset (Fin 4)) : (EntropyFixtures.code U).val < 2 ^ n :=
          lt_of_lt_of_le (EntropyFixtures.code U).isLt h16
        simp [Nat.testBit_lt_two_pow (hlt A), Nat.testBit_lt_two_pow (hlt B),
          Nat.testBit_lt_two_pow (hlt (A ∪ B))]
    unfold EntropyCopyInduction.mi at hmi
    rw [hcode_or S (S ∩ T), hcode_or T (S ∩ T), hcode_or S T, hcode_or (S ∪ T) (S ∩ T)] at hmi
    have h1 : S ∪ S ∩ T = S := Finset.union_eq_left.mpr Finset.inter_subset_left
    have h2 : T ∪ S ∩ T = T := Finset.union_eq_left.mpr Finset.inter_subset_right
    have h3 : (S ∪ T) ∪ S ∩ T = S ∪ T :=
      Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
    rw [h1, h2, h3] at hmi
    linarith

lemma isPolymatroid_of_inAlmostEntropicCone {h : Finset (Fin 4) → ℝ}
    (hh : InAlmostEntropicCone 4 h) : IsPolymatroid 4 h := by
  refine ⟨inAlmostEntropicCone_empty hh, ?_, ?_⟩
  · intro S T hST
    by_contra hlt
    push Not at hlt
    have hε : 0 < (h S - h T) / 2 := by linarith
    obtain ⟨h', hh', hclose⟩ := hh ((h S - h T) / 2) hε
    have hp := (isPolymatroid_of_isEntropicVector hh').2.1 S T hST
    have h1 := (abs_lt.mp (hclose S)).2
    have h2 := (abs_lt.mp (hclose T)).1
    linarith
  · intro S T
    by_contra hlt
    push Not at hlt
    have hε : 0 < (h (S ∪ T) + h (S ∩ T) - h S - h T) / 4 := by linarith
    obtain ⟨h', hh', hclose⟩ := hh ((h (S ∪ T) + h (S ∩ T) - h S - h T) / 4) hε
    have hp := (isPolymatroid_of_isEntropicVector hh').2.2 S T
    have h1 := (abs_lt.mp (hclose (S ∪ T))).2
    have h2 := (abs_lt.mp (hclose (S ∩ T))).2
    have h3 := (abs_lt.mp (hclose S)).1
    have h4 := (abs_lt.mp (hclose T)).1
    linarith

lemma Icd4_nonneg {h : Finset (Fin 4) → ℝ} (hh : InAlmostEntropicCone 4 h) : 0 ≤ Icd4 h := by
  have hp := isPolymatroid_of_inAlmostEntropicCone hh
  have hsub := hp.2.2 {2} {3}
  have hun : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
  have hin : ({2} : Finset (Fin 4)) ∩ {3} = ∅ := by decide
  rw [hun, hin, hp.1] at hsub
  unfold Icd4; linarith

lemma J4_le_H4 {h : Finset (Fin 4) → ℝ} (hh : InAlmostEntropicCone 4 h) : J4 h ≤ H4 h := by
  have hp := isPolymatroid_of_inAlmostEntropicCone hh
  have h1 : h {1} ≤ h {0, 1} := hp.2.1 {1} {0, 1} (by decide)
  have h2 : h {0} ≤ h {0, 1, 2, 3} := hp.2.1 {0} {0, 1, 2, 3} (by decide)
  unfold J4 H4; linarith

/-! ### The six elementary binary fixtures -/

lemma profile4_empty (f l m δ v : ℝ) : profile4 f l m δ v ∅ = 0 := by
  have hc : EntropyFixtures.code ∅ = 0 := by decide
  simp [profile4, hc, EntropySlice.profile]

/-- `h(1, 0, 0, 0, 0) ∈ Γ*_4`. -/
lemma fixture_10000_mem : IsEntropicVector 4 (profile4 1 0 0 0 0) := by
  rw [isEntropicVector_iff_mem_entropicVectors]
  refine ⟨profile4_empty _ _ _ _ _, ?_⟩
  have h := EntropyFixtureMembership.fixture_mem 0
  have hwt : EntropyFixtures.wt 0 = ![1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> rfl
  rw [hwt] at h
  simpa [restrictNE_profile4] using h

/-- `h(0, 1, 0, 0, 0) ∈ Γ*_4`. -/
lemma fixture_01000_mem : IsEntropicVector 4 (profile4 0 1 0 0 0) := by
  rw [isEntropicVector_iff_mem_entropicVectors]
  refine ⟨profile4_empty _ _ _ _ _, ?_⟩
  have h := EntropyFixtureMembership.fixture_mem 1
  have hwt : EntropyFixtures.wt 1 = ![0, 1, 0, 0, 0] := by
    funext i; fin_cases i <;> rfl
  rw [hwt] at h
  simpa [restrictNE_profile4] using h

/-- `h(0, 0, 1, 0, 0) ∈ Γ*_4`. -/
lemma fixture_00100_mem : IsEntropicVector 4 (profile4 0 0 1 0 0) := by
  rw [isEntropicVector_iff_mem_entropicVectors]
  refine ⟨profile4_empty _ _ _ _ _, ?_⟩
  have h := EntropyFixtureMembership.fixture_mem 2
  have hwt : EntropyFixtures.wt 2 = ![0, 0, 1, 0, 0] := by
    funext i; fin_cases i <;> rfl
  rw [hwt] at h
  simpa [restrictNE_profile4] using h

/-- Defect fixture `h_def`: `A = C = U_1`, `B = D = 0` for a fair bit `U_1`. -/
def h_def (S : Finset (Fin 4)) : ℝ :=
  if (0 ∈ S ∨ 2 ∈ S) then 1 else 0

/-- Normalization fixture `h_norm`: `A = B = C = U_1`, `D = 0` for a fair bit `U_1`. -/
def h_norm (S : Finset (Fin 4)) : ℝ :=
  if (0 ∈ S ∨ 1 ∈ S ∨ 2 ∈ S) then 1 else 0

/-- Negative-height fixture `r_AB = h(0, 0, 1, 1, -3)`: `A = U_1, B = U_2, C = D = U_1 ⊕ U_2`. -/
def r_AB : Finset (Fin 4) → ℝ := profile4 0 0 1 1 (-3)

/-- Helper to realize a uniform binary-bit table `f : Ω → Fin 4 → Fin 2` as an entropic vector. -/
private lemma realize_uniform_fin2 {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Fin 4 → Fin 2) (h : Finset (Fin 4) → ℝ) (h0 : h ∅ = 0)
    (hcard : ∀ S : Finset (Fin 4), S.Nonempty →
      ∃ (m : ℕ), h S = (m : ℝ) ∧
        (Finset.univ.image (fun a (i : S) => f a i.1)).card = 2 ^ m ∧
        ∀ a : Ω, (Finset.univ.filter fun b => (fun i : S => f b i.1) = (fun i : S => f a i.1)).card * 2 ^ m =
          Fintype.card Ω) :
    IsEntropicVector 4 h := by
  classical
  rw [isEntropicVector_iff_mem_entropicVectors]
  refine ⟨h0, ?_⟩
  have hv := EntropyFixtureMembership.uniform_realized f
  have heq : restrictNE h = fun S : NE4 => OMA.S_itp_entropy_region.subsetEntropy (EntropyFiniteRows.mass f) S.1 := by
    funext S
    obtain ⟨m, hm, himg, hfib⟩ := hcard S.1 S.2
    let supp := Finset.univ.image (fun a (i : S.1) => f a i.1)
    let a0 : Ω := Classical.arbitrary Ω
    let F := (Finset.univ.filter fun b => (fun i : S.1 => f b i.1) = (fun i : S.1 => f a0 i.1)).card
    have hp2 : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have hF0 : 0 < F := Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hFmul : F * 2 ^ m = Fintype.card Ω := hfib a0
    have htot : Fintype.card Ω = supp.card * F := by rw [himg, mul_comm, hFmul]
    have hall : ∀ y : S.1 → Fin 2,
        (Finset.univ.filter fun b => EntropyOfficial.restr S (f b) = y).card =
          if y ∈ supp then F else 0 := by
      intro y
      by_cases hy : y ∈ supp
      · rw [if_pos hy]
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        exact Nat.eq_of_mul_eq_mul_right hp2 ((hfib a).trans hFmul.symm)
      · rw [if_neg hy]
        apply Finset.card_eq_zero.mpr
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        exact hy (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
    rw [EntropyOfficial.rows_subsetEntropy f S supp F (himg ▸ hp2) hF0 htot hall, himg]
    unfold EntropyCounts.bits restrictNE
    rw [hm, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  rwa [heq]

lemma h_def_mem : IsEntropicVector 4 h_def := by
  let f : Fin 2 → Fin 4 → Fin 2 := fun u i =>
    match i.val with | 0 | 2 => u | _ => 0
  apply realize_uniform_fin2 f h_def (by simp [h_def])
  intro S _
  refine ⟨if (0 ∈ S ∨ 2 ∈ S) then 1 else 0, by split_ifs <;> simp [h_def, *], ?_, ?_⟩
  · revert S; decide
  · revert S; decide

lemma h_norm_mem : IsEntropicVector 4 h_norm := by
  let f : Fin 2 → Fin 4 → Fin 2 := fun u i =>
    match i.val with | 0 | 1 | 2 => u | _ => 0
  apply realize_uniform_fin2 f h_norm (by simp [h_norm])
  intro S _
  refine ⟨if (0 ∈ S ∨ 1 ∈ S ∨ 2 ∈ S) then 1 else 0, by split_ifs <;> simp [h_norm, *], ?_, ?_⟩
  · revert S; decide
  · revert S; decide

lemma r_AB_mem : IsEntropicVector 4 r_AB := by
  let f : Fin 2 × Fin 2 → Fin 4 → Fin 2 := fun u i =>
    match i.val with
    | 0 => u.1
    | 1 => u.2
    | _ => u.1 + u.2
  let rank_rAB (S : Finset (Fin 4)) : ℕ :=
    match (EntropyFixtures.code S).val with
    | 0 => 0
    | 1 | 2 | 4 | 8 | 12 => 1
    | _ => 2
  apply realize_uniform_fin2 f r_AB (profile4_empty _ _ _ _ _)
  intro S _
  refine ⟨rank_rAB S, ?_, ?_, ?_⟩
  · simp only [r_AB, profile4, rank_rAB]
    generalize EntropyFixtures.code S = i
    fin_cases i <;> simp [EntropySlice.profile] <;> norm_num
  · revert S; decide
  · revert S; decide

lemma h_def_values :
    H4 h_def = 1 ∧ J4 h_def = 0 ∧ P4 h_def = 1 ∧ V4 h_def = 0 := by
  simp [H4, J4, P4, V4, U4, W4, Icd4, cDef4, dDef4, h_def]

lemma h_norm_values :
    H4 h_norm = 1 ∧ J4 h_norm = 1 ∧ P4 h_norm = 0 ∧ V4 h_norm = 0 := by
  simp [H4, J4, P4, V4, U4, W4, Icd4, cDef4, dDef4, h_norm]

lemma hSlice_zero_mem (x : ℝ) : InAlmostEntropicCone 4 (hSlice x 0) := by
  have h1 := isEntropicVector_imp_inAlmostEntropicCone fixture_10000_mem
  have h2 := isEntropicVector_imp_inAlmostEntropicCone fixture_01000_mem
  have h3 := isEntropicVector_imp_inAlmostEntropicCone fixture_00100_mem
  have hcomb := inAlmostEntropicCone_add
    (inAlmostEntropicCone_add (inAlmostEntropicCone_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) h1) h2) h3
  have heq : (1 / 2 : ℝ) • profile4 1 0 0 0 0 + profile4 0 1 0 0 0 + profile4 0 0 1 0 0 = hSlice x 0 := by
    rw [profile4_smul, profile4_add, profile4_add]
    simp [hSlice]
  rwa [heq] at hcomb

/-! ### Lemma 1: Symmetrized DFZ Theorem 10 Inequalities -/

/-- **Lemma 1 (Symmetrized DFZ Inequalities, eq. (3)-(5) of `main.tex`).**
For every `h ∈ cl(Γ*_4)` and every integer `k : ℕ`:
1. `2 * (2^k - 1) * V(h) ≤ U(h) + W(h) + ((k - 1) * 2^k + 1) * P(h)`.
2. `(2^(k+1) - 1) * V(h) ≤ J(h) + ((k - 1) * 2^k + 1) * P(h)`.
3. `P(h) = 0 → V(h) ≤ 0`.
4. On any profile `h(f, l, m, δ, v) ∈ cl(Γ*_4)`, `v ≤ 2^(-k) * f + ((k - 1)/2) * P`. -/
theorem lemma_dfz_symmetrized (h : Finset (Fin 4) → ℝ) (hh : InAlmostEntropicCone 4 h) :
    (∀ k : ℕ, 2 * ((2 : ℝ) ^ k - 1) * V4 h ≤
      U4 h + W4 h + (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * P4 h) ∧
    (∀ k : ℕ, ((2 : ℝ) ^ (k + 1) - 1) * V4 h ≤
      J4 h + (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * P4 h) ∧
    (P4 h = 0 → V4 h ≤ 0) := by
  have hsym : ∀ k : ℕ, 2 * ((2 : ℝ) ^ k - 1) * V4 h ≤
      U4 h + W4 h + (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * P4 h := by
    intro k
    by_cases hk : k = 0
    · subst hk
      -- For k = 0: 0 ≤ U4 h + W4 h (Shannon CMI nonnegativity)
      have hp := isPolymatroid_of_inAlmostEntropicCone hh
      have hU : 0 ≤ U4 h := by
        have hsub := hp.2.2 {0, 2} {1, 2}
        have hun : ({0, 2} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
        have hin : ({0, 2} : Finset (Fin 4)) ∩ {1, 2} = {2} := by decide
        rw [hun, hin] at hsub; unfold U4; linarith
      have hW : 0 ≤ W4 h := by
        have hsub := hp.2.2 {0, 3} {1, 3}
        have hun : ({0, 3} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
        have hin : ({0, 3} : Finset (Fin 4)) ∩ {1, 3} = {3} := by decide
        rw [hun, hin] at hsub; unfold W4; linarith
      norm_num
      linarith
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      rw [V4_eq, U4_eq, W4_eq, P4_eq]
      have h0 := inAlmostEntropicCone_empty hh
      rw [toFin16_eq_inflate h0]
      change EntropyStability.Symmetric k (EntropyStability.inflate (restrictNE h))
      have hmem := (inAlmostEntropicCone_iff_mem_closure h).mp hh |>.2
      have hc : Continuous EntropyStability.inflate := by
        apply continuous_pi
        intro i
        by_cases hi : (EntropyFixtures.decode i).Nonempty <;>
          simp [EntropyStability.inflate, hi] <;> fun_prop
      have hs : IsClosed {g : Fin 16 → ℝ | EntropyStability.Symmetric k g} := by
        apply isClosed_le <;>
          simp only [EntropySlice.V, EntropySlice.J, EntropySlice.P,
            EntropyStability.U, EntropyStability.W] <;> fun_prop
      have hactual : ∀ g ∈ OMA.S_itp_entropy_region.entropicVectors 4,
          EntropyStability.Symmetric k (EntropyStability.inflate g) := by
        intro g hg
        have hdir := EntropyFiniteDFZ.verified k hkpos g hg
        exact EntropyStability.symmetrize k (EntropyStability.inflate g) hdir.1 hdir.2
      exact closure_minimal
        (show OMA.S_itp_entropy_region.entropicVectors 4 ⊆
          EntropyStability.inflate ⁻¹' {g : Fin 16 → ℝ | EntropyStability.Symmetric k g} from hactual)
        (hs.preimage hc) hmem
  have hglob : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1) - 1) * V4 h ≤
      J4 h + (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * P4 h := by
    intro k
    have h1 := hsym k
    have hIcd := Icd4_nonneg hh
    have hV : V4 h = J4 h - U4 h - W4 h - Icd4 h := rfl
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    rw [hpow]
    linarith
  refine ⟨hsym, hglob, ?_⟩
  intro hP0
  by_contra hVpos
  push_neg at hVpos
  have hJ := J4 h
  -- For all k, (2^(k+1) - 1) * V4 h ≤ J4 h, contradicting unboundedness of 2^(k+1) - 1.
  obtain ⟨k, hk⟩ := exists_nat_gt (J4 h / V4 h + 1)
  have h1 := hglob k
  rw [hP0, mul_zero, add_zero] at h1
  have h2k : (k : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hcast : ((k + 1 : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hmul : (J4 h / V4 h + 1) * V4 h < ((2 : ℝ) ^ (k + 1) - 1) * V4 h :=
    mul_lt_mul_of_pos_right (lt_trans hk h2k) hVpos
  have hsimp : (J4 h / V4 h + 1) * V4 h = J4 h + V4 h := by
    field_simp [hVpos.ne']
  linarith

/-- Profile specialization of Lemma 1 (eq. (5) of `main.tex`). -/
theorem lemma_dfz_profile {f l m δ v : ℝ}
    (hh : InAlmostEntropicCone 4 (profile4 f l m δ v)) (k : ℕ) :
    v ≤ (2 : ℝ) ^ (-(k : ℤ)) * f + (((k : ℝ) - 1) / 2) * (4 * δ) := by
  have h1 := (lemma_dfz_symmetrized _ hh).1 k
  have hid := profile4_identities f l m δ v
  rw [hid.2.1, hid.2.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2] at h1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have h2k : (2 : ℝ) ^ (k + 1) * v ≤ 2 * f + ((k : ℝ) - 1) * (2 : ℝ) ^ k * (4 * δ) := by
    rw [pow_succ']
    linarith
  have hdiv : v ≤ (2 * f + ((k : ℝ) - 1) * (2 : ℝ) ^ k * (4 * δ)) / (2 : ℝ) ^ (k + 1) :=
    (le_div_iff₀ hpos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  rw [zpow_neg, zpow_natCast, pow_succ]
  have h2k0 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k0]

/-! ### Basic properties of `F_stab` and `FJ_stab` -/

lemma F_stab_nonempty {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ( { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
      InAlmostEntropicCone 4 h ∧ H4 h = 1 ∧ P4 h = ε ∧ V4 h = v } ).Nonempty := by
  refine ⟨0, ε • h_def + (1 - ε) • h_norm, ?_, ?_, ?_, ?_⟩
  · exact inAlmostEntropicCone_convex hε0 hε1
      (isEntropicVector_imp_inAlmostEntropicCone h_def_mem)
      (isEntropicVector_imp_inAlmostEntropicCone h_norm_mem)
  · rw [H4_add, H4_smul, H4_smul, h_def_values.1, h_norm_values.1]; ring
  · rw [P4_add, P4_smul, P4_smul, h_def_values.2.2.1, h_norm_values.2.2.1]; ring
  · rw [V4_add, V4_smul, V4_smul, h_def_values.2.2.2, h_norm_values.2.2.2]; ring

lemma FJ_stab_nonempty {ε : ℝ} (hε0 : 0 ≤ ε) :
    ( { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
      InAlmostEntropicCone 4 h ∧ J4 h = 1 ∧ P4 h = ε ∧ V4 h = v } ).Nonempty := by
  refine ⟨0, h_norm + ε • h_def, ?_, ?_, ?_, ?_⟩
  · exact inAlmostEntropicCone_add
      (isEntropicVector_imp_inAlmostEntropicCone h_norm_mem)
      (inAlmostEntropicCone_smul hε0 (isEntropicVector_imp_inAlmostEntropicCone h_def_mem))
  · rw [J4_add, J4_smul, h_norm_values.2.1, h_def_values.2.1]; ring
  · rw [P4_add, P4_smul, h_norm_values.2.2.1, h_def_values.2.2.1]; ring
  · rw [V4_add, V4_smul, h_norm_values.2.2.2, h_def_values.2.2.2]; ring

lemma FJ_stab_bddAbove (ε : ℝ) :
    BddAbove { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
      InAlmostEntropicCone 4 h ∧ J4 h = 1 ∧ P4 h = ε ∧ V4 h = v } := by
  refine ⟨1, ?_⟩
  rintro v ⟨h, hh, hJ, _, rfl⟩
  have h0 := (lemma_dfz_symmetrized h hh).2.1 0
  norm_num at h0
  linarith

lemma F_stab_le_FJ_stab {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    F_stab ε ≤ FJ_stab ε := by
  apply csSup_le (F_stab_nonempty hε0 hε1)
  rintro v ⟨h, hh, hH, hP, rfl⟩
  have hJle : J4 h ≤ 1 := by linarith [J4_le_H4 hh]
  let h' := h + (1 - J4 h) • h_norm
  have hh' : InAlmostEntropicCone 4 h' :=
    inAlmostEntropicCone_add hh
      (inAlmostEntropicCone_smul (sub_nonneg.mpr hJle)
        (isEntropicVector_imp_inAlmostEntropicCone h_norm_mem))
  have hJ' : J4 h' = 1 := by
    simp only [h', J4_add, J4_smul, h_norm_values.2.1]; ring
  have hP' : P4 h' = ε := by
    simp only [h', P4_add, P4_smul, h_norm_values.2.2.1, hP]; ring
  have hV' : V4 h' = V4 h := by
    simp only [h', V4_add, V4_smul, h_norm_values.2.2.2]; ring
  exact le_csSup (FJ_stab_bddAbove ε) ⟨h', hh', hJ', hP', hV'⟩

lemma F_stab_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : 0 ≤ F_stab ε := by
  have hbdd : BddAbove { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
      InAlmostEntropicCone 4 h ∧ H4 h = 1 ∧ P4 h = ε ∧ V4 h = v } := by
    refine ⟨1, ?_⟩
    rintro v ⟨h, hh, hH, _, rfl⟩
    have h0 := (lemma_dfz_symmetrized h hh).2.1 0
    norm_num at h0
    linarith [J4_le_H4 hh]
  obtain ⟨h, hh, hH, hP, hV⟩ := (F_stab_nonempty hε0 hε1).some_mem
  have h0mem : (0 : ℝ) ∈ { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
      InAlmostEntropicCone 4 h ∧ H4 h = 1 ∧ P4 h = ε ∧ V4 h = v } := by
    refine ⟨ε • h_def + (1 - ε) • h_norm, ?_, ?_, ?_, ?_⟩
    · exact inAlmostEntropicCone_convex hε0 hε1
        (isEntropicVector_imp_inAlmostEntropicCone h_def_mem)
        (isEntropicVector_imp_inAlmostEntropicCone h_norm_mem)
    · rw [H4_add, H4_smul, H4_smul, h_def_values.1, h_norm_values.1]; ring
    · rw [P4_add, P4_smul, P4_smul, h_def_values.2.2.1, h_norm_values.2.2.1]; ring
    · rw [V4_add, V4_smul, V4_smul, h_def_values.2.2.2, h_norm_values.2.2.2]; ring
  exact le_csSup hbdd h0mem

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
