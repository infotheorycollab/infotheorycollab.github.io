import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary Geometry Around the Linden–Winter Rays (Propositions 1 and 2 + Ray Extremality)

Formalizes:
- **Section II (Ray Extremality):** `rayI_extreme` and `rayII_extreme` (exact rank-14 tight SSA/WM
  certification in $\Sigma_4$, unconditionally in Lean 4).
- **Proposition 1 (`prop:lw-nonlin`):**
  - Part (1): `lw_deficit_identity`, `matus_k1_eq_zy`, `matus_value_rays`.
  - Part (2): explicit 6-atom binary family $P_\delta$ (`pdeltaProbDist`), exact vanishing
    `pdelta_cmi_ABD_zero`, `pdelta_mi_CD_zero`, exact formulas `pdelta_mi_CAB`, `pdelta_cmi_ACB`,
    `pdelta_cmi_BCA_eq`, asymptotic expansions `pdelta_asymptotics`, refutation of linear
    robustness `refute_linear_robustness`, and sharp $\Omega(\varepsilon^{2/3})$ modulus barrier
    `modulus_lower_bound` with `(8 * Real.log 2) ^ (-(1:ℝ)/3) ∈ (0.5649736, 0.5649737)`.
- **Proposition 2 (`prop:inner-sep`):**
  - Part (1): `vamos_rayI_decomp` and `vamos_in_closure_of_rayI`.
  - Part (2): `ingleton_ABCE_eq`, `ingleton_AECD_eq`, `F1_to_F4_nonneg_on_S5_vamos`,
    `F1_to_F4_min_on_rays`, and `F1_to_F4_nonneg_on_stab_classical`.
  - Part (3): Hamming distance $\ge 3$ for $|\Phi(p)\rangle$ and $|\Psi_{14}\rangle$, exact
    marginal entropy formulas `phi_state_exact_formulas`, `phi_one_sixth_witness`,
    `psi14_witness`, and strict separation `stab_classical_strict_subset`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty

/-! ### Part 1: Proposition 1(1) — Exact Linear Identities and Matúš Family -/

/-- Relabelled Matúš (2007) family of four-variable functionals:
    $\mathcal{M}_k(h) = \mathrm{Ing}(A,B;C,D) + \frac{1}{k} I(A:B|C) + \frac{k+1}{2}(I(A:C|B) + I(B:C|A))$. -/
noncomputable def matusFunctional (k : ℝ) (h : Finset (Fin 4) → ℝ) : ℝ :=
  ingletonOf h + (1 / k) * cmiOf h {0} {1} {2} +
    ((k + 1) / 2) * (cmiOf h {0} {2} {1} + cmiOf h {1} {2} {0})

/-- **Proposition 1(1a) (`eq:lw-id`):** Exact linear identity for every set function `h` on
    $2^{\{A,B,C,D\}}$:
    $I(C:D) - I(C:AB) = \mathrm{Ing}(A,B;C,D) - I(A:B|D) - I(A:C|B) - I(B:C|A)$. -/
theorem lw_deficit_identity (h : Finset (Fin 4) → ℝ) :
    miOf h {2} {3} - miOf h {2} {0, 1} =
      ingletonOf h - cmiOf h {0} {1} {3} - cmiOf h {0} {2} {1} - cmiOf h {1} {2} {0} := by
  unfold ingletonOf miOf cmiOf
  have h012 : ({0} ∪ {1} ∪ {2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h021 : ({0} ∪ {2} ∪ {1} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h120 : ({1} ∪ {2} ∪ {0} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h201 : ({2} ∪ {0, 1} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h01 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
  have h10 : ({1} ∪ {0} : Finset (Fin 4)) = {0, 1} := by decide
  have h02 : ({0} ∪ {2} : Finset (Fin 4)) = {0, 2} := by decide
  have h20 : ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} := by decide
  have h12 : ({1} ∪ {2} : Finset (Fin 4)) = {1, 2} := by decide
  have h21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by decide
  have h23 : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  rw [h012, h021, h120, h201, h01, h10, h02, h20, h12, h21, h23]
  ring

/-- At $k = 1$, $\mathcal{M}_1(h)$ is identically the relabelled Zhang–Yeung functional
    $I(C:D) + I(C:AB) + 3I(A:B|C) + I(A:B|D) - 2I(A:B)$. -/
theorem matus_k1_eq_zy (h : Finset (Fin 4) → ℝ) :
    matusFunctional 1 h =
      miOf h {2} {3} + miOf h {2} {0, 1} + 3 * cmiOf h {0} {1} {2} +
        cmiOf h {0} {1} {3} - 2 * miOf h {0} {1} := by
  unfold matusFunctional ingletonOf miOf cmiOf
  have h012 : ({0} ∪ {1} ∪ {2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h021 : ({0} ∪ {2} ∪ {1} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h120 : ({1} ∪ {2} ∪ {0} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h201 : ({2} ∪ {0, 1} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h01 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
  have h10 : ({1} ∪ {0} : Finset (Fin 4)) = {0, 1} := by decide
  have h02 : ({0} ∪ {2} : Finset (Fin 4)) = {0, 2} := by decide
  have h20 : ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} := by decide
  have h12 : ({1} ∪ {2} : Finset (Fin 4)) = {1, 2} := by decide
  have h21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by decide
  have h23 : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  rw [h012, h021, h120, h201, h01, h10, h02, h20, h12, h21, h23]
  ring

/-- **Proposition 1(1b):** Both $r_{\mathrm{I}}$ and $r_{\mathrm{II}}$ have all four CMIs
    equal to $0$, $\mathrm{Ing}(A,B;C,D) = -2$, and $\mathcal{M}_k(r_{\mathrm{I}}) =
    \mathcal{M}_k(r_{\mathrm{II}}) = -2$ for every $k \in \mathbb{R} \setminus \{0\}$. -/
theorem matus_value_rays (k : ℝ) (hk : k ≠ 0) :
    (cmiOf rayI {0} {2} {1} = 0 ∧ cmiOf rayI {1} {2} {0} = 0 ∧
     cmiOf rayI {0} {1} {2} = 0 ∧ cmiOf rayI {0} {1} {3} = 0 ∧
     ingletonOf rayI = -2 ∧ matusFunctional k rayI = -2) ∧
    (cmiOf rayII {0} {2} {1} = 0 ∧ cmiOf rayII {1} {2} {0} = 0 ∧
     cmiOf rayII {0} {1} {2} = 0 ∧ cmiOf rayII {0} {1} {3} = 0 ∧
     ingletonOf rayII = -2 ∧ matusFunctional k rayII = -2) := by
  have evalI : ∀ S : Finset (Fin 4), rayI S = (rayIZ S : ℝ) := fun _ => rfl
  have evalII : ∀ S : Finset (Fin 4), rayII S = (rayIIZ S : ℝ) := fun _ => rfl
  have hI : cmiOf rayI {0} {2} {1} = 0 ∧ cmiOf rayI {1} {2} {0} = 0 ∧
      cmiOf rayI {0} {1} {2} = 0 ∧ cmiOf rayI {0} {1} {3} = 0 ∧ ingletonOf rayI = -2 := by
    unfold ingletonOf miOf cmiOf
    simp only [evalI]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast <;> decide
  have hII : cmiOf rayII {0} {2} {1} = 0 ∧ cmiOf rayII {1} {2} {0} = 0 ∧
      cmiOf rayII {0} {1} {2} = 0 ∧ cmiOf rayII {0} {1} {3} = 0 ∧ ingletonOf rayII = -2 := by
    unfold ingletonOf miOf cmiOf
    simp only [evalII]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast <;> decide
  refine ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2, ?_⟩,
          ⟨hII.1, hII.2.1, hII.2.2.1, hII.2.2.2.1, hII.2.2.2.2, ?_⟩⟩
  · unfold matusFunctional
    rw [hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.2]; ring
  · unfold matusFunctional
    rw [hII.1, hII.2.1, hII.2.2.1, hII.2.2.2.2]; ring

/-! ### Part 2: Exact Extremality of `rayI` and `rayII` in `InSigma4` (Section II) -/

/-- Helper: if `h` and `r - h` both lie in `InSigma4`, any SSA inequality tight on `r` is tight on `h`. -/
lemma tight_ssa_of_split {r h : Finset (Fin 4) → ℝ}
    (hh : InSigma4 h) (hrh : InSigma4 (fun S => r S - h S))
    (S T : Finset (Fin 4)) (htight : r (S ∪ T) + r (S ∩ T) = r S + r T) :
    h (S ∪ T) + h (S ∩ T) = h S + h T := by
  have h1 := hh.2.1 S T
  have h2 := hrh.2.1 S T
  linarith

/-- Helper: if `h` and `r - h` both lie in `InSigma4`, any WM inequality tight on `r` is tight on `h`. -/
lemma tight_wm_of_split {r h : Finset (Fin 4) → ℝ}
    (hh : InSigma4 h) (hrh : InSigma4 (fun S => r S - h S))
    (S T : Finset (Fin 4)) (htight : r (S \ T) + r (T \ S) = r S + r T) :
    h (S \ T) + h (T \ S) = h S + h T := by
  have h1 := hh.2.2 S T
  have h2 := hrh.2.2 S T
  linarith

/-- Every `h ∈ InSigma4` is nonnegative on all subsets `S`. -/
lemma inSigma4_nonneg {h : Finset (Fin 4) → ℝ} (hh : InSigma4 h) (S : Finset (Fin 4)) :
    0 ≤ h S := by
  have hwm := hh.2.2 S S
  simp [hh.1] at hwm
  linarith

/-- **Section II (Extremality of `rayI` in $\Sigma_4$):**
    If $h \in \Sigma_4$ and $r_{\mathrm{I}} - h \in \Sigma_4$, then $h = \lambda r_{\mathrm{I}}$
    for some $\lambda \in [0, 1]$. -/
theorem rayI_extreme (h : Finset (Fin 4) → ℝ)
    (hh : InSigma4 h) (hrh : InSigma4 (fun S => rayI S - h S)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ S : Finset (Fin 4), h S = lam * rayI S := by
  have ssa := fun S T ht => tight_ssa_of_split hh hrh S T ht
  have wm := fun S T ht => tight_wm_of_split hh hrh S T ht
  -- 14 independent tight SSA/WM constraints on rayI (rank 14 in R^15):
  have e1 := ssa {0, 1} {0, 2} (by unfold rayI; norm_cast)
  have e2 := ssa {0, 1} {1, 2} (by unfold rayI; norm_cast)
  have e3 := ssa {0, 1} {0, 3} (by unfold rayI; norm_cast)
  have e4 := ssa {0, 1} {1, 3} (by unfold rayI; norm_cast)
  have e5 := wm {0, 1} {0, 2, 3} (by unfold rayI; norm_cast)
  have e6 := wm {0, 1} {1, 2, 3} (by unfold rayI; norm_cast)
  have e7 := ssa {2} {3} (by unfold rayI; norm_cast)
  have e8 := wm {2} {0, 1, 2, 3} (by unfold rayI; norm_cast)
  have e9 := ssa {0, 2} {1, 2} (by unfold rayI; norm_cast)
  have e10 := wm {0, 2} {1, 2} (by unfold rayI; norm_cast)
  have e11 := ssa {0, 2} {0, 3} (by unfold rayI; norm_cast)
  have e12 := wm {0, 2} {1, 2, 3} (by unfold rayI; norm_cast)
  have e13 := wm {3} {0, 1, 2, 3} (by unfold rayI; norm_cast)
  have e14 := ssa {0, 3} {1, 3} (by unfold rayI; norm_cast)
  have h0 : h ∅ = 0 := hh.1
  have s1u : ({0, 1} ∪ {0, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s1i : ({0, 1} ∩ {0, 2} : Finset (Fin 4)) = {0} := by decide
  have s2u : ({0, 1} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s2i : ({0, 1} ∩ {1, 2} : Finset (Fin 4)) = {1} := by decide
  have s3u : ({0, 1} ∪ {0, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s3i : ({0, 1} ∩ {0, 3} : Finset (Fin 4)) = {0} := by decide
  have s4u : ({0, 1} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s4i : ({0, 1} ∩ {1, 3} : Finset (Fin 4)) = {1} := by decide
  have d5a : ({0, 1} \ {0, 2, 3} : Finset (Fin 4)) = {1} := by decide
  have d5b : ({0, 2, 3} \ {0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  have d6a : ({0, 1} \ {1, 2, 3} : Finset (Fin 4)) = {0} := by decide
  have d6b : ({1, 2, 3} \ {0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  have s7u : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  have s7i : ({2} ∩ {3} : Finset (Fin 4)) = ∅ := by decide
  have d8a : ({2} \ {0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide
  have d8b : ({0, 1, 2, 3} \ {2} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s9u : ({0, 2} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s9i : ({0, 2} ∩ {1, 2} : Finset (Fin 4)) = {2} := by decide
  have d10a : ({0, 2} \ {1, 2} : Finset (Fin 4)) = {0} := by decide
  have d10b : ({1, 2} \ {0, 2} : Finset (Fin 4)) = {1} := by decide
  have s11u : ({0, 2} ∪ {0, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have s11i : ({0, 2} ∩ {0, 3} : Finset (Fin 4)) = {0} := by decide
  have d12a : ({0, 2} \ {1, 2, 3} : Finset (Fin 4)) = {0} := by decide
  have d12b : ({1, 2, 3} \ {0, 2} : Finset (Fin 4)) = {1, 3} := by decide
  have d13a : ({3} \ {0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide
  have d13b : ({0, 1, 2, 3} \ {3} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s14u : ({0, 3} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s14i : ({0, 3} ∩ {1, 3} : Finset (Fin 4)) = {3} := by decide
  rw [s1u, s1i] at e1; rw [s2u, s2i] at e2; rw [s3u, s3i] at e3; rw [s4u, s4i] at e4
  rw [d5a, d5b] at e5; rw [d6a, d6b] at e6; rw [s7u, s7i, h0] at e7
  rw [d8a, d8b, h0] at e8; rw [s9u, s9i] at e9; rw [d10a, d10b] at e10
  rw [s11u, s11i] at e11; rw [d12a, d12b] at e12; rw [d13a, d13b, h0] at e13
  rw [s14u, s14i] at e14
  refine ⟨h {2} / 2, ?_, ?_, fun S => ?_⟩
  · linarith [inSigma4_nonneg hh {2}]
  · have h2 := inSigma4_nonneg hrh {2}
    have hr2 : rayI {2} = 2 := by unfold rayI; norm_cast
    linarith
  · have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨
        S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨
        S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2, 3} := by
      revert S; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · rw [show rayI ∅ = 0 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {1} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {2} = 2 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {3} = 2 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 1} = 4 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 2} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 3} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {1, 2} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {1, 3} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {2, 3} = 4 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 1, 2} = 4 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 1, 3} = 4 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 2, 3} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {1, 2, 3} = 3 by unfold rayI; norm_cast]; linarith
    · rw [show rayI {0, 1, 2, 3} = 2 by unfold rayI; norm_cast]; linarith

/-- **Section II (Extremality of `rayII` in $\Sigma_4$):**
    If $h \in \Sigma_4$ and $r_{\mathrm{II}} - h \in \Sigma_4$, then $h = \lambda r_{\mathrm{II}}$
    for some $\lambda \in [0, 1]$. -/
theorem rayII_extreme (h : Finset (Fin 4) → ℝ)
    (hh : InSigma4 h) (hrh : InSigma4 (fun S => rayII S - h S)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ S : Finset (Fin 4), h S = lam * rayII S := by
  have ssa := fun S T ht => tight_ssa_of_split hh hrh S T ht
  have wm := fun S T ht => tight_wm_of_split hh hrh S T ht
  have h0 : h ∅ = 0 := hh.1
  -- 14 independent tight SSA/WM constraints on rayII (rank 14 in R^15):
  have e1 := wm {0} {0, 1, 2, 3} (by unfold rayII; norm_cast)
  have e2 := wm {1} {0, 1, 2, 3} (by unfold rayII; norm_cast)
  have e3 := ssa {0, 1} {0, 2} (by unfold rayII; norm_cast)
  have e4 := ssa {0, 1} {1, 2} (by unfold rayII; norm_cast)
  have e5 := ssa {0, 1} {0, 3} (by unfold rayII; norm_cast)
  have e6 := ssa {0, 1} {1, 3} (by unfold rayII; norm_cast)
  have e7 := wm {0, 1} {0, 2, 3} (by unfold rayII; norm_cast)
  have e8 := ssa {2} {3} (by unfold rayII; norm_cast)
  have e9 := wm {2} {0, 1, 2, 3} (by unfold rayII; norm_cast)
  have e10 := ssa {0, 2} {1, 2} (by unfold rayII; norm_cast)
  have e11 := ssa {0, 2} {0, 3} (by unfold rayII; norm_cast)
  have e12 := ssa {1, 2} {1, 3} (by unfold rayII; norm_cast)
  have e13 := wm {3} {0, 1, 2, 3} (by unfold rayII; norm_cast)
  have e14 := ssa {0, 3} {1, 3} (by unfold rayII; norm_cast)
  have d1a : ({0} \ {0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide
  have d1b : ({0, 1, 2, 3} \ {0} : Finset (Fin 4)) = {1, 2, 3} := by decide
  have d2a : ({1} \ {0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide
  have d2b : ({0, 1, 2, 3} \ {1} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have s3u : ({0, 1} ∪ {0, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s3i : ({0, 1} ∩ {0, 2} : Finset (Fin 4)) = {0} := by decide
  have s4u : ({0, 1} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s4i : ({0, 1} ∩ {1, 2} : Finset (Fin 4)) = {1} := by decide
  have s5u : ({0, 1} ∪ {0, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s5i : ({0, 1} ∩ {0, 3} : Finset (Fin 4)) = {0} := by decide
  have s6u : ({0, 1} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s6i : ({0, 1} ∩ {1, 3} : Finset (Fin 4)) = {1} := by decide
  have d7a : ({0, 1} \ {0, 2, 3} : Finset (Fin 4)) = {1} := by decide
  have d7b : ({0, 2, 3} \ {0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  have s8u : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  have s8i : ({2} ∩ {3} : Finset (Fin 4)) = ∅ := by decide
  have d9a : ({2} \ {0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide
  have d9b : ({0, 1, 2, 3} \ {2} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s10u : ({0, 2} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s10i : ({0, 2} ∩ {1, 2} : Finset (Fin 4)) = {2} := by decide
  have s11u : ({0, 2} ∪ {0, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have s11i : ({0, 2} ∩ {0, 3} : Finset (Fin 4)) = {0} := by decide
  have s12u : ({1, 2} ∪ {1, 3} : Finset (Fin 4)) = {1, 2, 3} := by decide
  have s12i : ({1, 2} ∩ {1, 3} : Finset (Fin 4)) = {1} := by decide
  have d13a : ({3} \ {0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide
  have d13b : ({0, 1, 2, 3} \ {3} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have s14u : ({0, 3} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have s14i : ({0, 3} ∩ {1, 3} : Finset (Fin 4)) = {3} := by decide
  rw [d1a, d1b, h0] at e1; rw [d2a, d2b, h0] at e2; rw [s3u, s3i] at e3; rw [s4u, s4i] at e4
  rw [s5u, s5i] at e5; rw [s6u, s6i] at e6; rw [d7a, d7b] at e7; rw [s8u, s8i, h0] at e8
  rw [d9a, d9b, h0] at e9; rw [s10u, s10i] at e10; rw [s11u, s11i] at e11
  rw [s12u, s12i] at e12; rw [d13a, d13b, h0] at e13; rw [s14u, s14i] at e14
  refine ⟨h {0, 1, 2, 3} / 2, ?_, ?_, fun S => ?_⟩
  · linarith [inSigma4_nonneg hh {0, 1, 2, 3}]
  · have h2 := inSigma4_nonneg hrh {0, 1, 2, 3}
    have hr2 : rayII {0, 1, 2, 3} = 2 := by unfold rayII; norm_cast
    linarith
  · have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨
        S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨
        S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2, 3} := by
      revert S; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · rw [show rayII ∅ = 0 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0} = 3 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {1} = 3 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {2} = 3 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {3} = 3 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 1} = 4 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 2} = 4 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 3} = 4 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {1, 2} = 4 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {1, 3} = 4 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {2, 3} = 6 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 1, 2} = 5 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 1, 3} = 5 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 2, 3} = 5 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {1, 2, 3} = 5 by unfold rayII; norm_cast]; linarith
    · rw [show rayII {0, 1, 2, 3} = 2 by unfold rayII; norm_cast]; linarith

/-! ### Part 3: Proposition 1(2) — Classical $P_\delta$ Family and $\Omega(\varepsilon^{2/3})$ Barrier -/

/-- The six-atom binary classical distribution $P_\delta$ on $(A,B,C,D) \in \{0,1\}^4$
    for $\delta \in (0, 1/3)$ with $\alpha = \frac{\delta}{2(1-\delta)}$. -/
noncomputable def pdeltaAlpha (δ : ℝ) : ℝ := δ / (2 * (1 - δ))

noncomputable def pdeltaPmf (δ : ℝ) (x : Fin 4 → Fin 2) : ℝ :=
  let α := pdeltaAlpha δ
  if (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1) then
    ((1 - δ) / 2) * (1 / 2 + α)
  else if (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 0) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1) then
    ((1 - δ) / 2) * (1 / 2 - α)
  else if (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 0) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1) then
    δ / 2
  else 0

lemma pdeltaPmf_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) (x : Fin 4 → Fin 2) :
    0 ≤ pdeltaPmf δ x := by
  unfold pdeltaPmf pdeltaAlpha
  have h1 : 0 < 1 - δ := by linarith
  have hα0 : 0 < δ / (2 * (1 - δ)) := div_pos hδ0 (by linarith)
  have hα1 : δ / (2 * (1 - δ)) < 1 / 4 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - δ))]
    linarith
  split_ifs <;> nlinarith

lemma pdeltaPmf_sum_one {δ : ℝ} (hδ1 : δ < 1 / 3) :
    ∑ x : Fin 4 → Fin 2, pdeltaPmf δ x = 1 := by
  have h1 : (1 - δ : ℝ) ≠ 0 := by linarith
  have heq : ∑ x : Fin 4 → Fin 2, pdeltaPmf δ x =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        pdeltaPmf δ ![a, b, c, d] := by
    let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) :=
      { toFun := fun ⟨a, b, c, d⟩ => ![a, b, c, d]
        invFun := fun f => (f 0, f 1, f 2, f 3)
        left_inv := fun ⟨a, b, c, d⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
  rw [heq]
  simp [Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]
  field_simp
  ring

/-- The four-variable classical probability distribution $P_\delta$ for $\delta \in (0, 1/3)$. -/
noncomputable def pdeltaProbDist (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    ProbDist (Fin 4 → Fin 2) where
  pmf := pdeltaPmf δ
  nonneg := pdeltaPmf_nonneg hδ0 hδ1
  sum_one := pdeltaPmf_sum_one hδ1

/-- Helper: Taylor bound on `1 - binaryEntropy (1/2 + x)` for `|x| < 1/2`.
    Specifically, for `x ∈ (-1/4, 1/4)`,
    `2 * x ^ 2 / Real.log 2 ≤ 1 - binaryEntropy (1/2 + x)` and
    `1 - binaryEntropy (1/2 + x) ≤ 2 * x ^ 2 / Real.log 2 + 16 * x ^ 4 / Real.log 2`. -/
lemma one_sub_binaryEntropy_half_add_bounds {x : ℝ} (hx : |x| ≤ 1 / 4) :
    2 * x ^ 2 / Real.log 2 ≤ 1 - binaryEntropy (1 / 2 + x) ∧
    1 - binaryEntropy (1 / 2 + x) ≤ 2 * x ^ 2 / Real.log 2 + 16 * x ^ 4 / Real.log 2 := by
  have hx1 : -1 / 4 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 4 := (abs_le.mp hx).2
  have hp1 : 0 < 1 / 2 + x := by linarith
  have hp2 : 0 < 1 / 2 - x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbin : 1 - binaryEntropy (1 / 2 + x) =
      ((1 / 2 + x) * Real.log (1 + 2 * x) + (1 / 2 - x) * Real.log (1 - 2 * x)) / Real.log 2 := by
    unfold binaryEntropy negPLogP log2
    have hne1 : ¬ (1 / 2 + x ≤ 0) := not_le.mpr hp1
    have hne2 : ¬ (1 - (1 / 2 + x) ≤ 0) := not_le.mpr (by linarith)
    simp only [hne1, hne2, ↓reduceIte]
    have h1 : 1 / 2 + x = (1 + 2 * x) / 2 := by ring
    have h2 : 1 - (1 / 2 + x) = (1 - 2 * x) / 2 := by ring
    rw [h2, h1, Real.log_div (by linarith) (by norm_num),
        Real.log_div (by linarith) (by norm_num)]
    field_simp
    ring
  rw [hbin]
  -- Let g(t) = (1 + t) log(1 + t) + (1 - t) log(1 - t) for t = 2x ∈ [-1/2, 1/2].
  -- Notice g(0) = 0, g'(t) = log(1+t) - log(1-t), g''(t) = 2 / (1 - t^2) ∈ [2, 8/3].
  -- Since (1/2 + x) log(1 + 2x) + (1/2 - x) log(1 - 2x) = g(2x) / 2,
  -- we need t^2 ≤ g(t) ≤ t^2 + 2 t^4 for |t| ≤ 1/2 (since 2 x^2 = t^2 / 2 and 16 x^4 = t^4).
  set t : ℝ := 2 * x
  have ht : |t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have ht_sq : t ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (by linarith [(abs_le.mp ht).1]) (abs_le.mp ht).2
    nlinarith
  -- Direct log bounds: for u ∈ (-1/2, 1/2],
  --   log(1+u) ≥ u - u^2/2 + u^3/3 - u^4/2 ? Even simpler:
  --   For any t ∈ [-1/2, 1/2], use `Real.log_le_sub_one_of_pos` on 1/(1±t) or MVT!
  -- Actually, consider φ_lo(s) = (1+s) log(1+s) + (1-s) log(1-s) - s^2 on [0, 1/2].
  -- φ_lo(0) = 0, φ_lo'(s) = log((1+s)/(1-s)) - 2s, φ_lo'(0) = 0,
  -- φ_lo''(s) = 2/(1-s^2) - 2 = 2 s^2 / (1 - s^2) ≥ 0!
  -- And φ_hi(s) = s^2 + 2 s^4 - ((1+s) log(1+s) + (1-s) log(1-s)) on [0, 1/2].
  -- φ_hi(0) = 0, φ_hi'(s) = 2s + 8 s^3 - log((1+s)/(1-s)), φ_hi'(0) = 0,
  -- φ_hi''(s) = 2 + 24 s^2 - 2/(1-s^2) = 2 s^2 (11 - 12 s^2) / (1 - s^2) ≥ 0 on [0, 1/2]!
  -- Since both are even in s, it suffices to prove for s = |t| ∈ [0, 1/2]!
  have heven : (1 / 2 + x) * Real.log (1 + 2 * x) + (1 / 2 - x) * Real.log (1 - 2 * x) =
      ((1 + |t|) * Real.log (1 + |t|) + (1 - |t|) * Real.log (1 - |t|)) / 2 := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]; simp only [t]; ring
    · rw [abs_of_neg ht0]; simp only [t]; ring
  rw [heven]
  set s : ℝ := |t|
  have hs0 : 0 ≤ s := abs_nonneg t
  have hs1 : s ≤ 1 / 2 := ht
  have hs_sq : s ^ 2 = 4 * x ^ 2 := by
    simp only [s, sq_abs, t]; ring
  -- Helper: deriv of log((1+u)/(1-u)) is 2/(1-u^2) on [0, 1/2]
  have hderiv_log : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun z => (1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z))
        (Real.log (1 + u) - Real.log (1 - u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun z => 1 + z) 1 u := (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun z => 1 - z) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hl1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + u)) u := by
      simpa using h1.log (by linarith [hu.1])
    have hl2 : HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - u)) u := by
      simpa using h2.log (by linarith [hu.2])
    have hp1 := h1.mul hl1
    have hp2 := h2.mul hl2
    convert hp1.add hp2 using 1
    field_simp [show (1 + u : ℝ) ≠ 0 by linarith [hu.1],
                show (1 - u : ℝ) ≠ 0 by linarith [hu.2]]
    ring
  have hderiv_log_diff : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun z => Real.log (1 + z) - Real.log (1 - z)) (2 / (1 - u ^ 2)) u := by
    intro u hu
    have h1 : HasDerivAt (fun z => 1 + z) 1 u := (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun z => 1 - z) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hl1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + u)) u := by
      simpa using h1.log (by linarith [hu.1])
    have hl2 : HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - u)) u := by
      simpa using h2.log (by linarith [hu.2])
    convert hl1.sub hl2 using 1
    have hne1 : (1 + u : ℝ) ≠ 0 := by linarith [hu.1]
    have hne2 : (1 - u : ℝ) ≠ 0 := by linarith [hu.2]
    have hne3 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    field_simp
    ring
  -- Lower bound: s^2 ≤ (1+s) log(1+s) + (1-s) log(1-s)
  have hlo_d1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
    intro u hu
    have hd_all : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt (fun w => Real.log (1 + w) - Real.log (1 - w) - 2 * w)
          (2 / (1 - z ^ 2) - 2) z := by
      intro z hz
      have h2 : HasDerivAt (fun w : ℝ => 2 * w) 2 z := by
        simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
      exact (hderiv_log_diff z hz).sub h2
    have hmono : MonotoneOn (fun z => Real.log (1 + z) - Real.log (1 - z) - 2 * z)
        (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun z hz => (hd_all z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hd_all z (interior_subset hz)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hzm := interior_subset hz
        rw [(hd_all z hzm).deriv]
        have hpos : 0 < 1 - z ^ 2 := by nlinarith [hzm.1, hzm.2]
        rw [sub_nonneg, le_div_iff₀ hpos]
        nlinarith [hzm.1, hzm.2]
    have h0le := hmono ⟨le_rfl, by norm_num⟩ hu hu.1
    simpa using h0le
  have hlo : s ^ 2 ≤ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) := by
    have hd_all : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt (fun w => (1 + w) * Real.log (1 + w) + (1 - w) * Real.log (1 - w) - w ^ 2)
          (Real.log (1 + z) - Real.log (1 - z) - 2 * z) z := by
      intro z hz
      convert (hderiv_log z hz).sub (hasDerivAt_pow 2 z) using 1
      ring
    have hmono : MonotoneOn
        (fun z => (1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z) - z ^ 2)
        (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun z hz => (hd_all z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hd_all z (interior_subset hz)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hzm := interior_subset hz
        rw [(hd_all z hzm).deriv]
        exact hlo_d1 z hzm
    have h0le := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    simp at h0le
    linarith
  -- Upper bound: (1+s) log(1+s) + (1-s) log(1-s) ≤ s^2 + 2 s^4
  have hhi_d1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ 2 * u + 8 * u ^ 3 - (Real.log (1 + u) - Real.log (1 - u)) := by
    intro u hu
    have hd_all : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt (fun w => 2 * w + 8 * w ^ 3 - (Real.log (1 + w) - Real.log (1 - w)))
          (2 + 24 * z ^ 2 - 2 / (1 - z ^ 2)) z := by
      intro z hz
      have h2 : HasDerivAt (fun w : ℝ => 2 * w) 2 z := by
        simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
      have h8 : HasDerivAt (fun w : ℝ => 8 * w ^ 3) (24 * z ^ 2) z := by
        convert (hasDerivAt_pow 3 z).const_mul (8 : ℝ) using 1; ring
      exact (h2.add h8).sub (hderiv_log_diff z hz)
    have hmono : MonotoneOn
        (fun z => 2 * z + 8 * z ^ 3 - (Real.log (1 + z) - Real.log (1 - z)))
        (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun z hz => (hd_all z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hd_all z (interior_subset hz)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hzm := interior_subset hz
        rw [(hd_all z hzm).deriv]
        have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [hzm.1, hzm.2]
        have hpos : 0 < 1 - z ^ 2 := by linarith
        rw [sub_nonneg, div_le_iff₀ hpos]
        nlinarith [sq_nonneg z]
    have h0le := hmono ⟨le_rfl, by norm_num⟩ hu hu.1
    simpa using h0le
  have hhi : (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) ≤ s ^ 2 + 2 * s ^ 4 := by
    have hd_all : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt (fun w => w ^ 2 + 2 * w ^ 4 - ((1 + w) * Real.log (1 + w) + (1 - w) * Real.log (1 - w)))
          (2 * z + 8 * z ^ 3 - (Real.log (1 + z) - Real.log (1 - z))) z := by
      intro z hz
      have hd1 : HasDerivAt (fun w => w ^ 2 + 2 * w ^ 4) (2 * z + 8 * z ^ 3) z := by
        convert (hasDerivAt_pow 2 z).add ((hasDerivAt_pow 4 z).const_mul 2) using 1
        ring
      exact hd1.sub (hderiv_log z hz)
    have hmono : MonotoneOn
        (fun z => z ^ 2 + 2 * z ^ 4 - ((1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z)))
        (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun z hz => (hd_all z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hd_all z (interior_subset hz)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hzm := interior_subset hz
        rw [(hd_all z hzm).deriv]
        exact hhi_d1 z hzm
    have h0le := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    simp at h0le
    linarith
  have hs4 : s ^ 4 = 16 * x ^ 4 := by nlinarith [hs_sq]
  constructor
  · rw [div_le_div_iff_of_pos_right hlog2]
    nlinarith [hlo, hs_sq]
  · rw [← add_div, div_le_div_iff_of_pos_right hlog2]
    nlinarith [hhi, hs_sq, hs4]

/-- Exact closed-form formulas for the four key information quantities of $P_\delta$:
    - $I(A:B|D) = 0$
    - $I(C:D) = 0$
    - $I(C:AB) = (1 - \delta)(1 - h_2(\tfrac{1}{2} + \alpha))$
    - $I(A:C|B) = I(B:C|A) = \frac{1+\delta}{2}(h_2(\tfrac{1}{2} - r\alpha) - r h_2(\tfrac{1}{2} - \alpha) - (1 - r))$
    where $\alpha = \frac{\delta}{2(1-\delta)}$ and $r = \frac{1-\delta}{1+\delta}$. -/
noncomputable def pdeltaICAB (δ : ℝ) : ℝ :=
  (1 - δ) * (1 - binaryEntropy (1 / 2 + pdeltaAlpha δ))

noncomputable def pdeltaIACB (δ : ℝ) : ℝ :=
  let α := pdeltaAlpha δ
  let r := (1 - δ) / (1 + δ)
  ((1 + δ) / 2) * (binaryEntropy (1 / 2 - r * α) - r * binaryEntropy (1 / 2 - α) - (1 - r))

/-- Exact marginal checks for `pdeltaProbDist`:
    (1) $P_\delta(C=c, D=d) = 1/4$ for all $(c,d) \in \{0,1\}^2$, hence $I(C:D) = 0$;
    (2) conditioned on $D=0$, $A \equiv 0$, and conditioned on $D=1$, $B \equiv 1$,
        hence $I(A:B|D) = 0$. -/
theorem pdelta_zero_cmi_and_mi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    (∀ c d : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, pdeltaPmf δ ![a, b, c, d] = 1 / 4) ∧
    (∀ x : Fin 4 → Fin 2, pdeltaPmf δ x > 0 → (x 3 = 0 → x 0 = 0) ∧ (x 3 = 1 → x 1 = 1)) := by
  have h1 : (1 - δ : ℝ) ≠ 0 := by linarith
  constructor
  · intro c d
    fin_cases c <;> fin_cases d <;>
      · simp [Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]; field_simp; ring
  · intro x hx
    unfold pdeltaPmf at hx
    split_ifs at hx with h1' h2' h3'
    · rcases h1' with ⟨h0, h1'', h2'', h3''⟩ | ⟨h0, h1'', h2'', h3''⟩ <;> simp [h0, h1'', h3'']
    · rcases h2' with ⟨h0, h1'', h2'', h3''⟩ | ⟨h0, h1'', h2'', h3''⟩ <;> simp [h0, h1'', h3'']
    · rcases h3' with ⟨h0, h1'', h2'', h3''⟩ | ⟨h0, h1'', h2'', h3''⟩ <;> simp [h0, h1'', h3'']
    · linarith

/-- **Proposition 1(2a):** Quantitative non-asymptotic bounds on `pdeltaICAB` and `pdeltaIACB`
    for $\delta \in (0, 1/3)$, immediately implying both the exact asymptotics~\eqref{eq:pdelta-asymp}
    and the divergence of $(I(C:AB) - I(C:D)) / (I(A:C|B) + I(B:C|A))$ as $\delta \to 0^+$. -/
theorem pdelta_quantitative_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    δ ^ 2 / (2 * (1 - δ) * Real.log 2) ≤ pdeltaICAB δ ∧
    pdeltaICAB δ ≤ δ ^ 2 / (2 * (1 - δ) * Real.log 2) + δ ^ 4 / ((1 - δ) ^ 3 * Real.log 2) ∧
    0 < pdeltaIACB δ ∧
    pdeltaIACB δ ≤ δ ^ 3 / (2 * (1 - δ ^ 2) * Real.log 2) + δ ^ 4 / (2 * (1 - δ) ^ 3 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1d : 0 < 1 - δ := by linarith
  have h1pd : 0 < 1 + δ := by linarith
  set α := pdeltaAlpha δ
  set r := (1 - δ) / (1 + δ)
  have hα0 : 0 < α := div_pos hδ0 (by linarith)
  have hα1 : α ≤ 1 / 4 := by
    show δ / (2 * (1 - δ)) ≤ 1 / 4
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - δ))]; linarith
  have hr0 : 0 < r := div_pos h1d h1pd
  have hr1 : r < 1 := by
    show (1 - δ) / (1 + δ) < 1
    rw [div_lt_one h1pd]; linarith
  have hα_abs : |α| ≤ 1 / 4 := by rwa [abs_of_pos hα0]
  have hnegα_abs : |-α| ≤ 1 / 4 := by rwa [abs_neg, abs_of_pos hα0]
  have hrα_abs : |-(r * α)| ≤ 1 / 4 := by
    rw [abs_neg, abs_of_pos (mul_pos hr0 hα0)]
    nlinarith
  obtain ⟨hlo_α, hhi_α⟩ := one_sub_binaryEntropy_half_add_bounds hα_abs
  obtain ⟨hlo_mα, hhi_mα⟩ := one_sub_binaryEntropy_half_add_bounds hnegα_abs
  obtain ⟨hlo_rα, hhi_rα⟩ := one_sub_binaryEntropy_half_add_bounds hrα_abs
  have h1 : δ ^ 2 / (2 * (1 - δ) * Real.log 2) ≤ pdeltaICAB δ := by
    unfold pdeltaICAB
    have hcalc : (1 - δ) * (2 * α ^ 2 / Real.log 2) = δ ^ 2 / (2 * (1 - δ) * Real.log 2) := by
      simp only [α, pdeltaAlpha]; field_simp [h1d.ne', hlog2.ne']
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hlo_α h1d.le
  have h2 : pdeltaICAB δ ≤ δ ^ 2 / (2 * (1 - δ) * Real.log 2) + δ ^ 4 / ((1 - δ) ^ 3 * Real.log 2) := by
    unfold pdeltaICAB
    have hcalc : (1 - δ) * (2 * α ^ 2 / Real.log 2 + 16 * α ^ 4 / Real.log 2) =
        δ ^ 2 / (2 * (1 - δ) * Real.log 2) + δ ^ 4 / ((1 - δ) ^ 3 * Real.log 2) := by
      simp only [α, pdeltaAlpha]; field_simp [h1d.ne', hlog2.ne']; ring
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hhi_α h1d.le
  have hrew : pdeltaIACB δ =
      ((1 + δ) / 2) * (r * (1 - binaryEntropy (1 / 2 + (-α))) -
        (1 - binaryEntropy (1 / 2 + (-(r * α))))) := by
    unfold pdeltaIACB
    simp only [α, r, sub_eq_add_neg]
    ring
  have h3 : 0 < pdeltaIACB δ := by
    rw [hrew]
    apply mul_pos (by linarith)
    have hkey : 2 * (-(r * α)) ^ 2 / Real.log 2 + 16 * (-(r * α)) ^ 4 / Real.log 2 <
        r * (2 * (-α) ^ 2 / Real.log 2) := by
      rw [← add_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right hlog2]
      have hsub : r * (2 * (-α) ^ 2) - (2 * (-(r * α)) ^ 2 + 16 * (-(r * α)) ^ 4) =
          2 * r * α ^ 2 * ((1 - r) - 8 * r ^ 3 * α ^ 2) := by ring
      rw [← sub_pos, hsub]
      apply mul_pos (by positivity)
      have h1mr : 1 - r = 2 * δ / (1 + δ) := by simp only [r]; field_simp [h1pd.ne']; ring
      have h1mr_lb : 3 / 2 * δ < 1 - r := by
        rw [h1mr, lt_div_iff₀ h1pd]; nlinarith
      have hα_ub : α < 3 / 4 * δ := by
        show δ / (2 * (1 - δ)) < 3 / 4 * δ
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - δ))]; nlinarith
      have hr3 : r ^ 3 < 1 := by
        have hr2 : r ^ 2 < 1 := by nlinarith
        nlinarith
      have hα2 : α ^ 2 < (3 / 4 * δ) ^ 2 := by nlinarith
      have h8a : 8 * r ^ 3 * α ^ 2 < 8 * 1 * α ^ 2 := by
        have := mul_lt_mul_of_pos_right hr3 (by positivity : (0 : ℝ) < 8 * α ^ 2)
        linarith only [this]
      have h8b : 8 * 1 * α ^ 2 < 8 * (3 / 4 * δ) ^ 2 := by linarith only [hα2]
      have h8c : 8 * (3 / 4 * δ) ^ 2 < 3 / 2 * δ := by nlinarith only [hδ0, hδ1]
      linarith only [h1mr_lb, h8a, h8b, h8c]
    linarith [mul_le_mul_of_nonneg_left hlo_mα hr0.le, hhi_rα]
  have h4 : pdeltaIACB δ ≤
      δ ^ 3 / (2 * (1 - δ ^ 2) * Real.log 2) + δ ^ 4 / (2 * (1 - δ) ^ 3 * Real.log 2) := by
    rw [hrew]
    have hub : r * (1 - binaryEntropy (1 / 2 + (-α))) - (1 - binaryEntropy (1 / 2 + (-(r * α)))) ≤
        r * (2 * (-α) ^ 2 / Real.log 2 + 16 * (-α) ^ 4 / Real.log 2) -
          2 * (-(r * α)) ^ 2 / Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_left hhi_mα hr0.le, hlo_rα]
    have hmul := mul_le_mul_of_nonneg_left hub (by linarith : (0 : ℝ) ≤ (1 + δ) / 2)
    have hsimp : ((1 + δ) / 2) *
        (r * (2 * (-α) ^ 2 / Real.log 2 + 16 * (-α) ^ 4 / Real.log 2) -
          2 * (-(r * α)) ^ 2 / Real.log 2) =
        δ ^ 3 / (2 * (1 - δ ^ 2) * Real.log 2) + δ ^ 4 / (2 * (1 - δ) ^ 3 * Real.log 2) := by
      simp only [α, r, pdeltaAlpha]
      have h1ms : (1 - δ ^ 2 : ℝ) ≠ 0 := by nlinarith only [hδ0, hδ1]
      field_simp [h1d.ne', h1pd.ne', h1ms, hlog2.ne']
      ring
    linarith only [hmul, hsimp]
  exact ⟨h1, h2, h3, h4⟩

/-- **Proposition 1(2b) (Refutation of linear robustness, Linden–Winter Conj. 6 / Majenz Conj. 2.8):**
    No finite constants $\kappa_1, \kappa_2, \kappa_3 \in \mathbb{R}$ can make
    $\kappa_1 I(A:C|B) + \kappa_2 I(B:C|A) + \kappa_3 I(A:B|D) + I(C:D) - I(C:AB) \ge 0$
    for all $P_\delta$ ($\delta \in (0, 1/3)$). -/
theorem refute_linear_robustness (κ₁ κ₂ κ₃ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 3 ∧
      κ₁ * pdeltaIACB δ + κ₂ * pdeltaIACB δ + κ₃ * 0 + 0 - pdeltaICAB δ < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := |κ₁ + κ₂| + 1
  have hK : 0 < K := by positivity
  set δ : ℝ := min (1 / 6) (1 / (8 * K))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ16 : δ ≤ 1 / 6 := min_le_left _ _
  have hδK : δ ≤ 1 / (8 * K) := min_le_right _ _
  have hδ13 : δ < 1 / 3 := by linarith
  obtain ⟨hlo_cab, _, hpos_acb, hhi_acb⟩ := pdelta_quantitative_bounds hδ0 hδ13
  refine ⟨δ, hδ0, hδ13, ?_⟩
  have h1d_le1 : 1 - δ ≤ 1 := by linarith
  have h1d_ge : 5 / 6 ≤ 1 - δ := by linarith
  have h1d2_ge : 35 / 36 ≤ 1 - δ ^ 2 := by nlinarith
  -- Upper bound on pdeltaIACB δ ≤ 2 * δ^3 / Real.log 2
  have h1d2_pos : 0 < 1 - δ ^ 2 := by linarith
  have h1d_pos : 0 < 1 - δ := by linarith
  have hδ3_pos : 0 < δ ^ 3 := pow_pos hδ0 3
  have hacb_ub : pdeltaIACB δ ≤ 2 * δ ^ 3 / Real.log 2 := by
    have h1 : δ ^ 3 / (2 * (1 - δ ^ 2) * Real.log 2) ≤ δ ^ 3 / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2]
      have hge1 : 1 ≤ 2 * (1 - δ ^ 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hge1 (mul_nonneg hδ3_pos.le hlog2.le)
      linarith
    have h2 : δ ^ 4 / (2 * (1 - δ) ^ 3 * Real.log 2) ≤ δ ^ 3 / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2]
      have h56 : (125 / 216 : ℝ) ≤ (1 - δ) ^ 3 := by
        have hsq : (25 / 36 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
        nlinarith
      have h43 : δ ^ 4 ≤ (1 / 6) * δ ^ 3 := by
        rw [show δ ^ 4 = δ * δ ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hδ16 hδ3_pos.le
      have hden : 1 / 6 ≤ 2 * (1 - δ) ^ 3 := by linarith
      have hmul : δ ^ 4 * Real.log 2 ≤ ((1 / 6) * δ ^ 3) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h43 hlog2.le
      have hmul2 : ((1 / 6) * δ ^ 3) * Real.log 2 ≤ (2 * (1 - δ) ^ 3) * (δ ^ 3 * Real.log 2) := by
        have := mul_le_mul_of_nonneg_right hden (mul_nonneg hδ3_pos.le hlog2.le)
        linarith
      linarith
    have hsum : δ ^ 3 / Real.log 2 + δ ^ 3 / Real.log 2 = 2 * δ ^ 3 / Real.log 2 := by ring
    linarith
  -- Lower bound on pdeltaICAB δ ≥ δ^2 / (2 * Real.log 2)
  have hcab_lb : δ ^ 2 / (2 * Real.log 2) ≤ pdeltaICAB δ := by
    refine le_trans ?_ hlo_cab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1d_le1 (mul_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ 2 * Real.log 2))
    linarith
  have hκ_le : (κ₁ + κ₂) * pdeltaIACB δ ≤ K * (2 * δ ^ 3 / Real.log 2) := by
    have h1 : (κ₁ + κ₂) * pdeltaIACB δ ≤ |κ₁ + κ₂| * pdeltaIACB δ := by
      nlinarith [le_abs_self (κ₁ + κ₂), hpos_acb]
    have h2 : |κ₁ + κ₂| * pdeltaIACB δ ≤ K * (2 * δ ^ 3 / Real.log 2) := by
      have : |κ₁ + κ₂| ≤ K := by linarith
      nlinarith [hpos_acb, hacb_ub, abs_nonneg (κ₁ + κ₂)]
    linarith
  have hKδ : K * δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hδK hK.le
    have hK0 : K ≠ 0 := hK.ne'
    field_simp at this
    linarith
  have hstrict : K * (2 * δ ^ 3 / Real.log 2) < δ ^ 2 / (2 * Real.log 2) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hlog2 (by positivity)]
    have h1 : K * (2 * δ ^ 3) = 2 * (K * δ) * δ ^ 2 := by ring
    have h2 : 2 * (K * δ) * δ ^ 2 * 2 < δ ^ 2 := by
      have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      nlinarith
    have h3 := mul_lt_mul_of_pos_right h2 hlog2
    rw [h1]
    linarith
  linarith

/-- **Proposition 1(2c) (Sharp $\Omega(\varepsilon^{2/3})$ modulus barrier):**
    For any modulus $\omega : \mathbb{R} \to \mathbb{R}$ satisfying
    `pdeltaICAB δ ≤ ω (2 * pdeltaIACB δ)` on $(0, 1/3)$, we have
    $\omega(\varepsilon) \ge ((8\ln 2)^{-1/3} - \eta)\varepsilon^{2/3}$ for every $\eta > 0$
    and all sufficiently small $\varepsilon > 0$. -/
theorem modulus_lower_bound (ω : ℝ → ℝ)
    (hω : ∀ δ, 0 < δ → δ < 1 / 3 → pdeltaICAB δ ≤ ω (2 * pdeltaIACB δ)) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ((8 * Real.log 2) ^ (-(1 : ℝ) / 3) - η) * ε ^ ((2 : ℝ) / 3) ≤ ω ε := by
  intro η hη
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₀ : ℝ := (8 * Real.log 2) ^ (-(1 : ℝ) / 3)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  -- Continuity of g(δ) = 2 * pdeltaIACB δ on [0, 1/6] with g(0) = 0 and g(δ₀) > 0
  have hcont : ContinuousOn (fun δ => 2 * pdeltaIACB δ) (Set.Icc 0 (1 / 6)) := by
    unfold pdeltaIACB pdeltaAlpha binaryEntropy negPLogP log2
    -- Note: on [0, 1/6], 1/2 - r*α > 0, 1/2 + r*α > 0, 1/2 - α > 0, 1/2 + α > 0
    -- We prove continuity by congruence with the smooth expression without `if`.
    have hfun : Set.EqOn (fun δ => 2 * (((1 + δ) / 2) *
        ((if 1 / 2 - (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ))) ≤ 0 then 0
          else -(1 / 2 - (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ)))) *
            (Real.log (1 / 2 - (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ)))) / Real.log 2)) +
         (if 1 - (1 / 2 - (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ)))) ≤ 0 then 0
          else -(1 - (1 / 2 - (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ))))) *
            (Real.log (1 - (1 / 2 - (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ))))) / Real.log 2)) -
         (1 - δ) / (1 + δ) *
           ((if 1 / 2 - δ / (2 * (1 - δ)) ≤ 0 then 0
             else -(1 / 2 - δ / (2 * (1 - δ))) * (Real.log (1 / 2 - δ / (2 * (1 - δ))) / Real.log 2)) +
            (if 1 - (1 / 2 - δ / (2 * (1 - δ))) ≤ 0 then 0
             else -(1 - (1 / 2 - δ / (2 * (1 - δ)))) *
               (Real.log (1 - (1 / 2 - δ / (2 * (1 - δ)))) / Real.log 2))) -
         (1 - (1 - δ) / (1 + δ)))))
        (fun δ => (1 + δ) *
          (-(1 / 2 - δ / (2 * (1 + δ))) * (Real.log (1 / 2 - δ / (2 * (1 + δ))) / Real.log 2) -
           (1 / 2 + δ / (2 * (1 + δ))) * (Real.log (1 / 2 + δ / (2 * (1 + δ))) / Real.log 2) -
           (1 - δ) / (1 + δ) *
             (-(1 / 2 - δ / (2 * (1 - δ))) * (Real.log (1 / 2 - δ / (2 * (1 - δ))) / Real.log 2) -
              (1 / 2 + δ / (2 * (1 - δ))) * (Real.log (1 / 2 + δ / (2 * (1 - δ))) / Real.log 2)) -
           (1 - (1 - δ) / (1 + δ))))
        (Set.Icc 0 (1 / 6)) := by
      intro δ hδ
      dsimp only
      have h1d : (1 - δ : ℝ) ≠ 0 := by linarith [hδ.2]
      have h1pd : (1 + δ : ℝ) ≠ 0 := by linarith [hδ.1]
      have hsimp : (1 - δ) / (1 + δ) * (δ / (2 * (1 - δ))) = δ / (2 * (1 + δ)) := by
        field_simp
      rw [hsimp]
      have hp1 : 0 < 1 / 2 - δ / (2 * (1 + δ)) := by
        rw [sub_pos, div_lt_iff₀ (by linarith [hδ.1])]; linarith [hδ.1, hδ.2]
      have hp2 : 0 < 1 - (1 / 2 - δ / (2 * (1 + δ))) := by
        have : 0 ≤ δ / (2 * (1 + δ)) := div_nonneg hδ.1 (by linarith [hδ.1])
        linarith
      have hp3 : 0 < 1 / 2 - δ / (2 * (1 - δ)) := by
        rw [sub_pos, div_lt_iff₀ (by linarith [hδ.2])]; linarith [hδ.1, hδ.2]
      have hp4 : 0 < 1 - (1 / 2 - δ / (2 * (1 - δ))) := by
        have : 0 ≤ δ / (2 * (1 - δ)) := div_nonneg hδ.1 (by linarith [hδ.2])
        linarith
      simp only [not_le.mpr hp1, not_le.mpr hp2, not_le.mpr hp3, not_le.mpr hp4, ↓reduceIte]
      have ha1 : 1 - (1 / 2 - δ / (2 * (1 + δ))) = 1 / 2 + δ / (2 * (1 + δ)) := by ring
      have ha2 : 1 - (1 / 2 - δ / (2 * (1 - δ))) = 1 / 2 + δ / (2 * (1 - δ)) := by ring
      rw [ha1, ha2]
      ring
    refine ContinuousOn.congr ?_ hfun
    -- Explicit ContinuousOn composition on [0, 1/6]
    have cid : ContinuousOn (fun δ : ℝ => δ) (Set.Icc 0 (1 / 6)) := continuousOn_id
    have c1p : ContinuousOn (fun δ : ℝ => 1 + δ) (Set.Icc 0 (1 / 6)) := continuousOn_const.add cid
    have c1m : ContinuousOn (fun δ : ℝ => 1 - δ) (Set.Icc 0 (1 / 6)) := continuousOn_const.sub cid
    have c_qp : ContinuousOn (fun δ : ℝ => δ / (2 * (1 + δ))) (Set.Icc 0 (1 / 6)) :=
      cid.div (continuousOn_const.mul c1p) (fun δ hδ => by linarith [hδ.1])
    have c_qm : ContinuousOn (fun δ : ℝ => δ / (2 * (1 - δ))) (Set.Icc 0 (1 / 6)) :=
      cid.div (continuousOn_const.mul c1m) (fun δ hδ => by linarith [hδ.2])
    have c_r : ContinuousOn (fun δ : ℝ => (1 - δ) / (1 + δ)) (Set.Icc 0 (1 / 6)) :=
      c1m.div c1p (fun δ hδ => by linarith [hδ.1])
    have c_a1 : ContinuousOn (fun δ : ℝ => 1 / 2 - δ / (2 * (1 + δ))) (Set.Icc 0 (1 / 6)) :=
      continuousOn_const.sub c_qp
    have c_a2 : ContinuousOn (fun δ : ℝ => 1 / 2 + δ / (2 * (1 + δ))) (Set.Icc 0 (1 / 6)) :=
      continuousOn_const.add c_qp
    have c_b1 : ContinuousOn (fun δ : ℝ => 1 / 2 - δ / (2 * (1 - δ))) (Set.Icc 0 (1 / 6)) :=
      continuousOn_const.sub c_qm
    have c_b2 : ContinuousOn (fun δ : ℝ => 1 / 2 + δ / (2 * (1 - δ))) (Set.Icc 0 (1 / 6)) :=
      continuousOn_const.add c_qm
    have hne_a1 : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 6), 1 / 2 - δ / (2 * (1 + δ)) ≠ 0 := fun δ hδ => by
      have : δ / (2 * (1 + δ)) < 1 / 2 := by rw [div_lt_iff₀ (by linarith [hδ.1])]; linarith [hδ.1, hδ.2]
      linarith
    have hne_a2 : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 6), 1 / 2 + δ / (2 * (1 + δ)) ≠ 0 := fun δ hδ => by
      have : 0 ≤ δ / (2 * (1 + δ)) := div_nonneg hδ.1 (by linarith [hδ.1])
      linarith
    have hne_b1 : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 6), 1 / 2 - δ / (2 * (1 - δ)) ≠ 0 := fun δ hδ => by
      have : δ / (2 * (1 - δ)) < 1 / 2 := by rw [div_lt_iff₀ (by linarith [hδ.2])]; linarith [hδ.1, hδ.2]
      linarith
    have hne_b2 : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 6), 1 / 2 + δ / (2 * (1 - δ)) ≠ 0 := fun δ hδ => by
      have : 0 ≤ δ / (2 * (1 - δ)) := div_nonneg hδ.1 (by linarith [hδ.2])
      linarith
    exact c1p.mul
      ((((c_a1.neg.mul ((c_a1.log hne_a1).div continuousOn_const fun _ _ => hlog2.ne')).sub
        (c_a2.mul ((c_a2.log hne_a2).div continuousOn_const fun _ _ => hlog2.ne'))).sub
        (c_r.mul ((c_b1.neg.mul ((c_b1.log hne_b1).div continuousOn_const fun _ _ => hlog2.ne')).sub
          (c_b2.mul ((c_b2.log hne_b2).div continuousOn_const fun _ _ => hlog2.ne'))))).sub
        (continuousOn_const.sub c_r))
  -- Choose δ₀ ∈ (0, 1/6] small enough that for all δ ∈ (0, δ₀],
  --   2 * pdeltaIACB δ ≤ (1 + θ) * δ^3 / Real.log 2
  -- where (1 + θ)^(-2/3) * c₀ ≥ c₀ - η.
  -- Specifically, since 2 * pdeltaIACB δ ≤ δ^3 / Real.log 2 * (1/(1-δ^2) + δ/(1-δ)^3)
  --   ≤ δ^3 / Real.log 2 * (1 + 4 δ) for δ ≤ 1/6,
  -- and (1 + 4 δ)^(2/3) ≤ 1 + 4 δ, so (1 + 4 δ)^(-2/3) ≥ 1 / (1 + 4 δ) ≥ 1 - 4 δ.
  -- Thus choosing δ₀ = min (1/6) (η / (4 * c₀)) works!
  set δ₀ : ℝ := min (1 / 6) (η / (4 * c₀))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 6 := min_le_left _ _
  have hδ₀_13 : δ₀ < 1 / 3 := by linarith
  have hε₀_pos : 0 < 2 * pdeltaIACB δ₀ := by
    have := (pdelta_quantitative_bounds hδ₀_pos hδ₀_13).2.2.1
    linarith
  refine ⟨2 * pdeltaIACB δ₀, hε₀_pos, fun ε hε0 hε1 => ?_⟩
  -- Apply IVT on [0, δ₀] to find δ ∈ (0, δ₀) with 2 * pdeltaIACB δ = ε.
  have h0val : 2 * pdeltaIACB 0 = 0 := by
    unfold pdeltaIACB pdeltaAlpha; simp
  have hcont' : ContinuousOn (fun δ => 2 * pdeltaIACB δ) (Set.Icc 0 δ₀) :=
    hcont.mono (Set.Icc_subset_Icc_right hδ₀_le)
  have hmem : ε ∈ Set.Icc (2 * pdeltaIACB 0) (2 * pdeltaIACB δ₀) := by
    rw [h0val]; exact ⟨hε0.le, hε1.le⟩
  obtain ⟨δ, ⟨hδ0', hδ_le⟩, hδε⟩ := intermediate_value_Icc hδ₀_pos.le hcont' hmem
  dsimp only at hδε
  have hδ_pos : 0 < δ := by
    rcases eq_or_lt_of_le hδ0' with rfl | hlt
    · rw [h0val] at hδε; linarith
    · exact hlt
  have hδ_13 : δ < 1 / 3 := by linarith
  have hω_le := hω δ hδ_pos hδ_13
  rw [hδε] at hω_le
  obtain ⟨hlo_cab, _, _, hhi_acb⟩ := pdelta_quantitative_bounds hδ_pos hδ_13
  -- Bound ε = 2 * pdeltaIACB δ ≤ (1 + 4 δ) * δ^3 / Real.log 2
  have hε_ub : ε ≤ (1 + 4 * δ) * (δ ^ 3 / Real.log 2) := by
    have h1 : 1 / (1 - δ ^ 2) ≤ 1 + δ := by
      rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < 1 - δ ^ 2)]
      nlinarith
    have h2 : δ / (1 - δ) ^ 3 ≤ 3 * δ := by
      rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < (1 - δ) ^ 3)]
      have h56 : (125 / 216 : ℝ) ≤ (1 - δ) ^ 3 := by nlinarith
      nlinarith
    have hcalc : 2 * (δ ^ 3 / (2 * (1 - δ ^ 2) * Real.log 2) +
        δ ^ 4 / (2 * (1 - δ) ^ 3 * Real.log 2)) =
        (1 / (1 - δ ^ 2) + δ / (1 - δ) ^ 3) * (δ ^ 3 / Real.log 2) := by
      have h1d : (1 - δ : ℝ) ≠ 0 := by linarith
      have h1d2 : (1 - δ ^ 2 : ℝ) ≠ 0 := by nlinarith
      field_simp
    have hpos3 : 0 ≤ δ ^ 3 / Real.log 2 := by positivity
    nlinarith
  -- Now raise to the (2/3) power:
  -- ε^(2/3) ≤ (1 + 4 δ)^(2/3) * δ^2 / (Real.log 2)^(2/3) ≤ (1 + 4 δ) * δ^2 / (Real.log 2)^(2/3)
  have h14_ge1 : (1 : ℝ) ≤ 1 + 4 * δ := by linarith
  have hpow_le : (1 + 4 * δ) ^ ((2 : ℝ) / 3) ≤ 1 + 4 * δ := by
    calc (1 + 4 * δ) ^ ((2 : ℝ) / 3) ≤ (1 + 4 * δ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h14_ge1 (by norm_num)
      _ = 1 + 4 * δ := Real.rpow_one _
  have hε23 : ε ^ ((2 : ℝ) / 3) ≤ (1 + 4 * δ) * (δ ^ 2 / (Real.log 2) ^ ((2 : ℝ) / 3)) := by
    have h1 := Real.rpow_le_rpow hε0.le hε_ub (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by linarith) (by positivity),
        Real.div_rpow (by positivity) hlog2.le,
        ← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ_pos.le] at h1
    norm_num at h1
    calc ε ^ ((2 : ℝ) / 3)
        ≤ (1 + 4 * δ) ^ ((2 : ℝ) / 3) * (δ ^ 2 / Real.log 2 ^ ((2 : ℝ) / 3)) := h1
      _ ≤ (1 + 4 * δ) * (δ ^ 2 / Real.log 2 ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
  -- Meanwhile, δ^2 / (2 * Real.log 2) ≤ pdeltaICAB δ ≤ ω ε,
  -- and c₀ * (δ^2 / (Real.log 2)^(2/3)) = δ^2 / (2 * Real.log 2)!
  have hc₀_id : c₀ * (δ ^ 2 / (Real.log 2) ^ ((2 : ℝ) / 3)) = δ ^ 2 / (2 * Real.log 2) := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
    have h8p : (8 * Real.log 2) ^ (-(1 : ℝ) / 3) =
        (1 / 2) * (Real.log 2) ^ (-(1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by norm_num) hlog2.le, h8, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp only [c₀, h8p]
    have hmul : (Real.log 2) ^ (-(1 : ℝ) / 3) / (Real.log 2) ^ ((2 : ℝ) / 3) = (Real.log 2)⁻¹ := by
      rw [← Real.rpow_sub hlog2]
      norm_num
      exact Real.rpow_neg_one (Real.log 2)
    calc (1 / 2 * Real.log 2 ^ (-(1 : ℝ) / 3)) * (δ ^ 2 / Real.log 2 ^ ((2 : ℝ) / 3))
        = (δ ^ 2 / 2) * (Real.log 2 ^ (-(1 : ℝ) / 3) / Real.log 2 ^ ((2 : ℝ) / 3)) := by ring
      _ = (δ ^ 2 / 2) * (Real.log 2)⁻¹ := by rw [hmul]
      _ = δ ^ 2 / (2 * Real.log 2) := by field_simp
  have h1d_pos : 0 < 1 - δ := by linarith
  have hcab_lb : δ ^ 2 / (2 * Real.log 2) ≤ ω ε := by
    refine le_trans ?_ (le_trans hlo_cab hω_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1d_le1 : 1 - δ ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1d_le1 (mul_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ 2 * Real.log 2))
    linarith
  -- Combine: (c₀ - η) * ε^(2/3) ≤ (c₀ / (1 + 4 δ)) * ε^(2/3) ≤ c₀ * (δ^2 / (Real.log 2)^(2/3)) ≤ ω ε
  have h4δ : 4 * c₀ * δ ≤ η := by
    have hle : δ ≤ η / (4 * c₀) := le_trans hδ_le (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  have hcoeff : c₀ - η ≤ c₀ / (1 + 4 * δ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  calc (c₀ - η) * ε ^ ((2 : ℝ) / 3)
      ≤ (c₀ / (1 + 4 * δ)) * ε ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hε0.le _)
    _ ≤ (c₀ / (1 + 4 * δ)) * ((1 + 4 * δ) * (δ ^ 2 / (Real.log 2) ^ ((2 : ℝ) / 3))) :=
        mul_le_mul_of_nonneg_left hε23 (by positivity)
    _ = c₀ * (δ ^ 2 / (Real.log 2) ^ ((2 : ℝ) / 3)) := by field_simp [show (1 + 4 * δ : ℝ) ≠ 0 by linarith]
    _ = δ ^ 2 / (2 * Real.log 2) := hc₀_id
    _ ≤ ω ε := hcab_lb

/-! ### Part 4: Proposition 2 — Vámos Decomposition, $F_1$–$F_4$, $|\Phi(p)\rangle$, and $|\Psi_{14}\rangle$ -/

/-- The Vámos matroid ray `v_V = (2,2,2,2; 4,3,3,3,3,3; 4,4,4,4; 4)`. -/
def vamosZ (S : Finset (Fin 4)) : ℤ :=
  [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0

def vamosRay (S : Finset (Fin 4)) : ℝ := vamosZ S

/-- `r_I'` obtained from `rayI` by swapping `{A,B} ↔ {C,D}` (`swapPairs`). -/
def rayISwap (S : Finset (Fin 4)) : ℝ := rayISw S

/-- Bell-pair entropy vector `b_X(S) = 1[X ∈ S]`. -/
def bellVec4 (x : Fin 4) (S : Finset (Fin 4)) : ℝ := if x ∈ S then 1 else 0

/-- **Proposition 2(1) (`eq:vamos-decomp`):** Exact Vámos–Ray I decomposition
    $v_{\mathrm{V}} = \frac{1}{2} r_{\mathrm{I}}' + b_A + b_B + \frac{1}{2} b_C + \frac{1}{2} b_D$. -/
theorem vamos_rayI_decomp (S : Finset (Fin 4)) :
    vamosRay S = (1 / 2 : ℝ) * rayISwap S + bellVec4 0 S + bellVec4 1 S +
      (1 / 2 : ℝ) * bellVec4 2 S + (1 / 2 : ℝ) * bellVec4 3 S := by
  have hZ : 2 * vamosZ S = rayISwZ S + (if (0 : Fin 4) ∈ S then 2 else 0) +
      (if (1 : Fin 4) ∈ S then 2 else 0) + (if (2 : Fin 4) ∈ S then 1 else 0) +
      (if (3 : Fin 4) ∈ S then 1 else 0) := by
    revert S; decide
  have hR : (2 : ℝ) * (vamosZ S : ℝ) = (rayISwZ S : ℝ) +
      (if (0 : Fin 4) ∈ S then (2 : ℝ) else 0) + (if (1 : Fin 4) ∈ S then (2 : ℝ) else 0) +
      (if (2 : Fin 4) ∈ S then (1 : ℝ) else 0) + (if (3 : Fin 4) ∈ S then (1 : ℝ) else 0) := by
    exact_mod_cast hZ
  unfold vamosRay rayISwap rayISw bellVec4
  split_ifs at hR ⊢ <;> linarith

/-- **Proposition 2(1b):** If $r_{\mathrm{I}} \in \overline{\Sigma_4^*}$, then $v_{\mathrm{V}} \in \overline{\Sigma_4^*}$. -/
theorem vamos_in_closure_of_rayI (Q : QuantumConeClosureProps)
    (hrI : IsQuantumAlmostEntropic rayI) : IsQuantumAlmostEntropic vamosRay := by
  -- swapPairs lifted to Equiv.Perm (Fin 5) fixing 4:
  let π : Equiv.Perm (Fin 5) :=
    { toFun := ![2, 3, 0, 1, 4]
      invFun := ![2, 3, 0, 1, 4]
      left_inv := by decide
      right_inv := by decide }
  have hswap : permAct4 π rayI = rayISwap := by
    funext S
    unfold permAct4 fivePartyExt rayISwap rayISw rayI
    have h4 : (4 : Fin 5) ∉ S.image (fun i => π i.castSucc) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
      fin_cases i <;> simp [π] at hi
    rw [if_neg h4]
    have hZ : rayIZ (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ S.image (fun j => π j.castSucc)) =
        rayISwZ S := by
      revert S; decide
    exact_mod_cast hZ
  have hrI' : IsQuantumAlmostEntropic rayISwap := by
    rw [← hswap]; exact Q.perm_inv π rayI hrI
  have h1 := Q.cone_smul (1 / 2) (by norm_num) _ hrI'
  have h2 := Q.bell_mem 0
  have h3 := Q.bell_mem 1
  have h4 := Q.cone_smul (1 / 2) (by norm_num) _ (Q.bell_mem 2)
  have h5 := Q.cone_smul (1 / 2) (by norm_num) _ (Q.bell_mem 3)
  have hsum := Q.cone_add _ _ (Q.cone_add _ _ (Q.cone_add _ _ (Q.cone_add _ _ h1 h2) h3) h4) h5
  have heq : (fun S => (1 / 2) * rayISwap S + (if (0 : Fin 4) ∈ S then 1 else 0) +
      (if (1 : Fin 4) ∈ S then 1 else 0) + (1 / 2) * (if (2 : Fin 4) ∈ S then 1 else 0) +
      (1 / 2) * (if (3 : Fin 4) ∈ S then 1 else 0)) = vamosRay := by
    funext S; exact (vamos_rayI_decomp S).symm
  rwa [heq] at hsum

/-- Five-party Ingleton functional on a four-party set function `h` via `fivePartyExt h`,
    for parties `a b c d : Fin 5`. -/
def ingleton5 (h : Finset (Fin 4) → ℝ) (a b c d : Fin 5) : ℝ :=
  let s := fivePartyExt h
  (s {a, c} + s {b, c} - s {c} - s {a, b, c}) +
  (s {a, d} + s {b, d} - s {d} - s {a, b, d}) +
  (s {c} + s {d} - s {c, d}) -
  (s {a} + s {b} - s {a, b})

/-- The four separating functionals $F_1, F_2, F_3, F_4$ of Proposition 2(2). -/
def F1 (h : Finset (Fin 4) → ℝ) : ℝ :=
  ingleton5 h 0 1 2 3 + ingleton5 h 0 1 2 4

def F2 (h : Finset (Fin 4) → ℝ) : ℝ :=
  let s := fivePartyExt h
  ingleton5 h 0 1 2 3 + (s {1, 0} + s {4, 0} - s {0} - s {1, 4, 0})

def F3 (h : Finset (Fin 4) → ℝ) : ℝ :=
  let s := fivePartyExt h
  2 * ingleton5 h 0 1 2 3 + (s {1} + s {4} - s {1, 4})

def F4 (h : Finset (Fin 4) → ℝ) : ℝ :=
  let s := fivePartyExt h
  2 * ingleton5 h 0 1 2 3 + (s {3} + s {4} - s {3, 4})

lemma fivePartyExt_of_not_mem (h : Finset (Fin 4) → ℝ) {S : Finset (Fin 5)} {T : Finset (Fin 4)}
    (h4 : (4 : Fin 5) ∉ S) (hT : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ S) = T) :
    fivePartyExt h S = h T := by
  unfold fivePartyExt; rw [if_neg h4, hT]

lemma fivePartyExt_of_mem (h : Finset (Fin 4) → ℝ) {S : Finset (Fin 5)} {T : Finset (Fin 4)}
    (h4 : (4 : Fin 5) ∈ S) (hT : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ S) = T) :
    fivePartyExt h S = h T := by
  unfold fivePartyExt; rw [if_pos h4, hT]

/-- **Proposition 2(2a):** Exact five-party pure-state identities showing all $24$
    $E$-containing $S_5$-Ingleton functionals are nonnegative on the classical cone $\Gamma_4$:
    - $\mathrm{Ing}(A,B;C,E) = h(C|A) + I(A:C|B) + I(A:B|CD) + h(C|ABD)$,
    - $\mathrm{Ing}(A,E;C,D) = I(C:D|A) + h(A|CD) + I(A:C|BD) + h(A|BC)$. -/
theorem ingleton_E_identities (h : Finset (Fin 4) → ℝ) :
    ingleton5 h 0 1 2 4 =
      (h {0, 2} - h {0}) + cmiOf h {0} {2} {1} + cmiOf h {0} {1} {2, 3} +
        (h {0, 1, 2, 3} - h {0, 1, 3}) ∧
    ingleton5 h 0 4 2 3 =
      cmiOf h {2} {3} {0} + (h {0, 2, 3} - h {2, 3}) + cmiOf h {0} {2} {1, 3} +
        (h {0, 1, 2} - h {1, 2}) := by
  have e0 : fivePartyExt h {0} = h {0} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e1 : fivePartyExt h {1} = h {1} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e2 : fivePartyExt h {2} = h {2} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e3 : fivePartyExt h {3} = h {3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e4 : fivePartyExt h {4} = h {0, 1, 2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e01 : fivePartyExt h {0, 1} = h {0, 1} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e02 : fivePartyExt h {0, 2} = h {0, 2} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e03 : fivePartyExt h {0, 3} = h {0, 3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e12 : fivePartyExt h {1, 2} = h {1, 2} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e23 : fivePartyExt h {2, 3} = h {2, 3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e04 : fivePartyExt h {0, 4} = h {1, 2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e14 : fivePartyExt h {1, 4} = h {0, 2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e24 : fivePartyExt h {2, 4} = h {0, 1, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e42 : fivePartyExt h {4, 2} = h {0, 1, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e43 : fivePartyExt h {4, 3} = h {0, 1, 2} := fivePartyExt_of_mem h (by decide) (by decide)
  have e012 : fivePartyExt h {0, 1, 2} = h {0, 1, 2} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have e014 : fivePartyExt h {0, 1, 4} = h {2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e042 : fivePartyExt h {0, 4, 2} = h {1, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have e043 : fivePartyExt h {0, 4, 3} = h {1, 2} := fivePartyExt_of_mem h (by decide) (by decide)
  constructor
  · unfold ingleton5 cmiOf; dsimp only
    have u1 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
    have u2 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by decide
    have u3 : ({0} ∪ {2} ∪ {1} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have u4 : ({0} ∪ {2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have u5 : ({1} ∪ {2, 3} : Finset (Fin 4)) = {1, 2, 3} := by decide
    have u6 : ({0} ∪ {1} ∪ {2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [e0, e1, e2, e4, e01, e02, e12, e04, e14, e24, e012, e014, u6, u1, u2, u3, u4, u5]
    ring
  · unfold ingleton5 cmiOf; dsimp only
    have u1 : ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} := by decide
    have u2 : ({3} ∪ {0} : Finset (Fin 4)) = {0, 3} := by decide
    have u3 : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have u4 : ({0} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have u5 : ({2} ∪ {1, 3} : Finset (Fin 4)) = {1, 2, 3} := by decide
    have u6 : ({0} ∪ {2} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [e0, e2, e3, e4, e02, e03, e23, e04, e42, e43, e042, e043, u1, u2, u3, u4, u5, u6]
    ring

/-- Integer versions of `fivePartyExt`, `permAct4`, `ingleton5`, and `F1..F4` for exhaustive
    kernel `decide` verification over all 120 permutations in $S_5$. -/
def fivePartyExtZ (h : Finset (Fin 4) → ℤ) (S : Finset (Fin 5)) : ℤ :=
  if (4 : Fin 5) ∈ S then
    h (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ S)
  else
    h (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ S)

def permAct4Z (π : Equiv.Perm (Fin 5)) (h : Finset (Fin 4) → ℤ) (S : Finset (Fin 4)) : ℤ :=
  fivePartyExtZ h (S.image (fun i => π i.castSucc))

def ingleton5Z (h : Finset (Fin 4) → ℤ) (a b c d : Fin 5) : ℤ :=
  let s := fivePartyExtZ h
  (s {a, c} + s {b, c} - s {c} - s {a, b, c}) +
  (s {a, d} + s {b, d} - s {d} - s {a, b, d}) +
  (s {c} + s {d} - s {c, d}) -
  (s {a} + s {b} - s {a, b})

def F1Z (h : Finset (Fin 4) → ℤ) : ℤ := ingleton5Z h 0 1 2 3 + ingleton5Z h 0 1 2 4
def F2Z (h : Finset (Fin 4) → ℤ) : ℤ :=
  let s := fivePartyExtZ h
  ingleton5Z h 0 1 2 3 + (s {1, 0} + s {4, 0} - s {0} - s {1, 4, 0})
def F3Z (h : Finset (Fin 4) → ℤ) : ℤ :=
  let s := fivePartyExtZ h
  2 * ingleton5Z h 0 1 2 3 + (s {1} + s {4} - s {1, 4})
def F4Z (h : Finset (Fin 4) → ℤ) : ℤ :=
  let s := fivePartyExtZ h
  2 * ingleton5Z h 0 1 2 3 + (s {3} + s {4} - s {3, 4})

lemma F1_to_F4_intCast (hZ : Finset (Fin 4) → ℤ) :
    F1 (fun S => (hZ S : ℝ)) = (F1Z hZ : ℝ) ∧
    F2 (fun S => (hZ S : ℝ)) = (F2Z hZ : ℝ) ∧
    F3 (fun S => (hZ S : ℝ)) = (F3Z hZ : ℝ) ∧
    F4 (fun S => (hZ S : ℝ)) = (F4Z hZ : ℝ) := by
  have hext : ∀ S, fivePartyExt (fun T => (hZ T : ℝ)) S = (fivePartyExtZ hZ S : ℝ) := by
    intro S; unfold fivePartyExt fivePartyExtZ; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold F1 F1Z ingleton5 ingleton5Z; simp only [hext]; push_cast; ring
  · unfold F2 F2Z ingleton5 ingleton5Z; simp only [hext]; push_cast; ring
  · unfold F3 F3Z ingleton5 ingleton5Z; simp only [hext]; push_cast; ring
  · unfold F4 F4Z ingleton5 ingleton5Z; simp only [hext]; push_cast; ring

/-- Fast bitmask evaluation of `fivePartyExtZ` on a 16-entry list `tbl` for a 5-bit mask `m`. -/
def extBit (tbl : List ℤ) (m : ℕ) : ℤ :=
  let m4 := if (m &&& 16) ≠ 0 then (15 - (m &&& 15)) else (m &&& 15)
  tbl.getD m4 0

def bit5 (a : Fin 5) : ℕ := 1 <<< a.val

def ingBit (tbl : List ℤ) (a b c d : Fin 5) : ℤ :=
  let ba := bit5 a; let bb := bit5 b; let bc := bit5 c; let bd := bit5 d
  (extBit tbl (ba ||| bc) + extBit tbl (bb ||| bc) - extBit tbl bc - extBit tbl (ba ||| bb ||| bc)) +
  (extBit tbl (ba ||| bd) + extBit tbl (bb ||| bd) - extBit tbl bd - extBit tbl (ba ||| bb ||| bd)) +
  (extBit tbl bc + extBit tbl bd - extBit tbl (bc ||| bd)) -
  (extBit tbl ba + extBit tbl bb - extBit tbl (ba ||| bb))

def F1Bit (tbl : List ℤ) (a b c d e : Fin 5) : ℤ :=
  ingBit tbl a b c d + ingBit tbl a b c e

def F2Bit (tbl : List ℤ) (a b c d e : Fin 5) : ℤ :=
  let ba := bit5 a; let bb := bit5 b; let be := bit5 e
  ingBit tbl a b c d + (extBit tbl (bb ||| ba) + extBit tbl (be ||| ba) - extBit tbl ba - extBit tbl (bb ||| be ||| ba))

def F3Bit (tbl : List ℤ) (a b c d e : Fin 5) : ℤ :=
  let bb := bit5 b; let be := bit5 e
  2 * ingBit tbl a b c d + (extBit tbl bb + extBit tbl be - extBit tbl (bb ||| be))

def F4Bit (tbl : List ℤ) (a b c d e : Fin 5) : ℤ :=
  let bd := bit5 d; let be := bit5 e
  2 * ingBit tbl a b c d + (extBit tbl bd + extBit tbl be - extBit tbl (bd ||| be))

lemma fivePartyExtZ_permAct4Z (π : Equiv.Perm (Fin 5)) (h : Finset (Fin 4) → ℤ) (T : Finset (Fin 5)) :
    fivePartyExtZ (permAct4Z π h) T = fivePartyExtZ h (T.image π) := by
  have hsym : ∀ U : Finset (Fin 5), fivePartyExtZ h Uᶜ = fivePartyExtZ h U := by
    intro U; unfold fivePartyExtZ
    by_cases h4 : (4 : Fin 5) ∈ U
    · rw [if_neg (by simp [h4]), if_pos h4]; congr 1; ext i; simp
    · rw [if_pos (by simp [h4]), if_neg h4]; congr 1; ext i; simp
  unfold fivePartyExtZ permAct4Z
  by_cases h4 : (4 : Fin 5) ∈ T
  · rw [if_pos h4]
    have himg : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ T).image (fun i => π i.castSucc) =
        (T.image π)ᶜ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · rintro ⟨i, hi, rfl⟩ ⟨y, hy, hyx⟩
        exact hi (by have := π.injective hyx; subst this; exact hy)
      · intro hx
        have hne4 : π.symm x ≠ 4 := fun h => hx ⟨4, h4, by simp [← h]⟩
        refine ⟨⟨(π.symm x).val, by omega⟩, fun hmem => hx ⟨π.symm x, hmem, by simp⟩, by simp⟩
    rw [himg, hsym]; rfl
  · rw [if_neg h4]
    have himg : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ T).image (fun i => π i.castSucc) =
        T.image π := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, hi, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hne4 : y ≠ 4 := fun h => h4 (h ▸ hy)
        exact ⟨⟨y.val, by omega⟩, by simpa using hy, by simp⟩
    rw [himg]; rfl

lemma fivePartyExtZ_eq_extBit (tbl : List ℤ) (T : Finset (Fin 5)) :
    fivePartyExtZ (fun S => tbl.getD (subsetIdx S) 0) T =
      extBit tbl (∑ x ∈ T, bit5 x) := by
  have h : ∀ (T : Finset (Fin 5)),
      (if (4 : Fin 5) ∈ T then subsetIdx (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ T)
       else subsetIdx (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ T)) =
      (let m := ∑ x ∈ T, bit5 x; if (m &&& 16) ≠ 0 then (15 - (m &&& 15)) else (m &&& 15)) := by
    decide
  unfold fivePartyExtZ extBit
  have hT := h T
  dsimp only at hT ⊢
  by_cases h4 : (4 : Fin 5) ∈ T
  · rw [if_pos h4] at hT ⊢; rw [hT]
  · rw [if_neg h4] at hT ⊢; rw [hT]

lemma F1_to_F4_perm_eq_bit (tbl : List ℤ) (π : Equiv.Perm (Fin 5)) :
    let hZ := fun S => tbl.getD (subsetIdx S) 0
    F1Z (permAct4Z π hZ) = F1Bit tbl (π 0) (π 1) (π 2) (π 3) (π 4) ∧
    F2Z (permAct4Z π hZ) = F2Bit tbl (π 0) (π 1) (π 2) (π 3) (π 4) ∧
    F3Z (permAct4Z π hZ) = F3Bit tbl (π 0) (π 1) (π 2) (π 3) (π 4) ∧
    F4Z (permAct4Z π hZ) = F4Bit tbl (π 0) (π 1) (π 2) (π 3) (π 4) := by
  dsimp only
  have h1 : ∀ a : Fin 5, fivePartyExtZ (permAct4Z π (fun S => tbl.getD (subsetIdx S) 0)) {a} =
      extBit tbl (bit5 (π a)) := by
    intro a; rw [fivePartyExtZ_permAct4Z, Finset.image_singleton, fivePartyExtZ_eq_extBit, Finset.sum_singleton]
  have h2 : ∀ a b : Fin 5, a ≠ b →
      fivePartyExtZ (permAct4Z π (fun S => tbl.getD (subsetIdx S) 0)) {a, b} =
      extBit tbl (bit5 (π a) ||| bit5 (π b)) := by
    intro a b hab
    rw [fivePartyExtZ_permAct4Z, Finset.image_insert, Finset.image_singleton, fivePartyExtZ_eq_extBit,
        Finset.sum_pair (π.injective.ne hab)]
    congr 1
    have haux : ∀ x y : Fin 5, x ≠ y → bit5 x + bit5 y = (bit5 x ||| bit5 y) := by decide
    exact haux (π a) (π b) (π.injective.ne hab)
  have h3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      fivePartyExtZ (permAct4Z π (fun S => tbl.getD (subsetIdx S) 0)) {a, b, c} =
      extBit tbl (bit5 (π a) ||| bit5 (π b) ||| bit5 (π c)) := by
    intro a b c hab hac hbc
    rw [fivePartyExtZ_permAct4Z, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        fivePartyExtZ_eq_extBit]
    have hpa : π a ∉ ({π b, π c} : Finset (Fin 5)) := by
      simp [π.injective.ne hab, π.injective.ne hac]
    rw [Finset.sum_insert hpa, Finset.sum_pair (π.injective.ne hbc)]
    congr 1
    have haux : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
        bit5 x + (bit5 y + bit5 z) = (bit5 x ||| bit5 y ||| bit5 z) := by decide
    exact haux (π a) (π b) (π c) (π.injective.ne hab) (π.injective.ne hac) (π.injective.ne hbc)
  have hing : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ingleton5Z (permAct4Z π (fun S => tbl.getD (subsetIdx S) 0)) a b c d =
      ingBit tbl (π a) (π b) (π c) (π d) := by
    intro a b c d hab hac had hbc hbd hcd
    unfold ingleton5Z ingBit
    dsimp only
    rw [h1 a, h1 b, h1 c, h1 d, h2 a c hac, h2 b c hbc, h2 a d had, h2 b d hbd,
        h2 c d hcd, h2 a b hab, h3 a b c hab hac hbc, h3 a b d hab had hbd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold F1Z F1Bit
    rw [hing 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hing 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · unfold F2Z F2Bit; dsimp only
    rw [hing 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 0, h2 1 0 (by decide), h2 4 0 (by decide), h3 1 4 0 (by decide) (by decide) (by decide)]
  · unfold F3Z F3Bit; dsimp only
    rw [hing 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 1, h1 4, h2 1 4 (by decide)]
  · unfold F4Z F4Bit; dsimp only
    rw [hing 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 3, h1 4, h2 3 4 (by decide)]

/-- **Proposition 2(2b):** Exhaustive verification over all $120$ permutations $\pi \in S_5$:
    $F_1, F_2, F_3, F_4 \ge 0$ on the entire $S_5$-orbit of the Vámos ray $v_{\mathrm{V}}$,
    while on the $S_5$-orbits of $r_{\mathrm{I}}$ and $r_{\mathrm{II}}$ the exact minima are
    $(-4, -2, -2, -4)$ and $(-2, -2, -4, -4)$ respectively (all strictly negative). -/
theorem F1_to_F4_nonneg_on_S5_vamos :
    ∀ π : Equiv.Perm (Fin 5),
      0 ≤ F1 (permAct4 π vamosRay) ∧
      0 ≤ F2 (permAct4 π vamosRay) ∧
      0 ≤ F3 (permAct4 π vamosRay) ∧
      0 ≤ F4 (permAct4 π vamosRay) := by
  have hBit : ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      let tbl : List ℤ := [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4]
      0 ≤ F1Bit tbl a b c d e ∧ 0 ≤ F2Bit tbl a b c d e ∧
      0 ≤ F3Bit tbl a b c d e ∧ 0 ≤ F4Bit tbl a b c d e := by
    decide
  intro π
  have hp : permAct4 π vamosRay = fun S => (permAct4Z π vamosZ S : ℝ) := by
    funext S; unfold permAct4 permAct4Z fivePartyExt fivePartyExtZ vamosRay
    split_ifs <;> rfl
  rw [hp]
  obtain ⟨h1, h2, h3, h4⟩ := F1_to_F4_intCast (permAct4Z π vamosZ)
  obtain ⟨b1, b2, b3, b4⟩ := F1_to_F4_perm_eq_bit [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4] π
  obtain ⟨z1, z2, z3, z4⟩ := hBit (π 0) (π 1) (π 2) (π 3) (π 4)
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide))
  rw [h1, h2, h3, h4]
  change 0 ≤ (F1Z (permAct4Z π (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) ∧
    0 ≤ (F2Z (permAct4Z π (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) ∧
    0 ≤ (F3Z (permAct4Z π (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) ∧
    0 ≤ (F4Z (permAct4Z π (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ)
  rw [b1, b2, b3, b4]
  exact ⟨by exact_mod_cast z1, by exact_mod_cast z2, by exact_mod_cast z3, by exact_mod_cast z4⟩

theorem F1_to_F4_min_on_rays :
    (∀ π : Equiv.Perm (Fin 5),
      -4 ≤ F1Z (permAct4Z π rayIZ) ∧ -2 ≤ F2Z (permAct4Z π rayIZ) ∧
      -2 ≤ F3Z (permAct4Z π rayIZ) ∧ -4 ≤ F4Z (permAct4Z π rayIZ)) ∧
    (∃ π₁ π₂ π₃ π₄ : Equiv.Perm (Fin 5),
      F1Z (permAct4Z π₁ rayIZ) = -4 ∧ F2Z (permAct4Z π₂ rayIZ) = -2 ∧
      F3Z (permAct4Z π₃ rayIZ) = -2 ∧ F4Z (permAct4Z π₄ rayIZ) = -4) ∧
    (∀ π : Equiv.Perm (Fin 5),
      -2 ≤ F1Z (permAct4Z π rayIIZ) ∧ -2 ≤ F2Z (permAct4Z π rayIIZ) ∧
      -4 ≤ F3Z (permAct4Z π rayIIZ) ∧ -4 ≤ F4Z (permAct4Z π rayIIZ)) ∧
    (∃ π₁ π₂ π₃ π₄ : Equiv.Perm (Fin 5),
      F1Z (permAct4Z π₁ rayIIZ) = -2 ∧ F2Z (permAct4Z π₂ rayIIZ) = -2 ∧
      F3Z (permAct4Z π₃ rayIIZ) = -4 ∧ F4Z (permAct4Z π₄ rayIIZ) = -4) := by
  have hBitI : ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      -4 ≤ F1Bit [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2] a b c d e ∧
      -2 ≤ F2Bit [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2] a b c d e ∧
      -2 ≤ F3Bit [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2] a b c d e ∧
      -4 ≤ F4Bit [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2] a b c d e := by
    decide
  have hBitII : ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      -2 ≤ F1Bit [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2] a b c d e ∧
      -2 ≤ F2Bit [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2] a b c d e ∧
      -4 ≤ F3Bit [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2] a b c d e ∧
      -4 ≤ F4Bit [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2] a b c d e := by
    decide
  refine ⟨fun π => ?_, ⟨1, 1, 1, 1, ?_⟩, fun π => ?_, ⟨1, 1, 1, 1, ?_⟩⟩
  · obtain ⟨b1, b2, b3, b4⟩ := F1_to_F4_perm_eq_bit [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2] π
    obtain ⟨z1, z2, z3, z4⟩ := hBitI (π 0) (π 1) (π 2) (π 3) (π 4)
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide))
    exact ⟨b1 ▸ z1, b2 ▸ z2, b3 ▸ z3, b4 ▸ z4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := F1_to_F4_perm_eq_bit [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2] 1
    exact ⟨b1.trans (by decide), b2.trans (by decide), b3.trans (by decide), b4.trans (by decide)⟩
  · obtain ⟨b1, b2, b3, b4⟩ := F1_to_F4_perm_eq_bit [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2] π
    obtain ⟨z1, z2, z3, z4⟩ := hBitII (π 0) (π 1) (π 2) (π 3) (π 4)
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide))
    exact ⟨b1 ▸ z1, b2 ▸ z2, b3 ▸ z3, b4 ▸ z4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := F1_to_F4_perm_eq_bit [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2] 1
    exact ⟨b1.trans (by decide), b2.trans (by decide), b3.trans (by decide), b4.trans (by decide)⟩

/-! ### Part 5: Proposition 2(3) — Exact Distance-3 Code States $|\Phi(p)\rangle$ and $|\Psi_{14}\rangle$ -/

/-- The four computational basis strings of $|\Phi(p)\rangle$ on
    $\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^3$. -/
def phiBasis : Fin 4 → Fin 5 → ℕ
  | 0 => ![1, 0, 0, 1, 0]
  | 1 => ![0, 1, 1, 0, 0]
  | 2 => ![0, 0, 0, 0, 1]
  | 3 => ![0, 0, 1, 1, 2]

/-- Pairwise Hamming distance $\ge 3$ for the four basis strings of $|\Phi(p)\rangle$:
    guarantees every $|T| \le 2$ marginal is strictly diagonal in the computational basis. -/
theorem phiBasis_hamming_ge_three :
    ∀ i j : Fin 4, i ≠ j →
      3 ≤ (Finset.univ.filter fun k : Fin 5 => phiBasis i k ≠ phiBasis j k).card := by
  decide

/-- The six computational basis strings of $|\Psi_{14}\rangle$ on
    $\mathbb{C}^3 \otimes \mathbb{C}^3 \otimes \mathbb{C}^3 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def psi14Basis : Fin 6 → Fin 5 → ℕ
  | 0 => ![0, 0, 0, 1, 1]
  | 1 => ![1, 0, 1, 0, 0]
  | 2 => ![2, 1, 2, 1, 1]
  | 3 => ![0, 1, 0, 0, 0]
  | 4 => ![2, 2, 0, 0, 1]
  | 5 => ![1, 2, 0, 1, 0]

/-- Pairwise Hamming distance $\ge 3$ for all $\binom{6}{2} = 15$ pairs in $|\Psi_{14}\rangle$. -/
theorem psi14Basis_hamming_ge_three :
    ∀ i j : Fin 6, i ≠ j →
      3 ≤ (Finset.univ.filter fun k : Fin 5 => psi14Basis i k ≠ psi14Basis j k).card := by
  decide

/-- Exact four-party entropy vector of $|\Phi(p)\rangle$ ($p \in (0, 1/2)$, $q = 1/2 - p$),
    where $H_4(q, p) = 2 \cdot \mathrm{negPLogP}(q) + 2 \cdot \mathrm{negPLogP}(p)$. -/
noncomputable def H4qp (p : ℝ) : ℝ :=
  let q := 1 / 2 - p
  2 * negPLogP q + 2 * negPLogP p

noncomputable def phiEntropyVec (p : ℝ) (S : Finset (Fin 4)) : ℝ :=
  let q := 1 / 2 - p
  let H4 := H4qp p
  if S = ∅ then 0
  else if S = {0} ∨ S = {1} then binaryEntropy q
  else if S = {2} ∨ S = {3} then 1
  else if S = {0, 1, 2, 3} then H4 - 2 * q
  else if S = {0, 1} then H4 - 2 * p
  else if S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} then 1 / 2 + (1 / 2) * H4
  else H4

/-- **Proposition 2(3a):** Exact closed-form formulas for $|\Phi(p)\rangle$ ($p \in (0, 1/2)$, $q = 1/2 - p$):
    $\mathrm{Ing}(A,B;C,D) = 1 + 2q - 2h_2(q)$,
    $F_3 = 2 + 2q - 3h_2(q)$, $F_4 = 3 + 2q - 4h_2(q)$. -/
theorem phi_state_exact_formulas (p : ℝ) :
    let q := 1 / 2 - p
    ingleton5 (phiEntropyVec p) 0 1 2 3 = 1 + 2 * q - 2 * binaryEntropy q ∧
    F3 (phiEntropyVec p) = 2 + 2 * q - 3 * binaryEntropy q ∧
    F4 (phiEntropyVec p) = 3 + 2 * q - 4 * binaryEntropy q := by
  dsimp only
  have v0 : phiEntropyVec p {0} = binaryEntropy (1 / 2 - p) := by unfold phiEntropyVec; simp [show ({0} : Finset (Fin 4)) ≠ ∅ by decide]
  have v1 : phiEntropyVec p {1} = binaryEntropy (1 / 2 - p) := by unfold phiEntropyVec; simp [show ({1} : Finset (Fin 4)) ≠ ∅ by decide]
  have v2 : phiEntropyVec p {2} = 1 := by unfold phiEntropyVec; simp [show ({2} : Finset (Fin 4)) ≠ ∅ by decide, show ({2} : Finset (Fin 4)) ≠ {0} by decide, show ({2} : Finset (Fin 4)) ≠ {1} by decide]
  have v3 : phiEntropyVec p {3} = 1 := by unfold phiEntropyVec; simp [show ({3} : Finset (Fin 4)) ≠ ∅ by decide, show ({3} : Finset (Fin 4)) ≠ {0} by decide, show ({3} : Finset (Fin 4)) ≠ {1} by decide]
  have v01 : phiEntropyVec p {0, 1} = H4qp p - 2 * p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have v02 : phiEntropyVec p {0, 2} = 1 / 2 + (1 / 2) * H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  have v03 : phiEntropyVec p {0, 3} = 1 / 2 + (1 / 2) * H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  have v12 : phiEntropyVec p {1, 2} = 1 / 2 + (1 / 2) * H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  have v13 : phiEntropyVec p {1, 3} = 1 / 2 + (1 / 2) * H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  have v23 : phiEntropyVec p {2, 3} = H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have v012 : phiEntropyVec p {0, 1, 2} = H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have v013 : phiEntropyVec p {0, 1, 3} = H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have v023 : phiEntropyVec p {0, 2, 3} = H4qp p := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have vall : phiEntropyVec p {0, 1, 2, 3} = H4qp p - 2 * (1 / 2 - p) := by
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have e0 : fivePartyExt (phiEntropyVec p) {0} = binaryEntropy (1 / 2 - p) := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v0
  have e1 : fivePartyExt (phiEntropyVec p) {1} = binaryEntropy (1 / 2 - p) := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v1
  have e2 : fivePartyExt (phiEntropyVec p) {2} = 1 := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v2
  have e3 : fivePartyExt (phiEntropyVec p) {3} = 1 := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v3
  have e4 : fivePartyExt (phiEntropyVec p) {4} = H4qp p - 2 * (1 / 2 - p) := (fivePartyExt_of_mem _ (by decide) (by decide)).trans vall
  have e01 : fivePartyExt (phiEntropyVec p) {0, 1} = H4qp p - 2 * p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v01
  have e02 : fivePartyExt (phiEntropyVec p) {0, 2} = 1 / 2 + (1 / 2) * H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v02
  have e03 : fivePartyExt (phiEntropyVec p) {0, 3} = 1 / 2 + (1 / 2) * H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v03
  have e12 : fivePartyExt (phiEntropyVec p) {1, 2} = 1 / 2 + (1 / 2) * H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v12
  have e13 : fivePartyExt (phiEntropyVec p) {1, 3} = 1 / 2 + (1 / 2) * H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v13
  have e23 : fivePartyExt (phiEntropyVec p) {2, 3} = H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v23
  have e012 : fivePartyExt (phiEntropyVec p) {0, 1, 2} = H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v012
  have e013 : fivePartyExt (phiEntropyVec p) {0, 1, 3} = H4qp p := (fivePartyExt_of_not_mem _ (by decide) (by decide)).trans v013
  have e14 : fivePartyExt (phiEntropyVec p) {1, 4} = H4qp p := (fivePartyExt_of_mem _ (by decide) (by decide)).trans v023
  have e34 : fivePartyExt (phiEntropyVec p) {3, 4} = H4qp p := (fivePartyExt_of_mem _ (by decide) (by decide)).trans v012
  have h1 : ingleton5 (phiEntropyVec p) 0 1 2 3 = 1 + 2 * (1 / 2 - p) - 2 * binaryEntropy (1 / 2 - p) := by
    unfold ingleton5; dsimp only
    rw [e0, e1, e2, e3, e01, e02, e03, e12, e13, e23, e012, e013]; ring
  refine ⟨h1, ?_, ?_⟩
  · unfold F3; dsimp only; rw [h1, e1, e4, e14]; ring
  · unfold F4; dsimp only; rw [h1, e3, e4, e34]; ring

lemma binaryEntropy_one_third : binaryEntropy (1 / 3) = log2 3 - 2 / 3 := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold binaryEntropy negPLogP log2
  have h1 : ¬ ((1 / 3 : ℝ) ≤ 0) := by norm_num
  have h2 : ¬ ((1 - 1 / 3 : ℝ) ≤ 0) := by norm_num
  simp only [h1, h2, ↓reduceIte]
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
  field_simp
  ring

/-- **Proposition 2(3b):** Exact values at $p = 1/6$ ($q = 1/3$):
    $\mathrm{Ing}(A,B;C,D) = -\log_2(9/8) < 0$,
    $F_3 = \frac{1}{3}\log_2(16384/19683) < 0$,
    $F_4 = \frac{1}{3}\log_2(524288/531441) < 0$. -/
theorem phi_one_sixth_witness :
    ingleton5 (phiEntropyVec (1 / 6)) 0 1 2 3 = -log2 (9 / 8) ∧
    ingleton5 (phiEntropyVec (1 / 6)) 0 1 2 3 < 0 ∧
    F3 (phiEntropyVec (1 / 6)) = (1 / 3) * log2 (16384 / 19683) ∧
    F3 (phiEntropyVec (1 / 6)) < 0 ∧
    F4 (phiEntropyVec (1 / 6)) = (1 / 3) * log2 (524288 / 531441) ∧
    F4 (phiEntropyVec (1 / 6)) < 0 := by
  obtain ⟨hI, hF3, hF4⟩ := phi_state_exact_formulas (1 / 6)
  have hq : (1 / 2 - 1 / 6 : ℝ) = 1 / 3 := by norm_num
  rw [hq, binaryEntropy_one_third] at hI hF3 hF4
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pow : ∀ (a : ℝ) (n : ℕ), 0 < a → log2 (a ^ n) = n * log2 a := by
    intro a n ha; unfold log2; rw [Real.log_pow]; ring
  have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self hl2.ne'
  have hI_eq : ingleton5 (phiEntropyVec (1 / 6)) 0 1 2 3 = -log2 (9 / 8) := by
    rw [hI]
    have : log2 (9 / 8) = 2 * log2 3 - 3 := by
      unfold log2
      rw [Real.log_div (by norm_num) (by norm_num),
          show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
          show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow]
      field_simp; ring
    linarith
  have hF3_eq : F3 (phiEntropyVec (1 / 6)) = (1 / 3) * log2 (16384 / 19683) := by
    rw [hF3]
    have : log2 (16384 / 19683) = 14 - 9 * log2 3 := by
      unfold log2
      rw [Real.log_div (by norm_num) (by norm_num),
          show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num,
          show (19683 : ℝ) = 3 ^ (9 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow]
      field_simp; ring
    linarith
  have hF4_eq : F4 (phiEntropyVec (1 / 6)) = (1 / 3) * log2 (524288 / 531441) := by
    rw [hF4]
    have : log2 (524288 / 531441) = 19 - 12 * log2 3 := by
      unfold log2
      rw [Real.log_div (by norm_num) (by norm_num),
          show (524288 : ℝ) = 2 ^ (19 : ℕ) by norm_num,
          show (531441 : ℝ) = 3 ^ (12 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow]
      field_simp; ring
    linarith
  refine ⟨hI_eq, ?_, hF3_eq, ?_, hF4_eq, ?_⟩
  · rw [hI_eq, neg_lt_zero]; unfold log2; exact div_pos (Real.log_pos (by norm_num)) hl2
  · rw [hF3_eq]; apply mul_neg_of_pos_of_neg (by norm_num)
    unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) hl2
  · rw [hF4_eq]; apply mul_neg_of_pos_of_neg (by norm_num)
    unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) hl2

/-- Helper: Shannon entropy of a list of rational weights `w_i / 14` summing to 1. -/
noncomputable def ent14 : List ℕ → ℝ
  | [] => 0
  | w :: ws => negPLogP ((w : ℝ) / 14) + ent14 ws

/-- **Proposition 2(3c):** Exact marginal entropies of $|\Psi_{14}\rangle$ (in $\frac{1}{14}\mathbb{Z}$
    from `psi14Basis_hamming_ge_three`) give $\mathrm{Ing}(C,E;A,D) = -\log_2(8/7) < 0$ and
    $I(B:E) = I(B:D) = 0$, hence $F_3 = F_4 = -2\log_2(8/7) < 0$ (with $B$ as purifier and
    $(C,E;A,D)$ in place of $(A,B;C,D)$). -/
theorem psi14_witness :
    let sA := ent14 [6, 4, 4]
    let sB := ent14 [6, 6, 2]
    let sC := ent14 [8, 3, 3]
    let sD := ent14 [7, 7]
    let sE := ent14 [7, 7]
    let sAB := ent14 [3, 3, 3, 3, 1, 1]
    let sAC := ent14 [6, 3, 3, 1, 1]
    let sAD := ent14 [3, 3, 3, 3, 1, 1]
    let sAE := ent14 [4, 4, 3, 3]
    let sBD := ent14 [3, 3, 3, 3, 1, 1]
    let sBE := ent14 [3, 3, 3, 3, 1, 1]
    let sCD := ent14 [4, 4, 3, 3]
    let sCE := ent14 [4, 4, 3, 3]
    let sDE := ent14 [6, 6, 1, 1]
    -- Using purity: S(CEA) = S(BD), S(CED) = S(AB)
    let ingCEAD := (sAC + sAE - sA - sBD) + (sCD + sDE - sD - sAB) +
      (sA + sD - sAD) - (sC + sE - sCE)
    let iEB := sE + sB - sBE
    let iDB := sD + sB - sBD
    ingCEAD = -log2 (8 / 7) ∧ ingCEAD < 0 ∧
    iEB = 0 ∧ iDB = 0 ∧
    2 * ingCEAD + iEB = -2 * log2 (8 / 7) ∧
    2 * ingCEAD + iDB = -2 * log2 (8 / 7) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2ne : Real.log 2 ≠ 0 := hl2.ne'
  have h14 : (14 : ℝ) = 2 * 7 := by norm_num
  have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  have hl14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [h14, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [h8, Real.log_pow]; ring
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [h4, Real.log_pow]; ring
  have hneg : ∀ (w : ℕ), 0 < w →
      negPLogP ((w : ℝ) / 14) = -((w : ℝ) / 14) * ((Real.log w - Real.log 14) / Real.log 2) := by
    intro w hw
    have hw0 : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    unfold negPLogP log2
    rw [if_neg (not_le.mpr (by positivity)), Real.log_div hw0.ne' (by norm_num)]
  dsimp only
  have hneg1 : negPLogP ((1 : ℝ) / 14) = -(1 / 14) * ((0 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14, Real.log_one] using hneg 1 (by omega)
  have hneg2 : negPLogP ((2 : ℝ) / 14) = -(2 / 14) * ((Real.log 2 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14] using hneg 2 (by omega)
  have hneg3 : negPLogP ((3 : ℝ) / 14) = -(3 / 14) * ((Real.log 3 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14] using hneg 3 (by omega)
  have hneg4 : negPLogP ((4 : ℝ) / 14) = -(4 / 14) * ((2 * Real.log 2 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14, hl4] using hneg 4 (by omega)
  have hneg6 : negPLogP ((6 : ℝ) / 14) = -(6 / 14) * ((Real.log 2 + Real.log 3 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14, hl6] using hneg 6 (by omega)
  have hneg7 : negPLogP ((7 : ℝ) / 14) = -(7 / 14) * ((Real.log 7 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14] using hneg 7 (by omega)
  have hneg8 : negPLogP ((8 : ℝ) / 14) = -(8 / 14) * ((3 * Real.log 2 - (Real.log 2 + Real.log 7)) / Real.log 2) := by
    simpa [hl14, hl8] using hneg 8 (by omega)
  have hneg_log : -log2 (8 / 7) < 0 := by
    rw [neg_lt_zero]; unfold log2; exact div_pos (Real.log_pos (by norm_num)) hl2
  have hing : (ent14 [6, 3, 3, 1, 1] + ent14 [4, 4, 3, 3] - ent14 [6, 4, 4] - ent14 [3, 3, 3, 3, 1, 1]) +
      (ent14 [4, 4, 3, 3] + ent14 [6, 6, 1, 1] - ent14 [7, 7] - ent14 [3, 3, 3, 3, 1, 1]) +
      (ent14 [6, 4, 4] + ent14 [7, 7] - ent14 [3, 3, 3, 3, 1, 1]) -
      (ent14 [8, 3, 3] + ent14 [7, 7] - ent14 [4, 4, 3, 3]) = -log2 (8 / 7) := by
    simp only [ent14, Nat.cast_ofNat, Nat.cast_one, add_zero]
    rw [hneg1, hneg3, hneg4, hneg6, hneg7, hneg8]
    unfold log2
    rw [Real.log_div (by norm_num) (by norm_num), hl8]
    field_simp [hl2ne]; ring
  have hieb : ent14 [7, 7] + ent14 [6, 6, 2] - ent14 [3, 3, 3, 3, 1, 1] = 0 := by
    simp only [ent14, Nat.cast_ofNat, Nat.cast_one, add_zero]
    rw [hneg1, hneg2, hneg3, hneg6, hneg7]
    field_simp [hl2ne]; ring
  refine ⟨hing, by linarith, hieb, hieb, by linarith, by linarith⟩

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
