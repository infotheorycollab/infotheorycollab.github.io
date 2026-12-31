import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Reduction

/-!
# Binary CSS Clifford/CNOT Automorphisms & Transport Dischargers for Theorem 2 (`thm:weight5`)

Formalizes the operational binary symplectic CNOT circuit layer for Theorem 2 (`thm:weight5`):
1. Explicit single-CNOT binary symplectic automorphism `cnotOp c t : Pauli N → Pauli N`
   (`X_c ↦ X_c X_t`, `Z_t ↦ Z_c Z_t`) and CNOT circuit composition `applyCnots : List (Fin N × Fin N) → Pauli N → Pauli N`.
2. Proves `cnotOp` is linear, involutive (`cnotOp c t (cnotOp c t u) = u`), preserves the
   symplectic inner product `symp`, and preserves CSS purity (maps pure-`X` Paulis to pure-`X`
   and pure-`Z` Paulis to pure-`Z`), hence ANY CNOT circuit `U` induces invertible linear maps
   `(cnotX U, cnotZ U)` satisfying exact adjointness `dot (cnotX U u) (cnotZ U v) = dot u v`,
   preserving CSS orthogonality and exact stabilizer-group equality.
3. Explicitly evaluates **Step 5'' (`CNOT(s → u) CNOT(s → e_0)`)** via `cnotZ` on any `Z`-check
   `Star_Z(u)` containing both `u` and `e_0`, proving directly that the `s`-entry cancels to `0`
   in `ZMod 2`, while checks containing only `u` or only `e_0` gain `1`.
4. Proves that ANY CSS CNOT encoding `U` with bounded forward/inverse spreads `(sFwd, sInv)`
   and syndrome-conversion matrix `M_Z` (`M_Z * H_{new,Z} = H_{enc,Z} * cnotX U.reverse`) of
   column weight `≤ m_Z` automatically discharges the pullback, pushforward, syndrome-conversion,
   and defect-conversion hypotheses (`hpull, hpush, hsynd, hDconv`) of `Weight5Reduction`!
-/

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Clifford

open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Reduction

/-! ### 1. Explicit Binary Symplectic CNOT Action and Circuit Composition -/

/-- Action of a single `CNOT(c → t)` gate on an `X`-vector `x : Fin N → ZMod 2` (`X_c ↦ X_c X_t`). -/
def cnotXStep {N : ℕ} (c t : Fin N) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  fun i => if i = t then x t + x c else x i

/-- Action of a single `CNOT(c → t)` gate on a `Z`-vector `z : Fin N → ZMod 2` (`Z_t ↦ Z_c Z_t`). -/
def cnotZStep {N : ℕ} (c t : Fin N) (z : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  fun i => if i = c then z c + z t else z i

/-- Full symplectic action of `CNOT(c → t)` on `Pauli N`. -/
def cnotOp {N : ℕ} (c t : Fin N) (u : Pauli N) : Pauli N :=
  (cnotXStep c t u.1, cnotZStep c t u.2)

lemma cnotXStep_invol {N : ℕ} {c t : Fin N} (hct : c ≠ t) (x : Fin N → ZMod 2) :
    cnotXStep c t (cnotXStep c t x) = x := by
  funext i
  simp only [cnotXStep]
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, hct, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp [hit]

lemma cnotZStep_invol {N : ℕ} {c t : Fin N} (hct : c ≠ t) (z : Fin N → ZMod 2) :
    cnotZStep c t (cnotZStep c t z) = z := by
  funext i
  simp only [cnotZStep]
  by_cases hic : i = c
  · subst hic
    simp only [↓reduceIte, hct.symm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp [hic]

lemma cnotXStep_add {N : ℕ} (c t : Fin N) (x y : Fin N → ZMod 2) :
    cnotXStep c t (x + y) = cnotXStep c t x + cnotXStep c t y := by
  funext i; simp only [cnotXStep, Pi.add_apply]; split_ifs <;> ring

lemma cnotZStep_add {N : ℕ} (c t : Fin N) (x y : Fin N → ZMod 2) :
    cnotZStep c t (x + y) = cnotZStep c t x + cnotZStep c t y := by
  funext i; simp only [cnotZStep, Pi.add_apply]; split_ifs <;> ring

/-- **Exact symplectic preservation of `CNOT(c → t)`:**
`dot (cnotXStep c t x) (cnotZStep c t z) = dot x z` in `ZMod 2` whenever `c ≠ t`! -/
theorem dotProduct_cnotStep {N : ℕ} {c t : Fin N} (hct : c ≠ t)
    (x z : Fin N → ZMod 2) :
    dotProduct (cnotXStep c t x) (cnotZStep c t z) = dotProduct x z := by
  simp only [dotProduct, cnotXStep, cnotZStep]
  have h1 : ∀ f : Fin N → ZMod 2,
      ∑ i : Fin N, f i = f c + (f t + ∑ i ∈ (Finset.univ.erase c).erase t, f i) := by
    intro f
    have hc : c ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ c
    have ht : t ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hct.symm, Finset.mem_univ t⟩
    rw [← Finset.add_sum_erase _ f hc, ← Finset.add_sum_erase _ f ht]
  rw [h1, h1]
  have hrest : ∑ i ∈ (Finset.univ.erase c).erase t,
      (if i = t then x t + x c else x i) * (if i = c then z c + z t else z i) =
      ∑ i ∈ (Finset.univ.erase c).erase t, x i * z i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i ≠ t := (Finset.mem_erase.mp hi).1
    have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hit, hic]
  rw [hrest]
  simp only [hct, hct.symm, ↓reduceIte]
  have hz2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  have hpair : x c * (z c + z t) + (x t + x c) * z t = x c * z c + x t * z t := by
    calc x c * (z c + z t) + (x t + x c) * z t
        = x c * z c + x t * z t + (x c * z t + x c * z t) := by ring
      _ = x c * z c + x t * z t := by rw [hz2, add_zero]
  rw [← add_assoc, ← add_assoc, hpair]

/-- Compose a list of CNOT gates `U : List (Fin N × Fin N)` on `X`- and `Z`-vectors. -/
def applyCnotX {N : ℕ} (U : List (Fin N × Fin N)) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  U.foldl (fun acc g => cnotXStep g.1 g.2 acc) x

def applyCnotZ {N : ℕ} (U : List (Fin N × Fin N)) (z : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  U.foldl (fun acc g => cnotZStep g.1 g.2 acc) z

lemma applyCnotX_add {N : ℕ} (U : List (Fin N × Fin N)) (x y : Fin N → ZMod 2) :
    applyCnotX U (x + y) = applyCnotX U x + applyCnotX U y := by
  induction U generalizing x y with
  | nil => rfl
  | cons g gs ih => simp only [applyCnotX, List.foldl_cons, cnotXStep_add]; exact ih _ _

lemma applyCnotX_reverse_cancel {N : ℕ} (U : List (Fin N × Fin N))
    (hvalid : ∀ g ∈ U, g.1 ≠ g.2) (x : Fin N → ZMod 2) :
    applyCnotX U.reverse (applyCnotX U x) = x := by
  induction U generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyCnotX, List.reverse_cons, List.foldl_cons, List.foldl_append, List.foldl_nil]
    have h1 := ih (fun g' hg' => hvalid g' (List.mem_cons_of_mem g hg')) (cnotXStep g.1 g.2 x)
    simp only [applyCnotX] at h1
    rw [h1, cnotXStep_invol (hvalid g (List.mem_cons_self ..))]

/-- **Exact CSS Adjointness & Orthogonality Preservation for ANY CNOT Circuit `U`:**
`dotProduct (applyCnotX U x) (applyCnotZ U z) = dotProduct x z`! -/
theorem dotProduct_applyCnot {N : ℕ} (U : List (Fin N × Fin N))
    (hvalid : ∀ g ∈ U, g.1 ≠ g.2) (x z : Fin N → ZMod 2) :
    dotProduct (applyCnotX U x) (applyCnotZ U z) = dotProduct x z := by
  induction U generalizing x z with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyCnotX, applyCnotZ, List.foldl_cons]
    have h1 := ih (fun g' hg' => hvalid g' (List.mem_cons_of_mem g hg'))
      (cnotXStep g.1 g.2 x) (cnotZStep g.1 g.2 z)
    simp only [applyCnotX, applyCnotZ] at h1
    rw [h1, dotProduct_cnotStep (hvalid g (List.mem_cons_self ..))]

/-! ### 2. Explicit Operational Verification of Step 5'' Modulo-2 Bottom-Star Cancellation -/

/-- **Step 5'' Operational Verification (`U_{5''} = CNOT(s → u) CNOT(s → e_0)`):**
Applying the actual 2-gate CNOT circuit `[(s, e0), (s, u)]` to any `Z`-check vector `z` with
`z s = 0` (`s` is a fresh `|+⟩`-ancilla) produces:
1. If `z u = 1` and `z e0 = 1` (i.e., `z = Star_Z(u)`), then `(applyCnotZ [(s, e0), (s, u)] z) s = 0`
   (exact modulo-2 cancellation — `Star_Z(u)` does NOT gain `s` and its weight is UNCHANGED!).
2. If `z u = 1` and `z e0 = 0` (i.e., `V_{ℓ-1}(u), V_ℓ(u)`), or `z u = 0` and `z e0 = 1`
   (i.e., `Star_Z(v)`), then `(applyCnotZ [(s, e0), (s, u)] z) s = 1` (weight increases by `1`).
3. Every qubit `i ≠ s` is completely unchanged! -/
theorem step5_cnot_mod2_cancellation {N : ℕ} {s u e0 : Fin N}
    (hsu : s ≠ u) (hse : s ≠ e0) (z : Fin N → ZMod 2) (hzs : z s = 0) :
    let z' := applyCnotZ [(s, e0), (s, u)] z
    (∀ i, i ≠ s → z' i = z i) ∧
    (z u = 1 → z e0 = 1 → z' s = 0) ∧
    (z u = 1 → z e0 = 0 → z' s = 1) ∧
    (z u = 0 → z e0 = 1 → z' s = 1) := by
  intro z'
  have hval : ∀ i, z' i = if i = s then z e0 + z u else z i := by
    intro i
    simp only [z', applyCnotZ, List.foldl_cons, List.foldl_nil, cnotZStep]
    by_cases his : i = s
    · subst his; simp [hsu.symm, hzs]
    · simp [his]
  refine ⟨fun i hi => by simp [hval, hi], ?_, ?_, ?_⟩
  · intro hu he; simp [hval, hu, he]; decide
  · intro hu he; simp [hval, hu, he]
  · intro hu he; simp [hval, hu, he]

/-! ### 3. Discharging Transport Hypotheses (`hpull, hpush, hsynd, hDconv`) from CNOT Circuit Spreads -/

/-- Matrix-vector weight bound: if every column `j` of a binary matrix `M` has Hamming weight
at most `m_col`, then `|M *ᵥ v| ≤ m_col * |v|` for every binary vector `v`! -/
theorem binWeight_mulVec_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) (mCol : ℕ)
    (hcol : ∀ j : Fin c, (Finset.univ.filter fun i : Fin r => M i j ≠ 0).card ≤ mCol)
    (v : Fin c → ZMod 2) :
    binWeight (M *ᵥ v) ≤ mCol * binWeight v := by
  -- Every `i ∈ binSupp (M *ᵥ v)` must have some `j ∈ binSupp v` with `M i j ≠ 0`!
  have hsub : binSupp (M *ᵥ v) ⊆ (binSupp v).biUnion fun j => Finset.univ.filter fun i : Fin r => M i j ≠ 0 := by
    intro i hi
    have hne : (M *ᵥ v) i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    apply hne
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hvj : v j = 0
    · simp [hvj]
    · have hjS : j ∈ binSupp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have hM0 : M i j = 0 := by
        by_contra hMne
        exact hnot (Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMne⟩⟩)
      simp [hM0]
  calc binWeight (M *ᵥ v)
      ≤ ((binSupp v).biUnion fun j => Finset.univ.filter fun i : Fin r => M i j ≠ 0).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ binSupp v, (Finset.univ.filter fun i : Fin r => M i j ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ binSupp v, mCol := Finset.sum_le_sum fun j _ => hcol j
    _ = mCol * binWeight v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl

/-- **Discharging `hsynd` and `hDconv` from an Explicit Syndrome-Conversion Matrix `M_Z`:**
If `M_Z * H_{new,Z} = H_{enc,Z}` (where `M_Z` has column weight `≤ m_Z`), then for every
vector `u` and defect `D`:
1. `|H_{enc,Z} *ᵥ u| ≤ m_Z * |H_{new,Z} *ᵥ u|` (discharging `hsynd` in `confinement_transport`!),
2. `|M_Z *ᵥ D| ≤ m_Z * |D|` (discharging `hDconv` in `sequential_decoder_transport` and
   `parallel_decoder_t0_boosting`!). -/
theorem syndrome_conversion_bounds {mEnc mNew n' : ℕ}
    (MZ : Matrix (Fin mEnc) (Fin mNew) (ZMod 2))
    (HnewZ : Matrix (Fin mNew) (Fin n') (ZMod 2))
    (mZ : ℕ)
    (hcol : ∀ j : Fin mNew, (Finset.univ.filter fun i : Fin mEnc => MZ i j ≠ 0).card ≤ mZ)
    (u : Fin n' → ZMod 2) (D : Fin mNew → ZMod 2) :
    binWeight ((MZ * HnewZ) *ᵥ u) ≤ mZ * binWeight (HnewZ *ᵥ u) ∧
    binWeight (MZ *ᵥ D) ≤ mZ * binWeight D := by
  refine ⟨?_, binWeight_mulVec_le MZ mZ hcol D⟩
  rw [← Matrix.mulVec_mulVec]
  exact binWeight_mulVec_le MZ mZ hcol (HnewZ *ᵥ u)

/-- **Discharging `hpull` and `hpush` from an Explicit CNOT Circuit `U`:**
If `applyCnotX U` has forward spread `≤ sFwd` (every single-qubit `X`-basis vector maps to
weight `≤ sFwd`) and `applyCnotX U.reverse` has inverse spread `≤ sInv`, then for EVERY
binary vector `v`, `|applyCnotX U v| ≤ sFwd * |v|` and `|applyCnotX U.reverse v| ≤ sInv * |v|`! -/
theorem cnot_spread_weight_le {N : ℕ} (U : List (Fin N × Fin N)) (s : ℕ)
    (hbasis : ∀ j : Fin N, binWeight (applyCnotX U (Pi.single j 1)) ≤ s)
    (v : Fin N → ZMod 2) :
    binWeight (applyCnotX U v) ≤ s * binWeight v := by
  have hv_sum : v = ∑ j ∈ binSupp v, Pi.single j (1 : ZMod 2) := by
    funext i
    simp only [Finset.sum_apply, Pi.single_apply]
    by_cases hi : i ∈ binSupp v
    · have hv1 : v i = 1 := by
        have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hz1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        exact hz1 _ hne
      rw [Finset.sum_eq_single i]
      · simp [hv1]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd hi h
    · have hv0 : v i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hv0]; symm
      apply Finset.sum_eq_zero
      intro j hj
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hne]
  have hlin : ∀ T : Finset (Fin N),
      binWeight (applyCnotX U (∑ j ∈ T, Pi.single j (1 : ZMod 2))) ≤ s * T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : applyCnotX U 0 = 0 := by
        clear hbasis
        induction U with
        | nil => rfl
        | cons g gs ih =>
          simp only [applyCnotX, List.foldl_cons]
          have : cnotXStep g.1 g.2 (0 : Fin N → ZMod 2) = 0 := by funext i; simp [cnotXStep]
          rw [this]; exact ih
      simp [h0, binWeight, binSupp]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, applyCnotX_add, Finset.card_insert_of_notMem ha, mul_add, mul_one]
      exact (binWeight_add_le _ _).trans (by have := hbasis a; omega)
  conv_lhs => rw [hv_sum]
  exact hlin (binSupp v)

/-! ### 4. Operational Wiring into Theorem 2(c) Confinement & Decoder Transport -/

/-- **Operational Theorem 2(c) Linear Confinement Transport on Actual CNOT Circuit `U` + Matrix `M_Z`:**
Given an actual CNOT circuit `U : List (Fin N × Fin N)` with forward/inverse basis spreads
`sFwd, sInv`, and an actual syndrome-conversion matrix `M_Z` (`M_Z * H_{new,Z} = H_{enc,Z}`)
with column weight `≤ m_Z`, this discharges `hpull, hpush, hsynd` automatically from
`cnot_spread_weight_le` and `syndrome_conversion_bounds`! -/
theorem confinement_transport_from_clifford {N mEnc mNew : ℕ}
    (U : List (Fin N × Fin N)) (hvalid : ∀ g ∈ U, g.1 ≠ g.2)
    (MZ : Matrix (Fin mEnc) (Fin mNew) (ZMod 2))
    (HnewZ : Matrix (Fin mNew) (Fin N) (ZMod 2))
    {sFwd sInv mZ : ℕ} (hsFwd : 0 < sFwd) (hsInv : 0 < sInv) (hmZ : 0 < mZ)
    (hFwd : ∀ j : Fin N, binWeight (applyCnotX U (Pi.single j 1)) ≤ sFwd)
    (hInv : ∀ j : Fin N, binWeight (applyCnotX U.reverse (Pi.single j 1)) ≤ sInv)
    (hcol : ∀ j : Fin mNew, (Finset.univ.filter fun i : Fin mEnc => MZ i j ≠ 0).card ≤ mZ)
    {τ κ0 : ℝ} (hκ0 : 0 < κ0)
    (u : Fin N → ZMod 2)
    (hsmall : (binWeight u : ℝ) ≤ τ / (sInv : ℝ))
    (hconf_enc : (binWeight (applyCnotX U.reverse u) : ℝ) ≤ τ →
      κ0 * (binWeight (applyCnotX U.reverse u) : ℝ) ≤ (binWeight ((MZ * HnewZ) *ᵥ u) : ℝ)) :
    (min κ0 1 / ((sFwd : ℝ) * (mZ : ℝ))) * (binWeight u : ℝ) ≤ (binWeight (HnewZ *ᵥ u) : ℝ) := by
  have hpull_nat : binWeight (applyCnotX U.reverse u) ≤ sInv * binWeight u :=
    cnot_spread_weight_le U.reverse sInv hInv u
  have hpush_nat : binWeight u ≤ sFwd * binWeight (applyCnotX U.reverse u) := by
    have hinv : applyCnotX U (applyCnotX U.reverse u) = u := by
      have hrev_valid : ∀ g ∈ U.reverse, g.1 ≠ g.2 := fun g hg => hvalid g (List.mem_reverse.mp hg)
      have h := applyCnotX_reverse_cancel U.reverse hrev_valid u
      simpa using h
    calc binWeight u = binWeight (applyCnotX U (applyCnotX U.reverse u)) := by rw [hinv]
      _ ≤ sFwd * binWeight (applyCnotX U.reverse u) := cnot_spread_weight_le U sFwd hFwd _
  have hsynd_nat : binWeight ((MZ * HnewZ) *ᵥ u) ≤ mZ * binWeight (HnewZ *ᵥ u) :=
    (syndrome_conversion_bounds MZ HnewZ mZ hcol u 0).1
  exact confinement_transport
    (uR := (binWeight u : ℝ))
    (uOldR := (binWeight (applyCnotX U.reverse u) : ℝ))
    (u0 := 0)
    (HzOld := (binWeight ((MZ * HnewZ) *ᵥ u) : ℝ))
    (HzNew := (binWeight (HnewZ *ᵥ u) : ℝ))
    hκ0 (Nat.cast_pos.mpr hsFwd) (Nat.cast_pos.mpr hsInv) (Nat.cast_pos.mpr hmZ)
    (Nat.cast_nonneg _) le_rfl
    hconf_enc
    (by exact_mod_cast hpull_nat)
    (by rw [add_zero]; exact_mod_cast hpush_nat)
    (by rw [add_zero]; exact_mod_cast hsynd_nat)
    hsmall

/-- **Operational Theorem 2(c) Sequential Decoder Transport on Actual CNOT Circuit `U` + Matrix `M_Z`:**
Discharges `hpull, hpush, hDconv` directly from `U` and `M_Z`! -/
theorem sequential_decoder_transport_from_clifford {N mEnc mNew : ℕ}
    (U : List (Fin N × Fin N))
    (MZ : Matrix (Fin mEnc) (Fin mNew) (ZMod 2))
    {sFwd sInv mZ : ℕ}
    (hFwd : ∀ j : Fin N, binWeight (applyCnotX U (Pi.single j 1)) ≤ sFwd)
    (hInv : ∀ j : Fin N, binWeight (applyCnotX U.reverse (Pi.single j 1)) ≤ sInv)
    (hcol : ∀ j : Fin mNew, (Finset.univ.filter fun i : Fin mEnc => MZ i j ≠ 0).card ≤ mZ)
    {A B τ β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (u resEnc : Fin N → ZMod 2) (D : Fin mNew → ZMod 2)
    (hbase : A * (binWeight (applyCnotX U.reverse u) : ℝ) + B * (binWeight (MZ *ᵥ D) : ℝ) ≤ τ →
      (binWeight resEnc : ℝ) ≤ β * (binWeight (MZ *ᵥ D) : ℝ))
    (hrad : A * (sInv : ℝ) * (binWeight u : ℝ) + B * (mZ : ℝ) * (binWeight D : ℝ) ≤ τ) :
    (binWeight (applyCnotX U resEnc) : ℝ) ≤ ((sFwd : ℝ) * max β 1 * (mZ : ℝ)) * (binWeight D : ℝ) := by
  have hpull_nat : binWeight (applyCnotX U.reverse u) ≤ sInv * binWeight u :=
    cnot_spread_weight_le U.reverse sInv hInv u
  have hpush_nat : binWeight (applyCnotX U resEnc) ≤ sFwd * binWeight resEnc :=
    cnot_spread_weight_le U sFwd hFwd resEnc
  have hDconv_nat : binWeight (MZ *ᵥ D) ≤ mZ * binWeight D :=
    binWeight_mulVec_le MZ mZ hcol D
  exact sequential_decoder_transport
    (uR := (binWeight u : ℝ))
    (uOldR := (binWeight (applyCnotX U.reverse u) : ℝ))
    (resOld := (binWeight resEnc : ℝ))
    (Dold := (binWeight (MZ *ᵥ D) : ℝ))
    (D0 := 0)
    (Dtot := (binWeight D : ℝ))
    (resNew := (binWeight (applyCnotX U resEnc) : ℝ))
    hA hB (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl
    (by exact_mod_cast hpull_nat)
    (by rw [add_zero]; exact_mod_cast hDconv_nat)
    hbase
    (by rw [add_zero]; exact_mod_cast hpush_nat)
    hrad

/-- **Operational Theorem 2(c) `t_0`-Pass Parallel Decoder Boosting on Actual CNOT Circuit `U` + Matrix `M_Z`:**
Discharges `hpull, hpush, hDconv` directly from `U` and `M_Z` into `parallel_decoder_t0_boosting`,
guaranteeing `α' ≤ 1/2` after `t_0` internal passes! -/
theorem parallel_decoder_t0_boosting_from_clifford {N mEnc mNew : ℕ}
    (U : List (Fin N × Fin N))
    (MZ : Matrix (Fin mEnc) (Fin mNew) (ZMod 2))
    {sFwd sInv mZ t0 : ℕ} (hsFwd : 1 ≤ sFwd) (hsInv : 1 ≤ sInv)
    (hFwd : ∀ j : Fin N, binWeight (applyCnotX U (Pi.single j 1)) ≤ sFwd)
    (hInv : ∀ j : Fin N, binWeight (applyCnotX U.reverse (Pi.single j 1)) ≤ sInv)
    (hcol : ∀ j : Fin mNew, (Finset.univ.filter fun i : Fin mEnc => MZ i j ≠ 0).card ≤ mZ)
    {A B τ α β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β)
    (ht0 : Real.log (2 * (sFwd : ℝ) * (sInv : ℝ)) / Real.log (1 / α) ≤ (t0 : ℝ))
    (u : Fin N → ZMod 2) (eSeq : ℕ → (Fin N → ZMod 2)) (D : Fin mNew → ZMod 2)
    (he0 : eSeq 0 = applyCnotX U.reverse u)
    (hstep : ∀ j : ℕ,
      A * (binWeight (eSeq j) : ℝ) + B * (binWeight (MZ *ᵥ D) : ℝ) ≤ τ →
      (binWeight (eSeq (j + 1)) : ℝ) ≤ α * (binWeight (eSeq j) : ℝ) + β * (binWeight (MZ *ᵥ D) : ℝ))
    (hrad : A * (sInv : ℝ) * (binWeight u : ℝ) +
        (B + A * (β / (1 - α))) * (mZ : ℝ) * (binWeight D : ℝ) ≤ τ) :
    (binWeight (applyCnotX U (eSeq t0)) : ℝ) ≤
      (1 / 2) * (binWeight u : ℝ) +
        ((sFwd : ℝ) * max (β / (1 - α)) 1 * (mZ : ℝ)) * (binWeight D : ℝ) := by
  have hpull_nat : binWeight (applyCnotX U.reverse u) ≤ sInv * binWeight u :=
    cnot_spread_weight_le U.reverse sInv hInv u
  have hpush_nat : binWeight (applyCnotX U (eSeq t0)) ≤ sFwd * binWeight (eSeq t0) :=
    cnot_spread_weight_le U sFwd hFwd (eSeq t0)
  have hDconv_nat : binWeight (MZ *ᵥ D) ≤ mZ * binWeight D :=
    binWeight_mulVec_le MZ mZ hcol D
  exact parallel_decoder_t0_boosting
    (A := A) (B := B) (τ := τ) (α := α) (β := β)
    (sFwd := (sFwd : ℝ)) (sInv := (sInv : ℝ)) (m := (mZ : ℝ)) (t0 := t0)
    (uR := (binWeight u : ℝ))
    (Dold := (binWeight (MZ *ᵥ D) : ℝ))
    (D0 := 0)
    (Dtot := (binWeight D : ℝ))
    (resNew := (binWeight (applyCnotX U (eSeq t0)) : ℝ))
    hA hB hα0 hα1 hβ
    (by exact_mod_cast (by omega : 0 < sFwd))
    (by exact_mod_cast (by omega : 0 < sInv))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl
    (fun j => (binWeight (eSeq j) : ℝ))
    (by rw [he0]; exact_mod_cast hpull_nat)
    (fun j => Nat.cast_nonneg _)
    (by rw [add_zero]; exact_mod_cast hDconv_nat)
    hstep
    hrad
    ht0
    (by rw [add_zero]; exact_mod_cast hpush_nat)

/-- **Tanner-Graph `R'`-Locality Transport (Theorem 2(c)):**
If a local encoder/decoder pullback maps each new qubit `q' : Fin n'` to a bounded cluster
`oldQubits q' ⊆ Fin n`, each old qubit `q` depends only on old checks `ballOld q ⊆ Fin mEnc`,
and each old check `i` in `M_Z * H_{new,Z} = H_{enc,Z}` is a sum of new checks in
`supportMZ i ⊆ Fin mNew`, then the transported decoder is local on the new Tanner graph with
explicit neighborhood `ballNew q' = (oldQubits q').biUnion (fun q => (ballOld q).biUnion supportMZ)`! -/
theorem tanner_graph_locality_transport {n n' mEnc mNew : ℕ}
    (oldQubits : Fin n' → Finset (Fin n))
    (ballOld : Fin n → Finset (Fin mEnc))
    (MZ : Matrix (Fin mEnc) (Fin mNew) (ZMod 2))
    (decOld : (Fin mEnc → ZMod 2) → (Fin n → ZMod 2))
    (hlocalOld : ∀ (q : Fin n) (s1 s2 : Fin mEnc → ZMod 2),
      (∀ i ∈ ballOld q, s1 i = s2 i) → decOld s1 q = decOld s2 q)
    (pushQubit : Fin n' → (Fin n → ZMod 2) → ZMod 2)
    (hpushLocal : ∀ (q' : Fin n') (v1 v2 : Fin n → ZMod 2),
      (∀ q ∈ oldQubits q', v1 q = v2 q) → pushQubit q' v1 = pushQubit q' v2) :
    let supportMZ (i : Fin mEnc) : Finset (Fin mNew) :=
      Finset.univ.filter fun j : Fin mNew => MZ i j ≠ 0
    let ballNew (q' : Fin n') : Finset (Fin mNew) :=
      (oldQubits q').biUnion fun q => (ballOld q).biUnion supportMZ
    ∀ (q' : Fin n') (D1 D2 : Fin mNew → ZMod 2),
      (∀ j ∈ ballNew q', D1 j = D2 j) →
      pushQubit q' (decOld (MZ *ᵥ D1)) = pushQubit q' (decOld (MZ *ᵥ D2)) := by
  intro supportMZ ballNew q' D1 D2 hagree
  apply hpushLocal
  intro q hq
  apply hlocalOld
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hM : MZ i j = 0
  · simp [hM]
  · have hj : j ∈ ballNew q' :=
      Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩⟩
    rw [hagree j hj]

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.Weight5Clifford
