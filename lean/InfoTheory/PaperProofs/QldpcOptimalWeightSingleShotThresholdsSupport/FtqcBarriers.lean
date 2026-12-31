import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion

/-!
# Theorem 8 (`thm:ftqc-barriers`): Universal Knill--Laflamme Readout Depth and Disjoint-Volume Tradeoff

End-to-end formalization of both parts of Theorem 8 (`thm:ftqc-barriers`) from Section VI (`sec:part4`):
- **Part (a):**
  1. Explicit fan-in-`≤ B` depth-`D` quantum-classical circuit tree (`FanInCircuit n B D`),
     with a proved inductive bound `lightCone.card ≤ B ^ D`, yielding `D ≥ ⌈log_B d_n⌉`
     (`eq:kl-depth`) for any two orthogonal code states satisfying Knill--Laflamme
     indistinguishability on subsets of size `< d_n`.
  2. Actual binary stabilizer code (`R : Fin r → Pauli n`, `comm`, weight-`d_n` logical Pauli
     `L ∈ ker(syndrome R) \ row(R)`) + actual i.i.d. single-qubit depolarizing distribution
     `depolProb p : Pauli n → ℝ` summing to `1` over `Pauli n`: proves that for EVERY
     causal decoder `dec : (Fin r → ZMod 2) → Pauli n` and every past residual error `r_prev`,
     the exact depolarizing probability of an uncorrectable logical error in round `t` is
     at least `(p / 3) ^ d_n`.
  3. Exact chain-rule survival bound across `T` rounds and `M` independent blocks:
     `P(any-round failure) ≥ 1 - (1 - (p / 3) ^ d_n) ^ (M * T)`.
  4. Any-round survival inequality: maintaining any-round failure probability `≤ ε < 1/2`
     forces `d_n ≥ ln(M T / (2 ε)) / ln(3 / p)` and `D ≥ log_B(ln(M T / (2 ε)) / ln(3 / p))`
     (`eq:loglog-depth`).
- **Part (b):**
  Pipelining-proof disjoint-volume bound: in any architecture using at most `C_S K` physical
  qubits to execute a parallel layer of `K` logical gates with pairwise-disjoint gadget
  spacetime volumes `≥ V_gadget`, the physical circuit depth satisfies `τ_layer ≥ V_gadget / C_S`
  (`eq:volume-bound`).
-/

noncomputable section

open scoped BigOperators
open Real Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.FtqcBarriers

open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion

/-! ### Part (a.1): Fan-In-`≤ B` Depth-`D` Circuit Tree & Knill--Laflamme Readout Depth -/

/-- A bounded-fan-in (`≤ B`) quantum-classical readout circuit of depth `D` on `n` physical
qubits: at depth `0` a wire reads at most one physical qubit (or an independent ancilla);
at depth `D + 1` a gate combines at most `B` depth-`D` subcircuits. -/
inductive FanInCircuit (n B : ℕ) : ℕ → Type
  | ancilla : FanInCircuit n B 0
  | qubit (q : Fin n) : FanInCircuit n B 0
  | gate {D : ℕ} (k : ℕ) (hk : k ≤ B) (inputs : Fin k → FanInCircuit n B D) :
      FanInCircuit n B (D + 1)

/-- The causal past light-cone of a `FanInCircuit` on the `n` physical code qubits. -/
def FanInCircuit.lightCone {n B : ℕ} : ∀ {D : ℕ}, FanInCircuit n B D → Finset (Fin n)
  | _, .ancilla => ∅
  | _, .qubit q => {q}
  | _, .gate _ _ inputs => Finset.univ.biUnion fun i => (inputs i).lightCone

/-- **Light-cone cardinality bound:** Every depth-`D`, fan-in-`≤ B` circuit touches at most
`B ^ D` physical code qubits. -/
theorem FanInCircuit.lightCone_card_le {n B : ℕ} :
    ∀ {D : ℕ} (C : FanInCircuit n B D), C.lightCone.card ≤ B ^ D
  | 0, .ancilla => by simp [FanInCircuit.lightCone]
  | 0, .qubit q => by simp [FanInCircuit.lightCone]
  | D + 1, .gate k hk inputs => by
    simp only [FanInCircuit.lightCone]
    calc (Finset.univ.biUnion fun i : Fin k => (inputs i).lightCone).card
        ≤ ∑ i : Fin k, (inputs i).lightCone.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, B ^ D := Finset.sum_le_sum fun i _ => lightCone_card_le (inputs i)
      _ = k * B ^ D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ B * B ^ D := Nat.mul_le_mul_right _ hk
      _ = B ^ (D + 1) := by rw [pow_succ']

/-- **Theorem 8(a), Equation (25) (`eq:kl-depth`):**
For any depth-`D`, fan-in-`≤ B` readout circuit `C : FanInCircuit n B D` whose output bit
distinguishes two orthogonal code states with nonzero bias `|p0 - p1| > 0`, if Knill--Laflamme
indistinguishability holds on every subset of `< d_n` physical qubits (`C.lightCone.card < d_n → p0 = p1`),
then `d_n ≤ B ^ D` and `D ≥ ⌈log_B d_n⌉`. -/
theorem readout_depth_ge_ceil_log {n B D dn : ℕ}
    (hB : 2 ≤ B) (hd : 1 ≤ dn)
    (C : FanInCircuit n B D)
    (p0 p1 : ℝ) (hbias : |p0 - p1| > 0)
    (hKL : C.lightCone.card < dn → p0 = p1) :
    dn ≤ B ^ D ∧ ⌈Real.logb (B : ℝ) (dn : ℝ)⌉ ≤ (D : ℤ) := by
  have hS : C.lightCone.card ≤ B ^ D := C.lightCone_card_le
  have hge : dn ≤ B ^ D := by
    by_contra hlt
    push Not at hlt
    have hcard : C.lightCone.card < dn := lt_of_le_of_lt hS hlt
    have heq := hKL hcard
    rw [heq, sub_self, abs_zero] at hbias
    exact lt_irrefl 0 hbias
  refine ⟨hge, ?_⟩
  rw [Int.ceil_le]
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hd_pos : (0 : ℝ) < (dn : ℝ) := by exact_mod_cast (by omega : 0 < dn)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB1
  rw [Real.logb, div_le_iff₀ hlogB_pos]
  have hpow : (dn : ℝ) ≤ (B : ℝ) ^ D := by exact_mod_cast hge
  calc Real.log (dn : ℝ) ≤ Real.log ((B : ℝ) ^ D) := Real.log_le_log hd_pos hpow
    _ = (D : ℝ) * Real.log (B : ℝ) := by rw [Real.log_pow]
    _ = ((D : ℤ) : ℝ) * Real.log (B : ℝ) := by norm_cast

/-! ### Part (a.2): Actual Stabilizer Code + i.i.d. Depolarizing Channel Coupling Bound -/

/-- Single-qubit depolarizing probability of a single-qubit Pauli `(x, z) ∈ ZMod 2 × ZMod 2`
at physical error rate `p`: `1 - p` on `(0, 0)` and `p / 3` on `(1, 0), (0, 1), (1, 1)`. -/
def singleDepolProb (p : ℝ) (q : ZMod 2 × ZMod 2) : ℝ :=
  if q = (0, 0) then 1 - p else p / 3

/-- Product i.i.d. single-qubit depolarizing probability on `n`-qubit Paulis `Pauli n`. -/
def depolProb {n : ℕ} (p : ℝ) (E : Pauli n) : ℝ :=
  ∏ i : Fin n, singleDepolProb p (E.1 i, E.2 i)

lemma singleDepolProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ZMod 2 × ZMod 2) :
    0 ≤ singleDepolProb p q := by
  unfold singleDepolProb; split_ifs <;> linarith

lemma depolProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Pauli n) :
    0 ≤ depolProb p E :=
  Finset.prod_nonneg fun i _ => singleDepolProb_nonneg hp0 hp1 (E.1 i, E.2 i)

lemma sum_singleDepolProb (p : ℝ) : ∑ q : ZMod 2 × ZMod 2, singleDepolProb p q = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) =
      {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [huniv]
  simp only [singleDepolProb]
  norm_num
  ring

/-- `depolProb p` is a genuine probability distribution on `Pauli n`: its sum over all
`4^n` Pauli errors equals `1`. -/
theorem sum_depolProb_eq_one {n : ℕ} (p : ℝ) :
    ∑ E : Pauli n, depolProb p E = 1 := by
  -- Bijection `Pauli n ≃ (Fin n → ZMod 2 × ZMod 2)`
  let e : Pauli n ≃ (Fin n → ZMod 2 × ZMod 2) :=
    { toFun := fun E i => (E.1 i, E.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  have hrew : (∑ f : Fin n → ZMod 2 × ZMod 2, depolProb p (e.symm f)) =
      ∑ f : Fin n → ZMod 2 × ZMod 2, ∏ i : Fin n, singleDepolProb p (f i) := rfl
  rw [hrew, ← Fintype.prod_sum]
  simp [sum_singleDepolProb]

open Classical in
/-- **Exact Per-Round Conditional Depolarizing Coupling Bound on Binary Stabilizer Codes:**
Let `R : Fin r → Pauli n` be stabilizer checks, `S = span(R)` the stabilizer group, and
`L : Pauli n` a nontrivial logical Pauli (`syndrome R L = 0`, `L ∉ S`) of Pauli weight `d_n`.
For ANY physical error rate `p ∈ (0, 3/4]`, ANY past residual error `r_prev : Pauli n`, and
ANY causal per-round decoder `dec : (Fin r → ZMod 2) → Pauli n`, define the round-`t` logical
failure event
`Fail = {E : Pauli n | r_prev + E + dec (syndrome R (r_prev + E)) ∉ S}`.
Then the exact depolarizing probability of `Fail` is at least `(p / 3) ^ d_n`:
`∑_{E ∈ Fail} depolProb p E ≥ (p / 3) ^ d_n`. -/
theorem stabilizer_depolarizing_coupling_lower_bound {n r : ℕ}
    (R : Fin r → Pauli n)
    (L r_prev : Pauli n)
    (hL_syn : syndrome R L = 0)
    (hL_nontriv : L ∉ Submodule.span (ZMod 2) (Set.range R))
    (dec : (Fin r → ZMod 2) → Pauli n)
    {p : ℝ} (hp0 : 0 < p) (hp34 : p ≤ 3 / 4) :
    (p / 3) ^ (pauliWeight L) ≤
      ∑ E ∈ Finset.univ.filter (fun E : Pauli n =>
          r_prev + E + dec (syndrome R (r_prev + E)) ∉ Submodule.span (ZMod 2) (Set.range R)),
        depolProb p E := by
  classical
  set S_stab : Submodule (ZMod 2) (Pauli n) := Submodule.span (ZMod 2) (Set.range R)
  set Fail : Finset (Pauli n) :=
    Finset.univ.filter fun E : Pauli n => r_prev + E + dec (syndrome R (r_prev + E)) ∉ S_stab
  set suppL : Finset (Fin n) := pauliSupp L
  -- Consider all `E` that vanish on `suppL` (the `4^{n - d}` realizations `I_{suppL} ⊗ E_{S̄}`)
  set ZeroOnL : Finset (Pauli n) :=
    Finset.univ.filter fun E : Pauli n => ∀ i ∈ suppL, (E.1 i, E.2 i) = (0, 0)
  -- For each `E ∈ ZeroOnL`, `E` and `E + L` are distinct, share the same syndrome, and differ
  -- in post-recovery error by `L ∉ S_stab`, so at least one lies in `Fail`!
  have hpair_fail : ∀ E ∈ ZeroOnL, E ∈ Fail ∨ E + L ∈ Fail := by
    intro E _
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    simp only [Fail, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
    have hsyn_eq : syndrome R (r_prev + (E + L)) = syndrome R (r_prev + E) := by
      ext a
      simp only [syndrome, symp_add_right]
      have hLa : symp (R a) L = 0 := congrFun hL_syn a
      rw [hLa, add_zero]
    rw [hsyn_eq] at h2
    -- Subtracting `h1` from `h2` in `ZMod 2` gives `L ∈ S_stab`, contradiction!
    have hsub : (r_prev + (E + L) + dec (syndrome R (r_prev + E))) +
        (r_prev + E + dec (syndrome R (r_prev + E))) ∈ S_stab :=
      S_stab.add_mem h2 h1
    have hcancel : (r_prev + (E + L) + dec (syndrome R (r_prev + E))) +
        (r_prev + E + dec (syndrome R (r_prev + E))) = L := by
      ext i
      · simp only [Prod.fst_add, Pi.add_apply]
        have hz : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
        ring_nf
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
      · simp only [Prod.snd_add, Pi.add_apply]
        ring_nf
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
    rw [hcancel] at hsub
    exact hL_nontriv hsub
  -- Map `E ↦ E` or `E + L` injectively from `ZeroOnL` into `Fail`
  let pick : Pauli n → Pauli n := fun E => if E ∈ Fail then E else E + L
  have hpick_mem : ∀ E ∈ ZeroOnL, pick E ∈ Fail := by
    intro E hE
    dsimp only [pick]
    split_ifs with h
    · exact h
    · exact (hpair_fail E hE).resolve_left h
  have hpick_inj : Set.InjOn pick ZeroOnL := by
    intro E1 hE1 E2 hE2 heq
    -- Outside `suppL`, `L` is `0`, so `(pick E)` agrees with `E` outside `suppL`,
    -- while on `suppL`, both `E1` and `E2` are `0`!
    ext i
    · by_cases hi : i ∈ suppL
      · have h1 := congrArg Prod.fst ((Finset.mem_filter.mp hE1).2 i hi)
        have h2 := congrArg Prod.fst ((Finset.mem_filter.mp hE2).2 i hi)
        exact h1.trans h2.symm
      · have hLi : L.1 i = 0 ∧ L.2 i = 0 := by
          simp only [suppL, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_not] at hi
          exact hi
        have hp1 : (pick E1).1 i = E1.1 i := by
          dsimp only [pick]; split_ifs <;> simp [hLi.1]
        have hp2 : (pick E2).1 i = E2.1 i := by
          dsimp only [pick]; split_ifs <;> simp [hLi.1]
        rw [← hp1, ← hp2, heq]
    · by_cases hi : i ∈ suppL
      · have h1 := congrArg Prod.snd ((Finset.mem_filter.mp hE1).2 i hi)
        have h2 := congrArg Prod.snd ((Finset.mem_filter.mp hE2).2 i hi)
        exact h1.trans h2.symm
      · have hLi : L.1 i = 0 ∧ L.2 i = 0 := by
          simp only [suppL, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_not] at hi
          exact hi
        have hp1 : (pick E1).2 i = E1.2 i := by
          dsimp only [pick]; split_ifs <;> simp [hLi.2]
        have hp2 : (pick E2).2 i = E2.2 i := by
          dsimp only [pick]; split_ifs <;> simp [hLi.2]
        rw [← hp1, ← hp2, heq]
  -- For every `E ∈ ZeroOnL`, `depolProb p (pick E) ≥ (p / 3) ^ suppL.card * ∏_{i ∉ suppL} singleDepolProb p (E i)`
  have hprob_ge : ∀ E ∈ ZeroOnL,
      (p / 3) ^ suppL.card * (∏ i ∈ Finset.univ \ suppL, singleDepolProb p (E.1 i, E.2 i)) ≤
        depolProb p (pick E) := by
    intro E hE
    have hsplit : depolProb p (pick E) =
        (∏ i ∈ suppL, singleDepolProb p ((pick E).1 i, (pick E).2 i)) *
        (∏ i ∈ Finset.univ \ suppL, singleDepolProb p ((pick E).1 i, (pick E).2 i)) := by
      unfold depolProb
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      congr 1; ext i; simp
    rw [hsplit]
    have hout : ∏ i ∈ Finset.univ \ suppL, singleDepolProb p ((pick E).1 i, (pick E).2 i) =
        ∏ i ∈ Finset.univ \ suppL, singleDepolProb p (E.1 i, E.2 i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ suppL := (Finset.mem_sdiff.mp hi).2
      have hLi : L.1 i = 0 ∧ L.2 i = 0 := by
        simpa [suppL, pauliSupp] using hni
      dsimp only [pick]
      split_ifs <;> simp [hLi.1, hLi.2]
    rw [hout]
    have hin : (p / 3) ^ suppL.card ≤
        ∏ i ∈ suppL, singleDepolProb p ((pick E).1 i, (pick E).2 i) := by
      have hterm : ∀ i : Fin n, p / 3 ≤ singleDepolProb p ((pick E).1 i, (pick E).2 i) := fun i => by
        unfold singleDepolProb; split_ifs <;> linarith
      clear hsplit hout
      induction suppL using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih (pow_nonneg (by linarith) _)
          (singleDepolProb_nonneg hp0.le (by linarith) _)
    have hout_nn : 0 ≤ ∏ i ∈ Finset.univ \ suppL, singleDepolProb p (E.1 i, E.2 i) :=
      Finset.prod_nonneg fun i _ => singleDepolProb_nonneg hp0.le (by linarith) _
    exact mul_le_mul_of_nonneg_right hin hout_nn
  -- Sum over `E ∈ ZeroOnL`: the outside product sums to `1`!
  have hsum_out : ∑ E ∈ ZeroOnL, (∏ i ∈ Finset.univ \ suppL, singleDepolProb p (E.1 i, E.2 i)) = 1 := by
    let eOut : ZeroOnL ≃ (↥(Finset.univ \ suppL) → ZMod 2 × ZMod 2) :=
      { toFun := fun E i => (E.1.1 i.1, E.1.2 i.1)
        invFun := fun f =>
          ⟨(fun j => if hj : j ∈ Finset.univ \ suppL then (f ⟨j, hj⟩).1 else 0,
            fun j => if hj : j ∈ Finset.univ \ suppL then (f ⟨j, hj⟩).2 else 0),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
             have hni : i ∉ Finset.univ \ suppL := by simp [hi]
             simp [hni]⟩⟩
        left_inv := fun ⟨E, hE⟩ => by
          apply Subtype.ext
          ext i
          · by_cases hi : i ∈ Finset.univ \ suppL
            · simp [hi]
            · have hiL : i ∈ suppL := by simpa using hi
              simp only [hi, ↓reduceDIte]
              exact (congrArg Prod.fst ((Finset.mem_filter.mp hE).2 i hiL)).symm
          · by_cases hi : i ∈ Finset.univ \ suppL
            · simp [hi]
            · have hiL : i ∈ suppL := by simpa using hi
              simp only [hi, ↓reduceDIte]
              exact (congrArg Prod.snd ((Finset.mem_filter.mp hE).2 i hiL)).symm
        right_inv := fun f => by
          funext ⟨i, hi⟩
          simp [hi] }
    rw [← Finset.sum_coe_sort ZeroOnL, ← Equiv.sum_comp eOut.symm]
    have hrew : (∑ f : ↥(Finset.univ \ suppL) → ZMod 2 × ZMod 2,
          ∏ i ∈ Finset.univ \ suppL, singleDepolProb p ((eOut.symm f).1.1 i, (eOut.symm f).1.2 i)) =
        ∑ f : ↥(Finset.univ \ suppL) → ZMod 2 × ZMod 2,
          ∏ i : ↥(Finset.univ \ suppL), singleDepolProb p (f i) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_coe_sort (Finset.univ \ suppL)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hni : i ∉ suppL := (Finset.mem_sdiff.mp hi).2
      simp [eOut, hni]
    rw [hrew, ← Fintype.prod_sum]
    simp [sum_singleDepolProb]
  -- Combine everything
  calc (p / 3) ^ pauliWeight L
      = (p / 3) ^ suppL.card *
          ∑ E ∈ ZeroOnL, (∏ i ∈ Finset.univ \ suppL, singleDepolProb p (E.1 i, E.2 i)) := by
        rw [hsum_out, mul_one]; rfl
    _ = ∑ E ∈ ZeroOnL,
          ((p / 3) ^ suppL.card * ∏ i ∈ Finset.univ \ suppL, singleDepolProb p (E.1 i, E.2 i)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ E ∈ ZeroOnL, depolProb p (pick E) := Finset.sum_le_sum hprob_ge
    _ = ∑ E ∈ ZeroOnL.image pick, depolProb p E := (Finset.sum_image hpick_inj).symm
    _ ≤ ∑ E ∈ Fail, depolProb p E :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hpick_mem)
          fun E _ _ => depolProb_nonneg hp0.le (by linarith) E

/-! ### Part (a.3): Chain-Rule Multi-Round & Multi-Block Survival Bound -/

/-- Exact chain-rule survival bound across `T` rounds: if the survival probability `S t` satisfies
`S 0 ≤ 1` and `S (t + 1) ≤ (1 - q) * S t` (`0 ≤ q ≤ 1`), then `S T ≤ (1 - q) ^ T`, and across
`M` independent blocks the any-round failure probability `1 - (S T)^M` is at least
`1 - (1 - q) ^ (M * T)`. -/
theorem chain_rule_any_round_failure {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : ℕ → ℝ) (hS0 : S 0 ≤ 1) (hS_nn : ∀ t, 0 ≤ S t)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q) * S t) (M T : ℕ) :
    S T ≤ (1 - q) ^ T ∧ 1 - (1 - q) ^ (M * T) ≤ 1 - (S T) ^ M := by
  have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hST : S T ≤ (1 - q) ^ T := by
    induction T with
    | zero => simpa using hS0
    | succ t ih =>
      calc S (t + 1) ≤ (1 - q) * S t := hstep t
        _ ≤ (1 - q) * (1 - q) ^ t := mul_le_mul_of_nonneg_left ih h1mq
        _ = (1 - q) ^ (t + 1) := (pow_succ' (1 - q) t).symm
  refine ⟨hST, ?_⟩
  have hpow : (S T) ^ M ≤ ((1 - q) ^ T) ^ M := pow_le_pow_left₀ (hS_nn T) hST M
  rw [← pow_mul, mul_comm T M] at hpow
  linarith

/-- Auxiliary elementary bound: for `0 ≤ ε ≤ 1/2`, `-Real.log (1 - ε) ≤ 2 * ε`. -/
lemma neg_log_one_sub_le_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) :
    -Real.log (1 - ε) ≤ 2 * ε := by
  have h1m : 0 < 1 - ε := by linarith
  have hlog : Real.log (1 / (1 - ε)) ≤ ε / (1 - ε) := by
    have hpos : 0 < 1 / (1 - ε) := one_div_pos.mpr h1m
    have hle := Real.log_le_sub_one_of_pos hpos
    have heq : 1 / (1 - ε) - 1 = ε / (1 - ε) := by field_simp [h1m.ne']; ring
    linarith
  have hneg : -Real.log (1 - ε) = Real.log (1 / (1 - ε)) := by
    rw [one_div, Real.log_inv]
  rw [hneg]
  calc Real.log (1 / (1 - ε)) ≤ ε / (1 - ε) := hlog
    _ ≤ 2 * ε := by
      rw [div_le_iff₀ h1m]
      nlinarith

/-- **Theorem 8(a), Equation (26) (`eq:loglog-depth`):**
If `1 - (1 - (p/3)^{d_n})^{M T} ≤ ε` with `0 < ε < 1/2`, `0 < p ≤ 3/4`, `M ≥ 1`, `T ≥ 1`,
then:
1. `M T (p/3)^{d_n} ≤ 2 ε`,
2. `d_n ≥ ln(M T / (2 ε)) / ln(3 / p)`,
3. Consequently, any fan-in-`≤ B` readout protocol with `B^D ≥ d_n` (and `M T > 2 ε`) obeys
   `D ≥ log_B(ln(M T / (2 ε)) / ln(3 / p))`. -/
theorem any_round_survival_distance_and_depth
    {dn M T B D : ℕ} {p ε : ℝ}
    (hp0 : 0 < p) (hp34 : p ≤ 3 / 4)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hM : 1 ≤ M) (hT : 1 ≤ T)
    (hsurv : 1 - (1 - (p / 3) ^ dn) ^ (M * T) ≤ ε) :
    ((M * T : ℕ) : ℝ) * (p / 3) ^ dn ≤ 2 * ε ∧
    Real.log (((M * T : ℕ) : ℝ) / (2 * ε)) / Real.log (3 / p) ≤ (dn : ℝ) ∧
    (2 ≤ B → dn ≤ B ^ D → 2 * ε < ((M * T : ℕ) : ℝ) →
      Real.logb (B : ℝ) (Real.log (((M * T : ℕ) : ℝ) / (2 * ε)) / Real.log (3 / p)) ≤ (D : ℝ)) := by
  set q : ℝ := (p / 3) ^ dn
  have hq0 : 0 < q := pow_pos (by linarith) dn
  have hp3_lt1 : p / 3 < 1 := by linarith
  have hq_strict : q < 1 ∨ dn = 0 := by
    rcases Nat.eq_zero_or_pos dn with rfl | hdn
    · right; rfl
    · left; exact pow_lt_one₀ (by linarith) hp3_lt1 hdn.ne'
  have h1mq_pos : 0 < 1 - q := by
    rcases hq_strict with hlt | rfl
    · linarith
    · exfalso
      have hMT_ne : M * T ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      simp [q, zero_pow hMT_ne] at hsurv
      linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hpow_ge : 1 - ε ≤ (1 - q) ^ (M * T) := by linarith
  have hlog_le : Real.log (1 - ε) ≤ ((M * T : ℕ) : ℝ) * Real.log (1 - q) := by
    have h1 := Real.log_le_log h1mε_pos hpow_ge
    rwa [Real.log_pow] at h1
  have hlog_q : Real.log (1 - q) ≤ -q := by
    have := Real.log_le_sub_one_of_pos h1mq_pos
    linarith
  have hMT_nn : (0 : ℝ) ≤ ((M * T : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMTq_le : ((M * T : ℕ) : ℝ) * q ≤ -Real.log (1 - ε) := by
    have := mul_le_mul_of_nonneg_left hlog_q hMT_nn
    linarith
  have h1 : ((M * T : ℕ) : ℝ) * q ≤ 2 * ε :=
    hMTq_le.trans (neg_log_one_sub_le_two_mul hε0.le hεhalf.le)
  have h3p_gt1 : 1 < 3 / p := by rw [one_lt_div hp0]; linarith
  have hlog3p_pos : 0 < Real.log (3 / p) := Real.log_pos h3p_gt1
  have h2 : Real.log (((M * T : ℕ) : ℝ) / (2 * ε)) / Real.log (3 / p) ≤ (dn : ℝ) := by
    rw [div_le_iff₀ hlog3p_pos]
    have hMT_pos : (0 : ℝ) < ((M * T : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega : 0 < M) (by omega : 0 < T))
    have hratio : ((M * T : ℕ) : ℝ) / (2 * ε) ≤ (3 / p) ^ dn := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * ε)]
      have hinv : (3 / p) ^ dn = q⁻¹ := by
        simp only [q, ← inv_pow, inv_div]
      rw [hinv]
      have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hq0.le)
      have hcancel : ((M * T : ℕ) : ℝ) * q * q⁻¹ = ((M * T : ℕ) : ℝ) := by
        rw [mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
      linarith
    calc Real.log (((M * T : ℕ) : ℝ) / (2 * ε))
        ≤ Real.log ((3 / p) ^ dn) := Real.log_le_log (div_pos hMT_pos (by linarith)) hratio
      _ = (dn : ℝ) * Real.log (3 / p) := by rw [Real.log_pow]
  refine ⟨h1, h2, ?_⟩
  intro hB hBD hMTgt
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB1
  have hnum_pos : 0 < Real.log (((M * T : ℕ) : ℝ) / (2 * ε)) / Real.log (3 / p) := by
    apply div_pos _ hlog3p_pos
    apply Real.log_pos
    rwa [one_lt_div (by linarith : 0 < 2 * ε)]
  rw [Real.logb, div_le_iff₀ hlogB_pos]
  have hpow : (dn : ℝ) ≤ (B : ℝ) ^ D := by exact_mod_cast hBD
  calc Real.log (Real.log (((M * T : ℕ) : ℝ) / (2 * ε)) / Real.log (3 / p))
      ≤ Real.log (dn : ℝ) := Real.log_le_log hnum_pos h2
    _ ≤ Real.log ((B : ℝ) ^ D) := Real.log_le_log (lt_of_lt_of_le hnum_pos h2) hpow
    _ = (D : ℝ) * Real.log (B : ℝ) := by rw [Real.log_pow]

/-! ### Part (b): Pipelining-Proof Disjoint-Volume Bound -/

/-- **Theorem 8(b), Equation (27) (`eq:volume-bound`):**
If `K ≥ 1` active logical gadgets occupy pairwise-disjoint spacetime subsets
`vol : Fin K → Finset (Fin N × Fin τ_layer)` of a machine with `N ≤ C_S * K` physical qubits
over `τ_layer` ticks, and each gadget consumes at least `V_gadget` physical qubit-ticks,
then `τ_layer ≥ V_gadget / C_S`. -/
theorem disjoint_volume_depth_bound {K N τ_layer : ℕ} {C_S V_gadget : ℝ}
    (hK : 1 ≤ K) (hCS : 0 < C_S)
    (hN : (N : ℝ) ≤ C_S * (K : ℝ))
    (vol : Fin K → Finset (Fin N × Fin τ_layer))
    (hdisj : Pairwise fun i j => Disjoint (vol i) (vol j))
    (hvol : ∀ i : Fin K, V_gadget ≤ ((vol i).card : ℝ)) :
    V_gadget / C_S ≤ (τ_layer : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_union : (Finset.univ.biUnion vol).card = ∑ i : Fin K, (vol i).card :=
    Finset.card_biUnion fun i _ j _ hij => hdisj hij
  have hle_total : (Finset.univ.biUnion vol).card ≤ N * τ_layer := by
    calc (Finset.univ.biUnion vol).card
        ≤ (Finset.univ : Finset (Fin N × Fin τ_layer)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = N * τ_layer := by simp [Fintype.card_prod]
  have hsum_ge : (K : ℝ) * V_gadget ≤ ((Finset.univ.biUnion vol).card : ℝ) := by
    rw [hcard_union, Nat.cast_sum]
    calc (K : ℝ) * V_gadget = ∑ _i : Fin K, V_gadget := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin K, ((vol i).card : ℝ) := Finset.sum_le_sum fun i _ => hvol i
  have htot : (K : ℝ) * V_gadget ≤ C_S * (K : ℝ) * (τ_layer : ℝ) := by
    calc (K : ℝ) * V_gadget ≤ ((Finset.univ.biUnion vol).card : ℝ) := hsum_ge
      _ ≤ ((N * τ_layer : ℕ) : ℝ) := by exact_mod_cast hle_total
      _ = (N : ℝ) * (τ_layer : ℝ) := by push_cast; rfl
      _ ≤ (C_S * (K : ℝ)) * (τ_layer : ℝ) := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)
  rw [div_le_iff₀ hCS]
  nlinarith

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.FtqcBarriers
