import InfoTheory.Problems.QuantumLdpcRateDistance
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weighted quantum and classical deletion rounds (`lem:quantum-deletion`, `lem:classical-est`)

This module defines binary symplectic Pauli vectors `(x, z) : (Fin m → ZMod 2) × (Fin m → ZMod 2)`,
pure CSS check rows, site costs, and proves:
1. `lem_quantum_deletion`: `T` rounds of Operation A (delete zero-syndrome light bad sites)
   vs. Operation B (pivot-delete unit-syndrome light bad sites with cost transfer), keeping
   check weight `≤ w`, dimension `k`, purity (in CSS case), and logical cost `≥ d`.
2. `lem_classical_est`: `T` rounds of light weight-`1` column deletion + `IncidenceMoore`
   yield `3 K ≤ (w - 2) p + 4 E + 2 n / T`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion

open InfoTheory.Problems.QuantumLdpcRateDistance

/-- Binary symplectic representation of an `m`-qubit Pauli operator (modulo phase). -/
abbrev Pauli (m : ℕ) : Type := (Fin m → ZMod 2) × (Fin m → ZMod 2)

/-- Binary symplectic inner product on `m` qubits. -/
def symp {m : ℕ} (u v : Pauli m) : ZMod 2 :=
  u.1 ⬝ᵥ v.2 + u.2 ⬝ᵥ v.1

theorem symp_comm {m : ℕ} (u v : Pauli m) : symp u v = symp v u := by
  simp only [symp, dotProduct_comm, add_comm]

theorem symp_self {m : ℕ} (u : Pauli m) : symp u u = 0 := by
  simp only [symp, dotProduct_comm u.2 u.1]
  exact CharTwo.add_self_eq_zero _

theorem symp_add_left {m : ℕ} (u₁ u₂ v : Pauli m) :
    symp (u₁ + u₂) v = symp u₁ v + symp u₂ v := by
  simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

theorem symp_add_right {m : ℕ} (u v₁ v₂ : Pauli m) :
    symp u (v₁ + v₂) = symp u v₁ + symp u v₂ := by
  rw [symp_comm, symp_add_left, symp_comm v₁, symp_comm v₂]

theorem symp_smul_left {m : ℕ} (a : ZMod 2) (u v : Pauli m) :
    symp (a • u) v = a * symp u v := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

theorem symp_smul_right {m : ℕ} (a : ZMod 2) (u v : Pauli m) :
    symp u (a • v) = a * symp u v := by
  rw [symp_comm, symp_smul_left, symp_comm]

theorem symp_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Pauli m) (v : Pauli m) :
    symp (∑ i ∈ s, f i) v = ∑ i ∈ s, symp (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, symp_add_left, ih, Finset.sum_insert ha]

theorem symp_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (u : Pauli m) (f : ι → Pauli m) :
    symp u (∑ i ∈ s, f i) = ∑ i ∈ s, symp u (f i) := by
  rw [symp_comm, symp_sum_left]
  exact Finset.sum_congr rfl fun i _ => symp_comm _ _

/-- Support of a Pauli operator as a subset of qubit coordinates. -/
def pauliSupp {m : ℕ} (u : Pauli m) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => u.1 i ≠ 0 ∨ u.2 i ≠ 0

theorem pauliSupp_add_subset {m : ℕ} (u v : Pauli m) :
    pauliSupp (u + v) ⊆ pauliSupp u ∪ pauliSupp v := by
  intro i hi
  simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.mem_union] at hi ⊢
  by_contra h
  push_neg at h
  rcases hi with h1 | h2
  · exact h1 (by simp [h.1.1, h.2.1])
  · exact h2 (by simp [h.1.2, h.2.2])

/-- Hamming weight of a Pauli operator. -/
def pauliWeight {m : ℕ} (u : Pauli m) : ℕ := (pauliSupp u).card

/-- Cost of a Pauli operator under positive site costs `c`. -/
def pauliCost {m : ℕ} (c : Fin m → ℝ) (u : Pauli m) : ℝ :=
  ∑ i ∈ pauliSupp u, c i

theorem pauliCost_add_le {m : ℕ} {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (u v : Pauli m) :
    pauliCost c (u + v) ≤ pauliCost c u + pauliCost c v := by
  calc pauliCost c (u + v)
      ≤ ∑ i ∈ pauliSupp u ∪ pauliSupp v, c i :=
        Finset.sum_le_sum_of_subset_of_nonneg (pauliSupp_add_subset u v) (fun i _ _ => hc i)
    _ ≤ pauliCost c u + pauliCost c v := by
        unfold pauliCost
        have h := Finset.sum_union_inter (s₁ := pauliSupp u) (s₂ := pauliSupp v) (f := c)
        have hnn : 0 ≤ ∑ i ∈ pauliSupp u ∩ pauliSupp v, c i :=
          Finset.sum_nonneg fun i _ => hc i
        linarith

/-- Helper: if `(px, pz) ≠ 0` and `rx * pz + rz * px = 0` over `ZMod 2`, then
`(rx, rz) = (0, 0)` or `(rx, rz) = (px, pz)`. -/
private theorem zmod2_pair_eq_of_symp_zero {px pz rx rz : ZMod 2}
    (hp : (px, pz) ≠ 0) (h0 : rx * pz + rz * px = 0) :
    (rx = 0 ∧ rz = 0) ∨ (rx = px ∧ rz = pz) := by
  fin_cases px <;> fin_cases pz <;> fin_cases rx <;> fin_cases rz
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd (Prod.ext rfl rfl) hp
    | (exfalso; revert h0; decide)

/-- Single-site Pauli operator at coordinate `i` with label `(px, pz) : ZMod 2 × ZMod 2`. -/
def singlePauli {m : ℕ} (i : Fin m) (p : ZMod 2 × ZMod 2) : Pauli m :=
  (Pi.single i p.1, Pi.single i p.2)

theorem pauliSupp_single_of_ne {m : ℕ} (i : Fin m) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    pauliSupp (singlePauli i p) = {i} := by
  ext j
  simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, singlePauli,
    Pi.single_apply, Finset.mem_singleton]
  constructor
  · rintro (h | h) <;> by_contra hne <;> simp [hne] at h
  · rintro rfl
    simp only [ite_true]
    by_contra hall
    push_neg at hall
    exact hp (Prod.ext hall.1 hall.2)

theorem symp_single {m : ℕ} (u : Pauli m) (i : Fin m) (p : ZMod 2 × ZMod 2) :
    symp u (singlePauli i p) = u.1 i * p.2 + u.2 i * p.1 := by
  simp [symp, singlePauli, dotProduct, Pi.single_apply]

/-- A Pauli row is pure (`X`-only or `Z`-only). -/
def IsPure {m : ℕ} (u : Pauli m) : Prop := u.1 = 0 ∨ u.2 = 0

/-- Syndrome vector of a Pauli `v` with respect to checks `R : Fin s → Pauli m`. -/
def syndrome {m s : ℕ} (R : Fin s → Pauli m) (v : Pauli m) : Fin s → ZMod 2 :=
  fun a => symp (R a) v

/-- Syndrome-incidence matrix of checks `R` against Pauli errors `ε : Fin l → Pauli m`. -/
def syndromeMatrix {m s l : ℕ} (R : Fin s → Pauli m) (ε : Fin l → Pauli m) :
    Matrix (Fin s) (Fin l) (ZMod 2) :=
  fun a e => symp (R a) (ε e)

/-- A valid weighted stabilizer code state during deletion rounds. -/
structure StabState (w : ℕ) (d : ℝ) (css : Bool) where
  m : ℕ
  s : ℕ
  R : Fin s → Pauli m
  c : Fin m → ℝ
  c_pos : ∀ i, 0 < c i
  li : LinearIndependent (ZMod 2) R
  comm : ∀ a b, symp (R a) (R b) = 0
  row_wt : ∀ a, pauliWeight (R a) ≤ w
  pure_ok : css = true → ∀ a, IsPure (R a)
  dist_ok : ∀ v : Pauli m, syndrome R v = 0 →
    v ∉ Submodule.span (ZMod 2) (Set.range R) → d ≤ pauliCost c v

/-- Total site cost of a stabilizer code state. -/
def StabState.totalCost {w : ℕ} {d : ℝ} {css : Bool} (st : StabState w d css) : ℝ :=
  ∑ i : Fin st.m, st.c i

/-- A site `i` is light-good if `c i ≤ M` and every nonidentity single-site Pauli at `i`
has syndrome weight at least `2`. -/
def StabState.IsLightGood {w : ℕ} {d : ℝ} {css : Bool} (st : StabState w d css)
    (M : ℝ) (i : Fin st.m) : Prop :=
  st.c i ≤ M ∧ ∀ p : ZMod 2 × ZMod 2, p ≠ 0 → 2 ≤ binWeight (syndrome st.R (singlePauli i p))

/-- In a CSS code, if some nonidentity single-site Pauli has syndrome weight `< 2`,
then a pure one (`(1, 0)` or `(0, 1)`) already does. -/
theorem css_bad_admits_pure {m s : ℕ} (R : Fin s → Pauli m) (hpure : ∀ a, IsPure (R a))
    (i : Fin m) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    ∃ q : ZMod 2 × ZMod 2, q ≠ 0 ∧ (q.1 = 0 ∨ q.2 = 0) ∧
      binWeight (syndrome R (singlePauli i q)) ≤ binWeight (syndrome R (singlePauli i p)) := by
  have hp_cases : p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
    obtain ⟨x, z⟩ := p
    fin_cases x <;> fin_cases z
    · exact absurd rfl hp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  rcases hp_cases with rfl | rfl | rfl
  · exact ⟨(1, 0), by decide, Or.inr rfl, le_rfl⟩
  · exact ⟨(0, 1), by decide, Or.inl rfl, le_rfl⟩
  · refine ⟨(1, 0), by decide, Or.inr rfl, ?_⟩
    unfold binWeight
    refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single] at ha ⊢
    simp only [mul_zero, zero_add, mul_one] at ha
    rcases hpure a with h0 | h0
    · simp only [mul_one, h0, Pi.zero_apply, zero_add, add_zero] at ha ⊢; exact ha
    · exfalso; simp [h0] at ha

/-- **Helper: single round of Operation A or B** on a `StabState`.
Given `b` light bad sites, produces a new state with strictly fewer qubits, same dimension
`m - s`, `s' ≤ s`, total cost `≤ (w + 1) * old total cost`, and at least `m_del` sites removed
with `b ≤ (w + 1) * m_del`. -/
theorem quantum_deletion_step {w : ℕ} {d M : ℝ} {css : Bool}
    (hw : 3 ≤ w) (hMd : M < d)
    (st : StabState w d css)
    (bad : Finset (Fin st.m))
    (hbad : ∀ i ∈ bad, st.c i ≤ M ∧
      ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ binWeight (syndrome st.R (singlePauli i p)) ≤ 1)
    (hbad_ne : bad.Nonempty) :
    ∃ st' : StabState w d css,
      st'.m < st.m ∧
      st'.s ≤ st.s ∧
      st'.m + st.s = st.m + st'.s ∧
      st'.totalCost ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost ∧
      bad.card ≤ (w + 1) * (st.m - st'.m) := by
  classical
  let S : Submodule (ZMod 2) (Pauli st.m) := Submodule.span (ZMod 2) (Set.range st.R)
  have hmem_S : ∀ v : Pauli st.m, syndrome st.R v = 0 → pauliCost st.c v < d → v ∈ S := by
    intro v hs hlt
    by_contra hnot
    linarith [st.dist_ok v hs hnot]
  -- Partition `bad` into `U0` (syndrome wt 0) and `U1` (syndrome wt 1)
  let U0 := bad.filter fun i =>
    ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ binWeight (syndrome st.R (singlePauli i p)) = 0
  let U1 := bad \ U0
  have hpart : U0.card + U1.card = bad.card := by
    change U0.card + (bad \ U0).card = bad.card
    have hsub : U0 ⊆ bad := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  -- Pure choice helper for each site `i` in `bad`
  have hex_p : ∀ i ∈ bad, ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧
      (css = true → p.1 = 0 ∨ p.2 = 0) ∧
      binWeight (syndrome st.R (singlePauli i p)) ≤ 1 := by
    intro i hi
    obtain ⟨_, p, hp, hwt⟩ := hbad i hi
    by_cases hcss : css = true
    · obtain ⟨q, hq, hqp, hle⟩ := css_bad_admits_pure st.R (st.pure_ok hcss) i hp
      exact ⟨q, hq, fun _ => hqp, hle.trans hwt⟩
    · exact ⟨p, hp, fun h => absurd h hcss, hwt⟩
  -- For `U1`, pick a representative set `W ⊆ U1` with distinct pivot rows and `U1.card ≤ w * W.card`
  have hW_ex : ∃ (W : Finset (Fin st.m)) (piv : W → Fin st.s) (pOf : W → ZMod 2 × ZMod 2),
      W ⊆ U1 ∧
      Function.Injective piv ∧
      (∀ i : W, pOf i ≠ 0) ∧
      (∀ i : W, css = true → (pOf i).1 = 0 ∨ (pOf i).2 = 0) ∧
      (∀ i : W, ∀ a : Fin st.s, symp (st.R a) (singlePauli i.val (pOf i)) =
        if a = piv i then 1 else 0) ∧
      U1.card ≤ w * W.card := by
    -- Pick for each `i ∈ U1` a Pauli `p_i` and its unique pivot row `a_i`
    have h1 : ∀ i ∈ U1, ∃ (p : ZMod 2 × ZMod 2) (a : Fin st.s),
        p ≠ 0 ∧ (css = true → p.1 = 0 ∨ p.2 = 0) ∧
        (∀ b : Fin st.s, symp (st.R b) (singlePauli i p) = if b = a then 1 else 0) := by
      intro i hi
      have hi_bad : i ∈ bad := (Finset.mem_sdiff.mp hi).1
      have hi_n0 : i ∉ U0 := (Finset.mem_sdiff.mp hi).2
      obtain ⟨p, hp, hpure, hwt⟩ := hex_p i hi_bad
      have hne0 : binWeight (syndrome st.R (singlePauli i p)) ≠ 0 := by
        intro h0
        exact hi_n0 (Finset.mem_filter.mpr ⟨hi_bad, p, hp, h0⟩)
      have h1' : binWeight (syndrome st.R (singlePauli i p)) = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1'
      refine ⟨p, a, hp, hpure, fun b => ?_⟩
      by_cases hba : b = a
      · subst hba
        have hm : b ∈ Finset.univ.filter fun x => syndrome st.R (singlePauli i p) x ≠ 0 := by
          rw [ha]; exact Finset.mem_singleton_self _
        have hnz : symp (st.R b) (singlePauli i p) ≠ 0 := (Finset.mem_filter.mp hm).2
        simp only [ite_true]
        have hz2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz => by
          have hlt := z.val_lt
          have hv : z.val ≠ 0 := fun hv => hz (by
            have := ZMod.natCast_zmod_val z; rw [hv] at this; simpa using this.symm)
          have h1 : z.val = 1 := by omega
          exact (ZMod.natCast_zmod_val z).symm.trans (by simp [h1])
        exact hz2 _ hnz
      · simp only [hba, ite_false]
        by_contra hnz
        have hm : b ∈ Finset.univ.filter fun x => syndrome st.R (singlePauli i p) x ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
        rw [ha, Finset.mem_singleton] at hm
        exact hba hm
    let pFn : U1 → ZMod 2 × ZMod 2 := fun i => Classical.choose (h1 i.val i.property)
    let aFn : U1 → Fin st.s := fun i => Classical.choose (Classical.choose_spec (h1 i.val i.property))
    have hspec : ∀ i : U1,
        pFn i ≠ 0 ∧ (css = true → (pFn i).1 = 0 ∨ (pFn i).2 = 0) ∧
        (∀ b : Fin st.s, symp (st.R b) (singlePauli i.val (pFn i)) =
          if b = aFn i then 1 else 0) :=
      fun i => Classical.choose_spec (Classical.choose_spec (h1 i.val i.property))
    -- Take image of `aFn` and choose one preimage per pivot row
    let pivSet : Finset (Fin st.s) := Finset.univ.image aFn
    have hpre : ∀ a : pivSet, ∃ i : U1, aFn i = a.val := by
      intro a
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
      exact ⟨i, hi⟩
    let rep : pivSet → U1 := fun a => Classical.choose (hpre a)
    have hrep_spec : ∀ a : pivSet, aFn (rep a) = a.val := fun a => Classical.choose_spec (hpre a)
    let W : Finset (Fin st.m) := Finset.univ.image fun a : pivSet => (rep a).val
    have hrep_inj : Function.Injective (fun a : pivSet => (rep a).val) := by
      intro a₁ a₂ h
      have : rep a₁ = rep a₂ := Subtype.ext h
      have := congrArg aFn this
      rw [hrep_spec, hrep_spec] at this
      exact Subtype.ext this
    have hW_card : W.card = pivSet.card := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
    have hU1_le : U1.card ≤ w * pivSet.card := by
      have hfib : U1.card = ∑ a ∈ pivSet, (Finset.univ.filter fun i : U1 => aFn i = a).card := by
        rw [← Fintype.card_coe U1, ← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise fun i _ =>
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [hfib]
      calc ∑ a ∈ pivSet, (Finset.univ.filter fun i : U1 => aFn i = a).card
          ≤ ∑ _a ∈ pivSet, w := by
            apply Finset.sum_le_sum; intro a _
            refine (Finset.card_le_card_of_injOn Subtype.val
              (t := pauliSupp (st.R a)) (fun i hi => ?_) ?_).trans (st.row_wt a)
            · have ha_eq : aFn i = a := (Finset.mem_filter.mp hi).2
              have hsym := (hspec i).2.2 a
              rw [ha_eq, ite_eq_left rfl, symp_single] at hsym
              simp only [pauliSupp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hboth
              rw [not_or] at hboth
              have h1 : (st.R a).1 i.val = 0 := not_not.mp hboth.1
              have h2 : (st.R a).2 i.val = 0 := not_not.mp hboth.2
              simp [h1, h2] at hsym
            · intro i _ j _ h; exact Subtype.ext h
        _ = w * pivSet.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hchoose : ∀ i : W, ∃ a : pivSet, (rep a).val = i.val := by
      intro i
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp i.property
      exact ⟨a, ha⟩
    let aOf : W → pivSet := fun i => Classical.choose (hchoose i)
    have haOf_spec : ∀ i : W, (rep (aOf i)).val = i.val := fun i => Classical.choose_spec (hchoose i)
    refine ⟨W, fun i => (aOf i).val, fun i => pFn (rep (aOf i)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact (rep a).property
    · intro i₁ i₂ h
      have ha : aOf i₁ = aOf i₂ := Subtype.ext h
      apply Subtype.ext
      rw [← haOf_spec i₁, ← haOf_spec i₂, ha]
    · intro i; exact (hspec (rep (aOf i))).1
    · intro i; exact (hspec (rep (aOf i))).2.1
    · intro i b
      have := (hspec (rep (aOf i))).2.2 b
      rw [haOf_spec, hrep_spec] at this
      exact this
    · rw [hW_card]; exact hU1_le
  obtain ⟨W, piv, pOf, hWU1, hpiv_inj, hpOf_ne, hpOf_pure, hpOf_symp, hU1_le⟩ := hW_ex
  -- Compare `U0.card` vs `W.card` and execute the larger deletion!
  by_cases hAB : W.card ≤ U0.card
  · -- **Operation A**: delete `U0`
    have hbad_le : bad.card ≤ (w + 1) * U0.card := by
      calc bad.card = U0.card + U1.card := hpart.symm
        _ ≤ U0.card + w * W.card := Nat.add_le_add_left hU1_le _
        _ ≤ U0.card + w * U0.card := Nat.add_le_add_left (Nat.mul_le_mul_left w hAB) _
        _ = (w + 1) * U0.card := by ring
    have hU0_pos : 1 ≤ U0.card := by
      have hbc : 1 ≤ bad.card := Finset.card_pos.mpr hbad_ne
      by_contra h0; push_neg at h0
      have : U0.card = 0 := by omega
      rw [this, mul_zero] at hbad_le; omega
    have hU0_le_m : U0.card ≤ st.m := by simpa using Finset.card_le_univ U0
    -- For each `i ∈ U0`, choose a zero-syndrome single-site Pauli `p0 i` (which lies in `S`)
    have h0_ex : ∀ i : U0, ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧
        (css = true → p.1 = 0 ∨ p.2 = 0) ∧
        syndrome st.R (singlePauli i.val p) = 0 := by
      intro i
      have hi_bad : i.val ∈ bad := (Finset.mem_filter.mp i.property).1
      obtain ⟨_, p, hp, hwt0⟩ := Finset.mem_filter.mp i.property
      have hsyn0 : syndrome st.R (singlePauli i.val p) = 0 := by
        funext a; by_contra hnz
        have hmem : a ∈ Finset.univ.filter fun x => syndrome st.R (singlePauli i.val p) x ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
        have hne : (Finset.univ.filter fun x => syndrome st.R (singlePauli i.val p) x ≠ 0).Nonempty :=
          ⟨a, hmem⟩
        have := Finset.card_pos.mpr hne
        change 0 < binWeight _ at this; omega
      by_cases hcss : css = true
      · obtain ⟨q, hq, hqp, hle⟩ := css_bad_admits_pure st.R (st.pure_ok hcss) i.val hp
        have hq0 : binWeight (syndrome st.R (singlePauli i.val q)) = 0 := by omega
        have hsynq : syndrome st.R (singlePauli i.val q) = 0 := by
          funext a; by_contra hnz
          have : 0 < binWeight (syndrome st.R (singlePauli i.val q)) :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
          omega
        exact ⟨q, hq, fun _ => hqp, hsynq⟩
      · exact ⟨p, hp, fun h => absurd h hcss, hsyn0⟩
    let p0 : U0 → ZMod 2 × ZMod 2 := fun i => Classical.choose (h0_ex i)
    have hp0 : ∀ i : U0, p0 i ≠ 0 ∧ (css = true → (p0 i).1 = 0 ∨ (p0 i).2 = 0) ∧
        syndrome st.R (singlePauli i.val (p0 i)) = 0 :=
      fun i => Classical.choose_spec (h0_ex i)
    have hp0_mem : ∀ i : U0, singlePauli i.val (p0 i) ∈ S := by
      intro i
      refine hmem_S _ (hp0 i).2.2 ?_
      unfold pauliCost
      rw [pauliSupp_single_of_ne i.val (hp0 i).1, Finset.sum_singleton]
      exact (hbad i.val (Finset.mem_filter.mp i.property).1).1.trans_lt hMd
    -- Remaining sites `K = univ \ U0`
    let K : Finset (Fin st.m) := Finset.univ \ U0
    have hK_card : K.card = st.m - U0.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let eK : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (by simp)).symm
    let proj : Pauli st.m →ₗ[ZMod 2] Pauli K.card :=
      { toFun := fun u => (fun j => u.1 (eK j).val, fun j => u.2 (eK j).val)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- `S` commutes with each `singlePauli i (p0 i)`, so every `u ∈ S` acts as `0` or `p0 i` on `U0`
    have hS_act : ∀ u ∈ S, ∀ i : U0,
        (u.1 i.val = 0 ∧ u.2 i.val = 0) ∨ (u.1 i.val = (p0 i).1 ∧ u.2 i.val = (p0 i).2) := by
      intro u hu i
      have h0 : symp u (singlePauli i.val (p0 i)) = 0 := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨α, rfl⟩ := hu
        rw [symp_sum_left]
        apply Finset.sum_eq_zero; intro a _
        rw [symp_smul_left, show symp (st.R a) (singlePauli i.val (p0 i)) = 0 from
          congrFun (hp0 i).2.2 a, mul_zero]
      rw [symp_single] at h0
      have hp := (hp0 i).1
      generalize u.1 i.val = rx at h0 ⊢
      generalize u.2 i.val = rz at h0 ⊢
      exact zmod2_pair_eq_of_symp_zero hp h0
    -- Kernel of `proj` restricted to `S` is `span {singlePauli i (p0 i) | i : U0}` of finrank `U0.card`
    have hli0 : LinearIndependent (ZMod 2) (fun i : U0 => singlePauli i.val (p0 i)) := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ i
      have h1 := congrFun (congrArg Prod.fst hβ) i.val
      have h2 := congrFun (congrArg Prod.snd hβ) i.val
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, singlePauli, Pi.single_apply] at h1 h2
      rw [Finset.sum_eq_single i (fun j _ hne => by
          have : i.val ≠ j.val := fun h => hne (Subtype.ext h.symm); simp [this])
        (fun h => absurd (Finset.mem_univ _) h)] at h1 h2
      simp only [ite_true] at h1 h2
      by_contra hβi
      exact (hp0 i).1 (Prod.ext ((mul_eq_zero.mp h1).resolve_left hβi)
        ((mul_eq_zero.mp h2).resolve_left hβi))
    let Ksub : Submodule (ZMod 2) (Pauli st.m) :=
      Submodule.span (ZMod 2) (Set.range fun i : U0 => singlePauli i.val (p0 i))
    have hker_eq : LinearMap.ker (proj.comp S.subtype) = Ksub.comap S.subtype := by
      ext ⟨u, huS⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_comap]
      constructor
      · intro hproj0
        let β : U0 → ZMod 2 := fun i => if u.1 i.val = 0 ∧ u.2 i.val = 0 then 0 else 1
        have hu_eq : u = ∑ i : U0, β i • singlePauli i.val (p0 i) := by
          apply Prod.ext <;> funext t
          · by_cases ht : t ∈ U0
            · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, singlePauli, Pi.single_apply]
              rw [Finset.sum_eq_single ⟨t, ht⟩ (fun j _ hne => by
                  have : t ≠ j.val := fun h => hne (Subtype.ext h.symm); simp [this])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp only [ite_true]
              rcases hS_act u huS ⟨t, ht⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [β, h1, h2]
              · by_cases hb : u.1 t = 0 ∧ u.2 t = 0
                · simp [β, hb, h1.symm.trans hb.1]
                · dsimp only [β]; rw [ite_eq_right hb, one_mul, h1]
            · have htK : t ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
              have h0 := congrFun (congrArg Prod.fst hproj0) (eK.symm ⟨t, htK⟩)
              simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
                Pi.zero_apply] at h0
              rw [h0]; symm
              simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, singlePauli, Pi.single_apply]
              exact Finset.sum_eq_zero fun j _ => by
                have : t ≠ j.val := fun h => ht (h ▸ j.property); simp [this]
          · by_cases ht : t ∈ U0
            · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, singlePauli, Pi.single_apply]
              rw [Finset.sum_eq_single ⟨t, ht⟩ (fun j _ hne => by
                  have : t ≠ j.val := fun h => hne (Subtype.ext h.symm); simp [this])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp only [ite_true]
              rcases hS_act u huS ⟨t, ht⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [β, h1, h2]
              · by_cases hb : u.1 t = 0 ∧ u.2 t = 0
                · simp [β, hb, h2.symm.trans hb.2]
                · dsimp only [β]; rw [ite_eq_right hb, one_mul, h2]
            · have htK : t ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
              have h0 := congrFun (congrArg Prod.snd hproj0) (eK.symm ⟨t, htK⟩)
              simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
                Pi.zero_apply] at h0
              rw [h0]; symm
              simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, singlePauli, Pi.single_apply]
              exact Finset.sum_eq_zero fun j _ => by
                have : t ≠ j.val := fun h => ht (h ▸ j.property); simp [this]
        rw [hu_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨β, hβ⟩ := hmem
        rw [← hβ]
        apply Prod.ext <;> funext j <;>
        · have hj : (eK j).val ∉ U0 := (Finset.mem_sdiff.mp (eK j).property).2
          simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sum, Prod.snd_sum,
            Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            singlePauli, Pi.single_apply, Pi.zero_apply]
          exact Finset.sum_eq_zero fun i _ => by
            have : (eK j).val ≠ i.val := fun h => hj (h ▸ i.property); simp [this]
    have hKsub_le : Ksub ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp0_mem i)
    have hfin_S : Module.finrank (ZMod 2) S = st.s := by
      rw [finrank_span_eq_card st.li, Fintype.card_fin]
    have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker (proj.comp S.subtype)) = U0.card := by
      rw [hker_eq, (Submodule.comapSubtypeEquivOfLe hKsub_le).finrank_eq,
        finrank_span_eq_card hli0, Fintype.card_coe]
    have hfin_range : Module.finrank (ZMod 2) (LinearMap.range (proj.comp S.subtype)) =
        st.s - U0.card := by
      have h := (proj.comp S.subtype).finrank_range_add_finrank_ker
      rw [hfin_ker, hfin_S] at h; omega
    have hU0_le_s : U0.card ≤ st.s := by
      have h := (proj.comp S.subtype).finrank_range_add_finrank_ker
      rw [hfin_ker, hfin_S] at h; omega
    -- Extract a basis of `range (proj.comp S.subtype)` from `Set.range (fun a => proj (st.R a))`
    let imgSet : Set (Pauli K.card) := Set.range fun a : Fin st.s => proj (st.R a)
    have hspan_img : Submodule.span (ZMod 2) imgSet = LinearMap.range (proj.comp S.subtype) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨st.R a, Submodule.subset_span ⟨a, rfl⟩⟩, rfl⟩
      · rintro _ ⟨⟨u, huS⟩, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at huS
        obtain ⟨α, hα⟩ := huS
        have hpr : (proj.comp S.subtype) ⟨u, huS⟩ = proj (∑ a : Fin st.s, α a • st.R a) :=
          congrArg proj hα.symm
        rw [hpr, map_sum]
        refine Submodule.sum_mem _ fun a _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨bset, hbsub, hspan_b, hb_li⟩ :=
      exists_linearIndependent (ZMod 2) imgSet
    have hb_card : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) imgSet) =
        Nat.card bset := by
      rw [← hspan_b]
      have hcard := finrank_span_set_eq_card hb_li
      rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hcard
    letI : Fintype bset := Fintype.ofFinite bset
    have hb_fcard : Fintype.card bset = st.s - U0.card := by
      have := hb_card
      rw [hspan_img, hfin_range, Nat.card_eq_fintype_card] at this
      exact this.symm
    let eB : Fin (st.s - U0.card) ≃ bset := (Fintype.equivFinOfCardEq hb_fcard).symm
    let R' : Fin (st.s - U0.card) → Pauli K.card := fun a => (eB a).val
    have hR'_span : Submodule.span (ZMod 2) (Set.range R') =
        LinearMap.range (proj.comp S.subtype) := by
      rw [show Set.range R' = bset by
        ext x; constructor
        · rintro ⟨a, rfl⟩; exact (eB a).property
        · intro hx; exact ⟨eB.symm ⟨x, hx⟩, by simp [R']⟩]
      rw [hspan_b, hspan_img]
    have hR'_li : LinearIndependent (ZMod 2) R' :=
      hb_li.comp eB eB.injective
    have hR'_comm : ∀ a b : Fin (st.s - U0.card), symp (R' a) (R' b) = 0 := by
      intro a b
      obtain ⟨ra, hra⟩ := hbsub (eB a).property
      obtain ⟨rb, hrb⟩ := hbsub (eB b).property
      rw [show R' a = proj (st.R ra) from hra.symm,
          show R' b = proj (st.R rb) from hrb.symm]
      have hfull := st.comm ra rb
      have hsplit : symp (st.R ra) (st.R rb) =
          symp (proj (st.R ra)) (proj (st.R rb)) +
          ∑ i ∈ U0, ((st.R ra).1 i * (st.R rb).2 i + (st.R ra).2 i * (st.R rb).1 i) := by
        simp only [symp, dotProduct, proj, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum_split : ∀ f : Fin st.m → ZMod 2,
            ∑ t : Fin st.m, f t = (∑ j : Fin K.card, f (eK j).val) + ∑ i ∈ U0, f i := by
          intro f
          rw [← Finset.sum_sdiff (Finset.subset_univ U0)]
          congr 1
          rw [← Finset.sum_coe_sort K]
          exact (eK.sum_comp fun t : K => f t.val).symm
        rw [hsum_split, hsum_split, Finset.sum_add_distrib]; ring
      rw [hsplit] at hfull
      have h0 : ∑ i ∈ U0, ((st.R ra).1 i * (st.R rb).2 i + (st.R ra).2 i * (st.R rb).1 i) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have haS : st.R ra ∈ S := Submodule.subset_span ⟨ra, rfl⟩
        have hbS : st.R rb ∈ S := Submodule.subset_span ⟨rb, rfl⟩
        rcases hS_act _ haS ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hS_act _ hbS ⟨i, hi⟩ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
        · simp only [h1, h2, h3, h4, mul_comm (p0 ⟨i, hi⟩).2 (p0 ⟨i, hi⟩).1]
          exact CharTwo.add_self_eq_zero _
      rw [h0, add_zero] at hfull; exact hfull
    let c' : Fin K.card → ℝ := fun j => st.c (eK j).val
    have hdist' : ∀ v' : Pauli K.card, syndrome R' v' = 0 →
        v' ∉ Submodule.span (ZMod 2) (Set.range R') → d ≤ pauliCost c' v' := by
      intro v' hsyn' hnot'
      let vTilde : Pauli st.m :=
        (fun t => if h : t ∈ K then v'.1 (eK.symm ⟨t, h⟩) else 0,
         fun t => if h : t ∈ K then v'.2 (eK.symm ⟨t, h⟩) else 0)
      have hvT_proj : proj vTilde = v' := by
        apply Prod.ext <;> funext j <;> simp [proj, vTilde, (eK j).property]
      have hsym_eq : ∀ u : Pauli st.m, symp u vTilde = symp (proj u) v' := by
        intro u
        simp only [symp, dotProduct, vTilde, proj, LinearMap.coe_mk, AddHom.coe_mk,
          mul_dite, mul_zero]
        have hsum_dite : ∀ (f : (t : Fin st.m) → t ∈ K → ZMod 2),
            ∑ t : Fin st.m, (if h : t ∈ K then f t h else 0) =
            ∑ j : Fin K.card, f (eK j).val (eK j).property := by
          intro f
          let g : Fin st.m → ZMod 2 := fun t => if h : t ∈ K then f t h else 0
          change ∑ t : Fin st.m, g t = _
          rw [← Finset.sum_subset (Finset.subset_univ K) fun t _ ht => by simp [g, ht]]
          rw [← Finset.sum_coe_sort K]
          rw [← eK.sum_comp (fun t : K => g t.val)]
          exact Finset.sum_congr rfl fun j _ => by simp [g, (eK j).property]
        have hrew1 : (∑ x : Fin st.m, if h : x ∈ K then u.1 x * v'.2 (eK.symm ⟨x, h⟩) else 0) =
            ∑ x : Fin K.card, u.1 (eK x).val * v'.2 x := by
          rw [hsum_dite]; exact Finset.sum_congr rfl fun j _ => by simp
        have hrew2 : (∑ x : Fin st.m, if h : x ∈ K then u.2 x * v'.1 (eK.symm ⟨x, h⟩) else 0) =
            ∑ x : Fin K.card, u.2 (eK x).val * v'.1 x := by
          rw [hsum_dite]; exact Finset.sum_congr rfl fun j _ => by simp
        rw [hrew1, hrew2]
      have hvT_syn : syndrome st.R vTilde = 0 := by
        funext r
        change symp (st.R r) vTilde = 0
        rw [hsym_eq]
        have hmem : proj (st.R r) ∈ Submodule.span (ZMod 2) (Set.range R') := by
          rw [hR'_span]; exact ⟨⟨st.R r, Submodule.subset_span ⟨r, rfl⟩⟩, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨α, hα⟩ := hmem
        rw [← hα, symp_sum_left]
        exact Finset.sum_eq_zero fun a _ => by
          rw [symp_smul_left, show symp (R' a) v' = 0 from congrFun hsyn' a, mul_zero]
      have hvT_not : vTilde ∉ S := fun hmem =>
        hnot' (by rw [hR'_span]; exact ⟨⟨vTilde, hmem⟩, hvT_proj⟩)
      have hcost_eq : pauliCost st.c vTilde = pauliCost c' v' := by
        unfold pauliCost
        symm
        refine Finset.sum_bij (fun j _ => (eK j).val) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, vTilde] at hj ⊢
          simpa [(eK j).property] using hj
        · intro j1 _ j2 _ h; exact eK.injective (Subtype.ext h)
        · intro t ht
          simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, vTilde] at ht
          have htK : t ∈ K := by
            by_contra hn; simp [hn] at ht
          exact ⟨eK.symm ⟨t, htK⟩, by
            simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [htK] using ht, by simp⟩
        · intro _ _; rfl
      rw [← hcost_eq]
      exact st.dist_ok vTilde hvT_syn hvT_not
    have hcost_tot : ∑ j : Fin K.card, c' j ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost := by
      have hle : ∑ j : Fin K.card, c' j ≤ st.totalCost := by
        unfold StabState.totalCost
        rw [show ∑ j : Fin K.card, c' j = ∑ t ∈ K, st.c t by
          rw [← Finset.sum_coe_sort K]; exact eK.sum_comp fun t : K => st.c t.val]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun i _ _ => (st.c_pos i).le
      have hnn : 0 ≤ st.totalCost := Finset.sum_nonneg fun i _ => (st.c_pos i).le
      have hw1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + 1)
      nlinarith
    refine ⟨{ m := K.card, s := st.s - U0.card, R := R', c := c',
              c_pos := fun j => st.c_pos (eK j).val,
              li := hR'_li, comm := hR'_comm,
              row_wt := fun a => by
                obtain ⟨ra, hra⟩ := hbsub (eB a).property
                rw [show R' a = proj (st.R ra) from hra.symm]
                exact (Finset.card_le_card_of_injOn (fun j => (eK j).val)
                  (t := pauliSupp (st.R ra))
                  (fun j hj => by
                    rw [Finset.mem_coe, pauliSupp, Finset.mem_filter] at hj ⊢
                    exact ⟨Finset.mem_univ _, hj.2⟩)
                  (fun _ _ _ _ h => eK.injective (Subtype.ext h))).trans (st.row_wt ra),
              pure_ok := fun hcss a => by
                obtain ⟨ra, hra⟩ := hbsub (eB a).property
                rw [show R' a = proj (st.R ra) from hra.symm]
                rcases st.pure_ok hcss ra with h | h
                · left; funext j; simp [proj, h]
                · right; funext j; simp [proj, h],
              dist_ok := hdist' },
      by dsimp; omega, by dsimp; omega, by dsimp; omega, hcost_tot,
      by dsimp; rw [hK_card, Nat.sub_sub_self (by omega)]; exact hbad_le⟩
  · -- **Operation B**: pivot-delete `W` and rows `range piv`
    push_neg at hAB
    have hbad_le : bad.card ≤ (w + 1) * W.card := by
      calc bad.card = U0.card + U1.card := hpart.symm
        _ ≤ W.card + w * W.card := Nat.add_le_add hAB.le hU1_le
        _ = (w + 1) * W.card := by ring
    -- Remaining sites `K = univ \ W` and remaining rows `A = univ \ univ.image piv`
    let K : Finset (Fin st.m) := Finset.univ \ W
    let A : Finset (Fin st.s) := Finset.univ \ Finset.univ.image piv
    have hK_card : K.card = st.m - W.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hA_card : A.card = st.s - W.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_coe]
    have hW_pos : 1 ≤ W.card := by omega
    have hW_le_s : W.card ≤ st.s := by
      have := Finset.card_le_univ (Finset.univ.image piv)
      rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_coe,
        Fintype.card_fin] at this
      exact this
    have hW_le_m : W.card ≤ st.m := by simpa using Finset.card_le_univ W
    let eK : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (by simp)).symm
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
    let R' : Fin A.card → Pauli K.card := fun a =>
      (fun j => (st.R (eA a).val).1 (eK j).val, fun j => (st.R (eA a).val).2 (eK j).val)
    let c' : Fin K.card → ℝ := fun j =>
      st.c (eK j).val + ∑ i : W,
        if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0
    have hc'_pos : ∀ j, 0 < c' j := fun j => by
      have h1 := st.c_pos (eK j).val
      have h2 : 0 ≤ ∑ i : W, if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs; exact (st.c_pos _).le; exact le_rfl
      linarith
    -- Key fact: surviving rows act as `0` or `pOf i` on each deleted site `i ∈ W`
    have hsurv_act : ∀ (a : Fin A.card) (i : W),
        ((st.R (eA a).val).1 i.val = 0 ∧ (st.R (eA a).val).2 i.val = 0) ∨
        ((st.R (eA a).val).1 i.val = (pOf i).1 ∧ (st.R (eA a).val).2 i.val = (pOf i).2) := by
      intro a i
      have hne : (eA a).val ≠ piv i := by
        intro heq
        have hmem := (Finset.mem_sdiff.mp (eA a).property).2
        exact hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
      have h0 : symp (st.R (eA a).val) (singlePauli i.val (pOf i)) = 0 := by
        rw [hpOf_symp i (eA a).val, if_neg hne]
      rw [symp_single] at h0
      have hp := hpOf_ne i
      generalize (st.R (eA a).val).1 i.val = rx at h0 ⊢
      generalize (st.R (eA a).val).2 i.val = rz at h0 ⊢
      exact zmod2_pair_eq_of_symp_zero hp h0
    -- Commutation of restricted surviving rows
    have hcomm' : ∀ a b : Fin A.card, symp (R' a) (R' b) = 0 := by
      intro a b
      have hfull := st.comm (eA a).val (eA b).val
      have hsplit : symp (st.R (eA a).val) (st.R (eA b).val) =
          symp (R' a) (R' b) +
          ∑ i ∈ W, ((st.R (eA a).val).1 i * (st.R (eA b).val).2 i +
            (st.R (eA a).val).2 i * (st.R (eA b).val).1 i) := by
        simp only [symp, dotProduct, R']
        have hsum_split : ∀ f : Fin st.m → ZMod 2,
            ∑ t : Fin st.m, f t = (∑ j : Fin K.card, f (eK j).val) + ∑ i ∈ W, f i := by
          intro f
          rw [← Finset.sum_sdiff (Finset.subset_univ W)]
          congr 1
          rw [← Finset.sum_coe_sort K]
          exact (eK.sum_comp fun t : K => f t.val).symm
        rw [hsum_split, hsum_split, Finset.sum_add_distrib]
        ring
      rw [hsplit] at hfull
      have hW0 : ∑ i ∈ W, ((st.R (eA a).val).1 i * (st.R (eA b).val).2 i +
          (st.R (eA a).val).2 i * (st.R (eA b).val).1 i) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rcases hsurv_act a ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hsurv_act b ⟨i, hi⟩ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
        · simp only [h1, h2, h3, h4, mul_comm (pOf ⟨i, hi⟩).2 (pOf ⟨i, hi⟩).1]
          exact CharTwo.add_self_eq_zero _
      rw [hW0, add_zero] at hfull
      exact hfull
    -- Linear independence of restricted surviving rows
    have hli' : LinearIndependent (ZMod 2) R' := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      let comb : Pauli st.m := ∑ a : Fin A.card, α a • st.R (eA a).val
      have hcomb_K : ∀ t ∈ K, comb.1 t = 0 ∧ comb.2 t = 0 := by
        intro t ht
        let j : Fin K.card := eK.symm ⟨t, ht⟩
        have h1 := congrFun (congrArg Prod.fst hα) j
        have h2 := congrFun (congrArg Prod.snd hα) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, R', j,
          Equiv.apply_symm_apply] at h1 h2
        exact ⟨by simpa [comb, Prod.fst_sum, Prod.smul_fst] using h1,
               by simpa [comb, Prod.snd_sum, Prod.smul_snd] using h2⟩
      -- On every `i ∈ W`, `comb` is `0` or `pOf i`, so `comb = ∑_{i ∈ W} β i • singlePauli i (pOf i)`
      let β : W → ZMod 2 := fun i =>
        if comb.1 i.val = 0 ∧ comb.2 i.val = 0 then 0 else 1
      have hcomb_eq : comb = ∑ i : W, β i • singlePauli i.val (pOf i) := by
        have hval : ∀ i : W,
            (comb.1 i.val = 0 ∧ comb.2 i.val = 0) ∨
            (comb.1 i.val = (pOf i).1 ∧ comb.2 i.val = (pOf i).2) := by
          intro i
          have h0 : symp comb (singlePauli i.val (pOf i)) = 0 := by
            rw [symp_sum_left]
            apply Finset.sum_eq_zero; intro a _
            rw [symp_smul_left, hpOf_symp i (eA a).val]
            have hne : (eA a).val ≠ piv i := fun heq =>
              (Finset.mem_sdiff.mp (eA a).property).2
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
            simp [hne]
          rw [symp_single] at h0
          have hp := hpOf_ne i
          generalize comb.1 i.val = rx at h0 ⊢
          generalize comb.2 i.val = rz at h0 ⊢
          exact zmod2_pair_eq_of_symp_zero hp h0
        apply Prod.ext <;> funext t
        · by_cases ht : t ∈ W
          · have hsum : (∑ i : W, β i • singlePauli i.val (pOf i)).1 t =
                β ⟨t, ht⟩ * (pOf ⟨t, ht⟩).1 := by
              simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, singlePauli, Pi.single_apply]
              rw [Finset.sum_eq_single ⟨t, ht⟩]
              · simp
              · intro i _ hne
                have : t ≠ i.val := fun h => hne (Subtype.ext h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum]
            rcases hval ⟨t, ht⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [β, h1, h2]
            · by_cases hb : comb.1 t = 0 ∧ comb.2 t = 0
              · simp [β, hb, h1.symm.trans hb.1]
              · dsimp only [β]; rw [ite_eq_right hb, one_mul, h1]
          · have htK : t ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
            rw [(hcomb_K t htK).1]
            symm
            simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, singlePauli, Pi.single_apply]
            apply Finset.sum_eq_zero; intro i _
            have : t ≠ i.val := fun h => ht (h ▸ i.property)
            simp [this]
        · by_cases ht : t ∈ W
          · have hsum : (∑ i : W, β i • singlePauli i.val (pOf i)).2 t =
                β ⟨t, ht⟩ * (pOf ⟨t, ht⟩).2 := by
              simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, singlePauli, Pi.single_apply]
              rw [Finset.sum_eq_single ⟨t, ht⟩]
              · simp
              · intro i _ hne
                have : t ≠ i.val := fun h => hne (Subtype.ext h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum]
            rcases hval ⟨t, ht⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [β, h1, h2]
            · by_cases hb : comb.1 t = 0 ∧ comb.2 t = 0
              · simp [β, hb, h2.symm.trans hb.2]
              · dsimp only [β]; rw [ite_eq_right hb, one_mul, h2]
          · have htK : t ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
            rw [(hcomb_K t htK).2]
            symm
            simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, singlePauli, Pi.single_apply]
            apply Finset.sum_eq_zero; intro i _
            have : t ≠ i.val := fun h => ht (h ▸ i.property)
            simp [this]
      -- Pair `comb` with `st.R (piv i)` to prove `β i = 0` for all `i ∈ W`
      have hβ0 : ∀ i : W, β i = 0 := by
        intro i
        have h1 : symp (st.R (piv i)) comb = 0 := by
          rw [symp_sum_right]
          exact Finset.sum_eq_zero fun a _ => by rw [symp_smul_right, st.comm, mul_zero]
        rw [hcomb_eq, symp_sum_right] at h1
        have h2 : ∑ j : W, symp (st.R (piv i)) (β j • singlePauli j.val (pOf j)) = β i := by
          simp_rw [symp_smul_right, hpOf_symp]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne
            have : piv i ≠ piv j := fun h => hne (hpiv_inj h).symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2] at h1; exact h1
      have hcomb0 : comb = 0 := by
        rw [hcomb_eq]; simp [hβ0]
      -- Now use `st.li` on `comb = 0`
      let αFull : Fin st.s → ZMod 2 := fun r =>
        if hr : r ∈ A then α (eA.symm ⟨r, hr⟩) else 0
      have hfull0 : ∑ r : Fin st.s, αFull r • st.R r = 0 := by
        rw [← hcomb0]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun r _ hr => by simp [αFull, hr]]
        rw [← Finset.sum_coe_sort A]
        rw [← eA.sum_comp fun r : A => αFull r.val • st.R r.val]
        apply Finset.sum_congr rfl; intro a _
        simp [αFull, (eA a).property]
      intro a
      have := Fintype.linearIndependent_iff.mp st.li αFull hfull0 (eA a).val
      simpa [αFull, (eA a).property] using this
    -- Distance bound via lift `v = ṽ + ∑_{i ∈ W : symp ṽ (R (piv i)) = 1} P_i`
    have hdist' : ∀ v' : Pauli K.card, syndrome R' v' = 0 →
        v' ∉ Submodule.span (ZMod 2) (Set.range R') → d ≤ pauliCost c' v' := by
      intro v' hsyn' hnot'
      let vTilde : Pauli st.m :=
        (fun t => if h : t ∈ K then v'.1 (eK.symm ⟨t, h⟩) else 0,
         fun t => if h : t ∈ K then v'.2 (eK.symm ⟨t, h⟩) else 0)
      let lift : Pauli st.m :=
        vTilde + ∑ i : W, symp vTilde (st.R (piv i)) • singlePauli i.val (pOf i)
      have hlift_syn : syndrome st.R lift = 0 := by
        funext r
        change symp (st.R r) lift = 0
        rw [symp_add_right, symp_sum_right]
        by_cases hr : r ∈ A
        · let a : Fin A.card := eA.symm ⟨r, hr⟩
          have hr_eq : (eA a).val = r := by simp [a]
          have h1 : symp (st.R r) vTilde = 0 := by
            have := congrFun hsyn' a
            simp only [syndrome, Pi.zero_apply, R', symp, dotProduct] at this ⊢
            rw [← hr_eq, ← this]
            have hsum_dite : ∀ (f : (t : Fin st.m) → t ∈ K → ZMod 2),
                ∑ t : Fin st.m, (if h : t ∈ K then f t h else 0) =
                ∑ j : Fin K.card, f (eK j).val (eK j).property := by
              intro f
              let g : Fin st.m → ZMod 2 := fun t => if h : t ∈ K then f t h else 0
              change ∑ t : Fin st.m, g t = _
              rw [← Finset.sum_subset (Finset.subset_univ K) fun t _ ht => by simp [g, ht]]
              rw [← Finset.sum_coe_sort K]
              rw [← eK.sum_comp (fun t : K => g t.val)]
              exact Finset.sum_congr rfl fun j _ => by simp [g, (eK j).property]
            simp only [vTilde, mul_dite, mul_zero]
            rw [hsum_dite, hsum_dite]
            apply congrArg₂ (· + ·) <;> (apply Finset.sum_congr rfl; intro j _; simp)
          have h2 : ∑ i : W, symp (st.R r) (symp vTilde (st.R (piv i)) • singlePauli i.val (pOf i)) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            rw [symp_smul_right, hpOf_symp]
            have hne : r ≠ piv i := fun h =>
              (Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
            simp [hne]
          rw [h1, h2, add_zero]
        · have hmem : r ∈ Finset.univ.image piv := by
            by_contra hn; exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
          obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hmem
          have h2 : ∑ i : W, symp (st.R (piv i0))
              (symp vTilde (st.R (piv i)) • singlePauli i.val (pOf i)) =
              symp vTilde (st.R (piv i0)) := by
            simp_rw [symp_smul_right, hpOf_symp]
            rw [Finset.sum_eq_single i0]
            · simp
            · intro i _ hne
              have : piv i0 ≠ piv i := fun h => hne (hpiv_inj h).symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h2, symp_comm (st.R (piv i0)) vTilde]
          exact CharTwo.add_self_eq_zero _
      have hlift_not : lift ∉ Submodule.span (ZMod 2) (Set.range st.R) := by
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨α, hα⟩ := hmem
        have hα_piv : ∀ i : W, α (piv i) = 0 := by
          intro i
          have h1 : symp lift (singlePauli i.val (pOf i)) = 0 := by
            rw [symp_add_left, symp_sum_left]
            have hi_nK : i.val ∉ K := fun h => (Finset.mem_sdiff.mp h).2 i.property
            have hv0 : symp vTilde (singlePauli i.val (pOf i)) = 0 := by
              rw [symp_single]; simp [vTilde, hi_nK]
            have hs0 : ∑ j : W, symp (symp vTilde (st.R (piv j)) • singlePauli j.val (pOf j))
                (singlePauli i.val (pOf i)) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              rw [symp_smul_left]
              by_cases hji : j = i
              · subst hji; rw [symp_self, mul_zero]
              · have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
                rw [symp_single]; simp [singlePauli, Pi.single_apply, hne.symm]
            rw [hv0, hs0, add_zero]
          have h2 : symp (∑ r : Fin st.s, α r • st.R r) (singlePauli i.val (pOf i)) = α (piv i) := by
            rw [symp_sum_left]
            simp_rw [symp_smul_left, hpOf_symp]
            rw [Finset.sum_eq_single (piv i)
              (fun r _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp
          rw [← hα, h2] at h1
          exact h1
        apply hnot'
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun a => α (eA a).val, ?_⟩
        apply Prod.ext <;> funext j
        · have hj_nW : (eK j).val ∉ W := (Finset.mem_sdiff.mp (eK j).property).2
          have hl := congrFun (congrArg Prod.fst hα) (eK j).val
          have hleft : lift.1 (eK j).val = v'.1 j := by
            simp only [lift, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singlePauli, Pi.single_apply]
            have h0 : ∑ i : W, symp vTilde (st.R (piv i)) *
                (if (eK j).val = i.val then (pOf i).1 else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have : (eK j).val ≠ i.val := fun h => hj_nW (h ▸ i.property); simp [this]
            rw [h0, add_zero]; simp [vTilde, (eK j).property]
          rw [hleft] at hl
          rw [← hl]
          simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, R']
          rw [← Finset.sum_subset (Finset.subset_univ A) fun r _ hr => by
            have hm : r ∈ Finset.univ.image piv := by
              by_contra hn; exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
            simp [hα_piv i]]
          rw [← Finset.sum_coe_sort A]
          exact eA.sum_comp (fun r : A => α r.val * (st.R r.val).1 (eK j).val)
        · have hj_nW : (eK j).val ∉ W := (Finset.mem_sdiff.mp (eK j).property).2
          have hl := congrFun (congrArg Prod.snd hα) (eK j).val
          have hleft : lift.2 (eK j).val = v'.2 j := by
            simp only [lift, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singlePauli, Pi.single_apply]
            have h0 : ∑ i : W, symp vTilde (st.R (piv i)) *
                (if (eK j).val = i.val then (pOf i).2 else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have : (eK j).val ≠ i.val := fun h => hj_nW (h ▸ i.property); simp [this]
            rw [h0, add_zero]; simp [vTilde, (eK j).property]
          rw [hleft] at hl
          rw [← hl]
          simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, R']
          rw [← Finset.sum_subset (Finset.subset_univ A) fun r _ hr => by
            have hm : r ∈ Finset.univ.image piv := by
              by_contra hn; exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
            simp [hα_piv i]]
          rw [← Finset.sum_coe_sort A]
          exact eA.sum_comp (fun r : A => α r.val * (st.R r.val).2 (eK j).val)
      -- Cost comparison: `pauliCost st.c lift ≤ pauliCost c' v'`
      have hcost_le : pauliCost st.c lift ≤ pauliCost c' v' := by
        have hsub_K : ∀ j : Fin K.card,
            (eK j).val ∈ pauliSupp lift ↔ j ∈ pauliSupp v' := by
          intro j
          have hj_nW : (eK j).val ∉ W := (Finset.mem_sdiff.mp (eK j).property).2
          have hfst : lift.1 (eK j).val = v'.1 j := by
            simp only [lift, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singlePauli, Pi.single_apply]
            have h0 : ∑ i : W, symp vTilde (st.R (piv i)) *
                (if (eK j).val = i.val then (pOf i).1 else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have : (eK j).val ≠ i.val := fun h => hj_nW (h ▸ i.property)
                simp [this]
            rw [h0, add_zero]
            simp [vTilde, (eK j).property]
          have hsnd : lift.2 (eK j).val = v'.2 j := by
            simp only [lift, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singlePauli, Pi.single_apply]
            have h0 : ∑ i : W, symp vTilde (st.R (piv i)) *
                (if (eK j).val = i.val then (pOf i).2 else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have : (eK j).val ≠ i.val := fun h => hj_nW (h ▸ i.property)
                simp [this]
            rw [h0, add_zero]
            simp [vTilde, (eK j).property]
          simp [pauliSupp, hfst, hsnd]
        have hW_charge : ∀ i : W, i.val ∈ pauliSupp lift →
            ∃ j ∈ pauliSupp v', (eK j).val ∈ pauliSupp (st.R (piv i)) := by
          intro i hi
          have hsym_ne : symp vTilde (st.R (piv i)) ≠ 0 := by
            intro h0
            have hfst : lift.1 i.val = 0 := by
              simp only [lift, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singlePauli, Pi.single_apply,
                vTilde, show i.val ∉ K from fun h => (Finset.mem_sdiff.mp h).2 i.property,
                dite_false, zero_add]
              rw [Finset.sum_eq_single i]
              · rw [ite_eq_left rfl, h0, zero_mul]
              · intro j _ hne; have : i.val ≠ j.val := fun h => hne (Subtype.ext h.symm); rw [ite_eq_right this, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsnd : lift.2 i.val = 0 := by
              simp only [lift, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singlePauli, Pi.single_apply,
                vTilde, show i.val ∉ K from fun h => (Finset.mem_sdiff.mp h).2 i.property,
                dite_false, zero_add]
              rw [Finset.sum_eq_single i]
              · rw [ite_eq_left rfl, h0, zero_mul]
              · intro j _ hne; have : i.val ≠ j.val := fun h => hne (Subtype.ext h.symm); rw [ite_eq_right this, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp [pauliSupp, hfst, hsnd] at hi
          by_contra hall; push_neg at hall
          apply hsym_ne
          rw [symp_comm]
          simp only [symp, dotProduct, vTilde, mul_dite, mul_zero]
          have hsum_dite : ∀ (f : (t : Fin st.m) → t ∈ K → ZMod 2),
              ∑ t : Fin st.m, (if h : t ∈ K then f t h else 0) =
              ∑ j : Fin K.card, f (eK j).val (eK j).property := by
            intro f
            let g : Fin st.m → ZMod 2 := fun t => if h : t ∈ K then f t h else 0
            change ∑ t : Fin st.m, g t = _
            rw [← Finset.sum_subset (Finset.subset_univ K) fun t _ ht => by simp [g, ht]]
            rw [← Finset.sum_coe_sort K]
            rw [← eK.sum_comp (fun t : K => g t.val)]
            exact Finset.sum_congr rfl fun j _ => by simp [g, (eK j).property]
          rw [hsum_dite, hsum_dite, ← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero; intro j _
          by_cases hj : j ∈ pauliSupp v'
          · have hn : (eK j).val ∉ pauliSupp (st.R (piv i)) := hall j hj
            simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hn
            simp [hn.1, hn.2]
          · simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hj
            simp [hj.1, hj.2]
        unfold pauliCost
        rw [← Finset.sum_filter_add_sum_filter_not (pauliSupp lift) (fun t => t ∈ K)]
        have hpartK : ∑ t ∈ (pauliSupp lift).filter (fun t => t ∈ K), st.c t =
            ∑ j ∈ pauliSupp v', st.c (eK j).val := by
          symm
          refine Finset.sum_bij (fun j _ => (eK j).val) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨(hsub_K j).mpr hj, (eK j).property⟩
          · intro j1 _ j2 _ h; exact eK.injective (Subtype.ext h)
          · intro t ht
            obtain ⟨htl, htK⟩ := Finset.mem_filter.mp ht
            refine ⟨eK.symm ⟨t, htK⟩, (hsub_K _).mp (by simpa using htl), by simp⟩
          · intro _ _; rfl
        have hpartW : ∑ t ∈ (pauliSupp lift).filter (fun t => t ∉ K), st.c t ≤
            ∑ j ∈ pauliSupp v', ∑ i : W,
              if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0 := by
          rw [Finset.sum_comm]
          have hW_sub : (pauliSupp lift).filter (fun t => t ∉ K) ⊆ W := by
            intro t ht
            have := (Finset.mem_filter.mp ht).2
            by_contra hnW; exact this (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnW⟩)
          calc ∑ t ∈ (pauliSupp lift).filter (fun t => t ∉ K), st.c t
              ≤ ∑ i : W, if i.val ∈ pauliSupp lift then st.c i.val else 0 := by
                rw [← Finset.sum_filter]
                refine le_of_eq ?_
                refine Finset.sum_bij (fun t ht => ⟨t, hW_sub ht⟩) ?_ ?_ ?_ ?_
                · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).1⟩
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro i hi
                  refine ⟨i.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,
                    fun hK => (Finset.mem_sdiff.mp hK).2 i.property⟩, rfl⟩
                · intro _ _; rfl
            _ ≤ ∑ i : W, ∑ j ∈ pauliSupp v',
                  if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0 := by
                apply Finset.sum_le_sum; intro i _
                by_cases hi : i.val ∈ pauliSupp lift
                · rw [if_pos hi]
                  obtain ⟨j0, hj0, hmem⟩ := hW_charge i hi
                  calc st.c i.val
                      = (if (eK j0).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0) :=
                        (ite_eq_left hmem).symm
                    _ ≤ _ := Finset.single_le_sum
                        (f := fun j : Fin K.card => if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0)
                        (fun j _ => by split_ifs; exact (st.c_pos _).le; exact le_rfl) hj0
                · rw [if_neg hi]
                  exact Finset.sum_nonneg fun j _ => by split_ifs; exact (st.c_pos _).le; exact le_rfl
        simp only [c', Finset.sum_add_distrib]
        rw [hpartK]
        linarith
      exact (st.dist_ok lift hlift_syn hlift_not).trans hcost_le
    -- Total cost bound: `≤ (w + 1) * st.totalCost`
    have hcost_tot : ∑ j : Fin K.card, c' j ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost := by
      simp only [c', Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      have hK_le : ∑ j : Fin K.card, st.c (eK j).val ≤ st.totalCost := by
        unfold StabState.totalCost
        rw [show ∑ j : Fin K.card, st.c (eK j).val = ∑ t ∈ K, st.c t by
          rw [← Finset.sum_coe_sort K]; exact eK.sum_comp fun t : K => st.c t.val]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun i _ _ => (st.c_pos i).le
      have hW_sum : ∑ i : W, ∑ j : Fin K.card,
          (if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0) ≤
          (w : ℝ) * st.totalCost := by
        calc ∑ i : W, ∑ j : Fin K.card,
              (if (eK j).val ∈ pauliSupp (st.R (piv i)) then st.c i.val else 0)
            ≤ ∑ i : W, (w : ℝ) * st.c i.val := by
              apply Finset.sum_le_sum; intro i _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (st.c_pos i.val).le
              have hcard : (Finset.univ.filter fun j : Fin K.card =>
                  (eK j).val ∈ pauliSupp (st.R (piv i))).card ≤ w :=
                (Finset.card_le_card_of_injOn (fun j => (eK j).val)
                  (t := pauliSupp (st.R (piv i)))
                  (fun j hj => (Finset.mem_filter.mp hj).2)
                  (fun _ _ _ _ h => eK.injective (Subtype.ext h))).trans (st.row_wt (piv i))
              exact_mod_cast hcard
          _ = (w : ℝ) * ∑ i : W, st.c i.val := by rw [← Finset.mul_sum]
          _ ≤ (w : ℝ) * st.totalCost := by
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg w)
              rw [show ∑ i : W, st.c i.val = ∑ t ∈ W, st.c t from Finset.sum_coe_sort W st.c]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun i _ _ => (st.c_pos i).le
      push_cast; linarith
    refine ⟨{ m := K.card, s := A.card, R := R', c := c', c_pos := hc'_pos,
              li := hli', comm := hcomm',
              row_wt := fun a =>
                (Finset.card_le_card_of_injOn (fun j => (eK j).val)
                  (t := pauliSupp (st.R (eA a).val))
                  (fun j hj => by
                    rw [Finset.mem_coe, pauliSupp, Finset.mem_filter] at hj ⊢
                    exact ⟨Finset.mem_univ _, hj.2⟩)
                  (fun _ _ _ _ h => eK.injective (Subtype.ext h))).trans (st.row_wt _),
              pure_ok := fun hcss a => by
                rcases st.pure_ok hcss (eA a).val with h | h
                · left; funext j; simp [R', h]
                · right; funext j; simp [R', h],
              dist_ok := hdist' },
      by dsimp; omega, by dsimp; omega, by dsimp; omega, hcost_tot,
      by dsimp; rw [hK_card, Nat.sub_sub_self (by omega)]; exact hbad_le⟩

open scoped Classical in
/-- Weighted quantum deletion rounds under the hypothesis that the rounds really use: the distance
exceeds the cost threshold `M = (w + 1)^(3T)`. There is no condition that relates `d` to `n`. -/
theorem quantum_deletion_of_lt {w T n : ℕ} {d : ℝ} {css : Bool}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hMd : (((w + 1 : ℕ) : ℝ) ^ T) ^ 3 < d)
    (st0 : StabState w d css)
    (hm0 : st0.m = n)
    (hc0 : st0.totalCost ≤ (n : ℝ)) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    let M : ℝ := B ^ 3
    let E : ℝ := (n : ℝ) / B
    let D : ℝ := E + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
    ∃ st : StabState w d css,
      st.m ≤ n ∧
      st.s ≤ st0.s ∧
      st.m + st0.s = st0.m + st.s ∧
      st.totalCost ≤ B * (n : ℝ) ∧
      ((Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood M i).card : ℝ) ≤ D := by
  classical
  dsimp only
  set B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
  set M : ℝ := B ^ 3
  set E : ℝ := (n : ℝ) / B
  set D : ℝ := E + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : (4 : ℕ) ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  have hM_pos : 0 < M := pow_pos hB_pos 3
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hloop : ∀ (rem : ℕ), rem ≤ T → ∀ (st : StabState w d css),
      st.m ≤ n →
      st.s ≤ st0.s →
      st.m + st0.s = st0.m + st.s →
      st.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ (T - rem) * (n : ℝ) →
      ((T - rem : ℕ) : ℝ) * ((n : ℝ) / (T : ℝ)) ≤ ((n - st.m : ℕ) : ℝ) →
      ∃ st' : StabState w d css,
        st'.m ≤ n ∧ st'.s ≤ st0.s ∧ st'.m + st0.s = st0.m + st'.s ∧
        st'.totalCost ≤ B * (n : ℝ) ∧
        ((Finset.univ.filter fun i : Fin st'.m => ¬ st'.IsLightGood M i).card : ℝ) ≤ D := by
    intro rem
    induction rem with
    | zero =>
      intro _ st hm hs hdim hcost hdel
      have hm0' : st.m = 0 := by
        rw [Nat.sub_zero, mul_div_cancel₀ _ hT_pos.ne'] at hdel
        have : (n : ℝ) ≤ ((n - st.m : ℕ) : ℝ) := hdel
        have hnat : n ≤ n - st.m := by exact_mod_cast this
        omega
      refine ⟨st, hm, hs, hdim, ?_, ?_⟩
      · simpa [B] using hcost
      · have hcard0 : (Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood M i).card = 0 := by
          have : (Finset.univ : Finset (Fin st.m)).card = 0 := by simp [hm0']
          exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq this)
        rw [hcard0, Nat.cast_zero]
        exact add_nonneg (div_nonneg hn_pos.le hB_pos.le)
          (div_nonneg (by positivity) hT_pos.le)
    | succ r ih =>
      intro hrem st hm hs hdim hcost hdel
      let bad : Finset (Fin st.m) := Finset.univ.filter fun i =>
        st.c i ≤ M ∧ ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ binWeight (syndrome st.R (singlePauli i p)) ≤ 1
      let heavy : Finset (Fin st.m) := Finset.univ.filter fun i => M < st.c i
      by_cases hstop : (bad.card : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
      · have hcost_B : st.totalCost ≤ B * (n : ℝ) :=
          hcost.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ w + 1)) (Nat.sub_le T (r + 1)))
            hn_pos.le)
        have hheavy_le : (heavy.card : ℝ) ≤ E := by
          have hmark : (heavy.card : ℝ) * M ≤ st.totalCost := by
            calc (heavy.card : ℝ) * M
                = ∑ _i ∈ heavy, M := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ i ∈ heavy, st.c i :=
                  Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
              _ ≤ st.totalCost :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun i _ _ => (st.c_pos i).le
          have h1 : (heavy.card : ℝ) * B ^ 3 ≤ B * (n : ℝ) := hmark.trans hcost_B
          have h2 : (heavy.card : ℝ) * B ≤ (n : ℝ) := by
            have : (heavy.card : ℝ) * B ≤ (n : ℝ) / B := by
              rw [le_div_iff₀ hB_pos]; nlinarith
            nlinarith [div_le_self hn_pos.le (by linarith : 1 ≤ B)]
          rw [show E = (n : ℝ) / B from rfl, le_div_iff₀ hB_pos]
          exact h2
        have hsub : (Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood M i) ⊆
            heavy ∪ bad := by
          intro i hi
          have hnot : ¬ (st.c i ≤ M ∧
              ∀ p : ZMod 2 × ZMod 2, p ≠ 0 → 2 ≤ binWeight (syndrome st.R (singlePauli i p))) :=
            (Finset.mem_filter.mp hi).2
          by_cases hci : st.c i ≤ M
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, ?_⟩
            have hex : ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧
                binWeight (syndrome st.R (singlePauli i p)) < 2 := by
              by_contra hall; push_neg at hall; exact hnot ⟨hci, hall⟩
            obtain ⟨p, hp, hlt⟩ := hex
            exact ⟨p, hp, by omega⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hci⟩)
        have hcard_le : ((Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood M i).card : ℝ) ≤ D := by
          calc ((Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood M i).card : ℝ)
              ≤ (heavy.card : ℝ) + (bad.card : ℝ) := by
                exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le heavy bad)
            _ ≤ E + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) := add_le_add hheavy_le hstop
        exact ⟨st, hm, hs, hdim, hcost_B, hcard_le⟩
      · push_neg at hstop
        have hbad_ne : bad.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty; rw [hempty, Finset.card_empty, Nat.cast_zero] at hstop
          linarith [show (0 : ℝ) < ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) by positivity]
        obtain ⟨st1, hm1_lt, hs1, hdim1, hcost1, hbad_le⟩ :=
          quantum_deletion_step hw hMd st bad
            (fun i hi => (Finset.mem_filter.mp hi).2) hbad_ne
        have hstep_del : (n : ℝ) / (T : ℝ) ≤ ((st.m - st1.m : ℕ) : ℝ) := by
          have hw1_pos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
          have hcast : (bad.card : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * ((st.m - st1.m : ℕ) : ℝ) := by
            exact_mod_cast hbad_le
          have hlt : ((w + 1 : ℕ) : ℝ) * ((n : ℝ) / (T : ℝ)) <
              ((w + 1 : ℕ) : ℝ) * ((st.m - st1.m : ℕ) : ℝ) := by
            rw [← mul_div_assoc]; exact hstop.trans_le hcast
          exact (lt_of_mul_lt_mul_left hlt hw1_pos.le).le
        have hdel1 : ((T - r : ℕ) : ℝ) * ((n : ℝ) / (T : ℝ)) ≤ ((n - st1.m : ℕ) : ℝ) := by
          have hsub_eq : T - r = (T - (r + 1)) + 1 := by omega
          have hnat_eq : ((n - st1.m : ℕ) : ℝ) = ((n - st.m : ℕ) : ℝ) + ((st.m - st1.m : ℕ) : ℝ) := by
            have : n - st1.m = (n - st.m) + (st.m - st1.m) := by omega
            exact_mod_cast this
          rw [hsub_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hnat_eq]
          exact add_le_add hdel hstep_del
        have hcost1' : st1.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ (T - r) * (n : ℝ) := by
          have hsub_eq : T - r = (T - (r + 1)) + 1 := by omega
          calc st1.totalCost
              ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost := hcost1
            _ ≤ ((w + 1 : ℕ) : ℝ) * (((w + 1 : ℕ) : ℝ) ^ (T - (r + 1)) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hcost (by positivity)
            _ = ((w + 1 : ℕ) : ℝ) ^ (T - r) * (n : ℝ) := by
                rw [hsub_eq, pow_succ]; ring
        exact ih (by omega) st1 (by omega) (by omega) (by omega) hcost1' hdel1
  exact hloop T le_rfl st0 (by omega) le_rfl rfl (by simpa using hc0) (by simp)

open scoped Classical in
/-- **Lemma `lem:quantum-deletion` (Weighted Quantum Deletion Rounds).** -/
theorem lem_quantum_deletion {w T n : ℕ} {d : ℝ} {css : Bool}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hdist : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d)
    (st0 : StabState w d css)
    (hm0 : st0.m = n)
    (hc0 : st0.totalCost ≤ (n : ℝ)) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    let M : ℝ := B ^ 3
    let E : ℝ := (n : ℝ) / B
    let D : ℝ := E + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
    ∃ st : StabState w d css,
      st.m ≤ n ∧
      st.s ≤ st0.s ∧
      st.m + st0.s = st0.m + st.s ∧
      st.totalCost ≤ B * (n : ℝ) ∧
      ((Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood M i).card : ℝ) ≤ D := by
  refine quantum_deletion_of_lt hw hT hn ?_ st0 hm0 hc0
  set B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
  set M : ℝ := B ^ 3
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : (4 : ℕ) ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  have hM_pos : 0 < M := pow_pos hB_pos 3
  have hMd : M < d := by
    have hlog2 : (0.69 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
      calc (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)
    have hB4 : ((w + 1 : ℕ) : ℝ) ^ (4 * T) = B ^ 4 := by
      rw [show B = ((w + 1 : ℕ) : ℝ) ^ T from rfl, ← pow_mul, mul_comm]
    rw [hB4] at hdist
    have h1 : M * (8 * B * Real.log (2 * (n : ℝ))) ≤ d := by
      simpa [M, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdist
    have h2 : 1 < 8 * B * Real.log (2 * (n : ℝ)) := by nlinarith
    nlinarith
  exact hMd

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
