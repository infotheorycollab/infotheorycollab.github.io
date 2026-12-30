import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorProfiles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private theorem hasSum_rationalMultiplicities {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1)
    (n : ℕ) : HasSum (fun v : Fin n → ℕ => z ^ (∑ i, v i)) ((1 - z)⁻¹ ^ n) := by
  induction n with
  | zero =>
      simpa using (hasSum_fintype (fun v : Fin 0 → ℕ => z ^ (∑ i, v i)))
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      have hgeom := hasSum_geometric_of_lt_one hz hz₁
      have hsum : Summable (fun p : ℕ × (Fin n → ℕ) => z ^ p.1 * z ^ (∑ i, p.2 i)) :=
        Summable.mul_of_nonneg (f := fun i : ℕ => z ^ i)
          (g := fun v : Fin n → ℕ => z ^ (∑ i, v i)) hgeom.summable ih.summable
          (fun i => pow_nonneg hz i) (fun v => pow_nonneg hz (∑ i, v i))
      have hproduct := hgeom.mul ih hsum
      have hreindex : ((fun v : Fin (n + 1) → ℕ => z ^ (∑ i, v i)) ∘ e) =
          fun p : ℕ × (Fin n → ℕ) => z ^ p.1 * z ^ (∑ i, p.2 i) := by
        funext p
        change z ^ (∑ i, Fin.cons p.1 p.2 i) = _
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]
      rw [← e.hasSum_iff, hreindex, pow_succ']
      exact hproduct

private theorem hasSum_degreeCounts {D : Type*} (degree : D → ℕ)
    [∀ j, Finite {d : D // degree d = j}] {Z z : ℝ}
    (hZ : HasSum (fun d : D => z ^ degree d) Z) :
    HasSum (fun j : ℕ => (Nat.card {d : D // degree d = j} : ℝ) * z ^ j) Z := by
  let e := Equiv.sigmaFiberEquiv degree
  have hSigma : HasSum (fun p : Σ j, {d : D // degree d = j} => z ^ degree p.2.1) Z :=
    e.hasSum_iff.mpr hZ
  apply hSigma.sigma
  intro j
  letI := Fintype.ofFinite {d : D // degree d = j}
  have hconstant : (fun d : {d : D // degree d = j} => z ^ degree d.1) = fun _ => z ^ j := by
    funext d
    rw [d.2]
  change HasSum (fun d : {d : D // degree d = j} => z ^ degree d.1) _
  rw [hconstant]
  simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    using hasSum_fintype (fun _ : {d : D // degree d = j} => z ^ j)

/-- The generating function of effective divisors avoiding specified rational
places is obtained by removing exactly their geometric Euler factors. The
coefficients count effective divisors of each degree with the specified
multiplicities zero. -/
theorem hasSum_divisorCounts_avoiding {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    [∀ j, Finite {D : Place →₀ ℕ // degree D = j}]
    {Z z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1)
    (hZ : HasSum (fun D : Place →₀ ℕ => z ^ degree D) Z) :
    HasSum (fun j : ℕ =>
      (Nat.card {D : Place →₀ ℕ // degree D = j ∧ ∀ i, D (place i) = 0} : ℝ)
        * z ^ j) (Z * (1 - z) ^ n) := by
  classical
  let Avoid := {D : Place →₀ ℕ // ∀ i, D (place i) = 0}
  let f : Avoid → ℝ := fun D => z ^ degree D.1
  have hf : Summable f := hZ.summable.comp_injective Subtype.val_injective
  have hProduct : HasSum (fun p : Avoid × (Fin n → ℕ) => f p.1 * z ^ (∑ i, p.2 i)) Z := by
    let e := (splitEffectiveDivisor place).symm
    have hreindex : ((fun D : Place →₀ ℕ => z ^ degree D) ∘ e) =
        fun p : Avoid × (Fin n → ℕ) => f p.1 * z ^ (∑ i, p.2 i) := by
      funext p
      change z ^ degree ((splitEffectiveDivisor place).symm p) = _
      rw [splitEffectiveDivisor_degree place degree hplace, pow_add]
    rw [← hreindex, e.hasSum_iff]
    exact hZ
  have hFactor := hf.hasSum.mul_eq (hasSum_rationalMultiplicities hz hz₁ n) hProduct
  rw [inv_pow, ← div_eq_mul_inv] at hFactor
  have hValue : (∑' D, f D) = Z * (1 - z) ^ n :=
    (div_eq_iff (pow_ne_zero n (sub_pos.mpr hz₁).ne')).mp hFactor
  letI (j : ℕ) : Finite {D : Avoid // degree D.1 = j} :=
    Finite.of_injective (fun D => (⟨D.1.1, D.2⟩ : {D : Place →₀ ℕ // degree D = j}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun d : {D : Place →₀ ℕ // degree D = j} => d.1) h)))
  have hCounts := hasSum_degreeCounts (fun D : Avoid => degree D.1) (hValue ▸ hf.hasSum)
  have hc (j : ℕ) : Nat.card {D : Place →₀ ℕ // degree D = j ∧ ∀ i, D (place i) = 0} =
      Nat.card {D : Avoid // degree D.1 = j} :=
    Nat.card_congr
      { toFun := fun D => ⟨⟨D.1, D.2.2⟩, D.2.1⟩
        invFun := fun D => ⟨D.1.1, D.2, D.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simpa only [← hc] using hCounts

/-- For a jet profile, the omitted factors are precisely those at places
where the prefix is shorter than two. -/
theorem hasSum_divisorCounts_forProfile {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    [∀ j, Finite {D : Place →₀ ℕ // degree D = j}]
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 2) {Z z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1)
    (hZ : HasSum (fun D : Place →₀ ℕ => z ^ degree D) Z) :
    HasSum (fun j : ℕ =>
      (Nat.card {D : Place →₀ ℕ // degree D = j ∧ ∀ i, v i < 2 → D (place i) = 0} : ℝ)
        * z ^ j) (Z * (1 - z) ^ (n - (univ.filter (fun i => v i = 2)).card)) := by
  classical
  let s := univ.filter (fun i => v i < 2)
  let e := (Fintype.equivFin s).symm
  let remaining : Fin (Fintype.card s) ↪ Place :=
    e.toEmbedding.trans ((Function.Embedding.subtype _).trans place)
  have hdegree (i : Fin (Fintype.card s)) (a : ℕ) :
      degree (Finsupp.single (remaining i) a) = a :=
    hplace (e i).1 a
  have hrestrict (D : Place →₀ ℕ) :
      (∀ i, D (remaining i) = 0) ↔ (∀ i, v i < 2 → D (place i) = 0) := by
    constructor
    · intro h i hi
      let j : s := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have hj := h (e.symm j)
      change D (place (e (e.symm j)).1) = 0 at hj
      simpa only [e.apply_symm_apply] using hj
    · intro h i
      exact h (e i).1 (mem_filter.mp (e i).2).2
  have hcard : Fintype.card s = n - (univ.filter (fun i => v i = 2)).card := by
    have hs : s = univ.filter (fun i => ¬v i = 2) := by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      have hi := hv i
      omega
    rw [Fintype.card_coe, hs]
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i = 2)
    rw [card_univ, Fintype.card_fin] at h
    omega
  have hc (j : ℕ) : Nat.card {D : Place →₀ ℕ // degree D = j ∧ ∀ i, D (remaining i) = 0} =
      Nat.card {D : Place →₀ ℕ // degree D = j ∧ ∀ i, v i < 2 → D (place i) = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun D => and_congr_right fun _ => hrestrict D)
  simpa only [hcard, hc] using hasSum_divisorCounts_avoiding remaining degree hdegree hz hz₁ hZ

open Lean in
run_cmd do
  for result in #[``hasSum_divisorCounts_avoiding, ``hasSum_divisorCounts_forProfile] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
