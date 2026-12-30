import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.CommutatorCover
import Mathlib.LinearAlgebra.Dual.Lemmas
import Lean.Util.CollectAxioms

/-!
# Section V: Odd-Order 2-Engel Groups and Artinian Gorenstein Obstructions
(Theorem 8)

This module formalizes:
- `exp_three_isTwoEngel`: every group of exponent `3` is `2`-Engel.
- `hopkins_levi_odd`: every finite odd-order `2`-Engel group has nilpotency class `≤ 3`
  and `γ₃(G)` of exponent dividing `3` (self-contained proof of Hopkins–Levi in odd order).
- `nagata_gorenstein_of_sym_trilinear`: Nagata idealization constructing a
  `StandardGradedArtinianGorenstein4 (ZMod 3) (r + t) (2 * b)` from a totally symmetric
  zero-radical spanning trilinear map `B : L³ → W` of contraction rank `b`.
- `greenMacaulay_bound_20_16`: kernel-verified (`decide`) finite Green–Macaulay exclusion for
  `1 ≤ n ≤ 19` plus analytic lower bound `n - g₃(n) ≥ 10` for `n ≥ 20`, certifying
  `n ≥ 20` and `h ≥ 16`.
- **Theorem 8 (`thm_2engel_a`, `thm_2engel_b`, `thm_2engel_b_exp3`, `thm_2engel_c`):**
  (a) Rigid parameters `(r, b, t, e)` (`[G:Z₂] = 3^{3r}`, `Z = γ₃ ≅ C₃^t`, `Z₂ = G'`,
      `|G| = 3^{3r+3b+t}`, `r - e = 2b + 1`, `e + t ≤ r`, `r ≤ bt`), totally symmetric
      trilinear map `B : (𝔽₃^r)³ → 𝔽₃^t`, and standard graded Artinian Gorenstein algebra
      with Hilbert function `(1, r + t, 2b, r + t, 1)`;
  (b) Every finite odd-order `2`-Engel (or exponent-`3`) group with `|γ₃(H)| ≤ 9` satisfies
      the group Ingleton inequality;
  (c) Every finite odd-order `2`-Engel (or exponent-`3`) violator `H` has a minimal `2`-Engel
      `3`-group violator section `G` with `r + t ≥ 20`, `b ≥ 8`, `r ≥ 17`, `[H : Z₂(H)] ≥ 3^{51}`,
      and `|H| ≥ 3^{78}` (given `PaajanenInput` and `GreenMacaulayInput`).
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped commutatorElement BigOperators

/-! ### Exponent 3 ⇒ 2-Engel, and Hopkins–Levi in odd order -/

/-- Every group of exponent `3` is `2`-Engel (`[[x, y], y] = 1`). -/
theorem exp_three_isTwoEngel {G : Type*} [Group G] (hexp : ∀ g : G, g ^ 3 = 1) :
    IsTwoEngel G := by
  have h1 : ∀ a b : G, a * b * a = b⁻¹ * a⁻¹ * b⁻¹ := by
    intro a b
    have h3 : a * b * a * b * a * b = 1 := by simpa [pow_succ, mul_assoc] using hexp (a * b)
    calc a * b * a = (a * b * a * b * a * b) * b⁻¹ * a⁻¹ * b⁻¹ := by group
      _ = 1 * b⁻¹ * a⁻¹ * b⁻¹ := by rw [h3]
      _ = b⁻¹ * a⁻¹ * b⁻¹ := by group
  have h2 : ∀ a b : G, a * b * a * b = b⁻¹ * a⁻¹ := by
    intro a b
    have h3 : a * b * a * b * a * b = 1 := by simpa [pow_succ, mul_assoc] using hexp (a * b)
    calc a * b * a * b = (a * b * a * b * a * b) * b⁻¹ * a⁻¹ := by group
      _ = 1 * b⁻¹ * a⁻¹ := by rw [h3]
      _ = b⁻¹ * a⁻¹ := by group
  have hcomm : ∀ a b : G, a * (b⁻¹ * a * b) = (b⁻¹ * a * b) * a := by
    intro a b
    have ha := h1 a b⁻¹
    simp only [inv_inv] at ha
    have hb := h2 a b
    have hb3 : b * b * b = 1 := by simpa [pow_succ, mul_assoc] using hexp b
    have hb2 : b * b = b⁻¹ := by
      calc b * b = (b * b * b) * b⁻¹ := by group
        _ = b⁻¹ := by rw [hb3, one_mul]
    have hb_eq : b = b⁻¹ * b⁻¹ := by
      calc b = (b * b * b) * b⁻¹ * b⁻¹ := by group
        _ = b⁻¹ * b⁻¹ := by rw [hb3, one_mul]
    calc a * (b⁻¹ * a * b) = (a * b⁻¹ * a) * b := by group
      _ = (b * a⁻¹ * b) * b := by rw [ha]
      _ = b * a⁻¹ * (b * b) := by group
      _ = b * a⁻¹ * b⁻¹ := by rw [hb2]
      _ = (b⁻¹ * b⁻¹) * a⁻¹ * b⁻¹ := by rw [← hb_eq]
      _ = b⁻¹ * (b⁻¹ * a⁻¹) * b⁻¹ := by group
      _ = b⁻¹ * (a * b * a * b) * b⁻¹ := by rw [← hb]
      _ = (b⁻¹ * a * b) * a := by group
  intro x y
  have hxy := hcomm y x⁻¹
  simp only [inv_inv] at hxy
  have hcy : ⁅x, y⁆ * y = y * ⁅x, y⁆ := by
    change (x * y * x⁻¹ * y⁻¹) * y = y * (x * y * x⁻¹ * y⁻¹)
    calc (x * y * x⁻¹ * y⁻¹) * y = (x * y * x⁻¹) * y * y⁻¹ := by group
      _ = (y * (x * y * x⁻¹)) * y⁻¹ := by rw [← hxy]
      _ = y * (x * y * x⁻¹ * y⁻¹) := by group
  change ⁅x, y⁆ * y * ⁅x, y⁆⁻¹ * y⁻¹ = 1
  rw [hcy]; group

/-- Elementary commutator calculus in a `2`-Engel group. -/
private lemma twoEngel_comm_right {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    ⁅x, y⁆ * y = y * ⁅x, y⁆ := by
  have h := h2E x y
  change ⁅x, y⁆ * y * ⁅x, y⁆⁻¹ * y⁻¹ = 1 at h
  calc ⁅x, y⁆ * y = (⁅x, y⁆ * y * ⁅x, y⁆⁻¹ * y⁻¹) * y * ⁅x, y⁆ := by group
    _ = 1 * y * ⁅x, y⁆ := by rw [h]
    _ = y * ⁅x, y⁆ := by group

private lemma twoEngel_comm_left {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    ⁅x, y⁆ * x = x * ⁅x, y⁆ := by
  have h := twoEngel_comm_right h2E y x
  have hinv : ⁅y, x⁆ = ⁅x, y⁆⁻¹ := (commutatorElement_inv x y).symm
  rw [hinv] at h
  calc ⁅x, y⁆ * x = ⁅x, y⁆ * (x * ⁅x, y⁆⁻¹) * ⁅x, y⁆ := by group
    _ = ⁅x, y⁆ * (⁅x, y⁆⁻¹ * x) * ⁅x, y⁆ := by rw [← h]
    _ = x * ⁅x, y⁆ := by group

private lemma twoEngel_conj_left {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    x * y * x⁻¹ = y * ⁅x, y⁆ := by
  have hc := twoEngel_comm_right h2E x y
  calc x * y * x⁻¹ = (x * y * x⁻¹ * y⁻¹) * y := by group
    _ = ⁅x, y⁆ * y := rfl
    _ = y * ⁅x, y⁆ := hc

private lemma twoEngel_conj_right {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    y * x * y⁻¹ = x * ⁅x, y⁆⁻¹ := by
  rw [twoEngel_conj_left h2E y x, commutatorElement_inv]

lemma twoEngel_inv_left {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  calc ⁅x⁻¹, y⁆ = x⁻¹ * (y * x * y⁻¹) := by simp [commutatorElement_def, mul_assoc]
    _ = x⁻¹ * (x * ⁅x, y⁆⁻¹) := by rw [twoEngel_conj_right h2E x y]
    _ = ⁅x, y⁆⁻¹ := by group

private lemma twoEngel_inv_right {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  calc ⁅x, y⁻¹⁆ = ⁅y⁻¹, x⁆⁻¹ := (commutatorElement_inv y⁻¹ x).symm
    _ = (⁅y, x⁆⁻¹)⁻¹ := by rw [twoEngel_inv_left h2E y x]
    _ = ⁅y, x⁆ := inv_inv _
    _ = ⁅x, y⁆⁻¹ := (commutatorElement_inv x y).symm

private lemma twoEngel_conj_inv_right {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y : G) :
    y⁻¹ * x * y = x * ⁅x, y⁆ := by
  have h := twoEngel_conj_right h2E x y⁻¹
  simp only [inv_inv, twoEngel_inv_right h2E] at h
  exact h

/-- In any `2`-Engel group, the triple commutator `T(x, y, z) = ⁅⁅x, y⁆, z⁆` is alternating in
    its last two arguments: `⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆⁻¹`. -/
lemma twoEngel_triple_swap23 {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y z : G) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆⁻¹ := by
  set u := ⁅x, y⁆
  set v := ⁅x, z⁆
  have h1 : ⁅x, y * z⁆ = u * ⁅u, z⁆ * v := by
    have hxy : x * y * x⁻¹ = y * u := twoEngel_conj_left h2E x y
    have hxz : x * z * x⁻¹ = z * v := twoEngel_conj_left h2E x z
    have hcomm_yz := twoEngel_comm_right h2E x (y * z)
    calc ⁅x, y * z⁆ = (y * z)⁻¹ * ((y * z) * ⁅x, y * z⁆) := by group
      _ = (y * z)⁻¹ * (⁅x, y * z⁆ * (y * z)) := by rw [← hcomm_yz]
      _ = z⁻¹ * y⁻¹ * (x * y * x⁻¹) * (x * z * x⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = z⁻¹ * y⁻¹ * (y * u) * (z * v) := by rw [hxy, hxz]
      _ = (z⁻¹ * u * z) * v := by group
      _ = u * ⁅u, z⁆ * v := by rw [twoEngel_conj_inv_right h2E u z]
  have h2 : ⁅x, y * z⁆ = u * ⁅v, y⁆⁻¹ * v := by
    have hxy : x * y * x⁻¹ = y * u := twoEngel_conj_left h2E x y
    have hxz : x * z * x⁻¹ = v * z := by
      rw [twoEngel_conj_left h2E x z, twoEngel_comm_right h2E x z]
    have hyu : y * u * y⁻¹ = u := by
      have hc := twoEngel_comm_right h2E x y
      calc y * u * y⁻¹ = (u * y) * y⁻¹ := by rw [← hc]
        _ = u := by group
    have hyv : y * v * y⁻¹ = ⁅v, y⁆⁻¹ * v := by
      rw [twoEngel_conj_right h2E v y]
      have hc := twoEngel_comm_left h2E v y
      calc v * ⁅v, y⁆⁻¹ = ⁅v, y⁆⁻¹ * (⁅v, y⁆ * v) * ⁅v, y⁆⁻¹ := by group
        _ = ⁅v, y⁆⁻¹ * (v * ⁅v, y⁆) * ⁅v, y⁆⁻¹ := by rw [hc]
        _ = ⁅v, y⁆⁻¹ * v := by group
    calc ⁅x, y * z⁆ = (x * y * x⁻¹) * (x * z * x⁻¹) * z⁻¹ * y⁻¹ := by
          simp only [commutatorElement_def]; group
      _ = (y * u) * (v * z) * z⁻¹ * y⁻¹ := by rw [hxy, hxz]
      _ = (y * u * y⁻¹) * (y * v * y⁻¹) := by group
      _ = u * (⁅v, y⁆⁻¹ * v) := by rw [hyu, hyv]
      _ = u * ⁅v, y⁆⁻¹ * v := by group
  have heq : u * ⁅u, z⁆ * v = u * ⁅v, y⁆⁻¹ * v := h1.symm.trans h2
  have heq' : u * ⁅u, z⁆ = u * ⁅v, y⁆⁻¹ := mul_right_cancel heq
  exact mul_left_cancel heq'

/-- In any `2`-Engel group, `⁅⁅x, y⁆, z⁆ ^ 3 = 1` for all `x, y, z : G`. -/
private lemma twoEngel_triple_cube {G : Type*} [Group G] (h2E : IsTwoEngel G) (x y z : G) :
    ⁅⁅x, y⁆, z⁆ ^ 3 = 1 := by
  have h12 : ∀ a b c : G, ⁅⁅b, a⁆, c⁆ = ⁅⁅a, b⁆, c⁆⁻¹ := fun a b c => by
    rw [← commutatorElement_inv a b, twoEngel_inv_left h2E]
  have h23 : ∀ a b c : G, ⁅⁅a, c⁆, b⁆ = ⁅⁅a, b⁆, c⁆⁻¹ := fun a b c => by
    rw [twoEngel_triple_swap23 h2E a c b]
  have hcyc : ∀ a b c : G, ⁅⁅b, c⁆, a⁆ = ⁅⁅a, b⁆, c⁆ := fun a b c => by
    rw [h23 b a c, h12 a b c, inv_inv]
  have hcomm_x : ∀ a b c : G, a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹ = ⁅⁅a, b⁆, c⁆⁻¹ := by
    intro a b c
    rw [twoEngel_inv_left h2E a b, twoEngel_inv_left h2E ⁅a, b⁆ c]
    have hc : ⁅⁅b, c⁆, a⁆ * a = a * ⁅⁅b, c⁆, a⁆ := twoEngel_comm_right h2E ⁅b, c⁆ a
    rw [hcyc a b c] at hc
    calc a * ⁅⁅a, b⁆, c⁆⁻¹ * a⁻¹ = (a * ⁅⁅a, b⁆, c⁆⁻¹ * a⁻¹) * (⁅⁅a, b⁆, c⁆ * a) * a⁻¹ * ⁅⁅a, b⁆, c⁆⁻¹ := by group
      _ = (a * ⁅⁅a, b⁆, c⁆⁻¹ * a⁻¹) * (a * ⁅⁅a, b⁆, c⁆) * a⁻¹ * ⁅⁅a, b⁆, c⁆⁻¹ := by rw [hc]
      _ = ⁅⁅a, b⁆, c⁆⁻¹ := by group
  -- Hall–Witt identity: `(x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹) * (z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹) * (y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹) = 1`!
  have hHW : (x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹) * (z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹) * (y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹) = 1 := by
    simp only [commutatorElement_def]; group
  rw [hcomm_x x y z, hcomm_x z x y, hcomm_x y z x, hcyc x y z, hcyc y z x, hcyc x y z] at hHW
  have hinv3 : (⁅⁅x, y⁆, z⁆ ^ 3)⁻¹ = 1 := by
    calc (⁅⁅x, y⁆, z⁆ ^ 3)⁻¹ = ⁅⁅x, y⁆, z⁆⁻¹ * ⁅⁅x, y⁆, z⁆⁻¹ * ⁅⁅x, y⁆, z⁆⁻¹ := by
          simp [pow_succ]; group
      _ = 1 := hHW
  exact inv_eq_one.mp hinv3

/-- **Hopkins–Levi theorem for finite odd-order `2`-Engel groups** (self-contained proof):
    Every finite odd-order `2`-Engel group `G` has nilpotency class at most `3`
    (`(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥`) and `∀ z ∈ γ₃(G), z ^ 3 = 1`. -/
theorem hopkins_levi_odd {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (h2E : IsTwoEngel G) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ∧
    ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries 2, z ^ 3 = 1 := by
  have h12 : ∀ a b c : G, ⁅⁅b, a⁆, c⁆ = ⁅⁅a, b⁆, c⁆⁻¹ := fun a b c => by
    rw [← commutatorElement_inv a b, twoEngel_inv_left h2E]
  have h23 : ∀ a b c : G, ⁅⁅a, c⁆, b⁆ = ⁅⁅a, b⁆, c⁆⁻¹ := fun a b c => by
    rw [twoEngel_triple_swap23 h2E a c b]
  have hcyc : ∀ a b c : G, ⁅⁅b, c⁆, a⁆ = ⁅⁅a, b⁆, c⁆ := fun a b c => by
    rw [h23 b a c, h12 a b c, inv_inv]
  -- Step 1: Every triple commutator `⁅⁅a, b⁆, c⁆` is central (`⁅⁅⁅a, b⁆, c⁆, d⁆ = 1`)!
  have htriple_central : ∀ a b c d : G, ⁅⁅⁅a, b⁆, c⁆, d⁆ = 1 := by
    intro a b c d
    let F : G → G → G → G → G := fun x y z w => ⁅⁅⁅x, y⁆, z⁆, w⁆
    have hF_swap12 : ∀ x y z w, F y x z w = (F x y z w)⁻¹ := fun x y z w => by
      change ⁅⁅⁅y, x⁆, z⁆, w⁆ = ⁅⁅⁅x, y⁆, z⁆, w⁆⁻¹
      rw [h12 x y z, twoEngel_inv_left h2E]
    have hF_swap23 : ∀ x y z w, F x z y w = (F x y z w)⁻¹ := fun x y z w => by
      change ⁅⁅⁅x, z⁆, y⁆, w⁆ = ⁅⁅⁅x, y⁆, z⁆, w⁆⁻¹
      rw [h23 x y z, twoEngel_inv_left h2E]
    have hF_swap34 : ∀ x y z w, F x y w z = (F x y z w)⁻¹ := fun x y z w => by
      change ⁅⁅⁅x, y⁆, w⁆, z⁆ = ⁅⁅⁅x, y⁆, z⁆, w⁆⁻¹
      exact h23 ⁅x, y⁆ z w
    have hF_even : F c d a b = F a b c d := by
      calc F c d a b = (F c a d b)⁻¹ := hF_swap23 c a d b
        _ = ((F c a b d)⁻¹)⁻¹ := by rw [hF_swap34 c a b d]
        _ = F c a b d := inv_inv _
        _ = (F a c b d)⁻¹ := hF_swap12 a c b d
        _ = ((F a b c d)⁻¹)⁻¹ := by rw [hF_swap23 a b c d]
        _ = F a b c d := inv_inv _
    have hF_comm : ∀ x y z w, F x y z w = ⁅⁅z, w⁆, ⁅x, y⁆⁆ := fun x y z w => by
      change ⁅⁅⁅x, y⁆, z⁆, w⁆ = ⁅⁅z, w⁆, ⁅x, y⁆⁆
      rw [hcyc ⁅x, y⁆ z w]
    have hF_inv : F c d a b = (F a b c d)⁻¹ := by
      rw [hF_comm c d a b, hF_comm a b c d, ← commutatorElement_inv]
    have hsq : F a b c d ^ 2 = 1 := by
      calc F a b c d ^ 2 = F a b c d * F a b c d := sq _
        _ = F a b c d * F c d a b := by rw [hF_even]
        _ = F a b c d * (F a b c d)⁻¹ := by rw [hF_inv]
        _ = 1 := mul_inv_cancel _
    have hdvd : orderOf (F a b c d) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hord_odd : Odd (orderOf (F a b c d)) :=
      Odd.of_dvd_nat hodd (orderOf_dvd_natCard _)
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact orderOf_eq_one_iff.mp h1
    · rw [h2] at hord_odd; exact absurd hord_odd (by decide)
  -- Step 2: Every `⁅x, z⁆` for `x ∈ γ₂(G) = (⊤ : Subgroup G).lowerCentralSeries 1` and `z : G`
  -- is central and satisfies `⁅x, z⁆ ^ 3 = 1`!
  -- First show `⁅x, y⁆` for `x ∈ G'` is a product of triple commutators? Even simpler:
  -- The map `x ↦ ⁅x, z⁆` is a homomorphism on `G'`? Wait: if `⁅u, z⁆ ∈ Z(G)` and `⁅v, z⁆ ∈ Z(G)`,
  -- then `⁅u * v, z⁆ = u * ⁅v, z⁆ * u⁻¹ * ⁅u, z⁆ = ⁅v, z⁆ * ⁅u, z⁆`!!
  have hcomm_Z_of_G' : ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries 1, ∀ z : G,
      ⁅x, z⁆ ∈ Subgroup.center G ∧ ⁅x, z⁆ ^ 3 = 1 := by
    intro x hx
    rw [Subgroup.top_lowerCentralSeries_one] at hx
    change x ∈ ⁅(⊤ : Subgroup G), ⊤⁆ at hx
    rw [Subgroup.commutator_def] at hx
    refine Subgroup.closure_induction
      (p := fun x _ => ∀ z : G, ⁅x, z⁆ ∈ Subgroup.center G ∧ ⁅x, z⁆ ^ 3 = 1)
      (fun g hg z => ?_)
      (fun z => by simp [Subgroup.mem_center_iff])
      (fun a b _ _ ha hb z => ?_)
      (fun a _ ha z => ?_)
      hx
    · rcases hg with ⟨u, _, v, _, rfl⟩
      refine ⟨Subgroup.mem_center_iff.mpr (fun d => ?_), twoEngel_triple_cube h2E u v z⟩
      have h0 := htriple_central u v z d
      change ⁅⁅u, v⁆, z⁆ * d * ⁅⁅u, v⁆, z⁆⁻¹ * d⁻¹ = 1 at h0
      calc d * ⁅⁅u, v⁆, z⁆ = (⁅⁅u, v⁆, z⁆ * d * ⁅⁅u, v⁆, z⁆⁻¹ * d⁻¹)⁻¹ * ⁅⁅u, v⁆, z⁆ * d := by group
        _ = 1⁻¹ * ⁅⁅u, v⁆, z⁆ * d := by rw [h0]
        _ = ⁅⁅u, v⁆, z⁆ * d := by group
    · obtain ⟨haZ, ha3⟩ := ha z
      obtain ⟨hbZ, hb3⟩ := hb z
      have hmul : ⁅a * b, z⁆ = ⁅b, z⁆ * ⁅a, z⁆ := by
        have hbz : a * ⁅b, z⁆ = ⁅b, z⁆ * a := Subgroup.mem_center_iff.mp hbZ a
        calc ⁅a * b, z⁆ = a * (b * z * b⁻¹ * z⁻¹) * a⁻¹ * (a * z * a⁻¹ * z⁻¹) := by
              simp only [commutatorElement_def]; group
          _ = (a * ⁅b, z⁆) * a⁻¹ * ⁅a, z⁆ := rfl
          _ = (⁅b, z⁆ * a) * a⁻¹ * ⁅a, z⁆ := by rw [hbz]
          _ = ⁅b, z⁆ * ⁅a, z⁆ := by group
      rw [hmul]
      refine ⟨(Subgroup.center G).mul_mem hbZ haZ, ?_⟩
      have hcomm_ab : ⁅b, z⁆ * ⁅a, z⁆ = ⁅a, z⁆ * ⁅b, z⁆ :=
        (Subgroup.mem_center_iff.mp hbZ ⁅a, z⁆).symm
      rw [Commute.mul_pow hcomm_ab, hb3, ha3, one_mul]
    · obtain ⟨haZ, ha3⟩ := ha z
      rw [twoEngel_inv_left h2E a z]
      exact ⟨(Subgroup.center G).inv_mem haZ, by rw [inv_pow, ha3, inv_one]⟩
  -- Step 3: `γ₃(G) = (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G` and has exponent dividing `3`!
  have hγ3_Z_and_exp : ∀ w ∈ (⊤ : Subgroup G).lowerCentralSeries 2,
      w ∈ Subgroup.center G ∧ w ^ 3 = 1 := by
    intro w hw
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def] at hw
    refine Subgroup.closure_induction
      (p := fun w _ => w ∈ Subgroup.center G ∧ w ^ 3 = 1)
      (fun g hg => ?_)
      ⟨(Subgroup.center G).one_mem, one_pow 3⟩
      (fun a b _ _ ⟨haZ, ha3⟩ ⟨hbZ, hb3⟩ => ⟨(Subgroup.center G).mul_mem haZ hbZ, by
        have hc : a * b = b * a := (Subgroup.mem_center_iff.mp haZ b).symm
        rw [Commute.mul_pow hc, ha3, hb3, one_mul]⟩)
      (fun a _ ⟨haZ, ha3⟩ => ⟨(Subgroup.center G).inv_mem haZ, by rw [inv_pow, ha3, inv_one]⟩)
      hw
    rcases hg with ⟨x, hx, z, _, rfl⟩
    exact hcomm_Z_of_G' x hx z
  refine ⟨?_, fun z hz => (hγ3_Z_and_exp z hz).2⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro w hw d _
  exact Subgroup.mem_center_iff.mp (hγ3_Z_and_exp w hw).1 d

/-! ### Nagata idealization: symmetric trilinear map → Artinian Gorenstein algebra -/

/-- Given finite-dimensional `F`-vector spaces `L` (dim `r`) and `W` (dim `t`), and a totally
    symmetric trilinear map `B : L →ₗ[F] L →ₗ[F] L →ₗ[F] W` with zero radical, spanning image,
    and contraction subspace `A₂ := span {B x y | x, y : L} ≤ (L →ₗ[F] W)` of dimension `b`,
    the Nagata idealization `A ⊕ M` is a `StandardGradedArtinianGorenstein4 F (r + t) (2 * b)`. -/
theorem nagata_gorenstein_of_sym_trilinear
    {F : Type} [Field F]
    {L W : Type} [AddCommGroup L] [Module F L] [Module.Finite F L]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    {r b t : ℕ}
    (hL_dim : Module.finrank F L = r) (hW_dim : Module.finrank F W = t) (hr : 0 < r)
    (B : L →ₗ[F] L →ₗ[F] L →ₗ[F] W)
    (hB_sym12 : ∀ x y z, B x y z = B y x z)
    (hB_sym23 : ∀ x y z, B x y z = B x z y)
    (hB_rad : ∀ x : L, (∀ y z : L, B x y z = 0) → x = 0)
    (hB_span : ∀ w : W, w ∈ Submodule.span F {z | ∃ x y u : L, B x y u = z})
    (hA2_dim : Module.finrank F
      (Submodule.span F {f : L →ₗ[F] W | ∃ x y : L, B x y = f}) = b) :
    Nonempty (StandardGradedArtinianGorenstein4 F (r + t) (2 * b)) := by
  classical
  let A2 : Submodule F (L →ₗ[F] W) := Submodule.span F {f : L →ₗ[F] W | ∃ x y : L, B x y = f}
  have hB_mem : ∀ x y : L, B x y ∈ A2 := fun x y => Submodule.subset_span ⟨x, y, rfl⟩
  -- Helper: any nonzero vector in a vector space over `F` is separated from `0` by a dual functional.
  have hex_dual : ∀ {E : Type} [AddCommGroup E] [Module F E] (v : E), v ≠ 0 →
      ∃ φ : Module.Dual F E, φ v ≠ 0 := by
    intro E _ _ v hv
    let bas := Module.Basis.ofVectorSpace F E
    by_contra hall; push Not at hall
    apply hv
    rw [← bas.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_eq_zero; intro i _
    have h0 : bas.coord i v = 0 := hall (bas.coord i)
    simp only [smul_eq_zero]; left; exact h0
  -- Helper: in a finite-dimensional vector space `E` over a field `F`, a subspace `S ≤ E`
  -- equals `⊤` iff every `φ : Module.Dual F E` vanishing on `S` is `0`.
  have htop_of_dual_ann : ∀ {E : Type} [AddCommGroup E] [Module F E] [Module.Finite F E]
      (S : Submodule F E), (∀ φ : Module.Dual F E, (∀ x ∈ S, φ x = 0) → φ = 0) → S = ⊤ := by
    intro E _ _ _ S hS
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : E, v ∉ S := by
      by_contra hall; push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    have hq_ne : (Submodule.Quotient.mk v : E ⧸ S) ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    obtain ⟨ψ, hψ⟩ := hex_dual (Submodule.Quotient.mk v : E ⧸ S) hq_ne
    let φ : Module.Dual F E := ψ.comp S.mkQ
    have hφ0 : ∀ x ∈ S, φ x = 0 := fun x hx => by
      change ψ (S.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
    have hφ_eq0 := hS φ hφ0
    have : ψ (Submodule.Quotient.mk v) = 0 := by
      change φ v = 0; rw [hφ_eq0]; rfl
    exact hψ this
  -- Define `Gor₁ = L × Dual W`, `Gor₂ = A2 × Dual A2`, `Gor₃ = W × Dual L`!
  let Gor₁ := L × Module.Dual F W
  let Gor₂ := ↥A2 × Module.Dual F ↥A2
  let Gor₃ := W × Module.Dual F L
  have hdim1 : Module.finrank F Gor₁ = r + t := by
    rw [Module.finrank_prod, hL_dim, Subspace.dual_finrank_eq, hW_dim]
  have hdim2 : Module.finrank F Gor₂ = 2 * b := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, hA2_dim, two_mul]
  have hdim3 : Module.finrank F Gor₃ = r + t := by
    rw [Module.finrank_prod, hW_dim, Subspace.dual_finrank_eq, hL_dim, add_comm]
  -- Multiplication `mul11 : Gor₁ →ₗ Gor₁ →ₗ Gor₂`:
  -- `mul11 (x₁, φ₁) (x₂, φ₂) = (⟨B x₁ x₂, _⟩, fun f => φ₁ (f.1 x₂) + φ₂ (f.1 x₁))`
  let mul11 : Gor₁ →ₗ[F] Gor₁ →ₗ[F] Gor₂ :=
    LinearMap.mk₂ F
      (fun a₁ a₂ =>
        (⟨B a₁.1 a₂.1, hB_mem a₁.1 a₂.1⟩,
         { toFun := fun f => a₁.2 (f.1 a₂.1) + a₂.2 (f.1 a₁.1)
           map_add' := fun f g => by simp [add_add_add_comm]
           map_smul' := fun c f => by simp [mul_add] }))
      (fun a₁ a₁' a₂ => by
        ext x
        · change B (a₁.1 + a₁'.1) a₂.1 x = B a₁.1 a₂.1 x + B a₁'.1 a₂.1 x; simp
        · change (a₁.2 + a₁'.2) (x.1 a₂.1) + a₂.2 (x.1 (a₁.1 + a₁'.1)) =
            (a₁.2 (x.1 a₂.1) + a₂.2 (x.1 a₁.1)) + (a₁'.2 (x.1 a₂.1) + a₂.2 (x.1 a₁'.1))
          simp; ring)
      (fun c a₁ a₂ => by
        ext x
        · change B (c • a₁.1) a₂.1 x = c • B a₁.1 a₂.1 x; simp
        · change (c • a₁.2) (x.1 a₂.1) + a₂.2 (x.1 (c • a₁.1)) =
            c * (a₁.2 (x.1 a₂.1) + a₂.2 (x.1 a₁.1))
          simp; ring)
      (fun a₁ a₂ a₂' => by
        ext x
        · change B a₁.1 (a₂.1 + a₂'.1) x = B a₁.1 a₂.1 x + B a₁.1 a₂'.1 x; simp
        · change a₁.2 (x.1 (a₂.1 + a₂'.1)) + (a₂.2 + a₂'.2) (x.1 a₁.1) =
            (a₁.2 (x.1 a₂.1) + a₂.2 (x.1 a₁.1)) + (a₁.2 (x.1 a₂'.1) + a₂'.2 (x.1 a₁.1))
          simp; ring)
      (fun c a₁ a₂ => by
        ext x
        · change B a₁.1 (c • a₂.1) x = c • B a₁.1 a₂.1 x; simp
        · change a₁.2 (x.1 (c • a₂.1)) + (c • a₂.2) (x.1 a₁.1) =
            c * (a₁.2 (x.1 a₂.1) + a₂.2 (x.1 a₁.1))
          simp; ring)
  -- Surjectivity of `mul11`:
  have hmul11_surj : ∀ y : Gor₂, y ∈ Submodule.span F {z | ∃ a b : Gor₁, mul11 a b = z} := by
    set S := Submodule.span F {z : Gor₂ | ∃ a b : Gor₁, mul11 a b = z}
    suffices hS : S = ⊤ by intro y; rw [hS]; trivial
    -- Step A: `(f, 0) ∈ S` for every `f ∈ A2` (since `mul11 (x, 0) (y, 0) = (B x y, 0)`!).
    have hfirst : ∀ f : ↥A2, ((f, 0) : Gor₂) ∈ S := by
      intro ⟨f, hf⟩
      refine Submodule.span_induction
        (p := fun f hf => ((⟨f, hf⟩, 0) : Gor₂) ∈ S)
        (fun f hf => ?_)
        (by exact S.zero_mem)
        (fun f₁ f₂ hf₁ hf₂ h1 h2 => by
          have heq : ((⟨f₁ + f₂, A2.add_mem hf₁ hf₂⟩, 0) : Gor₂) = (⟨f₁, hf₁⟩, 0) + (⟨f₂, hf₂⟩, 0) :=
            Prod.ext (Subtype.ext rfl) (add_zero 0).symm
          rw [heq]; exact S.add_mem h1 h2)
        (fun c f hf h1 => by
          have heq : ((⟨c • f, A2.smul_mem c hf⟩, 0) : Gor₂) = c • (⟨f, hf⟩, 0) :=
            Prod.ext (Subtype.ext rfl) (smul_zero c).symm
          rw [heq]; exact S.smul_mem c h1)
        hf
      rcases hf with ⟨x, y, rfl⟩
      refine Submodule.subset_span ⟨(x, 0), (y, 0), ?_⟩
      ext u <;> simp [mul11]
    -- Step B: `(0, ψ) ∈ S` for every `ψ : Dual A2`!
    have hsecond : ∀ ψ : Module.Dual F ↥A2, (((0 : ↥A2), ψ) : Gor₂) ∈ S := by
      let S2 : Submodule F (Module.Dual F ↥A2) :=
        Submodule.span F {ψ | ∃ (x : L) (φ : Module.Dual F W),
          ψ = { toFun := fun f => φ (f.1 x)
                map_add' := fun f g => by simp
                map_smul' := fun c f => by simp }}
      have hS2_top : S2 = ⊤ := by
        apply htop_of_dual_ann S2
        intro η hη
        let evEquiv := Module.evalEquiv F ↥A2
        let f₀ : ↥A2 := evEquiv.symm η
        have hη_eq : ∀ ψ : Module.Dual F ↥A2, η ψ = ψ f₀ := fun ψ => by
          have h1 := evEquiv.apply_symm_apply η
          exact congrArg (fun g : Module.Dual F (Module.Dual F ↥A2) => g ψ) h1.symm
        have hf₀_zero : f₀ = 0 := by
          apply Subtype.ext; ext x
          by_contra hne
          obtain ⟨φ, hφ⟩ := hex_dual (f₀.1 x) hne
          let ψ : Module.Dual F ↥A2 :=
            { toFun := fun f => φ (f.1 x)
              map_add' := fun f g => by simp
              map_smul' := fun c f => by simp }
          have hψ_mem : ψ ∈ S2 := Submodule.subset_span ⟨x, φ, rfl⟩
          have h0 : η ψ = 0 := hη ψ hψ_mem
          rw [hη_eq] at h0
          exact hφ h0
        ext ψ; rw [hη_eq, hf₀_zero, map_zero]; rfl
      intro ψ
      have hψ_mem : ψ ∈ S2 := hS2_top ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun ψ _ => (((0 : ↥A2), ψ) : Gor₂) ∈ S)
        (fun ψ hψ => ?_)
        S.zero_mem
        (fun ψ₁ ψ₂ _ _ h1 h2 => by
          have heq : (((0 : ↥A2), ψ₁ + ψ₂) : Gor₂) = (0, ψ₁) + (0, ψ₂) :=
            Prod.ext (add_zero 0).symm rfl
          rw [heq]; exact S.add_mem h1 h2)
        (fun c ψ _ h1 => by
          have heq : (((0 : ↥A2), c • ψ) : Gor₂) = c • (0, ψ) :=
            Prod.ext (smul_zero c).symm rfl
          rw [heq]; exact S.smul_mem c h1)
        hψ_mem
      rcases hψ with ⟨x, φ, rfl⟩
      refine Submodule.subset_span ⟨(x, 0), (0, φ), ?_⟩
      ext u <;> simp [mul11]
    rw [eq_top_iff]
    rintro ⟨f, ψ⟩ _
    have hsplit : (f, ψ) = (f, 0) + (0, ψ) := by ext <;> simp
    rw [hsplit]
    exact S.add_mem (hfirst f) (hsecond ψ)
  -- Multiplication `mul12 : Gor₁ →ₗ Gor₂ →ₗ Gor₃`:
  -- `mul12 (x, φ) (f, ψ) = (f.1 x, fun y => φ (f.1 y) + ψ ⟨B x y, _⟩)`
  let mul12 : Gor₁ →ₗ[F] Gor₂ →ₗ[F] Gor₃ :=
    LinearMap.mk₂ F
      (fun a b =>
        (b.1.1 a.1,
         { toFun := fun y => a.2 (b.1.1 y) + b.2 ⟨B a.1 y, hB_mem a.1 y⟩
           map_add' := fun y₁ y₂ => by
             have hsub : (⟨B a.1 (y₁ + y₂), hB_mem a.1 (y₁ + y₂)⟩ : ↥A2) =
                 ⟨B a.1 y₁, hB_mem a.1 y₁⟩ + ⟨B a.1 y₂, hB_mem a.1 y₂⟩ := by
               apply Subtype.ext; simp
             rw [hsub, map_add, map_add, map_add]; ring
           map_smul' := fun c y => by
             have hsub : (⟨B a.1 (c • y), hB_mem a.1 (c • y)⟩ : ↥A2) =
                 c • ⟨B a.1 y, hB_mem a.1 y⟩ := by
               apply Subtype.ext; simp
             rw [hsub, map_smul, map_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring }))
      (fun a a' b => by
        apply Prod.ext
        · change b.1.1 (a.1 + a'.1) = b.1.1 a.1 + b.1.1 a'.1; simp
        · ext y
          change (a.2 + a'.2) (b.1.1 y) + b.2 ⟨B (a.1 + a'.1) y, hB_mem (a.1 + a'.1) y⟩ =
            (a.2 (b.1.1 y) + b.2 ⟨B a.1 y, hB_mem a.1 y⟩) + (a'.2 (b.1.1 y) + b.2 ⟨B a'.1 y, hB_mem a'.1 y⟩)
          have hsub : (⟨B (a.1 + a'.1) y, hB_mem (a.1 + a'.1) y⟩ : ↥A2) =
              ⟨B a.1 y, hB_mem a.1 y⟩ + ⟨B a'.1 y, hB_mem a'.1 y⟩ := by
            apply Subtype.ext; simp
          rw [hsub, map_add]; simp; ring)
      (fun c a b => by
        apply Prod.ext
        · change b.1.1 (c • a.1) = c • b.1.1 a.1; simp
        · ext y
          change (c • a.2) (b.1.1 y) + b.2 ⟨B (c • a.1) y, hB_mem (c • a.1) y⟩ =
            c * (a.2 (b.1.1 y) + b.2 ⟨B a.1 y, hB_mem a.1 y⟩)
          have hsub : (⟨B (c • a.1) y, hB_mem (c • a.1) y⟩ : ↥A2) =
              c • ⟨B a.1 y, hB_mem a.1 y⟩ := by
            apply Subtype.ext; simp
          rw [hsub, map_smul]; simp; ring)
      (fun a b b' => by
        apply Prod.ext
        · change (b.1.1 + b'.1.1) a.1 = b.1.1 a.1 + b'.1.1 a.1; simp
        · ext y
          change a.2 ((b.1.1 + b'.1.1) y) + (b.2 + b'.2) ⟨B a.1 y, hB_mem a.1 y⟩ =
            (a.2 (b.1.1 y) + b.2 ⟨B a.1 y, hB_mem a.1 y⟩) + (a.2 (b'.1.1 y) + b'.2 ⟨B a.1 y, hB_mem a.1 y⟩)
          simp; ring)
      (fun c a b => by
        apply Prod.ext
        · change (c • b.1.1) a.1 = c • b.1.1 a.1; simp
        · ext y
          change a.2 ((c • b.1.1) y) + (c • b.2) ⟨B a.1 y, hB_mem a.1 y⟩ =
            c * (a.2 (b.1.1 y) + b.2 ⟨B a.1 y, hB_mem a.1 y⟩)
          simp; ring)
  -- Surjectivity of `mul12`:
  have hmul12_surj : ∀ y : Gor₃, y ∈ Submodule.span F {z | ∃ a : Gor₁, ∃ b : Gor₂, mul12 a b = z} := by
    set S := Submodule.span F {z : Gor₃ | ∃ a : Gor₁, ∃ b : Gor₂, mul12 a b = z}
    suffices hS : S = ⊤ by intro y; rw [hS]; trivial
    have hfirst : ∀ w : W, ((w, 0) : Gor₃) ∈ S := by
      intro w
      refine Submodule.span_induction
        (p := fun w _ => ((w, 0) : Gor₃) ∈ S)
        (fun w hw => ?_)
        S.zero_mem
        (fun w₁ w₂ _ _ h1 h2 => by
          have heq : ((w₁ + w₂, 0) : Gor₃) = (w₁, 0) + (w₂, 0) :=
            Prod.ext rfl (add_zero 0).symm
          rw [heq]; exact S.add_mem h1 h2)
        (fun c w _ h1 => by
          have heq : ((c • w, 0) : Gor₃) = c • (w, 0) :=
            Prod.ext rfl (smul_zero c).symm
          rw [heq]; exact S.smul_mem c h1)
        (hB_span w)
      rcases hw with ⟨x, y, u, rfl⟩
      refine Submodule.subset_span ⟨(u, 0), (⟨B x y, hB_mem x y⟩, 0), ?_⟩
      apply Prod.ext
      · rfl
      · ext z; simp [mul12]
    have hsecond : ∀ η : Module.Dual F L, (((0 : W), η) : Gor₃) ∈ S := by
      let S2 : Submodule F (Module.Dual F L) :=
        Submodule.span F {η | ∃ (x : L) (ψ : Module.Dual F ↥A2),
          η = { toFun := fun y => ψ ⟨B x y, hB_mem x y⟩
                map_add' := fun y₁ y₂ => by
                  have : (⟨B x (y₁ + y₂), hB_mem x (y₁ + y₂)⟩ : ↥A2) =
                      ⟨B x y₁, hB_mem x y₁⟩ + ⟨B x y₂, hB_mem x y₂⟩ := by apply Subtype.ext; simp
                  rw [this, map_add]
                map_smul' := fun c y => by
                  have : (⟨B x (c • y), hB_mem x (c • y)⟩ : ↥A2) =
                      c • ⟨B x y, hB_mem x y⟩ := by apply Subtype.ext; simp
                  rw [this, map_smul]; rfl }}
      have hS2_top : S2 = ⊤ := by
        apply htop_of_dual_ann S2
        intro ζ hζ
        let evEquiv := Module.evalEquiv F L
        let y₀ : L := evEquiv.symm ζ
        have hζ_eq : ∀ η : Module.Dual F L, ζ η = η y₀ := fun η => by
          have h1 := evEquiv.apply_symm_apply ζ
          exact congrArg (fun g : Module.Dual F (Module.Dual F L) => g η) h1.symm
        have hy₀_zero : y₀ = 0 := by
          apply hB_rad y₀
          intro x z
          have hBxy0 : (⟨B x y₀, hB_mem x y₀⟩ : ↥A2) = 0 := by
            by_contra hne
            obtain ⟨ψ, hψ⟩ := hex_dual (⟨B x y₀, hB_mem x y₀⟩ : ↥A2) hne
            let η : Module.Dual F L :=
              { toFun := fun y => ψ ⟨B x y, hB_mem x y⟩
                map_add' := fun y₁ y₂ => by
                  have : (⟨B x (y₁ + y₂), hB_mem x (y₁ + y₂)⟩ : ↥A2) =
                      ⟨B x y₁, hB_mem x y₁⟩ + ⟨B x y₂, hB_mem x y₂⟩ := by apply Subtype.ext; simp
                  rw [this, map_add]
                map_smul' := fun c y => by
                  have : (⟨B x (c • y), hB_mem x (c • y)⟩ : ↥A2) =
                      c • ⟨B x y, hB_mem x y⟩ := by apply Subtype.ext; simp
                  rw [this, map_smul]; rfl }
            have h0 : ζ η = 0 := hζ η (Submodule.subset_span ⟨x, ψ, rfl⟩)
            rw [hζ_eq] at h0
            exact hψ h0
          rw [hB_sym12 y₀ x z]
          exact congrArg (fun f : ↥A2 => f.1 z) hBxy0
        ext η; rw [hζ_eq, hy₀_zero, map_zero]; rfl
      intro η
      have hη_mem : η ∈ S2 := hS2_top ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun η _ => (((0 : W), η) : Gor₃) ∈ S)
        (fun η hη => ?_)
        S.zero_mem
        (fun η₁ η₂ _ _ h1 h2 => by
          have heq : (((0 : W), η₁ + η₂) : Gor₃) = (0, η₁) + (0, η₂) :=
            Prod.ext (add_zero 0).symm rfl
          rw [heq]; exact S.add_mem h1 h2)
        (fun c η _ h1 => by
          have heq : (((0 : W), c • η) : Gor₃) = c • (0, η) :=
            Prod.ext (smul_zero c).symm rfl
          rw [heq]; exact S.smul_mem c h1)
        hη_mem
      rcases hη with ⟨x, ψ, rfl⟩
      refine Submodule.subset_span ⟨(x, 0), (0, ψ), ?_⟩
      apply Prod.ext
      · rfl
      · ext z; simp [mul12]
    rw [eq_top_iff]
    rintro ⟨w, η⟩ _
    have hsplit : (w, η) = (w, 0) + (0, η) := by ext <;> simp
    rw [hsplit]
    exact S.add_mem (hfirst w) (hsecond η)
  -- Nondegenerate pairings `pair13 : Gor₁ →ₗ Gor₃ →ₗ F` and `pair22 : Gor₂ →ₗ Gor₂ →ₗ F`:
  let pair13 : Gor₁ →ₗ[F] Gor₃ →ₗ[F] F :=
    LinearMap.mk₂ F (fun a b => a.2 b.1 + b.2 a.1)
      (fun a₁ a₂ b => by
        change (a₁.2 + a₂.2) b.1 + b.2 (a₁.1 + a₂.1) = (a₁.2 b.1 + b.2 a₁.1) + (a₂.2 b.1 + b.2 a₂.1)
        simp; ring)
      (fun c a b => by
        change (c • a.2) b.1 + b.2 (c • a.1) = c * (a.2 b.1 + b.2 a.1)
        simp; ring)
      (fun a b₁ b₂ => by
        change a.2 (b₁.1 + b₂.1) + (b₁.2 + b₂.2) a.1 = (a.2 b₁.1 + b₁.2 a.1) + (a.2 b₂.1 + b₂.2 a.1)
        simp; ring)
      (fun c a b => by
        change a.2 (c • b.1) + (c • b.2) a.1 = c * (a.2 b.1 + b.2 a.1)
        simp; ring)
  let pair22 : Gor₂ →ₗ[F] Gor₂ →ₗ[F] F :=
    LinearMap.mk₂ F (fun a b => a.2 b.1 + b.2 a.1)
      (fun a₁ a₂ b => by
        change (a₁.2 + a₂.2) b.1 + b.2 (a₁.1 + a₂.1) = (a₁.2 b.1 + b.2 a₁.1) + (a₂.2 b.1 + b.2 a₂.1)
        simp; ring)
      (fun c a b => by
        change (c • a.2) b.1 + b.2 (c • a.1) = c * (a.2 b.1 + b.2 a.1)
        simp; ring)
      (fun a b₁ b₂ => by
        change a.2 (b₁.1 + b₂.1) + (b₁.2 + b₂.2) a.1 = (a.2 b₁.1 + b₁.2 a.1) + (a.2 b₂.1 + b₂.2 a.1)
        simp; ring)
      (fun c a b => by
        change a.2 (c • b.1) + (c • b.2) a.1 = c * (a.2 b.1 + b.2 a.1)
        simp; ring)
  have hB_reverse (x y z : L) : B x y z = B z y x :=
    (hB_sym23 x y z).trans ((hB_sym12 x z y).trans (hB_sym23 z x y))
  refine ⟨{
    A₁ := Gor₁
    dim1 := hdim1
    dim1_pos := by omega
    A₂ := Gor₂
    dim2 := hdim2
    A₃ := Gor₃
    dim3 := hdim3
    mul11 := mul11
    mul11_surj := hmul11_surj
    mul12 := mul12
    mul12_surj := hmul12_surj
    pair13 := pair13
    pair13_left_nondeg := fun ⟨x, φ⟩ h => by
      apply Prod.ext
      · by_contra hne
        obtain ⟨η, hη⟩ := hex_dual x hne
        have h0 := h (0, η)
        simp [pair13] at h0
        exact hη h0
      · ext w
        have h0 := h (w, 0)
        simp [pair13] at h0
        exact h0
    pair13_right_nondeg := fun ⟨w, η⟩ h => by
      apply Prod.ext
      · by_contra hne
        obtain ⟨φ, hφ⟩ := hex_dual w hne
        have h0 := h (0, φ)
        simp [pair13] at h0
        exact hφ h0
      · ext x
        have h0 := h (x, 0)
        simp [pair13] at h0
        exact h0
    pair22 := pair22
    pair22_nondeg := fun ⟨f, ψ⟩ h => by
      apply Prod.ext
      · by_contra hne
        obtain ⟨ψ', hψ'⟩ := hex_dual f hne
        have h0 := h (0, ψ')
        simp [pair22] at h0
        exact hψ' h0
      · ext f'
        have h0 := h (f', 0)
        simp [pair22] at h0
        exact h0
    mul11_comm := fun a b => by
      apply Prod.ext
      · exact Subtype.ext (LinearMap.ext fun x => hB_sym12 a.1 b.1 x)
      · ext f
        change a.2 (f.1 b.1) + b.2 (f.1 a.1) = b.2 (f.1 a.1) + a.2 (f.1 b.1)
        exact add_comm _ _
    mul12_assoc := fun a b c => by
      apply Prod.ext
      · exact hB_reverse b.1 c.1 a.1
      · ext d
        change a.2 (B b.1 c.1 d) + (b.2 (B a.1 d c.1) + c.2 (B a.1 d b.1)) =
          b.2 (B a.1 c.1 d) + (a.2 (B b.1 d c.1) + c.2 (B b.1 d a.1))
        rw [hB_sym23 a.1 d c.1, hB_sym23 b.1 d c.1, hB_reverse a.1 d b.1]
        ring
    pair22_comm := fun a b => by
      change a.2 b.1 + b.2 a.1 = b.2 a.1 + a.2 b.1
      exact add_comm _ _
    pair_assoc := fun a b c => by
      change a.2 (c.1.1 b.1) + (b.2 (c.1.1 a.1) + c.2 ⟨B b.1 a.1, hB_mem b.1 a.1⟩) =
        (a.2 (c.1.1 b.1) + b.2 (c.1.1 a.1)) + c.2 ⟨B a.1 b.1, hB_mem a.1 b.1⟩
      have h : (⟨B b.1 a.1, hB_mem b.1 a.1⟩ : ↥A2) = ⟨B a.1 b.1, hB_mem a.1 b.1⟩ :=
        Subtype.ext (LinearMap.ext fun x => hB_sym12 b.1 a.1 x)
      rw [h, add_assoc]
  }⟩

/-! ### Green–Macaulay numerical & analytic bound `(n ≥ 20, h ≥ 16)` -/

/-- Helper: `maxBinomBaseGo m d k ≤ k` when `d ≤ k`, and if `Nat.choose a d ≤ m` with `a ≤ k`,
    then `a ≤ maxBinomBaseGo m d k`. -/
private lemma maxBinomBaseGo_ge (m d : ℕ) : ∀ k a : ℕ, a ≤ k → Nat.choose a d ≤ m →
    a ≤ maxBinomBaseGo m d k
  | 0, a, ha, _ => by omega
  | k + 1, a, ha, hle => by
    simp only [maxBinomBaseGo]
    split_ifs with h
    · exact ha
    · have ha' : a ≤ k := by
        by_contra hgt
        have : a = k + 1 := by omega
        subst this; exact h hle
      exact maxBinomBaseGo_ge m d k a ha' hle

private lemma maxBinomBaseGo_choose_le (m d : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∀ k : ℕ, d ≤ k → Nat.choose (maxBinomBaseGo m d k) d ≤ m
  | 0, hk => by omega
  | k + 1, hk => by
    simp only [maxBinomBaseGo]
    split_ifs with h
    · exact h
    · by_cases hdk : d ≤ k
      · exact maxBinomBaseGo_choose_le m d hd hm k hdk
      · have : k + 1 = d := by omega
        rw [this, Nat.choose_self] at h
        omega

/-- `greenLower m d ≤ m` for all `m, d` (in fact `m - greenLower m d ≥ choose (a - 1) (d - 1)`
    for the leading term `a = maxBinomBase m d`!). -/
private lemma greenLower_le : ∀ (d m : ℕ), greenLower m d ≤ m
  | 0, m => by simp [greenLower, macaulayExpand]
  | d' + 1, m => by
    by_cases hm : m = 0
    · simp [greenLower, macaulayExpand, hm]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have ha_le : Nat.choose (maxBinomBase m (d' + 1)) (d' + 1) ≤ m :=
        maxBinomBaseGo_choose_le m (d' + 1) (by omega) hm1 (m + (d' + 1)) (by omega)
      have hsub : Nat.choose (maxBinomBase m (d' + 1) - 1) (d' + 1) ≤
          Nat.choose (maxBinomBase m (d' + 1)) (d' + 1) := Nat.choose_le_choose _ (Nat.sub_le _ 1)
      have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
          l.foldl (fun acc p => acc + Nat.choose (p.1 - 1) p.2) init =
          init + l.foldl (fun acc p => acc + Nat.choose (p.1 - 1) p.2) 0 := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons hd tl ih =>
          intro init
          simp only [List.foldl_cons, zero_add]
          rw [ih (init + Nat.choose (hd.1 - 1) hd.2), ih (Nat.choose (hd.1 - 1) hd.2), add_assoc]
      unfold greenLower
      rw [macaulayExpand, if_neg hm]
      simp only [List.foldl_cons, zero_add]
      rw [hfold]
      have hih := greenLower_le d' (m - Nat.choose (maxBinomBase m (d' + 1)) (d' + 1))
      unfold greenLower at hih
      omega

/-- For `n ≥ 20 = C(6, 3)`, `greenLower n 3 + 10 ≤ n`. -/
private lemma greenLower_three_le_sub_ten {n : ℕ} (hn : 20 ≤ n) :
    greenLower n 3 + 10 ≤ n := by
  have hm1 : 1 ≤ n := by omega
  have ha6 : 6 ≤ maxBinomBase n 3 :=
    maxBinomBaseGo_ge n 3 (n + 3) 6 (by omega) (le_trans (by decide : Nat.choose 6 3 ≤ 20) hn)
  have ha_le : Nat.choose (maxBinomBase n 3) 3 ≤ n :=
    maxBinomBaseGo_choose_le n 3 (by omega) hm1 (n + 3) (by omega)
  have hdiff : Nat.choose (maxBinomBase n 3 - 1) 3 + 10 ≤ Nat.choose (maxBinomBase n 3) 3 := by
    have ha_eq : maxBinomBase n 3 = (maxBinomBase n 3 - 1) + 1 := by omega
    have hpas : Nat.choose (maxBinomBase n 3) 3 =
        Nat.choose (maxBinomBase n 3 - 1) 2 + Nat.choose (maxBinomBase n 3 - 1) 3 := by
      conv_lhs => rw [ha_eq]
      exact Nat.choose_succ_succ (maxBinomBase n 3 - 1) 2
    have h10 : 10 ≤ Nat.choose (maxBinomBase n 3 - 1) 2 :=
      le_trans (by decide : 10 ≤ Nat.choose 5 2) (Nat.choose_le_choose 2 (by omega))
    omega
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc p => acc + Nat.choose (p.1 - 1) p.2) init =
      init + l.foldl (fun acc p => acc + Nat.choose (p.1 - 1) p.2) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + Nat.choose (hd.1 - 1) hd.2), ih (Nat.choose (hd.1 - 1) hd.2), add_assoc]
  unfold greenLower
  rw [macaulayExpand, if_neg (by omega : n ≠ 0)]
  simp only [List.foldl_cons, zero_add]
  rw [hfold]
  have hih := greenLower_le 2 (n - Nat.choose (maxBinomBase n 3) 3)
  unfold greenLower at hih
  change Nat.choose (maxBinomBase n 3 - 1) 3 +
      (macaulayExpand (n - Nat.choose (maxBinomBase n 3) 3) 2).foldl
        (fun acc p => acc + Nat.choose (p.1 - 1) p.2) 0 + 10 ≤ n
  omega

/-- Finite Green–Macaulay check for `1 ≤ n ≤ 19` and even `2 ≤ h ≤ n - 4`, certified by `decide`. -/
private lemma greenMacaulay_no_small :
    ∀ n ∈ List.range 20, ∀ h ∈ List.range n,
      2 ≤ h → h % 2 = 0 → h + 4 ≤ n →
      ∀ q ∈ List.range (n + 1),
        ¬ (n - h ≤ q ∧ q ≤ greenLower n 3 ∧ q ≤ macaulayUpper (q - (n - h)) 2) := by
  decide

/-- Monotonicity of `macaulayUpper m 2` for `m ≤ 4`: `macaulayUpper m 2 ≤ 5` for all `m ≤ 4`. -/
private lemma macaulayUpper_two_le_five : ∀ m ∈ List.range 5, macaulayUpper m 2 ≤ 5 := by
  decide

/-- **Green–Macaulay numerical + analytic bound:** If `h` is even, `2 ≤ h`, `h + 4 ≤ n`, and
    there exists `q` satisfying `n - h ≤ q ≤ g₃(n)` and `q ≤ (q - (n - h))^{\langle 2 \rangle}`,
    then `20 ≤ n` and `16 ≤ h`. -/
theorem greenMacaulay_bound_20_16 {n h q : ℕ}
    (hh_ge : 2 ≤ h) (hh_even : h % 2 = 0) (hdef : h + 4 ≤ n)
    (hq_lo : n - h ≤ q) (hq_hi : q ≤ greenLower n 3)
    (hq_mac : q ≤ macaulayUpper (q - (n - h)) 2) :
    20 ≤ n ∧ 16 ≤ h := by
  have hn20 : 20 ≤ n := by
    by_contra hlt
    have hq_le_n : q ≤ n := hq_hi.trans (greenLower_le 3 n)
    exact greenMacaulay_no_small n (List.mem_range.mpr (by omega))
      h (List.mem_range.mpr (by omega)) hh_ge hh_even hdef
      q (List.mem_range.mpr (by omega)) ⟨hq_lo, hq_hi, hq_mac⟩
  refine ⟨hn20, ?_⟩
  by_contra hlt
  have hh14 : h ≤ 14 := by omega
  have hg : greenLower n 3 + 10 ≤ n := greenLower_three_le_sub_ten hn20
  have hdiff4 : q - (n - h) ≤ 4 := by omega
  have hmac5 : macaulayUpper (q - (n - h)) 2 ≤ 5 :=
    macaulayUpper_two_le_five (q - (n - h)) (List.mem_range.mpr (by omega))
  omega

end InfoTheory.PaperProofs.IngletonOddOrderGroups

open Lean InfoTheory.PaperProofs.IngletonOddOrderGroups in
run_cmd do
  for decl in [``exp_three_isTwoEngel, ``hopkins_levi_odd,
      ``nagata_gorenstein_of_sym_trilinear, ``greenMacaulay_bound_20_16] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
