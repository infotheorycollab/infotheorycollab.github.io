module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Covering
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Polynomial Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Finite set of size n or n-1 missing an n/2-subset sum. -/
theorem half_barrier {T : Finset G} {k : ℕ} (hm : 2 ≤ Fintype.card G)
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1) {g : G}
    (ha : ∀ S ∈ T.powersetCard k, ∑ x ∈ S, x ≠ g) :
    (2*k : ℝ) < (Fintype.card G : ℝ) / 2 + 4 * log (Fintype.card G) + 1 := by
  by_contra! hf
  have hm' : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hm
  have hl' : (2*k : ℝ) ≤ T.card + 1 := by exact_mod_cast hl
  have ht : 0 < (T.card : ℝ) := by
    linarith [Real.log_nonneg (show 1 ≤ (Fintype.card G : ℝ) by linarith)]
  obtain ⟨S,hS,he⟩ := half_coverage T hm (by exact_mod_cast ht) (by linarith) g k (by omega)
  exact ha S hS he

/-- Zero or infinity may be removed before applying the group argument. -/
theorem shifted_barrier {T : Finset G} {k : ℕ} (hm : 3 ≤ Fintype.card G)
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 2) {g : G}
    (ha : ∀ S ∈ T.powersetCard k, ∑ x ∈ S, x ≠ g) :
    (2*k : ℝ) < (Fintype.card G : ℝ) / 2 + 4 * log (Fintype.card G) + 2 + 2 * log 2 := by
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  by_cases hc : 2*k ≤ T.card + 1
  · linarith [half_barrier (by omega) hn hc ha]
  by_contra! hf
  have hm' : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast hm
  have hl' : (2*k : ℝ) ≤ T.card + 2 := by exact_mod_cast hl
  have ht : 1 < (T.card : ℝ) := by
    linarith [Real.log_nonneg (show 1 ≤ (Fintype.card G : ℝ) by linarith)]
  have he : Even T.card := ⟨k-1,by omega⟩
  obtain ⟨S,hS,hs⟩ := next_coverage T (by omega) (by exact_mod_cast ht) he (by linarith) g
  rw [show T.card / 2 + 1 = k by omega] at hS
  exact ha S hS hs


variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {T : Finset K} {k : ℕ}

/-- Necessary condition for a rate-one-half MDS evaluation code with any extra
coordinates. A nonzero encoding polynomial cannot vanish at k finite nodes.
Nonzero multipliers leave the zero set unchanged. -/
def FiniteColumns (T : Finset K) (k : ℕ) (V : K[X] → Prop) : Prop :=
  ∀ f, V f → f ≠ 0 → (T.filter fun a => f.eval a = 0).card < k

def OneTwist (k h : ℕ) (η : K) (f : K[X]) : Prop :=
  f.natDegree ≤ k ∧ f.coeff k = η * f.coeff h

omit [Fintype K] in
theorem no_nodal {V : K[X] → Prop} (hc : FiniteColumns T k V)
    {S : Finset K} (hS : S ∈ T.powersetCard k) : ¬ V (Lagrange.nodal S id) := by
  intro hv
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  apply (not_le.mpr (hc _ hv Lagrange.nodal_ne_zero))
  rw [← hcard]
  exact card_le_card fun a ha =>
    mem_filter.mpr ⟨hsub ha, Lagrange.eval_nodal_at_node (v := id) ha⟩

omit [Fintype K] in
omit [DecidableEq K] in
theorem nodal_twist {h : ℕ} {η : K} {S : Finset K} (hS : S.card = k)
    (he : η * (Lagrange.nodal S id).coeff h = 1) :
    OneTwist k h η (Lagrange.nodal S id) := by
  refine ⟨by simp [hS],?_⟩
  rw [he, ← hS, ← Lagrange.natDegree_nodal (s := S) (v := id)]
  exact Lagrange.nodal_monic

omit [Fintype K] in
theorem avoid_add (hk : 1 ≤ k) {η : K} (hη : η ≠ 0)
    (hc : FiniteColumns T k (OneTwist k (k-1) η)) :
    ∀ S ∈ T.powersetCard k, ∑ x ∈ S, x ≠ -η⁻¹ := by
  intro S hs he
  have hS := (mem_powersetCard.mp hs).2
  apply no_nodal hc hs
  apply nodal_twist hS
  rw [← hS, Lagrange.nodal_eq, prod_X_sub_C_coeff_card_pred S id (by omega)]
  simp [he, hη]

/-- Theorem 3(a)(1), general field bound from finite columns. -/
theorem additive_bound (hk : 1 ≤ k) (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (OneTwist k (k-1) η)) :
    (2*k : ℝ) < (Fintype.card K : ℝ) / 2 + 4 * log (Fintype.card K) + 1 := by
  apply half_barrier (g := -η⁻¹) Fintype.one_lt_card hn hl
  exact avoid_add hk hη hc

theorem product_avoidance {g : K} (hg : g ≠ 0) (hm : 4 ≤ Fintype.card K)
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    (ha : ∀ S ∈ T.powersetCard k, ∏ x ∈ S, x ≠ g) :
    (2*k : ℝ) < ((Fintype.card K : ℝ)-1)/2 + 4*log ((Fintype.card K : ℝ)-1) + 2 + 2*log 2 := by
  let f : Additive Kˣ → K := fun x => x.toMul.val
  have hf : Function.Injective f := fun _ _ he => Additive.toMul.injective (Units.ext he)
  let U := univ.filter fun x => f x ∈ T
  have hu : U.image f = T.erase 0 := by
    ext a
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨x.toMul.ne_zero,(mem_filter.mp hx).2⟩
    intro h
    obtain ⟨ha,hat⟩ := mem_erase.mp h
    exact mem_image.mpr ⟨Additive.ofMul (Units.mk0 a ha),mem_filter.mpr ⟨mem_univ _, hat⟩,rfl⟩
  have hcard : U.card = (T.erase 0).card := by rw [← hu,card_image_of_injective _ hf]
  have hM : Fintype.card (Additive Kˣ) = Fintype.card K - 1 :=
    (Fintype.card_congr Additive.toMul).trans (Fintype.card_units K)
  have hu1 := card_erase_le (a := (0 : K)) (s := T)
  have hu2 := pred_card_le_card_erase (a := (0 : K)) (s := T)
  have hb := shifted_barrier (T := U) (k := k) (g := Additive.ofMul (Units.mk0 g hg))
    (by omega) (by omega) (by omega)
  rw [hM, Nat.cast_sub (by omega), Nat.cast_one] at hb
  apply hb
  intro S hS he
  obtain ⟨hs,hs'⟩ := mem_powersetCard.mp hS
  apply ha (S.image f) (mem_powersetCard.mpr ⟨fun x hx => by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hs ha)).2, by rw [card_image_of_injective _ hf, hs']⟩)
  rw [prod_image hf.injOn]
  have h := congrArg f he
  unfold f at *
  simpa using h

/-- Theorem 3(a)(2), finite columns including the possible zero node. -/
theorem multiplicative_bound (hm : 4 ≤ Fintype.card K) (hn : T.card ≤ 2*k)
    (hl : 2*k ≤ T.card + 1) {η : K} (hη : η ≠ 0)
    (hc : FiniteColumns T k (OneTwist k 0 η)) :
    (2*k : ℝ) < ((Fintype.card K : ℝ)-1)/2 + 4*log ((Fintype.card K : ℝ)-1) + 2 + 2*log 2 := by
  apply product_avoidance (g := (-1)^k * η⁻¹) (by simp [hη]) hm hn hl
  intro S hs he
  have hS := (mem_powersetCard.mp hs).2
  apply no_nodal hc hs
  apply nodal_twist hS
  rw [coeff_zero_eq_eval_zero, Lagrange.eval_nodal]
  simp only [id_eq,zero_sub]
  rw [show (∏ x ∈ S, -x) = ∏ x ∈ S, (-1 : K) * x by simp, prod_mul_distrib, prod_const, hS, he]
  rw [← mul_assoc ((-1 : K)^k), ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    mul_inv_cancel₀ hη]


omit [Fintype K] in
theorem avoid_roth (hk : 2 ≤ k)
    (δ : K) (hc : ∀ f : K[X], f.degree < k → f ≠ 0 →
      f.coeff (k-2) + δ * f.coeff (k-1) = 0 →
      (T.filter fun a => f.eval a = 0).card + 1 < k) :
    ∀ S ∈ T.powersetCard (k-1), ∑ x ∈ S, x ≠ δ := by
  intro S hs he
  obtain ⟨hsub,hS⟩ := mem_powersetCard.mp hs
  let f := Lagrange.nodal S id
  have hf : f.degree < k := by
    unfold f
    rw [Lagrange.degree_nodal]
    exact_mod_cast show S.card < k by omega
  have hp : f.coeff (k-1) = 1 := by
    rw [← hS, ← Lagrange.natDegree_nodal (s := S) (v := id)]
    exact Lagrange.nodal_monic
  have hq : f.coeff (k-2) = -δ := by
    unfold f
    rw [show k-2 = S.card - 1 by omega, Lagrange.nodal_eq, prod_X_sub_C_coeff_card_pred S id (by omega)]
    simpa using congrArg Neg.neg he
  have hu := hc f hf Lagrange.nodal_ne_zero (by rw [hp,hq,mul_one,neg_add_cancel])
  have hl : S.card ≤ (T.filter fun a => f.eval a = 0).card :=
    card_le_card fun a ha => mem_filter.mpr ⟨hsub ha,Lagrange.eval_nodal_at_node (v := id) ha⟩
  omega

/-- Roth–Lempel parity check. If the second parity column vanishes, then at
most k-2 finite positions may vanish for a nonzero polynomial. -/
theorem roth_lempel_bound (hk : 2 ≤ k) (hn : T.card + 2 = 2*k)
    (δ : K) (hc : ∀ f : K[X], f.degree < k → f ≠ 0 →
      f.coeff (k-2) + δ * f.coeff (k-1) = 0 →
      (T.filter fun a => f.eval a = 0).card + 1 < k) :
    (2*k : ℝ) < (Fintype.card K : ℝ) / 2 + 4 * log (Fintype.card K) + 2 := by
  have ha := avoid_roth hk δ hc
  by_contra! h
  have hn' : (T.card : ℝ) + 2 = 2 * k := by exact_mod_cast hn
  obtain ⟨S,hS,he⟩ := half_coverage T Fintype.one_lt_card (by omega) (by linarith) δ (k-1) (by omega)
  exact ha S hS he

/-- Group bound for the elliptic case. Inputs from geometry are the omitted
target under Abel–Jacobi and the Hasse upper bound on the group order. -/
theorem elliptic_group_bound {T : Finset G} (hk : 1 ≤ k) (hn : T.card = 2*k)
    {g : G} (ha : ∀ S ∈ T.powersetCard k, ∑ x ∈ S, x ≠ g)
    (q : ℝ) (hh : (Fintype.card G : ℝ) ≤ q + 1 + 2 * √q) :
    (2*k : ℝ) < (Fintype.card G : ℝ)/2 + 4 * log (Fintype.card G) ∧
    (Fintype.card G : ℝ)/2 + 4 * log (Fintype.card G) ≤
      (q + 1 + 2*√q)/2 + 4*log (q + 1 + 2*√q) := by
  constructor
  · by_contra! h
    have hm := card_le_univ T
    obtain ⟨S,hS,he⟩ := half_coverage T (by omega) (by omega) (by simpa [hn] using h) g k (by omega)
    exact ha S hS he
  · have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith [Real.log_le_log hp hh]

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
