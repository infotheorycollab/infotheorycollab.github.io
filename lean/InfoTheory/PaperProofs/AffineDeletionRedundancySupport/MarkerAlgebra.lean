import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Converse
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Variable Shift-Free Markers and Vandermonde Syndromes

Formalizes Sections IV-A and IV-B of *Sharp Redundancy of Binary Affine Deletion Codes*:
- `markerPoly t`, `markerLen t`: `p(Z) = ∏_{t/2 < j ≤ t} (1 + Z^j)` over `𝔽₂[Z]`, `L = 1 + deg p`.
- `markerSummary t`: `2t`-bit linear summary `F(u) = ([q_d, u], [Z^d q_d, u])_{d=1}^t`.
- `marker_no_shift_overlap`: two valid markers (or odd sums of valid markers) with equal
  summaries cannot match on their overlap at any shift `1 ≤ |d| ≤ t`.
- `vandermondeSyndrome`: `Dq`-bit binary linear syndrome over `𝔽_{2^q}` forcing equality
  whenever at most `D` entries differ.
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

open scoped BigOperators Matrix
open Polynomial

/-! ### 1. Shift-free marker polynomial `p(Z)` and its `2t`-bit summary -/

/-- `p(Z) = ∏_{t/2 < j ≤ t} (1 + Z^j)` over `𝔽₂[Z]`. -/
noncomputable def markerPoly (t : ℕ) : Polynomial (ZMod 2) :=
  ∏ j ∈ Finset.Ioc (t / 2) t, (1 + Polynomial.X ^ j)

/-- Marker length `L = 1 + deg p`. -/
noncomputable def markerLen (t : ℕ) : ℕ :=
  1 + (markerPoly t).natDegree

theorem one_add_X_pow_monic {j : ℕ} (hj : 0 < j) :
    (1 + Polynomial.X ^ j : Polynomial (ZMod 2)).Monic := by
  rw [add_comm]
  exact Polynomial.monic_X_pow_add (by simp [hj])

theorem one_add_X_pow_natDegree {j : ℕ} (hj : 0 < j) :
    (1 + Polynomial.X ^ j : Polynomial (ZMod 2)).natDegree = j := by
  rw [add_comm]
  exact Polynomial.natDegree_X_pow_add_C

theorem one_add_X_pow_coeff_zero {j : ℕ} (hj : 0 < j) :
    (1 + Polynomial.X ^ j : Polynomial (ZMod 2)).coeff 0 = 1 := by
  simp [Polynomial.coeff_X_pow, Ne.symm (Nat.ne_of_gt hj)]

theorem markerPoly_monic (t : ℕ) : (markerPoly t).Monic := by
  unfold markerPoly
  exact Polynomial.monic_prod_of_monic _ _ fun j hj =>
    one_add_X_pow_monic (by have := (Finset.mem_Ioc.mp hj).1; omega)

theorem markerPoly_ne_zero (t : ℕ) : markerPoly t ≠ 0 :=
  (markerPoly_monic t).ne_zero

theorem markerPoly_coeff_zero (t : ℕ) : (markerPoly t).coeff 0 = 1 := by
  unfold markerPoly
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hj0 : 0 < j := by have := (Finset.mem_Ioc.mp hj).1; omega
  simp [Polynomial.eval_add, Polynomial.eval_pow, zero_pow (Nat.ne_of_gt hj0)]

theorem markerPoly_natDegree (t : ℕ) :
    (markerPoly t).natDegree = ∑ j ∈ Finset.Ioc (t / 2) t, j := by
  unfold markerPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j hj =>
    one_add_X_pow_monic (by have := (Finset.mem_Ioc.mp hj).1; omega)]
  refine Finset.sum_congr rfl fun j hj =>
    one_add_X_pow_natDegree (by have := (Finset.mem_Ioc.mp hj).1; omega)

theorem markerLen_pos (t : ℕ) : 0 < markerLen t := by
  unfold markerLen; omega

/-- Tight quadratic bound on `L = 1 + ∑_{t/2 < j ≤ t} j`: `8 * (L - 1) ≤ 3 * t^2 + 6 * t + 3`. -/
theorem markerLen_bound (t : ℕ) :
    8 * (markerLen t - 1) ≤ 3 * t * t + 6 * t + 3 := by
  have hdeg : markerLen t - 1 = ∑ j ∈ Finset.Ioc (t / 2) t, j := by
    unfold markerLen
    rw [Nat.add_sub_cancel_left, markerPoly_natDegree]
  rw [hdeg]
  have hsum : 2 * ∑ j ∈ Finset.Ioc (t / 2) t, j =
      t * (t + 1) - (t / 2) * (t / 2 + 1) := by
    have hsplit : ∑ j ∈ Finset.range (t + 1), j =
        (∑ j ∈ Finset.range (t / 2 + 1), j) + ∑ j ∈ Finset.Ioc (t / 2) t, j := by
      have hdisj : Disjoint (Finset.range (t / 2 + 1)) (Finset.Ioc (t / 2) t) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ioc] at hx2
        omega
      have hunion : Finset.range (t / 2 + 1) ∪ Finset.Ioc (t / 2) t = Finset.range (t + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
      rw [← Finset.sum_union hdisj, hunion]
    have h1 := Finset.sum_range_id_mul_two (t + 1)
    have h2 := Finset.sum_range_id_mul_two (t / 2 + 1)
    simp only [Nat.add_sub_cancel] at h1 h2
    have h1' : 2 * ∑ j ∈ Finset.range (t + 1), j = (t + 1) * t := by linarith
    have h2' : 2 * ∑ j ∈ Finset.range (t / 2 + 1), j = (t / 2 + 1) * (t / 2) := by linarith
    have hmul1 : (t + 1) * t = t * (t + 1) := mul_comm _ _
    have hmul2 : (t / 2 + 1) * (t / 2) = (t / 2) * (t / 2 + 1) := mul_comm _ _
    omega
  set q := t / 2
  have hq1 : 2 * q ≤ t := by omega
  have hq2 : t ≤ 2 * q + 1 := by omega
  have hle : q * (q + 1) ≤ t * (t + 1) := Nat.mul_le_mul (by omega) (by omega)
  zify [hle] at hsum ⊢
  nlinarith

/-- Over `𝔽₂[Z]`, `(1 + Z^d) ∣ (1 + Z^(k * d))` for every `k ≥ 1`. -/
theorem one_add_X_pow_dvd_mul (d k : ℕ) :
    (1 + Polynomial.X ^ d : Polynomial (ZMod 2)) ∣ 1 + Polynomial.X ^ (k * d) := by
  refine ⟨∑ r ∈ Finset.range k, Polynomial.X ^ (r * d), ?_⟩
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, pow_zero]
    ext m
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> decide
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have h1 : (1 + Polynomial.X ^ d : Polynomial (ZMod 2)) * Polynomial.X ^ (k * d) =
        Polynomial.X ^ (k * d) + Polynomial.X ^ ((k + 1) * d) := by
      rw [add_mul, one_mul, ← pow_add]
      congr 2; ring
    rw [h1, ← add_assoc]
    have hself : (1 + Polynomial.X ^ (k * d) + Polynomial.X ^ (k * d) : Polynomial (ZMod 2)) = 1 := by
      ext m
      simp only [Polynomial.coeff_add]
      rw [add_assoc, zmod2_add_self, add_zero]
    rw [hself]

/-- For every `1 ≤ d ≤ t`, `1 + Z^d` divides `markerPoly t`. -/
theorem one_add_X_pow_dvd_markerPoly {t d : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t) :
    (1 + Polynomial.X ^ d : Polynomial (ZMod 2)) ∣ markerPoly t := by
  let k := t / d
  let j := k * d
  have hj_le : j ≤ t := Nat.div_mul_le_self t d
  have hj_gt : t / 2 < j := by
    have h1 : t < (k + 1) * d := by
      have hdiv := Nat.lt_div_mul_add (a := t) (b := d) (by omega)
      change t < k * d + d at hdiv
      have : (k + 1) * d = k * d + d := by ring
      omega
    have hk1 : 1 ≤ k := Nat.div_pos hdt (by omega)
    have hjd : j = k * d := rfl
    have h2 : d ≤ j := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ k * d := Nat.mul_le_mul_right d hk1
    have h3 : t < j + d := by
      have : (k + 1) * d = j + d := by dsimp [j]; ring
      omega
    omega
  have hj_mem : j ∈ Finset.Ioc (t / 2) t := Finset.mem_Ioc.mpr ⟨hj_gt, hj_le⟩
  exact (one_add_X_pow_dvd_mul d k).trans (Finset.dvd_prod_of_mem _ hj_mem)

/-- Quotient `q_d` satisfying `markerPoly t = (1 + Z^d) * q_d` for `1 ≤ d ≤ t`. -/
noncomputable def markerQuot (t d : ℕ) : Polynomial (ZMod 2) :=
  if h : 1 ≤ d ∧ d ≤ t then (one_add_X_pow_dvd_markerPoly h.1 h.2).choose else 0

theorem markerPoly_eq_mul_markerQuot {t d : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t) :
    markerPoly t = (1 + Polynomial.X ^ d) * markerQuot t d := by
  unfold markerQuot
  rw [dite_eq_left_of_eq_true (eq_true ⟨hd1, hdt⟩)]
  exact (one_add_X_pow_dvd_markerPoly hd1 hdt).choose_spec

theorem markerQuot_natDegree {t d : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t) :
    (markerQuot t d).natDegree + d = (markerPoly t).natDegree := by
  have heq := markerPoly_eq_mul_markerQuot hd1 hdt
  have hq_ne : markerQuot t d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    exact markerPoly_ne_zero t heq
  have h1_ne : (1 + Polynomial.X ^ d : Polynomial (ZMod 2)) ≠ 0 :=
    (one_add_X_pow_monic (by omega)).ne_zero
  have hdeg := Polynomial.natDegree_mul h1_ne hq_ne
  rw [← heq, one_add_X_pow_natDegree (by omega)] at hdeg
  omega

/-- Binary dot product `[f, u] = ∑_{i < L} f_i u_i`. -/
def polyDot {L : ℕ} (f : Polynomial (ZMod 2)) (u : Fin L → ZMod 2) : ZMod 2 :=
  ∑ i : Fin L, f.coeff i.1 * u i

def polyDotLinear {L : ℕ} (f : Polynomial (ZMod 2)) : (Fin L → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := polyDot f
  map_add' u v := by simp [polyDot, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by simp [polyDot, mul_left_comm, ← Finset.mul_sum]

theorem polyDot_add_left {L : ℕ} (f g : Polynomial (ZMod 2)) (u : Fin L → ZMod 2) :
    polyDot (f + g) u = polyDot f u + polyDot g u := by
  simp [polyDot, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

/-- Shift identity: if `deg q < L - d` and `u_i = v_{i+d}` for `0 ≤ i < L - d`,
then `[q, u] = [X^d q, v]`. -/
theorem polyDot_shift_eq {L d : ℕ} (q : Polynomial (ZMod 2)) (hq : q.natDegree + d < L)
    (u v : Fin L → ZMod 2) (huv : ∀ i : Fin L, ∀ h : i.1 + d < L, u i = v ⟨i.1 + d, h⟩) :
    polyDot q u = polyDot (Polynomial.X ^ d * q) v := by
  unfold polyDot
  -- Split LHS at i.1 + d < L, RHS at d ≤ j.1
  have hL : ∑ i : Fin L, q.coeff i.1 * u i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 + d < L), q.coeff i.1 * u i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hgt : q.natDegree < i.1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hR : ∑ j : Fin L, (Polynomial.X ^ d * q).coeff j.1 * v j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => d ≤ j.1), (Polynomial.X ^ d * q).coeff j.1 * v j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    rw [Polynomial.coeff_X_pow_mul', if_neg (not_le_of_gt hj), zero_mul]
  rw [hL, hR]
  refine Finset.sum_bij (fun i hi => ⟨i.1 + d, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    have := congrArg Fin.val heq
    dsimp at this
    exact Fin.ext (by omega)
  · intro j hj
    have hdj : d ≤ j.1 := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.1 - d, by have := j.2; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
    · apply Fin.ext; dsimp; omega
  · intro i hi
    have hid : i.1 + d < L := (Finset.mem_filter.mp hi).2
    rw [huv i hid, Polynomial.coeff_X_pow_mul']
    have hge : d ≤ i.1 + d := by omega
    rw [if_pos hge, Nat.add_sub_cancel]

/-- The `2t`-bit linear summary `F(u) = ([q_d, u], [Z^d q_d, u])_{d=1}^t`. -/
noncomputable def markerSummary (t : ℕ) :
    (Fin (markerLen t) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * t) → ZMod 2) where
  toFun u k :=
    if k.1 < t then polyDot (markerQuot t (k.1 + 1)) u
    else polyDot (Polynomial.X ^ (k.1 - t + 1) * markerQuot t (k.1 - t + 1)) u
  map_add' u v := by
    ext k; simp only [Pi.add_apply]; split_ifs <;> simp [polyDot, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [polyDot, mul_left_comm, ← Finset.mul_sum]

/-- Key marker shift obstruction: two words satisfying `[p, u] = [p, v] = 1` with equal
`2t`-bit summaries `F(u) = F(v)` cannot agree on their shifted overlap at any `1 ≤ d ≤ t`. -/
theorem marker_no_shift_overlap {t d : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t)
    {u v : Fin (markerLen t) → ZMod 2}
    (hu : polyDot (markerPoly t) u = 1) (hv : polyDot (markerPoly t) v = 1)
    (hF : markerSummary t u = markerSummary t v) :
    ¬ (∀ i : Fin (markerLen t), ∀ h : i.1 + d < markerLen t, u i = v ⟨i.1 + d, h⟩) := by
  intro huv
  have hq_deg : (markerQuot t d).natDegree + d < markerLen t := by
    rw [markerQuot_natDegree hd1 hdt]
    unfold markerLen; omega
  have hshift : polyDot (markerQuot t d) u = polyDot (Polynomial.X ^ d * markerQuot t d) v :=
    polyDot_shift_eq (markerQuot t d) hq_deg u v huv
  have hF1 : polyDot (markerQuot t d) u = polyDot (markerQuot t d) v := by
    have hk := congrFun hF ⟨d - 1, by omega⟩
    have hlt : d - 1 < t := by omega
    simp only [markerSummary, LinearMap.coe_mk, AddHom.coe_mk, if_pos hlt] at hk
    have hd_eq : d - 1 + 1 = d := by omega
    rwa [hd_eq] at hk
  have hpv : polyDot (markerPoly t) v =
      polyDot (markerQuot t d) v + polyDot (Polynomial.X ^ d * markerQuot t d) v := by
    rw [markerPoly_eq_mul_markerQuot hd1 hdt, add_mul, one_mul, polyDot_add_left]
  rw [← hF1, hshift, zmod2_add_self] at hpv
  rw [hv] at hpv
  exact absurd hpv (by decide)

/-- Odd coordinatewise sum preserves the single affine marker check `[p, U] = 1`. -/
theorem polyDot_odd_sum {α : Type*} {L : ℕ} (p : Polynomial (ZMod 2))
    (S : Finset α) (hodd : Odd S.card) (u : α → Fin L → ZMod 2)
    (hvalid : ∀ a ∈ S, polyDot p (u a) = 1) :
    polyDot p (∑ a ∈ S, u a) = 1 := by
  change polyDotLinear p (∑ a ∈ S, u a) = 1
  rw [map_sum]
  have hsum : ∑ a ∈ S, polyDotLinear p (u a) = ∑ _a ∈ S, (1 : ZMod 2) :=
    Finset.sum_congr rfl fun a ha => hvalid a ha
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases hodd with ⟨k, hk⟩
  rw [hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- The initial-bit marker `e₀ = (1, 0, ..., 0)` satisfies `[p, e₀] = 1`. -/
def initMarker (t : ℕ) : Fin (markerLen t) → ZMod 2 :=
  fun i => if i.1 = 0 then 1 else 0

theorem initMarker_valid (t : ℕ) : polyDot (markerPoly t) (initMarker t) = 1 := by
  unfold polyDot initMarker
  have h0 : (⟨0, markerLen_pos t⟩ : Fin (markerLen t)) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, markerLen_pos t⟩]
  · simp [markerPoly_coeff_zero]
  · intro i _ hi
    have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact False.elim (h h0)

/-! ### 2. Vandermonde Syndrome over `𝔽_{2^q}` -/

theorem finrank_galoisField_two (q : ℕ) (hq : 1 ≤ q) :
    Module.finrank (ZMod 2) (GaloisField 2 q) = q := by
  haveI : NeZero q := ⟨by omega⟩
  letI : Fintype (GaloisField 2 q) := Fintype.ofFinite _
  have hcard1 : Fintype.card (GaloisField 2 q) = 2 ^ q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 q (by omega)]
  have hcard2 : Fintype.card (GaloisField 2 q) =
      (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) (GaloisField 2 q) :=
    Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 q)
  rw [ZMod.card] at hcard2
  have heq : 2 ^ q = 2 ^ Module.finrank (ZMod 2) (GaloisField 2 q) := hcard1.symm.trans hcard2
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq).symm

/-- Existence of a `D * q`-bit binary linear syndrome on `v` vectors of width `w`
(where `v ≤ 2^q` and `w ≤ q`) that forces equality whenever at most `D` entries differ. -/
theorem exists_vandermonde_syndrome (v w D q : ℕ) (hq1 : 1 ≤ q) (hwq : w ≤ q) (hvq : v ≤ 2 ^ q) :
    ∃ (synd : (Fin v → Fin w → ZMod 2) →ₗ[ZMod 2] (Fin (D * q) → ZMod 2)),
      ∀ (x y : Fin v → Fin w → ZMod 2),
        synd x = synd y →
        (Finset.univ.filter (fun i : Fin v => x i ≠ y i)).card ≤ D →
        x = y := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  let K := GaloisField 2 q
  letI : Fintype K := Fintype.ofFinite K
  have hfinrank : Module.finrank (ZMod 2) K = q := finrank_galoisField_two q hq1
  have hcardK : Fintype.card K = 2 ^ q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 q (by omega)]
  let bK : Module.Basis (Fin q) (ZMod 2) K := Module.finBasisOfFinrankEq (ZMod 2) K hfinrank
  let emb : (Fin w → ZMod 2) →ₗ[ZMod 2] K :=
    { toFun := fun z => ∑ r : Fin w, z r • bK (Fin.castLE hwq r)
      map_add' := fun z₁ z₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z => by simp [Finset.smul_sum, smul_smul] }
  have hemb_inj : Function.Injective emb := by
    intro z₁ z₂ hz
    have h0 : emb (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
    have hrep : bK.equivFun (emb (z₁ - z₂)) = 0 := by rw [h0, map_zero]
    ext r
    have hr := congrFun hrep (Fin.castLE hwq r)
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, bK.equivFun_self,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hr
    have hsum : ∑ x : Fin w, (z₁ - z₂) x * (if Fin.castLE hwq x = Fin.castLE hwq r then (1 : ZMod 2) else 0) =
        z₁ r - z₂ r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro x _ hxr
        have hne : Fin.castLE hwq x ≠ Fin.castLE hwq r := fun h =>
          hxr (Fin.ext (congrArg (fun a : Fin q => a.1) h))
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    rw [hsum] at hr
    exact sub_eq_zero.mp hr
  let eFin : Fin (2 ^ q) ≃ K := (Fintype.equivFinOfCardEq hcardK).symm
  let α : Fin v → K := fun i => eFin (Fin.castLE hvq i)
  have hα_inj : Function.Injective α := by
    intro i j hij
    have h1 := eFin.injective hij
    exact Fin.ext (congrArg (fun a : Fin (2 ^ q) => a.1) h1)
  let syndK : (Fin v → Fin w → ZMod 2) →ₗ[ZMod 2] (Fin D → K) :=
    { toFun := fun x j => ∑ i : Fin v, (α i) ^ j.1 * emb (x i)
      map_add' := fun x y => by ext j; simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j
        change ∑ i : Fin v, (α i) ^ j.1 * emb (c • x i) =
          c • ∑ i : Fin v, (α i) ^ j.1 * emb (x i)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_smul_comm] }
  let eqOut : (Fin D → K) →ₗ[ZMod 2] (Fin (D * q) → ZMod 2) :=
    { toFun := fun f p => bK.repr (f (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
      map_add' := fun f g => by ext p; simp
      map_smul' := fun c f => by ext p; simp }
  have heqOut_inj : Function.Injective eqOut := by
    intro f g hfg
    ext j
    apply bK.repr.injective
    ext r
    have h1 := congrFun hfg (finProdFinEquiv (j, r))
    dsimp [eqOut] at h1
    rw [Equiv.symm_apply_apply] at h1
    exact h1
  refine ⟨eqOut.comp syndK, ?_⟩
  intro x y hxy hcard
  have hsyndK : syndK x = syndK y := heqOut_inj hxy
  let S : Finset (Fin v) := Finset.univ.filter (fun i => x i ≠ y i)
  set e := S.card
  let eS : Fin e ≃ S := (Fintype.equivFinOfCardEq (by simp [e])).symm
  let αS : Fin e → K := fun k => α (eS k).1
  let δ : Fin e → K := fun k => emb (x (eS k).1) - emb (y (eS k).1)
  have hαS_inj : Function.Injective αS := fun a b hab =>
    eS.injective (Subtype.ext (hα_inj hab))
  have hmul : (Matrix.vandermonde αS)ᵀ.mulVec δ = 0 := by
    ext j
    have hjD : j.1 < D := lt_of_lt_of_le j.2 hcard
    have h0 := congrFun hsyndK ⟨j.1, hjD⟩
    have hdiff : ∑ i : Fin v, (α i) ^ j.1 * (emb (x i) - emb (y i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h0
    have hfilt : ∑ i ∈ S, (α i) ^ j.1 * (emb (x i) - emb (y i)) = 0 := by
      rw [← hdiff]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, sub_self, mul_zero]
    change ∑ k : Fin e, (Matrix.vandermonde αS)ᵀ j k * δ k = 0
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [← hfilt]
    refine Finset.sum_bij (fun k _ => (eS k).1) ?_ ?_ ?_ ?_
    · intro k _; exact (eS k).2
    · intro k₁ _ k₂ _ hk; exact eS.injective (Subtype.ext hk)
    · intro i hi; exact ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
    · intro k _; rfl
  have hdet : (Matrix.vandermonde αS)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    exact sub_ne_zero.mpr fun heq => (ne_of_lt hab) (hαS_inj heq.symm)
  have hδ0 : δ = 0 := by
    have hunit : IsUnit (Matrix.vandermonde αS)ᵀ.det := isUnit_iff_ne_zero.mpr hdet
    have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
    exact hinj (by rw [hmul, Matrix.mulVec_zero])
  funext i
  by_contra hne
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  let k := eS.symm ⟨i, hiS⟩
  have hδk : δ k = 0 := congrFun hδ0 k
  have hk_eq : (eS k).1 = i := by simp [k]
  simp only [δ, hk_eq, sub_eq_zero] at hδk
  exact hne (hemb_inj hδk)

end InfoTheory.PaperProofs.AffineDeletionRedundancy
