module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.SmallDistancePhase
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.Units

/-!
# Transversal phase reduction in Dicke coordinates

The collective distance predicate states the scalar-compression conditions on weight
powers and on positive collective shifts independently of any residue-class hypothesis.
The phase predicate imposes a diagonal physical gate with arbitrary single-qubit
eigenvalue ratio, including ratios of infinite order.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

/-- Orthonormal Dicke words satisfying the collective Knill–Laflamme equations.
Negative shifts are the adjoints of the positive shifts in this family. -/
structure DickeKnillLaflamme {n : ℕ} (d : ℕ) (x y : Fin (n + 1) → ℂ) : Prop where
  norm_x : ∑ w : Fin (n + 1), (star (x w) * x w).re = 1
  norm_y : ∑ w : Fin (n + 1), (star (y w) * y w).re = 1
  orthogonal : ∑ w : Fin (n + 1), star (y w) * x w = 0
  moments : ∀ r < d,
    ∑ w : Fin (n + 1), (star (x w) * x w).re * (w.val : ℝ) ^ r =
      ∑ w : Fin (n + 1), (star (y w) * y w).re * (w.val : ℝ) ^ r
  diagonal_off : ∀ r < d,
    ∑ w : Fin (n + 1), star (y w) * x w * ((w.val : ℝ) : ℂ) ^ r = 0
  shift_xy : ∀ s r : ℕ, 1 ≤ s → s + r < d → collectiveShift x y s r = 0
  shift_yx : ∀ s r : ℕ, 1 ≤ s → s + r < d → collectiveShift y x s r = 0
  shift_diag : ∀ s r : ℕ, 1 ≤ s → s + r < d →
    collectiveShift x x s r = collectiveShift y y s r

/-- Transversal phase implementation in a physical eigenbasis. The two logical
eigenvalues have ratio `η`; the eigenvalue ratio `ζ` of the physical unitary is unrestricted
except for having modulus one. The common phase of the physical diagonal is suppressed. -/
def HasDiagonalTransversalPhase (n d : ℕ) (η : ℂ) : Prop :=
  ∃ (x y : Fin (n + 1) → ℂ) (ζ μ : ℂ), DickeKnillLaflamme d x y ∧ ‖ζ‖ = 1 ∧
    (∀ w, x w ≠ 0 → ζ ^ w.val = μ) ∧
    (∀ w, y w ≠ 0 → ζ ^ w.val = μ * η)

/-- The exact logical eigenvalue ratio of `Z^{1/m}`. -/
def phaseRoot (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))

theorem phaseRoot_primitive {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (phaseRoot m) (2 * m) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

private lemma primitive_pow_eq_iff {ζ : ℂ} {N u v : ℕ} (h : IsPrimitiveRoot ζ N)
    (hN : 0 < N) : ζ ^ u = ζ ^ v ↔ u ≡ v [MOD N] := by
  have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, h.pow_eq_one⟩
  simpa only [← h.eq_orderOf] using (hf.pow_eq_pow_iff_modEq (n := u) (m := v))

private lemma DickeKnillLaflamme.swap {n d : ℕ} {x y : Fin (n + 1) → ℂ}
    (C : DickeKnillLaflamme d x y) : DickeKnillLaflamme d y x where
  norm_x := C.norm_y
  norm_y := C.norm_x
  orthogonal := by
    simpa [map_sum, mul_comm] using congrArg (star : ℂ → ℂ) C.orthogonal
  moments := fun r hr => (C.moments r hr).symm
  diagonal_off := fun r hr => by
    have h := congrArg (starRingEnd ℂ) (C.diagonal_off r hr)
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_apply, starRingEnd_apply,
      star_star]
    ring
  shift_xy := C.shift_yx
  shift_yx := C.shift_xy
  shift_diag := fun s r hs hsr => (C.shift_diag s r hs hsr).symm

private lemma exists_dicke_support {n : ℕ} {x : Fin (n + 1) → ℂ}
    (hx : ∑ w : Fin (n + 1), (star (x w) * x w).re = 1) : ∃ w, x w ≠ 0 := by
  by_contra! h
  simp [h] at hx

private lemma phase_period_pos {m : ℕ} {η ζ : ℂ} (hm : 2 ≤ m)
    (hη : IsPrimitiveRoot η (2 * m)) {u v : ℕ} (hζ : ζ ≠ 0)
    (hratio : ζ ^ v = ζ ^ u * η) : 0 < orderOf ζ := by
  have hne : η ≠ 1 := by
    intro h
    have he : orderOf η = 2 * m := hη.eq_orderOf.symm
    rw [h, orderOf_one] at he
    omega
  have huv : u ≠ v := by
    intro h
    subst u
    apply hne
    exact mul_left_cancel₀ (pow_ne_zero v hζ)
      (hratio.symm.trans (mul_one _).symm)
  have hpow : ζ ^ (v * (2 * m)) = ζ ^ (u * (2 * m)) := by
    calc
      ζ ^ (v * (2 * m)) = (ζ ^ v) ^ (2 * m) := pow_mul _ _ _
      _ = (ζ ^ u * η) ^ (2 * m) := by rw [hratio]
      _ = ζ ^ (u * (2 * m)) := by rw [mul_pow, hη.pow_eq_one, mul_one, ← pow_mul]
  by_contra! hz
  have hf : ¬IsOfFinOrder ζ := orderOf_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
  have hmpos : 0 < 2 * m := by omega
  have hpows_ne : v * (2 * m) ≠ u * (2 * m) := fun h =>
    huv (Nat.eq_of_mul_eq_mul_right hmpos h).symm
  rcases lt_or_gt_of_ne hpows_ne with hlt | hgt
  · have h : ζ ^ (u * (2 * m) - v * (2 * m)) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (v * (2 * m)) hζ)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, ← hpow, mul_one]
    exact hf (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.sub_pos_of_lt hlt, h⟩)
  · have h : ζ ^ (v * (2 * m) - u * (2 * m)) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (u * (2 * m)) hζ)
      rw [← pow_add, Nat.add_sub_of_le hgt.le, hpow, mul_one]
    exact hf (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.sub_pos_of_lt hgt, h⟩)

private lemma phase_sector_parameters {m N a : ℕ} {η ζ : ℂ}
    (hη : IsPrimitiveRoot η (2 * m)) (hζ : IsPrimitiveRoot ζ N)
    (ha : 0 < a) (haN : a < N) (hpow : ζ ^ a = η) :
    ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ j < 2 * m ∧ j.Coprime (2 * m) ∧
      N = 2 * m * k ∧ a = j * k := by
  let k := N.gcd a
  have hk : 0 < k := Nat.gcd_pos_of_pos_right N ha
  obtain ⟨j, hj⟩ := Nat.gcd_dvd_right N a
  have hN : N / k = 2 * m := by
    calc
      N / k = orderOf (ζ ^ a) := by rw [orderOf_pow' ζ ha.ne', ← hζ.eq_orderOf]
      _ = 2 * m := by rw [hpow, ← hη.eq_orderOf]
  have hNk : N = 2 * m * k := by
    rw [← hN, Nat.div_mul_cancel (Nat.gcd_dvd_left N a)]
  have haj : a = j * k := hj.trans (mul_comm _ _)
  have hcop : j.Coprime (2 * m) := by
    have heq : k = j.gcd (2 * m) * k := by
      change N.gcd a = _
      rw [hNk, haj, Nat.gcd_comm, Nat.gcd_mul_right]
    exact Nat.eq_of_mul_eq_mul_right hk (by simpa using heq.symm)
  exact ⟨k, j, hk, Nat.pos_of_ne_zero (fun h => ha.ne' (by simp [haj, h])),
    Nat.lt_of_mul_lt_mul_right (haj ▸ hNk ▸ haN), hcop, hNk, haj⟩

private def residue_of_dicke_eigenstates {n d N a : ℕ} {x y : Fin (n + 1) → ℂ}
    (C : DickeKnillLaflamme d x y) {r0 : ℕ} (hr0 : r0 < N)
    (ha : 0 < a) (ha2 : 2 * a < N)
    (hx : ∀ w, x w ≠ 0 → w.val % N = r0)
    (hy : ∀ w, y w ≠ 0 → w.val % N = (r0 + a) % N) :
    ResiduePICode n d N a where
  r0 := r0
  hr0 := hr0
  ha_pos := ha
  ha_lt := ha2
  x := x
  y := y
  supp_x := hx
  supp_y := hy
  norm_x := C.norm_x
  norm_y := C.norm_y
  moments := C.moments
  shift_xy := C.shift_xy
  shift_yx := C.shift_yx
  shift_diag_period := fun s r hs hsr _ => C.shift_diag s r hs hsr

/-- A diagonal transversal gate with a primitive logical phase forces a finite physical
period and two residue classes. Swapping the words and inverting the gate chooses the short
positive shift while preserving the logical eigenvalue ratio. -/
theorem diagonal_transversal_phase_residue {n d m : ℕ} {η : ℂ} (hm : 2 ≤ m)
    (hη : IsPrimitiveRoot η (2 * m)) (C : HasDiagonalTransversalPhase n d η) :
    ∃ (k j : ℕ) (ζ : ℂ), 1 ≤ k ∧ 1 ≤ j ∧ j < m ∧ j.Coprime (2 * m) ∧
      IsPrimitiveRoot ζ (2 * m * k) ∧ ζ ^ (j * k) = η ∧
      Nonempty (ResiduePICode n d (2 * m * k) (j * k)) := by
  obtain ⟨x, y, ζ, μ, hKL, hunit, hx, hy⟩ := C
  obtain ⟨u, hu⟩ := exists_dicke_support hKL.norm_x
  obtain ⟨v, hv⟩ := exists_dicke_support hKL.norm_y
  have hζ : ζ ≠ 0 := by
    intro h
    simp [h] at hunit
  have hratio : ζ ^ v.val = ζ ^ u.val * η := by rw [hx u hu, hy v hv]
  let N := orderOf ζ
  have hN : 0 < N := phase_period_pos hm hη hζ hratio
  have hprim : IsPrimitiveRoot ζ N := IsPrimitiveRoot.orderOf ζ
  let p := u.val % N
  let q := v.val % N
  have hp : p < N := Nat.mod_lt _ hN
  have hq : q < N := Nat.mod_lt _ hN
  have hsx : ∀ w, x w ≠ 0 → w.val % N = p := fun w hw =>
    (primitive_pow_eq_iff hprim hN).mp ((hx w hw).trans (hx u hu).symm)
  have hsy : ∀ w, y w ≠ 0 → w.val % N = q := fun w hw =>
    (primitive_pow_eq_iff hprim hN).mp ((hy w hw).trans (hy v hv).symm)
  have hratio' : ζ ^ q = ζ ^ p * η := by simpa [p, q, N, pow_mod_orderOf] using hratio
  let a := if p ≤ q then q - p else N - p + q
  have haN : a < N := by dsimp [a]; split <;> omega
  have ha_mod : q = (p + a) % N := by
    dsimp [a]
    split <;> rename_i h
    · rw [show p + (q - p) = q by omega, Nat.mod_eq_of_lt hq]
    · rw [show p + (N - p + q) = q + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have hpow : ζ ^ a = η := by
    apply mul_left_cancel₀ (pow_ne_zero p hζ)
    rw [← pow_add, ← hratio', ha_mod, hprim.eq_orderOf, pow_mod_orderOf]
  have ha : 0 < a := by
    by_contra! ha
    have hηone : η = 1 := by simpa [Nat.eq_zero_of_le_zero ha] using hpow.symm
    have he := hη.eq_orderOf
    rw [hηone, orderOf_one] at he
    omega
  obtain ⟨k, j, hk, hj, hjlt, hcop, hNk, haj⟩ :=
    phase_sector_parameters hη hprim ha haN hpow
  by_cases hjm : j < m
  · have ha2 : 2 * a < N := by
      rw [haj, hNk, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hk
    have Cr := residue_of_dicke_eigenstates hKL hp ha ha2 hsx
      (fun w hw => (hsy w hw).trans ha_mod)
    rw [hNk, haj] at Cr
    exact ⟨k, j, ζ, hk, hj, hjm, hcop, hNk ▸ hprim, haj ▸ hpow, ⟨Cr⟩⟩
  · have hjne : j ≠ m := by
      intro he
      have hg := hcop.gcd_eq_one
      rw [he, Nat.gcd_eq_left (dvd_mul_left _ _)] at hg
      omega
    let b := N - a
    let j' := 2 * m - j
    have hj'pos : 0 < j' := by dsimp [j']; omega
    have hj'lt : j' < m := by dsimp [j']; omega
    have hb : b = j' * k := by
      dsimp [b, j']
      rw [hNk, haj, Nat.sub_mul]
    have hb2 : 2 * b < N := by
      rw [hb, hNk, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hk
    have hcop' : j'.Coprime (2 * m) :=
      (Nat.coprime_self_sub_left hjlt.le).2 hcop
    have hb_mod : p = (q + b) % N := by
      dsimp only [b, a]
      split <;> rename_i h
      · rw [show q + (N - (q - p)) = p + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · rw [show q + (N - (N - p + q)) = p by omega, Nat.mod_eq_of_lt hp]
    have hpow' : ζ⁻¹ ^ b = η := by
      have hab : a + b = N := by dsimp [b]; omega
      have hh : ζ ^ a * ζ ^ b = 1 := by rw [← pow_add, hab, hprim.pow_eq_one]
      rw [inv_pow]
      exact (eq_inv_of_mul_eq_one_left hh).symm.trans hpow
    have Cr := residue_of_dicke_eigenstates hKL.swap hq (by dsimp [b]; omega) hb2 hsy
      (fun w hw => (hsx w hw).trans hb_mod)
    rw [hNk, hb] at Cr
    exact ⟨k, j', ζ⁻¹, hk, hj'pos, hj'lt, hcop', hNk ▸ hprim.inv, hb ▸ hpow', ⟨Cr⟩⟩

/-- A diagonal transversal `Z^{1/m}` gate puts the code in the residue-class form of Lemma 3. -/
theorem hasPhasePICode_of_diagonal_transversal {n d m : ℕ} (hm : 2 ≤ m)
    (h : HasDiagonalTransversalPhase n d (phaseRoot m)) : HasPhasePICode n d m := by
  obtain ⟨k, j, _, hk, hj, hjm, hc, _, _, Cr⟩ :=
    diagonal_transversal_phase_residue hm (phaseRoot_primitive (by omega)) h
  exact ⟨k, j, hk, hj, hjm, hc, Cr⟩

/-- Lift a specified logical phase to a primitive physical root with the desired shift.
The exponent is lifted through the surjection on units modulo the two periods. -/
private lemma primitive_phase_lift {l k j : ℕ} {η : ℂ} (hl : 0 < l) (hk : 0 < k)
    (hc : j.Coprime l) (hη : IsPrimitiveRoot η l) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (l * k) ∧ ζ ^ (j * k) = η := by
  haveI : NeZero l := ⟨hl.ne'⟩
  haveI : NeZero (l * k) := ⟨(Nat.mul_pos hl hk).ne'⟩
  let τ := Complex.exp (2 * Real.pi * Complex.I / (l * k : ℕ))
  have hτ : IsPrimitiveRoot τ (l * k) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hτk : IsPrimitiveRoot (τ ^ k) l := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [orderOf_pow' τ hk.ne', ← hτ.eq_orderOf,
      Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hk]
  obtain ⟨e, _, hecop, he⟩ := hτk.isPrimitiveRoot_iff.mp hη
  let u := ZMod.unitOfCoprime j hc
  let t := ZMod.unitOfCoprime e hecop
  have hdvd : l ∣ l * k := dvd_mul_right l k
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdvd (t * u⁻¹)
  let b := (v : ZMod (l * k)).val
  have hbcop : b.Coprime (l * k) := ZMod.val_coe_unit_coprime v
  have hsub : (b : ZMod l) = ((t * u⁻¹ : (ZMod l)ˣ) : ZMod l) := by
    have hh := congrArg (fun z : (ZMod l)ˣ => (z : ZMod l)) hv
    rwa [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (v : ZMod (l * k)), ZMod.cast_natCast hdvd] at hh
  have hpow : (τ ^ k) ^ (b * j) = (τ ^ k) ^ e := by
    apply (primitive_pow_eq_iff hτk hl).mpr
    rw [← ZMod.natCast_eq_natCast_iff]
    have ht : ((t : (ZMod l)ˣ) : ZMod l) = e := ZMod.coe_unitOfCoprime e hecop
    have hu : ((u : (ZMod l)ˣ) : ZMod l) = j := ZMod.coe_unitOfCoprime j hc
    rw [Nat.cast_mul, hsub, ← hu, ← Units.val_mul, inv_mul_cancel_right, ht]
  refine ⟨τ ^ b, (hτ.pow_iff_coprime (Nat.mul_pos hl hk) b).2 hbcop, ?_⟩
  rw [← pow_mul, show b * (j * k) = k * (b * j) by ac_rfl, pow_mul, hpow, ← he]

/-- A residue-class construction yields the exact desired phase, with a diagonal unitary. -/
theorem hasDiagonalTransversalPhase_of_residue {n d m : ℕ} (hm : 2 ≤ m)
    (h : HasPhasePICode n d m) : HasDiagonalTransversalPhase n d (phaseRoot m) := by
  obtain ⟨k, j, hk, _, _, hc, ⟨C⟩⟩ := h
  obtain ⟨ζ, hζ, hη⟩ := primitive_phase_lift (by omega : 0 < 2 * m) hk hc
    (phaseRoot_primitive (by omega))
  have hζnorm : ‖ζ‖ = 1 := by
    have hpow := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at hpow
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by positivity)).mp hpow
  have horth (w : Fin (n + 1)) : star (C.y w) * C.x w = 0 := by
    by_cases hx : C.x w = 0
    · simp [hx]
    · have hy : C.y w = 0 := by
        by_contra hy
        exact C.disjoint w ⟨(C.p_pos_iff w).2 hx, (C.q_pos_iff w).2 hy⟩
      simp [hy]
  refine ⟨C.x, C.y, ζ, ζ ^ C.r0, ?_, hζnorm, ?_, ?_⟩
  · exact ⟨C.norm_x, C.norm_y, Finset.sum_eq_zero (fun w _ => horth w),
      C.moments, fun r _ => Finset.sum_eq_zero (fun w _ => by rw [horth w, zero_mul]),
      C.shift_xy, C.shift_yx, fun s r hs hsr => C.shift_diag hs hsr⟩
  · intro w hw
    exact (primitive_pow_eq_iff hζ (by positivity)).mpr ((C.supp_x w hw).trans (Nat.mod_eq_of_lt C.hr0).symm)
  · intro w hw
    rw [← hη, ← pow_add]
    exact (primitive_pow_eq_iff hζ (by positivity)).mpr (C.supp_y w hw)

theorem hasPhasePICode_iff_diagonal_transversal {n d m : ℕ} (hm : 2 ≤ m) :
    HasPhasePICode n d m ↔ HasDiagonalTransversalPhase n d (phaseRoot m) :=
  ⟨hasDiagonalTransversalPhase_of_residue hm, hasPhasePICode_of_diagonal_transversal hm⟩

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
