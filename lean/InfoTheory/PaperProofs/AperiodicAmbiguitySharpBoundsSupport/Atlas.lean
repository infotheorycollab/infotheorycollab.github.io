module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Oversampled
public import Mathlib.Algebra.Field.ZMod

/-! Polynomial phases on signed overlaps. The quadratic bound is a hypothesis
here, so this proves the construction step independently of the analytic estimate. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar
open scoped ComplexConjugate

variable {p K N Z : ℕ} [NeZero p]

def chirp (p : ℕ) [NeZero p] (a b : ZMod p) (n : Fin N) :=
  ZMod.stdAddChar (a * ((n.val : ZMod p) + b)^3)

def partialSum (p : ℕ) [NeZero p] (M : ℕ) (a b : ZMod p) (z : Circle) :=
  ∑ i : Fin M, ZMod.stdAddChar (a*(i.val : ZMod p)^3 + b*(i.val : ZMod p)^2) * (z : ℂ)^i.val

theorem reduction (a b c d : ZMod p) (t : ℤ) (z : Circle) :
    ∃ w : Circle, ‖atPhase (N := N) (chirp p a b) (chirp p c d) t z‖ =
      ‖partialSum p (N - t.natAbs) (a-c)
        (3*(a*((-t).toNat+b)-c*(t.toNat+d))) w‖ := by
  let A : ZMod p := (-t).toNat+b
  let B : ZMod p := t.toNat+d
  let e := 3*(a*A^2-c*B^2)
  let u := a*A^3-c*B^3
  let w : Circle := ZMod.toCircle e * z⁻¹
  refine ⟨w, ?_⟩
  have hw : (w : ℂ) = ZMod.stdAddChar e * conj (z : ℂ) := by
    simp only [w, ZMod.stdAddChar_apply, Circle.coe_mul, Circle.coe_inv_eq_conj]
  have h : atPhase (N := N) (chirp p a b) (chirp p c d) t z =
      (ZMod.stdAddChar u * conj ((z : ℂ)^(-t).toNat)) *
        partialSum p (N - t.natAbs) (a-c) (3*(a*A-c*B)) w := by
    unfold atPhase partialSum
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hpoly : a*((i.val : ZMod p) + (-t).toNat+b)^3 -
        c*((i.val : ZMod p)+t.toNat+d)^3 =
        u+((a-c)*(i.val : ZMod p)^3+3*(a*A-c*B)*(i.val : ZMod p)^2)+i.val • e := by
      rw [nsmul_eq_mul]
      unfold e u A B
      ring
    simp only [chirp, left, right, Nat.cast_add, ← AddChar.map_neg_eq_conj,
      ← map_add_eq_mul, ← sub_eq_add_neg, hpoly, hw]
    rw [map_add_eq_mul, map_add_eq_mul, map_nsmul_eq_pow, pow_add, map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ),
      mul_pow]
    ring
  rw [h, norm_mul]
  simp [A, B, ZMod.stdAddChar_apply]

def shiftChirp (p Z : ℕ) [NeZero p] (i : Fin K) : Fin N → ℂ :=
  chirp p 1 ((i.val*Z : ℕ) : ZMod p)

def Quadratic (p : ℕ) [NeZero p] (C : ℝ) :=
  ∀ M ≤ p, ∀ b : ZMod p, b ≠ 0 → ∀ z : Circle,
    ‖partialSum p M 0 b z‖ ≤ C * Real.sqrt p

omit [NeZero p] in
theorem shift_offset {i j : Fin K} (hK : K*Z < p) {t : ℤ}
    (ht : t.natAbs < Z) (hne : ¬(i = j ∧ t = 0)) :
    ((-t).toNat : ZMod p) + ↑(i.val*Z) ≠ (t.toNat : ZMod p) + ↑(j.val*Z) := by
  have hb (k : Fin K) (s : ℕ) (h : s < Z) : s+k.val*Z < p := by
    have hm := Nat.mul_le_mul_right Z k.isLt
    rw [Nat.succ_mul] at hm
    omega
  intro h
  rw [← Nat.cast_add, ← Nat.cast_add] at h
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hb _ _ (by omega)),
    ZMod.val_natCast_of_lt (hb _ _ (by omega))] at hh
  rcases lt_trichotomy i.val j.val with hl|hl|hl
  · have hm := Nat.mul_le_mul_right Z hl
    rw [Nat.succ_mul] at hm
    omega
  · exact hne ⟨Fin.ext hl, by rw [hl] at hh; omega⟩
  · have hm := Nat.mul_le_mul_right Z hl
    rw [Nat.succ_mul] at hm
    omega

variable {C : ℝ}

theorem shiftChirp_bound [Fact p.Prime] (hp : 3 < p) (hn : N < p) (hK : K*Z < p)
    (hq : Quadratic p C) (i j : Fin K) (t : ℤ)
    (ht : t.natAbs < Z) (hne : ¬(i = j ∧ t = 0)) (z : Circle) :
    ‖atPhase (N := N) (shiftChirp p Z i) (shiftChirp p Z j) t z‖ ≤ C * Real.sqrt p := by
  obtain ⟨w,h⟩ := reduction (N := N) (p := p) 1 ↑(i.val*Z) 1 ↑(j.val*Z) t z
  unfold shiftChirp
  rw [h, sub_self, one_mul, one_mul]
  have h3 : (3 : ZMod p) ≠ 0 := by
    have he := ZMod.val_natCast_of_lt hp
    norm_num at he
    intro hz
    simp [hz] at he
  exact hq _ (by omega) _ (mul_ne_zero h3 (sub_ne_zero.mpr (shift_offset hK ht hne))) w

def Below (s : Fin K → Fin N → ℂ) (Z : ℕ) (B : ℝ) :=
  ∀ i j t, Int.natAbs t < Z → ¬(i = j ∧ t = 0) → ∀ z,
    ‖atPhase (s i) (s j) t z‖ ≤ B

omit [NeZero p] in
theorem distinct_of_bound {s : Fin K → Fin N → ℂ} {B : ℝ} (hz : 0 < Z)
    (hu : ∀ i n, ‖s i n‖ = 1) (hb : Below s Z B) (h : B < N) :
    Function.Injective s := by
  intro i j he
  by_contra hne
  have hh := hb i j 0 (by simpa) (by simp [hne]) 1
  rw [he] at hh
  have ht (k : Fin (N - (0 : ℤ).natAbs)) :
      right (N := N) 0 k = left (N := N) 0 k := by
    apply Fin.ext
    simp [left,right]
  exact h.not_ge (by simpa [atPhase, ht, Complex.mul_conj', hu] using hh)

omit [NeZero p] in
theorem theta_bounds [NeZero N] (F : Family K N) {B : ℝ} (hb : 0 ≤ B)
    (hs : Below F.s Z B) (D : Set Circle) :
    dopplerTheta K N Z D ≤ B ∧ theta K N Z ≤ B := by
  constructor
  · apply ciInf_le_of_le (show BddBelow (Set.range fun G : Family K N =>
        dopplerPeak G Z D) from ⟨0, by rintro _ ⟨G,rfl⟩; exact doppler_nonneg G _ _⟩) F
    apply csSup_le ⟨0,Set.mem_insert 0 _⟩
    rintro _ (rfl|⟨i,j,t,z,ht,hne,_,rfl⟩)
    · exact hb
    · exact hs _ _ _ ht hne _
  · apply ciInf_le_of_le (show BddBelow (Set.range fun G : Family K N =>
        peak G Z) from ⟨0, by rintro _ ⟨G,rfl⟩; exact peak_nonneg G _⟩) F
    apply csSup_le ⟨0,Set.mem_insert 0 _⟩
    rintro _ (rfl|⟨i,j,t,v,ht,hne,rfl⟩)
    · exact hb
    by_cases hh : i = j ∧ t = 0
    · rcases hh with ⟨rfl,rfl⟩
      simp only [true_and] at hne
      simpa [spike (F.unit _) v, hne] using hb
    simpa only [← grid_agrees, gridRow, row, bin] using hs i j t ht hh (ZMod.toCircle v)

theorem shiftChirp_atlas [NeZero N] [Fact p.Prime] (hp : 3 < p)
    (hn : N < p) (hK : K*Z < p) (hz : 0 < Z)
    (hc : 0 ≤ C) (hq : Quadratic p C) (h : C * Real.sqrt p < N) (D : Set Circle) :
    Function.Injective (shiftChirp (N := N) (K := K) p Z) ∧
    dopplerTheta K N Z D ≤ C * Real.sqrt p ∧ theta K N Z ≤ C * Real.sqrt p := by
  have hu (i : Fin K) (n : Fin N) : ‖shiftChirp p Z i n‖ = 1 := by
    simp [shiftChirp, chirp, ZMod.stdAddChar_apply]
  have hb : Below (shiftChirp (N := N) (K := K) p Z) Z (C * Real.sqrt p) :=
    shiftChirp_bound hp hn hK hq
  have hd := distinct_of_bound hz hu hb h
  exact ⟨hd,theta_bounds ⟨_,hu,hd⟩ (by positivity) hb D⟩

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
