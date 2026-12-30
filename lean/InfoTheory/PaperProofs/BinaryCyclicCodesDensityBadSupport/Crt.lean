import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.LocalPlotkin

/-!
# CRT coordinates and local roots of unity

For a pairwise coprime family `b : ι → ℕ` we use `ZMod.prodEquivPi` to identify
`ℤ/∏ b_i` with `∏ ℤ/b_i`.  The idempotent `M_i` (`≡ 1 mod b_i`, `≡ 0 mod b_j`) gives the
local root `ω_i = ch ω M_i`, a primitive `b_i`-th root of unity.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

attribute [local instance] charTwo_of_algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The CRT isomorphism. -/
def crt (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) :
    ZMod (∏ i, b i) ≃+* ((i : ι) → ZMod (b i)) := ZMod.prodEquivPi b hcop

/-- The CRT lift of a single coordinate. -/
def lift1 (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) (z : ZMod (b i)) :
    ZMod (∏ i, b i) := (crt b hcop).symm (Pi.single i z)

lemma crt_lift1 (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) (z : ZMod (b i)) :
    crt b hcop (lift1 b hcop i z) = Pi.single i z := by
  simp [lift1]

lemma lift1_mul (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) (z : ZMod (b i))
    (j : ZMod (∏ i, b i)) :
    lift1 b hcop i z * j = lift1 b hcop i (z * crt b hcop j i) := by
  apply (crt b hcop).injective
  rw [map_mul, crt_lift1, crt_lift1]
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Pi.single_apply, hk]

lemma lift1_natCast_mul (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) (n : ℕ) :
    lift1 b hcop i (n : ZMod (b i)) = (n : ZMod (∏ i, b i)) * lift1 b hcop i 1 := by
  apply (crt b hcop).injective
  rw [map_mul, crt_lift1, crt_lift1, map_natCast]
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Pi.single_apply, hk]

lemma lift1_val (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) [NeZero (b i)]
    (z : ZMod (b i)) :
    lift1 b hcop i z = (z.val : ZMod (∏ i, b i)) * lift1 b hcop i 1 := by
  rw [← lift1_natCast_mul, ZMod.natCast_zmod_val]

lemma lift1_add (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) (z z' : ZMod (b i)) :
    lift1 b hcop i (z + z') = lift1 b hcop i z + lift1 b hcop i z' := by
  simp [lift1, Pi.single_add]

lemma crt_symm_eq_sum (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (v : (i : ι) → ZMod (b i)) :
    (crt b hcop).symm v = ∑ i, lift1 b hcop i (v i) := by
  apply (crt b hcop).injective
  rw [RingEquiv.apply_symm_apply, map_sum]
  funext k
  simp [crt_lift1, Finset.sum_apply, Pi.single_apply]

section Roots

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The local root `ω_i`. -/
def locRoot (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (ω : F) (i : ι) : F :=
  ch ω (lift1 b hcop i 1)

variable (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)] {ω : F}

lemma ch_lift1 (hω1 : ω ^ (∏ i, b i) = 1) (i : ι) (z : ZMod (b i)) :
    ch ω (lift1 b hcop i z) = locRoot b hcop ω i ^ z.val := by
  haveI : NeZero (b i) := ⟨fun h => NeZero.ne (∏ i, b i) (Finset.prod_eq_zero (mem_univ i) h)⟩
  rw [lift1_val, locRoot, ch_pow hω1]

lemma ch_eq_one_iff (hω : IsPrimitiveRoot ω (∏ i, b i)) (x : ZMod (∏ i, b i)) :
    ch ω x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold ch at h
    have hd := hω.dvd_of_pow_eq_one _ h
    have hlt := ZMod.val_lt x
    have : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    exact (ZMod.val_eq_zero x).mp this
  · rintro rfl; exact ch_zero

lemma locRoot_isPrimitive (hω : IsPrimitiveRoot ω (∏ i, b i)) (i : ι) :
    IsPrimitiveRoot (locRoot b hcop ω i) (b i) := by
  have hω1 := hω.pow_eq_one
  have key : ∀ n : ℕ, locRoot b hcop ω i ^ n = 1 ↔ b i ∣ n := by
    intro n
    rw [locRoot, ch_pow hω1, ch_eq_one_iff b hω, ← lift1_natCast_mul]
    constructor
    · intro h
      have := congrFun (congrArg (crt b hcop) h) i
      rw [crt_lift1, map_zero] at this
      simp only [Pi.single_eq_same, Pi.zero_apply] at this
      exact (CharP.cast_eq_zero_iff (ZMod (b i)) (b i) n).mp this
    · intro h
      rw [(CharP.cast_eq_zero_iff (ZMod (b i)) (b i) n).mpr h]
      simp [lift1]
  exact ⟨(key _).mpr dvd_rfl, fun l hl => (key l).mp hl⟩

end Roots

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
