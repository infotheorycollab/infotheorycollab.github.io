import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Defs

/-!
# Discrete Fourier transform on `ℤ/m` (odd `m`) over a finite field of characteristic two

We fix a field `F` with an `𝔽₂`-algebra structure and a primitive `m`-th root of unity `ω ∈ F`,
`m` odd.  Characters are `x ↦ ω^{(x j).val}`.  We prove orthogonality, inversion, the convolution
theorem, the Frobenius rule `f̂(x)² = f̂(2x)` for binary words, and frequency calculus
(`FreqIn`) for sums, products and squares.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

lemma charTwo_of_algebra : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

attribute [local instance] charTwo_of_algebra

lemma two_eq_zero_F : (2 : F) = 0 := by
  have := CharP.cast_eq_zero F 2
  exact_mod_cast this

lemma odd_cast_eq_one {m : ℕ} (hm : Odd m) : (m : F) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  push_cast
  simp [two_eq_zero_F]

omit [Algebra (ZMod 2) F] in
lemma sq_eq_self_iff (y : F) : y ^ 2 = y ↔ y = 0 ∨ y = 1 := by
  constructor
  · intro h
    have : y * (y - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

lemma add_sq_char2 (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by rw [add_pow_char]

lemma sum_sq_char2 {α : Type*} (s : Finset α) (f : α → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by rw [sum_pow_char]

lemma neg_eq_self_F (x : F) : -x = x := by
  have : (2 : F) * x = 0 := by rw [two_eq_zero_F, zero_mul]
  rw [two_mul] at this
  exact (neg_eq_of_add_eq_zero_left this)

/-- Embedding of binary words. -/
def emb {ι : Type*} (c : ι → ZMod 2) : ι → F := fun j => algebraMap (ZMod 2) F (c j)

lemma emb_injective {ι : Type*} : Function.Injective (emb (F := F) (ι := ι)) := by
  intro c d h
  funext j
  exact (algebraMap (ZMod 2) F).injective (congrFun h j)

lemma emb_sq {ι : Type*} (c : ι → ZMod 2) (j : ι) : (emb (F := F) c j) ^ 2 = emb c j := by
  unfold emb
  rw [← map_pow]
  congr 1
  have := ZMod.pow_card (p := 2) (c j)
  simpa using this

lemma exists_binary_of_sq_eq_self {ι : Type*} (f : ι → F) (hf : ∀ j, f j ^ 2 = f j) :
    ∃ b : ι → ZMod 2, emb b = f := by
  refine ⟨fun j => if f j = 0 then 0 else 1, ?_⟩
  funext j
  unfold emb
  rcases (sq_eq_self_iff (f j)).mp (hf j) with h | h <;> simp [h]

variable {m : ℕ} [NeZero m]

/-- Characters of `ℤ/m`. -/
def ch (ω : F) (x : ZMod m) : F := ω ^ x.val

variable {ω : F}

lemma pow_mod_of_pow_eq_one (hω : ω ^ m = 1) (n : ℕ) : ω ^ (n % m) = ω ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hω, one_pow, mul_one]

lemma ch_natCast (hω : ω ^ m = 1) (n : ℕ) : ch (m := m) ω (n : ZMod m) = ω ^ n := by
  unfold ch; rw [ZMod.val_natCast, pow_mod_of_pow_eq_one hω]

lemma ch_add (hω : ω ^ m = 1) (x y : ZMod m) : ch ω (x + y) = ch ω x * ch ω y := by
  unfold ch; rw [ZMod.val_add, pow_mod_of_pow_eq_one hω, pow_add]

lemma ch_zero : ch (m := m) ω 0 = 1 := by simp [ch]

lemma ch_neg_mul (hω : ω ^ m = 1) (x : ZMod m) : ch ω (-x) * ch ω x = 1 := by
  rw [← ch_add hω, neg_add_cancel, ch_zero]

lemma ch_ne_zero (hω : ω ^ m = 1) (x : ZMod m) : ch ω x ≠ 0 := by
  intro h; have := ch_neg_mul hω x; rw [h, mul_zero] at this; exact zero_ne_one this

lemma ch_sq (hω : ω ^ m = 1) (x : ZMod m) : ch ω x ^ 2 = ch ω (2 * x) := by
  rw [sq, ← ch_add hω, two_mul]

lemma ch_pow (hω : ω ^ m = 1) (x : ZMod m) (k : ℕ) : ch ω x ^ k = ch ω ((k : ZMod m) * x) := by
  induction k with
  | zero => simp [ch]
  | succ k ih => rw [pow_succ, ih, ← ch_add hω]; push_cast; ring_nf

/-- Reindexing a sum over `ℤ/m` by `val`. -/
lemma sum_zmod_val {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ j : ZMod m, g j.val = ∑ k ∈ range m, g k := by
  refine Finset.sum_nbij' (fun j => j.val) (fun k => (k : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro j _; simp [ZMod.val_lt]
  · intro k _; simp
  · intro j _; simp [ZMod.natCast_zmod_val]
  · intro k hk; simp only [mem_coe, mem_range] at hk; simp [ZMod.val_cast_of_lt hk]
  · intro j _; rfl

/-- Orthogonality of characters. -/
lemma sum_ch_mul (hω : IsPrimitiveRoot ω m) (hm : Odd m) (x : ZMod m) :
    ∑ j : ZMod m, ch ω (x * j) = if x = 0 then 1 else 0 := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  split_ifs with hx
  · subst hx; simp [ch_zero, odd_cast_eq_one hm]
  · set η := ω ^ x.val with hη
    have hterm : ∀ j : ZMod m, ch ω (x * j) = η ^ j.val := by
      intro j
      have : x * j = ((x.val * j.val : ℕ) : ZMod m) := by simp
      rw [this, ch_natCast hω1, hη, pow_mul]
    simp_rw [hterm]
    rw [sum_zmod_val (fun k => η ^ k)]
    have hη1 : η ≠ 1 := by
      intro h
      have hdvd := (hω.pow_eq_one_iff_dvd x.val).mp h
      have hlt := ZMod.val_lt x
      have hpos : 0 < x.val := by
        rw [Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero]; exact hx
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
    have hηm : η ^ m = 1 := by rw [hη, ← pow_mul, mul_comm, pow_mul, hω1, one_pow]
    have := geom_sum_mul η m
    rw [hηm, sub_self] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hη1

/-- Discrete Fourier transform (`f̂(x) = ∑_j f(j) ω^{-xj}`). -/
def dft (ω : F) (f : ZMod m → F) (x : ZMod m) : F := ∑ j, f j * ch ω (-(x * j))

/-- Character expansion. -/
def idft (ω : F) (g : ZMod m → F) (j : ZMod m) : F := ∑ x, g x * ch ω (x * j)

variable (hω : IsPrimitiveRoot ω m) (hm : Odd m)
include hω hm

lemma idft_dft (f : ZMod m → F) : idft ω (dft ω f) = f := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  funext j
  unfold idft dft
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have : ∀ i : ZMod m, ∑ x : ZMod m, f i * (ch ω (-(x * i)) * ch ω (x * j)) =
      f i * ∑ x : ZMod m, ch ω ((j - i) * x) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ch_add hω1]; congr 2; ring
  simp_rw [this, sum_ch_mul hω hm, sub_eq_zero]
  simp

lemma dft_idft (g : ZMod m → F) : dft ω (idft ω g) = g := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  funext x
  unfold idft dft
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have : ∀ y : ZMod m, ∑ j : ZMod m, g y * (ch ω (y * j) * ch ω (-(x * j))) =
      g y * ∑ j : ZMod m, ch ω ((y - x) * j) := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ch_add hω1]; congr 2; ring
  simp_rw [this, sum_ch_mul hω hm, sub_eq_zero]
  simp

lemma dft_injective : Function.Injective (dft (m := m) ω) := by
  intro f g h
  rw [← idft_dft hω hm f, ← idft_dft hω hm g, h]

lemma eq_zero_of_dft_eq_zero {f : ZMod m → F} (h : ∀ x, dft ω f x = 0) : f = 0 := by
  apply dft_injective hω hm
  funext x; rw [h x]; simp [dft]

omit hω hm in
lemma dft_add (f g : ZMod m → F) : dft ω (f + g) = dft ω f + dft ω g := by
  funext x; simp [dft, add_mul, Finset.sum_add_distrib]

omit hω hm in
lemma dft_smul (c : F) (f : ZMod m → F) : dft ω (c • f) = c • dft ω f := by
  funext x; simp [dft, Finset.mul_sum, mul_assoc]

omit hω hm in
lemma dft_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod m → F) :
    dft ω (∑ i ∈ s, f i) = ∑ i ∈ s, dft ω (f i) := by
  funext x; simp [dft, Finset.sum_mul, Finset.sum_apply]; rw [Finset.sum_comm]

/-- `dft` as an `F`-linear map. -/
def dftLin : (ZMod m → F) →ₗ[F] (ZMod m → F) where
  toFun := dft ω
  map_add' := dft_add
  map_smul' := dft_smul

/-- Convolution theorem. -/
lemma dft_conv (f h : ZMod m → F) :
    dft ω (fun j => ∑ i, f i * h (j - i)) = fun x => dft ω f x * dft ω h x := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  funext x
  unfold dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [show -(x * (j + i)) = -(x * i) + -(x * j) by ring, ch_add hω1]
  ring

/-- Frobenius rule for binary words. -/
lemma dft_emb_sq (c : ZMod m → ZMod 2) (x : ZMod m) :
    (dft ω (emb c) x) ^ 2 = dft ω (emb c) (2 * x) := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  unfold dft
  rw [sum_sq_char2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, emb_sq, ch_sq hω1]
  congr 2; ring

lemma dft_emb_pow (c : ZMod m → ZMod 2) (x : ZMod m) (k : ℕ) :
    (dft ω (emb c) x) ^ (2 ^ k) = dft ω (emb c) (2 ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, dft_emb_sq hω hm]
    congr 1; push_cast; ring

/-- Frequency support predicate. -/
def FreqIn (ω : F) (f : ZMod m → F) (T : Set (ZMod m)) : Prop := ∀ x, x ∉ T → dft ω f x = 0

omit hm in
lemma freqIn_mono {f : ZMod m → F} {T T' : Set (ZMod m)} (h : FreqIn ω f T) (hT : T ⊆ T') :
    FreqIn ω f T' := fun x hx => h x (fun h' => hx (hT h'))

omit hω hm in
lemma freqIn_add {f g : ZMod m → F} {T : Set (ZMod m)} (hf : FreqIn ω f T) (hg : FreqIn ω g T) :
    FreqIn ω (f + g) T := by
  intro x hx; rw [dft_add]; simp [hf x hx, hg x hx]

omit hω hm in
lemma freqIn_sum {ι : Type*} (s : Finset ι) {f : ι → ZMod m → F} {T : Set (ZMod m)}
    (hf : ∀ i ∈ s, FreqIn ω (f i) T) : FreqIn ω (∑ i ∈ s, f i) T := by
  intro x hx; rw [dft_sum]; simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi x hx

omit hω hm in
lemma freqIn_smul {f : ZMod m → F} {T : Set (ZMod m)} (c : F) (hf : FreqIn ω f T) :
    FreqIn ω (c • f) T := by
  intro x hx; rw [dft_smul]; simp [hf x hx]

/-- A character combination has frequencies in its index set; its transform is its coefficient. -/
lemma dft_charComb (T : Finset (ZMod m)) (β : ZMod m → F) (x : ZMod m) :
    dft ω (fun j => ∑ y ∈ T, β y * ch ω (y * j)) x = if x ∈ T then β x else 0 := by
  have : (fun j => ∑ y ∈ T, β y * ch ω (y * j)) =
      idft ω (fun y => if y ∈ T then β y else 0) := by
    funext j; unfold idft
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_zero (s := univ.filter fun y => y ∉ T) (by intro y hy; simp at hy; simp [hy]),
      add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [hy]
  rw [this, dft_idft hω hm]

lemma freqIn_charComb (T : Finset (ZMod m)) (β : ZMod m → F) :
    FreqIn ω (fun j => ∑ y ∈ T, β y * ch ω (y * j)) (T : Set (ZMod m)) := by
  intro x hx; rw [dft_charComb hω hm]; simp only [mem_coe] at hx; simp [hx]

/-- Products of words: frequencies add. -/
lemma freqIn_mul {f g : ZMod m → F} {T₁ T₂ : Set (ZMod m)}
    (hf : FreqIn ω f T₁) (hg : FreqIn ω g T₂) :
    FreqIn ω (f * g) (Set.image2 (· + ·) T₁ T₂) := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  have hexp : f * g = fun j => ∑ p : ZMod m × ZMod m,
      (dft ω f p.1 * dft ω g p.2) * ch ω ((p.1 + p.2) * j) := by
    funext j
    have h1 := congrFun (idft_dft hω hm f) j
    have h2 := congrFun (idft_dft hω hm g) j
    simp only [Pi.mul_apply]
    rw [← h1, ← h2]
    unfold idft
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [add_mul, ch_add hω1]; ring
  intro x hx
  rw [hexp]
  -- write as a character combination indexed by `ZMod m`
  have : (fun j => ∑ p : ZMod m × ZMod m, (dft ω f p.1 * dft ω g p.2) * ch ω ((p.1 + p.2) * j)) =
      fun j => ∑ z ∈ (Finset.univ : Finset (ZMod m)),
        (∑ p ∈ univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = z),
          dft ω f p.1 * dft ω g p.2) * ch ω (z * j) := by
    funext j
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (ZMod m × ZMod m)))
      (g := fun p => p.1 + p.2)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp; rw [hp.2]
  rw [this, dft_charComb hω hm]
  simp only [mem_univ, if_true]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and] at hp
  by_cases h1 : p.1 ∈ T₁
  · by_cases h2 : p.2 ∈ T₂
    · exact absurd ⟨p.1, h1, p.2, h2, hp⟩ hx
    · rw [hg _ h2, mul_zero]
  · rw [hf _ h1, zero_mul]

/-- Squares of words: frequencies double. -/
lemma freqIn_sq {f : ZMod m → F} {T : Set (ZMod m)} (hf : FreqIn ω f T) :
    FreqIn ω (fun j => f j ^ 2) ((fun y => 2 * y) '' T) := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  have hexp : (fun j => f j ^ 2) = fun j => ∑ z ∈ (Finset.univ : Finset (ZMod m)),
      (∑ y ∈ univ.filter (fun y : ZMod m => 2 * y = z), dft ω f y ^ 2) * ch ω (z * j) := by
    funext j
    have h1 := congrFun (idft_dft hω hm f) j
    rw [← h1]; unfold idft
    rw [sum_sq_char2]
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (ZMod m))) (g := fun y => 2 * y)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [mem_filter] at hy
    rw [mul_pow, ch_sq hω1, ← hy.2]; ring_nf
  intro x hx
  rw [hexp, dft_charComb hω hm]
  simp only [mem_univ, if_true]
  refine Finset.sum_eq_zero fun y hy => ?_
  simp only [mem_filter, mem_univ, true_and] at hy
  by_cases h : y ∈ T
  · exact absurd ⟨y, h, hy⟩ hx
  · rw [hf y h]; ring

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
