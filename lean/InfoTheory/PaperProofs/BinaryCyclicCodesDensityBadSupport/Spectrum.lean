import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Dft

/-!
# Spectrum of a binary cyclic code of odd length

For a binary cyclic code `C` of odd length `m` and a primitive `m`-th root `ω`, the spectrum
(set of nonzeros) is `S = {x : ∃ c ∈ C, ĉ(x) ≠ 0}`.  We prove
* `S` is doubling-stable;
* `dim C ≤ |S|` (Galois descent of linear independence);
* membership: if `a ∈ S` (witnessed by `c`) then every binary word whose frequencies lie in the
  doubling orbit of `a` belongs to `C`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

attribute [local instance] charTwo_of_algebra

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]
variable {m : ℕ} [NeZero m] {ω : F}

/-- Spectrum (set of nonzeros) of a binary cyclic code of length `m`. -/
def spec (ω : F) (C : CyclicCode m) : Finset (ZMod m) :=
  univ.filter fun x => ∃ c ∈ C.code, dft ω (emb c) x ≠ 0

/-- Doubling orbit of `a`. -/
def orb (a : ZMod m) : Set (ZMod m) := {x | ∃ k : ℕ, x = 2 ^ k * a}

lemma mem_orb_self (a : ZMod m) : a ∈ orb a := ⟨0, by simp⟩

lemma orb_double {a x : ZMod m} (hx : x ∈ orb a) : 2 * x ∈ orb a := by
  obtain ⟨k, rfl⟩ := hx; exact ⟨k + 1, by ring⟩

lemma orb_pow_double {a x : ZMod m} (hx : x ∈ orb a) (t : ℕ) : 2 ^ t * x ∈ orb a := by
  obtain ⟨k, rfl⟩ := hx; exact ⟨t + k, by ring⟩

lemma unit_two_of_odd (hm : Odd m) : IsUnit (2 : ZMod m) := by
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have := (ZMod.unitOfCoprime 2 hc).isUnit
  simpa [ZMod.coe_unitOfCoprime] using this

/-- Reindexing by doubling (a bijection for odd `m`). -/
lemma sum_double {M : Type*} [AddCommMonoid M] (hm : Odd m) (g : ZMod m → M) :
    ∑ x : ZMod m, g (2 * x) = ∑ x : ZMod m, g x := by
  obtain ⟨u, hu⟩ := unit_two_of_odd hm
  have := Equiv.sum_comp (Units.mulLeft u) g
  simpa [Units.mulLeft_apply, hu] using this

variable (hω : IsPrimitiveRoot ω m) (hm : Odd m)
include hω hm

lemma dft_emb_orb_ne_zero {c : ZMod m → ZMod 2} {a : ZMod m}
    (ha : dft ω (emb c) a ≠ 0) {x : ZMod m} (hx : x ∈ orb a) : dft ω (emb c) x ≠ 0 := by
  obtain ⟨k, rfl⟩ := hx
  rw [← dft_emb_pow hω hm]; exact pow_ne_zero _ ha

lemma spec_double {C : CyclicCode m} {x : ZMod m} (hx : x ∈ spec ω C) : 2 * x ∈ spec ω C := by
  simp only [spec, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, by rw [← dft_emb_sq hω hm]; exact pow_ne_zero _ h⟩

lemma orb_subset_spec {C : CyclicCode m} {a : ZMod m} (ha : a ∈ spec ω C) :
    orb a ⊆ (spec ω C : Set (ZMod m)) := by
  rintro x ⟨k, rfl⟩
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ', mul_assoc]; exact spec_double hω hm ih

/-- Membership through the spectrum. -/
lemma mem_of_freqIn_orb (C : CyclicCode m) {c : ZMod m → ZMod 2} (hc : c ∈ C.code) {a : ZMod m}
    (ha : dft ω (emb c) a ≠ 0) {v : ZMod m → ZMod 2} (hv : FreqIn ω (emb v) (orb a)) :
    v ∈ C.code := by
  have hω1 : ω ^ m = 1 := hω.pow_eq_one
  set g : ZMod m → F := fun x => dft ω (emb v) x / dft ω (emb c) x with hgdef
  have hg : ∀ x, g x * dft ω (emb c) x = dft ω (emb v) x := by
    intro x
    by_cases hx : x ∈ orb a
    · exact div_mul_cancel₀ _ (dft_emb_orb_ne_zero hω hm ha hx)
    · simp [g, hv x hx]
  have hg2 : ∀ x, g x ^ 2 = g (2 * x) := by
    intro x; simp only [g]; rw [div_pow, dft_emb_sq hω hm, dft_emb_sq hω hm]
  set f := idft ω g with hfdef
  have hf2 : ∀ j, f j ^ 2 = f j := by
    intro j
    simp only [f, idft]
    rw [sum_sq_char2]
    calc ∑ x, (g x * ch ω (x * j)) ^ 2 = ∑ x, g (2 * x) * ch ω ((2 * x) * j) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow, hg2, ch_sq hω1]; ring_nf
      _ = ∑ y, g y * ch ω (y * j) := sum_double hm (fun y => g y * ch ω (y * j))
  obtain ⟨b, hb⟩ := exists_binary_of_sq_eq_self f hf2
  have hu := C.conv_mem hc b
  have hconv : emb (F := F) (fun j => ∑ i, b i * c (j - i)) =
      fun j => ∑ i, f i * emb c (j - i) := by
    funext j
    simp only [emb, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hb]; rfl
  have heq : (fun j => ∑ i, b i * c (j - i)) = v := by
    apply emb_injective (F := F)
    apply dft_injective hω hm
    rw [hconv, dft_conv hω hm]
    funext x
    rw [show dft ω f = g from dft_idft hω hm g, hg]
  rwa [heq] at hu

/-- `dim C ≤ |spec C|`. -/
lemma dim_le_card_spec (C : CyclicCode m) : C.dim ≤ (spec ω C).card := by
  let e := Module.finBasis (ZMod 2) C.code
  let E : Fin (Module.finrank (ZMod 2) C.code) → (ZMod m → F) :=
    fun i => emb ((e i : C.code) : ZMod m → ZMod 2)
  -- Galois descent of linear independence
  have hE : ∀ lam : Fin (Module.finrank (ZMod 2) C.code) → F, ∑ i, lam i • E i = 0 →
      ∀ i, lam i = 0 := by
    intro lam hsum i
    rw [← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
    intro φ
    have hzero : ∑ i, φ (lam i) • (e i : C.code) = 0 := by
      apply Subtype.ext
      funext j
      have hj := congrFun hsum j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, E, emb] at hj
      have := congrArg φ hj
      rw [map_sum, map_zero] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (lam i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hli := e.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    exact hli _ hzero i
  -- frequency restriction map
  let Ψ : (ZMod m → F) →ₗ[F] ((spec ω C) → F) :=
    { toFun := fun f x => dft ω f x
      map_add' := by intro f g; funext x; simp [dft_add]
      map_smul' := by intro c f; funext x; simp [dft_smul] }
  have hind : LinearIndependent F (fun i => Ψ (E i)) := by
    rw [Fintype.linearIndependent_iff]
    intro lam hsum
    apply hE lam
    apply eq_zero_of_dft_eq_zero hω hm
    intro x
    by_cases hx : x ∈ spec ω C
    · have := congrFun hsum ⟨x, hx⟩
      simpa [Ψ, ← map_smul, ← map_sum, dft_sum, dft_smul, Finset.sum_apply] using this
    · rw [dft_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dft_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : dft ω (E i) x = 0 := by
        by_contra hne
        apply hx
        simp only [spec, mem_filter, mem_univ, true_and]
        exact ⟨_, (e i).2, hne⟩
      rw [this, mul_zero]
  have := hind.fintype_card_le_finrank
  simpa [CyclicCode.dim, Module.finrank_fintype_fun_eq_card] using this

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
