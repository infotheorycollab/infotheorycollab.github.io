import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Moment

/-!
# Lemma 1: reduction from length `2^a m` to the odd part `m`

For a binary cyclic code `C` of length `N = 2^a m` (`m` odd), let `W_s = {c ∈ C : c(· + s) = c}`.
The difference operator `c ↦ c(· + s) - c` maps `W_{2s}` into `W_s` with kernel `W_s`, so
`dim W_{2s} ≤ 2 dim W_s`.  Since `W_{2^a m} = C`, `dim C ≤ 2^a dim W_m`.  The `m`-periodic codewords
are exactly the lifts `f ∘ (mod m)` of a cyclic code `D` of length `m`, and the lift multiplies weights
by `2^a`.  Hence `R(D) ≥ R(C)` and `δ(D) ≥ δ(C)`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

variable {N : ℕ}

/-- Shift by `s`. -/
def shiftL (s : ZMod N) : (ZMod N → ZMod 2) →ₗ[ZMod 2] (ZMod N → ZMod 2) where
  toFun c := fun j => c (j + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `c ↦ c(· + s) - c`. -/
def diffL (s : ZMod N) : (ZMod N → ZMod 2) →ₗ[ZMod 2] (ZMod N → ZMod 2) := shiftL s - LinearMap.id

lemma diffL_apply (s : ZMod N) (c : ZMod N → ZMod 2) (j : ZMod N) :
    diffL s c j = c (j + s) - c j := rfl

/-- `s`-periodic codewords. -/
def perW (C : CyclicCode N) (s : ZMod N) : Submodule (ZMod 2) (ZMod N → ZMod 2) :=
  C.code ⊓ LinearMap.ker (diffL s)

lemma mem_perW {C : CyclicCode N} {s : ZMod N} {c : ZMod N → ZMod 2} :
    c ∈ perW C s ↔ c ∈ C.code ∧ ∀ j, c (j + s) = c j := by
  unfold perW
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    have := congrFun h2 j
    rw [diffL_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    funext j
    rw [diffL_apply, Pi.zero_apply, h2, sub_self]

lemma two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := rfl

lemma finrank_perW_double [NeZero N] (C : CyclicCode N) (s : ZMod N) :
    Module.finrank (ZMod 2) (perW C (s + s)) ≤ 2 * Module.finrank (ZMod 2) (perW C s) := by
  set f := (diffL s).domRestrict (perW C (s + s)) with hf
  have hrange : LinearMap.range f ≤ perW C s := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    rw [mem_perW] at hc ⊢
    simp only [hf, LinearMap.domRestrict_apply]
    refine ⟨?_, fun j => ?_⟩
    · have h1 : (fun j => c (j + s)) ∈ C.code := C.translate_mem hc.1 s
      have : diffL s c = (fun j => c (j + s)) - c := by funext j; rfl
      rw [this]; exact C.code.sub_mem h1 hc.1
    · rw [diffL_apply, diffL_apply, add_assoc, hc.2 j]
      have h2 : (2 : ZMod 2) * c (j + s) = 0 := by rw [two_eq_zero_zmod2, zero_mul]
      have h3 : (2 : ZMod 2) * c j = 0 := by rw [two_eq_zero_zmod2, zero_mul]
      linear_combination h3 - h2
  have hker : Module.finrank (ZMod 2) (LinearMap.ker f) ≤ Module.finrank (ZMod 2) (perW C s) := by
    let g : LinearMap.ker f →ₗ[ZMod 2] perW C s :=
      { toFun := fun x => ⟨x.1.1, by
          have hx := x.2
          rw [LinearMap.mem_ker] at hx
          have hc := x.1.2
          rw [mem_perW] at hc ⊢
          refine ⟨hc.1, fun j => ?_⟩
          have := congrFun hx j
          simp only [hf, LinearMap.domRestrict_apply, diffL_apply, Pi.zero_apply,
            sub_eq_zero] at this
          exact this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro x y h
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have h1 := Submodule.finrank_mono hrange
  omega

lemma perW_zero (C : CyclicCode N) : perW C 0 = C.code := by
  ext c
  rw [mem_perW]
  simp

lemma finrank_code_le [NeZero N] (C : CyclicCode N) (m a : ℕ) (hN : N = 2 ^ a * m) :
    C.dim ≤ 2 ^ a * Module.finrank (ZMod 2) (perW C (m : ZMod N)) := by
  have key : ∀ k, Module.finrank (ZMod 2) (perW C ((2 ^ k * m : ℕ) : ZMod N)) ≤
      2 ^ k * Module.finrank (ZMod 2) (perW C (m : ZMod N)) := by
    intro k
    induction k with
    | zero =>
      rw [show (2 ^ 0 * m : ℕ) = m by ring, pow_zero, one_mul] <;> exact le_rfl
    | succ k ih =>
      have e : ((2 ^ (k + 1) * m : ℕ) : ZMod N) =
          ((2 ^ k * m : ℕ) : ZMod N) + ((2 ^ k * m : ℕ) : ZMod N) := by
        push_cast; ring
      rw [e]
      calc _ ≤ 2 * Module.finrank (ZMod 2) (perW C ((2 ^ k * m : ℕ) : ZMod N)) :=
            finrank_perW_double C _
        _ ≤ 2 * (2 ^ k * Module.finrank (ZMod 2) (perW C (m : ZMod N))) :=
            Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  have h := key a
  have e0 : ((2 ^ a * m : ℕ) : ZMod N) = 0 := by rw [← hN, ZMod.natCast_self]
  rw [e0, perW_zero] at h
  exact h

/-! ## The odd-part code -/

variable {a m : ℕ}

/-- Reduction modulo `m`. -/
def redM (a m : ℕ) : ZMod (2 ^ a * m) →+* ZMod m := ZMod.castHom (Dvd.intro_left _ rfl) (ZMod m)

/-- Lift of a word of length `m` to an `m`-periodic word of length `2^a m`. -/
def liftL (a m : ℕ) : (ZMod m → ZMod 2) →ₗ[ZMod 2] (ZMod (2 ^ a * m) → ZMod 2) where
  toFun f := fun j => f (redM a m j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The odd-part code `D = {f : f ∘ (mod m) ∈ C}`. -/
def oddCode (C : CyclicCode (2 ^ a * m)) : CyclicCode m where
  code := Submodule.comap (liftL a m) C.code
  shift_mem := by
    intro f hf
    rw [Submodule.mem_comap] at hf ⊢
    have := C.shift_mem _ hf
    convert this using 1
    funext j
    simp [liftL, map_add, map_one]

lemma redM_val [NeZero m] [NeZero (2 ^ a * m)] (j : ZMod (2 ^ a * m)) :
    (redM a m j).val = j.val % m := by
  simp only [redM, ZMod.castHom_apply]
  rw [ZMod.cast_eq_val, ZMod.val_natCast]

lemma periodic_iter {c : ZMod (2 ^ a * m) → ZMod 2} (hc : ∀ j, c (j + (m : ZMod (2 ^ a * m))) = c j)
    (x : ZMod (2 ^ a * m)) (k : ℕ) : c (x + ((m * k : ℕ) : ZMod (2 ^ a * m))) = c x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((m * (k + 1) : ℕ) : ZMod (2 ^ a * m)) = ((m * k : ℕ) : ZMod (2 ^ a * m)) + (m : ZMod _) by
      push_cast; ring, ← add_assoc, hc, ih]

lemma perW_le_map [NeZero m] [NeZero (2 ^ a * m)] (C : CyclicCode (2 ^ a * m)) :
    perW C (m : ZMod (2 ^ a * m)) ≤ (oddCode C).code.map (liftL a m) := by
  intro c hc
  rw [mem_perW] at hc
  refine ⟨fun y => c ((y.val : ℕ) : ZMod (2 ^ a * m)), ?_, ?_⟩
  · show liftL a m _ ∈ C.code
    convert hc.1 using 1
    funext j
    simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [redM_val]
    conv_rhs => rw [← ZMod.natCast_zmod_val j, ← Nat.mod_add_div j.val m]
    rw [Nat.cast_add]
    exact (periodic_iter hc.2 _ _).symm
  · funext j
    simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [redM_val]
    conv_rhs => rw [← ZMod.natCast_zmod_val j, ← Nat.mod_add_div j.val m]
    rw [Nat.cast_add]
    exact (periodic_iter hc.2 _ _).symm

lemma redM_surjective : Function.Surjective (redM a m) :=
  ZMod.castHom_surjective _

/-- Lifting multiplies weights by `2^a`. -/
lemma wt_liftL [NeZero m] [NeZero (2 ^ a * m)] (f : ZMod m → ZMod 2) :
    wt (liftL a m f) = 2 ^ a * wt f := by
  unfold wt
  -- the map `(y, k) ↦ y.val + m k` is a bijection `ZMod m × Fin (2^a) → ZMod (2^a m)`
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let e : ZMod m × Fin (2 ^ a) → ZMod (2 ^ a * m) := fun p => ((p.1.val + m * p.2.val : ℕ) : ZMod _)
  have hlt : ∀ r : ZMod m × Fin (2 ^ a), r.1.val + m * r.2.val < 2 ^ a * m := by
    intro r
    calc r.1.val + m * r.2.val < m + m * r.2.val := by have := ZMod.val_lt r.1; omega
      _ = m * (r.2.val + 1) := by ring
      _ ≤ m * 2 ^ a := Nat.mul_le_mul_left _ r.2.2
      _ = 2 ^ a * m := by ring
  have hred : ∀ p, redM a m (e p) = p.1 := by
    intro p
    apply ZMod.val_injective
    rw [redM_val]
    simp only [e]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt p), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hinj : Function.Injective e := by
    intro p q h
    have h1 : p.1 = q.1 := by rw [← hred p, ← hred q, h]
    have h2 := congrArg ZMod.val h
    simp only [e, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt p), Nat.mod_eq_of_lt (hlt q)] at h2
    rw [h1] at h2
    have h3 : p.2.val = q.2.val := by
      have := Nat.eq_of_mul_eq_mul_left hm (by omega : m * p.2.val = m * q.2.val)
      exact this
    exact Prod.ext h1 (Fin.ext h3)
  have hbij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]; ring
  have hcard : (univ.filter fun j => liftL a m f j ≠ 0).card =
      (univ.filter fun p : ZMod m × Fin (2 ^ a) => f p.1 ≠ 0).card := by
    symm
    refine Finset.card_bij (fun p _ => e p) ?_ (fun p _ q _ h => hinj h) ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk, hred]
      exact hp
    · intro j hj
      obtain ⟨p, rfl⟩ := hbij.2 j
      refine ⟨p, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      simpa [liftL, hred] using hj
  have hprod : (univ.filter fun p : ZMod m × Fin (2 ^ a) => f p.1 ≠ 0) =
      (univ.filter fun y => f y ≠ 0) ×ˢ (univ : Finset (Fin (2 ^ a))) := by
    ext p; simp
  have hfin : (univ.filter fun p : ZMod m × Fin (2 ^ a) => f p.1 ≠ 0).card =
      2 ^ a * (univ.filter fun y => f y ≠ 0).card := by
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  convert hcard.trans hfin using 2 <;> first | rfl | (ext; simp) | (congr 1; ext; simp)

/-- **Lemma 1 (odd-part reduction).** -/
theorem odd_reduction [NeZero m] [NeZero (2 ^ a * m)] (C : CyclicCode (2 ^ a * m))
    (hC : C.IsNonzero) :
    (oddCode C).IsNonzero ∧ C.rate ≤ (oddCode C).rate ∧ C.relDist ≤ (oddCode C).relDist := by
  have hdimC := finrank_code_le C m a rfl
  have hdimD : Module.finrank (ZMod 2) (perW C (m : ZMod (2 ^ a * m))) ≤ (oddCode C).dim :=
    (Submodule.finrank_mono (perW_le_map C)).trans (Submodule.finrank_map_le _ _)
  have hdim : C.dim ≤ 2 ^ a * (oddCode C).dim := hdimC.trans (Nat.mul_le_mul_left _ hdimD)
  have hCpos : 0 < C.dim := by
    unfold CyclicCode.dim
    rw [Module.finrank_pos_iff_exists_ne_zero]
    obtain ⟨c, hc, hc0⟩ := C.exists_nonzero hC
    exact ⟨⟨c, hc⟩, fun h => hc0 (congrArg Subtype.val h)⟩
  have hDne : (oddCode C).IsNonzero := by
    intro h0
    have : (oddCode C).dim = 0 := by
      unfold CyclicCode.dim; rw [h0]; exact finrank_bot _ _
    rw [this, mul_zero] at hdim; omega
  refine ⟨hDne, ?_, ?_⟩
  · unfold CyclicCode.rate
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2 ^ a * m))) hmpos]
    have : (C.dim : ℝ) ≤ 2 ^ a * (oddCode C).dim := by exact_mod_cast hdim
    push_cast
    nlinarith
  · -- distance
    obtain ⟨f, hf, hf0, hfw⟩ := (oddCode C).exists_minDist hDne
    have hfC : liftL a m f ∈ C.code := hf
    have hl0 : liftL a m f ≠ 0 := by
      intro h0; apply hf0; funext y
      obtain ⟨j, rfl⟩ := redM_surjective (a := a) y
      exact congrFun h0 j
    have hmin := C.minDist_le hfC hl0
    rw [wt_liftL, hfw] at hmin
    unfold CyclicCode.relDist
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2 ^ a * m))) hmpos]
    have : (C.minDist : ℝ) ≤ 2 ^ a * (oddCode C).minDist := by exact_mod_cast hmin
    push_cast
    nlinarith

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
