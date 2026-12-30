module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Group.Circle
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Frame
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Haar moments of a planar walk and the count of distinct-letter words. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate Classical

theorem factorial_lower (r m : ℕ) :
    (r.factorial : ℝ) * m.descFactorial r ≤ P r m := by
  let f := fun x : (Fin r ↪ Fin m) × Equiv.Perm (Fin r) =>
    ((x.1 : Fin r → Fin m), (x.1 : Fin r → Fin m) ∘ x.2)
  have hf : Function.Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ h
    have he : a = b := DFunLike.coe_injective (congrArg Prod.fst h)
    subst b
    have ht : s = t := Equiv.ext fun i => a.injective (congrFun (congrArg Prod.snd h) i)
    rw [ht]
  unfold P pairCount
  let g := fun p : (Fin r → Fin m) × (Fin r → Fin m) =>
    if Same p.1 p.2 then (1 : ℝ) else 0
  have hl := inject_sum (f := g) (g := fun _ => 1) f hf
    (fun x => by unfold g; split <;> norm_num)
    (fun x => by rw [show g (f x) = 1 from ite_eq_left ⟨x.2, rfl⟩])
  rw [Fintype.sum_prod_type g] at hl
  simpa [ Fintype.card_perm, Fintype.card_embedding_eq, g,
    mul_comm] using hl

variable {r m : ℕ}

def word (x : Fin r → Fin m) (z : Fin m → Circle) := ∏ i, (z (x i) : ℂ)

theorem same_of_word (x y : Fin r → Fin m) (h : ∀ z, word x z = word y z) :
    Same x y := by
  let ζ := ZMod.toCircle (1 : ZMod (r+1))
  have hζ (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r)
      (he : (ζ : ℂ)^a = (ζ : ℂ)^b) : a = b := by
    change ZMod.stdAddChar (1 : ZMod (r+1)) ^ a = ZMod.stdAddChar (1 : ZMod (r+1)) ^ b at he
    rw [← map_nsmul_eq_pow, ← map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one] at he
    have ht := congrArg ZMod.val (ZMod.injective_stdAddChar he)
    rwa [ZMod.val_natCast_of_lt (by omega : a < r+1),
      ZMod.val_natCast_of_lt (by omega : b < r+1)] at ht
  have hcard (j : Fin m) :
      Fintype.card { i // y i = j } = Fintype.card { i // x i = j } := by
    let z := fun k => if k = j then ζ else (1 : Circle)
    have he (w : Fin r → Fin m) : word w z =
        (ζ : ℂ) ^ Fintype.card {i // w i = j} := by
      simp only [word, z, apply_ite (fun u : Circle => (u : ℂ)), Circle.coe_one,
        ← prod_filter, prod_const, Fintype.card_subtype]
    apply hζ _ _ (by simpa using Fintype.card_subtype_le (fun i => y i = j))
      (by simpa using Fintype.card_subtype_le (fun i => x i = j))
    rw [← he y, ← he x, h]
  let e := fun j => Fintype.equivOfCardEq (hcard j)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

variable (μ : Measure Circle) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

abbrev iid (m : ℕ) (μ : Measure Circle) := Measure.pi (fun _ : Fin m => μ)

theorem word_integral (x y : Fin r → Fin m) :
    (∫ z, word x z * conj (word y z) ∂(iid m μ)) =
    if Same x y then (1 : ℂ) else 0 := by
  have hu (z : Fin m → Circle) : ‖word x z‖ = 1 := by simp [word, norm_prod]
  split_ifs with h
  · obtain ⟨σ, rfl⟩ := h
    have he (z : Fin m → Circle) : word (x ∘ σ) z = word x z :=
      Equiv.prod_comp σ (fun i => (z (x i) : ℂ))
    simp [he, Complex.mul_conj', hu]
  · obtain ⟨g, hg⟩ := not_forall.mp (mt (same_of_word x y) h)
    let f := fun z => word x z * conj (word y z)
    have hmul (a : Fin r → Fin m) (z : Fin m → Circle) :
        word a (g*z) = word a g * word a z := by simp [word, prod_mul_distrib]
    have ht (z : Fin m → Circle) : f (g*z) = f g * f z := by
      simp only [f, hmul, map_mul]
      ring
    have he := integral_mul_left_eq_self (μ := iid m μ) f g
    simp_rw [ht, integral_const_mul] at he
    have hh : f g ≠ 1 := by
      intro hfg
      apply hg
      have hy : ‖word y g‖ = 1 := by simp [word, norm_prod]
      have hh := congrArg (fun z => z * word y g) hfg
      simpa [f, mul_assoc, Complex.conj_mul', hy] using hh
    exact (mul_eq_zero.mp (show (f g - 1) * (∫ z, f z ∂(iid m μ)) = 0 by
      rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hh)

theorem walk (r m : ℕ) :
    (∫ z : Fin m → Circle, ‖∑ j, (z j : ℂ)‖ ^ (2*r) ∂(iid m μ)) = P r m := by
  have he (z : Fin m → Circle) : ((‖∑ j, (z j : ℂ)‖ ^ (2*r) : ℝ) : ℂ) =
      ∑ x : Fin r → Fin m, ∑ y : Fin r → Fin m, word x z * conj (word y z) := by
    have hp : (∑ j, (z j : ℂ)) ^ r = ∑ x : Fin r → Fin m, word x z := by
      simpa [word] using (Fintype.prod_sum (fun (_ : Fin r) (j : Fin m) => (z j : ℂ)))
    rw [Nat.mul_comm, pow_mul, ← norm_pow, Complex.ofReal_pow, ← Complex.mul_conj', hp]
    simp only [_root_.map_sum, sum_mul, mul_sum]
    exact sum_comm
  have hi (x y : Fin r → Fin m) :
      Integrable (fun z => word x z * conj (word y z)) (iid m μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold word
    fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y), word_integral]
  simp [P, pairCount]

theorem pow_phase (i j : ℕ) :
    ∫ z : Circle, (z : ℂ)^i * conj ((z : ℂ)^j) ∂μ = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    simp [-map_pow, Complex.mul_conj']
  let g := ZMod.toCircle (1 : ZMod (i+j+1))
  have hn : (g : ℂ)^i ≠ (g : ℂ)^j := by
    intro he
    change ZMod.stdAddChar (1 : ZMod (i+j+1)) ^ i = ZMod.stdAddChar (1 : ZMod (i+j+1)) ^ j at he
    rw [← map_nsmul_eq_pow, ← map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one] at he
    have ht := congrArg ZMod.val (ZMod.injective_stdAddChar he)
    rw [ZMod.val_natCast_of_lt (by omega : i < i+j+1),
      ZMod.val_natCast_of_lt (by omega : j < i+j+1)] at ht
    exact hij ht
  let f := fun z : Circle => (z : ℂ)^i * conj ((z : ℂ)^j)
  have ht (z : Circle) : f (g*z) = f g * f z := by
    simp only [f, Circle.coe_mul, mul_pow, map_mul]
    ring
  have he := integral_mul_left_eq_self (μ := μ) f g
  simp_rw [ht, integral_const_mul] at he
  have hh : f g ≠ 1 := by
    intro hfg
    apply hn
    have hh := congrArg (fun z => z * (g : ℂ)^j) hfg
    simpa [-map_pow, f, mul_assoc, Complex.conj_mul'] using hh
  exact (mul_eq_zero.mp (show (f g - 1) * (∫ z, f z ∂μ) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hh)

theorem add_phase (r : ℕ) (a : ℂ) :
    (∫ z : Circle, ‖(z : ℂ) + a‖ ^ (2*r) ∂μ) =
      ∑ i ∈ range (r+1), (r.choose i : ℝ)^2 * ‖a‖ ^ (2*(r-i)) := by
  let c (i : ℕ) := a ^ (r-i) * r.choose i
  let f (i j : ℕ) (z : Circle) :=
    (c i * conj (c j)) * ((z : ℂ)^i * conj ((z : ℂ)^j))
  have he (z : Circle) : ((‖(z : ℂ) + a‖ ^ (2*r) : ℝ) : ℂ) =
      ∑ i ∈ range (r+1), ∑ j ∈ range (r+1), f i j z := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, Complex.ofReal_pow, ← Complex.mul_conj',
      add_pow, _root_.map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, c, map_mul]
    ring
  have hi (i j : ℕ) : Integrable (f i j) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f
    fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [f, integral_const_mul, pow_phase, mul_ite, mul_one, mul_zero, sum_ite_eq,
    hi', ite_true, Complex.mul_conj', c, norm_mul, norm_pow, Complex.norm_natCast]
  push_cast
  ring

theorem recurrence (r m : ℕ) :
    P r (m+1) = ∑ i ∈ range (r+1), (r.choose i : ℝ)^2 * P (r-i) m := by
  let U : TopologicalSpace.PositiveCompacts Circle :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let ν := haarMeasure U
  have : IsProbabilityMeasure ν := ⟨haarMeasure_self⟩
  let S := fun z : Fin m → Circle => ∑ j, (z j : ℂ)
  let f := fun p : Circle × (Fin m → Circle) => ‖(p.1 : ℂ) + S p.2‖ ^ (2*r)
  have hi : Integrable f (ν.prod (iid m ν)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f S
    fun_prop
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Circle) 0
  have h (z : Fin (m+1) → Circle) : ‖∑ j, (z j : ℂ)‖ ^ (2*r) = f (e z) := by
    rw [Fin.sum_univ_succ]
    change _ = ‖(z 0 : ℂ) + ∑ i : Fin m, (z ((0 : Fin (m+1)).succAbove i) : ℂ)‖ ^ (2*r)
    simp
  rw [← walk ν]
  simp_rw [h]
  rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) 0).integral_comp' f,
    integral_prod_symm f hi]
  change (∫ z, ∫ t : Circle, ‖(t : ℂ) + S z‖ ^ (2*r) ∂ν ∂(iid m ν)) = _
  simp_rw [add_phase]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (walk ν (r-i) m)
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold S
    fun_prop

@[simp] theorem P_zero (m : ℕ) : P 0 m = 1 := by
  have h (x y : Fin 0 → Fin m) : Same x y :=
    ⟨Equiv.refl _, funext fun i => Fin.elim0 i⟩
  simp [P, pairCount, h]

@[simp] theorem P_empty (r : ℕ) [NeZero r] : P r 0 = 0 := by
  have : IsEmpty (Fin r → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
  simp [P, pairCount]

theorem P_one (m : ℕ) : P 1 m = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrence]
    norm_num [sum_range_succ, ih]

theorem P_two (m : ℕ) : P 2 m = 2 * (m : ℝ)^2 - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrence]
    norm_num [sum_range_succ, ih, P_one]
    ring

theorem P_three (m : ℕ) : P 3 m = 6 * (m : ℝ)^3 - 9 * (m : ℝ)^2 + 4 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrence]
    norm_num [sum_range_succ, ih, P_one, P_two, Nat.choose]
    ring

theorem P_four (m : ℕ) :
    P 4 m = 24 * (m : ℝ)^4 - 72 * (m : ℝ)^3 + 82 * (m : ℝ)^2 - 33 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrence]
    norm_num [sum_range_succ, ih, P_one, P_two, P_three, Nat.choose]
    ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
