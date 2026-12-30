module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Completion

/-! Distinct-cubic construction. The sole external premise is Weil's
complete cubic estimate. The quadratic case is treated by orthogonality. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar Real
open scoped ComplexConjugate
variable {p K N : ℕ} [NeZero p]

def WeilCubic (p : ℕ) [NeZero p] :=
  ∀ a b h : ZMod p, a ≠ 0 → ‖complete a b h‖ ≤ 2 * √p

omit [NeZero p] in
theorem small_ne {m : ℕ} (hm : 0 < m) (hp : m < p) : (m : ZMod p) ≠ 0 := by
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hh
  omega

theorem complete_quadratic [Fact p.Prime] (hp : 2 < p)
    (b u : ZMod p) (hb : b ≠ 0) :
    ‖complete 0 b u‖^2 = (p : ℝ) := by
  let f := fun n : ZMod p => 0*n^3 + b*n^2 + u*n
  have h₂ : (2 : ZMod p) ≠ 0 := by simpa using small_ne (by decide) hp
  unfold complete
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Complex.ofReal_natCast, mul_sum]
  calc
    _ = ∑ x : ZMod p, ∑ d : ZMod p, ZMod.stdAddChar (f (x+d) - f x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
      simp [sub_eq_add_neg, map_add_eq_mul, AddChar.map_neg_eq_conj,f]
      exact Or.inl (mul_comm _ _)
    _ = _ := by
      rw [sum_comm, sum_eq_single 0]
      · simp [map_zero_eq_one, ZMod.card]
      · intro d _ hd
        have hcoef : 2*b*d ≠ 0 := mul_ne_zero (mul_ne_zero h₂ hb) hd
        have he (x : ZMod p) : f (x+d) - f x = (f d - f 0) + 2*b*d*x := by
          unfold f
          ring
        simp_rw [he, map_add_eq_mul, ← mul_sum]
        exact mul_eq_zero_of_right _ (sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hcoef))
      · simp

def cubic (p : ℕ) [NeZero p] (i : Fin K) : Fin N → ℂ :=
  chirp p (↑(i.val+1 : ℕ)) 0

theorem cubic_inj (hn : 2 ≤ N) (hk : K < p) :
    Function.Injective (cubic (N := N) (K := K) p) := by
  intro i j h
  have ht := congrFun h ⟨1,by omega⟩
  simp only [cubic,chirp,Nat.cast_one, add_zero,one_pow,mul_one] at ht
  have he := congrArg ZMod.val (ZMod.injective_stdAddChar ht)
  rw [ZMod.val_natCast_of_lt (by omega : i.val + 1 < p),
    ZMod.val_natCast_of_lt (by omega : j.val+1 < p)] at he
  exact Fin.ext (by omega)

theorem cubic_below [Fact p.Prime] (hp : 3 < p) (hn : N < p)
    (hk : K < p) (hw : WeilCubic p) :
    Below (cubic (N := N) (K := K) p) N (2 * √p * burden p) := by
  intro i j t ht he z
  let a := ((i.val+1 : ℕ) : ZMod p)
  let b := ((j.val+1 : ℕ) : ZMod p)
  obtain ⟨w,hw'⟩ := reduction (N := N) a 0 b 0 t z
  unfold cubic
  rw [hw']
  obtain ⟨d,hd⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  apply completed_bound _ _ _ hd (by omega) (by omega)
  intro u
  by_cases hab : a-b = 0
  · have ha : a ≠ 0 := small_ne (by omega) (by omega)
    have hab' := sub_eq_zero.mp hab
    have hij : i = j := by
      have hh := congrArg ZMod.val hab'
      unfold a b at hh
      rw [ZMod.val_natCast_of_lt (by omega : i.val + 1 < p),
        ZMod.val_natCast_of_lt (by omega : j.val+1 < p)] at hh
      exact Fin.ext (by omega)
    have ht' : ((-t).toNat : ZMod p) ≠ ↑t.toNat := by
      intro hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega : (-t).toNat < p),
        ZMod.val_natCast_of_lt (by omega : t.toNat < p)] at hh
      exact he ⟨hij, by omega⟩
    have h3 : (3 : ZMod p) ≠ 0 := by simpa using small_ne (by decide) hp
    rw [hab,← hab',add_zero,add_zero,← mul_sub]
    have hc := complete_quadratic (by omega : 2 < p) _ u
      (mul_ne_zero h3 (mul_ne_zero ha (sub_ne_zero.mpr ht')))
    have hs := Real.sqrt_nonneg (p : ℝ)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  exact hw _ _ _ hab

theorem cubic_atlas [NeZero N] [Fact p.Prime] (hp : 3 < p) (hn : N < p)
    (hn' : 2 ≤ N) (hk : K < p) (hw : WeilCubic p) (D : Set Circle) :
    dopplerTheta K N N D ≤ 2 * √p * burden p ∧ theta K N N ≤ 2 * √p * burden p := by
  have hp' : 3 < (p : ℝ) := by exact_mod_cast hp
  have hb : 0 ≤ burden p := by
    have h := log_pos (show 1 < (p : ℝ)-2 by linarith)
    unfold burden
    positivity
  let F : Family K N := ⟨cubic p, by simp [cubic,chirp,ZMod.stdAddChar_apply],
    cubic_inj hn' hk⟩
  exact theta_bounds F (by positivity) (cubic_below hp hn hk hw) D

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
