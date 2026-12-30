module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Periodic
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Moments
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-! Periodic consequences. We use √√x for the positive fourth root,
and the eventual lower tests for liminf to allow unbounded sequences. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar Filter
open scoped ComplexConjugate Topology

variable {K N : ℕ} [NeZero N]

theorem cyclic_nonneg [NeZero K] (F : Family K N) : 0 ≤ cyclicPeak F := by
  apply Finite.le_ciSup_of_le ((0,0),0,0)
  simp

theorem theta_nonneg [NeZero K] : 0 ≤ cyclicTheta K N := by
  let _ : Nonempty (Family K N) := ⟨flat K N⟩
  exact le_ciInf cyclic_nonneg

theorem cyclic_quartic [NeZero K] (hn : 2 ≤ N) :
    ((2*(K : ℝ) - 1) * N^2 - K * (N : ℝ)) / (K * (N : ℝ) - 1) ≤
        cyclicTheta K N ^ 2 := by
  have h := finite_periodic (K := K) hn (le_refl 2)
  norm_num [P_two] at h
  convert h using 2
  ring

def alltop (N : ℕ) [NeZero N] : Family 1 N where
  s _ n := ZMod.stdAddChar ((ZMod.finEquiv N n)^3)
  unit _ _ := by simp [ZMod.stdAddChar_apply]
  distinct := fun _ _ _ => Subsingleton.elim _ _

theorem alltop_row [Fact N.Prime] (hn : 5 ≤ N) (t v : ZMod N) (ht : t ≠ 0) :
    ‖periodic (cyc (alltop N) 0) (cyc (alltop N) 0) t v‖ ^ 2 = (N : ℝ) := by
  let f := fun n : ZMod N => n^3 - (n+t)^3 - n*v
  have h : periodic (cyc (alltop N) 0) (cyc (alltop N) 0) t v =
      ∑ n, ZMod.stdAddChar (f n) := by
    simp only [periodic, sample, cyc, alltop, RingEquiv.apply_symm_apply, id_eq, f,
      ← AddChar.map_neg_eq_conj, sub_eq_add_neg, map_add_eq_mul]
  have hnz (a : ℕ) (ha : 0 < a) (h : a < N) : (a : ZMod N) ≠ 0 := by
    intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt h, ZMod.val_zero] at hh
    omega
  have h₂ : (2 : ZMod N) ≠ 0 := by simpa using hnz 2 (by decide) (by omega)
  have h₃ : (3 : ZMod N) ≠ 0 := by simpa using hnz 3 (by decide) (by omega)
  rw [h]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Complex.ofReal_natCast, mul_sum]
  calc
    _ = ∑ x : ZMod N, ∑ d : ZMod N, ZMod.stdAddChar (f (x+d) - f x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
      simp [sub_eq_add_neg, map_add_eq_mul, AddChar.map_neg_eq_conj]
    _ = _ := by
      rw [sum_comm, sum_eq_single 0]
      · simp [map_zero_eq_one, ZMod.card]
      · intro d _ hd
        have hcoef : -(2*3*t*d) ≠ 0 := neg_ne_zero.mpr
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₃) ht) hd)
        have he (x : ZMod N) : f (x+d) - f x = (f d - f 0) + -(2*3*t*d)*x := by
          unfold f
          ring
        simp_rw [he, map_add_eq_mul, ← mul_sum]
        exact mul_eq_zero_of_right _ (sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hcoef))
      · simp

theorem alltop_exact [Fact N.Prime] (hn : 5 ≤ N) :
    cyclicTheta 1 N = Real.sqrt N ∧ cyclicPeak (alltop N) = Real.sqrt N := by
  have hpos : 0 < (N : ℝ) - 1 := by
    apply sub_pos.mpr
    exact_mod_cast (by omega : 1 < N)
  have hlow : Real.sqrt N ≤ cyclicTheta 1 N := by
    refine (Real.sqrt_le_iff).mpr ⟨theta_nonneg, ?_⟩
    apply le_trans _ (cyclic_quartic (K := 1) (by omega : 2 ≤ N))
    rw [Nat.cast_one, one_mul]
    apply (le_div_iff₀ hpos).mpr
    linarith
  have hmid : cyclicTheta 1 N ≤ cyclicPeak (alltop N) :=
    ciInf_le (show BddBelow (Set.range (cyclicPeak (K := 1) (N := N))) from by
      refine ⟨0, ?_⟩
      rintro _ ⟨F, rfl⟩
      exact cyclic_nonneg F) _
  have hu : cyclicPeak (alltop N) ≤ Real.sqrt N := by
    apply ciSup_le
    rintro ⟨⟨i,t⟩,j,v⟩
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    dsimp only
    split_ifs with h
    · positivity
    by_cases ht : t = 0
    · subst t
      have hv : v ≠ 0 := fun he => h ⟨rfl,rfl,he⟩
      simp [cyclic_spike, hv]
    exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr (alltop_row hn t v ht).le
  exact ⟨le_antisymm (hmid.trans hu) hlow, le_antisymm hu (hlow.trans hmid)⟩

def normalized (k n : ℕ) := if h : n = 0 then 0 else
  let _ : NeZero n := ⟨h⟩
  cyclicTheta k n / Real.sqrt n

def liminfGe (a : ℕ → ℝ) (b : ℝ) := ∀ t : ℝ, t < b → ∀ᶠ n in atTop, t < a n

theorem cubic_limit (k : ℕ → ℕ) {c : ℝ} (hc : 1/2 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c)) :
    liminfGe (fun n => normalized (k n) n) (Real.sqrt (Real.sqrt (6-1/c))) := by
  let a := fun n => (k n : ℝ) / n
  let b := fun n : ℕ => 1 / (n : ℝ)
  let f := fun n => (a n * (6 - 9*b n + 4*b n^2) - 1) / (a n - b n^2)
  have ha : Tendsto a atTop (𝓝 c) := hk
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hf : Tendsto f atTop (𝓝 (6 - 1/c)) := by
    have h₁ := (ha.mul (((tendsto_const_nhds (x := (6 : ℝ))).sub
        ((tendsto_const_nhds (x := (9 : ℝ))).mul hb)).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul (hb.pow 2)))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hcp : 0 < c := by linarith
    convert h₁.div (ha.sub (hb.pow 2)) (by simp; linarith) using 2
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
    field_simp
  intro t ht
  filter_upwards [hf.sqrt.sqrt.eventually (lt_mem_nhds ht), ha.eventually
    (lt_mem_nhds (by linarith : 0 < c)), eventually_ge_atTop 2] with n ht' hkn hn
  have hnz : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hnz⟩
  have hknz : k n ≠ 0 := by intro he; simp [a,he] at hkn
  let _ : NeZero (k n) := ⟨hknz⟩
  have h₀ : 0 < (n : ℝ) := by positivity
  have hd : (k n : ℝ)*n - 1 ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    exact_mod_cast (show 1 < k n * n by nlinarith [Nat.pos_of_ne_zero hknz])
  have hi := finite_periodic (K := k n) hn (by decide : 2 ≤ 3)
  rw [P_three] at hi
  have hs : f n ≤ (cyclicTheta (k n) n / Real.sqrt n)^4 := by
    rw [div_pow, show Real.sqrt n ^ 4 = (n : ℝ)^2 by
      rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt h₀.le]]
    apply le_trans _ (div_le_div_of_nonneg_right hi (sq_nonneg (n : ℝ)))
    unfold f a b
    norm_num
    field_simp
    exact le_of_eq (by ring)
  apply lt_of_lt_of_le ht'
  unfold normalized
  rw [dite_eq_right hnz]
  have hp := div_nonneg (theta_nonneg (K := k n) (N := n)) (Real.sqrt_nonneg n)
  rw [Real.sqrt_le_iff, Real.sqrt_le_iff, ← pow_mul]
  exact ⟨hp, sq_nonneg _, hs⟩

theorem linear_limit {c : ℝ} (hc : 1/2 < c) :
    liminfGe (fun n => normalized ⌊c*n⌋₊ n) (Real.sqrt (Real.sqrt (6-1/c))) := by
  apply cubic_limit _ hc
  exact (tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ c)).comp tendsto_natCast_atTop_atTop

theorem near_full_limit :
    liminfGe (fun n => normalized (n-1) n) (Real.sqrt (Real.sqrt 5)) := by
  have h : Tendsto (fun n : ℕ => ((n-1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - (0 : ℝ))) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h₁
    apply h₁.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hp]
  simpa [show (6 : ℝ) - 1 = 5 by norm_num] using cubic_limit (fun n => n - 1) (by norm_num : (1 : ℝ)/2 < 1) h

omit [NeZero N] in
theorem quartic_gap [NeZero K] (hn : 2 ≤ N) :
    let gap := (2-1/(K : ℝ))*N -
        ((2*(K : ℝ)-1)*N^2 - K*(N : ℝ)) / (K*(N : ℝ) - 1)
    0 ≤ gap ∧ gap ≤ 1 := by
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hn' : 2 ≤ (N : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (K : ℝ) := by linarith
  have hd : 0 < (K : ℝ)*N - 1 := by nlinarith
  dsimp only
  constructor
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg ((K : ℝ) - 1)) (Nat.cast_nonneg (α := ℝ) N)]
  · field_simp
    nlinarith

theorem crossover {c : ℝ} (hc : 1/2 < c) :
    Real.sqrt 2 < Real.sqrt (Real.sqrt (6 - 1/c)) := by
  have hc' : 0 < c := by linarith
  apply Real.sqrt_lt_sqrt (by norm_num)
  exact (Real.lt_sqrt (by norm_num)).mpr (by field_simp; linarith)

theorem normalized_constants :
    1.49534 < Real.sqrt (Real.sqrt 5) ∧ 1.56508 < Real.sqrt (Real.sqrt 6) ∧
      Tendsto (fun c : ℝ => Real.sqrt (Real.sqrt (6-1/c))) atTop
        (𝓝 (Real.sqrt (Real.sqrt 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.lt_sqrt (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  · simpa using ((tendsto_const_nhds (x := (6 : ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).sqrt.sqrt

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
