module
public import Mathlib.Data.Fintype.Order
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Shifts

/-! Full-plane periodic analogue, with all cyclic shifts. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar
open scoped ComplexConjugate

variable {K N : ℕ} [NeZero N]

def cyc (F : Family K N) (i : Fin K) (n : ZMod N) := F.s i ((ZMod.finEquiv N).symm n)

def cyclicPeak (F : Family K N) : ℝ :=
  ⨆ x : (Fin K × ZMod N) × Fin K × ZMod N,
    if x.1.1 = x.2.1 ∧ x.1.2 = 0 ∧ x.2.2 = 0 then 0
    else ‖periodic (cyc F x.1.1) (cyc F x.2.1) x.1.2 x.2.2‖

def cyclicTheta (K N : ℕ) [NeZero N] := ⨅ F : Family K N, cyclicPeak F

def cyclicShift (F : Family K N) (x : Fin K × ZMod N) (v n : ZMod N) :=
  cyc F x.1 (n-x.2) * ZMod.stdAddChar (n*v)

theorem cyclic_unit (F : Family K N) (x : Fin K × ZMod N) (v n : ZMod N) :
    ‖cyclicShift F x v n‖ = 1 := by simp [cyclicShift, cyc, F.unit, ZMod.stdAddChar_apply]

theorem cyclic_gram (F : Family K N) (x y : Fin K × ZMod N) (v z : ZMod N) :
    ‖dot (cyclicShift F x v) (cyclicShift F y z)‖ =
    ‖periodic (cyc F x.1) (cyc F y.1) (x.2-y.2) (z-v)‖ := by
  let c := ZMod.stdAddChar (-(x.2 * (z-v)))
  have hc : ‖c‖ = 1 := by simp [c, ZMod.stdAddChar_apply]
  conv_rhs => rw [← one_mul ‖_‖, ← hc, ← norm_mul]
  apply congrArg (fun a : ℂ => ‖a‖)
  unfold dot periodic sample
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x.2) _ _ fun n => ?_
  simp only [Equiv.subRight_apply, cyclicShift, id_eq, map_mul (starRingEnd ℂ),
    ← AddChar.map_neg_eq_conj, sub_add_sub_cancel]
  have h : ZMod.stdAddChar (n*v) * ZMod.stdAddChar (-(n*z)) =
      c * ZMod.stdAddChar (-((n-x.2)*(z-v))) := by
    unfold c
    rw [← map_add_eq_mul, ← map_add_eq_mul]
    congr 1
    ring
  linear_combination (cyc F x.1 (n-x.2) * conj (cyc F y.1 (n-y.2))) * h

theorem cyclic_spike (F : Family K N) (i : Fin K) (v : ZMod N) :
    periodic (cyc F i) (cyc F i) 0 v = if v = 0 then (N : ℂ) else 0 := by
  unfold periodic sample
  have h (j : ZMod N) : ‖cyc F i j‖ = 1 := F.unit _ _
  simp only [add_zero, id_eq, Complex.mul_conj', h, Complex.ofReal_one, one_pow, one_mul]
  split_ifs with hv
  · simp [hv, map_zero_eq_one, ZMod.card]
  · simp_rw [mul_comm _ v, ← neg_mul]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr hv))

theorem cyclic_pair (F : Family K N) (x y : Fin K × ZMod N) (v : ZMod N)
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ z, ‖dot (cyclicShift F x v) (cyclicShift F y z)‖ ^ (2*r) ≤
    cyclicPeak F ^ (2*r-2) * (N : ℝ)^2 +
      if x = y then (N : ℝ) ^ (2*r) - cyclicPeak F ^ (2*r-2) * N ^ 2 else 0 := by
  simp only [cyclic_gram]
  rw [show (∑ z, ‖periodic (cyc F x.1) (cyc F y.1) (x.2-y.2) (z-v)‖ ^ (2*r)) =
    ∑ z, ‖periodic (cyc F x.1) (cyc F y.1) (x.2-y.2) z‖ ^ (2*r) from
      Fintype.sum_equiv (Equiv.subRight v) _ _ fun _ => rfl]
  by_cases h : x = y
  · subst y
    have hp : 2*r ≠ 0 := by omega
    simp [cyclic_spike, apply_ite (fun z : ℂ => ‖z‖), ite_pow, hp]
  rw [ite_eq_right h, add_zero, sq (N : ℝ),
    ← periodic_energy (x := cyc F x.1) (y := cyc F y.1)
      (fun _ => F.unit _ _) (fun _ => F.unit _ _) (x.2-y.2), mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hb : ‖periodic (cyc F x.1) (cyc F y.1) (x.2-y.2) z‖ ≤ cyclicPeak F := by
    apply Finite.le_ciSup_of_le ((x.1,x.2-y.2),y.1,z)
    have hn : ¬ (x.1 = y.1 ∧ x.2-y.2 = 0 ∧ z = 0) :=
      fun hh => h (Prod.ext hh.1 (sub_eq_zero.mp hh.2.1))
    simp only [ite_eq_right hn, le_refl]
  have hp := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hb (2*r-2))
    (sq_nonneg ‖periodic (cyc F x.1) (cyc F y.1) (x.2-y.2) z‖)
  rw [← pow_add, show 2*r-2+2 = 2*r by omega] at hp
  exact hp

theorem cyclic_bound [NeZero K] (F : Family K N) (hn : 2 ≤ N) {r : ℕ} (hr : 2 ≤ r) :
    (K * P r N - (N : ℝ)^(2*r-2)) / (K * (N : ℝ) - 1) ≤ cyclicPeak F ^ (2*r-2) := by
  let u := fun x : (Fin K × ZMod N) × ZMod N => cyclicShift F x.1 x.2
  have hl := frame_lower r u (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => N) (fun x y =>
      ⟨ZMod.finEquiv N, (ZMod.finEquiv N).injective, fun _ => cyclic_unit F _ _ _,
        fun _ => cyclic_unit F _ _ _⟩)
  let t := cyclicPeak F ^ (2*r-2) * (N : ℝ)^2
  have hu (x : (Fin K × ZMod N) × ZMod N) :
      ∑ y, 1 * 1 * ‖dot (u x) (u y)‖ ^ (2*r) ≤
        (K * (N : ℝ)) * t + ((N : ℝ) ^ (2*r) - t) := by
    rw [Fintype.sum_prod_type]
    simp only [one_mul]
    apply (sum_le_sum fun y _ => cyclic_pair F x.1 y x.2 (by omega : 1 ≤ r)).trans
    simp [sum_add_distrib, ZMod.card, t]
  have h := hl.trans (sum_le_sum fun x _ => hu x)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_mul, one_mul, t] at h
  rw [show (N : ℝ)^(2*r) = (N : ℝ)^(2*r-2)*N^2 by
    rw [← pow_add, show 2*r-2+2 = 2*r by omega]] at h
  have hK := Nat.pos_of_ne_zero (NeZero.ne K)
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd : 0 < (K : ℝ)*N - 1 := by
    apply sub_pos.mpr
    exact_mod_cast (show 1 < K*N from by nlinarith)
  apply (div_le_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ)*N^4 by positivity)
  linarith only [h]

/-- Theorem 1, periodic inequality (Fr-per). -/
theorem finite_periodic [NeZero K] (hn : 2 ≤ N) {r : ℕ} (hr : 2 ≤ r) :
    (K * P r N - (N : ℝ)^(2*r-2)) / (K * (N : ℝ) - 1) ≤ cyclicTheta K N ^ (2*r-2) := by
  let S := Set.range (fun F : Family K N => cyclicPeak F)
  have hs : S.Nonempty := ⟨_, flat K N, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F, rfl⟩
    apply Finite.le_ciSup_of_le ((0,0),0,0)
    simp
  let c := (K * P r N - (N : ℝ)^(2*r-2)) / (K * (N : ℝ) - 1)
  have hc : IsClosed {x : ℝ | c ≤ x ^ (2*r-2)} :=
    isClosed_le continuous_const (continuous_id.pow _)
  have ht : S ⊆ {x : ℝ | c ≤ x ^ (2*r-2)} := by
    rintro _ ⟨F, rfl⟩
    exact cyclic_bound F hn hr
  exact closure_minimal ht hc (csInf_mem_closure hs hb)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
